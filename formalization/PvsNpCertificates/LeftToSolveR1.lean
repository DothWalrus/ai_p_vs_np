module

public import PvsNpCertificates.LeftToSolve
public import PvsNpCertificates.Closure
import Mathlib.Tactic

/-!
# Left to Solve, problem `opg-p-vs-np`: step `R1.H2.R1.H2`

## Provenance

The public project Left to Solve (repository `lefttosolve2/open-math-agents`)
contains, in `reductions/opg-p-vs-np.R1.H2.R1.lean` (reduction credited
upstream to @Eloitor, namespace `OMA.R_opg_p_vs_np_R1_H2_R1`), the step `H2`,
stated there without proof. Its statement is copied below as
`LTS.R1_H2_R1_H2`, with the upstream definitions replaced by their copies in
namespace `LTS` (`LeftToSolve.lean`); the text of the statement is otherwise
the upstream text.

## What is proved

    theorem LTS.R1_H2_R1_H2 :
        let parse : List Bool → Bool → Option (List Bool × List Bool) :=
          List.rec (fun _ => none) (fun b t rest data =>
            if data then (rest false).map (fun r => (b :: r.1, r.2))
            else if b then rest true else some ([], t))
        ∀ f : List Bool → List Bool,
          Nonempty (Turing.TM2ComputableInPolyTime id id f) →
          IsPolyTimeVerifier (fun qw =>
            decide (qw.2.head? = some false) &&
            (parse qw.2.tail false).any (fun r =>
              decide (qw.1 = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1)))

In words: for every polynomial-time `f`, the relation on `(q, w)` which holds
exactly when `w = false :: encodeBitsWithEnd v ++ p` with
`q = encodeBitsWithEnd (f v) ++ p` and `p ++ [true]` a prefix of `v` is
computed by a polynomial-time machine on the input `encodeBitPair (q, w)`.
This is a statement about one concrete verifier. It is a closure property of
polynomial-time machines; it relativizes and does not bear on whether the
upstream main statement holds.

## Construction

The verifier equals `A && !B && !C` (`verifier_eq`) for three functions of the
same input, combined with `bothComputableInPolyTime`:

* `Afun` (well-formedness): the finite-state transducer `aδ` writes `true`
  when the tag bit is `false` and the code of `v` ends; then
  `anyComputableInPolyTime` (`A_eq`).
* `Bfun` (`q ≠ encodeBitsWithEnd (f v) ++ p`): the transducer `tagδ` tags the
  code of `q` and `p` right and the decoded `v` left; the partition machine
  (`partComputable`, Part 4) brings the left symbols to the front, giving the
  tagged pair `(v, encodeBitsWithEnd q ++ p)`; `pairMapComputableInPolyTime`
  applies `f`; the transducer `cmpδ` lays out `encodeBitsWithEnd (f v) ++ p`
  as left symbols and the decoded `q` as right symbols; the zipping machine
  (`zipComputable`, Part 3) pairs the two strings position by position; a scan
  for a mismatch finishes (`B_good`).
* `Cfun` (failure of the prefix test): the transducer `cδ` writes `v` tagged
  left and `p ++ [true]` tagged right; the zipping machine and a scan for a
  position where the right entry exists and differs from the left one
  (`C_good`).

The two machines written here by hand are the zipping machine
(`zipFun d y = (zipPad (y.filter d) (y.filter (¬ d))).reverse`, at most
`4 n + 3` steps) and the stable partition machine
(`partFun d y = y.filter d ++ y.filter (¬ d)`, at most `3 n + 3` steps).

## Dependencies inside this repository

`LTS.encodeBitsWithEnd`, `LTS.encodeBitPair`, `LTS.IsPolyTimeVerifier`
(`LeftToSolve.lean`); `encodePair`, `encodeBits` (`Statement.lean`);
`Universal.trRun`, `Universal.transducerComputable` (`Universal.lean`);
`compComputableInPolyTime` (`Composition.lean`);
`anyComputableInPolyTime`, `bothComputableInPolyTime`,
`pairMapComputableInPolyTime` (`Closure.lean`);
`SingleTapeToStack.Reach` with `Reach.refl`, `Reach.head`, `Reach.trans`,
`Reach.single` (`SingleTapeToStack.lean`).
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

namespace LTSRone

open _root_.PvsNpCertificates.Composition Universal DiagonalUpper StateTransition Function
  SingleTapeToStack LTSAux

/-! ## Part 1. The parser -/

/-- The parser of the upstream statement, as a definition. -/
noncomputable def parse : List Bool → Bool → Option (List Bool × List Bool) :=
  List.rec (fun _ => none) (fun b t rest data =>
    if data then (rest false).map (fun r => (b :: r.1, r.2))
    else if b then rest true else some ([], t))

theorem parse_nil (d : Bool) : parse [] d = none := rfl

theorem parse_cons_true (b : Bool) (t : List Bool) :
    parse (b :: t) true = (parse t false).map (fun r => (b :: r.1, r.2)) := rfl

theorem parse_true_cons (t : List Bool) : parse (true :: t) false = parse t true := rfl

theorem parse_false_cons (t : List Bool) : parse (false :: t) false = some ([], t) := rfl

/-- A successful parse inverts the self-delimiting code. -/
theorem parse_sound (t : List Bool) : ∀ v p,
    (parse t false = some (v, p) → t = LTS.encodeBitsWithEnd v ++ p) ∧
    (parse t true = some (v, p) → true :: t = LTS.encodeBitsWithEnd v ++ p) := by
  induction t with
  | nil =>
    intro v p
    constructor <;> intro h <;> rw [parse_nil] at h <;> cases h
  | cons b t ih =>
    intro v p
    constructor
    · cases b with
      | true =>
        rw [parse_true_cons]
        exact (ih v p).2
      | false =>
        rw [parse_false_cons]
        intro h
        cases h
        rfl
    · rw [parse_cons_true]
      intro h
      cases hr : parse t false with
      | none =>
        rw [hr] at h
        cases h
      | some r =>
        rw [hr] at h
        obtain ⟨u, z⟩ := r
        cases h
        rw [(ih u z).1 hr]
        rfl

/-! ## Part 2. Tagged lists and padded zips -/

/-- Forget the tag. -/
def untag : Bool ⊕ Bool → Bool := Sum.elim id id

/-- The left symbols of a tagged list. -/
def lf (L : List (Bool ⊕ Bool)) : List Bool := (L.filter Sum.isLeft).map untag

/-- The right symbols of a tagged list. -/
def rt (L : List (Bool ⊕ Bool)) : List Bool := (L.filter (fun s => !Sum.isLeft s)).map untag

theorem lf_nil : lf [] = [] := rfl
theorem rt_nil : rt [] = [] := rfl
theorem lf_inl (b : Bool) (L : List (Bool ⊕ Bool)) : lf (Sum.inl b :: L) = b :: lf L := rfl
theorem lf_inr (b : Bool) (L : List (Bool ⊕ Bool)) : lf (Sum.inr b :: L) = lf L := rfl
theorem rt_inl (b : Bool) (L : List (Bool ⊕ Bool)) : rt (Sum.inl b :: L) = rt L := rfl
theorem rt_inr (b : Bool) (L : List (Bool ⊕ Bool)) : rt (Sum.inr b :: L) = b :: rt L := rfl

theorem lf_append (L L' : List (Bool ⊕ Bool)) : lf (L ++ L') = lf L ++ lf L' := by
  simp [lf]

theorem rt_append (L L' : List (Bool ⊕ Bool)) : rt (L ++ L') = rt L ++ rt L' := by
  simp [rt]

theorem lf_map_inl (l : List Bool) : lf (l.map Sum.inl) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, lf_inl, ih]

theorem lf_map_inr (l : List Bool) : lf (l.map Sum.inr) = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, lf_inr, ih]

theorem rt_map_inl (l : List Bool) : rt (l.map Sum.inl) = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, rt_inl, ih]

theorem rt_map_inr (l : List Bool) : rt (l.map Sum.inr) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, rt_inr, ih]

theorem filter_left (L : List (Bool ⊕ Bool)) : L.filter Sum.isLeft = (lf L).map Sum.inl := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rcases s with b | b
    · rw [lf_inl, List.map_cons, ← ih]; rfl
    · rw [lf_inr, ← ih]; rfl

theorem filter_right (L : List (Bool ⊕ Bool)) :
    L.filter (fun s => !Sum.isLeft s) = (rt L).map Sum.inr := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rcases s with b | b
    · rw [rt_inl, ← ih]; rfl
    · rw [rt_inr, List.map_cons, ← ih]; rfl

/-- The zip of two lists, the shorter one padded with `none`. -/
def zipPad {G : Type} : List G → List G → List (Option G × Option G)
  | [], [] => []
  | a :: as, [] => (some a, none) :: zipPad as []
  | [], b :: bs => (none, some b) :: zipPad [] bs
  | a :: as, b :: bs => (some a, some b) :: zipPad as bs

theorem zipPad_length_le {G : Type} (a : List G) :
    ∀ b : List G, (zipPad a b).length ≤ a.length + b.length := by
  induction a with
  | nil =>
    intro b
    induction b with
    | nil => simp [zipPad]
    | cons y b ih => simp only [zipPad, List.length_cons]; omega
  | cons x a ih =>
    intro b
    cases b with
    | nil => have := ih []; simp only [zipPad, List.length_cons, List.length_nil] at *; omega
    | cons y b => have := ih b; simp only [zipPad, List.length_cons] at *; omega

/-- Some position carries two different untagged entries. -/
def neP (p : Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool)) : Bool :=
  decide (p.1.map untag ≠ p.2.map untag)

/-- Some position carries a second entry different from the first. -/
def pfP (p : Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool)) : Bool :=
  p.2.isSome && decide (p.1.map untag ≠ p.2.map untag)

theorem zip_any_ne (a : List (Bool ⊕ Bool)) : ∀ b : List (Bool ⊕ Bool),
    (zipPad a b).any neP = decide (a.map untag ≠ b.map untag) := by
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => simp [zipPad]
    | cons y b => simp [zipPad, neP]
  | cons x a ih =>
    intro b
    cases b with
    | nil => simp [zipPad, neP]
    | cons y b =>
      rw [zipPad, List.any_cons, ih b]
      by_cases h : untag x = untag y <;> simp [neP, h]

theorem zip_any_pf (a : List (Bool ⊕ Bool)) : ∀ b : List (Bool ⊕ Bool),
    (zipPad a b).any pfP = !decide (b.map untag <+: a.map untag) := by
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => simp [zipPad]
    | cons y b => simp [zipPad, pfP]
  | cons x a ih =>
    intro b
    cases b with
    | nil => have := ih []; simp [zipPad, pfP] at this ⊢; exact this
    | cons y b =>
      rw [zipPad, List.any_cons, ih b]
      by_cases h : untag x = untag y <;> simp [pfP, h, List.cons_prefix_cons, eq_comm]

/-! ## Part 3. The zipping machine -/

/-- The five stacks of the zipping machine. -/
inductive ZpK
  | inp | x | l | r | out
  deriving DecidableEq

instance : Fintype ZpK :=
  ⟨{.inp, .x, .l, .r, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the zipping machine. -/
inductive ZpL
  | rv | sp | zp
  deriving DecidableEq

instance : Fintype ZpL :=
  ⟨{.rv, .sp, .zp}, fun k => by cases k <;> simp⟩

/-- Stack alphabets of the zipping machine. -/
abbrev ZpΓ (G : Type) : ZpK → Type
  | .inp => G
  | .x => G
  | .l => G
  | .r => G
  | .out => Option G × Option G

variable {G : Type}

/-- The program. First the input is reversed onto `x`; then `x` is split:
symbols on which `d` holds go to `l`, the others to `r` (both now in input
order); then `l` and `r` are popped in lockstep and the pairs pushed on `out`. -/
def zpProg (t : G) (d : G → Bool) : ZpL → TM2.Stmt (ZpΓ G) ZpL (Option G × Option G)
  | .rv =>
    .pop .inp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isNone) (.goto fun _ => .sp)
        (.push .x (fun s => s.1.getD t) (.goto fun _ => .rv)))
  | .sp =>
    .pop .x (fun s o => (o, s.2))
      (.branch (fun s => s.1.isNone) (.goto fun _ => .zp)
        (.branch (fun s => d (s.1.getD t))
          (.push .l (fun s => s.1.getD t) (.goto fun _ => .sp))
          (.push .r (fun s => s.1.getD t) (.goto fun _ => .sp))))
  | .zp =>
    .pop .l (fun s o => (o, s.2))
      (.pop .r (fun s o => (s.1, o))
        (.branch (fun s => s.1.isNone && s.2.isNone) (.load (fun _ => (none, none)) .halt)
          (.push .out (fun s => s) (.goto fun _ => .zp))))

/-- The zipping machine. -/
noncomputable def zpMachine [Fintype G] (t : G) (d : G → Bool) : FinTM2 where
  K := ZpK
  k₀ := .inp
  k₁ := .out
  Γ := ZpΓ G
  Λ := ZpL
  main := .rv
  σ := Option G × Option G
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype G)
  m := zpProg t d

/-- The five stacks, given their contents. -/
def zpStk (i x l r : List G) (o : List (Option G × Option G)) : ∀ k, List (ZpΓ G k)
  | .inp => i
  | .x => x
  | .l => l
  | .r => r
  | .out => o

theorem zp_upd_inp (i i' x l r : List G) (o : List (Option G × Option G)) :
    update (zpStk i x l r o) .inp i' = zpStk i' x l r o := by
  funext k; cases k <;> simp [zpStk]

theorem zp_upd_x (i x x' l r : List G) (o : List (Option G × Option G)) :
    update (zpStk i x l r o) .x x' = zpStk i x' l r o := by
  funext k; cases k <;> simp [zpStk]

theorem zp_upd_l (i x l l' r : List G) (o : List (Option G × Option G)) :
    update (zpStk i x l r o) .l l' = zpStk i x l' r o := by
  funext k; cases k <;> simp [zpStk]

theorem zp_upd_r (i x l r r' : List G) (o : List (Option G × Option G)) :
    update (zpStk i x l r o) .r r' = zpStk i x l r' o := by
  funext k; cases k <;> simp [zpStk]

theorem zp_upd_out (i x l r : List G) (o o' : List (Option G × Option G)) :
    update (zpStk i x l r o) .out o' = zpStk i x l r o' := by
  funext k; cases k <;> simp [zpStk]

section ZpSteps

variable (t : G) (d : G → Bool)

theorem zp_step_rv_cons (s : Option G × Option G) (c : G) (i x l r : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .rv, s, zpStk (c :: i) x l r o⟩ =
      some ⟨some .rv, (some c, s.2), zpStk i (c :: x) l r o⟩ := by
  simp [zpProg, zpStk, zp_upd_inp, zp_upd_x]

theorem zp_step_rv_nil (s : Option G × Option G) (x l r : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .rv, s, zpStk [] x l r o⟩ =
      some ⟨some .sp, (none, s.2), zpStk [] x l r o⟩ := by
  simp [zpProg, zpStk, zp_upd_inp]

theorem zp_step_sp_l (s : Option G × Option G) (c : G) (i x l r : List G)
    (o : List (Option G × Option G)) (h : d c = true) :
    TM2.step (zpProg t d) ⟨some .sp, s, zpStk i (c :: x) l r o⟩ =
      some ⟨some .sp, (some c, s.2), zpStk i x (c :: l) r o⟩ := by
  simp [zpProg, zpStk, zp_upd_x, zp_upd_l, h]

theorem zp_step_sp_r (s : Option G × Option G) (c : G) (i x l r : List G)
    (o : List (Option G × Option G)) (h : d c = false) :
    TM2.step (zpProg t d) ⟨some .sp, s, zpStk i (c :: x) l r o⟩ =
      some ⟨some .sp, (some c, s.2), zpStk i x l (c :: r) o⟩ := by
  simp [zpProg, zpStk, zp_upd_x, zp_upd_r, h]

theorem zp_step_sp_nil (s : Option G × Option G) (i l r : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .sp, s, zpStk i [] l r o⟩ =
      some ⟨some .zp, (none, s.2), zpStk i [] l r o⟩ := by
  simp [zpProg, zpStk, zp_upd_x]

theorem zp_step_zp_cc (s : Option G × Option G) (a b : G) (i x l r : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .zp, s, zpStk i x (a :: l) (b :: r) o⟩ =
      some ⟨some .zp, (some a, some b), zpStk i x l r ((some a, some b) :: o)⟩ := by
  simp [zpProg, zpStk, zp_upd_l, zp_upd_r, zp_upd_out]

theorem zp_step_zp_cn (s : Option G × Option G) (a : G) (i x l : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .zp, s, zpStk i x (a :: l) [] o⟩ =
      some ⟨some .zp, (some a, none), zpStk i x l [] ((some a, none) :: o)⟩ := by
  simp [zpProg, zpStk, zp_upd_l, zp_upd_r, zp_upd_out]

theorem zp_step_zp_nc (s : Option G × Option G) (b : G) (i x r : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .zp, s, zpStk i x [] (b :: r) o⟩ =
      some ⟨some .zp, (none, some b), zpStk i x [] r ((none, some b) :: o)⟩ := by
  simp [zpProg, zpStk, zp_upd_l, zp_upd_r, zp_upd_out]

theorem zp_step_zp_nn (s : Option G × Option G) (i x : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .zp, s, zpStk i x [] [] o⟩ =
      some ⟨none, (none, none), zpStk i x [] [] o⟩ := by
  simp [zpProg, zpStk, zp_upd_l, zp_upd_r]

theorem zp_rv_loop (l r : List G) (o : List (Option G × Option G)) (y : List G) :
    ∀ (s : Option G × Option G) (x : List G), ∃ s',
      Reach (TM2.step (zpProg t d)) y.length
        ⟨some .rv, s, zpStk y x l r o⟩ ⟨some .rv, s', zpStk [] (y.reverse ++ x) l r o⟩ := by
  induction y with
  | nil => exact fun s x => ⟨s, Reach.refl _ _⟩
  | cons c y ih =>
    intro s x
    obtain ⟨s', h⟩ := ih (some c, s.2) (c :: x)
    refine ⟨s', ?_⟩
    have h' := Reach.head (zp_step_rv_cons t d s c y x l r o) h
    simpa using h'

theorem zp_sp_loop (i : List G) (o : List (Option G × Option G)) (y : List G) :
    ∀ (s : Option G × Option G) (l r : List G), ∃ s',
      Reach (TM2.step (zpProg t d)) y.length
        ⟨some .sp, s, zpStk i y l r o⟩
        ⟨some .sp, s', zpStk i [] ((y.filter d).reverse ++ l)
          ((y.filter (fun g => !d g)).reverse ++ r) o⟩ := by
  induction y with
  | nil => exact fun s l r => ⟨s, Reach.refl _ _⟩
  | cons c y ih =>
    intro s l r
    cases hc : d c with
    | true =>
      obtain ⟨s', h⟩ := ih (some c, s.2) (c :: l) r
      refine ⟨s', ?_⟩
      have h' := Reach.head (zp_step_sp_l t d s c i y l r o hc) h
      simpa [hc] using h'
    | false =>
      obtain ⟨s', h⟩ := ih (some c, s.2) l (c :: r)
      refine ⟨s', ?_⟩
      have h' := Reach.head (zp_step_sp_r t d s c i y l r o hc) h
      simpa [hc] using h'

theorem zp_zp_loop (i x : List G) (a : List G) :
    ∀ (b : List G) (s : Option G × Option G) (o : List (Option G × Option G)), ∃ s',
      Reach (TM2.step (zpProg t d)) (zipPad a b).length
        ⟨some .zp, s, zpStk i x a b o⟩
        ⟨some .zp, s', zpStk i x [] [] ((zipPad a b).reverse ++ o)⟩ := by
  induction a with
  | nil =>
    intro b
    induction b with
    | nil =>
      intro s o
      refine ⟨s, ?_⟩
      simpa [zipPad] using Reach.refl (TM2.step (zpProg t d))
        (⟨some .zp, s, zpStk i x [] [] o⟩ : TM2.Cfg _ _ _)
    | cons v b ih =>
      intro s o
      obtain ⟨s', h⟩ := ih (none, some v) ((none, some v) :: o)
      refine ⟨s', ?_⟩
      have h' := Reach.head (zp_step_zp_nc t d s v i x b o) h
      simpa [zipPad] using h'
  | cons u a ih =>
    intro b s o
    cases b with
    | nil =>
      obtain ⟨s', h⟩ := ih [] (some u, none) ((some u, none) :: o)
      refine ⟨s', ?_⟩
      have h' := Reach.head (zp_step_zp_cn t d s u i x a o) h
      simpa [zipPad] using h'
    | cons v b =>
      obtain ⟨s', h⟩ := ih b (some u, some v) ((some u, some v) :: o)
      refine ⟨s', ?_⟩
      have h' := Reach.head (zp_step_zp_cc t d s u v i x a b o) h
      simpa [zipPad] using h'

/-- The function computed by the zipping machine. -/
def zipFun (d : G → Bool) (y : List G) : List (Option G × Option G) :=
  (zipPad (y.filter d) (y.filter (fun g => !d g))).reverse

theorem zp_initList [Fintype G] (y : List G) :
    initList (zpMachine t d) y = ⟨some ZpL.rv, (none, none), zpStk y [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem zp_haltList [Fintype G] (out : List (Option G × Option G)) :
    haltList (zpMachine t d) out = ⟨none, (none, none), zpStk [] [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem zp_run [Fintype G] (y : List G) :
    ∃ m ≤ 4 * y.length + 3,
      (flip bind (zpMachine t d).step)^[m] (some (initList (zpMachine t d) y)) =
        some (haltList (zpMachine t d) (zipFun d y)) := by
  rw [zp_initList]
  obtain ⟨s₁, h₁⟩ := zp_rv_loop t d [] [] [] y (none, none) []
  rw [List.append_nil] at h₁
  have t₁ := zp_step_rv_nil t d s₁ y.reverse [] [] []
  obtain ⟨s₂, h₂⟩ := zp_sp_loop t d [] [] y.reverse (none, s₁.2) [] []
  rw [List.append_nil, List.append_nil, List.filter_reverse, List.filter_reverse,
    List.reverse_reverse, List.reverse_reverse, List.length_reverse] at h₂
  have t₂ := zp_step_sp_nil t d s₂ [] (y.filter d) (y.filter (fun g => !d g)) []
  obtain ⟨s₃, h₃⟩ := zp_zp_loop t d [] [] (y.filter d) (y.filter (fun g => !d g))
    (none, s₂.2) []
  rw [List.append_nil] at h₃
  have t₃ := zp_step_zp_nn t d s₃ [] [] (zipPad (y.filter d) (y.filter (fun g => !d g))).reverse
  have key := ((((h₁.trans (Reach.single t₁)).trans h₂).trans (Reach.single t₂)).trans h₃).trans
    (Reach.single t₃)
  have key' : (flip bind (TM2.step (zpProg t d)))^[_] (some _) = some _ := key
  refine ⟨_, ?_, key'.trans (congrArg some (zp_haltList t d (zipFun d y)).symm)⟩
  have a₁ := zipPad_length_le (y.filter d) (y.filter (fun g => !d g))
  have a₂ : (y.filter d).length ≤ y.length := List.length_filter_le _ _
  have a₃ : (y.filter (fun g => !d g)).length ≤ y.length := List.length_filter_le _ _
  omega

end ZpSteps

theorem lin_eval (a b N : ℕ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℕ).eval N = a * N + b := by
  simp

/-- Zipping the two classes of a list is computable in polynomial time. -/
theorem zipComputable [Fintype G] (t : G) (d : G → Bool) :
    Nonempty (TM2ComputableInPolyTime (id : List G → List G)
      (id : List (Option G × Option G) → List (Option G × Option G)) (zipFun d)) := by
  refine ⟨{
    tm := zpMachine t d
    inputAlphabet := Equiv.refl G
    outputAlphabet := Equiv.refl (Option G × Option G)
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 3
    outputsFun := fun y => ?_ }⟩
  have h : Nonempty (TM2OutputsInTime (zpMachine t d) y (some (zipFun d y))
      (4 * y.length + 3)) := by
    obtain ⟨m, hm, hm'⟩ := zp_run t d y
    exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
  have e1 : List.map (Equiv.refl G).invFun (id y) = y := by simp
  have e2 : List.map (Equiv.refl (Option G × Option G)).invFun (id (zipFun d y)) =
      zipFun d y := by simp
  rw [lin_eval]
  exact e1.symm ▸ e2.symm ▸ h.some

/-! ## Part 4. The partition machine -/

/-- The four stacks of the partition machine. -/
inductive PtK
  | inp | l | r | out
  deriving DecidableEq

instance : Fintype PtK :=
  ⟨{.inp, .l, .r, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the partition machine. -/
inductive PtL
  | rd | mr | ml
  deriving DecidableEq

instance : Fintype PtL :=
  ⟨{.rd, .mr, .ml}, fun k => by cases k <;> simp⟩

/-- The program. The input is split: symbols on which `d` holds go to `l`,
the others to `r`; then `r` and after it `l` are moved to `out`. -/
def ptProg (t : G) (d : G → Bool) : PtL → TM2.Stmt (fun _ : PtK => G) PtL (Option G)
  | .rd =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .mr)
        (.branch (fun s => d (s.getD t))
          (.push .l (fun s => s.getD t) (.goto fun _ => .rd))
          (.push .r (fun s => s.getD t) (.goto fun _ => .rd))))
  | .mr =>
    .pop .r (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .ml)
        (.push .out (fun s => s.getD t) (.goto fun _ => .mr)))
  | .ml =>
    .pop .l (fun _ o => o)
      (.branch (fun s => s.isNone) (.load (fun _ => none) .halt)
        (.push .out (fun s => s.getD t) (.goto fun _ => .ml)))

/-- The partition machine. -/
noncomputable def ptMachine [Fintype G] (t : G) (d : G → Bool) : FinTM2 where
  K := PtK
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => G
  Λ := PtL
  main := .rd
  σ := Option G
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype G)
  m := ptProg t d

/-- The four stacks, given their contents. -/
def ptStk (i l r o : List G) : PtK → List G
  | .inp => i
  | .l => l
  | .r => r
  | .out => o

theorem pt_upd_inp (i i' l r o : List G) :
    update (ptStk i l r o) .inp i' = ptStk i' l r o := by
  funext k; cases k <;> simp [ptStk]

theorem pt_upd_l (i l l' r o : List G) :
    update (ptStk i l r o) .l l' = ptStk i l' r o := by
  funext k; cases k <;> simp [ptStk]

theorem pt_upd_r (i l r r' o : List G) :
    update (ptStk i l r o) .r r' = ptStk i l r' o := by
  funext k; cases k <;> simp [ptStk]

theorem pt_upd_out (i l r o o' : List G) :
    update (ptStk i l r o) .out o' = ptStk i l r o' := by
  funext k; cases k <;> simp [ptStk]

section PtSteps

variable (t : G) (d : G → Bool)

theorem pt_step_rd_l (s : Option G) (c : G) (i l r o : List G) (h : d c = true) :
    TM2.step (ptProg t d) ⟨some .rd, s, ptStk (c :: i) l r o⟩ =
      some ⟨some .rd, some c, ptStk i (c :: l) r o⟩ := by
  simp [ptProg, ptStk, pt_upd_inp, pt_upd_l, h]

theorem pt_step_rd_r (s : Option G) (c : G) (i l r o : List G) (h : d c = false) :
    TM2.step (ptProg t d) ⟨some .rd, s, ptStk (c :: i) l r o⟩ =
      some ⟨some .rd, some c, ptStk i l (c :: r) o⟩ := by
  simp [ptProg, ptStk, pt_upd_inp, pt_upd_r, h]

theorem pt_step_rd_nil (s : Option G) (l r o : List G) :
    TM2.step (ptProg t d) ⟨some .rd, s, ptStk [] l r o⟩ =
      some ⟨some .mr, none, ptStk [] l r o⟩ := by
  simp [ptProg, ptStk, pt_upd_inp]

theorem pt_step_mr_cons (s : Option G) (c : G) (i l r o : List G) :
    TM2.step (ptProg t d) ⟨some .mr, s, ptStk i l (c :: r) o⟩ =
      some ⟨some .mr, some c, ptStk i l r (c :: o)⟩ := by
  simp [ptProg, ptStk, pt_upd_r, pt_upd_out]

theorem pt_step_mr_nil (s : Option G) (i l o : List G) :
    TM2.step (ptProg t d) ⟨some .mr, s, ptStk i l [] o⟩ =
      some ⟨some .ml, none, ptStk i l [] o⟩ := by
  simp [ptProg, ptStk, pt_upd_r]

theorem pt_step_ml_cons (s : Option G) (c : G) (i l r o : List G) :
    TM2.step (ptProg t d) ⟨some .ml, s, ptStk i (c :: l) r o⟩ =
      some ⟨some .ml, some c, ptStk i l r (c :: o)⟩ := by
  simp [ptProg, ptStk, pt_upd_l, pt_upd_out]

theorem pt_step_ml_nil (s : Option G) (i r o : List G) :
    TM2.step (ptProg t d) ⟨some .ml, s, ptStk i [] r o⟩ =
      some ⟨none, none, ptStk i [] r o⟩ := by
  simp [ptProg, ptStk, pt_upd_l]

theorem pt_rd_loop (o : List G) (y : List G) :
    ∀ (s : Option G) (l r : List G), ∃ s',
      Reach (TM2.step (ptProg t d)) y.length
        ⟨some .rd, s, ptStk y l r o⟩
        ⟨some .rd, s', ptStk [] ((y.filter d).reverse ++ l)
          ((y.filter (fun g => !d g)).reverse ++ r) o⟩ := by
  induction y with
  | nil => exact fun s l r => ⟨s, Reach.refl _ _⟩
  | cons c y ih =>
    intro s l r
    cases hc : d c with
    | true =>
      obtain ⟨s', h⟩ := ih (some c) (c :: l) r
      refine ⟨s', ?_⟩
      have h' := Reach.head (pt_step_rd_l t d s c y l r o hc) h
      simpa [hc] using h'
    | false =>
      obtain ⟨s', h⟩ := ih (some c) l (c :: r)
      refine ⟨s', ?_⟩
      have h' := Reach.head (pt_step_rd_r t d s c y l r o hc) h
      simpa [hc] using h'

theorem pt_mr_loop (i l : List G) (r : List G) :
    ∀ (s : Option G) (o : List G), ∃ s',
      Reach (TM2.step (ptProg t d)) r.length
        ⟨some .mr, s, ptStk i l r o⟩ ⟨some .mr, s', ptStk i l [] (r.reverse ++ o)⟩ := by
  induction r with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c r ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (c :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pt_step_mr_cons t d s c i l r o) h
    simpa using h'

theorem pt_ml_loop (i r : List G) (l : List G) :
    ∀ (s : Option G) (o : List G), ∃ s',
      Reach (TM2.step (ptProg t d)) l.length
        ⟨some .ml, s, ptStk i l r o⟩ ⟨some .ml, s', ptStk i [] r (l.reverse ++ o)⟩ := by
  induction l with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c l ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (c :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pt_step_ml_cons t d s c i l r o) h
    simpa using h'

/-- The function computed by the partition machine. -/
def partFun (d : G → Bool) (y : List G) : List G :=
  y.filter d ++ y.filter (fun g => !d g)

theorem pt_initList [Fintype G] (y : List G) :
    initList (ptMachine t d) y = ⟨some PtL.rd, none, ptStk y [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem pt_haltList [Fintype G] (out : List G) :
    haltList (ptMachine t d) out = ⟨none, none, ptStk [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem pt_run [Fintype G] (y : List G) :
    ∃ m ≤ 3 * y.length + 3,
      (flip bind (ptMachine t d).step)^[m] (some (initList (ptMachine t d) y)) =
        some (haltList (ptMachine t d) (partFun d y)) := by
  rw [pt_initList]
  obtain ⟨s₁, h₁⟩ := pt_rd_loop t d [] y none [] []
  rw [List.append_nil, List.append_nil] at h₁
  have t₁ := pt_step_rd_nil t d s₁ (y.filter d).reverse (y.filter (fun g => !d g)).reverse []
  obtain ⟨s₂, h₂⟩ := pt_mr_loop t d [] (y.filter d).reverse (y.filter (fun g => !d g)).reverse
    none []
  rw [List.append_nil, List.reverse_reverse, List.length_reverse] at h₂
  have t₂ := pt_step_mr_nil t d s₂ [] (y.filter d).reverse (y.filter (fun g => !d g))
  obtain ⟨s₃, h₃⟩ := pt_ml_loop t d [] [] (y.filter d).reverse none
    (y.filter (fun g => !d g))
  rw [List.reverse_reverse, List.length_reverse] at h₃
  have t₃ := pt_step_ml_nil t d s₃ [] [] (y.filter d ++ y.filter (fun g => !d g))
  have key := ((((h₁.trans (Reach.single t₁)).trans h₂).trans (Reach.single t₂)).trans h₃).trans
    (Reach.single t₃)
  have key' : (flip bind (TM2.step (ptProg t d)))^[_] (some _) = some _ := key
  refine ⟨_, ?_, key'.trans (congrArg some (pt_haltList t d (partFun d y)).symm)⟩
  have a₂ : (y.filter d).length ≤ y.length := List.length_filter_le _ _
  have a₃ : (y.filter (fun g => !d g)).length ≤ y.length := List.length_filter_le _ _
  omega

end PtSteps

/-- Stable partition of a list is computable in polynomial time. -/
theorem partComputable [Fintype G] (t : G) (d : G → Bool) :
    Nonempty (TM2ComputableInPolyTime (id : List G → List G) (id : List G → List G)
      (partFun d)) := by
  refine ⟨{
    tm := ptMachine t d
    inputAlphabet := Equiv.refl G
    outputAlphabet := Equiv.refl G
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun y => ?_ }⟩
  have h : Nonempty (TM2OutputsInTime (ptMachine t d) y (some (partFun d y))
      (3 * y.length + 3)) := by
    obtain ⟨m, hm, hm'⟩ := pt_run t d y
    exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
  have e1 : List.map (Equiv.refl G).invFun (id y) = y := by simp
  have e2 : List.map (Equiv.refl G).invFun (id (partFun d y)) = partFun d y := by simp
  rw [lin_eval]
  exact e1.symm ▸ e2.symm ▸ h.some

/-! ## Part 5. Combinators at the level of `Nonempty` -/

section Combinators

variable {α β β' γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ}

theorem ptComp (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  obtain ⟨hf⟩ := hf
  obtain ⟨hg⟩ := hg
  exact ⟨compComputableInPolyTime hf hg⟩

/-- The output may be read through another encoding with the same strings. -/
theorem ptReenc {eb' : β' → List βΓ} {f' : α → β'}
    (h : Nonempty (TM2ComputableInPolyTime ea eb f)) (he : ∀ a, eb (f a) = eb' (f' a)) :
    Nonempty (TM2ComputableInPolyTime ea eb' f') := by
  obtain ⟨M⟩ := h
  refine ⟨{ tm := M.tm
            inputAlphabet := M.inputAlphabet
            outputAlphabet := M.outputAlphabet
            time := M.time
            outputsFun := fun a => ?_ }⟩
  rw [← he a]
  exact M.outputsFun a

end Combinators

/-! ## Part 6. The transducers -/

/-- Phases of a scan of `encodeBitPair (q, false :: encodeBitsWithEnd v ++ p)`:
flag and data positions of the code of `q`, the tag bit, flag and data
positions of the code of `v`, the rest `p`, and a dead phase. -/
inductive Ph
  | q0 | q1 | w | v0 | v1 | p | x
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{.q0, .q1, .w, .v0, .v1, .p, .x}, fun k => by cases k <;> simp⟩

section Phases

variable {B : Type} (oq ov op : Bool → List B) (mark e : List B)

/-- The scanning transducer: `oq` is written for every bit of the code of
`q`, `ov` for every bit of `v`, `mark` when the code of `v` ends, `op` for
every bit of `p`. -/
def phδ : Ph → Bool → Ph × List B
  | .q0, true => (.q1, oq true)
  | .q0, false => (.w, oq false)
  | .q1, b => (.q0, oq b)
  | .w, true => (.x, [])
  | .w, false => (.v0, [])
  | .v0, true => (.v1, [])
  | .v0, false => (.p, mark)
  | .v1, b => (.v0, ov b)
  | .p, b => (.p, op b)
  | .x, _ => (.x, [])

/-- End-of-input output: `e` if the scan reached `p`. -/
def phFin : Ph → List B
  | .p => e
  | _ => []

theorem ph_p (p : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .p p = p.flatMap op ++ e := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    show op b ++ trRun (phδ oq ov op mark) (phFin e) .p p = _
    rw [ih]
    simp

theorem ph_x (t : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .x t = [] := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    show [] ++ trRun (phδ oq ov op mark) (phFin e) .x t = _
    rw [ih]
    rfl

theorem ph_v (v p : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .v0 (LTS.encodeBitsWithEnd v ++ p) =
      v.flatMap ov ++ (mark ++ (p.flatMap op ++ e)) := by
  induction v with
  | nil =>
    show mark ++ trRun (phδ oq ov op mark) (phFin e) .p p = _
    rw [ph_p]
    rfl
  | cons b v ih =>
    show [] ++ (ov b ++ trRun (phδ oq ov op mark) (phFin e) .v0 (LTS.encodeBitsWithEnd v ++ p)) = _
    rw [ih]
    simp

theorem ph_q (q rest : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .q0 (LTS.encodeBitsWithEnd q ++ rest) =
      (LTS.encodeBitsWithEnd q).flatMap oq ++
        trRun (phδ oq ov op mark) (phFin e) .w rest := by
  induction q with
  | nil =>
    show oq false ++ trRun (phδ oq ov op mark) (phFin e) .w rest = _
    simp [LTS.encodeBitsWithEnd]
  | cons b q ih =>
    show oq true ++
      (oq b ++ trRun (phδ oq ov op mark) (phFin e) .q0 (LTS.encodeBitsWithEnd q ++ rest)) = _
    rw [ih]
    simp [LTS.encodeBitsWithEnd]

theorem ph_w_false (t : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .w (false :: t) =
      trRun (phδ oq ov op mark) (phFin e) .v0 t := rfl

theorem ph_w_true (t : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .w (true :: t) = [] := by
  show [] ++ trRun (phδ oq ov op mark) (phFin e) .x t = _
  rw [ph_x]
  rfl

/-- The scan of a well-formed input. -/
theorem ph_good (q v p : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .q0
        (LTS.encodeBitPair (q, false :: (LTS.encodeBitsWithEnd v ++ p))) =
      (LTS.encodeBitsWithEnd q).flatMap oq ++ (v.flatMap ov ++ (mark ++ (p.flatMap op ++ e))) := by
  show trRun (phδ oq ov op mark) (phFin e) .q0
    (LTS.encodeBitsWithEnd q ++ false :: (LTS.encodeBitsWithEnd v ++ p)) = _
  rw [ph_q, ph_w_false, ph_v]

end Phases

theorem flatMap_single {A B : Type} (g : A → B) (l : List A) :
    l.flatMap (fun b => [g b]) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

theorem flatMap_none {A B : Type} (l : List A) :
    l.flatMap (fun _ => ([] : List B)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

/-! ### Well-formedness -/

/-- The well-formedness transducer: writes `true` when the code of `v` ends. -/
def aδ : Ph → Bool → Ph × List Bool := phδ (fun _ => []) (fun _ => []) (fun _ => []) [true]

/-- Well-formedness of the certificate, as computed. -/
def Afun (qw : List Bool × List Bool) : Bool :=
  (trRun aδ (phFin []) .q0 (LTS.encodeBitPair qw)).any id

theorem a_v (t : List Bool) :
    (trRun aδ (phFin []) .v0 t).any id = (parse t false).isSome ∧
    (trRun aδ (phFin []) .v1 t).any id = (parse t true).isSome := by
  induction t with
  | nil => exact ⟨rfl, rfl⟩
  | cons b t ih =>
    constructor
    · cases b with
      | true =>
        rw [parse_true_cons]
        exact ih.2
      | false =>
        rw [parse_false_cons]
        rfl
    · rw [parse_cons_true, Option.isSome_map]
      exact ih.1

theorem a_w (w : List Bool) :
    (trRun aδ (phFin []) .w w).any id =
      (decide (w.head? = some false) && (parse w.tail false).isSome) := by
  cases w with
  | nil => rfl
  | cons b t =>
    cases b with
    | true =>
      unfold aδ
      rw [ph_w_true]
      rfl
    | false =>
      rw [show trRun aδ (phFin []) .w (false :: t) = trRun aδ (phFin []) .v0 t from rfl,
        (a_v t).1]
      simp

theorem A_eq (q w : List Bool) :
    Afun (q, w) = (decide (w.head? = some false) && (parse w.tail false).isSome) := by
  rw [← a_w]
  show (trRun aδ (phFin []) .q0 (LTS.encodeBitsWithEnd q ++ w)).any id = _
  unfold aδ
  rw [ph_q, flatMap_none]
  rfl

/-! ### Tagging -/

/-- The tagging transducer: the code of `q` and the rest `p` are tagged
right, the decoded bits of `v` are tagged left. -/
def tagδ : Ph → Bool → Ph × List (Bool ⊕ Bool) :=
  phδ (fun b => [Sum.inr b]) (fun b => [Sum.inl b]) (fun b => [Sum.inr b]) []

/-- The tagged list. -/
def tagFun (qw : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  trRun tagδ (phFin []) .q0 (LTS.encodeBitPair qw)

/-- The pair read off the tagged list. -/
def splitFun (qw : List Bool × List Bool) : List Bool × List Bool :=
  (lf (tagFun qw), rt (tagFun qw))

theorem split_good (q v p : List Bool) :
    splitFun (q, false :: (LTS.encodeBitsWithEnd v ++ p)) = (v, LTS.encodeBitsWithEnd q ++ p) := by
  unfold splitFun tagFun tagδ
  rw [ph_good, flatMap_single, flatMap_single, flatMap_single]
  simp [lf_append, rt_append, lf_map_inl, lf_map_inr, rt_map_inl, rt_map_inr]

/-! ### Comparison layout -/

/-- From the tagged pair `(y, encodeBitsWithEnd q ++ p)` to a tagged list
whose left symbols are `encodeBitsWithEnd y ++ p` and whose right symbols are
`q`. -/
def cmpδ : Ph → Bool ⊕ Bool → Ph × List (Bool ⊕ Bool)
  | .w, .inl b => (.w, [Sum.inl true, Sum.inl b])
  | .w, .inr true => (.q1, [Sum.inl false])
  | .w, .inr false => (.p, [Sum.inl false])
  | .q0, .inr true => (.q1, [])
  | .q0, .inr false => (.p, [])
  | .q1, .inr b => (.q0, [Sum.inr b])
  | .p, .inr b => (.p, [Sum.inl b])
  | s, _ => (s, [])

/-- The comparison layout. -/
def cmpFun (yc : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  trRun cmpδ (fun _ => []) .w (encodePair yc)

theorem cmp_p (p : List Bool) :
    lf (trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = p ∧
    rt (trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = [] := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons b p ih =>
    constructor
    · show lf (Sum.inl b :: trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = _
      rw [lf_inl, ih.1]
    · show rt (Sum.inl b :: trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = _
      rw [rt_inl, ih.2]

theorem cmp_q (q p : List Bool) :
    lf (trRun cmpδ (fun _ => []) .q0
      ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = p ∧
    rt (trRun cmpδ (fun _ => []) .q0
      ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = q := by
  induction q with
  | nil => exact cmp_p p
  | cons b q ih =>
    constructor
    · show lf (Sum.inr b :: trRun cmpδ (fun _ => []) .q0
        ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = _
      rw [lf_inr, ih.1]
    · show rt (Sum.inr b :: trRun cmpδ (fun _ => []) .q0
        ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = _
      rw [rt_inr, ih.2]

theorem cmp_w (q p : List Bool) :
    lf (trRun cmpδ (fun _ => []) .w
      ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = false :: p ∧
    rt (trRun cmpδ (fun _ => []) .w
      ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = q := by
  cases q with
  | nil =>
    constructor
    · show lf (Sum.inl false :: trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = _
      rw [lf_inl, (cmp_p p).1]
    · show rt (Sum.inl false :: trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = _
      rw [rt_inl, (cmp_p p).2]
  | cons b q =>
    constructor
    · show lf (Sum.inl false :: Sum.inr b :: trRun cmpδ (fun _ => []) .q0
        ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = _
      rw [lf_inl, lf_inr, (cmp_q q p).1]
    · show rt (Sum.inl false :: Sum.inr b :: trRun cmpδ (fun _ => []) .q0
        ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = _
      rw [rt_inl, rt_inr, (cmp_q q p).2]

theorem cmp_good (y q p : List Bool) :
    lf (cmpFun (y, LTS.encodeBitsWithEnd q ++ p)) = LTS.encodeBitsWithEnd y ++ p ∧
    rt (cmpFun (y, LTS.encodeBitsWithEnd q ++ p)) = q := by
  have e : encodePair (y, LTS.encodeBitsWithEnd q ++ p) =
      y.map Sum.inl ++ ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr) := by
    simp [encodePair]
  unfold cmpFun
  rw [e]
  clear e
  induction y with
  | nil => exact cmp_w q p
  | cons b y ih =>
    constructor
    · show lf (Sum.inl true :: Sum.inl b :: trRun cmpδ (fun _ => []) .w
        (y.map Sum.inl ++ ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr))) = _
      rw [lf_inl, lf_inl, ih.1]
      rfl
    · show rt (Sum.inl true :: Sum.inl b :: trRun cmpδ (fun _ => []) .w
        (y.map Sum.inl ++ ((LTS.encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr))) = _
      rw [rt_inl, rt_inl, ih.2]

/-- The equality test, as computed: `true` when the strings differ. -/
def Bfun (f : List Bool → List Bool) (qw : List Bool × List Bool) : Bool :=
  (zipFun Sum.isLeft (cmpFun (f (splitFun qw).1, (splitFun qw).2))).any neP

theorem zipFun_any_ne (L : List (Bool ⊕ Bool)) :
    (zipFun Sum.isLeft L).any neP = decide (lf L ≠ rt L) := by
  unfold zipFun
  rw [List.any_reverse, zip_any_ne]
  rfl

theorem zipFun_any_pf (L : List (Bool ⊕ Bool)) :
    (zipFun Sum.isLeft L).any pfP = !decide (rt L <+: lf L) := by
  unfold zipFun
  rw [List.any_reverse, zip_any_pf]
  rfl

theorem B_good (f : List Bool → List Bool) (q v p : List Bool) :
    Bfun f (q, false :: (LTS.encodeBitsWithEnd v ++ p)) =
      decide (LTS.encodeBitsWithEnd (f v) ++ p ≠ q) := by
  unfold Bfun
  rw [zipFun_any_ne, split_good, (cmp_good (f v) q p).1, (cmp_good (f v) q p).2]

/-! ### The prefix test -/

/-- The transducer for the prefix test: the bits of `v` tagged left, then
the bits of `p` and a final `true` tagged right. -/
def cδ : Ph → Bool → Ph × List (Bool ⊕ Bool) :=
  phδ (fun _ => []) (fun b => [Sum.inl b]) (fun b => [Sum.inr b]) []

/-- The prefix test, as computed: `true` when the test fails. -/
def Cfun (qw : List Bool × List Bool) : Bool :=
  (zipFun Sum.isLeft (trRun cδ (phFin [Sum.inr true]) .q0 (LTS.encodeBitPair qw))).any pfP

theorem C_good (q v p : List Bool) :
    Cfun (q, false :: (LTS.encodeBitsWithEnd v ++ p)) = !decide ((p ++ [true]) <+: v) := by
  unfold Cfun cδ
  rw [zipFun_any_pf, ph_good, flatMap_none, flatMap_single, flatMap_single]
  simp [lf_append, rt_append, lf_map_inl, lf_map_inr, rt_map_inl, rt_map_inr, lf_nil, rt_nil,
    lf_inr, rt_inr]

/-! ## Part 7. Assembly -/

theorem A_computable :
    Nonempty (TM2ComputableInPolyTime LTS.encodeBitPair encodeBool Afun) :=
  ptComp ⟨transducerComputable LTS.encodeBitPair aδ (phFin []) .q0⟩
    ⟨anyComputableInPolyTime (id : List Bool → List Bool) id⟩

theorem C_computable :
    Nonempty (TM2ComputableInPolyTime LTS.encodeBitPair encodeBool Cfun) :=
  ptComp (ptComp ⟨transducerComputable LTS.encodeBitPair cδ (phFin [Sum.inr true]) .q0⟩
    (zipComputable (Sum.inl false) Sum.isLeft))
    ⟨anyComputableInPolyTime
      (id : List (Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool)) → _) pfP⟩

theorem split_computable :
    Nonempty (TM2ComputableInPolyTime LTS.encodeBitPair encodePair splitFun) := by
  have h := ptComp ⟨transducerComputable LTS.encodeBitPair tagδ (phFin []) .q0⟩
    (partComputable (Sum.inl false : Bool ⊕ Bool) Sum.isLeft)
  refine ptReenc h (fun a => ?_)
  show partFun Sum.isLeft (tagFun a) = encodePair (splitFun a)
  unfold partFun
  rw [filter_left, filter_right]
  rfl

theorem B_computable (f : List Bool → List Bool)
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) :
    Nonempty (TM2ComputableInPolyTime LTS.encodeBitPair encodeBool (Bfun f)) := by
  obtain ⟨hf⟩ := hf
  have hf' : TM2ComputableInPolyTime encodeBits encodeBits f := hf
  exact ptComp (ptComp (ptComp (ptComp split_computable ⟨pairMapComputableInPolyTime hf'⟩)
    ⟨transducerComputable encodePair cmpδ (fun _ => []) .w⟩)
    (zipComputable (Sum.inl false) Sum.isLeft))
    ⟨anyComputableInPolyTime
      (id : List (Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool)) → _) neP⟩

/-- The verifier of the step, written with the three computed tests. -/
theorem verifier_eq (f : List Bool → List Bool) (qw : List Bool × List Bool) :
    (decide (qw.2.head? = some false) &&
      (parse qw.2.tail false).any (fun r =>
        decide (qw.1 = LTS.encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))) =
      (Afun qw && (!Bfun f qw && !Cfun qw)) := by
  obtain ⟨q, w⟩ := qw
  rw [A_eq]
  cases hp : parse w.tail false with
  | none => simp
  | some r =>
    obtain ⟨v, p⟩ := r
    cases w with
    | nil => rfl
    | cons a t =>
      cases a with
      | true => rfl
      | false =>
        have ht : t = LTS.encodeBitsWithEnd v ++ p := (parse_sound t v p).1 hp
        subst ht
        rw [B_good, C_good]
        have hc : (LTS.encodeBitsWithEnd (f v) ++ p = q) ↔
            (q = LTS.encodeBitsWithEnd (f v) ++ p) := eq_comm
        by_cases h₁ : q = LTS.encodeBitsWithEnd (f v) ++ p <;>
          by_cases h₂ : (p ++ [true]) <+: v <;>
          simp [LTS.encodeBitPair, hc, h₁, h₂]

theorem main (f : List Bool → List Bool)
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) :
    LTS.IsPolyTimeVerifier (fun qw =>
      decide (qw.2.head? = some false) &&
      (parse qw.2.tail false).any (fun r =>
        decide (qw.1 = LTS.encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))) := by
  obtain ⟨hA⟩ := A_computable
  obtain ⟨hB⟩ := B_computable f hf
  obtain ⟨hC⟩ := C_computable
  have h := bothComputableInPolyTime (fun a b => a && b) hA
    (bothComputableInPolyTime (fun a b => !a && !b) hB hC)
  have e : (fun qw : List Bool × List Bool =>
      decide (qw.2.head? = some false) &&
      (parse qw.2.tail false).any (fun r =>
        decide (qw.1 = LTS.encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))) =
      fun qw => Afun qw && (!Bfun f qw && !Cfun qw) := funext (verifier_eq f)
  rw [e]
  exact ⟨h⟩

end LTSRone

namespace LTS

/-- Step `opg-p-vs-np.R1.H2.R1.H2` of the upstream decomposition. -/
theorem R1_H2_R1_H2 :
    let parse : List Bool → Bool → Option (List Bool × List Bool) :=
      List.rec (fun _ => none) (fun b t rest data =>
        if data then (rest false).map (fun r => (b :: r.1, r.2))
        else if b then rest true else some ([], t))
    ∀ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id f) →
      IsPolyTimeVerifier (fun qw =>
        decide (qw.2.head? = some false) &&
        (parse qw.2.tail false).any (fun r =>
          decide (qw.1 = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))) := by
  intro parse f hf
  exact LTSRone.main f hf

end LTS

#print axioms LTS.R1_H2_R1_H2

end PvsNpCertificates
