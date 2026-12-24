module

public import PvsNpCertificates.DiagonalUpper
public import PvsNpCertificates.Universal
import Mathlib.Tactic

/-!
# Left to Solve, problem `opg-p-vs-np`: step `R3.H3` and the bridge to `Statement.lean`

## Provenance

The public project Left to Solve (repository `lefttosolve2/open-math-agents`,
file `statements/opg-p-vs-np.lean`, statement credited upstream to @Ciphore)
states the P versus NP question in namespace `OMA.S_opg_p_vs_np` with six
definitions and one open theorem. The namespace `LTS` below contains copies of
the six definitions (`encodeBitsWithEnd`, `encodeBitPair`,
`IsPolyTimeDecision`, `IsPolyTimeVerifier`, `PClass`, `NPClass`); they are
copies, with only the namespace changed. The open
upstream theorem (`PClass ≠ NPClass`, upstream left without proof) is NOT
copied and is NOT proved here; neither is its negation.

## What is proved

1. `LTS.R3_H3`, the upstream reduction step `opg-p-vs-np.R3.H3`:

       ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTimeDecision D →
         (fun x : List Bool =>
             D (encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true)) ∈
           {L : List Bool → Bool |
             ∃ (q : Polynomial ℕ) (c : Turing.TM2ComputableInTime id encodeBool L),
               ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}

   In words: padding the self-delimited input with exactly `2 ^ p(|x|)`
   symbols `true` and then running a polynomial-time decider yields a function
   decided by a machine within `2 ^ q(n)` steps, for some polynomial `q`. This
   is a padding construction; it relativizes and does not bear on whether the
   upstream theorem holds.

2. The bridge to this repository's classes:

       theorem lts_PClass_iff (L : List Bool → Bool) :
           L ∈ LTS.PClass ↔ InP {x | L x = true}
       theorem lts_NPClass_iff (L : List Bool → Bool) :
           L ∈ LTS.NPClass ↔ InNP {x | L x = true}
       theorem lts_PClass_subset_NPClass : LTS.PClass ⊆ LTS.NPClass
       theorem lts_main_iff : LTS.PClass ≠ LTS.NPClass ↔ PNeNP
       theorem lts_main_iff_not_inP_U :
           LTS.PClass ≠ LTS.NPClass ↔ ¬ InP Universal.U

   The last two are equivalences between unproved statements.

## Construction for `R3_H3`

The decider is a composition of four machines
(`DiagonalUpper.ComputesWithin.comp`):

1. `Universal.padPoly`: `x ↦ none ^ p(|x|) ++ x.map some`, polynomial time;
2. the selective doubling machine `pdMachine`, written here by hand on the
   model of `DiagonalUpper.expMachine`: it computes
   `pdFun t d y = y.filter (¬ d) ++ t ^ (2 ^ (y.countP d))` within
   `4 * 2 ^ n + 4 n + 4` steps (`pd_run`); a unary counter is doubled once for
   every input symbol on which `d` holds, the other symbols are kept, and at
   the end the counter is moved to the output stack before the kept symbols,
   so that the kept symbols come first. With `d = Option.isNone` this turns
   the output of stage 1 into `x.map some ++ none ^ (2 ^ p(|x|))`;
3. the finite-state transducer `finδ` (`Universal.transducerComputable`),
   which writes `encodeBitsWithEnd x ++ true ^ (2 ^ p(|x|))` (`fin_eq`);
4. the given polynomial-time machine for `D`.

Time bounds are tracked with `ExpPoly T := ∃ q, ∀ n, T n ≤ 2 ^ q.eval n`,
which is closed under sums, products, powers and substitution into a
polynomial (`expPoly_eval`).

## Construction for the bridge

`LTS.IsPolyTimeDecision` is the machine condition of `InP` (`encodeBits` is
the identity). For the verifier classes the two pair encodings are translated
into each other by finite-state transducers (`toBitδ`, `ofBitδ`), which
compute the identity on pairs between the two encodings (`recode`), and the
verifier is composed with the translation (`compComputableInPolyTime`).
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-! ## Copies of the upstream definitions

Copied from `lefttosolve2/open-math-agents`, `statements/opg-p-vs-np.lean`
(namespace `OMA.S_opg_p_vs_np`, statement credited upstream to @Ciphore).
These are copies; only the namespace differs. -/

namespace LTS

/-- Self-delimiting binary encoding of a bitstring. -/
def encodeBitsWithEnd : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: encodeBitsWithEnd l

/-- Encode a pair of bitstrings as one bitstring. -/
def encodeBitPair (x : List Bool × List Bool) : List Bool :=
  encodeBitsWithEnd x.1 ++ x.2

/-- A bitstring decision problem computable in polynomial time. -/
def IsPolyTimeDecision (L : List Bool → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime id encodeBool L)

/-- A bitstring verifier relation computable in polynomial time. -/
def IsPolyTimeVerifier (R : List Bool × List Bool → Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime encodeBitPair encodeBool R)

/-- The deterministic polynomial-time decision class. -/
def PClass : Set (List Bool → Bool) := {L | IsPolyTimeDecision L}

/-- The nondeterministic polynomial-time decision class, using polynomially bounded witnesses. -/
def NPClass : Set (List Bool → Bool) :=
  {L | ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    IsPolyTimeVerifier R ∧ ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)}

end LTS

namespace LTSAux

open _root_.PvsNpCertificates.Composition Universal DiagonalUpper StateTransition Function
  SingleTapeToStack

/-! ## Part 1. Functions bounded by two to a polynomial -/

/-- Bounded by `2 ^ q n` for some polynomial `q`. -/
def ExpPoly (T : ℕ → ℕ) : Prop := ∃ q : Polynomial ℕ, ∀ n, T n ≤ 2 ^ q.eval n

theorem expPoly_of_le {T T' : ℕ → ℕ} (h : ExpPoly T) (hT : ∀ n, T' n ≤ T n) : ExpPoly T' := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, fun n => le_trans (hT n) (hq n)⟩

theorem expPoly_const (c : ℕ) : ExpPoly (fun _ => c) :=
  ⟨Polynomial.C c, fun _ => by
    rw [Polynomial.eval_C]
    exact le_of_lt Nat.lt_two_pow_self⟩

theorem expPoly_id : ExpPoly (fun n => n) :=
  ⟨Polynomial.X, fun n => by
    rw [Polynomial.eval_X]
    exact le_of_lt Nat.lt_two_pow_self⟩

theorem expPoly_two_pow (p : Polynomial ℕ) : ExpPoly (fun n => 2 ^ p.eval n) :=
  ⟨p, fun _ => le_rfl⟩

theorem expPoly_add {T T' : ℕ → ℕ} (h : ExpPoly T) (h' : ExpPoly T') :
    ExpPoly (fun n => T n + T' n) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  refine ⟨q + q' + Polynomial.C 1, fun n => ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C, pow_succ]
  have a₁ : 2 ^ q.eval n ≤ 2 ^ (q.eval n + q'.eval n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have a₂ : 2 ^ q'.eval n ≤ 2 ^ (q.eval n + q'.eval n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  have a₃ := hq n
  have a₄ := hq' n
  show T n + T' n ≤ 2 ^ (q.eval n + q'.eval n) * 2
  omega

theorem expPoly_mul {T T' : ℕ → ℕ} (h : ExpPoly T) (h' : ExpPoly T') :
    ExpPoly (fun n => T n * T' n) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  refine ⟨q + q', fun n => ?_⟩
  rw [Polynomial.eval_add, pow_add]
  exact Nat.mul_le_mul (hq n) (hq' n)

theorem expPoly_pow {T : ℕ → ℕ} (h : ExpPoly T) (k : ℕ) : ExpPoly (fun n => T n ^ k) := by
  induction k with
  | zero => exact expPoly_of_le (expPoly_const 1) (fun n => by rw [pow_zero])
  | succ k ih => exact expPoly_of_le (expPoly_mul ih h) (fun n => by rw [pow_succ])

/-- A polynomial of a function bounded by `2 ^ poly` is bounded by `2 ^ poly`. -/
theorem expPoly_eval (r : Polynomial ℕ) {T : ℕ → ℕ} (h : ExpPoly T) :
    ExpPoly (fun n => r.eval (T n)) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    exact expPoly_of_le (expPoly_add hp hq) (fun n => by rw [Polynomial.eval_add])
  | monomial k a =>
    exact expPoly_of_le (expPoly_mul (expPoly_const a) (expPoly_pow h k))
      (fun n => by rw [Polynomial.eval_monomial])

/-- Computed within `2 ^ poly` steps. -/
def ExpComputes {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Prop :=
  ∃ T : ℕ → ℕ, ExpPoly T ∧ ComputesWithin ea eb f T

/-- Sequential composition, when the intermediate length and the second time
bound at that length are bounded by `2 ^ poly`. -/
theorem expComputes_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ} {T₂ : ℕ → ℕ}
    (hf : ExpComputes ea eb f) (hg : ComputesWithin eb ec g T₂) (hT₂ : Monotone T₂)
    (ℓ : ℕ → ℕ) (hℓ : ∀ a, (eb (f a)).length ≤ ℓ (ea a).length) (hℓE : ExpPoly ℓ)
    (hTE : ExpPoly (fun n => T₂ (ℓ n))) : ExpComputes ea ec (g ∘ f) := by
  obtain ⟨T₁, hT₁, hf'⟩ := hf
  exact ⟨_, expPoly_add hTE (expPoly_add (expPoly_const 1) (expPoly_add hℓE
    (expPoly_add (expPoly_const 1) (expPoly_add hℓE hT₁)))), hf'.comp hg hT₂ ℓ hℓ⟩

/-! ## Part 2. The selective doubling machine -/

/-- The five stacks of the machine. -/
inductive PdK
  | inp | xs | a | b | out
  deriving DecidableEq

instance : Fintype PdK :=
  ⟨{.inp, .xs, .a, .b, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the machine. -/
inductive PdL
  | init | rd | dbl | mv | tk | fl
  deriving DecidableEq

instance : Fintype PdL :=
  ⟨{.init, .rd, .dbl, .mv, .tk, .fl}, fun k => by cases k <;> simp⟩

variable {G : Type}

/-- The function computed by the machine: the symbols of the input on which
`d` is false, in order, followed by `2 ^ k` ticks `t`, where `k` is the number
of input symbols on which `d` is true. -/
def pdFun (t : G) (d : G → Bool) (y : List G) : List G :=
  y.filter (fun g => !d g) ++ List.replicate (2 ^ y.countP d) t

/-- The program. Stack `a` holds a unary counter, starting at one and doubled
(through stack `b`) for every input symbol on which `d` is true; the other
input symbols are moved to `xs`. At the end of the input the counter is moved
to `out` and then `xs` is moved on top of it. The internal state is the last
symbol read. -/
def pdProg (t : G) (d : G → Bool) : PdL → TM2.Stmt (fun _ : PdK => G) PdL (Option G)
  | .init => .push .a (fun _ => t) (.goto fun _ => .rd)
  | .rd =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .tk)
        (.branch (fun s => d (s.getD t)) (.goto fun _ => .dbl)
          (.push .xs (fun s => s.getD t) (.goto fun _ => .rd))))
  | .dbl =>
    .pop .a (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .mv)
        (.push .b (fun _ => t) (.push .b (fun _ => t) (.goto fun _ => .dbl))))
  | .mv =>
    .pop .b (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .rd)
        (.push .a (fun _ => t) (.goto fun _ => .mv)))
  | .tk =>
    .pop .a (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .fl)
        (.push .out (fun _ => t) (.goto fun _ => .tk)))
  | .fl =>
    .pop .xs (fun _ o => o)
      (.branch (fun s => s.isNone) (.load (fun _ => none) .halt)
        (.push .out (fun s => s.getD t) (.goto fun _ => .fl)))

/-- The selective doubling machine. -/
noncomputable def pdMachine [Fintype G] (t : G) (d : G → Bool) : FinTM2 where
  K := PdK
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => G
  Λ := PdL
  main := .init
  σ := Option G
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype G)
  m := pdProg t d

/-- The five stacks, given their contents. -/
def pdStk (i x a b o : List G) : PdK → List G
  | .inp => i
  | .xs => x
  | .a => a
  | .b => b
  | .out => o

theorem pd_upd_inp (i i' x a b o : List G) :
    update (pdStk i x a b o) .inp i' = pdStk i' x a b o := by
  funext k; cases k <;> simp [pdStk]

theorem pd_upd_xs (i x x' a b o : List G) :
    update (pdStk i x a b o) .xs x' = pdStk i x' a b o := by
  funext k; cases k <;> simp [pdStk]

theorem pd_upd_a (i x a a' b o : List G) :
    update (pdStk i x a b o) .a a' = pdStk i x a' b o := by
  funext k; cases k <;> simp [pdStk]

theorem pd_upd_b (i x a b b' o : List G) :
    update (pdStk i x a b o) .b b' = pdStk i x a b' o := by
  funext k; cases k <;> simp [pdStk]

theorem pd_upd_out (i x a b o o' : List G) :
    update (pdStk i x a b o) .out o' = pdStk i x a b o' := by
  funext k; cases k <;> simp [pdStk]

section Steps

variable (t : G) (d : G → Bool)

theorem pd_step_init (s : Option G) (i x a b o : List G) :
    TM2.step (pdProg t d) ⟨some .init, s, pdStk i x a b o⟩ =
      some ⟨some .rd, s, pdStk i x (t :: a) b o⟩ := by
  simp [pdProg, pdStk, pd_upd_a]

theorem pd_step_rd_nil (s : Option G) (x a b o : List G) :
    TM2.step (pdProg t d) ⟨some .rd, s, pdStk [] x a b o⟩ =
      some ⟨some .tk, none, pdStk [] x a b o⟩ := by
  simp [pdProg, pdStk, pd_upd_inp]

theorem pd_step_rd_dbl (s : Option G) (i x a b o : List G) (c : G) (h : d c = true) :
    TM2.step (pdProg t d) ⟨some .rd, s, pdStk (c :: i) x a b o⟩ =
      some ⟨some .dbl, some c, pdStk i x a b o⟩ := by
  simp [pdProg, pdStk, pd_upd_inp, h]

theorem pd_step_rd_keep (s : Option G) (i x a b o : List G) (c : G) (h : d c = false) :
    TM2.step (pdProg t d) ⟨some .rd, s, pdStk (c :: i) x a b o⟩ =
      some ⟨some .rd, some c, pdStk i (c :: x) a b o⟩ := by
  simp [pdProg, pdStk, pd_upd_inp, pd_upd_xs, h]

theorem pd_step_dbl_cons (s : Option G) (i x a b o : List G) (c : G) :
    TM2.step (pdProg t d) ⟨some .dbl, s, pdStk i x (c :: a) b o⟩ =
      some ⟨some .dbl, some c, pdStk i x a (t :: t :: b) o⟩ := by
  simp [pdProg, pdStk, pd_upd_a, pd_upd_b]

theorem pd_step_dbl_nil (s : Option G) (i x b o : List G) :
    TM2.step (pdProg t d) ⟨some .dbl, s, pdStk i x [] b o⟩ =
      some ⟨some .mv, none, pdStk i x [] b o⟩ := by
  simp [pdProg, pdStk, pd_upd_a]

theorem pd_step_mv_cons (s : Option G) (i x a b o : List G) (c : G) :
    TM2.step (pdProg t d) ⟨some .mv, s, pdStk i x a (c :: b) o⟩ =
      some ⟨some .mv, some c, pdStk i x (t :: a) b o⟩ := by
  simp [pdProg, pdStk, pd_upd_a, pd_upd_b]

theorem pd_step_mv_nil (s : Option G) (i x a o : List G) :
    TM2.step (pdProg t d) ⟨some .mv, s, pdStk i x a [] o⟩ =
      some ⟨some .rd, none, pdStk i x a [] o⟩ := by
  simp [pdProg, pdStk, pd_upd_b]

theorem pd_step_tk_cons (s : Option G) (i x a b o : List G) (c : G) :
    TM2.step (pdProg t d) ⟨some .tk, s, pdStk i x (c :: a) b o⟩ =
      some ⟨some .tk, some c, pdStk i x a b (t :: o)⟩ := by
  simp [pdProg, pdStk, pd_upd_a, pd_upd_out]

theorem pd_step_tk_nil (s : Option G) (i x b o : List G) :
    TM2.step (pdProg t d) ⟨some .tk, s, pdStk i x [] b o⟩ =
      some ⟨some .fl, none, pdStk i x [] b o⟩ := by
  simp [pdProg, pdStk, pd_upd_a]

theorem pd_step_fl_cons (s : Option G) (i x a b o : List G) (c : G) :
    TM2.step (pdProg t d) ⟨some .fl, s, pdStk i (c :: x) a b o⟩ =
      some ⟨some .fl, some c, pdStk i x a b (c :: o)⟩ := by
  simp [pdProg, pdStk, pd_upd_xs, pd_upd_out]

theorem pd_step_fl_nil (s : Option G) (i a b o : List G) :
    TM2.step (pdProg t d) ⟨some .fl, s, pdStk i [] a b o⟩ =
      some ⟨none, none, pdStk i [] a b o⟩ := by
  simp [pdProg, pdStk, pd_upd_xs]

/-! ### Loops -/

theorem pd_dbl_loop (i x o : List G) (al : List G) :
    ∀ (s : Option G) (b : List G), ∃ s',
      Reach (TM2.step (pdProg t d)) al.length
        ⟨some .dbl, s, pdStk i x al b o⟩
        ⟨some .dbl, s', pdStk i x [] (List.replicate (2 * al.length) t ++ b) o⟩ := by
  induction al with
  | nil => exact fun s b => ⟨s, Reach.refl _ _⟩
  | cons c al ih =>
    intro s b
    obtain ⟨s', h⟩ := ih (some c) (t :: t :: b)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pd_step_dbl_cons t d s i x al b o c) h
    have e : List.replicate (2 * al.length) t ++ t :: t :: b =
        List.replicate (2 * (c :: al).length) t ++ b := by
      rw [List.length_cons, Nat.mul_succ, List.replicate_add, List.append_assoc]
      rfl
    rw [e] at h'
    exact h'

theorem pd_mv_loop (i x o : List G) (bl : List G) :
    ∀ (s : Option G) (a : List G), ∃ s',
      Reach (TM2.step (pdProg t d)) bl.length
        ⟨some .mv, s, pdStk i x a bl o⟩
        ⟨some .mv, s', pdStk i x (List.replicate bl.length t ++ a) [] o⟩ := by
  induction bl with
  | nil => exact fun s a => ⟨s, Reach.refl _ _⟩
  | cons c bl ih =>
    intro s a
    obtain ⟨s', h⟩ := ih (some c) (t :: a)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pd_step_mv_cons t d s i x a bl o c) h
    have e : List.replicate bl.length t ++ t :: a =
        List.replicate (c :: bl).length t ++ a := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]
      rfl
    rw [e] at h'
    exact h'

/-- One doubling round: read a symbol on which `d` is true and double the counter. -/
theorem pd_round (s : Option G) (i x o : List G) (c : G) (hc : d c = true) (v : ℕ) :
    ∃ s', Reach (TM2.step (pdProg t d)) (3 * v + 3)
      ⟨some .rd, s, pdStk (c :: i) x (List.replicate v t) [] o⟩
      ⟨some .rd, s', pdStk i x (List.replicate (2 * v) t) [] o⟩ := by
  have s₁ := pd_step_rd_dbl t d s i x (List.replicate v t) [] o c hc
  obtain ⟨s₂, h₂⟩ := pd_dbl_loop t d i x o (List.replicate v t) (some c) []
  rw [List.length_replicate, List.append_nil] at h₂
  have s₃ := pd_step_dbl_nil t d s₂ i x (List.replicate (2 * v) t) o
  obtain ⟨s₄, h₄⟩ := pd_mv_loop t d i x o (List.replicate (2 * v) t) none []
  rw [List.length_replicate, List.append_nil] at h₄
  have s₅ := pd_step_mv_nil t d s₄ i x (List.replicate (2 * v) t) o
  have key := ((((Reach.single s₁).trans h₂).trans (Reach.single s₃)).trans h₄).trans
    (Reach.single s₅)
  have e : 1 + v + 1 + 2 * v + 1 = 3 * v + 3 := by omega
  rw [e] at key
  exact ⟨none, key⟩

theorem pd_rd_loop (o : List G) (r : List G) :
    ∀ (s : Option G) (x : List G) (v : ℕ), ∃ s' m,
      m + 3 * v ≤ 3 * (v * 2 ^ r.countP d) + 3 * r.length ∧
      Reach (TM2.step (pdProg t d)) m
        ⟨some .rd, s, pdStk r x (List.replicate v t) [] o⟩
        ⟨some .rd, s', pdStk [] ((r.filter (fun g => !d g)).reverse ++ x)
          (List.replicate (v * 2 ^ r.countP d) t) [] o⟩ := by
  induction r with
  | nil =>
    intro s x v
    refine ⟨s, 0, by simp, ?_⟩
    simpa using Reach.refl (TM2.step (pdProg t d))
      (⟨some .rd, s, pdStk [] x (List.replicate v t) [] o⟩ : TM2.Cfg _ _ _)
  | cons c r ih =>
    intro s x v
    cases hc : d c with
    | true =>
      obtain ⟨s₁, h₁⟩ := pd_round t d s r x o c hc v
      obtain ⟨s₂, m, hm, h₂⟩ := ih s₁ x (2 * v)
      have e₁ : ((c :: r).filter (fun g => !d g)) = r.filter (fun g => !d g) := by
        simp [hc]
      have e₂ : (c :: r).countP d = r.countP d + 1 := by simp [hc]
      have e₃ : 2 * v * 2 ^ r.countP d = v * 2 ^ (r.countP d + 1) := by
        rw [pow_succ]
        ring
      rw [e₁, e₂]
      refine ⟨s₂, 3 * v + 3 + m, ?_, ?_⟩
      · rw [e₃] at hm
        rw [List.length_cons]
        omega
      · have key := h₁.trans h₂
        rw [e₃] at key
        exact key
    | false =>
      have h₁ := pd_step_rd_keep t d s r x (List.replicate v t) [] o c hc
      obtain ⟨s₂, m, hm, h₂⟩ := ih (some c) (c :: x) v
      have e₁ : ((c :: r).filter (fun g => !d g)).reverse ++ x =
          (r.filter (fun g => !d g)).reverse ++ c :: x := by
        simp [hc]
      have e₂ : (c :: r).countP d = r.countP d := by simp [hc]
      rw [e₁, e₂]
      refine ⟨s₂, m + 1, ?_, Reach.head h₁ h₂⟩
      rw [List.length_cons]
      omega

theorem pd_tk_loop (i x b : List G) (al : List G) :
    ∀ (s : Option G) (o : List G), ∃ s',
      Reach (TM2.step (pdProg t d)) al.length
        ⟨some .tk, s, pdStk i x al b o⟩
        ⟨some .tk, s', pdStk i x [] b (List.replicate al.length t ++ o)⟩ := by
  induction al with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c al ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (t :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pd_step_tk_cons t d s i x al b o c) h
    have e : List.replicate al.length t ++ t :: o =
        List.replicate (c :: al).length t ++ o := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]
      rfl
    rw [e] at h'
    exact h'

theorem pd_fl_loop (i a b : List G) (xl : List G) :
    ∀ (s : Option G) (o : List G), ∃ s',
      Reach (TM2.step (pdProg t d)) xl.length
        ⟨some .fl, s, pdStk i xl a b o⟩
        ⟨some .fl, s', pdStk i [] a b (xl.reverse ++ o)⟩ := by
  induction xl with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c xl ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (c :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pd_step_fl_cons t d s i xl a b o c) h
    simpa using h'

/-! ### The whole run -/

theorem pd_initList [Fintype G] (l : List G) :
    initList (pdMachine t d) l = ⟨some PdL.init, none, pdStk l [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem pd_haltList [Fintype G] (out : List G) :
    haltList (pdMachine t d) out = ⟨none, none, pdStk [] [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- The machine computes `pdFun` within `4 * 2 ^ n + 4 n + 4` steps on inputs
of length `n`. -/
theorem pd_run [Fintype G] (y : List G) :
    ∃ m ≤ 4 * 2 ^ y.length + 4 * y.length + 4,
      (flip bind (pdMachine t d).step)^[m] (some (initList (pdMachine t d) y)) =
        some (haltList (pdMachine t d) (pdFun t d y)) := by
  rw [pd_initList]
  have t₀ : TM2.step (pdProg t d) ⟨some .init, none, pdStk y [] [] [] []⟩ =
      some ⟨some .rd, none, pdStk y [] (List.replicate 1 t) [] []⟩ :=
    pd_step_init t d none y [] [] [] []
  obtain ⟨s₁, m, hm, h₁⟩ := pd_rd_loop t d [] y none [] 1
  rw [List.append_nil, Nat.one_mul] at h₁
  rw [Nat.one_mul] at hm
  have hE : 2 ^ y.countP d ≤ 2 ^ y.length :=
    Nat.pow_le_pow_right (by norm_num) List.countP_le_length
  have hF : (y.filter (fun g => !d g)).length ≤ y.length := List.length_filter_le _ _
  generalize hEd : 2 ^ y.countP d = E at h₁ hm hE
  generalize hFd : y.filter (fun g => !d g) = F at h₁ hF
  have t₁ := pd_step_rd_nil t d s₁ F.reverse (List.replicate E t) [] []
  obtain ⟨s₂, h₂⟩ := pd_tk_loop t d [] F.reverse [] (List.replicate E t) none []
  rw [List.length_replicate, List.append_nil] at h₂
  have t₂ := pd_step_tk_nil t d s₂ [] F.reverse [] (List.replicate E t)
  obtain ⟨s₃, h₃⟩ := pd_fl_loop t d [] [] [] F.reverse none (List.replicate E t)
  rw [List.reverse_reverse, List.length_reverse] at h₃
  have t₃ := pd_step_fl_nil t d s₃ [] [] [] (F ++ List.replicate E t)
  have key := ((((((Reach.single t₀).trans h₁).trans (Reach.single t₁)).trans h₂).trans
    (Reach.single t₂)).trans h₃).trans (Reach.single t₃)
  have eF : F ++ List.replicate E t = pdFun t d y := by
    rw [← hFd, ← hEd]
    rfl
  rw [eF] at key
  have key' : (flip bind (TM2.step (pdProg t d)))^[_] (some _) = some _ := key
  refine ⟨_, ?_, key'.trans (congrArg some (pd_haltList t d (pdFun t d y)).symm)⟩
  omega

end Steps

/-- `pdFun` is computed within `4 * 2 ^ n + 4 n + 4` steps. -/
theorem pdComputes [Fintype G] (t : G) (d : G → Bool) :
    ComputesWithin (id : List G → List G) (id : List G → List G) (pdFun t d)
      (fun n => 4 * 2 ^ n + 4 * n + 4) := by
  refine ⟨{ tm := pdMachine t d
            inputAlphabet := Equiv.refl G
            outputAlphabet := Equiv.refl G
            time := fun n => 4 * 2 ^ n + 4 * n + 4
            outputsFun := fun y => ?_ }, fun _ => le_rfl⟩
  have h : Nonempty (TM2OutputsInTime (pdMachine t d) y (some (pdFun t d y))
      (4 * 2 ^ y.length + 4 * y.length + 4)) := by
    obtain ⟨m, hm, hm'⟩ := pd_run t d y
    exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
  have e1 : List.map (Equiv.refl G).invFun (id y) = y := by simp
  have e2 : List.map (Equiv.refl G).invFun (id (pdFun t d y)) = pdFun t d y := by simp
  show TM2OutputsInTime (pdMachine t d) (List.map (Equiv.refl G).invFun (id y))
    (some (List.map (Equiv.refl G).invFun (id (pdFun t d y))))
    (4 * 2 ^ y.length + 4 * y.length + 4)
  exact e1.symm ▸ e2.symm ▸ h.some

theorem pd_time_mono : Monotone (fun n : ℕ => 4 * 2 ^ n + 4 * n + 4) := by
  intro a b h
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  show 4 * 2 ^ a + 4 * a + 4 ≤ 4 * 2 ^ b + 4 * b + 4
  omega

/-! ## Part 3. The padded input -/

/-- The polynomial padding of `Universal.padPoly`. -/
def padF (p : Polynomial ℕ) (x : List Bool) : List (Option Bool) :=
  List.replicate (p.eval x.length) none ++ x.map some

theorem pdFun_padF (p : Polynomial ℕ) (x : List Bool) :
    pdFun (none : Option Bool) Option.isNone (padF p x) =
      x.map some ++ List.replicate (2 ^ p.eval x.length) none := by
  have h₁ : ∀ N : ℕ, (List.replicate N (none : Option Bool) ++ x.map some).filter
      (fun g => !Option.isNone g) = x.map some := by
    intro N
    induction N with
    | zero =>
      induction x with
      | nil => rfl
      | cons b x ih => simpa using ih
    | succ N ih => simpa [List.replicate_succ] using ih
  have h₂ : ∀ N : ℕ, (List.replicate N (none : Option Bool) ++ x.map some).countP
      Option.isNone = N := by
    intro N
    induction N with
    | zero =>
      induction x with
      | nil => rfl
      | cons b x ih => simp
    | succ N ih => simpa [List.replicate_succ] using ih
  unfold pdFun padF
  rw [h₁, h₂]

/-- The final transducer: a tagged bit `some b` is written `true, b`; the
first tick closes the self-delimiting code with `false` and is written `true`;
every later tick is written `true`. The state records whether a tick was seen. -/
def finδ (s : Bool) : Option Bool → Bool × List Bool
  | some b => (s, [true, b])
  | none => (true, if s then [true] else [false, true])

/-- End-of-input output of the final transducer. -/
def finFin (s : Bool) : List Bool := if s then [] else [false]

theorem fin_ticks (N : ℕ) :
    trRun finδ finFin true (List.replicate N none) = List.replicate N true := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show [true] ++ trRun finδ finFin true (List.replicate N none) = _
    rw [ih]
    rfl

theorem fin_eq (N : ℕ) (x : List Bool) :
    trRun finδ finFin false (x.map some ++ List.replicate N none) =
      LTS.encodeBitsWithEnd x ++ List.replicate N true := by
  induction x with
  | nil =>
    cases N with
    | zero => rfl
    | succ N =>
      show [false, true] ++ trRun finδ finFin true (List.replicate N none) = _
      rw [fin_ticks]
      rfl
  | cons b x ih =>
    show [true, b] ++ trRun finδ finFin false (x.map some ++ List.replicate N none) = _
    rw [ih]
    rfl

/-- The padded input of the step. -/
def padG (p : Polynomial ℕ) (x : List Bool) : List Bool :=
  LTS.encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true

theorem encodeBitsWithEnd_length (x : List Bool) :
    (LTS.encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    show (LTS.encodeBitsWithEnd x).length + 1 + 1 = 2 * (x.length + 1) + 1
    omega

theorem padG_eq (p : Polynomial ℕ) (x : List Bool) :
    ((fun a : List (Option Bool) => trRun finδ finFin false (id a)) ∘
      (pdFun (none : Option Bool) Option.isNone ∘ padF p)) x = padG p x := by
  show trRun finδ finFin false (pdFun (none : Option Bool) Option.isNone (padF p x)) = _
  rw [pdFun_padF, fin_eq]
  rfl

/-- The padded input is computed within `2 ^ poly` steps. -/
theorem padG_computes (p : Polynomial ℕ) :
    ExpComputes (id : List Bool → List Bool) (id : List Bool → List Bool) (padG p) := by
  obtain ⟨h₁⟩ := padPoly Bool p
  have hP : ExpPoly (fun n => p.eval n) := expPoly_eval p expPoly_id
  have h₀ : ExpComputes (id : List Bool → List Bool)
      (id : List (Option Bool) → List (Option Bool)) (padF p) :=
    ⟨_, expPoly_eval h₁.time expPoly_id, ComputesWithin.of_poly h₁⟩
  have hA := expComputes_comp h₀ (pdComputes (none : Option Bool) Option.isNone) pd_time_mono
    (fun n => p.eval n + n) (fun x => by simp [padF]) (expPoly_add hP expPoly_id)
    (expPoly_of_le (expPoly_add (expPoly_add (expPoly_mul (expPoly_const 4)
      (expPoly_mul (expPoly_two_pow p) (expPoly_two_pow Polynomial.X)))
      (expPoly_mul (expPoly_const 4) (expPoly_add hP expPoly_id))) (expPoly_const 4))
      (fun n => by simp [pow_add]))
  have hB := expComputes_comp hA
    (trComputes (id : List (Option Bool) → List (Option Bool)) finδ finFin false)
    (lin_time_mono _ _) (fun n => n + 2 ^ p.eval n)
    (fun x => by
      show (pdFun (none : Option Bool) Option.isNone (padF p x)).length ≤ _
      rw [pdFun_padF]
      simp)
    (expPoly_add expPoly_id (expPoly_two_pow p))
    (expPoly_add (expPoly_mul (expPoly_const _) (expPoly_add expPoly_id (expPoly_two_pow p)))
      (expPoly_const _))
  obtain ⟨T, hT, hc⟩ := hB
  exact ⟨T, hT, hc.congr (padG_eq p)⟩

end LTSAux

namespace LTS

open LTSAux DiagonalUpper

/-- Step `R3.H3` of the upstream decomposition: padding the self-delimited
input with exactly `2 ^ p(|x|)` symbols `true` and then running a
polynomial-time decider is decidable within `2 ^ q(n)` steps for some
polynomial `q`. -/
theorem R3_H3 : ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTimeDecision D →
    (fun x : List Bool => D (encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true)) ∈
      {L : List Bool → Bool | ∃ (q : Polynomial ℕ) (c : Turing.TM2ComputableInTime id encodeBool L),
        ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n} := by
  rintro p D ⟨hD⟩
  have hC := expComputes_comp (padG_computes p) (ComputesWithin.of_poly hD)
    (fun _ _ h => PSubsetNP.eval_mono hD.time h) (fun n => 2 * n + 1 + 2 ^ p.eval n)
    (fun x => by
      show (padG p x).length ≤ _
      simp [padG, encodeBitsWithEnd_length])
    (expPoly_add (expPoly_add (expPoly_mul (expPoly_const 2) expPoly_id) (expPoly_const 1))
      (expPoly_two_pow p))
    (expPoly_eval hD.time (expPoly_add (expPoly_add (expPoly_mul (expPoly_const 2) expPoly_id)
      (expPoly_const 1)) (expPoly_two_pow p)))
  obtain ⟨T, ⟨q, hq⟩, M, hM⟩ := hC
  exact ⟨q, M, fun n => le_trans (hM n) (hq n)⟩

end LTS

/-! ## Part 4. The upstream classes are this repository's classes -/

namespace LTSAux

open Universal

/-- From tagged pairs to the bit-level pair encoding: an instance bit `b` is
written `true, b`; the first certificate bit is preceded by the terminator
`false`. The state records whether a certificate bit was seen. -/
def toBitδ (s : Bool) : Bool ⊕ Bool → Bool × List Bool
  | .inl b => (s, [true, b])
  | .inr b => (true, if s then [b] else [false, b])

/-- End-of-input output of `toBitδ`. -/
def toBitFin (s : Bool) : List Bool := if s then [] else [false]

theorem toBit_cert (w : List Bool) :
    trRun toBitδ toBitFin true (w.map Sum.inr) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    show [b] ++ trRun toBitδ toBitFin true (w.map Sum.inr) = _
    rw [ih]
    rfl

theorem toBit_eq (xw : List Bool × List Bool) :
    trRun toBitδ toBitFin false (encodePair xw) = LTS.encodeBitPair xw := by
  obtain ⟨x, w⟩ := xw
  show trRun toBitδ toBitFin false (x.map Sum.inl ++ w.map Sum.inr) =
    LTS.encodeBitsWithEnd x ++ w
  induction x with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w =>
      show [false, b] ++ trRun toBitδ toBitFin true (w.map Sum.inr) = _
      rw [toBit_cert]
      rfl
  | cons b x ih =>
    show [true, b] ++ trRun toBitδ toBitFin false (x.map Sum.inl ++ w.map Sum.inr) = _
    rw [ih]
    rfl

/-- From the bit-level pair encoding to tagged pairs. State `none` expects a
flag, `some false` expects the instance bit after the flag `true`, and
`some true` copies the certificate. -/
def ofBitδ : Option Bool → Bool → Option Bool × List (Bool ⊕ Bool)
  | none, true => (some false, [])
  | none, false => (some true, [])
  | some false, b => (none, [.inl b])
  | some true, b => (some true, [.inr b])

theorem ofBit_cert (w : List Bool) :
    trRun ofBitδ (fun _ => []) (some true) w = w.map Sum.inr := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    show [Sum.inr b] ++ trRun ofBitδ (fun _ => []) (some true) w = _
    rw [ih]
    rfl

theorem ofBit_eq (xw : List Bool × List Bool) :
    trRun ofBitδ (fun _ => []) none (LTS.encodeBitPair xw) = encodePair xw := by
  obtain ⟨x, w⟩ := xw
  show trRun ofBitδ (fun _ => []) none (LTS.encodeBitsWithEnd x ++ w) =
    x.map Sum.inl ++ w.map Sum.inr
  induction x with
  | nil =>
    show [] ++ trRun ofBitδ (fun _ => []) (some true) w = _
    rw [ofBit_cert]
    rfl
  | cons b x ih =>
    show [] ++ ([Sum.inl b] ++ trRun ofBitδ (fun _ => []) none (LTS.encodeBitsWithEnd x ++ w)) = _
    rw [ih]
    rfl

/-- A transducer translating one encoding into another computes the identity
between the two encodings in polynomial time. -/
theorem recode {α A B S : Type} [Fintype A] [Fintype S] (ea : α → List A) (eb : α → List B)
    (δ : S → A → S × List B) (fin : S → List B) (s₀ : S)
    (h : ∀ a, trRun δ fin s₀ (ea a) = eb a) :
    Nonempty (TM2ComputableInPolyTime ea eb (id : α → α)) := by
  have M := transducerComputable ea δ fin s₀
  refine ⟨{ tm := M.tm
            inputAlphabet := M.inputAlphabet
            outputAlphabet := M.outputAlphabet
            time := M.time
            outputsFun := fun a => ?_ }⟩
  have key := M.outputsFun a
  rw [h a] at key
  exact key

end LTSAux

open LTSAux in
/-- The upstream class of polynomial-time decision functions is `InP`. -/
theorem lts_PClass_iff (L : List Bool → Bool) : L ∈ LTS.PClass ↔ InP {x | L x = true} := by
  constructor
  · rintro ⟨h⟩
    exact ⟨L, fun x => Iff.rfl, ⟨h⟩⟩
  · rintro ⟨dec, hdec, ⟨h⟩⟩
    have e : dec = L := by
      funext x
      have := hdec x
      rw [Bool.eq_iff_iff]
      exact this.symm
    exact ⟨e ▸ h⟩

open LTSAux in
/-- The upstream class of polynomially verifiable decision functions is `InNP`. -/
theorem lts_NPClass_iff (L : List Bool → Bool) : L ∈ LTS.NPClass ↔ InNP {x | L x = true} := by
  constructor
  · rintro ⟨p, R, ⟨hR⟩, hL⟩
    obtain ⟨hI⟩ := recode encodePair LTS.encodeBitPair toBitδ toBitFin false toBit_eq
    exact ⟨R, p, ⟨compComputableInPolyTime hI hR⟩, hL⟩
  · rintro ⟨verify, p, ⟨hV⟩, hL⟩
    obtain ⟨hI⟩ := recode LTS.encodeBitPair encodePair ofBitδ (fun _ => []) none ofBit_eq
    exact ⟨p, verify, ⟨compComputableInPolyTime hI hV⟩, hL⟩

/-- Every upstream polynomial-time decision function is in the upstream
verifier class. -/
theorem lts_PClass_subset_NPClass : LTS.PClass ⊆ LTS.NPClass := fun L h =>
  (lts_NPClass_iff L).mpr (inP_imp_inNP _ ((lts_PClass_iff L).mp h))

open Classical in
/-- The upstream statement (not proved here, nor is its negation) is
equivalent to this repository's `PNeNP`. -/
theorem lts_main_iff : LTS.PClass ≠ LTS.NPClass ↔ PNeNP := by
  constructor
  · intro hne
    by_contra hcon
    apply hne
    refine Set.Subset.antisymm lts_PClass_subset_NPClass (fun L hL => ?_)
    by_contra hP
    exact hcon ⟨_, (lts_NPClass_iff L).mp hL, fun h => hP ((lts_PClass_iff L).mpr h)⟩
  · rintro ⟨S, hNP, hP⟩ heq
    have e : {x | (fun x => decide (x ∈ S)) x = true} = S := by
      ext x
      exact decide_eq_true_iff
    apply hP
    rw [← e]
    apply (lts_PClass_iff _).mp
    rw [heq]
    apply (lts_NPClass_iff _).mpr
    rw [e]
    exact hNP

/-- The upstream statement holds exactly when the explicit NP-complete
language `Universal.U` is not in P. Neither side is proved. -/
theorem lts_main_iff_not_inP_U : LTS.PClass ≠ LTS.NPClass ↔ ¬ InP Universal.U := by
  rw [lts_main_iff, pNeNP_iff_not_pEqNP, Universal.pEqNP_iff_inP_U]

#print axioms LTS.R3_H3
#print axioms lts_PClass_iff
#print axioms lts_NPClass_iff
#print axioms lts_PClass_subset_NPClass
#print axioms lts_main_iff
#print axioms lts_main_iff_not_inP_U

end PvsNpCertificates
