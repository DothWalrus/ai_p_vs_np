module

public import PvsNpCertificates.Diagonal
public import PvsNpCertificates.Composition
public import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic

/-!
The diagonal language of `Diagonal.lean` is decided by a Turing machine in
exponential time. Together with `diagLanguage_not_inP` this is a time
hierarchy statement for the machine model of `Statement.lean`:

    def DecidableInTime (L : Language Bool) (T : ℕ → ℕ) : Prop :=
      ∃ decide : List Bool → Bool, (∀ x, x ∈ L ↔ decide x = true) ∧
        ∃ M : TM2ComputableInTime encodeBits encodeBool decide, M.time = T
    theorem inP_iff_decidableInTime (L : Language Bool) :
        InP L ↔ ∃ p : Polynomial ℕ, DecidableInTime L (fun n => p.eval n)
    theorem diagLanguage_decidableInTime :
        ∃ C : ℕ, DecidableInTime diagLanguage (fun n => C * 2 ^ (3 * n))
    theorem exists_expTime_not_polyTime :
        ∃ (L : Language Bool) (C : ℕ), DecidableInTime L (fun n => C * 2 ^ (3 * n)) ∧
          ∀ p : Polynomial ℕ, ¬ DecidableInTime L (fun n => p.eval n)

and the weaker forms without a time bound, `diagLanguage_tm2Decidable` and
`exists_tm2Decidable_not_inP`. Everything in this file is proved; nothing is
conditional.

## The time bound

`DecidableInTime L T` says that a machine deciding `L` halts within `T n`
steps on every input of length `n` (steps of Mathlib's `TM2` model, as in
`Statement.lean`; the time function of the machine is literally `T`). The
bound proved for `diagLanguage` is `C * 2 ^ (3 * n)` for some constant `C`
that is not computed (it involves the emission bounds `trC` of two
transducers). No lower bound better than "not polynomial" is proved, and the
exponent `3` is not claimed to be optimal.

## Construction

`diagFun w = simF (gFun w)` with
`gFun w = mark^(2^n) sep mark^n sep ++ dec w ++ cells w`, `n = |w|`. The
decider is a composition of four machines, the output being negated by
relabelling the output alphabet (as in `Complement.lean`):

1. a transducer tagging every bit as "copy `c1`";
2. the padding machine `expMachine`, written here by hand: it computes
   `expFun t f y = t^(2^|y|) ++ y.map (f c1) ++ y.map (f c2) ++ y.map (f c3)`
   within `4 * 2^n + 10 n + 7` steps (`exp_run`), by doubling a unary counter
   once for every input symbol and then writing three relabelled copies of
   the input;
3. the layout transducer `layδ`: ticks become clock marks, copy `c1` becomes
   the cell budget, and copies `c2`, `c3` are fed to the decoder `preδ` of
   `Universal.lean` as instance bits and as certificate bits, which yields
   `dec w ++ cells w` (`lay_eq`);
4. the universal simulator of `Universal.lean` (`simTM`), cubic in the length
   of its input, here about `2^n`.

Composition uses `Composition.comp_run`, which does not need polynomial
bounds. Two general facts are stated for reuse: `compComputable` (sequential
composition of `TM2Computable` functions, no time bound) and
`DiagonalUpper.ComputesWithin.comp` (composition with arbitrary time bounds,
given a bound on the length of the intermediate output and monotonicity of
the second time bound).

## What this is and is not

This is the classical deterministic time-hierarchy phenomenon: a language
decidable in time `2^(O(n))` that is not decidable in polynomial time. The
argument is a diagonalization, it relativizes, and by Baker, Gill and Solovay
it cannot by itself separate P from NP. Nothing here says whether
`diagLanguage` is in NP, and nothing here bears on whether `PEqNP` or `PNeNP`
holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-! ## Part 1. Composition without a polynomial time bound -/

open _root_.PvsNpCertificates.Composition in
/-- Sequential composition of machines, with no time bound. -/
noncomputable def compComputable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : TM2Computable ea eb f) (hg : TM2Computable eb ec g) :
    TM2Computable ea ec (g ∘ f) where
  tm := compTM hf.tm hg.tm (fun x => hg.inputAlphabet.invFun (hf.outputAlphabet x))
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  outputsFun := fun a =>
    ⟨_, comp_run _ _ _ _ (map_trans hf.outputAlphabet hg.inputAlphabet _) _ _ _
      (hf.outputsFun a).evals_in_steps (hg.outputsFun (f a)).evals_in_steps⟩

namespace DiagonalUpper

open _root_.PvsNpCertificates.Composition Universal Diagonal StateTransition Function SingleTapeToStack

section Within

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ} {T T' T₁ T₂ : ℕ → ℕ}

/-- `f` is computed by a machine that halts within `T n` steps on every input
whose encoding has length `n`. -/
def ComputesWithin (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) (T : ℕ → ℕ) : Prop :=
  ∃ M : TM2ComputableInTime ea eb f, ∀ n, M.time n ≤ T n

theorem ComputesWithin.of_poly (h : TM2ComputableInPolyTime ea eb f) :
    ComputesWithin ea eb f (fun n => h.time.eval n) :=
  ⟨h.toTM2ComputableInTime, fun _ => le_rfl⟩

theorem ComputesWithin.mono (h : ComputesWithin ea eb f T) (hT : ∀ n, T n ≤ T' n) :
    ComputesWithin ea eb f T' := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun n => le_trans (hM n) (hT n)⟩

theorem ComputesWithin.congr {f' : α → β} (h : ComputesWithin ea eb f T) (hf : ∀ a, f a = f' a) :
    ComputesWithin ea eb f' T := by
  have e : f = f' := funext hf
  rw [← e]
  exact h

/-- The time function can be taken to be exactly the bound. -/
theorem ComputesWithin.exact (h : ComputesWithin ea eb f T) :
    ∃ M : TM2ComputableInTime ea eb f, M.time = T := by
  obtain ⟨M, hM⟩ := h
  exact ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
           time := T
           outputsFun := fun a => ⟨(M.outputsFun a).toEvalsTo,
             le_trans (M.outputsFun a).steps_le_m (hM _)⟩ }, rfl⟩

/-- Sequential composition with arbitrary time bounds: if the encoded output
of `f` has length at most `ℓ n` on inputs of length `n` and `T₂` is monotone,
the composite runs within `T₂ (ℓ n) + 2 ℓ n + 2 + T₁ n` steps. -/
theorem ComputesWithin.comp (hf : ComputesWithin ea eb f T₁) (hg : ComputesWithin eb ec g T₂)
    (hT₂ : Monotone T₂) (ℓ : ℕ → ℕ) (hℓ : ∀ a, (eb (f a)).length ≤ ℓ (ea a).length) :
    ComputesWithin ea ec (g ∘ f) (fun n => T₂ (ℓ n) + (1 + (ℓ n + (1 + (ℓ n + T₁ n))))) := by
  obtain ⟨M₁, h₁⟩ := hf
  obtain ⟨M₂, h₂⟩ := hg
  refine ⟨{ tm := compTM M₁.tm M₂.tm (fun x => M₂.inputAlphabet.invFun (M₁.outputAlphabet x))
            inputAlphabet := M₁.inputAlphabet
            outputAlphabet := M₂.outputAlphabet
            time := fun n => T₂ (ℓ n) + (1 + (ℓ n + (1 + (ℓ n + T₁ n))))
            outputsFun := fun a =>
              ⟨⟨_, comp_run _ _ _ _ (map_trans M₁.outputAlphabet M₂.inputAlphabet _) _ _ _
                (M₁.outputsFun a).evals_in_steps (M₂.outputsFun (f a)).evals_in_steps⟩, ?_⟩ },
    fun n => le_rfl⟩
  have a₁ := le_trans (M₁.outputsFun a).steps_le_m (h₁ _)
  have a₂ := le_trans (le_trans (M₂.outputsFun (f a)).steps_le_m (h₂ _)) (hT₂ (hℓ a))
  have a₃ := hℓ a
  simp only [List.length_map]
  omega

/-- Negating the output of a Boolean function keeps the machine and the time. -/
theorem ComputesWithin.not {f : α → Bool} (h : ComputesWithin ea encodeBool f T) :
    ComputesWithin ea encodeBool (fun a => !f a) T := by
  obtain ⟨M, hM⟩ := h
  refine ⟨{ tm := M.tm
            inputAlphabet := M.inputAlphabet
            outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
            time := M.time
            outputsFun := fun a => ?_ }, hM⟩
  have key := M.outputsFun a
  have e : List.map (M.outputAlphabet.trans Equiv.boolNot).invFun (encodeBool (!f a)) =
      List.map M.outputAlphabet.invFun (encodeBool (f a)) := by
    cases f a <;> rfl
  rw [e]
  exact key

end Within

/-! ## Part 2. The exponential padding machine -/

/-- The six stacks of the padding machine. -/
inductive ExpK
  | inp | xs | ys | a | b | out
  deriving DecidableEq

instance : Fintype ExpK :=
  ⟨{.inp, .xs, .ys, .a, .b, .out}, fun k => by cases k <;> simp⟩

/-- The three copies of the input written by the padding machine. -/
inductive Cp
  | c1 | c2 | c3
  deriving DecidableEq

instance : Fintype Cp :=
  ⟨{.c1, .c2, .c3}, fun k => by cases k <;> simp⟩

/-- The labels of the padding machine. -/
inductive ExpL
  | init | rd | dbl | mv | emit (j : Cp) | back (j : Cp) | drain | tk
  deriving DecidableEq

instance : Fintype ExpL :=
  ⟨{.init, .rd, .dbl, .mv, .emit .c1, .emit .c2, .emit .c3, .back .c1, .back .c2, .back .c3,
    .drain, .tk}, fun k => by cases k with
      | emit j => cases j <;> simp
      | back j => cases j <;> simp
      | _ => simp⟩

/-- What follows the pass writing copy `j`: copies are written last to first. -/
def expAfter : Cp → ExpL
  | .c3 => .emit .c2
  | .c2 => .emit .c1
  | .c1 => .drain

variable {G : Type}

/-- The function computed by the padding machine: `2 ^ |y|` ticks `t`, then
three relabelled copies of the input. -/
def expFun (t : G) (f : Cp → G → G) (y : List G) : List G :=
  List.replicate (2 ^ y.length) t ++ (y.map (f .c1) ++ (y.map (f .c2) ++ y.map (f .c3)))

/-- The program. Stack `a` holds a unary counter, starting at one and doubled
(through stack `b`) for every input symbol, which is moved to `xs`. Then, for
each copy, `xs` is emptied onto `out` (relabelled) and `ys`, and `ys` is moved
back. Finally `xs` is discarded and the counter is moved to `out`. The
internal state is the last symbol read. -/
def expProg (t : G) (f : Cp → G → G) :
    ExpL → TM2.Stmt (fun _ : ExpK => G) ExpL (Option G)
  | .init => .push .a (fun _ => t) (.goto fun _ => .rd)
  | .rd =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .emit .c3)
        (.push .xs (fun s => s.getD t) (.goto fun _ => .dbl)))
  | .dbl =>
    .pop .a (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .mv)
        (.push .b (fun _ => t) (.push .b (fun _ => t) (.goto fun _ => .dbl))))
  | .mv =>
    .pop .b (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .rd)
        (.push .a (fun _ => t) (.goto fun _ => .mv)))
  | .emit j =>
    .pop .xs (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .back j)
        (.push .out (fun s => f j (s.getD t))
          (.push .ys (fun s => s.getD t) (.goto fun _ => .emit j))))
  | .back j =>
    .pop .ys (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => expAfter j)
        (.push .xs (fun s => s.getD t) (.goto fun _ => .back j)))
  | .drain =>
    .pop .xs (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .tk) (.goto fun _ => .drain))
  | .tk =>
    .pop .a (fun _ o => o)
      (.branch (fun s => s.isNone) (.load (fun _ => none) .halt)
        (.push .out (fun _ => t) (.goto fun _ => .tk)))

/-- The padding machine. -/
noncomputable def expMachine [Fintype G] (t : G) (f : Cp → G → G) : FinTM2 where
  K := ExpK
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => G
  Λ := ExpL
  main := .init
  σ := Option G
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype G)
  m := expProg t f

/-- The six stacks, given their contents. -/
def expStk (i x y a b o : List G) : ExpK → List G
  | .inp => i
  | .xs => x
  | .ys => y
  | .a => a
  | .b => b
  | .out => o

theorem exp_upd_inp (i i' x y a b o : List G) :
    update (expStk i x y a b o) .inp i' = expStk i' x y a b o := by
  funext k; cases k <;> simp [expStk]

theorem exp_upd_xs (i x x' y a b o : List G) :
    update (expStk i x y a b o) .xs x' = expStk i x' y a b o := by
  funext k; cases k <;> simp [expStk]

theorem exp_upd_ys (i x y y' a b o : List G) :
    update (expStk i x y a b o) .ys y' = expStk i x y' a b o := by
  funext k; cases k <;> simp [expStk]

theorem exp_upd_a (i x y a a' b o : List G) :
    update (expStk i x y a b o) .a a' = expStk i x y a' b o := by
  funext k; cases k <;> simp [expStk]

theorem exp_upd_b (i x y a b b' o : List G) :
    update (expStk i x y a b o) .b b' = expStk i x y a b' o := by
  funext k; cases k <;> simp [expStk]

theorem exp_upd_out (i x y a b o o' : List G) :
    update (expStk i x y a b o) .out o' = expStk i x y a b o' := by
  funext k; cases k <;> simp [expStk]

/-! ### Single steps -/

section Steps

variable (t : G) (f : Cp → G → G)

theorem exp_step_init (s : Option G) (i x y a b o : List G) :
    TM2.step (expProg t f) ⟨some .init, s, expStk i x y a b o⟩ =
      some ⟨some .rd, s, expStk i x y (t :: a) b o⟩ := by
  simp [expProg, expStk, exp_upd_a]

theorem exp_step_rd_cons (s : Option G) (i x y a b o : List G) (c : G) :
    TM2.step (expProg t f) ⟨some .rd, s, expStk (c :: i) x y a b o⟩ =
      some ⟨some .dbl, some c, expStk i (c :: x) y a b o⟩ := by
  simp [expProg, expStk, exp_upd_inp, exp_upd_xs]

theorem exp_step_rd_nil (s : Option G) (x y a b o : List G) :
    TM2.step (expProg t f) ⟨some .rd, s, expStk [] x y a b o⟩ =
      some ⟨some (.emit .c3), none, expStk [] x y a b o⟩ := by
  simp [expProg, expStk, exp_upd_inp]

theorem exp_step_dbl_cons (s : Option G) (i x y a b o : List G) (c : G) :
    TM2.step (expProg t f) ⟨some .dbl, s, expStk i x y (c :: a) b o⟩ =
      some ⟨some .dbl, some c, expStk i x y a (t :: t :: b) o⟩ := by
  simp [expProg, expStk, exp_upd_a, exp_upd_b]

theorem exp_step_dbl_nil (s : Option G) (i x y b o : List G) :
    TM2.step (expProg t f) ⟨some .dbl, s, expStk i x y [] b o⟩ =
      some ⟨some .mv, none, expStk i x y [] b o⟩ := by
  simp [expProg, expStk, exp_upd_a]

theorem exp_step_mv_cons (s : Option G) (i x y a b o : List G) (c : G) :
    TM2.step (expProg t f) ⟨some .mv, s, expStk i x y a (c :: b) o⟩ =
      some ⟨some .mv, some c, expStk i x y (t :: a) b o⟩ := by
  simp [expProg, expStk, exp_upd_a, exp_upd_b]

theorem exp_step_mv_nil (s : Option G) (i x y a o : List G) :
    TM2.step (expProg t f) ⟨some .mv, s, expStk i x y a [] o⟩ =
      some ⟨some .rd, none, expStk i x y a [] o⟩ := by
  simp [expProg, expStk, exp_upd_b]

theorem exp_step_emit_cons (j : Cp) (s : Option G) (i x y a b o : List G) (c : G) :
    TM2.step (expProg t f) ⟨some (.emit j), s, expStk i (c :: x) y a b o⟩ =
      some ⟨some (.emit j), some c, expStk i x (c :: y) a b (f j c :: o)⟩ := by
  simp [expProg, expStk, exp_upd_xs, exp_upd_ys, exp_upd_out]

theorem exp_step_emit_nil (j : Cp) (s : Option G) (i y a b o : List G) :
    TM2.step (expProg t f) ⟨some (.emit j), s, expStk i [] y a b o⟩ =
      some ⟨some (.back j), none, expStk i [] y a b o⟩ := by
  simp [expProg, expStk, exp_upd_xs]

theorem exp_step_back_cons (j : Cp) (s : Option G) (i x y a b o : List G) (c : G) :
    TM2.step (expProg t f) ⟨some (.back j), s, expStk i x (c :: y) a b o⟩ =
      some ⟨some (.back j), some c, expStk i (c :: x) y a b o⟩ := by
  simp [expProg, expStk, exp_upd_xs, exp_upd_ys]

theorem exp_step_back_nil (j : Cp) (s : Option G) (i x a b o : List G) :
    TM2.step (expProg t f) ⟨some (.back j), s, expStk i x [] a b o⟩ =
      some ⟨some (expAfter j), none, expStk i x [] a b o⟩ := by
  simp [expProg, expStk, exp_upd_ys]

theorem exp_step_drain_cons (s : Option G) (i x y a b o : List G) (c : G) :
    TM2.step (expProg t f) ⟨some .drain, s, expStk i (c :: x) y a b o⟩ =
      some ⟨some .drain, some c, expStk i x y a b o⟩ := by
  simp [expProg, expStk, exp_upd_xs]

theorem exp_step_drain_nil (s : Option G) (i y a b o : List G) :
    TM2.step (expProg t f) ⟨some .drain, s, expStk i [] y a b o⟩ =
      some ⟨some .tk, none, expStk i [] y a b o⟩ := by
  simp [expProg, expStk, exp_upd_xs]

theorem exp_step_tk_cons (s : Option G) (i x y a b o : List G) (c : G) :
    TM2.step (expProg t f) ⟨some .tk, s, expStk i x y (c :: a) b o⟩ =
      some ⟨some .tk, some c, expStk i x y a b (t :: o)⟩ := by
  simp [expProg, expStk, exp_upd_a, exp_upd_out]

theorem exp_step_tk_nil (s : Option G) (i x y b o : List G) :
    TM2.step (expProg t f) ⟨some .tk, s, expStk i x y [] b o⟩ =
      some ⟨none, none, expStk i x y [] b o⟩ := by
  simp [expProg, expStk, exp_upd_a]

/-! ### Loops -/

theorem exp_dbl_loop (i x y o : List G) (al : List G) :
    ∀ (s : Option G) (b : List G), ∃ s',
      Reach (TM2.step (expProg t f)) al.length
        ⟨some .dbl, s, expStk i x y al b o⟩
        ⟨some .dbl, s', expStk i x y [] (List.replicate (2 * al.length) t ++ b) o⟩ := by
  induction al with
  | nil => exact fun s b => ⟨s, Reach.refl _ _⟩
  | cons c al ih =>
    intro s b
    obtain ⟨s', h⟩ := ih (some c) (t :: t :: b)
    refine ⟨s', ?_⟩
    have h' := Reach.head (exp_step_dbl_cons t f s i x y al b o c) h
    have e : List.replicate (2 * al.length) t ++ t :: t :: b =
        List.replicate (2 * (c :: al).length) t ++ b := by
      rw [List.length_cons, Nat.mul_succ, List.replicate_add, List.append_assoc]
      rfl
    rw [e] at h'
    exact h'

theorem exp_mv_loop (i x y o : List G) (bl : List G) :
    ∀ (s : Option G) (a : List G), ∃ s',
      Reach (TM2.step (expProg t f)) bl.length
        ⟨some .mv, s, expStk i x y a bl o⟩
        ⟨some .mv, s', expStk i x y (List.replicate bl.length t ++ a) [] o⟩ := by
  induction bl with
  | nil => exact fun s a => ⟨s, Reach.refl _ _⟩
  | cons c bl ih =>
    intro s a
    obtain ⟨s', h⟩ := ih (some c) (t :: a)
    refine ⟨s', ?_⟩
    have h' := Reach.head (exp_step_mv_cons t f s i x y a bl o c) h
    have e : List.replicate bl.length t ++ t :: a =
        List.replicate (c :: bl).length t ++ a := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]
      rfl
    rw [e] at h'
    exact h'

/-- One round: read a symbol and double the counter. -/
theorem exp_round (s : Option G) (i x y o : List G) (c : G) (v : ℕ) :
    ∃ s', Reach (TM2.step (expProg t f)) (3 * v + 3)
      ⟨some .rd, s, expStk (c :: i) x y (List.replicate v t) [] o⟩
      ⟨some .rd, s', expStk i (c :: x) y (List.replicate (2 * v) t) [] o⟩ := by
  have s₁ := exp_step_rd_cons t f s i x y (List.replicate v t) [] o c
  obtain ⟨s₂, h₂⟩ := exp_dbl_loop t f i (c :: x) y o (List.replicate v t) (some c) []
  rw [List.length_replicate, List.append_nil] at h₂
  have s₃ := exp_step_dbl_nil t f s₂ i (c :: x) y (List.replicate (2 * v) t) o
  obtain ⟨s₄, h₄⟩ := exp_mv_loop t f i (c :: x) y o (List.replicate (2 * v) t) none []
  rw [List.length_replicate, List.append_nil] at h₄
  have s₅ := exp_step_mv_nil t f s₄ i (c :: x) y (List.replicate (2 * v) t) o
  have key := ((((Reach.single s₁).trans h₂).trans (Reach.single s₃)).trans h₄).trans
    (Reach.single s₅)
  have e : 1 + v + 1 + 2 * v + 1 = 3 * v + 3 := by omega
  rw [e] at key
  exact ⟨none, key⟩

theorem exp_rd_loop (y o : List G) (r : List G) :
    ∀ (s : Option G) (x : List G) (v : ℕ), ∃ s' m,
      m + 3 * v = 3 * (v * 2 ^ r.length) + 3 * r.length ∧
      Reach (TM2.step (expProg t f)) m
        ⟨some .rd, s, expStk r x y (List.replicate v t) [] o⟩
        ⟨some .rd, s', expStk [] (r.reverse ++ x) y (List.replicate (v * 2 ^ r.length) t) [] o⟩ := by
  induction r with
  | nil =>
    intro s x v
    refine ⟨s, 0, by simp, ?_⟩
    simpa using Reach.refl (TM2.step (expProg t f))
      (⟨some .rd, s, expStk [] x y (List.replicate v t) [] o⟩ : TM2.Cfg _ _ _)
  | cons c r ih =>
    intro s x v
    obtain ⟨s₁, h₁⟩ := exp_round t f s r x y o c v
    obtain ⟨s₂, m, hm, h₂⟩ := ih s₁ (c :: x) (2 * v)
    have e₁ : r.reverse ++ c :: x = (c :: r).reverse ++ x := by simp
    have e₂ : 2 * v * 2 ^ r.length = v * 2 ^ (c :: r).length := by
      rw [List.length_cons, pow_succ]
      ring
    refine ⟨s₂, 3 * v + 3 + m, ?_, ?_⟩
    · rw [e₂] at hm
      rw [List.length_cons] at hm ⊢
      omega
    · have key := h₁.trans h₂
      rw [e₁, e₂] at key
      exact key

theorem exp_emit_loop (j : Cp) (i a b : List G) (xl : List G) :
    ∀ (s : Option G) (y o : List G), ∃ s',
      Reach (TM2.step (expProg t f)) xl.length
        ⟨some (.emit j), s, expStk i xl y a b o⟩
        ⟨some (.emit j), s',
          expStk i [] (xl.reverse ++ y) a b ((xl.map (f j)).reverse ++ o)⟩ := by
  induction xl with
  | nil => exact fun s y o => ⟨s, Reach.refl _ _⟩
  | cons c xl ih =>
    intro s y o
    obtain ⟨s', h⟩ := ih (some c) (c :: y) (f j c :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (exp_step_emit_cons t f j s i xl y a b o c) h
    simpa using h'

theorem exp_back_loop (j : Cp) (i a b o : List G) (yl : List G) :
    ∀ (s : Option G) (x : List G), ∃ s',
      Reach (TM2.step (expProg t f)) yl.length
        ⟨some (.back j), s, expStk i x yl a b o⟩
        ⟨some (.back j), s', expStk i (yl.reverse ++ x) [] a b o⟩ := by
  induction yl with
  | nil => exact fun s x => ⟨s, Reach.refl _ _⟩
  | cons c yl ih =>
    intro s x
    obtain ⟨s', h⟩ := ih (some c) (c :: x)
    refine ⟨s', ?_⟩
    have h' := Reach.head (exp_step_back_cons t f j s i x yl a b o c) h
    simpa using h'

/-- One pass: write copy `j` of the contents of `xs` and restore `xs`. -/
theorem exp_pass (j : Cp) (s : Option G) (i a b o xl : List G) :
    Reach (TM2.step (expProg t f)) (2 * xl.length + 2)
      ⟨some (.emit j), s, expStk i xl [] a b o⟩
      ⟨some (expAfter j), none, expStk i xl [] a b ((xl.map (f j)).reverse ++ o)⟩ := by
  obtain ⟨s₁, h₁⟩ := exp_emit_loop t f j i a b xl s [] o
  rw [List.append_nil] at h₁
  have t₁ := exp_step_emit_nil t f j s₁ i xl.reverse a b ((xl.map (f j)).reverse ++ o)
  obtain ⟨s₂, h₂⟩ := exp_back_loop t f j i a b ((xl.map (f j)).reverse ++ o) xl.reverse none []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₂
  have t₂ := exp_step_back_nil t f j s₂ i xl a b ((xl.map (f j)).reverse ++ o)
  have key := ((h₁.trans (Reach.single t₁)).trans h₂).trans (Reach.single t₂)
  have e : xl.length + 1 + xl.length + 1 = 2 * xl.length + 2 := by omega
  rw [e] at key
  exact key

theorem exp_drain_loop (i y a b o : List G) (xl : List G) :
    ∀ (s : Option G), ∃ s',
      Reach (TM2.step (expProg t f)) xl.length
        ⟨some .drain, s, expStk i xl y a b o⟩
        ⟨some .drain, s', expStk i [] y a b o⟩ := by
  induction xl with
  | nil => exact fun s => ⟨s, Reach.refl _ _⟩
  | cons c xl ih =>
    intro s
    obtain ⟨s', h⟩ := ih (some c)
    exact ⟨s', Reach.head (exp_step_drain_cons t f s i xl y a b o c) h⟩

theorem exp_tk_loop (i x y b : List G) (al : List G) :
    ∀ (s : Option G) (o : List G), ∃ s',
      Reach (TM2.step (expProg t f)) al.length
        ⟨some .tk, s, expStk i x y al b o⟩
        ⟨some .tk, s', expStk i x y [] b (List.replicate al.length t ++ o)⟩ := by
  induction al with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c al ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (t :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (exp_step_tk_cons t f s i x y al b o c) h
    have e : List.replicate al.length t ++ t :: o =
        List.replicate (c :: al).length t ++ o := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]
      rfl
    rw [e] at h'
    exact h'

/-! ### The whole run -/

theorem exp_initList [Fintype G] (l : List G) :
    initList (expMachine t f) l = ⟨some ExpL.init, none, expStk l [] [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem exp_haltList [Fintype G] (out : List G) :
    haltList (expMachine t f) out = ⟨none, none, expStk [] [] [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- The machine computes `expFun` within `4 * 2 ^ n + 10 n + 7` steps on
inputs of length `n`. -/
theorem exp_run [Fintype G] (y : List G) :
    ∃ m ≤ 4 * 2 ^ y.length + 10 * y.length + 7,
      (flip bind (expMachine t f).step)^[m] (some (initList (expMachine t f) y)) =
        some (haltList (expMachine t f) (expFun t f y)) := by
  rw [exp_initList]
  have t₀ : TM2.step (expProg t f) ⟨some .init, none, expStk y [] [] [] [] []⟩ =
      some ⟨some .rd, none, expStk y [] [] (List.replicate 1 t) [] []⟩ :=
    exp_step_init t f none y [] [] [] [] []
  obtain ⟨s₁, m, hm, h₁⟩ := exp_rd_loop t f [] [] y none [] 1
  rw [List.append_nil, Nat.one_mul] at h₁
  rw [Nat.one_mul] at hm
  generalize hE : 2 ^ y.length = E at h₁ hm
  have t₁ := exp_step_rd_nil t f s₁ y.reverse [] (List.replicate E t) [] []
  have p₃ : Reach (TM2.step (expProg t f)) (2 * y.reverse.length + 2)
      ⟨some (.emit .c3), none, expStk [] y.reverse [] (List.replicate E t) [] []⟩
      ⟨some (.emit .c2), none, expStk [] y.reverse [] (List.replicate E t) []
        ((y.reverse.map (f .c3)).reverse ++ [])⟩ :=
    exp_pass t f .c3 none [] (List.replicate E t) [] [] y.reverse
  have p₂ : Reach (TM2.step (expProg t f)) (2 * y.reverse.length + 2)
      ⟨some (.emit .c2), none, expStk [] y.reverse [] (List.replicate E t) []
        ((y.reverse.map (f .c3)).reverse ++ [])⟩
      ⟨some (.emit .c1), none, expStk [] y.reverse [] (List.replicate E t) []
        ((y.reverse.map (f .c2)).reverse ++ ((y.reverse.map (f .c3)).reverse ++ []))⟩ :=
    exp_pass t f .c2 none [] (List.replicate E t) [] _ y.reverse
  have p₁ : Reach (TM2.step (expProg t f)) (2 * y.reverse.length + 2)
      ⟨some (.emit .c1), none, expStk [] y.reverse [] (List.replicate E t) []
        ((y.reverse.map (f .c2)).reverse ++ ((y.reverse.map (f .c3)).reverse ++ []))⟩
      ⟨some .drain, none, expStk [] y.reverse [] (List.replicate E t) []
        ((y.reverse.map (f .c1)).reverse ++ ((y.reverse.map (f .c2)).reverse ++
          ((y.reverse.map (f .c3)).reverse ++ [])))⟩ :=
    exp_pass t f .c1 none [] (List.replicate E t) [] _ y.reverse
  have eo : (y.reverse.map (f .c1)).reverse ++ ((y.reverse.map (f .c2)).reverse ++
      ((y.reverse.map (f .c3)).reverse ++ [])) =
      y.map (f .c1) ++ (y.map (f .c2) ++ y.map (f .c3)) := by
    simp [List.map_reverse]
  rw [eo] at p₁
  obtain ⟨s₂, h₂⟩ := exp_drain_loop t f [] [] (List.replicate E t) []
    (y.map (f .c1) ++ (y.map (f .c2) ++ y.map (f .c3))) y.reverse none
  have t₂ := exp_step_drain_nil t f s₂ [] [] (List.replicate E t) []
    (y.map (f .c1) ++ (y.map (f .c2) ++ y.map (f .c3)))
  obtain ⟨s₃, h₃⟩ := exp_tk_loop t f [] [] [] [] (List.replicate E t) none
    (y.map (f .c1) ++ (y.map (f .c2) ++ y.map (f .c3)))
  rw [List.length_replicate] at h₃
  have t₃ := exp_step_tk_nil t f s₃ [] [] [] []
    (List.replicate E t ++ (y.map (f .c1) ++ (y.map (f .c2) ++ y.map (f .c3))))
  have key := (((((((((Reach.single t₀).trans h₁).trans (Reach.single t₁)).trans p₃).trans
    p₂).trans p₁).trans h₂).trans (Reach.single t₂)).trans h₃).trans (Reach.single t₃)
  have eF : List.replicate E t ++ (y.map (f .c1) ++ (y.map (f .c2) ++ y.map (f .c3))) =
      expFun t f y := by
    rw [← hE]
    rfl
  rw [eF] at key
  have key' : (flip bind (TM2.step (expProg t f)))^[_] (some _) = some _ := key
  refine ⟨_, ?_, key'.trans (congrArg some (exp_haltList t f (expFun t f y)).symm)⟩
  rw [List.length_reverse]
  omega

end Steps

/-- `expFun` is computed within `4 * 2 ^ n + 10 n + 7` steps. -/
theorem expComputes [Fintype G] (t : G) (f : Cp → G → G) :
    ComputesWithin (id : List G → List G) (id : List G → List G) (expFun t f)
      (fun n => 4 * 2 ^ n + 10 * n + 7) := by
  refine ⟨{ tm := expMachine t f
            inputAlphabet := Equiv.refl G
            outputAlphabet := Equiv.refl G
            time := fun n => 4 * 2 ^ n + 10 * n + 7
            outputsFun := fun y => ?_ }, fun _ => le_rfl⟩
  have h : Nonempty (TM2OutputsInTime (expMachine t f) y (some (expFun t f y))
      (4 * 2 ^ y.length + 10 * y.length + 7)) := by
    obtain ⟨m, hm, hm'⟩ := exp_run t f y
    exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
  have e1 : List.map (Equiv.refl G).invFun (id y) = y := by simp
  have e2 : List.map (Equiv.refl G).invFun (id (expFun t f y)) = expFun t f y := by simp
  show TM2OutputsInTime (expMachine t f) (List.map (Equiv.refl G).invFun (id y))
    (some (List.map (Equiv.refl G).invFun (id (expFun t f y))))
    (4 * 2 ^ y.length + 10 * y.length + 7)
  exact e1.symm ▸ e2.symm ▸ h.some

/-! ## Part 3. Laying out the input of the interpreter -/

/-- The intermediate alphabet: `none` is a clock tick, `some (j, b)` is the
bit `b` in copy number `j` of the input. -/
abbrev LG : Type := Option (Cp × Bool)

/-- Move a letter to copy `j`. -/
def relabel (j : Cp) (g : LG) : LG := g.map fun p => (j, p.2)

/-- The input, as copy `c1`. -/
def embBits (w : List Bool) : List LG := w.map fun b => some (Cp.c1, b)

theorem tr_map {A B : Type} (h : A → B) (x : List A) :
    trRun (fun (s : Unit) (a : A) => (s, [h a])) (fun _ => []) () x = x.map h := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    show [h a] ++ trRun _ _ () l = _
    rw [ih]
    rfl

/-- The separators still to be written: phase `none` is the clock, phase
`some false` the cell budget, phase `some true` the table and the tape. -/
def layPend : Option Bool → List W
  | none => [.sep, .sep]
  | some false => [.sep]
  | some true => []

/-- The layout transducer. A tick is a clock mark, a letter of copy `c1` is a
budget mark, and copies `c2` and `c3` are fed to the decoder `preδ` as
instance bits and as certificate bits. The state is the phase and the state
of the decoder. -/
def layδ (ps : Option Bool × W) : LG → (Option Bool × W) × List W
  | none => (ps, [.mark])
  | some (.c1, _) => ((some false, ps.2), (match ps.1 with
      | none => [.sep]
      | _ => []) ++ [.mark])
  | some (.c2, b) => ((some true, (preδ ps.2 (.inl b)).1), layPend ps.1 ++ (preδ ps.2 (.inl b)).2)
  | some (.c3, b) => ((some true, (preδ ps.2 (.inr b)).1), layPend ps.1 ++ (preδ ps.2 (.inr b)).2)

/-- End-of-input output of the layout transducer. -/
def layFin (ps : Option Bool × W) : List W := layPend ps.1

/-- Copies `c2` and `c3` as inputs of the decoder. -/
def tagBit : Bool ⊕ Bool → LG
  | .inl b => some (.c2, b)
  | .inr b => some (.c3, b)

theorem lay_body (u : List (Bool ⊕ Bool)) :
    ∀ s : W, trRun layδ layFin (some true, s) (u.map tagBit) = trRun preδ preFin s u := by
  induction u with
  | nil => intro s; rfl
  | cons a u ih =>
    intro s
    cases a with
    | inl b =>
      show ([] ++ (preδ s (.inl b)).2) ++
        trRun layδ layFin (some true, (preδ s (.inl b)).1) (u.map tagBit) =
          (preδ s (.inl b)).2 ++ trRun preδ preFin (preδ s (.inl b)).1 u
      rw [ih]
      rfl
    | inr b =>
      show ([] ++ (preδ s (.inr b)).2) ++
        trRun layδ layFin (some true, (preδ s (.inr b)).1) (u.map tagBit) =
          (preδ s (.inr b)).2 ++ trRun preδ preFin (preδ s (.inr b)).1 u
      rw [ih]
      rfl

theorem lay_body_first (a : Bool ⊕ Bool) (u : List (Bool ⊕ Bool)) (s : W) :
    trRun layδ layFin (some false, s) ((a :: u).map tagBit) =
      W.sep :: trRun preδ preFin s (a :: u) := by
  cases a with
  | inl b =>
    show ([W.sep] ++ (preδ s (.inl b)).2) ++
      trRun layδ layFin (some true, (preδ s (.inl b)).1) (u.map tagBit) =
        W.sep :: ((preδ s (.inl b)).2 ++ trRun preδ preFin (preδ s (.inl b)).1 u)
    rw [lay_body]
    rfl
  | inr b =>
    show ([W.sep] ++ (preδ s (.inr b)).2) ++
      trRun layδ layFin (some true, (preδ s (.inr b)).1) (u.map tagBit) =
        W.sep :: ((preδ s (.inr b)).2 ++ trRun preδ preFin (preδ s (.inr b)).1 u)
    rw [lay_body]
    rfl

theorem lay_budget (l : List Bool) (s : W) (r : List LG) :
    trRun layδ layFin (some false, s) ((l.map fun b => some (Cp.c1, b)) ++ r) =
      marks l.length ++ trRun layδ layFin (some false, s) r := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show ([] ++ [W.mark]) ++ trRun layδ layFin (some false, s)
      ((l.map fun b => some (Cp.c1, b)) ++ r) = marks (l.length + 1) ++ _
    rw [ih]
    rfl

theorem lay_clock (N : ℕ) (ps : Option Bool × W) (r : List LG) :
    trRun layδ layFin ps (List.replicate N none ++ r) =
      marks N ++ trRun layδ layFin ps r := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show [W.mark] ++ trRun layδ layFin ps (List.replicate N none ++ r) = marks (N + 1) ++ _
    rw [ih]
    rfl

theorem pre_cert_any (s : W) (c : List Bool) :
    trRun preδ preFin s (c.map Sum.inr) = c.flatMap certCell := by
  cases c with
  | nil => rfl
  | cons b c =>
    rw [List.flatMap_cons, ← pre_cert]
    rfl

theorem pre_split (c : List Bool) (l : List Bool) :
    ∀ s : W, trRun preδ preFin s (l.map Sum.inl ++ c.map Sum.inr) =
      trRun preδ preFin s (l.map Sum.inl) ++ c.flatMap certCell := by
  induction l with
  | nil =>
    intro s
    rw [List.map_nil, List.nil_append, pre_cert_any]
    rfl
  | cons a l ih =>
    intro s
    show (preδ s (.inl a)).2 ++ trRun preδ preFin (preδ s (.inl a)).1
        (l.map Sum.inl ++ c.map Sum.inr) =
      ((preδ s (.inl a)).2 ++ trRun preδ preFin (preδ s (.inl a)).1 (l.map Sum.inl)) ++ _
    rw [ih, List.append_assoc]

theorem dec_cells (w : List Bool) :
    trRun preδ preFin .mark (w.map Sum.inl ++ w.map Sum.inr) = dec w ++ cells w :=
  pre_split w w .mark

/-- The string on which `diagFun` runs the interpreter. -/
def gFun (w : List Bool) : List W :=
  marks (2 ^ w.length) ++ W.sep :: (marks w.length ++ W.sep :: (dec w ++ cells w))

theorem diagFun_eq (w : List Bool) : diagFun w = simF (gFun w) := rfl

theorem exp_emb (w : List Bool) :
    expFun none relabel (embBits w) =
      List.replicate (2 ^ w.length) none ++
        ((w.map fun b => some (Cp.c1, b)) ++ (w.map Sum.inl ++ w.map Sum.inr).map tagBit) := by
  simp [expFun, embBits, relabel, tagBit, Function.comp_def]

/-- The layout transducer, run on the padded input, writes `gFun`. -/
theorem lay_eq (w : List Bool) :
    trRun layδ layFin (none, W.mark) (expFun none relabel (embBits w)) = gFun w := by
  rw [exp_emb, lay_clock]
  unfold gFun
  congr 1
  cases w with
  | nil => rfl
  | cons b w =>
    show ([W.sep] ++ [W.mark]) ++ trRun layδ layFin (some false, W.mark)
      ((w.map fun b => some (Cp.c1, b)) ++
        ((Sum.inl b :: (w.map Sum.inl ++ (b :: w).map Sum.inr)).map tagBit)) = _
    rw [lay_budget, lay_body_first]
    have h := dec_cells (b :: w)
    rw [List.map_cons, List.cons_append] at h
    rw [h]
    rfl

/-! ## Part 4. The decider and its time bound -/

/-- A transducer is computed in linear time, with an explicit time function. -/
theorem trComputes {α A B S : Type} [Fintype A] [Fintype S] (ea : α → List A)
    (δ : S → A → S × List B) (fin : S → List B) (s₀ : S) :
    ComputesWithin ea (id : List B → List B) (fun a => trRun δ fin s₀ (ea a))
      (fun n => (2 + 2 * trC δ fin) * n + (3 + 2 * trC δ fin)) :=
  (ComputesWithin.of_poly (transducerComputable ea δ fin s₀)).mono
    (fun n => by simp [transducerComputable])

/-- The interpreter is computed within `simTime`. -/
theorem simComputes : ComputesWithin (id : List W → List W) encodeBool simF simTime :=
  ⟨{ tm := simTM
     inputAlphabet := Equiv.refl W
     outputAlphabet := Equiv.refl Bool
     time := fun n => simPoly.eval n
     outputsFun := fun l => (sim_outputs l).some }, fun n => le_of_eq (simPoly_eval n)⟩

theorem simTime_mono : Monotone simTime := by
  intro a b h
  rw [← simPoly_eval, ← simPoly_eval]
  exact PSubsetNP.eval_mono simPoly h

theorem simTime_le (m : ℕ) : simTime m ≤ 36 * (m + 1) ^ 3 := by
  have h : simTime m + (26 * m ^ 3 + 84 * m ^ 2 + 72 * m + 25) = 36 * (m + 1) ^ 3 := by
    unfold simTime
    ring
  omega

/-- Bounded by a constant times `2 ^ n`. -/
def ExpLin (T : ℕ → ℕ) : Prop := ∃ C, ∀ n, T n ≤ C * 2 ^ n

theorem expLin_const (c : ℕ) : ExpLin (fun _ => c) :=
  ⟨c, fun n => Nat.le_mul_of_pos_right c (Nat.pos_of_ne_zero (by positivity))⟩

theorem expLin_pow : ExpLin (fun n => 2 ^ n) := ⟨1, fun n => by rw [Nat.one_mul]⟩

theorem expLin_id : ExpLin (fun n => n) :=
  ⟨1, fun n => by rw [Nat.one_mul]; exact le_of_lt Nat.lt_two_pow_self⟩

theorem ExpLin.add {T T' : ℕ → ℕ} (h : ExpLin T) (h' : ExpLin T') :
    ExpLin (fun n => T n + T' n) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  exact ⟨C + C', fun n => by rw [Nat.add_mul]; exact Nat.add_le_add (hC n) (hC' n)⟩

theorem ExpLin.const_mul {T : ℕ → ℕ} (c : ℕ) (h : ExpLin T) : ExpLin (fun n => c * T n) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨c * C, fun n => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hC n)⟩

/-- A cubic function of a quantity of size `O(2 ^ n)` is `O(2 ^ (3 n))`. -/
theorem sim_bound (L R : ℕ → ℕ) (hL : ExpLin L) (hR : ExpLin R) :
    ∃ C, ∀ n, simTime (L n) + R n ≤ C * 2 ^ (3 * n) := by
  obtain ⟨C₁, h₁⟩ := hL.add (expLin_const 1)
  obtain ⟨C₂, h₂⟩ := hR
  refine ⟨36 * C₁ ^ 3 + C₂, fun n => ?_⟩
  have a₁ : simTime (L n) ≤ 36 * (L n + 1) ^ 3 := simTime_le _
  have a₂ : (L n + 1) ^ 3 ≤ (C₁ * 2 ^ n) ^ 3 := Nat.pow_le_pow_left (h₁ n) 3
  have a₃ : (C₁ * 2 ^ n) ^ 3 = C₁ ^ 3 * 2 ^ (3 * n) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm n 3]
  have a₄ : 2 ^ n ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a₅ : C₂ * 2 ^ n ≤ C₂ * 2 ^ (3 * n) := Nat.mul_le_mul_left C₂ a₄
  have a₆ := h₂ n
  have a₇ : (36 * C₁ ^ 3 + C₂) * 2 ^ (3 * n) =
      36 * (C₁ ^ 3 * 2 ^ (3 * n)) + C₂ * 2 ^ (3 * n) := by ring
  rw [a₇, ← a₃]
  omega

theorem exp_time_mono : Monotone (fun n : ℕ => 4 * 2 ^ n + 10 * n + 7) := by
  intro a b h
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  show 4 * 2 ^ a + 10 * a + 7 ≤ 4 * 2 ^ b + 10 * b + 7
  omega

theorem lin_time_mono (c d : ℕ) : Monotone (fun n : ℕ => c * n + d) := by
  intro a b h
  have := Nat.mul_le_mul_left c h
  show c * a + d ≤ c * b + d
  omega

theorem gFun_length (w : List Bool) :
    (gFun w).length ≤ trC layδ layFin * (2 ^ w.length + 3 * w.length + 1) := by
  rw [← lay_eq]
  refine le_trans (tr_out_length layδ layFin (trC layδ layFin) (trC_spec layδ layFin) _ _) ?_
  refine Nat.mul_le_mul_left _ ?_
  simp [expFun, embBits]
  omega

/-- The string `gFun w` is computed within `O(2 ^ n)` steps. -/
theorem gFun_computes :
    ∃ T : ℕ → ℕ, ExpLin T ∧ ComputesWithin encodeBits (id : List W → List W) gFun T := by
  have h₀ : ComputesWithin encodeBits (id : List LG → List LG) embBits _ :=
    (trComputes encodeBits (fun (s : Unit) (b : Bool) => (s, [some (Cp.c1, b)]))
      (fun _ => []) ()).congr (fun w => tr_map _ w)
  have hA := h₀.comp (expComputes none relabel) exp_time_mono (fun n => n)
    (fun w => by simp [embBits, encodeBits])
  have hB := hA.comp (trComputes (id : List LG → List LG) layδ layFin (none, W.mark))
    (lin_time_mono _ _) (fun n => 2 ^ n + 3 * n)
    (fun w => by simp [expFun, embBits, encodeBits]; omega)
  have hℓ : ExpLin (fun n => 2 ^ n + 3 * n) := expLin_pow.add (expLin_id.const_mul 3)
  have hT₀ := (expLin_id.const_mul
    (2 + 2 * trC (fun (s : Unit) (b : Bool) => (s, [(some (Cp.c1, b) : LG)])) (fun _ => []))).add
    (expLin_const (3 + 2 * trC (fun (s : Unit) (b : Bool) => (s, [(some (Cp.c1, b) : LG)]))
      (fun _ => [])))
  have hT₁ := ((expLin_pow.const_mul 4).add (expLin_id.const_mul 10)).add (expLin_const 7)
  have hTA := hT₁.add ((expLin_const 1).add (expLin_id.add ((expLin_const 1).add
    (expLin_id.add hT₀))))
  have hTB := ((hℓ.const_mul (2 + 2 * trC layδ layFin)).add
    (expLin_const (3 + 2 * trC layδ layFin))).add
      ((expLin_const 1).add (hℓ.add ((expLin_const 1).add (hℓ.add hTA))))
  exact ⟨_, hTB, hB.congr lay_eq⟩

/-- The complement of `diagFun` is computed within `C * 2 ^ (3 n)` steps. -/
theorem not_diagFun_computes :
    ∃ C : ℕ, ComputesWithin encodeBits encodeBool (fun w => !diagFun w)
      (fun n => C * 2 ^ (3 * n)) := by
  obtain ⟨T, hT, hG⟩ := gFun_computes
  have hD := hG.comp simComputes simTime_mono
    (fun n => trC layδ layFin * (2 ^ n + 3 * n + 1)) gFun_length
  have hL : ExpLin (fun n => trC layδ layFin * (2 ^ n + 3 * n + 1)) :=
    ((expLin_pow.add (expLin_id.const_mul 3)).add (expLin_const 1)).const_mul _
  obtain ⟨C, hC⟩ := sim_bound (fun n => trC layδ layFin * (2 ^ n + 3 * n + 1))
    (fun n => 1 + (trC layδ layFin * (2 ^ n + 3 * n + 1) +
      (1 + (trC layδ layFin * (2 ^ n + 3 * n + 1) + T n))))
    hL ((expLin_const 1).add (hL.add ((expLin_const 1).add (hL.add hT))))
  exact ⟨C, (hD.mono hC).not⟩

end DiagonalUpper

open DiagonalUpper Diagonal

/-- `L` is decided by a machine whose time function is exactly `T`: on every
input of length `n` it halts within `T n` steps. -/
def DecidableInTime (L : Language Bool) (T : ℕ → ℕ) : Prop :=
  ∃ decide : List Bool → Bool, (∀ x, x ∈ L ↔ decide x = true) ∧
    ∃ M : TM2ComputableInTime encodeBits encodeBool decide, M.time = T

/-- `InP` is `DecidableInTime` for some polynomial. -/
theorem inP_iff_decidableInTime (L : Language Bool) :
    InP L ↔ ∃ p : Polynomial ℕ, DecidableInTime L (fun n => p.eval n) := by
  constructor
  · rintro ⟨decide, hdec, ⟨M⟩⟩
    exact ⟨M.time, decide, hdec, M.toTM2ComputableInTime, rfl⟩
  · rintro ⟨p, decide, hdec, M, hM⟩
    refine ⟨decide, hdec, ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
                             time := p
                             outputsFun := fun a => ⟨(M.outputsFun a).toEvalsTo, ?_⟩ }⟩⟩
    exact le_of_le_of_eq (M.outputsFun a).steps_le_m (congrFun hM _)

/-- The diagonal language is decided by a machine within `C * 2 ^ (3 n)` steps. -/
theorem diagLanguage_decidableInTime :
    ∃ C : ℕ, DecidableInTime diagLanguage (fun n => C * 2 ^ (3 * n)) := by
  obtain ⟨C, hC⟩ := not_diagFun_computes
  refine ⟨C, fun w => !diagFun w, fun w => ?_, hC.exact⟩
  show diagFun w = false ↔ (!diagFun w) = true
  cases diagFun w <;> decide

/-- The diagonal language is decided by a machine (no time bound stated). -/
theorem diagLanguage_tm2Decidable :
    ∃ decide : List Bool → Bool, (∀ w, w ∈ diagLanguage ↔ decide w = true) ∧
      Nonempty (TM2Computable encodeBits encodeBool decide) := by
  obtain ⟨C, decide, hdec, M, -⟩ := diagLanguage_decidableInTime
  exact ⟨decide, hdec, ⟨M.toTM2Computable⟩⟩

/-- Some machine-decidable language is not in P. -/
theorem exists_tm2Decidable_not_inP :
    ∃ L : Language Bool,
      (∃ decide : List Bool → Bool, (∀ w, w ∈ L ↔ decide w = true) ∧
        Nonempty (TM2Computable encodeBits encodeBool decide)) ∧ ¬ InP L :=
  ⟨diagLanguage, diagLanguage_tm2Decidable, diagLanguage_not_inP⟩

/-- A time hierarchy statement: some language is decidable within
`C * 2 ^ (3 n)` steps and not within any polynomial number of steps. -/
theorem exists_expTime_not_polyTime :
    ∃ (L : Language Bool) (C : ℕ), DecidableInTime L (fun n => C * 2 ^ (3 * n)) ∧
      ∀ p : Polynomial ℕ, ¬ DecidableInTime L (fun n => p.eval n) := by
  obtain ⟨C, hC⟩ := diagLanguage_decidableInTime
  exact ⟨diagLanguage, C, hC, fun p hp =>
    diagLanguage_not_inP ((inP_iff_decidableInTime _).mpr ⟨p, hp⟩)⟩

#print axioms compComputable
#print axioms DiagonalUpper.ComputesWithin.comp
#print axioms DiagonalUpper.exp_run
#print axioms DiagonalUpper.expComputes
#print axioms DiagonalUpper.lay_eq
#print axioms DiagonalUpper.not_diagFun_computes
#print axioms inP_iff_decidableInTime
#print axioms diagLanguage_decidableInTime
#print axioms diagLanguage_tm2Decidable
#print axioms exists_tm2Decidable_not_inP
#print axioms exists_expTime_not_polyTime

end PvsNpCertificates
