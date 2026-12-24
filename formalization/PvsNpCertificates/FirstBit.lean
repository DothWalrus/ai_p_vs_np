module

public import PvsNpCertificates.Statement
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Push

/-!
A non-trivial language in P (and NP) for the definitions in `Statement.lean`.

For a finite input alphabet `αΓ` and a classifier `f : αΓ → Bool` we build a
two-stack machine that remembers `f` of the first input symbol, pops the whole
input, and writes that remembered bit (or `false` on empty input). It halts
within `(input length) + 1` steps. Specialising to `αΓ = Bool`, `f = id` shows
that the language of bitstrings whose first bit is `true` is in P; specialising
to `αΓ = Bool ⊕ Bool` gives a verifier that ignores its certificate, so the
language is also in NP.

Nothing here bears on whether `PEqNP` or `PNeNP` holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability StateTransition

/-- The function computed by the first-symbol machine: `f` of the first symbol,
or `false` on the empty list. -/
def firstSymFun {αΓ : Type} (f : αΓ → Bool) : List αΓ → Bool
  | [] => false
  | a :: _ => f a

/-- Stack alphabets: stack `false` is the input stack (alphabet `αΓ`), stack
`true` is the output stack (alphabet `Bool`). -/
abbrev fsΓ (αΓ : Type) : Bool → Type := fun k => cond k Bool αΓ

/-- State update on a pop: keep an already remembered answer, otherwise
remember `f` of the popped symbol (if any). -/
def fsAns {αΓ : Type} (f : αΓ → Bool) : Option Bool → Option αΓ → Option Bool
  | some b, _ => some b
  | none, some a => some (f a)
  | none, none => none

/-- Final answer from the remembered state. -/
def fsOut : Option Bool → Bool
  | some b => b
  | none => false

/-- The program. The internal state is a pair (remembered answer, "the input
stack was empty when I popped it"). One step pops the input stack, updating the
remembered answer; if the stack was nonempty the step repeats, otherwise the
answer is pushed on the output stack, the state is reset, and the machine
halts. -/
def fsStmt {αΓ : Type} (f : αΓ → Bool) : TM2.Stmt (fsΓ αΓ) Unit (Option Bool × Bool) :=
  TM2.Stmt.pop false (fun v o => (fsAns f v.1 o, o.isNone))
    (TM2.Stmt.branch (fun v => v.2)
      (TM2.Stmt.push true (fun v => fsOut v.1)
        (TM2.Stmt.load (fun _ => (none, false)) TM2.Stmt.halt))
      (TM2.Stmt.goto fun _ => ()))

/-- The machine that outputs `f` of its first input symbol (`false` on empty
input). -/
def fsComputer {αΓ : Type} [Fintype αΓ] (f : αΓ → Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fsΓ αΓ
  Λ := Unit
  main := ()
  σ := Option Bool × Bool
  initialState := (none, false)
  Γk₀Fin := inferInstanceAs (Fintype αΓ)
  m _ := fsStmt f

/-- Stack contents: `l` on the input stack and `o` on the output stack. -/
def fsStk {αΓ : Type} (l : List αΓ) (o : List Bool) : ∀ k, List (fsΓ αΓ k)
  | false => l
  | true => o

/-- The running configuration with remembered answer `s` and `l` left on the
input stack. -/
def fsCfg {αΓ : Type} [Fintype αΓ] (f : αΓ → Bool) (s : Option Bool) (l : List αΓ) :
    (fsComputer f).Cfg :=
  { l := some (), var := (s, false), stk := fsStk l [] }

theorem fs_initList {αΓ : Type} [Fintype αΓ] (f : αΓ → Bool) (l : List αΓ) :
    initList (fsComputer f) l = fsCfg f none l := by
  unfold initList fsCfg
  congr 1
  funext k
  cases k <;> rfl

theorem fs_haltList {αΓ : Type} [Fintype αΓ] (f : αΓ → Bool) (o : List Bool) :
    haltList (fsComputer f) o =
      ({ l := none, var := (none, false), stk := fsStk ([] : List αΓ) o } :
        (fsComputer f).Cfg) := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem fs_step_cons {αΓ : Type} [Fintype αΓ] (f : αΓ → Bool) (s : Option Bool) (a : αΓ)
    (l : List αΓ) :
    (fsComputer f).step (fsCfg f s (a :: l)) = some (fsCfg f (fsAns f s (some a)) l) := by
  have h : (fsComputer f).step (fsCfg f s (a :: l)) =
      some ({ l := some (), var := (fsAns f s (some a), false),
              stk := Function.update (fsStk (a :: l) []) false l } :
        (fsComputer f).Cfg) := rfl
  rw [h]
  unfold fsCfg
  congr 2
  funext k
  cases k <;> rfl

theorem fs_step_nil {αΓ : Type} [Fintype αΓ] (f : αΓ → Bool) (s : Option Bool) :
    (fsComputer f).step (fsCfg f s ([] : List αΓ)) =
      some (haltList (fsComputer f) [fsOut s]) := by
  have h : (fsComputer f).step (fsCfg f s ([] : List αΓ)) =
      some ({ l := none, var := (none, false),
              stk := Function.update
                (Function.update (fsStk ([] : List αΓ) []) false ([] : List αΓ))
                true ([fsOut (fsAns f s none)] : List Bool) } :
        (fsComputer f).Cfg) := rfl
  refine h.trans (congrArg some ((?_ : _ = _).trans (fs_haltList f [fsOut s]).symm))
  congr 1
  funext k
  cases k <;> cases s <;> rfl

/-- Once an answer `b` is remembered, the machine erases the rest of the input
and outputs `b`. -/
theorem fs_iterate_some {αΓ : Type} [Fintype αΓ] (f : αΓ → Bool) (b : Bool) (l : List αΓ) :
    (flip bind (fsComputer f).step)^[l.length + 1] (some (fsCfg f (some b) l)) =
      some (haltList (fsComputer f) [b]) := by
  induction l with
  | nil => exact fs_step_nil f (some b)
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (fsComputer f).step (some (fsCfg f (some b) (a :: l))) =
        some (fsCfg f (some b) l) := fs_step_cons f (some b) a l
    rw [this]
    exact ih

theorem fs_iterate {αΓ : Type} [Fintype αΓ] (f : αΓ → Bool) (l : List αΓ) :
    (flip bind (fsComputer f).step)^[l.length + 1] (some (fsCfg f none l)) =
      some (haltList (fsComputer f) [firstSymFun f l]) := by
  cases l with
  | nil => exact fs_step_nil f none
  | cons a l =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (fsComputer f).step (some (fsCfg f none (a :: l))) =
        some (fsCfg f (some (f a)) l) := fs_step_cons f none a l
    rw [this]
    exact fs_iterate_some f (f a) l

/-- On any input `l` the machine outputs `[firstSymFun f l]` in `l.length + 1`
steps. -/
def fsOutputsInTime {αΓ : Type} [Fintype αΓ] (f : αΓ → Bool) (l : List αΓ) :
    TM2OutputsInTime (fsComputer f) l (some [firstSymFun f l]) (l.length + 1) where
  steps := l.length + 1
  evals_in_steps := by
    rw [fs_initList]
    exact fs_iterate f l
  steps_le_m := le_refl _

/-- `a ↦ firstSymFun f (ea a)` is computable in polynomial (indeed linear) time,
for every finite input alphabet, classifier `f` and input encoding `ea`. -/
noncomputable def fsComputableInPolyTime {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (f : αΓ → Bool) : TM2ComputableInPolyTime ea encodeBool (fun a => firstSymFun f (ea a)) where
  tm := fsComputer f
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun a := by
    have h := fsOutputsInTime f (ea a)
    have e1 : List.map (Equiv.refl αΓ).invFun (ea a) = ea a := by simp
    have e2 : List.map (Equiv.refl Bool).invFun (encodeBool (firstSymFun f (ea a))) =
        [firstSymFun f (ea a)] := by
      simp [encodeBool, pure]
    have e3 : (Polynomial.X + 1 : Polynomial ℕ).eval (ea a).length = (ea a).length + 1 := by
      simp
    rw [e3]
    exact e1.symm ▸ e2.symm ▸ h

/-- The language of bitstrings whose first bit exists and is `true`. -/
def firstBitLanguage : Language Bool := {x | x.head? = some true}

theorem mem_firstBitLanguage_iff (x : List Bool) :
    x ∈ firstBitLanguage ↔ firstSymFun id x = true := by
  change x.head? = some true ↔ _
  cases x with
  | nil => simp [firstSymFun]
  | cons a l => simp [firstSymFun]

/-- The first-bit language is in P. -/
theorem inP_firstBit : InP firstBitLanguage :=
  ⟨fun x => firstSymFun id (encodeBits x), mem_firstBitLanguage_iff,
    ⟨fsComputableInPolyTime encodeBits id⟩⟩

/-- The first-bit language is neither empty nor everything. -/
theorem firstBit_nontrivial : [true] ∈ firstBitLanguage ∧ [false] ∉ firstBitLanguage := by
  constructor
  · change [true].head? = some true
    rfl
  · change ¬ ([false].head? = some true)
    simp

theorem firstBit_ne_empty : firstBitLanguage ≠ (0 : Language Bool) := fun h =>
  Language.notMem_zero [true] (h ▸ firstBit_nontrivial.1)

theorem firstBit_ne_univ : firstBitLanguage ≠ (⊤ : Language Bool) := fun h =>
  firstBit_nontrivial.2 (h ▸ Set.mem_univ ([false] : List Bool))

/-- Classifier for the verifier's alphabet: an instance bit counts as itself, a
certificate bit counts as `false`. -/
def fsPairClass : Bool ⊕ Bool → Bool
  | Sum.inl b => b
  | Sum.inr _ => false

theorem fsPair_eq (x c : List Bool) :
    firstSymFun fsPairClass (encodePair (x, c)) = firstSymFun id x := by
  cases x with
  | nil => cases c <;> rfl
  | cons a l => rfl

/-- The first-bit language is in NP: the verifier ignores the certificate. -/
theorem inNP_firstBit : InNP firstBitLanguage :=
  ⟨fun xc => firstSymFun fsPairClass (encodePair xc), 0,
    ⟨fsComputableInPolyTime encodePair fsPairClass⟩,
    fun x => by
      rw [mem_firstBitLanguage_iff]
      constructor
      · intro h
        exact ⟨[], Nat.zero_le _, (fsPair_eq x []).trans h⟩
      · rintro ⟨c, _, h⟩
        exact (fsPair_eq x c).symm.trans h⟩

#print axioms fsComputableInPolyTime
#print axioms inP_firstBit
#print axioms firstBit_nontrivial
#print axioms firstBit_ne_empty
#print axioms firstBit_ne_univ
#print axioms inNP_firstBit

end PvsNpCertificates
