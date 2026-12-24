module

public import PvsNpCertificates.Statement
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Push

/-!
Non-vacuity of the definitions in `Statement.lean`.

For every Boolean `b` we build a two-stack machine that pops its whole input
and then writes `b`, halting after `(input length) + 1` steps. Hence every
constant Boolean function is `TM2ComputableInPolyTime`, and the empty language
and the full language are in both `InP` and `InNP`.

Nothing here bears on whether `PEqNP` or `PNeNP` holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability StateTransition

/-- Stack alphabets of the constant machine: stack `false` is the input stack
(alphabet `αΓ`), stack `true` is the output stack (alphabet `Bool`). -/
abbrev constΓ (αΓ : Type) : Bool → Type := fun k => cond k Bool αΓ

/-- The program of the constant machine. The internal state is a Boolean flag
"the input stack was empty when I popped it". One step pops the input stack;
if it was nonempty the flag is reset and the step repeats, otherwise `b` is
pushed on the output stack, the flag is reset, and the machine halts. -/
def constStmt (αΓ : Type) (b : Bool) : TM2.Stmt (constΓ αΓ) Unit Bool :=
  TM2.Stmt.pop false (fun _ o => o.isNone)
    (TM2.Stmt.branch (fun v => v)
      (TM2.Stmt.push true (fun _ => b) (TM2.Stmt.load (fun _ => false) TM2.Stmt.halt))
      (TM2.Stmt.load (fun _ => false) (TM2.Stmt.goto fun _ => ())))

/-- The machine that erases its input and outputs the single symbol `b`. -/
def constComputer (αΓ : Type) [Fintype αΓ] (b : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := constΓ αΓ
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype αΓ)
  m _ := constStmt αΓ b

/-- Stack contents: `l` on the input stack and `o` on the output stack. -/
def constStk {αΓ : Type} (l : List αΓ) (o : List Bool) : ∀ k, List (constΓ αΓ k)
  | false => l
  | true => o

/-- The running configuration with `l` left on the input stack. -/
def constCfg {αΓ : Type} [Fintype αΓ] (b : Bool) (l : List αΓ) : (constComputer αΓ b).Cfg :=
  { l := some (), var := false, stk := constStk l [] }

theorem const_initList {αΓ : Type} [Fintype αΓ] (b : Bool) (l : List αΓ) :
    initList (constComputer αΓ b) l = constCfg b l := by
  unfold initList constCfg
  congr 1
  funext k
  cases k <;> rfl

theorem const_haltList {αΓ : Type} [Fintype αΓ] (b : Bool) (o : List Bool) :
    haltList (constComputer αΓ b) o =
      ({ l := none, var := false, stk := constStk ([] : List αΓ) o } :
        (constComputer αΓ b).Cfg) := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem const_step_cons {αΓ : Type} [Fintype αΓ] (b : Bool) (a : αΓ) (l : List αΓ) :
    (constComputer αΓ b).step (constCfg b (a :: l)) = some (constCfg b l) := by
  have h : (constComputer αΓ b).step (constCfg b (a :: l)) =
      some ({ l := some (), var := false,
              stk := Function.update (constStk (a :: l) []) false l } :
        (constComputer αΓ b).Cfg) := rfl
  rw [h]
  unfold constCfg
  congr 2
  funext k
  cases k <;> rfl

theorem const_step_nil {αΓ : Type} [Fintype αΓ] (b : Bool) :
    (constComputer αΓ b).step (constCfg b ([] : List αΓ)) =
      some (haltList (constComputer αΓ b) [b]) := by
  have h : (constComputer αΓ b).step (constCfg b ([] : List αΓ)) =
      some ({ l := none, var := false,
              stk := Function.update
                (Function.update (constStk ([] : List αΓ) []) false ([] : List αΓ))
                true ([b] : List Bool) } :
        (constComputer αΓ b).Cfg) := rfl
  refine h.trans (congrArg some ((?_ : _ = _).trans (const_haltList b [b]).symm))
  congr 1
  funext k
  cases k <;> rfl

theorem const_iterate {αΓ : Type} [Fintype αΓ] (b : Bool) (l : List αΓ) :
    (flip bind (constComputer αΓ b).step)^[l.length + 1] (some (constCfg b l)) =
      some (haltList (constComputer αΓ b) [b]) := by
  induction l with
  | nil => exact const_step_nil b
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (constComputer αΓ b).step (some (constCfg b (a :: l))) =
        some (constCfg b l) := const_step_cons b a l
    rw [this]
    exact ih

/-- On any input `l` the constant machine outputs `[b]` in `l.length + 1` steps. -/
def constOutputsInTime {αΓ : Type} [Fintype αΓ] (b : Bool) (l : List αΓ) :
    TM2OutputsInTime (constComputer αΓ b) l (some [b]) (l.length + 1) where
  steps := l.length + 1
  evals_in_steps := by
    rw [const_initList]
    exact const_iterate b l
  steps_le_m := le_refl _

/-- Every constant Boolean function is computable in polynomial (indeed linear)
time, for every finite input alphabet and every input encoding. -/
noncomputable def constComputableInPolyTime {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (b : Bool) : TM2ComputableInPolyTime ea encodeBool (fun _ => b) where
  tm := constComputer αΓ b
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun a := by
    have h := constOutputsInTime b (ea a)
    have e1 : List.map (Equiv.refl αΓ).invFun (ea a) = ea a := by simp
    have e2 : List.map (Equiv.refl Bool).invFun (encodeBool b) = [b] := by
      simp [encodeBool, pure]
    have e3 : (Polynomial.X + 1 : Polynomial ℕ).eval (ea a).length = (ea a).length + 1 := by
      simp
    rw [e3]
    exact e1.symm ▸ e2.symm ▸ h

/-- The empty language (`0 : Language Bool`, which is `∅` as a set) is in P. -/
theorem inP_empty : InP (0 : Language Bool) :=
  ⟨fun _ => false, fun x => ⟨fun h => absurd h (Language.notMem_zero x), fun h => by simp at h⟩,
    ⟨constComputableInPolyTime encodeBits false⟩⟩

/-- The language of all bitstrings (`⊤ : Language Bool`, which is `Set.univ`) is in P. -/
theorem inP_univ : InP (⊤ : Language Bool) :=
  ⟨fun _ => true, fun x => ⟨fun _ => rfl, fun _ => Set.mem_univ x⟩,
    ⟨constComputableInPolyTime encodeBits true⟩⟩

/-- The empty language is in NP. -/
theorem inNP_empty : InNP (0 : Language Bool) :=
  ⟨fun _ => false, 0, ⟨constComputableInPolyTime encodePair false⟩,
    fun x => ⟨fun h => absurd h (Language.notMem_zero x), fun ⟨_, _, h⟩ => by simp at h⟩⟩

/-- The language of all bitstrings is in NP. -/
theorem inNP_univ : InNP (⊤ : Language Bool) :=
  ⟨fun _ => true, 0, ⟨constComputableInPolyTime encodePair true⟩,
    fun x => ⟨fun _ => ⟨[], Nat.zero_le _, rfl⟩, fun _ => Set.mem_univ x⟩⟩

/-- `0 : Language Bool` is the empty set of bitstrings. -/
theorem language_zero_eq_empty : (0 : Language Bool) = (∅ : Set (List Bool)) := rfl

/-- `⊤ : Language Bool` is the set of all bitstrings. -/
theorem language_top_eq_univ : (⊤ : Language Bool) = (Set.univ : Set (List Bool)) := rfl

#print axioms constComputableInPolyTime
#print axioms inP_empty
#print axioms inP_univ
#print axioms inNP_empty
#print axioms inNP_univ

end PvsNpCertificates
