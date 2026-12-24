module

public import PvsNpCertificates.Composition
public import PvsNpCertificates.Complement
public import PvsNpCertificates.ConstantMachine
public import PvsNpCertificates.ReductionSanity
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
Closure properties of the classes of `Statement.lean`.

* `InCoNP` is defined as "the complement is in NP". P is contained in coNP,
  and `PEqNP` implies that NP and coNP coincide.
* P is closed under intersection and union (`inP_inf`, `inP_sup`).
* Every language in NP has a verifier that rejects all certificates longer
  than its certificate bound (`inNP_strict`).
* NP is closed downwards under polynomial-time reductions
  (`inNP_of_reducible`), and under union and intersection (`inNP_sup`,
  `inNP_inf`). NP-completeness passes up along reductions into NP.

The machine constructions, all in the helper namespace `Closure`:

* `any…`: scan the input for a symbol satisfying a predicate;
* `both…`: run two deciders on the same input and combine their answers;
* `pm…`: apply a polynomial-time map to the instance of a tagged pair,
  keeping the certificate;
* `cd…`: replace the certificate of a tagged pair by a unary string whose
  length is the ceiling of (certificate length minus a constant) divided by
  the instance length. Iterating this along the Horner form of a polynomial
  `p` decides "certificate length ≤ p(instance length)" in polynomial time;
* `sel…`: extract one of two certificates packed into one.

The length test is needed for `inNP_of_reducible`: a verifier may accept
over-long certificates for instances outside the language, so before
composing with a reduction the verifier is first made to reject them.

Nothing here bears on whether `PEqNP` or `PNeNP` holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability StateTransition Function

/-! ### coNP -/

/-- `L` is in coNP: its complement is in NP. -/
def InCoNP (L : Language Bool) : Prop := InNP (complement L)

/-- Complementing twice gives the language back. -/
theorem complement_complement (L : Language Bool) : complement (complement L) = L := by
  ext x
  exact not_not

/-- P is contained in coNP. -/
theorem inCoNP_of_inP {L : Language Bool} (h : InP L) : InCoNP L :=
  inP_imp_inNP _ (inP_complement L h)

/-- P is contained in NP ∩ coNP. -/
theorem inNP_and_inCoNP_of_inP {L : Language Bool} (h : InP L) : InNP L ∧ InCoNP L :=
  ⟨inP_imp_inNP L h, inCoNP_of_inP h⟩

/-- A language is in coNP exactly when its complement is in NP, and in NP
exactly when its complement is in coNP. -/
theorem inCoNP_complement_iff (L : Language Bool) : InCoNP (complement L) ↔ InNP L := by
  unfold InCoNP
  rw [complement_complement]

/-- If P = NP then NP = coNP. -/
theorem inNP_iff_inCoNP_of_pEqNP (h : PEqNP) (L : Language Bool) : InNP L ↔ InCoNP L := by
  constructor
  · intro hL
    exact inCoNP_of_inP (h L hL)
  · intro hL
    have h₁ : InP (complement (complement L)) := inP_complement _ (h _ hL)
    rw [complement_complement] at h₁
    exact inP_imp_inNP L h₁

/-- If P = NP then coNP = P. -/
theorem inCoNP_iff_inP_of_pEqNP (h : PEqNP) (L : Language Bool) : InCoNP L ↔ InP L :=
  ⟨fun hL => h L ((inNP_iff_inCoNP_of_pEqNP h L).mpr hL), inCoNP_of_inP⟩

/-- Contrapositive: a language in NP but not in coNP, or in coNP but not in
NP, witnesses P ≠ NP. -/
theorem pNeNP_of_inNP_ne_inCoNP {L : Language Bool} (h : ¬ (InNP L ↔ InCoNP L)) : PNeNP :=
  pNeNP_iff_not_pEqNP.mpr fun hP => h (inNP_iff_inCoNP_of_pEqNP hP L)

#print axioms complement_complement
#print axioms inCoNP_of_inP
#print axioms inNP_and_inCoNP_of_inP
#print axioms inCoNP_complement_iff
#print axioms inNP_iff_inCoNP_of_pEqNP
#print axioms inCoNP_iff_inP_of_pEqNP
#print axioms pNeNP_of_inNP_ne_inCoNP

/-! ### Machine: AnySym -/

namespace Closure

/-- The program of the scanning machine. The internal state is a pair
(flag "the input stack was empty at the last pop", accumulator "some symbol
popped so far satisfied `pred`"). -/
def anyStmt (αΓ : Type) (pred : αΓ → Bool) : TM2.Stmt (constΓ αΓ) Unit (Bool × Bool) :=
  TM2.Stmt.pop false (fun s (o : Option αΓ) => (o.isNone, s.2 || o.any pred))
    (TM2.Stmt.branch (fun v => v.1)
      (TM2.Stmt.push true (fun v => v.2)
        (TM2.Stmt.load (fun _ => (false, false)) TM2.Stmt.halt))
      (TM2.Stmt.load (fun v => (false, v.2)) (TM2.Stmt.goto fun _ => ())))

/-- The machine that scans its input and reports whether some symbol satisfies `pred`. -/
def anyTM (αΓ : Type) [Fintype αΓ] (pred : αΓ → Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := constΓ αΓ
  Λ := Unit
  main := ()
  σ := Bool × Bool
  initialState := (false, false)
  Γk₀Fin := inferInstanceAs (Fintype αΓ)
  m _ := anyStmt αΓ pred

/-- The running configuration with accumulator `acc` and `l` left on the input stack. -/
def anyCfg {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (acc : Bool) (l : List αΓ) :
    (anyTM αΓ pred).Cfg :=
  { l := some (), var := (false, acc), stk := constStk l [] }

theorem any_initList {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (l : List αΓ) :
    initList (anyTM αΓ pred) l = anyCfg pred false l := by
  unfold initList anyCfg
  congr 1
  funext k
  cases k <;> rfl

theorem any_haltList {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (o : List Bool) :
    haltList (anyTM αΓ pred) o =
      ({ l := none, var := (false, false), stk := constStk ([] : List αΓ) o } :
        (anyTM αΓ pred).Cfg) := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem any_step_cons {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (acc : Bool) (a : αΓ)
    (l : List αΓ) :
    (anyTM αΓ pred).step (anyCfg pred acc (a :: l)) =
      some (anyCfg pred (acc || pred a) l) := by
  have h : (anyTM αΓ pred).step (anyCfg pred acc (a :: l)) =
      some ({ l := some (), var := (false, acc || pred a),
              stk := Function.update (constStk (a :: l) []) false l } :
        (anyTM αΓ pred).Cfg) := rfl
  rw [h]
  unfold anyCfg
  congr 2
  funext k
  cases k <;> rfl

theorem any_step_nil {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (acc : Bool) :
    (anyTM αΓ pred).step (anyCfg pred acc ([] : List αΓ)) =
      some (haltList (anyTM αΓ pred) [acc]) := by
  have h : (anyTM αΓ pred).step (anyCfg pred acc ([] : List αΓ)) =
      some ({ l := none, var := (false, false),
              stk := Function.update
                (Function.update (constStk ([] : List αΓ) []) false ([] : List αΓ))
                true ([acc || false] : List Bool) } :
        (anyTM αΓ pred).Cfg) := rfl
  refine h.trans (congrArg some ((?_ : _ = _).trans (any_haltList pred [acc]).symm))
  congr 1
  funext k
  cases k
  · rfl
  · show [acc || false] = [acc]
    rw [Bool.or_false]

theorem any_iterate {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (acc : Bool) (l : List αΓ) :
    (flip bind (anyTM αΓ pred).step)^[l.length + 1] (some (anyCfg pred acc l)) =
      some (haltList (anyTM αΓ pred) [acc || l.any pred]) := by
  induction l generalizing acc with
  | nil =>
    rw [List.any_nil, Bool.or_false]
    exact any_step_nil pred acc
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (anyTM αΓ pred).step (some (anyCfg pred acc (a :: l))) =
        some (anyCfg pred (acc || pred a) l) := any_step_cons pred acc a l
    rw [this, List.any_cons, ← Bool.or_assoc]
    exact ih (acc || pred a)

/-- On any input `l` the scanning machine outputs `[l.any pred]` in `l.length + 1` steps. -/
def anyOutputsInTime {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (l : List αΓ) :
    TM2OutputsInTime (anyTM αΓ pred) l (some [l.any pred]) (l.length + 1) where
  steps := l.length + 1
  evals_in_steps := by
    rw [any_initList]
    have h := any_iterate pred false l
    rw [Bool.false_or] at h
    exact h
  steps_le_m := le_refl _

end Closure

open Closure in
/-- Scanning the encoded input for a symbol satisfying `pred` is computable in
polynomial (indeed linear) time. -/
noncomputable def anyComputableInPolyTime {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (pred : αΓ → Bool) :
    TM2ComputableInPolyTime ea encodeBool (fun a => (ea a).any pred) where
  tm := anyTM αΓ pred
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun a := by
    have h := anyOutputsInTime pred (ea a)
    have e1 : List.map (Equiv.refl αΓ).invFun (ea a) = ea a := by simp
    have e2 : List.map (Equiv.refl Bool).invFun (encodeBool ((ea a).any pred)) =
        [(ea a).any pred] := by
      simp [encodeBool, pure]
    have e3 : (Polynomial.X + 1 : Polynomial ℕ).eval (ea a).length = (ea a).length + 1 := by
      simp
    rw [e3]
    exact e1.symm ▸ e2.symm ▸ h


/-! ### Machine: Both -/

namespace Closure

open PSubsetNP Composition

/-! ### Running two deciders on the same input and combining their answers

Given machines `M₁` and `M₂` with the same input (up to the translation `t`)
we build one machine. Its stacks are those of `M₁`, those of `M₂` and one
scratch stack with the alphabet of `M₁`'s input stack. It runs in six phases.

1. Pop the input (on `M₁`'s input stack) onto the scratch stack.
2. Pop the scratch stack, pushing each symbol back on `M₁`'s input stack and
   its translation on `M₂`'s input stack.
3. Run `M₁`, relabelled; `halt` becomes a jump to phase 4.
4. Pop `M₁`'s answer into a Boolean register and jump to `M₂`'s entry point.
5. Run `M₂`, relabelled; `halt` becomes a jump to phase 6.
6. Pop `M₂`'s answer, push the combined answer, reset the registers, halt.
-/

variable (M₁ M₂ : FinTM2) (t : M₁.Γ M₁.k₀ → M₂.Γ M₂.k₀) (o₁ : M₁.Γ M₁.k₁ → Bool)
  (o₂ : M₂.Γ M₂.k₁ → Bool) (w : Option Bool → Option Bool → M₂.Γ M₂.k₁)

/-- Stack alphabets. `none` is the scratch stack, `some (Sum.inl k)` is stack
`k` of `M₁`, `some (Sum.inr k)` is stack `k` of `M₂`. -/
abbrev bothΓ : Option (M₁.K ⊕ M₂.K) → Type
  | none => M₁.Γ M₁.k₀
  | some (Sum.inl k) => M₁.Γ k
  | some (Sum.inr k) => M₂.Γ k

/-- Labels: `Sum.inl false` and `Sum.inl true` are the loops of phases 1 and
2, `Sum.inr (Sum.inl false)` is phase 4, `Sum.inr (Sum.inl true)` is phase 6,
the rest are the labels of `M₁` and of `M₂`. -/
abbrev bothΛ : Type := Bool ⊕ (Bool ⊕ (M₁.Λ ⊕ M₂.Λ))

/-- Internal states: a state of each machine, a register for the symbol in
transit during phases 1 and 2, and one register for each answer bit. -/
abbrev bothσ : Type := M₁.σ × M₂.σ × Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool

/-- A statement of `M₁`, relabelled; `halt` jumps to phase 4. -/
def bothTr₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (bothTr₁ q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (bothTr₁ q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (bothTr₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (bothTr₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (bothTr₁ q₁) (bothTr₁ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (Sum.inl (f s.1))))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl false))

/-- A statement of `M₂`, relabelled; `halt` jumps to phase 6. -/
def bothTr₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (bothTr₂ q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (bothTr₂ q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (bothTr₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (bothTr₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (bothTr₂ q₁) (bothTr₂ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (Sum.inr (f s.2.1))))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl true))

/-- The program. -/
noncomputable def bothProg : bothΛ M₁ M₂ → TM2.Stmt (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂)
  | Sum.inl false =>
    .pop (some (Sum.inl M₁.k₀)) (fun s (o : Option (M₁.Γ M₁.k₀)) => (s.1, s.2.1, o, s.2.2.2))
      (.branch (fun s => s.2.2.1.isNone) (.goto fun _ => Sum.inl true)
        (pushOpt (Γ := bothΓ M₁ M₂) none (fun s => s.2.2.1)
          (.goto fun _ => Sum.inl false)))
  | Sum.inl true =>
    .pop none (fun s (o : Option (M₁.Γ M₁.k₀)) => (s.1, s.2.1, o, s.2.2.2))
      (.branch (fun s => s.2.2.1.isNone) (.goto fun _ => Sum.inr (Sum.inr (Sum.inl M₁.main)))
        (pushOpt (Γ := bothΓ M₁ M₂) (some (Sum.inl M₁.k₀)) (fun s => s.2.2.1)
          (pushOpt (Γ := bothΓ M₁ M₂) (some (Sum.inr M₂.k₀)) (fun s => s.2.2.1.map t)
            (.goto fun _ => Sum.inl true))))
  | Sum.inr (Sum.inl false) =>
    .pop (some (Sum.inl M₁.k₁))
      (fun s (o : Option (M₁.Γ M₁.k₁)) => (s.1, s.2.1, s.2.2.1, o.map o₁, s.2.2.2.2))
      (.goto fun _ => Sum.inr (Sum.inr (Sum.inr M₂.main)))
  | Sum.inr (Sum.inl true) =>
    .pop (some (Sum.inr M₂.k₁))
      (fun s (o : Option (M₂.Γ M₂.k₁)) => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o.map o₂))
      (.push (some (Sum.inr M₂.k₁)) (fun s => w s.2.2.2.1 s.2.2.2.2)
        (.load (fun s => (s.1, s.2.1, none, none, none)) .halt))
  | Sum.inr (Sum.inr (Sum.inl l)) => bothTr₁ M₁ M₂ (M₁.m l)
  | Sum.inr (Sum.inr (Sum.inr l)) => bothTr₂ M₁ M₂ (M₂.m l)

/-- The combined machine. -/
noncomputable def bothTM : FinTM2 where
  K := Option (M₁.K ⊕ M₂.K)
  kDecidableEq := inferInstance
  kFin := by
    letI := M₁.kFin
    letI := M₂.kFin
    exact inferInstance
  k₀ := some (Sum.inl M₁.k₀)
  k₁ := some (Sum.inr M₂.k₁)
  Γ := bothΓ M₁ M₂
  Λ := bothΛ M₁ M₂
  main := Sum.inl false
  ΛFin := by
    letI := M₁.ΛFin
    letI := M₂.ΛFin
    exact inferInstance
  σ := bothσ M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none, none, none)
  σFin := by
    letI := M₁.σFin
    letI := M₂.σFin
    letI := M₁.Γk₀Fin
    exact inferInstance
  Γk₀Fin := M₁.Γk₀Fin
  m := bothProg M₁ M₂ t o₁ o₂ w

/-! ### Stacks -/

/-- The stacks of the combined machine, given the scratch stack and the
stacks of the two machines. -/
def bothMkStk (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k, List (bothΓ M₁ M₂ k)
  | none => scr
  | some (Sum.inl k) => S₁ k
  | some (Sum.inr k) => S₂ k

variable {M₁ M₂}

@[simp] theorem bothMkStk_scr (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) : bothMkStk M₁ M₂ scr S₁ S₂ none = scr := rfl

@[simp] theorem bothMkStk_one (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) :
    bothMkStk M₁ M₂ scr S₁ S₂ (some (Sum.inl k)) = S₁ k := rfl

@[simp] theorem bothMkStk_two (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) :
    bothMkStk M₁ M₂ scr S₁ S₂ (some (Sum.inr k)) = S₂ k := rfl

theorem both_update_mkStk_scr (scr scr' : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    update (bothMkStk M₁ M₂ scr S₁ S₂) none scr' = bothMkStk M₁ M₂ scr' S₁ S₂ := by
  funext k
  rcases k with _ | k | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem both_update_mkStk_one (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) (x : List (M₁.Γ k)) :
    update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k)) x =
      bothMkStk M₁ M₂ scr (update S₁ k x) S₂ := by
  funext k'
  rcases k' with _ | k' | k'
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k')) x (some (Sum.inl k')) =
        update S₁ k' x k'
      rw [update_self, update_self]
    · have h' : (some (Sum.inl k') : Option (M₁.K ⊕ M₂.K)) ≠ some (Sum.inl k) := by simpa using h
      show update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k)) x (some (Sum.inl k')) =
        update S₁ k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl
  · exact update_of_ne (by simp) ..

theorem both_update_mkStk_two (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) (x : List (M₂.Γ k)) :
    update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k)) x =
      bothMkStk M₁ M₂ scr S₁ (update S₂ k x) := by
  funext k'
  rcases k' with _ | k' | k'
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k')) x (some (Sum.inr k')) =
        update S₂ k' x k'
      rw [update_self, update_self]
    · have h' : (some (Sum.inr k') : Option (M₁.K ⊕ M₂.K)) ≠ some (Sum.inr k) := by simpa using h
      show update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k)) x (some (Sum.inr k')) =
        update S₂ k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl

theorem bothMkStk_nil :
    bothMkStk M₁ M₂ [] (fun _ => []) (fun _ => []) = fun _ => [] := by
  funext k
  rcases k with _ | k | k <;> rfl

/-! ### Phases 3 and 5: simulation of the two machines -/

/-- A configuration of `M₁` as a configuration of the combined machine. A
halted configuration of `M₁` becomes the entry point of phase 4. -/
def bothEmb₁ (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₂ : ∀ k, List (M₂.Γ k)) (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) :
    TM2.Cfg (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl false)) (fun l => Sum.inr (Sum.inr (Sum.inl l)))),
    (c.var, v₂, r), bothMkStk M₁ M₂ scr c.stk S₂⟩

/-- A configuration of `M₂` as a configuration of the combined machine. A
halted configuration of `M₂` becomes the entry point of phase 6. -/
def bothEmb₂ (v₁ : M₁.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) :
    TM2.Cfg (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl true)) (fun l => Sum.inr (Sum.inr (Sum.inr l)))),
    (v₁, c.var, r), bothMkStk M₁ M₂ scr S₁ c.stk⟩

theorem both_stepAux_tr₁ (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₂ : ∀ k, List (M₂.Γ k)) (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ)
    (v : M₁.σ) (S : ∀ k, List (M₁.Γ k)) :
    TM2.stepAux (bothTr₁ M₁ M₂ q) (v, v₂, r) (bothMkStk M₁ M₂ scr S S₂) =
      bothEmb₁ v₂ r scr S₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [bothTr₁, both_update_mkStk_one] using ih _ _
  | peek k f q ih => simpa [bothTr₁] using ih _ _
  | pop k f q ih => simpa [bothTr₁, both_update_mkStk_one] using ih _ _
  | load f q ih => simpa [bothTr₁] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [bothTr₁, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem both_stepAux_tr₂ (v₁ : M₁.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ)
    (v : M₂.σ) (S : ∀ k, List (M₂.Γ k)) :
    TM2.stepAux (bothTr₂ M₁ M₂ q) (v₁, v, r) (bothMkStk M₁ M₂ scr S₁ S) =
      bothEmb₂ v₁ r scr S₁ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [bothTr₂, both_update_mkStk_two] using ih _ _
  | peek k f q ih => simpa [bothTr₂] using ih _ _
  | pop k f q ih => simpa [bothTr₂, both_update_mkStk_two] using ih _ _
  | load f q ih => simpa [bothTr₂] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [bothTr₂, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem both_step_emb₁ (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₂ : ∀ k, List (M₂.Γ k)) (c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ)
    (h : TM2.step M₁.m c = some c') :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) (bothEmb₁ v₂ r scr S₂ c) =
      some (bothEmb₁ v₂ r scr S₂ c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M₁.m l) v S) = some c' := h
    cases h'
    exact congrArg some (both_stepAux_tr₁ v₂ r scr S₂ (M₁.m l) v S)

theorem both_step_emb₂ (v₁ : M₁.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (c c' : TM2.Cfg M₂.Γ M₂.Λ M₂.σ)
    (h : TM2.step M₂.m c = some c') :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) (bothEmb₂ v₁ r scr S₁ c) =
      some (bothEmb₂ v₁ r scr S₁ c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M₂.m l) v S) = some c' := h
    cases h'
    exact congrArg some (both_stepAux_tr₂ v₁ r scr S₁ (M₂.m l) v S)

/-! ### Phase 1: move the input onto the scratch stack -/

theorem both_step_1_cons (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀))
    (b : Option Bool × Option Bool) (g : M₁.Γ M₁.k₀) (u : List (M₁.Γ M₁.k₀))
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inl false), (v₁, v₂, r, b),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ (g :: u)) S₂⟩ =
      some ⟨some (Sum.inl false), (v₁, v₂, some g, b),
        bothMkStk M₁ M₂ (g :: scr) (update S₁ M₁.k₀ u) S₂⟩ := by
  simp only [TM2.step, bothProg, TM2.stepAux, bothMkStk_one, update_self, List.head?_cons,
    Option.isNone_some, Bool.cond_false, List.tail_cons, both_update_mkStk_one,
    update_idem]
  refine congrArg some ((stepAux_pushOpt (Γ := bothΓ M₁ M₂) none
    (fun s : bothσ M₁ M₂ => s.2.2.1) _ (v₁, v₂, some g, b) _ g rfl).trans ?_)
  simp [TM2.stepAux, both_update_mkStk_scr]

theorem both_step_1_nil (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀))
    (b : Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inl false), (v₁, v₂, r, b),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ []) S₂⟩ =
      some ⟨some (Sum.inl true), (v₁, v₂, none, b),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ []) S₂⟩ := by
  simp [TM2.step, bothProg, TM2.stepAux, both_update_mkStk_one]

theorem both_loop_1 (v₁ : M₁.σ) (v₂ : M₂.σ) (b : Option Bool × Option Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (u : List (M₁.Γ M₁.k₀)) :
    ∀ (r : Option (M₁.Γ M₁.k₀)) (scr : List (M₁.Γ M₁.k₀)),
      ∃ r', (flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w)))^[u.length]
          (some ⟨some (Sum.inl false), (v₁, v₂, r, b),
            bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ u) S₂⟩) =
        some ⟨some (Sum.inl false), (v₁, v₂, r', b),
          bothMkStk M₁ M₂ (u.reverse ++ scr) (update S₁ M₁.k₀ []) S₂⟩ := by
  induction u with
  | nil => exact fun r scr => ⟨r, rfl⟩
  | cons g u ih =>
    intro r scr
    obtain ⟨r', hr'⟩ := ih (some g) (g :: scr)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
        (some ⟨some (Sum.inl false), (v₁, v₂, r, b),
          bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ (g :: u)) S₂⟩) =
        some ⟨some (Sum.inl false), (v₁, v₂, some g, b),
          bothMkStk M₁ M₂ (g :: scr) (update S₁ M₁.k₀ u) S₂⟩ :=
      both_step_1_cons t o₁ o₂ w v₁ v₂ r b g u scr S₁ S₂
    rw [this, hr']
    simp

/-! ### Phase 2: copy the scratch stack onto both input stacks -/

theorem both_step_2_cons (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀))
    (b : Option Bool × Option Bool) (g : M₁.Γ M₁.k₀)
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inl true), (v₁, v₂, r, b),
        bothMkStk M₁ M₂ (g :: scr) S₁ S₂⟩ =
      some ⟨some (Sum.inl true), (v₁, v₂, some g, b),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ (g :: S₁ M₁.k₀))
          (update S₂ M₂.k₀ (t g :: S₂ M₂.k₀))⟩ := by
  simp only [TM2.step, bothProg, TM2.stepAux, bothMkStk_scr, List.head?_cons,
    Option.isNone_some, Bool.cond_false, List.tail_cons, both_update_mkStk_scr]
  refine congrArg some ((stepAux_pushOpt (Γ := bothΓ M₁ M₂) (some (Sum.inl M₁.k₀))
    (fun s : bothσ M₁ M₂ => s.2.2.1) _ (v₁, v₂, some g, b) _ g rfl).trans ?_)
  refine (stepAux_pushOpt (Γ := bothΓ M₁ M₂) (some (Sum.inr M₂.k₀))
    (fun s : bothσ M₁ M₂ => s.2.2.1.map t) _ (v₁, v₂, some g, b) _ (t g) rfl).trans ?_
  simp [TM2.stepAux, both_update_mkStk_one, both_update_mkStk_two]

theorem both_step_2_nil (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀))
    (b : Option Bool × Option Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inl true), (v₁, v₂, r, b),
        bothMkStk M₁ M₂ [] S₁ S₂⟩ =
      some ⟨some (Sum.inr (Sum.inr (Sum.inl M₁.main))), (v₁, v₂, none, b),
        bothMkStk M₁ M₂ [] S₁ S₂⟩ := by
  simp [TM2.step, bothProg, TM2.stepAux, both_update_mkStk_scr]

theorem both_loop_2 (v₁ : M₁.σ) (v₂ : M₂.σ) (b : Option Bool × Option Bool)
    (u : List (M₁.Γ M₁.k₀)) :
    ∀ (r : Option (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)),
      ∃ r', (flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w)))^[u.length]
          (some ⟨some (Sum.inl true), (v₁, v₂, r, b), bothMkStk M₁ M₂ u S₁ S₂⟩) =
        some ⟨some (Sum.inl true), (v₁, v₂, r', b),
          bothMkStk M₁ M₂ [] (update S₁ M₁.k₀ (u.reverse ++ S₁ M₁.k₀))
            (update S₂ M₂.k₀ ((u.map t).reverse ++ S₂ M₂.k₀))⟩ := by
  induction u with
  | nil =>
    intro r S₁ S₂
    refine ⟨r, ?_⟩
    simp [update_eq_self]
  | cons g u ih =>
    intro r S₁ S₂
    obtain ⟨r', hr'⟩ := ih (some g) (update S₁ M₁.k₀ (g :: S₁ M₁.k₀))
      (update S₂ M₂.k₀ (t g :: S₂ M₂.k₀))
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
        (some ⟨some (Sum.inl true), (v₁, v₂, r, b), bothMkStk M₁ M₂ (g :: u) S₁ S₂⟩) =
        some ⟨some (Sum.inl true), (v₁, v₂, some g, b),
          bothMkStk M₁ M₂ u (update S₁ M₁.k₀ (g :: S₁ M₁.k₀))
            (update S₂ M₂.k₀ (t g :: S₂ M₂.k₀))⟩ :=
      both_step_2_cons t o₁ o₂ w v₁ v₂ r b g u S₁ S₂
    rw [this, hr']
    simp [update_idem, update_self]

/-! ### Phases 4 and 6: collect the answers -/

theorem both_step_4 (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀)) (b₁ b₂ : Option Bool)
    (x : M₁.Γ M₁.k₁) (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r, b₁, b₂),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₁ [x]) S₂⟩ =
      some ⟨some (Sum.inr (Sum.inr (Sum.inr M₂.main))), (v₁, v₂, r, some (o₁ x), b₂),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₁ []) S₂⟩ := by
  simp [TM2.step, bothProg, TM2.stepAux, both_update_mkStk_one]

theorem both_step_6 (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀)) (b₁ b₂ : Option Bool)
    (y : M₂.Γ M₂.k₁) (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r, b₁, b₂),
        bothMkStk M₁ M₂ scr S₁ (update S₂ M₂.k₁ [y])⟩ =
      some ⟨none, (v₁, v₂, none, none, none),
        bothMkStk M₁ M₂ scr S₁ (update S₂ M₂.k₁ [w b₁ (some (o₂ y))])⟩ := by
  simp [TM2.step, bothProg, TM2.stepAux, both_update_mkStk_two]

/-! ### Initial and halting configurations -/

theorem both_initList (inp : List (M₁.Γ M₁.k₀)) :
    initList (bothTM M₁ M₂ t o₁ o₂ w) inp =
      ⟨some (Sum.inl false), (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩ := by
  refine (initList_eq (bothTM M₁ M₂ t o₁ o₂ w) inp).trans ?_
  show (⟨some (Sum.inl false), (M₁.initialState, M₂.initialState, none, none, none),
    update (fun _ => []) (some (Sum.inl M₁.k₀)) inp⟩ :
      TM2.Cfg (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂)) = _
  rw [← both_update_mkStk_one, bothMkStk_nil]
  rfl

theorem both_haltList (out : List (M₂.Γ M₂.k₁)) :
    haltList (bothTM M₁ M₂ t o₁ o₂ w) out =
      ⟨none, (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ out)⟩ := by
  refine (haltList_eq (bothTM M₁ M₂ t o₁ o₂ w) out).trans ?_
  show (⟨none, (M₁.initialState, M₂.initialState, none, none, none),
    update (fun _ => []) (some (Sum.inr M₂.k₁)) out⟩ :
      TM2.Cfg (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂)) = _
  rw [← both_update_mkStk_two, bothMkStk_nil]
  rfl

/-! ### The whole run -/

/-- If `M₁` maps `inp` to the single symbol `x` in `n₁` steps and `M₂` maps
the translation of `inp` to the single symbol `y` in `n₂` steps, the combined
machine maps `inp` to the combined symbol. -/
theorem both_run (inp : List (M₁.Γ M₁.k₀)) (x : M₁.Γ M₁.k₁) (y : M₂.Γ M₂.k₁) (n₁ n₂ : ℕ)
    (out : List (M₂.Γ M₂.k₁)) (hout : out = [w (some (o₁ x)) (some (o₂ y))])
    (h₁ : (flip bind M₁.step)^[n₁] (some (initList M₁ inp)) = some (haltList M₁ [x]))
    (h₂ : (flip bind M₂.step)^[n₂] (some (initList M₂ (inp.map t))) = some (haltList M₂ [y])) :
    (flip bind (bothTM M₁ M₂ t o₁ o₂ w).step)^[1 + (n₂ + (1 + (n₁ + (1 + (inp.length +
        (1 + inp.length))))))]
        (some (initList (bothTM M₁ M₂ t o₁ o₂ w) inp)) =
      some (haltList (bothTM M₁ M₂ t o₁ o₂ w) out) := by
  subst hout
  refine Eq.trans (congrArg (fun c => (flip bind (bothTM M₁ M₂ t o₁ o₂ w).step)^[1 + (n₂ +
    (1 + (n₁ + (1 + (inp.length + (1 + inp.length))))))] (some c)) (both_initList t o₁ o₂ w inp))
    (Eq.trans ?_ (congrArg some (both_haltList t o₁ o₂ w [w (some (o₁ x)) (some (o₂ y))]).symm))
  show (flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w)))^[1 + (n₂ + (1 + (n₁ + (1 +
      (inp.length + (1 + inp.length))))))]
      (some ⟨some (Sum.inl false), (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩) =
    some ⟨none, (M₁.initialState, M₂.initialState, none, none, none),
      bothMkStk M₁ M₂ [] (fun _ => [])
        (update (fun _ => []) M₂.k₁ [w (some (o₁ x)) (some (o₂ y))])⟩
  rw [initList_eq, haltList_eq] at h₁ h₂
  obtain ⟨r₁, hL1⟩ := both_loop_1 t o₁ o₂ w M₁.initialState M₂.initialState (none, none)
    (fun _ => []) (fun _ => []) inp none []
  rw [List.append_nil, update_nil_nil] at hL1
  have s₁ : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (some ⟨some (Sum.inl false), (M₁.initialState, M₂.initialState, r₁, none, none),
        bothMkStk M₁ M₂ inp.reverse (fun _ => []) (fun _ => [])⟩) =
      some ⟨some (Sum.inl true), (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ inp.reverse (fun _ => []) (fun _ => [])⟩ := by
    have := both_step_1_nil t o₁ o₂ w M₁.initialState M₂.initialState r₁ (none, none)
      inp.reverse (fun _ => []) (fun _ => [])
    rw [update_nil_nil] at this
    exact this
  obtain ⟨r₂, hL2⟩ := both_loop_2 t o₁ o₂ w M₁.initialState M₂.initialState (none, none)
    inp.reverse none (fun _ => []) (fun _ => [])
  rw [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_reverse,
    List.reverse_reverse, List.append_nil] at hL2
  have s₂ : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (some ⟨some (Sum.inl true), (M₁.initialState, M₂.initialState, r₂, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp)
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩) =
      some ⟨some (Sum.inr (Sum.inr (Sum.inl M₁.main))),
        (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp)
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩ :=
    both_step_2_nil t o₁ o₂ w M₁.initialState M₂.initialState r₂ (none, none) _ _
  have hA : (flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w)))^[n₁]
      (some ⟨some (Sum.inr (Sum.inr (Sum.inl M₁.main))),
        (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp)
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩) =
      some ⟨some (Sum.inr (Sum.inl false)),
        (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₁ [x])
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩ :=
    iterate_emb (TM2.step M₁.m) (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (bothEmb₁ M₂.initialState (none, none, none) [] (update (fun _ => []) M₂.k₀ (inp.map t)))
      (both_step_emb₁ t o₁ o₂ w M₂.initialState (none, none, none) []
        (update (fun _ => []) M₂.k₀ (inp.map t))) n₁ _ _ h₁
  have s₄ : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (some ⟨some (Sum.inr (Sum.inl false)),
        (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₁ [x])
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩) =
      some ⟨some (Sum.inr (Sum.inr (Sum.inr M₂.main))),
        (M₁.initialState, M₂.initialState, none, some (o₁ x), none),
        bothMkStk M₁ M₂ [] (fun _ => [])
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩ := by
    have := both_step_4 t o₁ o₂ w M₁.initialState M₂.initialState none none none x []
      (fun _ => []) (update (fun _ => []) M₂.k₀ (inp.map t))
    rw [update_nil_nil] at this
    exact this
  have hD : (flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w)))^[n₂]
      (some ⟨some (Sum.inr (Sum.inr (Sum.inr M₂.main))),
        (M₁.initialState, M₂.initialState, none, some (o₁ x), none),
        bothMkStk M₁ M₂ [] (fun _ => [])
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩) =
      some ⟨some (Sum.inr (Sum.inl true)),
        (M₁.initialState, M₂.initialState, none, some (o₁ x), none),
        bothMkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ [y])⟩ :=
    iterate_emb (TM2.step M₂.m) (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (bothEmb₂ M₁.initialState (none, some (o₁ x), none) [] (fun _ => []))
      (both_step_emb₂ t o₁ o₂ w M₁.initialState (none, some (o₁ x), none) []
        (fun _ => [])) n₂ _ _ h₂
  have s₆ : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (some ⟨some (Sum.inr (Sum.inl true)),
        (M₁.initialState, M₂.initialState, none, some (o₁ x), none),
        bothMkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ [y])⟩) =
      some ⟨none, (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (fun _ => [])
          (update (fun _ => []) M₂.k₁ [w (some (o₁ x)) (some (o₂ y))])⟩ :=
    both_step_6 t o₁ o₂ w M₁.initialState M₂.initialState none (some (o₁ x)) none y []
      (fun _ => []) (fun _ => [])
  rw [iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_one, hL1, s₁, hL2, s₂,
    hA, s₄, hD]
  exact s₆

/-- `both_run` in the form needed by `bothComputableInPolyTime`. -/
theorem both_evals {αΓ : Type} (e₁ : M₁.Γ M₁.k₀ ≃ αΓ) (e₂ : M₂.Γ M₂.k₀ ≃ αΓ)
    (p₁ : M₁.Γ M₁.k₁ ≃ Bool) (p₂ : M₂.Γ M₂.k₁ ≃ Bool) (op : Bool → Bool → Bool)
    (l : List αΓ) (b₁ b₂ : Bool) (n₁ n₂ : ℕ)
    (h₁ : (flip bind M₁.step)^[n₁] (some (initList M₁ (l.map e₁.invFun))) =
      some (haltList M₁ (List.map p₁.invFun (encodeBool b₁))))
    (h₂ : (flip bind M₂.step)^[n₂] (some (initList M₂ (l.map e₂.invFun))) =
      some (haltList M₂ (List.map p₂.invFun (encodeBool b₂)))) :
    (flip bind (bothTM M₁ M₂ (fun s => e₂.invFun (e₁ s)) p₁ p₂
        (fun a b => p₂.invFun (op (a.getD false) (b.getD false)))).step)^[1 + (n₂ + (1 + (n₁ +
          (1 + (l.length + (1 + l.length))))))]
        (some (initList (bothTM M₁ M₂ (fun s => e₂.invFun (e₁ s)) p₁ p₂
          (fun a b => p₂.invFun (op (a.getD false) (b.getD false)))) (l.map e₁.invFun))) =
      some (haltList (bothTM M₁ M₂ (fun s => e₂.invFun (e₁ s)) p₁ p₂
          (fun a b => p₂.invFun (op (a.getD false) (b.getD false))))
        (List.map p₂.invFun (encodeBool (op b₁ b₂)))) := by
  have h₂' : (flip bind M₂.step)^[n₂] (some (initList M₂
      ((l.map e₁.invFun).map (fun s => e₂.invFun (e₁ s))))) =
      some (haltList M₂ [p₂.invFun b₂]) := by
    rw [map_trans e₁ e₂ l]
    exact h₂
  have h₁' : (flip bind M₁.step)^[n₁] (some (initList M₁ (l.map e₁.invFun))) =
      some (haltList M₁ [p₁.invFun b₁]) := h₁
  have hout : List.map p₂.invFun (encodeBool (op b₁ b₂)) =
      [p₂.invFun (op ((some (p₁ (p₁.invFun b₁))).getD false)
        ((some (p₂ (p₂.invFun b₂))).getD false))] := by
    show [p₂.invFun (op b₁ b₂)] = _
    simp
  have := both_run (fun s => e₂.invFun (e₁ s)) p₁ p₂
    (fun a b => p₂.invFun (op (a.getD false) (b.getD false))) (l.map e₁.invFun)
    (p₁.invFun b₁) (p₂.invFun b₂) n₁ n₂ (List.map p₂.invFun (encodeBool (op b₁ b₂))) hout h₁' h₂'
  rw [List.length_map] at this
  exact this

/-- The step count of `both_run` is bounded by a polynomial in the input
length. -/
theorem both_time (q₁ q₂ : Polynomial ℕ) (N n₁ n₂ : ℕ) (h₁ : n₁ ≤ q₁.eval N)
    (h₂ : n₂ ≤ q₂.eval N) :
    1 + (n₂ + (1 + (n₁ + (1 + (N + (1 + N)))))) ≤
      (q₁ + q₂ + Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval N := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  omega

end Closure

open Closure PSubsetNP Composition in
/-- Run two polynomial-time deciders on the same input and combine their
answer bits with `op`. -/
noncomputable def bothComputableInPolyTime {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (op : Bool → Bool → Bool)
    (hf : TM2ComputableInPolyTime ea encodeBool f) (hg : TM2ComputableInPolyTime ea encodeBool g) :
    TM2ComputableInPolyTime ea encodeBool (fun a => op (f a) (g a)) where
  tm := bothTM hf.tm hg.tm (fun s => hg.inputAlphabet.invFun (hf.inputAlphabet s))
    hf.outputAlphabet hg.outputAlphabet
    (fun a b => hg.outputAlphabet.invFun (op (a.getD false) (b.getD false)))
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  time := hf.time + hg.time + Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  outputsFun := fun a =>
    { steps := 1 + ((hg.outputsFun a).steps + (1 + ((hf.outputsFun a).steps +
        (1 + ((ea a).length + (1 + (ea a).length))))))
      evals_in_steps := both_evals hf.inputAlphabet hg.inputAlphabet hf.outputAlphabet
        hg.outputAlphabet op (ea a) (f a) (g a) _ _
        (hf.outputsFun a).evals_in_steps (hg.outputsFun a).evals_in_steps
      steps_le_m := both_time hf.time hg.time _ _ _ (hf.outputsFun a).steps_le_m
        (hg.outputsFun a).steps_le_m }


/-! ### Machine: PairMap -/

namespace Closure

open PSubsetNP Composition

/-! ### Applying a polynomial-time map to the first component of a tagged pair

Given a machine `M` computing `r` on bitstrings we build a machine mapping
the encoded pair `(x, c)` to the encoded pair `(r x, c)`. Its stacks are an
io stack (both input and output, alphabet `Bool ⊕ Bool`), a scratch stack
(alphabet `Bool ⊕ Bool`) and the stacks of `M`. It runs in five phases.

1. Pop the io stack onto the scratch stack (reversing the input).
2. Pop the scratch stack: certificate symbols go back on the io stack,
   instance symbols are translated and pushed on `M`'s input stack.
3. Run `M`, relabelled; `halt` becomes a jump to phase 4.
4. Pop `M`'s output stack onto the scratch stack, tagging with `Sum.inl`.
5. Pop the scratch stack onto the io stack, then halt.
-/

variable (M : FinTM2) (a : Bool → M.Γ M.k₀) (b : M.Γ M.k₁ → Bool)

/-- Stack alphabets. `none` is the io stack, `some none` is the scratch
stack, `some (some k)` is stack `k` of `M`. -/
abbrev pmΓ : Option (Option M.K) → Type
  | none => Bool ⊕ Bool
  | some none => Bool ⊕ Bool
  | some (some k) => M.Γ k

/-- Labels: `Sum.inl false`, `Sum.inl true`, `Sum.inr (Sum.inl false)` and
`Sum.inr (Sum.inl true)` are the loops of phases 1, 2, 4 and 5; the rest are
the labels of `M`. -/
abbrev pmΛ : Type := Bool ⊕ (Bool ⊕ M.Λ)

/-- Internal states: a state of `M` and a register for the symbol in transit. -/
abbrev pmσ : Type := M.σ × Option (Bool ⊕ Bool)

/-- The symbol held in the register (with an irrelevant default). -/
def pmSym (o : Option (Bool ⊕ Bool)) : Bool ⊕ Bool := o.getD (Sum.inl false)

/-- The bit of the symbol held in the register. -/
def pmBit (o : Option (Bool ⊕ Bool)) : Bool := (pmSym o).elim id id

/-- Whether the symbol held in the register is an instance symbol. -/
def pmLeft (o : Option (Bool ⊕ Bool)) : Bool := (pmSym o).isLeft

/-- A statement of `M`, relabelled; `halt` jumps to phase 4. -/
def pmTr : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (pmΓ M) (pmΛ M) (pmσ M)
  | .push k f q => .push (some (some k)) (fun s => f s.1) (pmTr q)
  | .peek k f q => .peek (some (some k)) (fun s o => (f s.1 o, s.2)) (pmTr q)
  | .pop k f q => .pop (some (some k)) (fun s o => (f s.1 o, s.2)) (pmTr q)
  | .load f q => .load (fun s => (f s.1, s.2)) (pmTr q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (pmTr q₁) (pmTr q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (f s.1)))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl false))

/-- The program. -/
def pmProg : pmΛ M → TM2.Stmt (pmΓ M) (pmΛ M) (pmσ M)
  | Sum.inl false =>
    .pop none (fun s (o : Option (Bool ⊕ Bool)) => (s.1, o))
      (.branch (fun s => s.2.isNone) (.goto fun _ => Sum.inl true)
        (.push (some none) (fun s => pmSym s.2) (.goto fun _ => Sum.inl false)))
  | Sum.inl true =>
    .pop (some none) (fun s (o : Option (Bool ⊕ Bool)) => (s.1, o))
      (.branch (fun s => s.2.isNone) (.goto fun _ => Sum.inr (Sum.inr M.main))
        (.branch (fun s => pmLeft s.2)
          (.push (some (some M.k₀)) (fun s => a (pmBit s.2)) (.goto fun _ => Sum.inl true))
          (.push none (fun s => pmSym s.2) (.goto fun _ => Sum.inl true))))
  | Sum.inr (Sum.inl false) =>
    .pop (some (some M.k₁))
      (fun s (o : Option (M.Γ M.k₁)) => (s.1, o.map (fun g => Sum.inl (b g))))
      (.branch (fun s => s.2.isNone) (.goto fun _ => Sum.inr (Sum.inl true))
        (.push (some none) (fun s => pmSym s.2) (.goto fun _ => Sum.inr (Sum.inl false))))
  | Sum.inr (Sum.inl true) =>
    .pop (some none) (fun s (o : Option (Bool ⊕ Bool)) => (s.1, o))
      (.branch (fun s => s.2.isNone) .halt
        (.push none (fun s => pmSym s.2) (.goto fun _ => Sum.inr (Sum.inl true))))
  | Sum.inr (Sum.inr l) => pmTr M (M.m l)

/-- The machine. -/
def pmTM : FinTM2 where
  K := Option (Option M.K)
  kDecidableEq := inferInstance
  kFin := by
    letI := M.kFin
    exact inferInstance
  k₀ := none
  k₁ := none
  Γ := pmΓ M
  Λ := pmΛ M
  main := Sum.inl false
  ΛFin := by
    letI := M.ΛFin
    exact inferInstance
  σ := pmσ M
  initialState := (M.initialState, none)
  σFin := by
    letI := M.σFin
    exact inferInstance
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := pmProg M a b

/-! ### Stacks -/

/-- The stacks of the machine, given the io stack, the scratch stack and the
stacks of `M`. -/
def pmMkStk (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) : ∀ k, List (pmΓ M k)
  | none => io
  | some none => scr
  | some (some k) => S k

variable {M}

@[simp] theorem pmMkStk_io (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    pmMkStk M io scr S none = io := rfl

@[simp] theorem pmMkStk_scr (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    pmMkStk M io scr S (some none) = scr := rfl

@[simp] theorem pmMkStk_main (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) (k : M.K) :
    pmMkStk M io scr S (some (some k)) = S k := rfl

theorem pm_update_io (io io' scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    update (pmMkStk M io scr S) none io' = pmMkStk M io' scr S := by
  funext k
  rcases k with _ | _ | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem pm_update_scr (io scr scr' : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    update (pmMkStk M io scr S) (some none) scr' = pmMkStk M io scr' S := by
  funext k
  rcases k with _ | _ | k
  · exact update_of_ne (by simp) ..
  · exact update_self ..
  · exact update_of_ne (by simp) ..

theorem pm_update_main (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (x : List (M.Γ k)) :
    update (pmMkStk M io scr S) (some (some k)) x = pmMkStk M io scr (update S k x) := by
  funext k'
  rcases k' with _ | _ | k'
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (pmMkStk M io scr S) (some (some k')) x (some (some k')) = update S k' x k'
      rw [update_self, update_self]
    · have h' : (some (some k') : Option (Option M.K)) ≠ some (some k) := by simpa using h
      show update (pmMkStk M io scr S) (some (some k)) x (some (some k')) = update S k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl

theorem pmMkStk_nil : pmMkStk M [] [] (fun _ => []) = fun _ => [] := by
  funext k
  rcases k with _ | _ | k <;> rfl

/-! ### Phase 3: simulation of `M` -/

/-- A configuration of `M` as a configuration of the machine. A halted
configuration of `M` becomes the entry point of phase 4. -/
def pmEmb (r : Option (Bool ⊕ Bool)) (io scr : List (Bool ⊕ Bool))
    (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmΓ M) (pmΛ M) (pmσ M) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl false)) (fun l => Sum.inr (Sum.inr l))), (c.var, r),
    pmMkStk M io scr c.stk⟩

theorem pm_stepAux_tr (r : Option (Bool ⊕ Bool)) (io scr : List (Bool ⊕ Bool))
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (pmTr M q) (v, r) (pmMkStk M io scr S) = pmEmb r io scr (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [pmTr, pm_update_main] using ih _ _
  | peek k f q ih => simpa [pmTr] using ih _ _
  | pop k f q ih => simpa [pmTr, pm_update_main] using ih _ _
  | load f q ih => simpa [pmTr] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pmTr, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem pm_step_emb (r : Option (Bool ⊕ Bool)) (io scr : List (Bool ⊕ Bool))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (pmProg M a b) (pmEmb r io scr c) = some (pmEmb r io scr c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    cases h'
    exact congrArg some (pm_stepAux_tr r io scr (M.m l) v S)

/-! ### Phase 1: move the io stack onto the scratch stack -/

theorem pm_step_1_cons (v : M.σ) (r : Option (Bool ⊕ Bool)) (s : Bool ⊕ Bool)
    (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inl false), (v, r), pmMkStk M (s :: io) scr S⟩ =
      some ⟨some (Sum.inl false), (v, some s), pmMkStk M io (s :: scr) S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_io, pm_update_scr, pmSym]

theorem pm_step_1_nil (v : M.σ) (r : Option (Bool ⊕ Bool))
    (scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inl false), (v, r), pmMkStk M [] scr S⟩ =
      some ⟨some (Sum.inl true), (v, none), pmMkStk M [] scr S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_io]

theorem pm_loop_1 (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List (Bool ⊕ Bool)) :
    ∀ (r : Option (Bool ⊕ Bool)) (scr : List (Bool ⊕ Bool)),
      ∃ r', (flip bind (TM2.step (pmProg M a b)))^[w.length]
          (some ⟨some (Sum.inl false), (v, r), pmMkStk M w scr S⟩) =
        some ⟨some (Sum.inl false), (v, r'), pmMkStk M [] (w.reverse ++ scr) S⟩ := by
  induction w with
  | nil => exact fun r scr => ⟨r, rfl⟩
  | cons s w ih =>
    intro r scr
    obtain ⟨r', hr'⟩ := ih (some s) (s :: scr)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (pmProg M a b))
        (some ⟨some (Sum.inl false), (v, r), pmMkStk M (s :: w) scr S⟩) =
        some ⟨some (Sum.inl false), (v, some s), pmMkStk M w (s :: scr) S⟩ :=
      pm_step_1_cons a b v r s w scr S
    rw [this, hr']
    simp

/-! ### Phase 2: distribute the scratch stack -/

theorem pm_step_2_inr (v : M.σ) (r : Option (Bool ⊕ Bool)) (d : Bool)
    (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inl true), (v, r), pmMkStk M io (Sum.inr d :: scr) S⟩ =
      some ⟨some (Sum.inl true), (v, some (Sum.inr d)), pmMkStk M (Sum.inr d :: io) scr S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_io, pm_update_scr, pmSym, pmLeft]

theorem pm_step_2_inl (v : M.σ) (r : Option (Bool ⊕ Bool)) (d : Bool)
    (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inl true), (v, r), pmMkStk M io (Sum.inl d :: scr) S⟩ =
      some ⟨some (Sum.inl true), (v, some (Sum.inl d)),
        pmMkStk M io scr (update S M.k₀ (a d :: S M.k₀))⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_scr, pm_update_main, pmSym, pmLeft, pmBit]

theorem pm_step_2_nil (v : M.σ) (r : Option (Bool ⊕ Bool))
    (io : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inl true), (v, r), pmMkStk M io [] S⟩ =
      some ⟨some (Sum.inr (Sum.inr M.main)), (v, none), pmMkStk M io [] S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_scr]

theorem pm_loop_2r (v : M.σ) (S : ∀ k, List (M.Γ k)) (rest : List (Bool ⊕ Bool))
    (c : List Bool) :
    ∀ (r : Option (Bool ⊕ Bool)) (io : List (Bool ⊕ Bool)),
      ∃ r', (flip bind (TM2.step (pmProg M a b)))^[c.length]
          (some ⟨some (Sum.inl true), (v, r), pmMkStk M io (c.map Sum.inr ++ rest) S⟩) =
        some ⟨some (Sum.inl true), (v, r'),
          pmMkStk M (c.reverse.map Sum.inr ++ io) rest S⟩ := by
  induction c with
  | nil => exact fun r io => ⟨r, rfl⟩
  | cons d c ih =>
    intro r io
    obtain ⟨r', hr'⟩ := ih (some (Sum.inr d)) (Sum.inr d :: io)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply, List.map_cons, List.cons_append]
    have : flip bind (TM2.step (pmProg M a b))
        (some ⟨some (Sum.inl true), (v, r),
          pmMkStk M io (Sum.inr d :: (c.map Sum.inr ++ rest)) S⟩) =
        some ⟨some (Sum.inl true), (v, some (Sum.inr d)),
          pmMkStk M (Sum.inr d :: io) (c.map Sum.inr ++ rest) S⟩ :=
      pm_step_2_inr a b v r d io (c.map Sum.inr ++ rest) S
    rw [this, hr']
    simp

theorem pm_loop_2l (v : M.σ) (io rest : List (Bool ⊕ Bool)) (x : List Bool) :
    ∀ (r : Option (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)),
      ∃ r', (flip bind (TM2.step (pmProg M a b)))^[x.length]
          (some ⟨some (Sum.inl true), (v, r), pmMkStk M io (x.map Sum.inl ++ rest) S⟩) =
        some ⟨some (Sum.inl true), (v, r'),
          pmMkStk M io rest (update S M.k₀ ((x.map a).reverse ++ S M.k₀))⟩ := by
  induction x with
  | nil =>
    intro r S
    refine ⟨r, ?_⟩
    simp [update_eq_self]
  | cons d x ih =>
    intro r S
    obtain ⟨r', hr'⟩ := ih (some (Sum.inl d)) (update S M.k₀ (a d :: S M.k₀))
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply, List.map_cons, List.cons_append]
    have : flip bind (TM2.step (pmProg M a b))
        (some ⟨some (Sum.inl true), (v, r),
          pmMkStk M io (Sum.inl d :: (x.map Sum.inl ++ rest)) S⟩) =
        some ⟨some (Sum.inl true), (v, some (Sum.inl d)),
          pmMkStk M io (x.map Sum.inl ++ rest) (update S M.k₀ (a d :: S M.k₀))⟩ :=
      pm_step_2_inl a b v r d io (x.map Sum.inl ++ rest) S
    rw [this, hr']
    simp [update_idem, update_self]

/-! ### Phase 4: move `M`'s output onto the scratch stack, tagging -/

theorem pm_step_4_cons (v : M.σ) (r : Option (Bool ⊕ Bool)) (g : M.Γ M.k₁)
    (w : List (M.Γ M.k₁)) (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inr (Sum.inl false)), (v, r),
        pmMkStk M io scr (update S M.k₁ (g :: w))⟩ =
      some ⟨some (Sum.inr (Sum.inl false)), (v, some (Sum.inl (b g))),
        pmMkStk M io (Sum.inl (b g) :: scr) (update S M.k₁ w)⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_scr, pm_update_main, pmSym, update_idem]

theorem pm_step_4_nil (v : M.σ) (r : Option (Bool ⊕ Bool))
    (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inr (Sum.inl false)), (v, r),
        pmMkStk M io scr (update S M.k₁ [])⟩ =
      some ⟨some (Sum.inr (Sum.inl true)), (v, none),
        pmMkStk M io scr (update S M.k₁ [])⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_main]

theorem pm_loop_4 (v : M.σ) (io : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k))
    (w : List (M.Γ M.k₁)) :
    ∀ (r : Option (Bool ⊕ Bool)) (scr : List (Bool ⊕ Bool)),
      ∃ r', (flip bind (TM2.step (pmProg M a b)))^[w.length]
          (some ⟨some (Sum.inr (Sum.inl false)), (v, r),
            pmMkStk M io scr (update S M.k₁ w)⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (v, r'),
          pmMkStk M io (((w.map b).map Sum.inl).reverse ++ scr) (update S M.k₁ [])⟩ := by
  induction w with
  | nil => exact fun r scr => ⟨r, rfl⟩
  | cons g w ih =>
    intro r scr
    obtain ⟨r', hr'⟩ := ih (some (Sum.inl (b g))) (Sum.inl (b g) :: scr)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (pmProg M a b))
        (some ⟨some (Sum.inr (Sum.inl false)), (v, r),
          pmMkStk M io scr (update S M.k₁ (g :: w))⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (v, some (Sum.inl (b g))),
          pmMkStk M io (Sum.inl (b g) :: scr) (update S M.k₁ w)⟩ :=
      pm_step_4_cons a b v r g w io scr S
    rw [this, hr']
    simp

/-! ### Phase 5: move the scratch stack onto the io stack -/

theorem pm_step_5_cons (v : M.σ) (r : Option (Bool ⊕ Bool)) (s : Bool ⊕ Bool)
    (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inr (Sum.inl true)), (v, r),
        pmMkStk M io (s :: scr) S⟩ =
      some ⟨some (Sum.inr (Sum.inl true)), (v, some s), pmMkStk M (s :: io) scr S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_io, pm_update_scr, pmSym]

theorem pm_step_5_nil (v : M.σ) (r : Option (Bool ⊕ Bool))
    (io : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inr (Sum.inl true)), (v, r), pmMkStk M io [] S⟩ =
      some ⟨none, (v, none), pmMkStk M io [] S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_scr]

theorem pm_loop_5 (v : M.σ) (S : ∀ k, List (M.Γ k)) (u : List (Bool ⊕ Bool)) :
    ∀ (r : Option (Bool ⊕ Bool)) (io : List (Bool ⊕ Bool)),
      ∃ r', (flip bind (TM2.step (pmProg M a b)))^[u.length]
          (some ⟨some (Sum.inr (Sum.inl true)), (v, r), pmMkStk M io u S⟩) =
        some ⟨some (Sum.inr (Sum.inl true)), (v, r'), pmMkStk M (u.reverse ++ io) [] S⟩ := by
  induction u with
  | nil => exact fun r io => ⟨r, rfl⟩
  | cons s u ih =>
    intro r io
    obtain ⟨r', hr'⟩ := ih (some s) (s :: io)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (pmProg M a b))
        (some ⟨some (Sum.inr (Sum.inl true)), (v, r), pmMkStk M io (s :: u) S⟩) =
        some ⟨some (Sum.inr (Sum.inl true)), (v, some s), pmMkStk M (s :: io) u S⟩ :=
      pm_step_5_cons a b v r s io u S
    rw [this, hr']
    simp

/-! ### Initial and halting configurations -/

theorem pm_initList (w : List (Bool ⊕ Bool)) :
    initList (pmTM M a b) w =
      ⟨some (Sum.inl false), (M.initialState, none), pmMkStk M w [] (fun _ => [])⟩ := by
  refine (initList_eq (pmTM M a b) w).trans ?_
  show (⟨some (Sum.inl false), (M.initialState, none), update (fun _ => []) none w⟩ :
      TM2.Cfg (pmΓ M) (pmΛ M) (pmσ M)) = _
  rw [← pm_update_io [] w [] (fun _ => []), pmMkStk_nil]
  rfl

theorem pm_haltList (out : List (Bool ⊕ Bool)) :
    haltList (pmTM M a b) out =
      ⟨none, (M.initialState, none), pmMkStk M out [] (fun _ => [])⟩ := by
  refine (haltList_eq (pmTM M a b) out).trans ?_
  show (⟨none, (M.initialState, none), update (fun _ => []) none out⟩ :
      TM2.Cfg (pmΓ M) (pmΛ M) (pmσ M)) = _
  rw [← pm_update_io [] out [] (fun _ => []), pmMkStk_nil]
  rfl

theorem pm_encodePair_length (x c : List Bool) :
    (encodePair (x, c)).length = x.length + c.length := by
  simp [encodePair]

theorem pm_encodePair_reverse (x c : List Bool) :
    (encodePair (x, c)).reverse = c.reverse.map Sum.inr ++ x.reverse.map Sum.inl := by
  simp [encodePair]

/-! ### The whole run -/

/-- If `M` maps the translation of `x` to `mid` in `n` steps, the machine
maps the pair `(x, c)` to the pair `(mid.map b, c)`. -/
theorem pm_run (x c : List Bool) (mid : List (M.Γ M.k₁)) (n : ℕ)
    (hM : (flip bind M.step)^[n] (some (initList M (x.map a))) = some (haltList M mid))
    (w : List (Bool ⊕ Bool)) (hw : w = encodePair (x, c))
    (out : List (Bool ⊕ Bool)) (hout : out = encodePair (mid.map b, c)) :
    (flip bind (pmTM M a b).step)^[1 + (mid.length + (1 + (mid.length + (n + (1 + (x.length +
        (c.length + (1 + (x.length + c.length)))))))))]
        (some (initList (pmTM M a b) w)) =
      some (haltList (pmTM M a b) out) := by
  subst hw hout
  refine Eq.trans (congrArg (fun k => (flip bind (pmTM M a b).step)^[1 + (mid.length + (1 +
    (mid.length + (n + (1 + (x.length + (c.length + (1 + (x.length + c.length)))))))))] (some k))
    (pm_initList a b (encodePair (x, c))))
    (Eq.trans ?_ (congrArg some (pm_haltList a b (encodePair (mid.map b, c))).symm))
  show (flip bind (TM2.step (pmProg M a b)))^[1 + (mid.length + (1 + (mid.length + (n + (1 +
      (x.length + (c.length + (1 + (x.length + c.length)))))))))]
      (some ⟨some (Sum.inl false), (M.initialState, none),
        pmMkStk M (encodePair (x, c)) [] (fun _ => [])⟩) =
    some ⟨none, (M.initialState, none), pmMkStk M (encodePair (mid.map b, c)) [] (fun _ => [])⟩
  rw [initList_eq, haltList_eq] at hM
  obtain ⟨r₁, h1⟩ := pm_loop_1 a b M.initialState (fun _ => []) (encodePair (x, c)) none []
  rw [pm_encodePair_length, List.append_nil, pm_encodePair_reverse] at h1
  have s1 : flip bind (TM2.step (pmProg M a b))
      (some ⟨some (Sum.inl false), (M.initialState, r₁),
        pmMkStk M [] (c.reverse.map Sum.inr ++ x.reverse.map Sum.inl) (fun _ => [])⟩) =
      some ⟨some (Sum.inl true), (M.initialState, none),
        pmMkStk M [] (c.reverse.map Sum.inr ++ x.reverse.map Sum.inl) (fun _ => [])⟩ :=
    pm_step_1_nil a b M.initialState r₁ _ _
  obtain ⟨r₂, h2⟩ := pm_loop_2r a b M.initialState (fun _ => []) (x.reverse.map Sum.inl)
    c.reverse none []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h2
  obtain ⟨r₃, h3⟩ := pm_loop_2l a b M.initialState (c.map Sum.inr) [] x.reverse r₂
    (fun _ => [])
  have e : (List.map a x.reverse).reverse = x.map a := by
    rw [List.map_reverse, List.reverse_reverse]
  rw [List.length_reverse, e] at h3
  simp only [List.append_nil] at h3
  have s2 : flip bind (TM2.step (pmProg M a b))
      (some ⟨some (Sum.inl true), (M.initialState, r₃),
        pmMkStk M (c.map Sum.inr) [] (update (fun _ => []) M.k₀ (x.map a))⟩) =
      some ⟨some (Sum.inr (Sum.inr M.main)), (M.initialState, none),
        pmMkStk M (c.map Sum.inr) [] (update (fun _ => []) M.k₀ (x.map a))⟩ :=
    pm_step_2_nil a b M.initialState r₃ _ _
  have hA : (flip bind (TM2.step (pmProg M a b)))^[n]
      (some ⟨some (Sum.inr (Sum.inr M.main)), (M.initialState, none),
        pmMkStk M (c.map Sum.inr) [] (update (fun _ => []) M.k₀ (x.map a))⟩) =
      some ⟨some (Sum.inr (Sum.inl false)), (M.initialState, none),
        pmMkStk M (c.map Sum.inr) [] (update (fun _ => []) M.k₁ mid)⟩ :=
    iterate_emb (TM2.step M.m) (TM2.step (pmProg M a b))
      (pmEmb none (c.map Sum.inr) [])
      (pm_step_emb a b none (c.map Sum.inr) []) n _ _ hM
  obtain ⟨r₄, h4⟩ := pm_loop_4 a b M.initialState (c.map Sum.inr) (fun _ => []) mid none []
  rw [List.append_nil, update_nil_nil] at h4
  have s4 : flip bind (TM2.step (pmProg M a b))
      (some ⟨some (Sum.inr (Sum.inl false)), (M.initialState, r₄),
        pmMkStk M (c.map Sum.inr) ((mid.map b).map Sum.inl).reverse (fun _ => [])⟩) =
      some ⟨some (Sum.inr (Sum.inl true)), (M.initialState, none),
        pmMkStk M (c.map Sum.inr) ((mid.map b).map Sum.inl).reverse (fun _ => [])⟩ := by
    have := pm_step_4_nil a b M.initialState r₄ (c.map Sum.inr)
      ((mid.map b).map Sum.inl).reverse (fun _ => [])
    rw [update_nil_nil] at this
    exact this
  obtain ⟨r₅, h5⟩ := pm_loop_5 a b M.initialState (fun _ => [])
    ((mid.map b).map Sum.inl).reverse none (c.map Sum.inr)
  rw [List.length_reverse, List.length_map, List.length_map, List.reverse_reverse] at h5
  have s5 : flip bind (TM2.step (pmProg M a b))
      (some ⟨some (Sum.inr (Sum.inl true)), (M.initialState, r₅),
        pmMkStk M ((mid.map b).map Sum.inl ++ c.map Sum.inr) [] (fun _ => [])⟩) =
      some ⟨none, (M.initialState, none),
        pmMkStk M ((mid.map b).map Sum.inl ++ c.map Sum.inr) [] (fun _ => [])⟩ :=
    pm_step_5_nil a b M.initialState r₅ _ _
  rw [iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, iterate_one, h1, s1, h2, h3, s2,
    hA, h4, s4, h5]
  exact s5

/-- `pm_run` in the form needed by `pairMapComputableInPolyTime`. -/
theorem pm_evals (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool) (x c y : List Bool) (n : ℕ)
    (hM : (flip bind M.step)^[n] (some (initList M (List.map ei.invFun x))) =
      some (haltList M (List.map eo.invFun y)))
    (w : List (Bool ⊕ Bool)) (hw : w = encodePair (x, c))
    (out : List (Bool ⊕ Bool)) (hout : out = encodePair (y, c)) :
    (flip bind (pmTM M ei.invFun (fun g => eo g)).step)^[1 + (y.length + (1 + (y.length +
        (n + (1 + (x.length + (c.length + (1 + (x.length + c.length)))))))))]
        (some (initList (pmTM M ei.invFun (fun g => eo g)) w)) =
      some (haltList (pmTM M ei.invFun (fun g => eo g)) out) := by
  have hy : (List.map eo.invFun y).map (fun g => eo g) = y := by
    rw [List.map_map]
    simp
  have := pm_run ei.invFun (fun g => eo g) x c (List.map eo.invFun y) n hM w hw out
    (by rw [hy]; exact hout)
  rw [List.length_map] at this
  exact this

/-- The step count of `pm_run` is bounded by a polynomial in the length of
the encoded pair. -/
theorem pm_steps_le (inp : List (M.Γ M.k₀)) (mid : List (M.Γ M.k₁)) (n : ℕ)
    (h : (flip bind M.step)^[n] (some (initList M inp)) = some (haltList M mid))
    (p : Polynomial ℕ) (N c ℓ wl : ℕ) (hN : inp.length = N) (hℓ : mid.length = ℓ)
    (hn : n ≤ p.eval N) (hwl : wl = N + c) :
    1 + (ℓ + (1 + (ℓ + (n + (1 + (N + (c + (1 + (N + c))))))))) ≤
      (p + Polynomial.C 2 * (Polynomial.X + Polynomial.C (pushBound M) * p) +
        Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval wl := by
  have h₁ := output_length M inp mid n h
  rw [hN, hℓ] at h₁
  subst hwl
  have h₂ : p.eval N ≤ p.eval (N + c) := eval_mono p (Nat.le_add_right _ _)
  have h₃ : pushBound M * n ≤ pushBound M * p.eval (N + c) :=
    Nat.mul_le_mul_left _ (le_trans hn h₂)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  generalize pushBound M * Polynomial.eval (N + c) p = z at *
  generalize pushBound M * n = z' at *
  omega

theorem pm_wlen (xc : List Bool × List Bool) :
    (encodePair xc).length = xc.1.length + xc.2.length := by
  simp [encodePair]

end Closure

open Closure PSubsetNP Composition in
/-- Apply a polynomial-time map to the first component of a tagged pair,
keeping the second component. -/
noncomputable def pairMapComputableInPolyTime {r : List Bool → List Bool}
    (hr : TM2ComputableInPolyTime encodeBits encodeBits r) :
    TM2ComputableInPolyTime encodePair encodePair
      (fun xc : List Bool × List Bool => (r xc.1, xc.2)) where
  tm := pmTM hr.tm hr.inputAlphabet.invFun (fun g => hr.outputAlphabet g)
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl (Bool ⊕ Bool)
  time := hr.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (pushBound hr.tm) * hr.time) +
    Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  outputsFun := fun xc =>
    { steps := 1 + ((r xc.1).length + (1 + ((r xc.1).length + ((hr.outputsFun xc.1).steps +
        (1 + (xc.1.length + (xc.2.length + (1 + (xc.1.length + xc.2.length)))))))))
      evals_in_steps := pm_evals hr.inputAlphabet hr.outputAlphabet xc.1 xc.2 (r xc.1) _
        (hr.outputsFun xc.1).evals_in_steps _ (List.map_id _) _ (List.map_id _)
      steps_le_m := pm_steps_le _ _ _ (hr.outputsFun xc.1).evals_in_steps hr.time _ _ _ _
        (List.length_map _) (List.length_map _) (hr.outputsFun xc.1).steps_le_m (pm_wlen xc) }


/-! ### Machine: CeilDiv -/

namespace Closure

open PSubsetNP Composition

/-! ### Arithmetic: ceiling division -/

/-- Ceiling of `m / max n 1`: the number of passes. It is `0` if `m = 0` and
`1 + cdiv n (m - max n 1)` otherwise (`cdiv_step`). In particular `cdiv 0 m = m`. -/
def cdiv (n m : ℕ) : ℕ := (m + max n 1 - 1) / max n 1

theorem cdiv_zero (n : ℕ) : cdiv n 0 = 0 := by
  unfold cdiv
  exact Nat.div_eq_of_lt (by omega)

theorem cd_div_aux (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    (m + d - 1) / d = (m - d + d - 1) / d + 1 := by
  by_cases h : d ≤ m
  · have e : m + d - 1 = (m - d + d - 1) + d := by omega
    rw [e, Nat.add_div_right _ hd]
  · have e : m + d - 1 = (m - 1) + d := by omega
    rw [e, Nat.add_div_right _ hd, Nat.div_eq_of_lt (by omega : m - 1 < d),
      Nat.div_eq_of_lt (by omega : m - d + d - 1 < d)]

theorem cdiv_step (n m : ℕ) (hm : 0 < m) : cdiv n m = cdiv n (m - max n 1) + 1 := by
  unfold cdiv
  exact cd_div_aux (max n 1) m (by omega) hm

theorem cdiv_eq_zero_iff (n m : ℕ) : cdiv n m = 0 ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    rw [cdiv_step n m (by omega)] at h
    omega
  · intro h
    rw [h]
    exact cdiv_zero n

theorem cdiv_le_iff (n m Q : ℕ) (hn : 0 < n) : cdiv n m ≤ Q ↔ m ≤ n * Q := by
  unfold cdiv
  have e : max n 1 = n := by omega
  rw [e, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hn, Nat.succ_mul]
  have : n * Q = Q * n := Nat.mul_comm _ _
  omega

theorem cdiv_le_self (n m : ℕ) : cdiv n m ≤ m := by
  unfold cdiv
  have hd : 0 < max n 1 := by omega
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  have : m ≤ m * max n 1 := Nat.le_mul_of_pos_right _ hd
  omega

/-! ### The machine -/

/-- Stacks: `io` is both input and output, `n1`/`n2` hold the instance, `c`
the certificate. -/
inductive cdK
  | io | n1 | n2 | c
  deriving DecidableEq

instance cdKFintype : Fintype cdK :=
  ⟨{cdK.io, cdK.n1, cdK.n2, cdK.c}, fun x => by cases x <;> simp⟩

/-- Labels of the machine. -/
inductive cdΛ
  | p1 | p2 | div | lp | rest | out
  deriving DecidableEq

instance cdΛFintype : Fintype cdΛ :=
  ⟨{cdΛ.p1, cdΛ.p2, cdΛ.div, cdΛ.lp, cdΛ.rest, cdΛ.out}, fun x => by cases x <;> simp⟩

/-- All stacks have alphabet `Bool ⊕ Bool`. -/
abbrev cdΓ : cdK → Type := fun _ => Bool ⊕ Bool

/-- The internal state: the result of the last pop. -/
abbrev cdσ : Type := Option (Bool ⊕ Bool)

/-- The symbol in the register (with an irrelevant default). -/
def cdSym (r : cdσ) : Bool ⊕ Bool := r.getD (Sum.inr false)

/-- Does the register hold an instance symbol? -/
def cdIsL (r : cdσ) : Bool :=
  match r with
  | some (Sum.inl _) => true
  | _ => false

/-- Reset the register and jump. -/
def cdEnd (l : cdΛ) : TM2.Stmt cdΓ cdΛ cdσ := .load (fun _ => none) (.goto fun _ => l)

/-- `a` consecutive pops of the certificate stack. -/
def cdPops : ℕ → TM2.Stmt cdΓ cdΛ cdσ → TM2.Stmt cdΓ cdΛ cdσ
  | 0, q => q
  | a + 1, q => .pop cdK.c (fun s _ => s) (cdPops a q)

/-- The program. -/
def cdProg (a : ℕ) : cdΛ → TM2.Stmt cdΓ cdΛ cdσ
  | .p1 => .pop cdK.io (fun _ o => o)
      (.branch (fun s => s.isNone) (cdEnd .p2)
        (.branch cdIsL (.push cdK.n1 cdSym (cdEnd .p1)) (.push cdK.c cdSym (cdEnd .p1))))
  | .p2 => cdPops a (cdEnd .div)
  | .div => .pop cdK.c (fun _ o => o)
      (.branch (fun s => s.isNone) (cdEnd .out)
        (.push cdK.io (fun _ => Sum.inr false)
          (.pop cdK.n1 (fun _ o => o)
            (.branch (fun s => s.isNone) (cdEnd .div) (.push cdK.n2 cdSym (cdEnd .lp))))))
  | .lp => .pop cdK.n1 (fun _ o => o)
      (.branch (fun s => s.isNone) (cdEnd .rest)
        (.push cdK.n2 cdSym (.pop cdK.c (fun s _ => s) (cdEnd .lp))))
  | .rest => .pop cdK.n2 (fun _ o => o)
      (.branch (fun s => s.isNone) (cdEnd .div) (.push cdK.n1 cdSym (cdEnd .rest)))
  | .out => .pop cdK.n1 (fun _ o => o)
      (.branch (fun s => s.isNone) (.load (fun _ => none) .halt)
        (.push cdK.io cdSym (cdEnd .out)))

/-- The bundled machine. -/
def cdTM (a : ℕ) : FinTM2 where
  K := cdK
  k₀ := cdK.io
  k₁ := cdK.io
  Γ := cdΓ
  Λ := cdΛ
  main := cdΛ.p1
  σ := cdσ
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := cdProg a

/-- The four stacks. -/
def cdStk (io n1 n2 c : List (Bool ⊕ Bool)) : ∀ k, List (cdΓ k)
  | .io => io
  | .n1 => n1
  | .n2 => n2
  | .c => c

@[simp] theorem cdStk_io (io n1 n2 c : List (Bool ⊕ Bool)) : cdStk io n1 n2 c cdK.io = io := rfl
@[simp] theorem cdStk_n1 (io n1 n2 c : List (Bool ⊕ Bool)) : cdStk io n1 n2 c cdK.n1 = n1 := rfl
@[simp] theorem cdStk_n2 (io n1 n2 c : List (Bool ⊕ Bool)) : cdStk io n1 n2 c cdK.n2 = n2 := rfl
@[simp] theorem cdStk_c (io n1 n2 c : List (Bool ⊕ Bool)) : cdStk io n1 n2 c cdK.c = c := rfl

@[simp] theorem cd_upd_io (io n1 n2 c x : List (Bool ⊕ Bool)) :
    update (cdStk io n1 n2 c) cdK.io x = cdStk x n1 n2 c := by
  funext k
  cases k <;> simp [update, cdStk]

@[simp] theorem cd_upd_n1 (io n1 n2 c x : List (Bool ⊕ Bool)) :
    update (cdStk io n1 n2 c) cdK.n1 x = cdStk io x n2 c := by
  funext k
  cases k <;> simp [update, cdStk]

@[simp] theorem cd_upd_n2 (io n1 n2 c x : List (Bool ⊕ Bool)) :
    update (cdStk io n1 n2 c) cdK.n2 x = cdStk io n1 x c := by
  funext k
  cases k <;> simp [update, cdStk]

@[simp] theorem cd_upd_c (io n1 n2 c x : List (Bool ⊕ Bool)) :
    update (cdStk io n1 n2 c) cdK.c x = cdStk io n1 n2 x := by
  funext k
  cases k <;> simp [update, cdStk]

/-- A configuration with empty register. -/
def cdCfg (l : Option cdΛ) (io n1 n2 c : List (Bool ⊕ Bool)) : TM2.Cfg cdΓ cdΛ cdσ :=
  ⟨l, none, cdStk io n1 n2 c⟩

/-! ### Iteration helpers -/

theorem cd_iter_succ (a : ℕ) {k : ℕ} {c c' : TM2.Cfg cdΓ cdΛ cdσ}
    {r : Option (TM2.Cfg cdΓ cdΛ cdσ)}
    (h : TM2.step (cdProg a) c = some c')
    (h' : (flip bind (TM2.step (cdProg a)))^[k] (some c') = r) :
    (flip bind (TM2.step (cdProg a)))^[k + 1] (some c) = r := by
  rw [iterate_succ_apply]
  have : flip bind (TM2.step (cdProg a)) (some c) = some c' := h
  rw [this]
  exact h'

theorem cd_iter_trans (a : ℕ) {j k : ℕ} {c c' : TM2.Cfg cdΓ cdΛ cdσ}
    {r : Option (TM2.Cfg cdΓ cdΛ cdσ)}
    (h : (flip bind (TM2.step (cdProg a)))^[j] (some c) = some c')
    (h' : (flip bind (TM2.step (cdProg a)))^[k] (some c') = r) :
    (flip bind (TM2.step (cdProg a)))^[j + k] (some c) = r := by
  rw [Nat.add_comm, iterate_add_apply, h]
  exact h'

theorem cd_iter_one (a : ℕ) {c c' : TM2.Cfg cdΓ cdΛ cdσ}
    (h : TM2.step (cdProg a) c = some c') :
    (flip bind (TM2.step (cdProg a)))^[1] (some c) = some c' :=
  cd_iter_succ a h rfl

/-! ### Single steps -/

theorem cd_step_p1_inl (a : ℕ) (b : Bool) (io n1 n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .p1) (Sum.inl b :: io) n1 n2 c) =
      some (cdCfg (some .p1) io (Sum.inl b :: n1) n2 c) := by
  simp [cdCfg, cdProg, cdEnd, cdIsL, cdSym, TM2.step, TM2.stepAux]

theorem cd_step_p1_inr (a : ℕ) (b : Bool) (io n1 n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .p1) (Sum.inr b :: io) n1 n2 c) =
      some (cdCfg (some .p1) io n1 n2 (Sum.inr b :: c)) := by
  simp [cdCfg, cdProg, cdEnd, cdIsL, cdSym, TM2.step, TM2.stepAux]

theorem cd_step_p1_nil (a : ℕ) (n1 n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .p1) [] n1 n2 c) = some (cdCfg (some .p2) [] n1 n2 c) := by
  simp [cdCfg, cdProg, cdEnd, TM2.step, TM2.stepAux]

theorem cd_tail_drop (a : ℕ) (c : List (Bool ⊕ Bool)) : c.tail.drop a = c.drop (a + 1) := by
  cases c <;> simp

theorem cd_stepAux_pops (a : ℕ) (q : TM2.Stmt cdΓ cdΛ cdσ) (v : cdσ) :
    ∀ io n1 n2 c : List (Bool ⊕ Bool),
      TM2.stepAux (cdPops a q) v (cdStk io n1 n2 c) =
        TM2.stepAux q v (cdStk io n1 n2 (c.drop a)) := by
  induction a with
  | zero => intro io n1 n2 c; rfl
  | succ a ih =>
    intro io n1 n2 c
    simp only [cdPops, TM2.stepAux, cdStk_c, cd_upd_c]
    rw [ih, cd_tail_drop]

theorem cd_step_p2 (a : ℕ) (io n1 n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .p2) io n1 n2 c) =
      some (cdCfg (some .div) io n1 n2 (c.drop a)) := by
  show some (TM2.stepAux (cdPops a (cdEnd .div)) none (cdStk io n1 n2 c)) = _
  rw [cd_stepAux_pops]
  rfl

theorem cd_step_div_nil (a : ℕ) (io n1 n2 : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .div) io n1 n2 []) = some (cdCfg (some .out) io n1 n2 []) := by
  simp [cdCfg, cdProg, cdEnd, TM2.step, TM2.stepAux]

theorem cd_step_div_zero (a : ℕ) (x : Bool ⊕ Bool) (io n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .div) io [] n2 (x :: c)) =
      some (cdCfg (some .div) (Sum.inr false :: io) [] n2 c) := by
  simp [cdCfg, cdProg, cdEnd, TM2.step, TM2.stepAux]

theorem cd_step_div_cons (a : ℕ) (x s : Bool ⊕ Bool) (io n1 n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .div) io (s :: n1) n2 (x :: c)) =
      some (cdCfg (some .lp) (Sum.inr false :: io) n1 (s :: n2) c) := by
  simp [cdCfg, cdProg, cdEnd, cdSym, TM2.step, TM2.stepAux]

theorem cd_step_lp_cons (a : ℕ) (s : Bool ⊕ Bool) (io n1 n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .lp) io (s :: n1) n2 c) =
      some (cdCfg (some .lp) io n1 (s :: n2) c.tail) := by
  simp [cdCfg, cdProg, cdEnd, cdSym, TM2.step, TM2.stepAux]

theorem cd_step_lp_nil (a : ℕ) (io n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .lp) io [] n2 c) = some (cdCfg (some .rest) io [] n2 c) := by
  simp [cdCfg, cdProg, cdEnd, TM2.step, TM2.stepAux]

theorem cd_step_rest_cons (a : ℕ) (s : Bool ⊕ Bool) (io n1 n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .rest) io n1 (s :: n2) c) =
      some (cdCfg (some .rest) io (s :: n1) n2 c) := by
  simp [cdCfg, cdProg, cdEnd, cdSym, TM2.step, TM2.stepAux]

theorem cd_step_rest_nil (a : ℕ) (io n1 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .rest) io n1 [] c) = some (cdCfg (some .div) io n1 [] c) := by
  simp [cdCfg, cdProg, cdEnd, TM2.step, TM2.stepAux]

theorem cd_step_out_cons (a : ℕ) (s : Bool ⊕ Bool) (io n1 n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .out) io (s :: n1) n2 c) =
      some (cdCfg (some .out) (s :: io) n1 n2 c) := by
  simp [cdCfg, cdProg, cdEnd, cdSym, TM2.step, TM2.stepAux]

theorem cd_step_out_nil (a : ℕ) (io n2 c : List (Bool ⊕ Bool)) :
    TM2.step (cdProg a) (cdCfg (some .out) io [] n2 c) = some (cdCfg none io [] n2 c) := by
  simp [cdCfg, cdProg, TM2.step, TM2.stepAux]

/-! ### Loops -/

theorem cd_p1_inl_loop (a : ℕ) (x : List Bool) :
    ∀ rest n1 n2 c : List (Bool ⊕ Bool),
      (flip bind (TM2.step (cdProg a)))^[x.length]
          (some (cdCfg (some .p1) (x.map Sum.inl ++ rest) n1 n2 c)) =
        some (cdCfg (some .p1) rest ((x.map Sum.inl).reverse ++ n1) n2 c) := by
  induction x with
  | nil => intro rest n1 n2 c; rfl
  | cons b x ih =>
    intro rest n1 n2 c
    rw [List.length_cons]
    show (flip bind (TM2.step (cdProg a)))^[x.length + 1]
        (some (cdCfg (some .p1) (Sum.inl b :: (x.map Sum.inl ++ rest)) n1 n2 c)) = _
    refine cd_iter_succ a (cd_step_p1_inl a b (x.map Sum.inl ++ rest) n1 n2 c) ?_
    rw [ih]
    simp

theorem cd_p1_inr_loop (a : ℕ) (x : List Bool) :
    ∀ n1 n2 c : List (Bool ⊕ Bool),
      (flip bind (TM2.step (cdProg a)))^[x.length]
          (some (cdCfg (some .p1) (x.map Sum.inr) n1 n2 c)) =
        some (cdCfg (some .p1) [] n1 n2 ((x.map Sum.inr).reverse ++ c)) := by
  induction x with
  | nil => intro n1 n2 c; rfl
  | cons b x ih =>
    intro n1 n2 c
    rw [List.length_cons]
    refine cd_iter_succ a (cd_step_p1_inr a b (x.map Sum.inr) n1 n2 c) ?_
    rw [ih]
    simp

theorem cd_lp_loop (a : ℕ) (io : List (Bool ⊕ Bool)) (n1 : List (Bool ⊕ Bool)) :
    ∀ n2 c : List (Bool ⊕ Bool),
      (flip bind (TM2.step (cdProg a)))^[n1.length] (some (cdCfg (some .lp) io n1 n2 c)) =
        some (cdCfg (some .lp) io [] (n1.reverse ++ n2) (c.drop n1.length)) := by
  induction n1 with
  | nil => intro n2 c; rfl
  | cons s n1 ih =>
    intro n2 c
    rw [List.length_cons]
    refine cd_iter_succ a (cd_step_lp_cons a s io n1 n2 c) ?_
    rw [ih, cd_tail_drop]
    simp

theorem cd_rest_loop (a : ℕ) (io c : List (Bool ⊕ Bool)) (n2 : List (Bool ⊕ Bool)) :
    ∀ n1 : List (Bool ⊕ Bool),
      (flip bind (TM2.step (cdProg a)))^[n2.length] (some (cdCfg (some .rest) io n1 n2 c)) =
        some (cdCfg (some .rest) io (n2.reverse ++ n1) [] c) := by
  induction n2 with
  | nil => intro n1; rfl
  | cons s n2 ih =>
    intro n1
    rw [List.length_cons]
    refine cd_iter_succ a (cd_step_rest_cons a s io n1 n2 c) ?_
    rw [ih]
    simp

theorem cd_out_loop (a : ℕ) (n1 : List (Bool ⊕ Bool)) :
    ∀ io : List (Bool ⊕ Bool),
      (flip bind (TM2.step (cdProg a)))^[n1.length] (some (cdCfg (some .out) io n1 [] [])) =
        some (cdCfg (some .out) (n1.reverse ++ io) [] [] []) := by
  induction n1 with
  | nil => intro io; rfl
  | cons s n1 ih =>
    intro io
    rw [List.length_cons]
    refine cd_iter_succ a (cd_step_out_cons a s io n1 [] []) ?_
    rw [ih]
    simp

/-- Steps of one division pass. -/
def cdPass (n : ℕ) : ℕ := if n = 0 then 1 else 2 * n + 2

theorem cdPass_le (n : ℕ) : cdPass n ≤ 2 * n + 2 := by
  unfold cdPass
  split <;> omega

theorem cd_pass (a : ℕ) (L : List (Bool ⊕ Bool)) (x : Bool ⊕ Bool) (c io : List (Bool ⊕ Bool)) :
    (flip bind (TM2.step (cdProg a)))^[cdPass L.length]
        (some (cdCfg (some .div) io L [] (x :: c))) =
      some (cdCfg (some .div) (Sum.inr false :: io) L [] ((x :: c).drop (max L.length 1))) := by
  cases L with
  | nil => exact cd_iter_one a (cd_step_div_zero a x io [] c)
  | cons l L =>
    have e : cdPass (l :: L).length =
        1 + (L.length + (1 + ((L.reverse ++ [l]).length + 1))) := by
      simp [cdPass]
      omega
    rw [e]
    have h₁ := cd_iter_one a (cd_step_div_cons a x l io L [] c)
    have h₂ := cd_lp_loop a (Sum.inr false :: io) L [l] c
    have h₃ := cd_iter_one a
      (cd_step_lp_nil a (Sum.inr false :: io) (L.reverse ++ [l]) (c.drop L.length))
    have h₄ := cd_rest_loop a (Sum.inr false :: io) (c.drop L.length) (L.reverse ++ [l]) []
    have h₅ := cd_iter_one a
      (cd_step_rest_nil a (Sum.inr false :: io) ((L.reverse ++ [l]).reverse ++ [])
        (c.drop L.length))
    have h := cd_iter_trans a h₁ (cd_iter_trans a h₂ (cd_iter_trans a h₃ (cd_iter_trans a h₄ h₅)))
    rw [h]
    have e₂ : max (l :: L).length 1 = L.length + 1 := by simp
    rw [e₂]
    simp

theorem cd_div_loop (a : ℕ) (L : List (Bool ⊕ Bool)) :
    ∀ (m : ℕ) (c io : List (Bool ⊕ Bool)), c.length = m →
      (flip bind (TM2.step (cdProg a)))^[cdPass L.length * cdiv L.length m]
          (some (cdCfg (some .div) io L [] c)) =
        some (cdCfg (some .div)
          (List.replicate (cdiv L.length m) (Sum.inr false) ++ io) L [] []) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c io hc
    cases c with
    | nil =>
      subst hc
      simp [cdiv_zero]
    | cons x c =>
      have hm : 0 < m := by rw [← hc]; simp
      rw [cdiv_step L.length m hm, Nat.mul_succ, Nat.add_comm (cdPass L.length * _)]
      refine cd_iter_trans a (cd_pass a L x c io) ?_
      have hlen : ((x :: c).drop (max L.length 1)).length = m - max L.length 1 := by
        rw [List.length_drop, hc]
      rw [ih (m - max L.length 1) (by omega) _ (Sum.inr false :: io) hlen]
      congr 2
      rw [List.replicate_succ', List.append_assoc]
      rfl

/-! ### The whole run -/

theorem cd_initList (a : ℕ) (w : List (Bool ⊕ Bool)) :
    initList (cdTM a) w = cdCfg (some .p1) w [] [] [] := by
  unfold initList cdCfg
  congr 1
  funext k
  cases k <;> rfl

theorem cd_haltList (a : ℕ) (o : List (Bool ⊕ Bool)) :
    haltList (cdTM a) o = cdCfg none o [] [] [] := by
  unfold haltList cdCfg
  congr 1
  funext k
  cases k <;> rfl

/-- The exact number of steps on an instance of length `n` and a certificate
of length `m`. -/
def cdSteps (a n m : ℕ) : ℕ :=
  n + (m + (1 + (1 + (cdPass n * cdiv n (m - a) + (1 + (n + 1))))))

theorem cd_run (a : ℕ) (y c : List Bool) (w : List (Bool ⊕ Bool)) (hw : w = encodePair (y, c))
    (out : List (Bool ⊕ Bool))
    (hout : out = encodePair (y, List.replicate (cdiv y.length (c.length - a)) false)) :
    (flip bind (cdTM a).step)^[cdSteps a y.length c.length] (some (initList (cdTM a) w)) =
      some (haltList (cdTM a) out) := by
  subst hw hout
  rw [cd_initList, cd_haltList]
  show (flip bind (TM2.step (cdProg a)))^[cdSteps a y.length c.length]
      (some (cdCfg (some .p1) (encodePair (y, c)) [] [] [])) = _
  have h₁ : (flip bind (TM2.step (cdProg a)))^[y.length]
      (some (cdCfg (some .p1) (encodePair (y, c)) [] [] [])) =
      some (cdCfg (some .p1) (c.map Sum.inr) (y.map Sum.inl).reverse [] []) := by
    simpa [encodePair] using cd_p1_inl_loop a y (c.map Sum.inr) [] [] []
  have h₂ : (flip bind (TM2.step (cdProg a)))^[c.length]
      (some (cdCfg (some .p1) (c.map Sum.inr) (y.map Sum.inl).reverse [] [])) =
      some (cdCfg (some .p1) [] (y.map Sum.inl).reverse [] (c.map Sum.inr).reverse) := by
    simpa using cd_p1_inr_loop a c (y.map Sum.inl).reverse [] []
  have h₃ := cd_iter_one a
    (cd_step_p1_nil a (y.map Sum.inl).reverse [] (c.map Sum.inr).reverse)
  have h₄ := cd_iter_one a
    (cd_step_p2 a [] (y.map Sum.inl).reverse [] (c.map Sum.inr).reverse)
  have h₅ : (flip bind (TM2.step (cdProg a)))^[cdPass y.length * cdiv y.length (c.length - a)]
      (some (cdCfg (some .div) [] (y.map Sum.inl).reverse []
        ((c.map Sum.inr).reverse.drop a))) =
      some (cdCfg (some .div)
        (List.replicate (cdiv y.length (c.length - a)) (Sum.inr false))
        (y.map Sum.inl).reverse [] []) := by
    simpa using cd_div_loop a (y.map Sum.inl).reverse (c.length - a)
      ((c.map Sum.inr).reverse.drop a) [] (by simp)
  have h₆ := cd_iter_one a
    (cd_step_div_nil a (List.replicate (cdiv y.length (c.length - a)) (Sum.inr false))
      (y.map Sum.inl).reverse [])
  have h₇ : (flip bind (TM2.step (cdProg a)))^[y.length]
      (some (cdCfg (some .out)
        (List.replicate (cdiv y.length (c.length - a)) (Sum.inr false))
        (y.map Sum.inl).reverse [] [])) =
      some (cdCfg (some .out)
        (encodePair (y, List.replicate (cdiv y.length (c.length - a)) false)) [] [] []) := by
    simpa [encodePair] using cd_out_loop a (y.map Sum.inl).reverse
      (List.replicate (cdiv y.length (c.length - a)) (Sum.inr false))
  have h₈ := cd_iter_one a
    (cd_step_out_nil a
      (encodePair (y, List.replicate (cdiv y.length (c.length - a)) false)) [] [])
  exact cd_iter_trans a h₁ (cd_iter_trans a h₂ (cd_iter_trans a h₃ (cd_iter_trans a h₄
    (cd_iter_trans a h₅ (cd_iter_trans a h₆ (cd_iter_trans a h₇ h₈))))))

theorem cd_time_arith (X n m q P : ℕ) (hX : X = n + m) (hq : q ≤ X) (hP : P ≤ 2 * X + 2) :
    n + (m + (1 + (1 + (P * q + (1 + (n + 1)))))) ≤ (2 * X + 2) * X + 2 * X + 4 := by
  have := Nat.mul_le_mul hP hq
  omega

theorem cd_time (a : ℕ) (y c : List Bool) (w : List (Bool ⊕ Bool)) (hw : w = encodePair (y, c)) :
    cdSteps a y.length c.length ≤
      ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2) * Polynomial.X +
        Polynomial.C 2 * Polynomial.X + Polynomial.C 4 : Polynomial ℕ).eval w.length := by
  subst hw
  have hlen : (encodePair (y, c)).length = y.length + c.length := by
    simp [encodePair]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  refine cd_time_arith _ y.length c.length _ _ hlen ?_ ?_
  · have := cdiv_le_self y.length (c.length - a)
    omega
  · have := cdPass_le y.length
    omega

end Closure

open Closure PSubsetNP Composition in
/-- Subtract `a` from the certificate length, then ceiling-divide it by the
instance length, in unary. -/
noncomputable def ceilDivComputableInPolyTime (a : ℕ) :
    TM2ComputableInPolyTime encodePair encodePair
      (fun yc : List Bool × List Bool =>
        (yc.1, List.replicate (cdiv yc.1.length (yc.2.length - a)) false)) where
  tm := cdTM a
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl (Bool ⊕ Bool)
  time := (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) * Polynomial.X +
    Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  outputsFun := fun yc =>
    { steps := cdSteps a yc.1.length yc.2.length
      evals_in_steps := cd_run a yc.1 yc.2 _ (List.map_id _) _ (List.map_id _)
      steps_le_m := cd_time a yc.1 yc.2 _ rfl }


/-! ### Machine: Select -/

namespace Closure

open PSubsetNP Composition

/-! ### Packing two certificates into one and selecting one of them -/

/-- Read the certificate as (flag, value) pairs; keep the values whose flag is
`b`. A trailing unpaired bit is dropped. -/
def selCert (b : Bool) : List Bool → List Bool
  | f :: v :: rest => if f = b then v :: selCert b rest else selCert b rest
  | _ => []

/-- Pack two certificates into one. -/
def joinCert (c₁ c₂ : List Bool) : List Bool :=
  (c₁.flatMap fun v => [false, v]) ++ (c₂.flatMap fun v => [true, v])

@[simp] theorem selCert_nil (b : Bool) : selCert b [] = [] := rfl

@[simp] theorem selCert_single (b f : Bool) : selCert b [f] = [] := rfl

theorem selCert_cons_cons (b f v : Bool) (rest : List Bool) :
    selCert b (f :: v :: rest) = if f = b then v :: selCert b rest else selCert b rest := rfl

theorem selCert_true_tagTrue (c : List Bool) :
    selCert true (c.flatMap fun v => [true, v]) = c := by
  induction c with
  | nil => rfl
  | cons v c ih =>
    show selCert true (true :: v :: (c.flatMap fun v => [true, v])) = v :: c
    simp [selCert_cons_cons, ih]

theorem selCert_false_tagTrue (c : List Bool) :
    selCert false (c.flatMap fun v => [true, v]) = [] := by
  induction c with
  | nil => rfl
  | cons v c ih =>
    show selCert false (true :: v :: (c.flatMap fun v => [true, v])) = []
    simp [selCert_cons_cons, ih]

theorem selCert_join_false (c₁ c₂ : List Bool) : selCert false (joinCert c₁ c₂) = c₁ := by
  unfold joinCert
  induction c₁ with
  | nil => simpa using selCert_false_tagTrue c₂
  | cons v c ih =>
    show selCert false (false :: v :: ((c.flatMap fun v => [false, v]) ++
      (c₂.flatMap fun v => [true, v]))) = v :: c
    simp [selCert_cons_cons, ih]

theorem selCert_join_true (c₁ c₂ : List Bool) : selCert true (joinCert c₁ c₂) = c₂ := by
  unfold joinCert
  induction c₁ with
  | nil => simpa using selCert_true_tagTrue c₂
  | cons v c ih =>
    show selCert true (false :: v :: ((c.flatMap fun v => [false, v]) ++
      (c₂.flatMap fun v => [true, v]))) = c₂
    simp [selCert_cons_cons, ih]

theorem joinCert_length (c₁ c₂ : List Bool) :
    (joinCert c₁ c₂).length = 2 * c₁.length + 2 * c₂.length := by
  unfold joinCert
  have h : ∀ (t : Bool) (c : List Bool), (c.flatMap fun v => [t, v]).length = 2 * c.length := by
    intro t c
    induction c with
    | nil => rfl
    | cons v c ih =>
      show ((t :: v :: (c.flatMap fun v => [t, v]))).length = 2 * (c.length + 1)
      rw [List.length_cons, List.length_cons, ih]
      omega
  rw [List.length_append, h, h]

/-- The number of steps the first loop spends on the certificate. -/
def selSteps : List Bool → ℕ
  | _ :: _ :: rest => selSteps rest + 1
  | [_] => 1
  | [] => 0

/-- Induction two symbols at a time. -/
theorem sel_pair_ind {P : List Bool → Prop} (h0 : P []) (h1 : ∀ f, P [f])
    (h2 : ∀ f v rest, P rest → P (f :: v :: rest)) : ∀ c, P c := by
  have key : ∀ n (c : List Bool), c.length ≤ n → P c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc
      match c, hc with
      | [], _ => exact h0
      | [f], _ => exact h1 f
      | f :: v :: rest, hc =>
        have hc' : rest.length + 2 ≤ n := hc
        exact h2 f v rest (ih rest.length (by omega) rest (Nat.le_refl _))
  exact fun c => key c.length c (Nat.le_refl _)

theorem selSteps_le (c : List Bool) : selSteps c ≤ c.length := by
  induction c using sel_pair_ind with
  | h0 => exact Nat.le_refl _
  | h1 f => exact Nat.le_refl _
  | h2 f v rest ih =>
    show selSteps rest + 1 ≤ rest.length + 1 + 1
    omega

theorem selCert_length_le (b : Bool) (c : List Bool) : (selCert b c).length ≤ c.length := by
  induction c using sel_pair_ind with
  | h0 => exact Nat.le_refl _
  | h1 f => exact Nat.zero_le _
  | h2 f v rest ih =>
    rw [selCert_cons_cons]
    split
    · show (selCert b rest).length + 1 ≤ rest.length + 1 + 1
      omega
    · show (selCert b rest).length ≤ rest.length + 1 + 1
      omega

/-! ### The machine -/

/-- Stacks: `io` is both input and output, `s` is a scratch stack. -/
inductive selK
  | io | s
  deriving DecidableEq

instance selKFintype : Fintype selK :=
  ⟨{selK.io, selK.s}, fun x => by cases x <;> simp⟩

/-- Labels of the machine. -/
inductive selΛ
  | l1 | l2
  deriving DecidableEq

instance selΛFintype : Fintype selΛ :=
  ⟨{selΛ.l1, selΛ.l2}, fun x => by cases x <;> simp⟩

/-- Both stacks have alphabet `Bool ⊕ Bool`. -/
abbrev selΓ : selK → Type := fun _ => Bool ⊕ Bool

/-- The internal state: the result of the last pop. -/
abbrev selσ : Type := Option (Bool ⊕ Bool)

/-- The symbol in the register (with an irrelevant default). -/
def selSym (r : selσ) : Bool ⊕ Bool := r.getD (Sum.inr false)

/-- Does the register hold an instance symbol? -/
def selIsL (r : selσ) : Bool :=
  match r with
  | some (Sum.inl _) => true
  | _ => false

/-- The register after reading the value following a flag: the value is kept
exactly if the flag is `b`. -/
def selComb (b : Bool) (r : selσ) (o : Option (Bool ⊕ Bool)) : selσ :=
  match r, o with
  | some (Sum.inr f), some (Sum.inr v) => if f = b then some (Sum.inr v) else none
  | _, _ => none

/-- Reset the register and jump. -/
def selEnd (l : selΛ) : TM2.Stmt selΓ selΛ selσ := .load (fun _ => none) (.goto fun _ => l)

/-- The program. -/
def selProg (b : Bool) : selΛ → TM2.Stmt selΓ selΛ selσ
  | .l1 => .pop selK.io (fun _ o => o)
      (.branch (fun s => s.isNone) (selEnd .l2)
        (.branch selIsL (.push selK.s selSym (selEnd .l1))
          (.pop selK.io (selComb b)
            (.branch (fun s => s.isNone) (selEnd .l1) (.push selK.s selSym (selEnd .l1))))))
  | .l2 => .pop selK.s (fun _ o => o)
      (.branch (fun s => s.isNone) (.load (fun _ => none) .halt)
        (.push selK.io selSym (selEnd .l2)))

/-- The bundled machine. -/
def selTM (b : Bool) : FinTM2 where
  K := selK
  k₀ := selK.io
  k₁ := selK.io
  Γ := selΓ
  Λ := selΛ
  main := selΛ.l1
  σ := selσ
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := selProg b

/-- The two stacks. -/
def selStk (io s : List (Bool ⊕ Bool)) : ∀ k, List (selΓ k)
  | .io => io
  | .s => s

@[simp] theorem selStk_io (io s : List (Bool ⊕ Bool)) : selStk io s selK.io = io := rfl
@[simp] theorem selStk_s (io s : List (Bool ⊕ Bool)) : selStk io s selK.s = s := rfl

@[simp] theorem sel_upd_io (io s x : List (Bool ⊕ Bool)) :
    update (selStk io s) selK.io x = selStk x s := by
  funext k
  cases k <;> simp [update, selStk]

@[simp] theorem sel_upd_s (io s x : List (Bool ⊕ Bool)) :
    update (selStk io s) selK.s x = selStk io x := by
  funext k
  cases k <;> simp [update, selStk]

/-- A configuration with empty register. -/
def selCfg (l : Option selΛ) (io s : List (Bool ⊕ Bool)) : TM2.Cfg selΓ selΛ selσ :=
  ⟨l, none, selStk io s⟩

/-! ### Iteration helpers -/

theorem sel_iter_succ (b : Bool) {k : ℕ} {c c' : TM2.Cfg selΓ selΛ selσ}
    {r : Option (TM2.Cfg selΓ selΛ selσ)}
    (h : TM2.step (selProg b) c = some c')
    (h' : (flip bind (TM2.step (selProg b)))^[k] (some c') = r) :
    (flip bind (TM2.step (selProg b)))^[k + 1] (some c) = r := by
  rw [iterate_succ_apply]
  have : flip bind (TM2.step (selProg b)) (some c) = some c' := h
  rw [this]
  exact h'

theorem sel_iter_trans (b : Bool) {j k : ℕ} {c c' : TM2.Cfg selΓ selΛ selσ}
    {r : Option (TM2.Cfg selΓ selΛ selσ)}
    (h : (flip bind (TM2.step (selProg b)))^[j] (some c) = some c')
    (h' : (flip bind (TM2.step (selProg b)))^[k] (some c') = r) :
    (flip bind (TM2.step (selProg b)))^[j + k] (some c) = r := by
  rw [Nat.add_comm, iterate_add_apply, h]
  exact h'

theorem sel_iter_one (b : Bool) {c c' : TM2.Cfg selΓ selΛ selσ}
    (h : TM2.step (selProg b) c = some c') :
    (flip bind (TM2.step (selProg b)))^[1] (some c) = some c' :=
  sel_iter_succ b h rfl

/-! ### Single steps -/

theorem sel_step_l1_inl (b u : Bool) (io s : List (Bool ⊕ Bool)) :
    TM2.step (selProg b) (selCfg (some .l1) (Sum.inl u :: io) s) =
      some (selCfg (some .l1) io (Sum.inl u :: s)) := by
  simp [selCfg, selProg, selEnd, selIsL, selSym, TM2.step, TM2.stepAux]

theorem sel_step_l1_pair (b f v : Bool) (io s : List (Bool ⊕ Bool)) :
    TM2.step (selProg b) (selCfg (some .l1) (Sum.inr f :: Sum.inr v :: io) s) =
      some (selCfg (some .l1) io (if f = b then Sum.inr v :: s else s)) := by
  by_cases h : f = b
  · simp [selCfg, selProg, selEnd, selIsL, selSym, selComb, TM2.step, TM2.stepAux, h]
  · simp [selCfg, selProg, selEnd, selIsL, selSym, selComb, TM2.step, TM2.stepAux, h]

theorem sel_step_l1_single (b f : Bool) (s : List (Bool ⊕ Bool)) :
    TM2.step (selProg b) (selCfg (some .l1) [Sum.inr f] s) =
      some (selCfg (some .l1) [] s) := by
  simp [selCfg, selProg, selEnd, selIsL, selComb, TM2.step, TM2.stepAux]

theorem sel_step_l1_nil (b : Bool) (s : List (Bool ⊕ Bool)) :
    TM2.step (selProg b) (selCfg (some .l1) [] s) = some (selCfg (some .l2) [] s) := by
  simp [selCfg, selProg, selEnd, TM2.step, TM2.stepAux]

theorem sel_step_l2_cons (b : Bool) (x : Bool ⊕ Bool) (io s : List (Bool ⊕ Bool)) :
    TM2.step (selProg b) (selCfg (some .l2) io (x :: s)) =
      some (selCfg (some .l2) (x :: io) s) := by
  simp [selCfg, selProg, selEnd, selSym, TM2.step, TM2.stepAux]

theorem sel_step_l2_nil (b : Bool) (io : List (Bool ⊕ Bool)) :
    TM2.step (selProg b) (selCfg (some .l2) io []) = some (selCfg none io []) := by
  simp [selCfg, selProg, TM2.step, TM2.stepAux]

/-! ### Loops -/

theorem sel_l1_inl_loop (b : Bool) (x : List Bool) :
    ∀ rest s : List (Bool ⊕ Bool),
      (flip bind (TM2.step (selProg b)))^[x.length]
          (some (selCfg (some .l1) (x.map Sum.inl ++ rest) s)) =
        some (selCfg (some .l1) rest ((x.map Sum.inl).reverse ++ s)) := by
  induction x with
  | nil => intro rest s; rfl
  | cons u x ih =>
    intro rest s
    rw [List.length_cons]
    show (flip bind (TM2.step (selProg b)))^[x.length + 1]
        (some (selCfg (some .l1) (Sum.inl u :: (x.map Sum.inl ++ rest)) s)) = _
    refine sel_iter_succ b (sel_step_l1_inl b u (x.map Sum.inl ++ rest) s) ?_
    rw [ih]
    simp

theorem sel_l1_cert_loop (b : Bool) (c : List Bool) :
    ∀ s : List (Bool ⊕ Bool),
      (flip bind (TM2.step (selProg b)))^[selSteps c]
          (some (selCfg (some .l1) (c.map Sum.inr) s)) =
        some (selCfg (some .l1) [] (((selCert b c).map Sum.inr).reverse ++ s)) := by
  induction c using sel_pair_ind with
  | h0 => intro s; rfl
  | h1 f =>
    intro s
    exact sel_iter_one b (sel_step_l1_single b f s)
  | h2 f v rest ih =>
    intro s
    show (flip bind (TM2.step (selProg b)))^[selSteps rest + 1]
        (some (selCfg (some .l1) (Sum.inr f :: Sum.inr v :: rest.map Sum.inr) s)) = _
    refine sel_iter_succ b (sel_step_l1_pair b f v (rest.map Sum.inr) s) ?_
    rw [ih, selCert_cons_cons]
    by_cases h : f = b
    · simp [h]
    · simp [h]

theorem sel_l2_loop (b : Bool) (s : List (Bool ⊕ Bool)) :
    ∀ io : List (Bool ⊕ Bool),
      (flip bind (TM2.step (selProg b)))^[s.length] (some (selCfg (some .l2) io s)) =
        some (selCfg (some .l2) (s.reverse ++ io) []) := by
  induction s with
  | nil => intro io; rfl
  | cons x s ih =>
    intro io
    rw [List.length_cons]
    refine sel_iter_succ b (sel_step_l2_cons b x io s) ?_
    rw [ih]
    simp

/-! ### The whole run -/

theorem sel_initList (b : Bool) (w : List (Bool ⊕ Bool)) :
    initList (selTM b) w = selCfg (some .l1) w [] := by
  unfold initList selCfg
  congr 1
  funext k
  cases k <;> rfl

theorem sel_haltList (b : Bool) (o : List (Bool ⊕ Bool)) :
    haltList (selTM b) o = selCfg none o [] := by
  unfold haltList selCfg
  congr 1
  funext k
  cases k <;> rfl

/-- The exact number of steps on an instance `x` and a certificate `c`. -/
def selTime (b : Bool) (x c : List Bool) : ℕ :=
  x.length + (selSteps c + (1 + ((x.length + (selCert b c).length) + 1)))

theorem sel_run (b : Bool) (x c : List Bool) (w : List (Bool ⊕ Bool))
    (hw : w = encodePair (x, c)) (out : List (Bool ⊕ Bool))
    (hout : out = encodePair (x, selCert b c)) :
    (flip bind (selTM b).step)^[selTime b x c] (some (initList (selTM b) w)) =
      some (haltList (selTM b) out) := by
  subst hw hout
  rw [sel_initList, sel_haltList]
  show (flip bind (TM2.step (selProg b)))^[selTime b x c]
      (some (selCfg (some .l1) (encodePair (x, c)) [])) = _
  have h₁ : (flip bind (TM2.step (selProg b)))^[x.length]
      (some (selCfg (some .l1) (encodePair (x, c)) [])) =
      some (selCfg (some .l1) (c.map Sum.inr) (x.map Sum.inl).reverse) := by
    simpa [encodePair] using sel_l1_inl_loop b x (c.map Sum.inr) []
  have h₂ := sel_l1_cert_loop b c (x.map Sum.inl).reverse
  have h₃ := sel_iter_one b
    (sel_step_l1_nil b (((selCert b c).map Sum.inr).reverse ++ (x.map Sum.inl).reverse))
  have h₄ : (flip bind (TM2.step (selProg b)))^[x.length + (selCert b c).length]
      (some (selCfg (some .l2) []
        (((selCert b c).map Sum.inr).reverse ++ (x.map Sum.inl).reverse))) =
      some (selCfg (some .l2) (encodePair (x, selCert b c)) []) := by
    have h := sel_l2_loop b
      (((selCert b c).map Sum.inr).reverse ++ (x.map Sum.inl).reverse) []
    have e₁ : (((selCert b c).map Sum.inr).reverse ++
        (x.map (Sum.inl : Bool → Bool ⊕ Bool)).reverse).length =
        x.length + (selCert b c).length := by
      simp [Nat.add_comm]
    have e₂ : (((selCert b c).map Sum.inr).reverse ++
        (x.map (Sum.inl : Bool → Bool ⊕ Bool)).reverse).reverse ++ [] =
        encodePair (x, selCert b c) := by
      simp [encodePair]
    rw [e₁, e₂] at h
    exact h
  have h₅ := sel_iter_one b (sel_step_l2_nil b (encodePair (x, selCert b c)))
  exact sel_iter_trans b h₁ (sel_iter_trans b h₂ (sel_iter_trans b h₃ (sel_iter_trans b h₄ h₅)))

theorem sel_time (b : Bool) (x c : List Bool) (w : List (Bool ⊕ Bool))
    (hw : w = encodePair (x, c)) :
    selTime b x c ≤
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 : Polynomial ℕ).eval w.length := by
  subst hw
  have hlen : (encodePair (x, c)).length = x.length + c.length := by
    simp [encodePair]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have h₁ := selSteps_le c
  have h₂ := selCert_length_le b c
  unfold selTime
  omega

end Closure

open Closure PSubsetNP Composition in
/-- Keep the instance and extract the certificate with flag `b` from a packed
pair of certificates. -/
noncomputable def selComputableInPolyTime (b : Bool) :
    TM2ComputableInPolyTime encodePair encodePair
      (fun xc : List Bool × List Bool => (xc.1, selCert b xc.2)) where
  tm := selTM b
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl (Bool ⊕ Bool)
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun := fun xc =>
    { steps := selTime b xc.1 xc.2
      evals_in_steps := sel_run b xc.1 xc.2 _ (List.map_id _) _ (List.map_id _)
      steps_le_m := sel_time b xc.1 xc.2 _ rfl }


/-! ### Deciding "certificate length ≤ p(instance length)" -/

namespace Closure

open PSubsetNP Composition

/-- Horner evaluation of a list of coefficients, constant coefficient first. -/
def horner : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: as, n => a + n * horner as n

private theorem exists_horner_aux (d : ℕ) :
    ∀ p : Polynomial ℕ, p.natDegree ≤ d → ∃ as, ∀ n, p.eval n = horner as n := by
  induction d with
  | zero =>
    intro p hp
    refine ⟨[p.coeff 0], fun n => ?_⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hp]
    simp [horner]
  | succ d ih =>
    intro p hp
    obtain ⟨as, has⟩ := ih p.divX (by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
      omega)
    refine ⟨p.coeff 0 :: as, fun n => ?_⟩
    have h := congrArg (Polynomial.eval n) (Polynomial.divX_mul_X_add p)
    rw [← h]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      horner, has]
    rw [Nat.mul_comm, Nat.add_comm]

/-- Every polynomial with natural coefficients is a Horner form. -/
theorem exists_horner (p : Polynomial ℕ) : ∃ as, ∀ n, p.eval n = horner as n :=
  exists_horner_aux p.natDegree p (Nat.le_refl _)

/-- One Horner step of the length test, in terms of ceiling division. -/
theorem horner_step (a n m H : ℕ) :
    m ≤ a + n * H ↔ (cdiv n (m - a) = 0 ∨ (0 < n ∧ cdiv n (m - a) ≤ H)) := by
  rw [cdiv_eq_zero_iff]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
    omega
  · rw [cdiv_le_iff _ _ _ hn]
    constructor
    · intro h
      exact Or.inr ⟨hn, by omega⟩
    · rintro (h | ⟨-, h⟩)
      · have := Nat.zero_le (n * H)
        omega
      · omega

/-- The length test for a Horner form. -/
def lenChk (as : List ℕ) (yc : List Bool × List Bool) : Bool :=
  decide (yc.2.length ≤ horner as yc.1.length)

theorem any_isRight_encodePair (yc : List Bool × List Bool) :
    (encodePair yc).any Sum.isRight = !yc.2.isEmpty := by
  obtain ⟨y, c⟩ := yc
  cases c <;> simp [encodePair, List.any_append, List.any_map]

theorem any_isLeft_encodePair (yc : List Bool × List Bool) :
    (encodePair yc).any Sum.isLeft = !yc.1.isEmpty := by
  obtain ⟨y, c⟩ := yc
  cases y <;> simp [encodePair, List.any_append, List.any_map]

theorem lenChk_nil :
    lenChk [] = fun yc : List Bool × List Bool => !(encodePair yc).any Sum.isRight := by
  funext yc
  rw [any_isRight_encodePair]
  obtain ⟨y, c⟩ := yc
  cases c <;> simp [lenChk, horner]

/-- The function computed by one division transducer. -/
def cdFun (a : ℕ) (yc : List Bool × List Bool) : List Bool × List Bool :=
  (yc.1, List.replicate (cdiv yc.1.length (yc.2.length - a)) false)

theorem lenChk_cons (a : ℕ) (as : List ℕ) :
    lenChk (a :: as) =
      (fun z : List Bool × List Bool =>
        (!(encodePair z).any Sum.isRight) || ((encodePair z).any Sum.isLeft && lenChk as z)) ∘
        cdFun a := by
  funext yc
  obtain ⟨y, c⟩ := yc
  have h := horner_step a y.length c.length (horner as y.length)
  rw [Bool.eq_iff_iff]
  simp only [comp_apply, any_isRight_encodePair, any_isLeft_encodePair, cdFun, lenChk, horner,
    decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
    List.isEmpty_iff, List.length_replicate, Bool.not_not,
    List.replicate_eq_nil_iff, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff]
  refine decide_eq_true_iff.trans (h.trans ?_)
  rw [List.length_pos_iff]

theorem lenChk_computable (as : List ℕ) :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool (lenChk as)) := by
  induction as with
  | nil =>
    rw [lenChk_nil]
    exact ⟨notComputableInPolyTime (anyComputableInPolyTime encodePair Sum.isRight)⟩
  | cons a as ih =>
    obtain ⟨C⟩ := ih
    rw [lenChk_cons]
    exact ⟨compComputableInPolyTime (ceilDivComputableInPolyTime a)
      (bothComputableInPolyTime (fun u v => u || v)
        (notComputableInPolyTime (anyComputableInPolyTime encodePair Sum.isRight))
        (bothComputableInPolyTime (fun u v => u && v)
          (anyComputableInPolyTime encodePair Sum.isLeft) C))⟩

end Closure

open Closure in
/-- For every polynomial `p`, whether the certificate of a tagged pair has
length at most `p(instance length)` is decidable in polynomial time. -/
theorem lenLe_computable (p : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool
      (fun yc : List Bool × List Bool => decide (yc.2.length ≤ p.eval yc.1.length))) := by
  obtain ⟨as, has⟩ := exists_horner p
  have h : (fun yc : List Bool × List Bool => decide (yc.2.length ≤ p.eval yc.1.length)) =
      lenChk as := by
    funext yc
    simp only [lenChk, has]
  rw [h]
  exact lenChk_computable as

/-! ### P is closed under intersection and union -/

/-- Membership in the meet of two languages. -/
theorem mem_inf_iff (A B : Language Bool) (x : List Bool) : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B :=
  Iff.rfl

/-- Membership in the join of two languages. -/
theorem mem_sup_iff (A B : Language Bool) (x : List Bool) : x ∈ A ⊔ B ↔ x ∈ A ∨ x ∈ B :=
  Iff.rfl

/-- P is closed under intersection. -/
theorem inP_inf {A B : Language Bool} : InP A → InP B → InP (A ⊓ B) := by
  rintro ⟨dA, hA, ⟨CA⟩⟩ ⟨dB, hB, ⟨CB⟩⟩
  refine ⟨fun x => dA x && dB x, fun x => ?_,
    ⟨bothComputableInPolyTime (fun u v => u && v) CA CB⟩⟩
  rw [mem_inf_iff, hA x, hB x, Bool.and_eq_true]

/-- P is closed under union. -/
theorem inP_sup {A B : Language Bool} : InP A → InP B → InP (A ⊔ B) := by
  rintro ⟨dA, hA, ⟨CA⟩⟩ ⟨dB, hB, ⟨CB⟩⟩
  refine ⟨fun x => dA x || dB x, fun x => ?_,
    ⟨bothComputableInPolyTime (fun u v => u || v) CA CB⟩⟩
  rw [mem_sup_iff, hA x, hB x, Bool.or_eq_true]

/-! ### Verifiers that reject over-long certificates -/

/-- Every language in NP has a verifier that accepts no certificate longer
than the certificate bound. -/
theorem inNP_strict {L : Language Bool} (h : InNP L) :
    ∃ (verify : List Bool × List Bool → Bool) (p : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify) ∧
      (∀ x, x ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval x.length ∧ verify (x, c) = true) ∧
      ∀ x c, verify (x, c) = true → c.length ≤ p.eval x.length := by
  obtain ⟨V, p, ⟨CV⟩, hV⟩ := h
  obtain ⟨CL⟩ := lenLe_computable p
  refine ⟨fun yc => V yc && decide (yc.2.length ≤ p.eval yc.1.length), p,
    ⟨bothComputableInPolyTime (fun u v => u && v) CV CL⟩, fun x => ?_, fun x c hc => ?_⟩
  · rw [hV x]
    constructor
    · rintro ⟨c, hc, hv⟩
      exact ⟨c, hc, by simp [hv, hc]⟩
    · rintro ⟨c, hc, hv⟩
      rw [Bool.and_eq_true] at hv
      exact ⟨c, hc, hv.1⟩
  · rw [Bool.and_eq_true] at hc
    exact of_decide_eq_true hc.2

/-! ### NP is closed downwards under reductions -/

open Composition in
/-- The output of a polynomial-time map is polynomially long. -/
theorem reduction_length {r : List Bool → List Bool}
    (R : TM2ComputableInPolyTime encodeBits encodeBits r) (x : List Bool) :
    (r x).length ≤ x.length + pushBound R.tm * R.time.eval x.length := by
  have h := output_length R.tm _ _ _ (R.outputsFun x).evals_in_steps
  have h₂ : (R.outputsFun x).steps ≤ R.time.eval x.length := (R.outputsFun x).steps_le_m
  rw [List.length_map, List.length_map] at h
  have h₃ : (r x).length ≤ x.length + pushBound R.tm * (R.outputsFun x).steps := h
  exact h₃.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₂) _)

open Composition PSubsetNP in
/-- NP is closed downwards under polynomial-time many-one reductions. -/
theorem inNP_of_reducible {A B : Language Bool} : PolyTimeReducible A B → InNP B → InNP A := by
  rintro ⟨r, ⟨R⟩, hr⟩ hB
  obtain ⟨V, p, ⟨CV⟩, hV, hstrict⟩ := inNP_strict hB
  refine ⟨V ∘ (fun xc : List Bool × List Bool => (r xc.1, xc.2)),
    p.comp (Polynomial.X + Polynomial.C (pushBound R.tm) * R.time),
    ⟨compComputableInPolyTime (pairMapComputableInPolyTime R) CV⟩, fun x => ?_⟩
  rw [hr x, hV (r x)]
  have hlen : p.eval (r x).length ≤
      (p.comp (Polynomial.X + Polynomial.C (pushBound R.tm) * R.time)).eval x.length := by
    rw [Polynomial.eval_comp]
    refine eval_mono p ?_
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      using reduction_length R x
  constructor
  · rintro ⟨c, hc, hv⟩
    exact ⟨c, hc.trans hlen, hv⟩
  · rintro ⟨c, -, hv⟩
    exact ⟨c, hstrict (r x) c hv, hv⟩

/-- NP-completeness passes up along a reduction into a language of NP. -/
theorem npComplete_of_reducible {B C : Language Bool} (hB : NPComplete B)
    (h : PolyTimeReducible B C) (hC : InNP C) : NPComplete C :=
  ⟨hC, npHard_of_reducible hB.2 h⟩

/-- Two NP-complete languages reduce to each other. -/
theorem npComplete_reducible {B C : Language Bool} (hB : NPComplete B) (hC : NPComplete C) :
    PolyTimeReducible B C ∧ PolyTimeReducible C B :=
  ⟨hC.2 B hB.1, hB.2 C hC.1⟩

/-- coNP is closed downwards under polynomial-time many-one reductions. -/
theorem inCoNP_of_reducible {A B : Language Bool} :
    PolyTimeReducible A B → InCoNP B → InCoNP A := by
  rintro ⟨r, hr, h⟩ hB
  exact inNP_of_reducible (A := complement A) (B := complement B)
    ⟨r, hr, fun x => not_congr (h x)⟩ hB

/-! ### NP is closed under union and intersection -/

/-- NP is closed under union. -/
theorem inNP_sup {A B : Language Bool} (hA : InNP A) (hB : InNP B) : InNP (A ⊔ B) := by
  obtain ⟨VA, pA, ⟨CA⟩, hVA, sA⟩ := inNP_strict hA
  obtain ⟨VB, pB, ⟨CB⟩, hVB, sB⟩ := inNP_strict hB
  refine ⟨fun yc => VA yc || VB yc, pA + pB,
    ⟨bothComputableInPolyTime (fun u v => u || v) CA CB⟩, fun x => ?_⟩
  rw [mem_sup_iff, hVA x, hVB x]
  constructor
  · rintro (⟨c, hc, hv⟩ | ⟨c, hc, hv⟩)
    · exact ⟨c, by rw [Polynomial.eval_add]; omega, by simp [hv]⟩
    · exact ⟨c, by rw [Polynomial.eval_add]; omega, by simp [hv]⟩
  · rintro ⟨c, -, hv⟩
    rw [Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · exact Or.inl ⟨c, sA x c hv, hv⟩
    · exact Or.inr ⟨c, sB x c hv, hv⟩

open Closure in
/-- NP is closed under intersection. The certificate packs one certificate
for each language. -/
theorem inNP_inf {A B : Language Bool} (hA : InNP A) (hB : InNP B) : InNP (A ⊓ B) := by
  obtain ⟨VA, pA, ⟨CA⟩, hVA, sA⟩ := inNP_strict hA
  obtain ⟨VB, pB, ⟨CB⟩, hVB, sB⟩ := inNP_strict hB
  refine ⟨fun yc => (VA ∘ fun xc : List Bool × List Bool => (xc.1, selCert false xc.2)) yc &&
      (VB ∘ fun xc : List Bool × List Bool => (xc.1, selCert true xc.2)) yc,
    Polynomial.C 2 * pA + Polynomial.C 2 * pB,
    ⟨bothComputableInPolyTime (fun u v => u && v)
      (compComputableInPolyTime (selComputableInPolyTime false) CA)
      (compComputableInPolyTime (selComputableInPolyTime true) CB)⟩, fun x => ?_⟩
  rw [mem_inf_iff, hVA x, hVB x]
  constructor
  · rintro ⟨⟨c₁, hc₁, hv₁⟩, ⟨c₂, hc₂, hv₂⟩⟩
    refine ⟨joinCert c₁ c₂, ?_, ?_⟩
    · rw [joinCert_length]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      omega
    · simp only [comp_apply, selCert_join_false, selCert_join_true, hv₁, hv₂, Bool.and_self]
  · rintro ⟨c, -, hv⟩
    rw [Bool.and_eq_true] at hv
    exact ⟨⟨_, sA x _ hv.1, hv.1⟩, ⟨_, sB x _ hv.2, hv.2⟩⟩

#print axioms anyComputableInPolyTime
#print axioms bothComputableInPolyTime
#print axioms pairMapComputableInPolyTime
#print axioms ceilDivComputableInPolyTime
#print axioms selComputableInPolyTime
#print axioms lenLe_computable
#print axioms inP_inf
#print axioms inP_sup
#print axioms inNP_strict
#print axioms inNP_of_reducible
#print axioms npComplete_of_reducible
#print axioms npComplete_reducible
#print axioms inCoNP_of_reducible
#print axioms inNP_sup
#print axioms mem_inf_iff
#print axioms mem_sup_iff
#print axioms reduction_length
#print axioms inNP_inf

end PvsNpCertificates
