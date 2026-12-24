module

public import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

/-!
Determinism of the machine model used in `Statement.lean`.

On each input a machine has at most one output and at most one halting time,
and a run that produces an output takes at least one step. So a non-halting
or wrong-output machine cannot satisfy `TM2OutputsInTime`.

The bare machine does not determine the Boolean function it is said to
compute; the machine together with its alphabet identifications does. See
`FunctionUnique.lean`.

These lemmas originate from the independent audit of 2026-12-23.
-/

public section

namespace PvsNpCertificates

open Turing StateTransition

/-- once `none`, always `none` -/
theorem iter_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- Two runs from the same start that both end in terminal configurations end in the same
configuration after the same number of steps. -/
theorem halting_unique {σ : Type} (f : σ → Option σ) (a b b' : σ) (hb : f b = none)
    (hb' : f b' = none) (n n' : ℕ) (h : (flip bind f)^[n] (some a) = some b)
    (h' : (flip bind f)^[n'] (some a) = some b') : n = n' ∧ b = b' := by
  have key : ∀ (c c' : σ) (k m : ℕ), f c = none → (flip bind f)^[k] (some a) = some c →
      (flip bind f)^[k + m] (some a) = some c' → m = 0 := by
    intro c c' k m hc h1 h2
    rcases m with _ | m
    · rfl
    · rw [Nat.add_comm, Function.iterate_add_apply, h1, Function.iterate_succ_apply] at h2
      have : flip bind f (some c) = none := hc
      rw [this, iter_none] at h2
      cases h2
  rcases Nat.le_total n n' with hle | hle
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    have := key b b' n m hb h h'
    subst this
    simp only [Nat.add_zero] at h'
    exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    have := key b' b n' m hb' h' h
    subst this
    simp only [Nat.add_zero] at h
    exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩

/-- A machine has at most one output on a given input, and a unique halting time. -/
theorem output_unique (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (o o' : List (tm.Γ tm.k₁))
    (h : TM2Outputs tm l (some o)) (h' : TM2Outputs tm l (some o')) :
    h.steps = h'.steps ∧ o = o' := by
  have := halting_unique tm.step (initList tm l) (haltList tm o) (haltList tm o') rfl rfl
    h.steps h'.steps h.evals_in_steps h'.evals_in_steps
  refine ⟨this.1, ?_⟩
  have h2 := congrArg (fun c : tm.Cfg => c.stk tm.k₁) this.2
  simpa [haltList] using h2

/-- The initial configuration is not a halting configuration: zero steps never suffice. -/
theorem steps_pos (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (o : List (tm.Γ tm.k₁))
    (h : TM2Outputs tm l (some o)) : 0 < h.steps := by
  rcases hs : h.steps with _ | n
  · have := h.evals_in_steps
    rw [hs] at this
    have h2 := congrArg (Option.map fun c : tm.Cfg => c.l) this
    change some (some tm.main) = some none at h2
    cases h2
  · exact Nat.succ_pos _

#print axioms halting_unique
#print axioms output_unique
#print axioms steps_pos

end PvsNpCertificates
