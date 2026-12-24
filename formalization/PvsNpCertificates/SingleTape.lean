module

public import PvsNpCertificates.Statement
public import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
A textbook-style single-tape definition of polynomial time, for comparison
with the multi-stack definition used in `Statement.lean`.

The machine is Mathlib's `Turing.TM0`: one two-way infinite tape, a finite
tape alphabet with a blank symbol, finitely many states, and a transition
function that in each step either moves the head one cell or writes one
symbol. The input is written on the tape starting at the head. The machine
answers by the state in which it halts.

This file contains definitions only. Whether these classes coincide with
`InP` and `InNP` is the subject of separate files; nothing is claimed here.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-- `g` is decided in polynomial time by a single-tape Turing machine, on
inputs presented through the encoding `ea`.

* `Γ` is the finite tape alphabet and `default : Γ` is the blank.
* `Λ` is the finite set of states and `default : Λ` is the start state.
* `embed` writes input symbols as tape symbols; it is injective and never
  produces the blank, so the end of the input is detectable.
* On input `a` the machine reaches, within `p(length of the encoded input)`
  steps, a configuration with no successor, and `accept` applied to the state
  of that configuration is `g a`.

Nothing is required on tapes that do not encode an input. -/
def SingleTapePolyTime {α αΓ : Type} (ea : α → List αΓ) (g : α → Bool) : Prop :=
  ∃ (Γ Λ : Type) (_ : Fintype Γ) (_ : Inhabited Γ) (_ : Fintype Λ) (_ : Inhabited Λ)
    (M : TM0.Machine Γ Λ) (embed : αΓ → Γ) (accept : Λ → Bool) (p : Polynomial ℕ),
    Function.Injective embed ∧ (∀ s, embed s ≠ default) ∧
    ∀ a, ∃ n ≤ p.eval (ea a).length, ∃ c : TM0.Cfg Γ Λ,
      (flip bind (TM0.step M))^[n] (some (TM0.init ((ea a).map embed))) = some c ∧
      TM0.step M c = none ∧ accept c.q = g a

/-- `L` is decided in polynomial time by a single-tape Turing machine. -/
def SingleTapeInP (L : Language Bool) : Prop :=
  ∃ decide : List Bool → Bool,
    (∀ x, x ∈ L ↔ decide x = true) ∧ SingleTapePolyTime encodeBits decide

/-- `L` has a polynomial-time single-tape verifier with polynomially bounded
certificates. -/
def SingleTapeInNP (L : Language Bool) : Prop :=
  ∃ (verify : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    SingleTapePolyTime encodePair verify ∧
    ∀ x, x ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval x.length ∧ verify (x, c) = true

/-- If the single-tape and multi-stack notions of polynomial time agree for
Boolean functions under every encoding used here, then the single-tape classes
are the classes of `Statement.lean`. -/
theorem singleTape_classes_of_equiv
    (h₁ : ∀ decide : List Bool → Bool, SingleTapePolyTime encodeBits decide ↔
      Nonempty (TM2ComputableInPolyTime encodeBits encodeBool decide))
    (h₂ : ∀ verify : List Bool × List Bool → Bool, SingleTapePolyTime encodePair verify ↔
      Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify))
    (L : Language Bool) :
    (SingleTapeInP L ↔ InP L) ∧ (SingleTapeInNP L ↔ InNP L) := by
  constructor
  · constructor
    · rintro ⟨d, hd, hm⟩
      exact ⟨d, hd, (h₁ d).mp hm⟩
    · rintro ⟨d, hd, hm⟩
      exact ⟨d, hd, (h₁ d).mpr hm⟩
  · constructor
    · rintro ⟨v, p, hm, hv⟩
      exact ⟨v, p, (h₂ v).mp hm, hv⟩
    · rintro ⟨v, p, hm, hv⟩
      exact ⟨v, p, (h₂ v).mpr hm, hv⟩

#print axioms singleTape_classes_of_equiv

end PvsNpCertificates
