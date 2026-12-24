module

public import PvsNpCertificates.SingleTapeToStack
public import PvsNpCertificates.StackToSingleTape

/-!
The multi-stack classes of `Statement.lean` equal the single-tape classes of
`SingleTape.lean`, and the two forms of the P versus NP statement are
equivalent.

This removes the dependence of the statement on Mathlib's multi-stack model:
`PEqNP` holds exactly when every language with a polynomial-time single-tape
verifier has a polynomial-time single-tape decider. Neither side is proved.
-/

public section

namespace PvsNpCertificates

/-- A language is in the multi-stack class P exactly when a single-tape Turing
machine decides it in polynomial time. -/
theorem inP_iff_singleTapeInP (L : Language Bool) : InP L ↔ SingleTapeInP L :=
  ⟨singleTapeInP_of_inP, inP_of_singleTapeInP L⟩

/-- A language is in the multi-stack class NP exactly when it has a
polynomial-time single-tape verifier with polynomially bounded certificates. -/
theorem inNP_iff_singleTapeInNP (L : Language Bool) : InNP L ↔ SingleTapeInNP L :=
  ⟨singleTapeInNP_of_inNP, inNP_of_singleTapeInNP L⟩

/-- "P = NP" for single-tape Turing machines. -/
def SingleTapePEqNP : Prop := ∀ L : Language Bool, SingleTapeInNP L → SingleTapeInP L

/-- "P ≠ NP" for single-tape Turing machines. -/
def SingleTapePNeNP : Prop := ∃ L : Language Bool, SingleTapeInNP L ∧ ¬ SingleTapeInP L

/-- The multi-stack and single-tape forms of "P = NP" are equivalent. -/
theorem pEqNP_iff_singleTapePEqNP : PEqNP ↔ SingleTapePEqNP :=
  ⟨fun h L hL => (inP_iff_singleTapeInP L).mp (h L ((inNP_iff_singleTapeInNP L).mpr hL)),
   fun h L hL => (inP_iff_singleTapeInP L).mpr (h L ((inNP_iff_singleTapeInNP L).mp hL))⟩

/-- The multi-stack and single-tape forms of "P ≠ NP" are equivalent. -/
theorem pNeNP_iff_singleTapePNeNP : PNeNP ↔ SingleTapePNeNP :=
  ⟨fun ⟨L, h₁, h₂⟩ => ⟨L, (inNP_iff_singleTapeInNP L).mp h₁,
      fun h => h₂ ((inP_iff_singleTapeInP L).mpr h)⟩,
   fun ⟨L, h₁, h₂⟩ => ⟨L, (inNP_iff_singleTapeInNP L).mpr h₁,
      fun h => h₂ ((inP_iff_singleTapeInP L).mp h)⟩⟩

#print axioms inP_iff_singleTapeInP
#print axioms inNP_iff_singleTapeInNP
#print axioms pEqNP_iff_singleTapePEqNP
#print axioms pNeNP_iff_singleTapePNeNP

end PvsNpCertificates
