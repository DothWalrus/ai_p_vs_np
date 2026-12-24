module

public import PvsNpCertificates.SingleTapeToStack
public import PvsNpCertificates.StackToSingleTape

/-!
The multi-stack classes of `Statement.lean` equal the single-tape classes of
`SingleTape.lean`, and the two forms of the P versus NP statement are
equivalent.

So the statement does not depend on which of Mathlib's two machine models
(multi-stack `TM2` or single-tape `TM0`) is used: `PEqNP` holds exactly when
every language with a polynomial-time single-tape verifier has a
polynomial-time single-tape decider. Both forms share the encodings
`encodeBits` and `encodePair`, the certificate-length convention and the time
measure. Neither side is proved.
-/

@[expose] public section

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

/-- The single-tape statements are exact negations of each other. -/
theorem singleTapePNeNP_iff_not_singleTapePEqNP : SingleTapePNeNP ↔ ¬ SingleTapePEqNP :=
  (pNeNP_iff_singleTapePNeNP.symm.trans pNeNP_iff_not_pEqNP).trans
    (not_congr pEqNP_iff_singleTapePEqNP)

/-- P ⊆ NP for single-tape machines. -/
theorem singleTapeInP_imp_singleTapeInNP (L : Language Bool) :
    SingleTapeInP L → SingleTapeInNP L :=
  fun h => (inNP_iff_singleTapeInNP L).mp (inP_imp_inNP L ((inP_iff_singleTapeInP L).mpr h))

#print axioms singleTapePNeNP_iff_not_singleTapePEqNP
#print axioms singleTapeInP_imp_singleTapeInNP
#print axioms inP_iff_singleTapeInP
#print axioms inNP_iff_singleTapeInNP
#print axioms pEqNP_iff_singleTapePEqNP
#print axioms pNeNP_iff_singleTapePNeNP

end PvsNpCertificates
