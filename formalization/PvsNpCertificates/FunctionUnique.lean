module

public import PvsNpCertificates.ConstantMachine
public import PvsNpCertificates.Determinism
public import PvsNpCertificates.Complement
import Mathlib.Tactic

/-!
What determines the function a machine computes.

A machine together with its input and output alphabet identifications
determines the Boolean function it computes (`fun_unique`). The bare machine
does not: relabelling the output alphabet through negation turns a machine for
one function into a machine for its negation (`same_tm_two_functions`).

Both facts originate from the independent audit of the sanity-check files
(2026-12-23), which corrected an earlier, stronger claim in the documentation.
-/

public section

namespace PvsNpCertificates

open Turing Computability

/-- A machine with its alphabet identifications computes at most one Boolean
function. -/
theorem fun_unique {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (A : TM2ComputableInPolyTime ea encodeBool f) (B : TM2ComputableInPolyTime ea encodeBool g)
    (h : A.toTM2ComputableAux = B.toTM2ComputableAux) : f = g := by
  obtain ⟨auxA, tA, oA⟩ := A
  obtain ⟨auxB, tB, oB⟩ := B
  simp only at h
  subst h
  funext a
  have := (output_unique _ _ _ _ (oA a).toTM2Outputs (oB a).toTM2Outputs).2
  have inj : Function.Injective auxA.outputAlphabet.invFun := auxA.outputAlphabet.symm.injective
  have := List.map_injective_iff.mpr inj this
  simpa [encodeBool] using this

/-- The same bare machine computes both the constant `true` and the constant
`false` function, under different output-alphabet identifications. -/
theorem same_tm_two_functions :
    ∃ (A : TM2ComputableInPolyTime encodeBits encodeBool (fun _ => true))
      (B : TM2ComputableInPolyTime encodeBits encodeBool (fun _ => false)), A.tm = B.tm :=
  ⟨constComputableInPolyTime encodeBits true,
   notComputableInPolyTime (constComputableInPolyTime encodeBits true), rfl⟩

#print axioms fun_unique
#print axioms same_tm_two_functions

end PvsNpCertificates
