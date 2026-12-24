module

public import PvsNpCertificates.Statement
public import Mathlib.Logic.Equiv.Bool

/-!
`InP` is closed under complement.

The proof reuses the decider's machine unchanged and relabels its output
alphabet through Boolean negation. Nothing analogous is claimed for `InNP`.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-- The complement of a language of bitstrings. -/
def complement (L : Language Bool) : Language Bool := {x | x ∉ L}

/-- Negating the output of a polynomial-time Boolean function keeps it
polynomial-time: compose the output-alphabet equivalence with negation. -/
noncomputable def notComputableInPolyTime {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f) :
    TM2ComputableInPolyTime ea encodeBool (fun a => !f a) where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet.trans Equiv.boolNot
  time := h.time
  outputsFun a := by
    have key := h.outputsFun a
    have e : List.map (h.outputAlphabet.trans Equiv.boolNot).invFun (encodeBool (!f a)) =
        List.map h.outputAlphabet.invFun (encodeBool (f a)) := by
      cases f a <;> rfl
    rw [e]
    exact key

/-- If `L` is in P then so is its complement. -/
theorem inP_complement (L : Language Bool) (h : InP L) : InP (complement L) := by
  obtain ⟨decide, hdecide, ⟨machine⟩⟩ := h
  refine ⟨fun x => !decide x, fun x => ?_, ⟨notComputableInPolyTime machine⟩⟩
  change x ∉ L ↔ (!decide x) = true
  rw [hdecide x]
  cases decide x <;> decide

#print axioms inP_complement

end PvsNpCertificates
