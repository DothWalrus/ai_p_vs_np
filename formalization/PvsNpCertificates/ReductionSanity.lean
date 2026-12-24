module

public import PvsNpCertificates.Composition
public import PvsNpCertificates.NotAllInP
public import PvsNpCertificates.FirstBit

/-!
Sanity checks on reductions and NP-hardness.

Only the empty language reduces to the empty language, and only the full
language reduces to the full language, so neither is NP-hard. NP-hardness is
upward closed under reductions. Some language is in neither P nor NP.

These lemmas originate from the independent audit of `Composition.lean` and
`NotAllInP.lean` (2026-12-23). No language is proved NP-hard here.
-/

public section

namespace PvsNpCertificates

theorem red_empty {A : Language Bool} (h : PolyTimeReducible A 0) : A = 0 := by
  obtain ⟨r, _, hr⟩ := h
  ext x
  exact ⟨fun hx => (hr x).mp hx, fun hx => False.elim hx⟩

theorem red_univ {A : Language Bool} (h : PolyTimeReducible A ⊤) : A = ⊤ := by
  obtain ⟨r, _, hr⟩ := h
  ext x
  exact ⟨fun _ => trivial, fun _ => (hr x).mpr trivial⟩

/-- The empty language is not NP-hard. -/
theorem not_npHard_empty : ¬ NPHard 0 :=
  fun h => firstBit_ne_empty (red_empty (h _ inNP_firstBit))

/-- The language of all bitstrings is not NP-hard. -/
theorem not_npHard_univ : ¬ NPHard ⊤ :=
  fun h => firstBit_ne_univ (red_univ (h _ inNP_firstBit))

/-- NP-hardness passes up along reductions. -/
theorem npHard_of_reducible {B C : Language Bool} (hB : NPHard B)
    (h : PolyTimeReducible B C) : NPHard C :=
  fun A hA => polyTimeReducible_trans (hB A hA) h

/-- Some language is in neither P nor NP. -/
theorem exists_not_inP_not_inNP : ∃ L : Language Bool, ¬ InP L ∧ ¬ InNP L := by
  obtain ⟨L, hL⟩ := exists_not_inNP
  exact ⟨L, fun h => hL (inP_imp_inNP L h), hL⟩

#print axioms red_empty
#print axioms red_univ
#print axioms not_npHard_empty
#print axioms not_npHard_univ
#print axioms npHard_of_reducible
#print axioms exists_not_inP_not_inNP

end PvsNpCertificates
