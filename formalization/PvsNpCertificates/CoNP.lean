module

public import PvsNpCertificates.CnfSat
public import PvsNpCertificates.PSpace

/-!
The class coNP and the NP versus coNP question: the standard class-level
theory, for the classes `InP` and `InNP` of `Statement.lean`.

Everything here is textbook material and pure reasoning about classes: no
Turing machine is constructed in this file. It builds on what the repository
already has: `complement` (`Complement.lean`), `InCoNP` and its first
properties (`Closure.lean`: `inCoNP_of_inP`, `inCoNP_complement_iff`,
`inNP_iff_inCoNP_of_pEqNP`, `inCoNP_of_reducible`, `pNeNP_of_inNP_ne_inCoNP`),
`PolyTimeReducible`, `NPHard`, `NPComplete` (`Composition.lean`), and the
containments `inEXP_of_inCoNP` (`ExpTime.lean`) and `inPSPACE_of_inCoNP`
(`PSpace.lean`), which are not restated.

New definitions:

    def CoNPHard (L : Language Bool) : Prop := ∀ A, InCoNP A → PolyTimeReducible A L
    def CoNPComplete (L : Language Bool) : Prop := InCoNP L ∧ CoNPHard L
    def NPEqCoNP : Prop := ∀ L : Language Bool, InNP L ↔ InCoNP L

What is proved:

* `complement_eq_compl`, `inCoNP_iff_inNP_compl`: the repository's
  `complement L` is the set complement `Lᶜ`, so `InCoNP L ↔ InNP Lᶜ`.
* `polyTimeReducible_complement_iff`: `A` reduces to `B` exactly when the
  complement of `A` reduces to the complement of `B` (same reduction map).
* `npHard_iff_coNPHard_complement`, `npComplete_iff_coNPComplete_complement`
  and their mirror images: hardness and completeness pass to complements.
* `coNPComplete_complement_cnfSat`, `coNPComplete_complement_threeSat`,
  `coNPComplete_complement_circuitSat`: the complements of CNF-SAT, 3-SAT and
  circuit satisfiability (the unsatisfiability languages for the encodings of
  `CnfSat.lean` and `CircuitSat.lean`; a word that does not decode is treated
  as those files treat it) are coNP-complete. No new encoding is introduced.
* `coNPHard_of_reducible`, `coNPComplete_of_reducible`: hardness and
  completeness pass up along reductions.
* `npEqCoNP_of_pEqNP`, `pNeNP_of_not_npEqCoNP`: `PEqNP` implies `NPEqCoNP`,
  so the negation of `NPEqCoNP` implies `PNeNP`.
* `npEqCoNP_iff_np_subset_coNP`, `npEqCoNP_iff_coNP_subset_np`: one inclusion
  between NP and coNP gives the other.
* `npEqCoNP_iff_inCoNP_of_npComplete`, `npEqCoNP_iff_inNP_of_coNPComplete`,
  `npEqCoNP_of_npComplete_inCoNP`, `npEqCoNP_iff_inNP_compl_cnfSat` and the
  3-SAT and circuit versions: NP = coNP exactly when one NP-complete language
  is in coNP, for instance exactly when unsatisfiability is in NP.
* `not_npEqCoNP_iff`: the negation of `NPEqCoNP` says that some language in
  NP is not in coNP.
* `pEqNP_iff_coNPComplete_inP`: for a coNP-complete `L`, `PEqNP ↔ InP L`.
* `inCoNP_sup`, `inCoNP_inf`: coNP is closed under union and intersection.
* Sanity: `inCoNP_empty`, `inCoNP_univ`, `exists_not_inCoNP`,
  `countable_inCoNP`, `exists_not_inNP_not_inCoNP` (some language is in
  neither NP nor coNP, by counting), `not_coNPHard_empty`,
  `not_coNPHard_univ`.

What is NOT proved or claimed:

* Nothing here decides NP versus coNP or P versus NP. `NPEqCoNP` is only
  stated; neither it nor its negation is proved.
* The implication between the two questions is one-directional: `PEqNP`
  implies `NPEqCoNP`. The converse (NP = coNP implies P = NP) is not known
  and is not claimed here.
* No language is shown to be in NP but not in coNP, or in coNP but not in NP,
  or in both but not in P.
-/

@[expose] public section

namespace PvsNpCertificates

/-! ### Complements -/

/-- The repository's `complement` is the set complement. -/
theorem complement_eq_compl (L : Language Bool) : complement L = Lᶜ := rfl

/-- Membership in the complement. -/
theorem mem_complement_iff (L : Language Bool) (x : List Bool) : x ∈ complement L ↔ x ∉ L :=
  Iff.rfl

/-- coNP, stated with the set complement. -/
theorem inCoNP_iff_inNP_compl (L : Language Bool) : InCoNP L ↔ InNP Lᶜ := Iff.rfl

/-- The complement of the empty language is the full language. -/
theorem complement_empty : complement (0 : Language Bool) = ⊤ := by
  ext x
  exact ⟨fun _ => trivial, fun _ h => h⟩

/-- The complement of the full language is the empty language. -/
theorem complement_univ : complement (⊤ : Language Bool) = 0 := by
  ext x
  exact ⟨fun h => (h trivial).elim, fun h => h.elim⟩

/-- De Morgan: the complement of a union. -/
theorem complement_sup (A B : Language Bool) :
    complement (A ⊔ B) = complement A ⊓ complement B := by
  ext x
  exact not_or

/-- De Morgan: the complement of an intersection. -/
theorem complement_inf (A B : Language Bool) :
    complement (A ⊓ B) = complement A ⊔ complement B := by
  ext x
  exact Classical.not_and_iff_not_or_not

/-- Complementation is injective. -/
theorem complement_injective : Function.Injective complement := by
  intro A B h
  rw [← complement_complement A, h, complement_complement]

/-- A language is in P exactly when its complement is. -/
theorem inP_complement_iff (L : Language Bool) : InP (complement L) ↔ InP L := by
  refine ⟨fun h => ?_, inP_complement L⟩
  have h' := inP_complement _ h
  rwa [complement_complement] at h'

/-! ### Definitions -/

/-- `L` is coNP-hard: every language in coNP reduces to it. -/
def CoNPHard (L : Language Bool) : Prop := ∀ A : Language Bool, InCoNP A → PolyTimeReducible A L

/-- `L` is coNP-complete: in coNP and coNP-hard. -/
def CoNPComplete (L : Language Bool) : Prop := InCoNP L ∧ CoNPHard L

/-- The statement "NP = coNP". This file proves neither it nor its negation. -/
def NPEqCoNP : Prop := ∀ L : Language Bool, InNP L ↔ InCoNP L

/-! ### Reductions and complements -/

/-- A reduction of `A` to `B` is also a reduction between the complements. -/
theorem polyTimeReducible_complement {A B : Language Bool} :
    PolyTimeReducible A B → PolyTimeReducible (complement A) (complement B) := by
  rintro ⟨r, hr, h⟩
  exact ⟨r, hr, fun x => not_congr (h x)⟩

/-- `A` reduces to `B` exactly when the complement of `A` reduces to the
complement of `B`. -/
theorem polyTimeReducible_complement_iff (A B : Language Bool) :
    PolyTimeReducible A B ↔ PolyTimeReducible (complement A) (complement B) := by
  refine ⟨polyTimeReducible_complement, fun h => ?_⟩
  have h' := polyTimeReducible_complement h
  rwa [complement_complement, complement_complement] at h'

/-- The same statement with the set complement. -/
theorem polyTimeReducible_compl_iff (A B : Language Bool) :
    PolyTimeReducible A B ↔ PolyTimeReducible Aᶜ Bᶜ :=
  polyTimeReducible_complement_iff A B

/-- `L` is NP-hard exactly when its complement is coNP-hard. -/
theorem npHard_iff_coNPHard_complement (L : Language Bool) :
    NPHard L ↔ CoNPHard (complement L) := by
  constructor
  · intro h A hA
    have h' := polyTimeReducible_complement (h (complement A) hA)
    rwa [complement_complement] at h'
  · intro h A hA
    exact (polyTimeReducible_complement_iff A L).mpr
      (h (complement A) ((inCoNP_complement_iff A).mpr hA))

/-- `L` is coNP-hard exactly when its complement is NP-hard. -/
theorem coNPHard_iff_npHard_complement (L : Language Bool) :
    CoNPHard L ↔ NPHard (complement L) := by
  rw [npHard_iff_coNPHard_complement, complement_complement]

/-- `L` is NP-complete exactly when its complement is coNP-complete. -/
theorem npComplete_iff_coNPComplete_complement (L : Language Bool) :
    NPComplete L ↔ CoNPComplete (complement L) := by
  unfold NPComplete CoNPComplete
  rw [inCoNP_complement_iff, npHard_iff_coNPHard_complement]

/-- `L` is coNP-complete exactly when its complement is NP-complete. -/
theorem coNPComplete_iff_npComplete_complement (L : Language Bool) :
    CoNPComplete L ↔ NPComplete (complement L) := by
  rw [npComplete_iff_coNPComplete_complement, complement_complement]

/-- coNP-hardness passes up along reductions. -/
theorem coNPHard_of_reducible {B C : Language Bool} (hB : CoNPHard B)
    (h : PolyTimeReducible B C) : CoNPHard C :=
  fun A hA => polyTimeReducible_trans (hB A hA) h

/-- coNP-completeness passes up along reductions into coNP. -/
theorem coNPComplete_of_reducible {B C : Language Bool} (hB : CoNPComplete B)
    (h : PolyTimeReducible B C) (hC : InCoNP C) : CoNPComplete C :=
  ⟨hC, coNPHard_of_reducible hB.2 h⟩

/-- Any two coNP-complete languages reduce to each other. -/
theorem coNPComplete_reducible {B C : Language Bool} (hB : CoNPComplete B)
    (hC : CoNPComplete C) : PolyTimeReducible B C ∧ PolyTimeReducible C B :=
  ⟨hC.2 B hB.1, hB.2 C hC.1⟩

/-! ### Concrete coNP-complete languages -/

/-- CNF unsatisfiability (the complement of `CnfSat`) is coNP-complete. -/
theorem coNPComplete_complement_cnfSat : CoNPComplete (complement CnfSat) :=
  (npComplete_iff_coNPComplete_complement _).mp cnfSat_npComplete

/-- The complement of `ThreeSat` is coNP-complete. -/
theorem coNPComplete_complement_threeSat : CoNPComplete (complement ThreeSat) :=
  (npComplete_iff_coNPComplete_complement _).mp threeSat_npComplete

/-- Circuit unsatisfiability (the complement of `CircuitSat`) is
coNP-complete. -/
theorem coNPComplete_complement_circuitSat : CoNPComplete (complement CircuitSat) :=
  (npComplete_iff_coNPComplete_complement _).mp circuitSat_npComplete

/-- A coNP-complete language exists. -/
theorem exists_coNPComplete : ∃ L : Language Bool, CoNPComplete L :=
  ⟨_, coNPComplete_complement_cnfSat⟩

/-! ### NP versus coNP -/

/-- If P = NP then NP = coNP. The converse is not known and not claimed. -/
theorem npEqCoNP_of_pEqNP (h : PEqNP) : NPEqCoNP := inNP_iff_inCoNP_of_pEqNP h

/-- If NP ≠ coNP then P ≠ NP. The converse is not known and not claimed. -/
theorem pNeNP_of_not_npEqCoNP (h : ¬ NPEqCoNP) : PNeNP :=
  pNeNP_iff_not_pEqNP.mpr fun hP => h (npEqCoNP_of_pEqNP hP)

/-- NP = coNP exactly when NP is contained in coNP. -/
theorem npEqCoNP_iff_np_subset_coNP : NPEqCoNP ↔ ∀ L : Language Bool, InNP L → InCoNP L := by
  refine ⟨fun h L => (h L).mp, fun h L => ⟨h L, fun hL => ?_⟩⟩
  have h' := h (complement L) hL
  rwa [inCoNP_complement_iff] at h'

/-- NP = coNP exactly when coNP is contained in NP. -/
theorem npEqCoNP_iff_coNP_subset_np : NPEqCoNP ↔ ∀ L : Language Bool, InCoNP L → InNP L := by
  refine ⟨fun h L => (h L).mpr, fun h L => ⟨fun hL => ?_, h L⟩⟩
  exact h (complement L) ((inCoNP_complement_iff L).mpr hL)

/-- NP = coNP as an equality of classes. -/
theorem npEqCoNP_iff_classes_eq :
    NPEqCoNP ↔ {L : Language Bool | InNP L} = {L : Language Bool | InCoNP L} :=
  ⟨fun h => Set.ext h, fun h L => by
    have h' : L ∈ {L : Language Bool | InNP L} ↔ L ∈ {L : Language Bool | InCoNP L} := by rw [h]
    exact h'⟩

/-- NP ≠ coNP says that some language in NP is not in coNP. -/
theorem not_npEqCoNP_iff : ¬ NPEqCoNP ↔ ∃ L : Language Bool, InNP L ∧ ¬ InCoNP L := by
  rw [npEqCoNP_iff_np_subset_coNP]
  push Not
  rfl

/-- If some NP-hard language is in coNP then NP = coNP. -/
theorem npEqCoNP_of_npHard_inCoNP {L : Language Bool} (hL : NPHard L) (h : InCoNP L) :
    NPEqCoNP :=
  npEqCoNP_iff_np_subset_coNP.mpr fun A hA => inCoNP_of_reducible (hL A hA) h

/-- If some NP-complete language is in coNP then NP = coNP. -/
theorem npEqCoNP_of_npComplete_inCoNP {L : Language Bool} (hL : NPComplete L) (h : InCoNP L) :
    NPEqCoNP :=
  npEqCoNP_of_npHard_inCoNP hL.2 h

/-- For an NP-complete `L`: NP = coNP exactly when `L` is in coNP. -/
theorem npEqCoNP_iff_inCoNP_of_npComplete {L : Language Bool} (hL : NPComplete L) :
    NPEqCoNP ↔ InCoNP L :=
  ⟨fun h => (h L).mp hL.1, npEqCoNP_of_npComplete_inCoNP hL⟩

/-- For an NP-complete `L`: NP = coNP exactly when the complement of `L` is
in NP. -/
theorem npEqCoNP_iff_inNP_compl_of_npComplete {L : Language Bool} (hL : NPComplete L) :
    NPEqCoNP ↔ InNP Lᶜ :=
  npEqCoNP_iff_inCoNP_of_npComplete hL

/-- For a coNP-complete `L`: NP = coNP exactly when `L` is in NP. -/
theorem npEqCoNP_iff_inNP_of_coNPComplete {L : Language Bool} (hL : CoNPComplete L) :
    NPEqCoNP ↔ InNP L := by
  rw [npEqCoNP_iff_inCoNP_of_npComplete ((coNPComplete_iff_npComplete_complement L).mp hL),
    inCoNP_complement_iff]

/-- NP = coNP exactly when CNF unsatisfiability is in NP. -/
theorem npEqCoNP_iff_inNP_compl_cnfSat : NPEqCoNP ↔ InNP CnfSatᶜ :=
  npEqCoNP_iff_inNP_compl_of_npComplete cnfSat_npComplete

/-- NP = coNP exactly when the complement of 3-SAT is in NP. -/
theorem npEqCoNP_iff_inNP_compl_threeSat : NPEqCoNP ↔ InNP ThreeSatᶜ :=
  npEqCoNP_iff_inNP_compl_of_npComplete threeSat_npComplete

/-- NP = coNP exactly when circuit unsatisfiability is in NP. -/
theorem npEqCoNP_iff_inNP_compl_circuitSat : NPEqCoNP ↔ InNP CircuitSatᶜ :=
  npEqCoNP_iff_inNP_compl_of_npComplete circuitSat_npComplete

/-- If CNF unsatisfiability is not in NP then P ≠ NP. -/
theorem pNeNP_of_not_inNP_compl_cnfSat (h : ¬ InNP CnfSatᶜ) : PNeNP :=
  pNeNP_of_not_npEqCoNP fun hE => h (npEqCoNP_iff_inNP_compl_cnfSat.mp hE)

/-- For a coNP-complete `L`: P = NP exactly when `L` is in P. -/
theorem pEqNP_iff_coNPComplete_inP {L : Language Bool} (hL : CoNPComplete L) :
    PEqNP ↔ InP L := by
  rw [pEqNP_iff_npComplete_inP ((coNPComplete_iff_npComplete_complement L).mp hL),
    inP_complement_iff]

/-! ### Closure of coNP under union and intersection -/

/-- coNP is closed under union. -/
theorem inCoNP_sup {A B : Language Bool} (hA : InCoNP A) (hB : InCoNP B) : InCoNP (A ⊔ B) := by
  unfold InCoNP
  rw [complement_sup]
  exact inNP_inf hA hB

/-- coNP is closed under intersection. -/
theorem inCoNP_inf {A B : Language Bool} (hA : InCoNP A) (hB : InCoNP B) : InCoNP (A ⊓ B) := by
  unfold InCoNP
  rw [complement_inf]
  exact inNP_sup hA hB

/-- NP ∩ coNP is closed under complement. -/
theorem inNP_and_inCoNP_complement {L : Language Bool} (h : InNP L ∧ InCoNP L) :
    InNP (complement L) ∧ InCoNP (complement L) :=
  ⟨h.2, (inCoNP_complement_iff L).mpr h.1⟩

/-! ### Sanity: coNP is neither empty nor everything -/

/-- The empty language is in coNP. -/
theorem inCoNP_empty : InCoNP (0 : Language Bool) := inCoNP_of_inP inP_empty

/-- The full language is in coNP. -/
theorem inCoNP_univ : InCoNP (⊤ : Language Bool) := inCoNP_of_inP inP_univ

/-- Some language is not in coNP. -/
theorem exists_not_inCoNP : ∃ L : Language Bool, ¬ InCoNP L := by
  obtain ⟨L, hL⟩ := exists_not_inNP
  exact ⟨complement L, fun h => hL ((inCoNP_complement_iff L).mp h)⟩

/-- There are only countably many languages in coNP. -/
theorem countable_inCoNP : Set.Countable {L : Language Bool | InCoNP L} :=
  countable_inNP.preimage_of_injOn (f := complement) complement_injective.injOn

/-- Some language is in neither NP nor coNP. -/
theorem exists_not_inNP_not_inCoNP : ∃ L : Language Bool, ¬ InNP L ∧ ¬ InCoNP L := by
  by_contra hcon
  have hall : ∀ L : Language Bool, L ∈ {L : Language Bool | InNP L} ∪ {L | InCoNP L} := by
    intro L
    by_contra hL
    exact hcon ⟨L, fun h => hL (Or.inl h), fun h => hL (Or.inr h)⟩
  have hc : (Set.univ : Set (Set (List Bool))).Countable :=
    (countable_inNP.union countable_inCoNP).mono fun L _ => hall L
  have : Countable (Set (List Bool)) := Set.countable_univ_iff.mp hc
  obtain ⟨L, hL⟩ := NotAllInP.exists_not_mem_range (id : Set (List Bool) → Set (List Bool))
  exact hL ⟨L, rfl⟩

/-- The empty language is not coNP-hard. -/
theorem not_coNPHard_empty : ¬ CoNPHard 0 := by
  rw [coNPHard_iff_npHard_complement, complement_empty]
  exact not_npHard_univ

/-- The full language is not coNP-hard. -/
theorem not_coNPHard_univ : ¬ CoNPHard ⊤ := by
  rw [coNPHard_iff_npHard_complement, complement_univ]
  exact not_npHard_empty

#print axioms complement_eq_compl
#print axioms mem_complement_iff
#print axioms inCoNP_iff_inNP_compl
#print axioms complement_empty
#print axioms complement_univ
#print axioms complement_sup
#print axioms complement_inf
#print axioms complement_injective
#print axioms inP_complement_iff
#print axioms polyTimeReducible_complement
#print axioms polyTimeReducible_complement_iff
#print axioms polyTimeReducible_compl_iff
#print axioms npHard_iff_coNPHard_complement
#print axioms coNPHard_iff_npHard_complement
#print axioms npComplete_iff_coNPComplete_complement
#print axioms coNPComplete_iff_npComplete_complement
#print axioms coNPHard_of_reducible
#print axioms coNPComplete_of_reducible
#print axioms coNPComplete_reducible
#print axioms coNPComplete_complement_cnfSat
#print axioms coNPComplete_complement_threeSat
#print axioms coNPComplete_complement_circuitSat
#print axioms exists_coNPComplete
#print axioms npEqCoNP_of_pEqNP
#print axioms pNeNP_of_not_npEqCoNP
#print axioms npEqCoNP_iff_np_subset_coNP
#print axioms npEqCoNP_iff_coNP_subset_np
#print axioms npEqCoNP_iff_classes_eq
#print axioms not_npEqCoNP_iff
#print axioms npEqCoNP_of_npHard_inCoNP
#print axioms npEqCoNP_of_npComplete_inCoNP
#print axioms npEqCoNP_iff_inCoNP_of_npComplete
#print axioms npEqCoNP_iff_inNP_compl_of_npComplete
#print axioms npEqCoNP_iff_inNP_of_coNPComplete
#print axioms npEqCoNP_iff_inNP_compl_cnfSat
#print axioms npEqCoNP_iff_inNP_compl_threeSat
#print axioms npEqCoNP_iff_inNP_compl_circuitSat
#print axioms pNeNP_of_not_inNP_compl_cnfSat
#print axioms pEqNP_iff_coNPComplete_inP
#print axioms inCoNP_sup
#print axioms inCoNP_inf
#print axioms inNP_and_inCoNP_complement
#print axioms inCoNP_empty
#print axioms inCoNP_univ
#print axioms exists_not_inCoNP
#print axioms countable_inCoNP
#print axioms exists_not_inNP_not_inCoNP
#print axioms not_coNPHard_empty
#print axioms not_coNPHard_univ

end PvsNpCertificates
