module

public import PvsNpCertificates.CoNP
public import PvsNpCertificates.Universal
public import PvsNpCertificates.FirstBit
public import PvsNpCertificates.ReductionSanity
import Mathlib.Tactic

/-!
Hardness under the hypothesis P = NP, for the classes of `Statement.lean`
and the polynomial-time many-one reductions of `Composition.lean`.

`ReductionSanity.lean` proves, with no hypothesis, that the empty language
and the language of all bitstrings are not NP-hard. This file proves the
classical converse: a language in P reduces to every language other than
those two, so that under the hypothesis P = NP every other language is
NP-hard.

    theorem polyTimeReducible_of_inP {A B : Language Bool} (hA : InP A) (h0 : B ≠ 0)
        (h1 : B ≠ ⊤) : PolyTimeReducible A B
    theorem npHard_iff_nontrivial_of_pEqNP (h : PEqNP) (B : Language Bool) :
        NPHard B ↔ B ≠ 0 ∧ B ≠ ⊤
    theorem npComplete_iff_of_pEqNP (h : PEqNP) (B : Language Bool) :
        NPComplete B ↔ InP B ∧ B ≠ 0 ∧ B ≠ ⊤
    theorem pEqNP_iff_npHard_of_inP {B : Language Bool} (hB : InP B) (h0 : B ≠ 0)
        (h1 : B ≠ ⊤) : PEqNP ↔ NPHard B
    theorem pEqNP_iff_npHard_firstBitLanguage : PEqNP ↔ NPHard firstBitLanguage
    theorem pNeNP_iff_exists_nontrivial_inP_not_npHard :
        PNeNP ↔ ∃ B : Language Bool, InP B ∧ B ≠ 0 ∧ B ≠ ⊤ ∧ ¬ NPHard B

Every statement of this file is proved in it; no stage is left open. `0` is
the empty language and `⊤` the language of all bitstrings
(`language_zero_eq_empty`, `language_top_eq_univ` in `ConstantMachine.lean`).
`B ≠ 0` says that `B` has a member, and `B ≠ ⊤` that some bitstring is not in
`B` (`HPNP.ne_empty_iff`, `HPNP.ne_univ_iff`). No language, no class and no
notion of reduction is defined here, and there is no encoding: the theorems
are about arbitrary languages of bitstrings and about the first-bit language
of `FirstBit.lean`. `PolyTimeReducible A B` asks for a map `r` on bitstrings,
computable in polynomial time, with `x ∈ A ↔ r x ∈ B` for every `x`.

## What these statements are, and what they are not

* Nothing here decides P versus NP. Neither `PEqNP` nor `PNeNP` is proved.
  The results of the first group below do not mention either statement.
  Each of the others has `PEqNP` as a hypothesis, or is an equivalence
  between `PEqNP` (or `PNeNP`) and a statement that is therefore exactly as
  open as the question, or concludes `PEqNP` or `PNeNP` from hypotheses that
  some language meets exactly when the conclusion holds.
* The theorems with a hypothesis `h : PEqNP` say nothing if P ≠ NP.
* No language is proved NP-hard here. The only facts of non-hardness are
  restatements of `not_npHard_empty` and `not_npHard_univ` of
  `ReductionSanity.lean` (`npHard_ne_empty`, `npHard_ne_univ`) and of their
  analogues for coNP. For every other language a proof that it is not
  NP-hard would be a proof of P ≠ NP (`pNeNP_of_nontrivial_not_npHard`).
* The informal reading is the textbook remark "if P = NP then every language
  in P except the two trivial ones is NP-complete"
  (`npComplete_iff_of_pEqNP`). Hence, for a language of P other than those
  two, "is NP-hard" is the statement P = NP in another form
  (`pEqNP_iff_npHard_of_inP`; for the first-bit language of `FirstBit.lean`,
  `pEqNP_iff_npHard_firstBitLanguage`). A proof that such a language is
  NP-hard would be a proof of P = NP, and a proof that it is not NP-hard
  would be a proof of P ≠ NP. The equivalence restates the question; it is
  not evidence about it.
* `NPHard B` does not ask that `B` be in NP. Under `PEqNP` every language
  with a member and a non-member is NP-hard, decidable or not.
* Many-one reductions are essential to the two exceptions. A reduction must
  turn the question `x ∈ A` into ONE question `r x ∈ B` with the same answer.
  This is why only the empty language reduces to the empty language and only
  the full language to the full language (`polyTimeReducible_empty_iff`,
  `polyTimeReducible_univ_iff`), whatever holds of P versus NP, and why these
  two languages are never NP-hard. Reductions that may ask several questions
  (Turing reductions) and reductions with a smaller resource bound
  (logarithmic space) are not considered here.

## The reduction

The proof of `polyTimeReducible_of_inP` is the classical one: decide whether
`x ∈ A`, then write a fixed member `y` of `B` if the answer is yes and a
fixed non-member `n` of `B` if it is no.

* The map is `HPNP.pickRed dec y n`, that is `x ↦ cond (dec x) y n`, where
  `dec` is a polynomial-time decider of `A` supplied by the hypothesis
  `InP A`. Its only values are the two words `y` and `n`: it sends every
  member of `A` to `y` and every non-member to `n` (`HPNP.pickRed_of_mem`,
  `HPNP.pickRed_of_notMem`). `HPNP.two_valued_reduction` states the existence
  of such a polynomial-time map for a language of P and an arbitrary pair of
  words.
* In `polyTimeReducible_of_inP` the words `y` and `n` are not explicit. They
  are obtained from `B ≠ 0` and `B ≠ ⊤` by classical reasoning; `B` is an
  arbitrary set of bitstrings, possibly undecidable. The theorem states that
  a reduction exists, which is what `PolyTimeReducible` asks; it gives no
  procedure that finds one from a description of `B`.
  `polyTimeReducible_of_inP_of_mem_of_notMem` is the form in which `y` and
  `n` are given.
* No new Turing machine is defined. The machine is the composition
  (`compComputableInPolyTime`) of the decider's machine with the generic
  finite-state transducer machine of `Universal.lean`
  (`Universal.transducerComputable`), run with the one-state transition table
  `HPNP.pickδ y n` on the decider's output, the one-symbol word
  `encodeBool (dec x)`. That the word is written by a transducer, and not by
  a machine built for the purpose, is a choice made for the convenience of
  the proof. On an arbitrary word the table replaces every bit by `y` or by
  `n` (`HPNP.pick_trRun`); it is only ever run on words of one symbol
  (`HPNP.pick_trRun_encodeBool`). The running time is polynomial by the
  composition theorem; no explicit bound is stated.

## Results

1. Results that do not mention P versus NP:

* `polyTimeReducible_of_inP`, `polyTimeReducible_of_inP_of_mem_of_notMem`;
* `polyTimeReducible_iff_of_inP`: a language `A` of P reduces to `B` exactly
  when `B = 0 → A = 0` and `B = ⊤ → A = ⊤`; in particular any two languages
  of P that are neither empty nor full reduce to each other;
* `polyTimeReducible_empty_iff`, `polyTimeReducible_univ_iff`: `red_empty`
  and `red_univ` of `ReductionSanity.lean` as equivalences (the added
  directions are reflexivity);
* `npHard_ne_empty`, `npHard_ne_univ`, `coNPHard_ne_empty`,
  `coNPHard_ne_univ`: restatements of the four non-hardness facts of
  `ReductionSanity.lean` and `CoNP.lean`.

2. Results with the hypothesis `PEqNP`:

* `npHard_iff_nontrivial_of_pEqNP`, `npComplete_iff_of_pEqNP`,
  `npComplete_iff_inNP_of_pEqNP` (the last is immediate from the first and
  the definition of `NPComplete`);
* `coNPHard_iff_nontrivial_of_pEqNP`, `coNPComplete_iff_of_pEqNP`,
  `npHard_iff_coNPHard_of_pEqNP`.

3. Equivalent forms of `PEqNP` and of `PNeNP`:

* `pEqNP_iff_npHard_of_inP`, `pEqNP_iff_npComplete_of_inP`,
  `pEqNP_iff_coNPHard_of_inP` for a language of P that is neither empty nor
  full; `pEqNP_iff_npHard_firstBitLanguage`,
  `pEqNP_iff_npComplete_firstBitLanguage`,
  `pEqNP_iff_coNPHard_firstBitLanguage` for the first-bit language;
* `pEqNP_iff_forall_nontrivial_npHard`: `PEqNP` holds exactly when every
  language other than the empty and the full one is NP-hard;
  `pEqNP_iff_exists_inP_npHard`: exactly when some language of P is NP-hard;
* `pNeNP_iff_exists_nontrivial_not_npHard`: `PNeNP` holds exactly when some
  language other than the empty and the full one is not NP-hard;
  `pNeNP_iff_exists_nontrivial_inP_not_npHard`,
  `pNeNP_iff_exists_nontrivial_inP_not_coNPHard`: exactly when some such
  language of P is not NP-hard, or is not coNP-hard;
* `pNeNP_iff_forall_inP_not_npHard`: `PNeNP` holds exactly when no language
  of P is NP-hard.

4. Implications with conclusion `PEqNP` or `PNeNP`. In each case some
language meets the hypotheses exactly when the conclusion holds, so the
hypotheses are as open as the question:

* `pEqNP_of_npHard_inP`, `pEqNP_of_coNPHard_inP`: if an NP-hard, or a
  coNP-hard, language is in P then `PEqNP`. Conversely, under `PEqNP` the
  first-bit language is in P, NP-hard and coNP-hard (`inP_firstBit`,
  `pEqNP_iff_npHard_firstBitLanguage`, `pEqNP_iff_coNPHard_firstBitLanguage`;
  in existential form `pEqNP_iff_exists_inP_npHard`). The first of the two
  implications is `pEqNP_of_npComplete_inP` of `Composition.lean` with
  `NPHard` in place of `NPComplete`.
* `pNeNP_of_nontrivial_not_npHard`, `pNeNP_of_nontrivial_not_coNPHard`: if a
  language other than the empty and the full one is not NP-hard, or not
  coNP-hard, then `PNeNP`. The converses are parts of
  `pNeNP_iff_exists_nontrivial_not_npHard` and
  `pNeNP_iff_exists_nontrivial_inP_not_coNPHard`.

Hypotheses of the helper theorems of the namespace `HPNP`:
`pickRed_computable` assumes that `dec` is computable in polynomial time;
`pickRed_of_mem`, `pickRed_of_notMem` and `pickRed_mem` assume that `dec`
decides `A` (`∀ x, x ∈ A ↔ dec x = true`), and `pickRed_mem` also that
`y ∈ B` and `n ∉ B`; `two_valued_reduction` assumes `InP A` only.

## What is NOT proved

* `PEqNP`, `PNeNP`, and NP-hardness of any language.
* Anything about which languages outside P are NP-hard if P ≠ NP. (That no
  language of P is NP-hard in that case is `pNeNP_iff_forall_inP_not_npHard`.)
  Ladner's theorem on languages of NP that are neither in P nor NP-complete
  is not formalized.
* Anything about Turing reductions or logarithmic-space reductions.

## Source

Classical; a standard textbook exercise. The statements and proofs of the
main theorems follow Appendix A of the independent audit of
`ReductionSanity.lean` and `CircuitsComplete.lean`
(`research/reports/2026-12-25-reduction-sanity-circuits-complete-independent-audit.md`),
which compiled them in a scratch file outside the repository and observed
that for every language other than the empty and the full one a proof of
non-hardness would prove P ≠ NP. Here the reduction map is made explicit,
and the complete characterisation of the reductions from a language of P,
further equivalent forms of `PEqNP` and `PNeNP`, and the mirror images for
coNP are added. Nothing here bears on whether `PEqNP` or `PNeNP` holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

namespace HPNP

/-! ### Languages with a member and a non-member -/

/-- A language differs from the empty language exactly when it has a member. -/
theorem ne_empty_iff (B : Language Bool) : B ≠ 0 ↔ ∃ y, y ∈ B := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h (by
      ext x
      exact ⟨fun hx => (hc x hx).elim, fun hx => (Language.notMem_zero x hx).elim⟩)
  · rintro ⟨y, hy⟩ rfl
    exact Language.notMem_zero y hy

/-- A language differs from the language of all bitstrings exactly when some
bitstring is not a member. -/
theorem ne_univ_iff (B : Language Bool) : B ≠ ⊤ ↔ ∃ n, n ∉ B := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h (by
      ext x
      exact ⟨fun _ => trivial, fun _ => hc x⟩)
  · rintro ⟨n, hn⟩ rfl
    exact hn trivial

/-! ### The reduction: decide, then write one of two fixed words -/

/-- Transition table of a transducer with one state: for the input symbol
`true` it writes the word `y`, for the input symbol `false` the word `n`. -/
def pickδ (y n : List Bool) : Unit → Bool → Unit × List Bool := fun _ b => ((), cond b y n)

/-- At the end of its input the transducer writes nothing. -/
def pickFin : Unit → List Bool := fun _ => []

/-- The reduction map: the word `y` where `dec` answers `true`, the word `n`
where it answers `false`. -/
def pickRed (dec : List Bool → Bool) (y n : List Bool) : List Bool → List Bool :=
  fun x => cond (dec x) y n

/-- What the table does on every input: each bit is replaced by `y` or `n`. -/
theorem pick_trRun (y n l : List Bool) :
    Universal.trRun (pickδ y n) pickFin () l = l.flatMap fun b => cond b y n := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show cond b y n ++ Universal.trRun (pickδ y n) pickFin () l = _
    rw [ih, List.flatMap_cons]

/-- On the one-symbol code of a bit the transducer writes `y` or `n`. -/
theorem pick_trRun_encodeBool (y n : List Bool) (b : Bool) :
    Universal.trRun (pickδ y n) pickFin () (encodeBool b) = cond b y n := by
  show Universal.trRun (pickδ y n) pickFin () [b] = _
  rw [pick_trRun]
  simp

/-- If `dec` is computable in polynomial time, so is `pickRed dec y n`: the
machine for `dec` followed by the generic transducer machine. -/
theorem pickRed_computable {dec : List Bool → Bool}
    (hdec : Nonempty (TM2ComputableInPolyTime encodeBits encodeBool dec)) (y n : List Bool) :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (pickRed dec y n)) := by
  obtain ⟨C⟩ := hdec
  have h := compComputableInPolyTime C
    (Universal.transducerComputable encodeBool (pickδ y n) pickFin ())
  have e : (fun b : Bool => Universal.trRun (pickδ y n) pickFin () (encodeBool b)) ∘ dec =
      pickRed dec y n := by
    funext x
    exact pick_trRun_encodeBool y n (dec x)
  rw [e] at h
  exact ⟨h⟩

/-- On a member of the decided language the map writes `y`. -/
theorem pickRed_of_mem {A : Language Bool} {dec : List Bool → Bool}
    (hdec : ∀ x, x ∈ A ↔ dec x = true) (y n : List Bool) {x : List Bool} (hx : x ∈ A) :
    pickRed dec y n x = y := by
  show cond (dec x) y n = y
  rw [(hdec x).mp hx]
  rfl

/-- On a non-member of the decided language the map writes `n`. -/
theorem pickRed_of_notMem {A : Language Bool} {dec : List Bool → Bool}
    (hdec : ∀ x, x ∈ A ↔ dec x = true) (y n : List Bool) {x : List Bool} (hx : x ∉ A) :
    pickRed dec y n x = n := by
  show cond (dec x) y n = n
  have h : dec x = false := by
    cases hd : dec x
    · rfl
    · exact (hx ((hdec x).mpr hd)).elim
  rw [h]
  rfl

/-- The map is a reduction to every language that contains `y` and not `n`. -/
theorem pickRed_mem {A B : Language Bool} {dec : List Bool → Bool}
    (hdec : ∀ x, x ∈ A ↔ dec x = true) {y n : List Bool} (hy : y ∈ B) (hn : n ∉ B)
    (x : List Bool) : x ∈ A ↔ pickRed dec y n x ∈ B := by
  constructor
  · intro hx
    rw [pickRed_of_mem hdec y n hx]
    exact hy
  · intro h
    by_contra hx
    rw [pickRed_of_notMem hdec y n hx] at h
    exact hn h

/-- The shape of the reduction: for a language `A` in P and any two words `y`
and `n` there is a polynomial-time map that sends every member of `A` to `y`
and every non-member to `n`. -/
theorem two_valued_reduction {A : Language Bool} (hA : InP A) (y n : List Bool) :
    ∃ r : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime encodeBits encodeBits r) ∧
        (∀ x, x ∈ A → r x = y) ∧ ∀ x, x ∉ A → r x = n := by
  obtain ⟨dec, hdec, C⟩ := hA
  exact ⟨pickRed dec y n, pickRed_computable C y n,
    fun _ hx => pickRed_of_mem hdec y n hx, fun _ hx => pickRed_of_notMem hdec y n hx⟩

end HPNP

/-! ### Results that do not mention P versus NP -/

/-- A language in P reduces to every language of which a member `y` and a
non-member `n` are given: decide, then write `y` or `n`. -/
theorem polyTimeReducible_of_inP_of_mem_of_notMem {A B : Language Bool} (hA : InP A)
    {y n : List Bool} (hy : y ∈ B) (hn : n ∉ B) : PolyTimeReducible A B := by
  obtain ⟨dec, hdec, C⟩ := hA
  exact ⟨HPNP.pickRed dec y n, HPNP.pickRed_computable C y n, HPNP.pickRed_mem hdec hy hn⟩

/-- Every language in P reduces to every language that is neither empty nor
the language of all bitstrings. There is no hypothesis about P versus NP,
and none on `B` beyond the two inequalities. -/
theorem polyTimeReducible_of_inP {A B : Language Bool} (hA : InP A) (h0 : B ≠ 0) (h1 : B ≠ ⊤) :
    PolyTimeReducible A B := by
  obtain ⟨y, hy⟩ := (HPNP.ne_empty_iff B).mp h0
  obtain ⟨n, hn⟩ := (HPNP.ne_univ_iff B).mp h1
  exact polyTimeReducible_of_inP_of_mem_of_notMem hA hy hn

/-- Exactly the empty language reduces to the empty language. -/
theorem polyTimeReducible_empty_iff {A : Language Bool} : PolyTimeReducible A 0 ↔ A = 0 :=
  ⟨red_empty, fun h => by rw [h]; exact polyTimeReducible_refl _⟩

/-- Exactly the language of all bitstrings reduces to it. -/
theorem polyTimeReducible_univ_iff {A : Language Bool} : PolyTimeReducible A ⊤ ↔ A = ⊤ :=
  ⟨red_univ, fun h => by rw [h]; exact polyTimeReducible_refl _⟩

/-- To which languages a language of P reduces: to every language, except
that only the empty language reduces to the empty language and only the full
language to the full language. -/
theorem polyTimeReducible_iff_of_inP {A B : Language Bool} (hA : InP A) :
    PolyTimeReducible A B ↔ (B = 0 → A = 0) ∧ (B = ⊤ → A = ⊤) := by
  constructor
  · intro h
    exact ⟨fun e => red_empty (e ▸ h), fun e => red_univ (e ▸ h)⟩
  · rintro ⟨h0, h1⟩
    by_cases e0 : B = 0
    · rw [e0, h0 e0]
      exact polyTimeReducible_refl _
    · by_cases e1 : B = ⊤
      · rw [e1, h1 e1]
        exact polyTimeReducible_refl _
      · exact polyTimeReducible_of_inP hA e0 e1

/-- An NP-hard language is not empty. -/
theorem npHard_ne_empty {B : Language Bool} (h : NPHard B) : B ≠ 0 :=
  fun e => not_npHard_empty (e ▸ h)

/-- An NP-hard language is not the language of all bitstrings. -/
theorem npHard_ne_univ {B : Language Bool} (h : NPHard B) : B ≠ ⊤ :=
  fun e => not_npHard_univ (e ▸ h)

/-- A coNP-hard language is not empty. -/
theorem coNPHard_ne_empty {B : Language Bool} (h : CoNPHard B) : B ≠ 0 :=
  fun e => not_coNPHard_empty (e ▸ h)

/-- A coNP-hard language is not the language of all bitstrings. -/
theorem coNPHard_ne_univ {B : Language Bool} (h : CoNPHard B) : B ≠ ⊤ :=
  fun e => not_coNPHard_univ (e ▸ h)

/-! ### NP-hardness under the hypothesis P = NP -/

/-- If P = NP, a language is NP-hard exactly when it is neither empty nor
the language of all bitstrings. The language need not be in NP, nor
decidable. The direction from left to right does not use the hypothesis. -/
theorem npHard_iff_nontrivial_of_pEqNP (h : PEqNP) (B : Language Bool) :
    NPHard B ↔ B ≠ 0 ∧ B ≠ ⊤ :=
  ⟨fun hB => ⟨npHard_ne_empty hB, npHard_ne_univ hB⟩,
   fun hB A hA => polyTimeReducible_of_inP (h A hA) hB.1 hB.2⟩

/-- If P = NP, the NP-complete languages are exactly the languages of P other
than the empty language and the language of all bitstrings. -/
theorem npComplete_iff_of_pEqNP (h : PEqNP) (B : Language Bool) :
    NPComplete B ↔ InP B ∧ B ≠ 0 ∧ B ≠ ⊤ :=
  ⟨fun hB => ⟨h B hB.1, npHard_ne_empty hB.2, npHard_ne_univ hB.2⟩,
   fun hB => ⟨inP_imp_inNP B hB.1, (npHard_iff_nontrivial_of_pEqNP h B).mpr hB.2⟩⟩

/-- The same with `InNP` in place of `InP`. -/
theorem npComplete_iff_inNP_of_pEqNP (h : PEqNP) (B : Language Bool) :
    NPComplete B ↔ InNP B ∧ B ≠ 0 ∧ B ≠ ⊤ :=
  and_congr_right fun _ => npHard_iff_nontrivial_of_pEqNP h B

/-! ### Equivalent forms of P = NP and of P ≠ NP -/

/-- If an NP-hard language is in P then P = NP. -/
theorem pEqNP_of_npHard_inP {B : Language Bool} (hB : NPHard B) (hP : InP B) : PEqNP :=
  fun A hA => inP_of_reducible (hB A hA) hP

/-- For a language of P that is neither empty nor full, NP-hardness is
equivalent to P = NP. -/
theorem pEqNP_iff_npHard_of_inP {B : Language Bool} (hB : InP B) (h0 : B ≠ 0) (h1 : B ≠ ⊤) :
    PEqNP ↔ NPHard B :=
  ⟨fun h => (npHard_iff_nontrivial_of_pEqNP h B).mpr ⟨h0, h1⟩, fun h => pEqNP_of_npHard_inP h hB⟩

/-- For a language of P that is neither empty nor full, NP-completeness is
equivalent to P = NP. -/
theorem pEqNP_iff_npComplete_of_inP {B : Language Bool} (hB : InP B) (h0 : B ≠ 0)
    (h1 : B ≠ ⊤) : PEqNP ↔ NPComplete B :=
  ⟨fun h => (npComplete_iff_of_pEqNP h B).mpr ⟨hB, h0, h1⟩,
   fun h => pEqNP_of_npComplete_inP h hB⟩

/-- P = NP exactly when the first-bit language is NP-hard. -/
theorem pEqNP_iff_npHard_firstBitLanguage : PEqNP ↔ NPHard firstBitLanguage :=
  pEqNP_iff_npHard_of_inP inP_firstBit firstBit_ne_empty firstBit_ne_univ

/-- P = NP exactly when the first-bit language is NP-complete. -/
theorem pEqNP_iff_npComplete_firstBitLanguage : PEqNP ↔ NPComplete firstBitLanguage :=
  pEqNP_iff_npComplete_of_inP inP_firstBit firstBit_ne_empty firstBit_ne_univ

/-- P = NP exactly when every language other than the empty and the full one
is NP-hard. -/
theorem pEqNP_iff_forall_nontrivial_npHard :
    PEqNP ↔ ∀ B : Language Bool, B ≠ 0 → B ≠ ⊤ → NPHard B :=
  ⟨fun h B h0 h1 => (npHard_iff_nontrivial_of_pEqNP h B).mpr ⟨h0, h1⟩,
   fun h => pEqNP_iff_npHard_firstBitLanguage.mpr (h _ firstBit_ne_empty firstBit_ne_univ)⟩

/-- P = NP exactly when some language of P is NP-hard. -/
theorem pEqNP_iff_exists_inP_npHard : PEqNP ↔ ∃ B : Language Bool, InP B ∧ NPHard B := by
  constructor
  · intro h
    exact ⟨firstBitLanguage, inP_firstBit, pEqNP_iff_npHard_firstBitLanguage.mp h⟩
  · rintro ⟨B, hP, hH⟩
    exact pEqNP_of_npHard_inP hH hP

/-- A proof that some language other than the empty and the full one is not
NP-hard would prove P ≠ NP. -/
theorem pNeNP_of_nontrivial_not_npHard {B : Language Bool} (h0 : B ≠ 0) (h1 : B ≠ ⊤)
    (hB : ¬ NPHard B) : PNeNP :=
  pNeNP_iff_not_pEqNP.mpr fun h => hB ((npHard_iff_nontrivial_of_pEqNP h B).mpr ⟨h0, h1⟩)

/-- P ≠ NP exactly when some language of P, neither empty nor full, is not
NP-hard. From right to left membership in P is not used
(`pNeNP_of_nontrivial_not_npHard`). -/
theorem pNeNP_iff_exists_nontrivial_inP_not_npHard :
    PNeNP ↔ ∃ B : Language Bool, InP B ∧ B ≠ 0 ∧ B ≠ ⊤ ∧ ¬ NPHard B := by
  constructor
  · intro h
    exact ⟨firstBitLanguage, inP_firstBit, firstBit_ne_empty, firstBit_ne_univ,
      fun hH => pNeNP_iff_not_pEqNP.mp h (pEqNP_iff_npHard_firstBitLanguage.mpr hH)⟩
  · rintro ⟨B, -, h0, h1, hB⟩
    exact pNeNP_of_nontrivial_not_npHard h0 h1 hB

/-- P ≠ NP exactly when some language, neither empty nor full, is not
NP-hard. -/
theorem pNeNP_iff_exists_nontrivial_not_npHard :
    PNeNP ↔ ∃ B : Language Bool, B ≠ 0 ∧ B ≠ ⊤ ∧ ¬ NPHard B := by
  constructor
  · intro h
    obtain ⟨B, -, hB⟩ := pNeNP_iff_exists_nontrivial_inP_not_npHard.mp h
    exact ⟨B, hB⟩
  · rintro ⟨B, h0, h1, hB⟩
    exact pNeNP_of_nontrivial_not_npHard h0 h1 hB

/-- P ≠ NP exactly when no language of P is NP-hard. -/
theorem pNeNP_iff_forall_inP_not_npHard : PNeNP ↔ ∀ B : Language Bool, InP B → ¬ NPHard B :=
  ⟨fun h _ hP hH => pNeNP_iff_not_pEqNP.mp h (pEqNP_of_npHard_inP hH hP),
   fun h => pNeNP_iff_not_pEqNP.mpr fun hE =>
     h _ inP_firstBit (pEqNP_iff_npHard_firstBitLanguage.mp hE)⟩

/-! ### The mirror images for coNP -/

/-- If a coNP-hard language is in P then P = NP. -/
theorem pEqNP_of_coNPHard_inP {B : Language Bool} (hB : CoNPHard B) (hP : InP B) : PEqNP :=
  pEqNP_of_npHard_inP ((coNPHard_iff_npHard_complement B).mp hB) (inP_complement B hP)

/-- If P = NP, a language is coNP-hard exactly when it is neither empty nor
the language of all bitstrings. -/
theorem coNPHard_iff_nontrivial_of_pEqNP (h : PEqNP) (B : Language Bool) :
    CoNPHard B ↔ B ≠ 0 ∧ B ≠ ⊤ :=
  ⟨fun hB => ⟨coNPHard_ne_empty hB, coNPHard_ne_univ hB⟩,
   fun hB A hA => polyTimeReducible_of_inP ((inCoNP_iff_inP_of_pEqNP h A).mp hA) hB.1 hB.2⟩

/-- If P = NP, NP-hardness and coNP-hardness are the same property. -/
theorem npHard_iff_coNPHard_of_pEqNP (h : PEqNP) (B : Language Bool) : NPHard B ↔ CoNPHard B :=
  (npHard_iff_nontrivial_of_pEqNP h B).trans (coNPHard_iff_nontrivial_of_pEqNP h B).symm

/-- If P = NP, the coNP-complete languages are exactly the languages of P
other than the empty language and the language of all bitstrings. -/
theorem coNPComplete_iff_of_pEqNP (h : PEqNP) (B : Language Bool) :
    CoNPComplete B ↔ InP B ∧ B ≠ 0 ∧ B ≠ ⊤ :=
  ⟨fun hB => ⟨(inCoNP_iff_inP_of_pEqNP h B).mp hB.1, coNPHard_ne_empty hB.2,
      coNPHard_ne_univ hB.2⟩,
   fun hB => ⟨inCoNP_of_inP hB.1, (coNPHard_iff_nontrivial_of_pEqNP h B).mpr hB.2⟩⟩

/-- For a language of P that is neither empty nor full, coNP-hardness is
equivalent to P = NP. -/
theorem pEqNP_iff_coNPHard_of_inP {B : Language Bool} (hB : InP B) (h0 : B ≠ 0) (h1 : B ≠ ⊤) :
    PEqNP ↔ CoNPHard B :=
  ⟨fun h => (coNPHard_iff_nontrivial_of_pEqNP h B).mpr ⟨h0, h1⟩,
   fun h => pEqNP_of_coNPHard_inP h hB⟩

/-- P = NP exactly when the first-bit language is coNP-hard. -/
theorem pEqNP_iff_coNPHard_firstBitLanguage : PEqNP ↔ CoNPHard firstBitLanguage :=
  pEqNP_iff_coNPHard_of_inP inP_firstBit firstBit_ne_empty firstBit_ne_univ

/-- A proof that some language other than the empty and the full one is not
coNP-hard would prove P ≠ NP. -/
theorem pNeNP_of_nontrivial_not_coNPHard {B : Language Bool} (h0 : B ≠ 0) (h1 : B ≠ ⊤)
    (hB : ¬ CoNPHard B) : PNeNP :=
  pNeNP_iff_not_pEqNP.mpr fun h => hB ((coNPHard_iff_nontrivial_of_pEqNP h B).mpr ⟨h0, h1⟩)

/-- P ≠ NP exactly when some language of P, neither empty nor full, is not
coNP-hard. -/
theorem pNeNP_iff_exists_nontrivial_inP_not_coNPHard :
    PNeNP ↔ ∃ B : Language Bool, InP B ∧ B ≠ 0 ∧ B ≠ ⊤ ∧ ¬ CoNPHard B := by
  constructor
  · intro h
    exact ⟨firstBitLanguage, inP_firstBit, firstBit_ne_empty, firstBit_ne_univ,
      fun hH => pNeNP_iff_not_pEqNP.mp h (pEqNP_iff_coNPHard_firstBitLanguage.mpr hH)⟩
  · rintro ⟨B, -, h0, h1, hB⟩
    exact pNeNP_of_nontrivial_not_coNPHard h0 h1 hB

#print axioms HPNP.ne_empty_iff
#print axioms HPNP.ne_univ_iff
#print axioms HPNP.pick_trRun
#print axioms HPNP.pick_trRun_encodeBool
#print axioms HPNP.pickRed_computable
#print axioms HPNP.pickRed_of_mem
#print axioms HPNP.pickRed_of_notMem
#print axioms HPNP.pickRed_mem
#print axioms HPNP.two_valued_reduction
#print axioms polyTimeReducible_of_inP_of_mem_of_notMem
#print axioms polyTimeReducible_of_inP
#print axioms polyTimeReducible_empty_iff
#print axioms polyTimeReducible_univ_iff
#print axioms polyTimeReducible_iff_of_inP
#print axioms npHard_ne_empty
#print axioms npHard_ne_univ
#print axioms coNPHard_ne_empty
#print axioms coNPHard_ne_univ
#print axioms npHard_iff_nontrivial_of_pEqNP
#print axioms npComplete_iff_of_pEqNP
#print axioms npComplete_iff_inNP_of_pEqNP
#print axioms pEqNP_of_npHard_inP
#print axioms pEqNP_iff_npHard_of_inP
#print axioms pEqNP_iff_npComplete_of_inP
#print axioms pEqNP_iff_npHard_firstBitLanguage
#print axioms pEqNP_iff_npComplete_firstBitLanguage
#print axioms pEqNP_iff_forall_nontrivial_npHard
#print axioms pEqNP_iff_exists_inP_npHard
#print axioms pNeNP_of_nontrivial_not_npHard
#print axioms pNeNP_iff_exists_nontrivial_inP_not_npHard
#print axioms pNeNP_iff_exists_nontrivial_not_npHard
#print axioms pNeNP_iff_forall_inP_not_npHard
#print axioms pEqNP_of_coNPHard_inP
#print axioms coNPHard_iff_nontrivial_of_pEqNP
#print axioms npHard_iff_coNPHard_of_pEqNP
#print axioms coNPComplete_iff_of_pEqNP
#print axioms pEqNP_iff_coNPHard_of_inP
#print axioms pEqNP_iff_coNPHard_firstBitLanguage
#print axioms pNeNP_of_nontrivial_not_coNPHard
#print axioms pNeNP_iff_exists_nontrivial_inP_not_coNPHard

end PvsNpCertificates
