module

public import PvsNpCertificates.DominatingSet
import Mathlib.Tactic

/-!
NP-completeness of HITTING SET, for the classes of `Statement.lean`:

    theorem cnfSat_reducible_hittingSet : PolyTimeReducible CnfSat HittingSet
    theorem inNP_hittingSet : InNP HittingSet
    theorem npHard_hittingSet : NPHard HittingSet
    theorem hittingSet_npComplete : NPComplete HittingSet
    theorem pEqNP_iff_inP_hittingSet : PEqNP ↔ InP HittingSet

All five are proved unconditionally in this file, on top of
`cnfSat_npComplete` (`CnfSat.lean`). Every stage is complete: the semantics
and the soundness of the code format, the combinatorial correctness of the
reduction, the reduction as a polynomial-time machine, and membership in NP
by a verifier. Nothing is conditional and nothing is left unproved. This is
classical material (Karp 1972). Nothing here bears on whether P = NP.

Three further statements, `threeSat_reducible_hittingSet`,
`vertexCover_reducible_hittingSet` and `hittingSet_reducible_vertexCover`,
are corollaries of NP-hardness and membership in NP: their reductions pass
through the generic chain of `Universal.lean` and `CircuitSat.lean`. They are
generic, not the textbook gadget reductions. In particular the textbook
reduction from Vertex Cover (an edge becomes a two-element set) is not
formalized as a machine; only the underlying statement about the two
predicates is proved (`HSet.hasCover_iff_hasHit`).

SET COVER is not formalized as a language. Only the duality between hitting
sets and set covers is proved, as a statement about finite families
(`HSet.hasHit_iff_hasSetCover_dual`); see the end of this text.

## The language

Semantic objects (`namespace HSet`). A family of finite sets of natural
numbers is a list of lists, `F : List (List ℕ)`; order and repetitions inside
a list and in the family have no effect on the predicates.

    def Hits (F : List (List ℕ)) (H : Finset ℕ) : Prop := ∀ S ∈ F, ∃ e ∈ S, e ∈ H
    def HasHit (F : List (List ℕ)) (k : ℕ) : Prop := ∃ H : Finset ℕ, H.card ≤ k ∧ Hits F H

An instance is a family and a budget `k`. There is no universe in an
instance: a hitting set is any finite set of natural numbers. This loses
nothing, since a hitting set may be taken inside the union of the family
(`HSet.hasHit_iff_union`), and for any universe `{0, …, n - 1}` containing
the sets of the family it may be taken inside the universe
(`HSet.hasHit_iff_universe`). In terms of `Finset` the predicate says that
some set with at most `k` elements meets every set of the family
(`HSet.hasHit_iff_finset`).

The code format. The budget comes first, in unary, then `false`, then the
family in the code format of formulas of `CnfSat.lean`, a set being written
as a clause and an element as a literal:

    def litEl (l : Lit) : ℕ := 2 * l.2 + (if l.1 then 0 else 1)
    def elLit (e : ℕ) : Lit := (decide (e % 2 = 0), e / 2)
    def encodeHS (F : List (List ℕ)) (k : ℕ) : List Bool :=
      List.replicate k true ++ false :: encodeCnf (F.map (List.map elLit))

So the element `e` is written as `true`, a parity bit (`true` when `e` is
even), `true ^ (e / 2)`, `false`; a set is the codes of its elements followed
by `false`; the family is the concatenation of the codes of its sets.
`litEl` and `elLit` are mutually inverse (`HSet.litEl_elLit`,
`HSet.elLit_litEl`), so every family has a code and the code is injective
(`HSet.encodeHS_injective`). The total decoder:

    def hsK : List Bool → ℕ          -- the length of the leading run of `true`
    def hsTl : List Bool → List Bool  -- what follows the first `false`
    def decodeHS (w : List Bool) : List (List ℕ) × ℕ :=
      ((decodeCnf (hsTl w)).map (List.map litEl), hsK w)

    def HittingSet : Language Bool :=
      {w | HSet.HasHit (HSet.decodeHS w).1 (HSet.decodeHS w).2}

Soundness with respect to the semantics: `decodeHS (encodeHS F k) = (F, k)`
(`HSet.decodeHS_encodeHS`), hence for every `F` and `k`,
`encodeHS F k ∈ HittingSet ↔ HasHit F k` (`HSet.encodeHS_mem_hittingSet`).

Conventions a reader must know.

* Elements are written with a parity bit and half of the number in unary.
  This is a non-standard way of writing a number, chosen so that the family
  part of a code is literally a formula code; it is a bijective code of the
  natural numbers and is within a factor two of unary. The budget is unary.
  Binary variants are not formalized.
* Membership of an ill-formed string is membership of the instance that the
  total decoder returns. A string without `false` has the empty family and is
  in the language (`HSet.replicate_mem_hittingSet`), in particular the empty
  string (`HSet.nil_mem_hittingSet`). After the first `false` the string is
  read by `CnfS.decodeCnf`: whatever follows the last complete set (the last
  `false` in token position) is dropped, so an unfinished last set, with its
  complete and incomplete elements, is ignored.
* The empty set may occur in a family; such an instance is a no-instance
  (`HSet.not_hasHit_of_nil_mem`). The empty family is a yes-instance for
  every budget (`HSet.hasHit_nil`), and with budget `0` it is the only one
  (`HSet.hasHit_zero`). A family of at most `k` non-empty sets is a
  yes-instance (`HSet.hasHit_of_length_le`).
* The third component of a classical instance, the universe, is absent (see
  above).

## Outline of the proof

1. The family of a formula (Part 2, no machines). For a formula `f` and a
   bound `L` on its variable indices the family consists of the pair
   `{2 x, 2 x + 1}` for every variable `x < L` and, for every clause, the set
   of the elements `litEl l` of its literals `l` (`2 x` for the literal `x`,
   `2 x + 1` for its negation). The budget is `L`. `HSet.hit_correct`: this
   family has a hitting set with at most `L` elements exactly when `f` is
   satisfiable. Hypotheses: every variable of `f` is below `L`, and the list
   of pairs contains exactly the pairs of the variables below `L`, in any
   order (`HSet.hit_correct_pairSets` is the statement for the list
   `HSet.pairSets L`). The pairs are disjoint, so a hitting set within the
   budget has exactly one element in each pair, which is an assignment.
   Clauses of any width are allowed; an empty clause gives an empty set and a
   no-instance.
2. The reduction (Part 3). The family part of an instance code is a formula
   code, and the set of a clause is the clause itself read as a set. So the
   output for a formula code `w` is (`HSet.hsRed_spec`, for every bitstring)

       true ^ (2 |w|), false, the code of the pair clauses `x ∨ ¬ x` for
       `x < 2 |w|`, `w` itself.

   The bound is `L = 2 |w|` rather than `|w|` only because of the way the
   machine is assembled: `w` is padded with `|w|` marks and the result with
   `2 |w|` further marks (`Universal.padPoly` twice); a two-state transducer
   writes a unit of the budget for each outer mark, two pair clauses for each
   inner mark, and copies `w`; the counter machine of `CnfSat.lean`
   (`CnfS.absF`, `CnfS.absComputable`) writes the unary indices of the pair
   clauses. No new machine is written. `HSet.hsRed_decode` decodes the
   output: the pairs followed by the sets of the clauses of `decodeCnf w`,
   and the budget `2 |w|`. An unfinished last clause of `w` is dropped by
   `decodeCnf` on both sides, so there is no junk to account for.
   `HSet.hsRed_mem`: `w ∈ CnfSat ↔ hsRed w ∈ HittingSet` for every bitstring.
3. Membership in NP (Part 4). No new machine is written either. A
   certificate `c` marks the element `e` at position `e`. The verifier
   `HSet.hsV` is the conjunction (`bothComputableInPolyTime`) of two tests.
   (a) Every set contains a marked element: the transducer `HSet.hgδ`
   rewrites the family as a formula in which the element `e` is the positive
   literal of the variable `e` (`HSet.hsG_decode`, for every bitstring), and
   its value on `c` is computed through `CnfS.ccRed` and `CSat.evalCode`
   (`CnfS.cc_eval`). (b) At most `k` positions are marked: a transducer
   writes the units of the budget and the marks, and the zip machine
   `LTSRone.zipComputable` compares them, as in `IndependentSet.lean`.
   `HSet.hv_correct`: `x ∈ HittingSet` exactly when some certificate of
   length at most `2 |x|` is accepted. The bound is honest because every
   element of the decoded family is below `2 |x|` (`HSet.decodeHS_lt`).
4. Assembly (Part 5): soundness of the code format, the comparisons of the
   semantics above, sanity checks (`HSet.chain_mem_hittingSet`,
   `HSet.disjoint_notMem_hittingSet`, `HSet.emptySet_notMem_hittingSet`,
   `HSet.hittingSet_ne_zero`, `HSet.hittingSet_ne_top`) and the theorems.

## Vertex Cover and Set Cover: what is and is not proved

* `HSet.hasCover_iff_hasHit`: `VCov.HasCover n E k` holds exactly when the
  family of the two-element sets `{u, v}` of the edges `(u, v)` of `E` with
  both endpoints below `n` has a hitting set with at most `k` elements. This
  is mathematics only. It is not turned into a reduction: in the code of a
  graph the edge list precedes `n`, so a transducer cannot discard the
  out-of-range edges, which Vertex Cover ignores.
* `HSet.hasHit_iff_hasSetCover_dual`: for a family `F` whose elements are
  below `N`, `HasHit F k` holds exactly when the positions `0, …, |F| - 1` of
  its sets can be covered by at most `k` sets of the dual family
  `HSet.dualFam F N` (whose `e`-th set lists the positions of the sets of `F`
  containing `e`); `HSet.HasSetCover G n k` says that at most `k` positions
  of the list `G` are chosen whose sets cover `{0, …, n - 1}`. This is
  mathematics only. No language `SetCover` is defined, no code format for it
  is fixed, and neither its NP-hardness nor its membership in NP is proved:
  computing the dual family is a transposition of the incidence relation,
  which needs a grouping stage (as `Clq.roundF` in `Clique.lean`) that has
  not been written.

## Rejected alternatives

* A reduction from Vertex Cover (see above: it needs a comparison with `n`).
* A code with an explicit universe size: it adds a range test to the
  verifier and a third component to the decoder, and changes nothing
  (`HSet.hasHit_iff_universe`).
* Elements in plain unary with the sign bit of the formula code ignored or
  required to be `true`: then the code is not injective or not total, and the
  reduction needs a transducer doubling the unary runs in addition to the one
  of the verifier.
* The budget after the family: the formula decoder reads to the end of the
  string, so a new decoder would be needed.
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. Hitting sets, the language and the definitions of the machines -/

section

open Turing Computability

namespace HSet

open CnfS

/-- `H` hits the family `F`: every set of `F` contains a member of `H`. -/
def Hits (F : List (List ℕ)) (H : Finset ℕ) : Prop := ∀ S ∈ F, ∃ e ∈ S, e ∈ H

/-- The family `F` has a hitting set with at most `k` elements. -/
def HasHit (F : List (List ℕ)) (k : ℕ) : Prop := ∃ H : Finset ℕ, H.card ≤ k ∧ Hits F H

/-! ### The code format -/

/-- The element named by a signed unary number: `2 x` for the sign `true`,
`2 x + 1` for the sign `false`. -/
def litEl (l : Lit) : ℕ := 2 * l.2 + (if l.1 then 0 else 1)

/-- The signed unary number naming an element: the inverse of `litEl`. -/
def elLit (e : ℕ) : Lit := (decide (e % 2 = 0), e / 2)

/-- The code of an instance: the budget `k` in unary, `false`, and the family
written as a formula code, the element `e` being the literal `elLit e`. -/
def encodeHS (F : List (List ℕ)) (k : ℕ) : List Bool :=
  List.replicate k true ++ false :: encodeCnf (F.map (List.map elLit))

/-- The budget of a string: the length of its leading run of `true`. -/
def hsK : List Bool → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: w => hsK w + 1

/-- The family part of a string: what follows the first `false`. -/
def hsTl : List Bool → List Bool
  | [] => []
  | false :: w => w
  | true :: w => hsTl w

/-- The total decoder. -/
def decodeHS (w : List Bool) : List (List ℕ) × ℕ :=
  ((decodeCnf (hsTl w)).map (List.map litEl), hsK w)

end HSet

/-- HITTING SET: the bitstrings whose decoded family has a hitting set within
the decoded budget. -/
def HittingSet : Language Bool :=
  {w | HSet.HasHit (HSet.decodeHS w).1 (HSet.decodeHS w).2}

namespace HSet

open CnfS

/-! ### The family of a formula -/

/-- The sets of the clauses of a formula. -/
def clSets (f : Cnf) : List (List ℕ) := f.map (List.map litEl)

/-- The pair sets `{2 x, 2 x + 1}` for `x < L`. -/
def pairSets (L : ℕ) : List (List ℕ) := (List.range L).map fun x => [2 * x, 2 * x + 1]

/-- The clause `x ∨ ¬ x`, whose set is the pair `{2 x, 2 x + 1}`. -/
def pairCl (x : ℕ) : Clause := [(true, x), (false, x)]

/-- The pair clauses of the variables `c, …, c + 2 n - 1`. -/
def hsPairs : ℕ → ℕ → Cnf
  | _, 0 => []
  | c, n + 1 => pairCl c :: pairCl (c + 1) :: hsPairs (c + 2) n

/-! ### The transducer of the reduction -/

/-- Instructions writing the pair clause of the variable in the counter. -/
def hsPair : List AbsI :=
  [.lit true, .lit true, .emitC, .lit false, .lit true, .lit false, .emitC, .lit false,
   .lit false, .tick]

/-- The separator after the budget, if it has not been written yet. -/
def hsSepI (s : Bool) : List AbsI := if s then [] else [.lit false]

/-- The transition function. The state records whether the separator after
the budget has been written. An outer padding mark is a unit of the budget,
an inner padding mark gives two pair clauses, a bit of the input is copied. -/
def hsδ : Bool → Option (Option Bool) → Bool × List AbsI
  | s, none => (s, [.lit true])
  | s, some none => (true, hsSepI s ++ (hsPair ++ hsPair))
  | s, some (some b) => (true, hsSepI s ++ [.lit b])

/-- The end-of-input output. -/
def hsFin (s : Bool) : List AbsI := hsSepI s

/-- The reduction from formula codes to instance codes. -/
def hsRed (w : List Bool) : List Bool :=
  absF (Universal.trRun hsδ hsFin false (List.replicate (2 * w.length) none ++
    (List.replicate w.length none ++ w.map some).map some)) 0 0

/-! ### The verifier -/

/-- The transducer writing the formula of the first test: every element `e`
becomes the positive literal of the variable `e`. States: `none` inside the
budget, `some none` expecting a token, `some (some false)` expecting a sign,
`some (some true)` inside a unary index. -/
def hgδ : Option (Option Bool) → Bool → Option (Option Bool) × List Bool
  | none, true => (none, [])
  | none, false => (some none, [])
  | some none, false => (some none, [false])
  | some none, true => (some (some false), [true, true])
  | some (some false), s => (some (some true), if s then [] else [true])
  | some (some true), true => (some (some true), [true, true])
  | some (some true), false => (some none, [false])

/-- The formula of the first test. -/
def hsG (x : List Bool) : List Bool := Universal.trRun hgδ (fun _ => []) none x

/-- The first test: every set contains a marked element. -/
def hsV1 (p : List Bool × List Bool) : Bool := CSat.evalCode (ccRed (hsG p.1)) p.2

/-- The transducer of the second test: `true` for every unit of the budget,
`false` for every mark. The state records whether the budget is being read. -/
def hbδ : Bool → Bool ⊕ Bool → Bool × List Bool
  | true, .inl true => (true, [true])
  | true, .inl false => (false, [])
  | false, .inl _ => (false, [])
  | s, .inr b => (s, if b then [false] else [])

/-- The second test, as computed: `true` when there are more marks than the
budget allows. -/
def hsVB (p : List Bool × List Bool) : Bool :=
  (LTSRone.zipFun id (Universal.trRun hbδ (fun _ => []) true (encodePair p))).any
    fun q => q.1.isNone

/-- The verifier. -/
def hsV (p : List Bool × List Bool) : Bool :=
  (fun a b : Bool => a && !b) (hsV1 p) (hsVB p)

end HSet

end

/-! ## Part 2. The family of a formula (no machines) -/

section

open Turing Computability

namespace HSet

open CnfS

theorem litEl_elLit (e : ℕ) : litEl (elLit e) = e := by
  unfold litEl elLit
  by_cases h : e % 2 = 0
  · simp [h]; omega
  · simp [h]; omega

theorem elLit_litEl (l : Lit) : elLit (litEl l) = l := by
  obtain ⟨s, x⟩ := l
  cases s
  · simp [litEl, elLit]; omega
  · simp [litEl, elLit]

theorem hit_of_sat (L : ℕ) (f : Cnf) (P : List (List ℕ)) (σ : ℕ → Bool)
    (hP : ∀ S ∈ P, ∃ x < L, S = [2 * x, 2 * x + 1])
    (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L) (hσ : cnfEval σ f = true) :
    HasHit (P ++ clSets f) L := by
  refine ⟨(Finset.range L).image fun x => litEl (σ x, x),
    le_trans Finset.card_image_le (by simp), fun S hS => ?_⟩
  rcases List.mem_append.1 hS with hS | hS
  · obtain ⟨x, hx, rfl⟩ := hP S hS
    cases hσx : σ x
    · exact ⟨2 * x + 1, by simp,
        Finset.mem_image.2 ⟨x, Finset.mem_range.2 hx, by simp [litEl, hσx]⟩⟩
    · exact ⟨2 * x, by simp,
        Finset.mem_image.2 ⟨x, Finset.mem_range.2 hx, by simp [litEl, hσx]⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hS
    obtain ⟨l, hl, hl'⟩ := List.any_eq_true.1 (List.all_eq_true.1 hσ c hc)
    have e : σ l.2 = l.1 := by simpa [litEval] using hl'
    refine ⟨litEl l, List.mem_map_of_mem hl,
      Finset.mem_image.2 ⟨l.2, Finset.mem_range.2 (hv c hc l hl), ?_⟩⟩
    show litEl (σ l.2, l.2) = litEl l
    rw [e]

theorem sat_of_hit (L : ℕ) (f : Cnf) (P : List (List ℕ))
    (hP : ∀ x < L, [2 * x, 2 * x + 1] ∈ P) (h : HasHit (P ++ clSets f) L) :
    Satisfiable f := by
  obtain ⟨H, hk, hH⟩ := h
  have hsub : Finset.range L ⊆ H.image (· / 2) := by
    intro x hx
    obtain ⟨e, he, heH⟩ := hH _ (List.mem_append_left _ (hP x (Finset.mem_range.1 hx)))
    refine Finset.mem_image.2 ⟨e, heH, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> omega
  have hcard : (H.image (· / 2)).card = H.card := by
    refine le_antisymm Finset.card_image_le ?_
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  have hinj : Set.InjOn (· / 2) (H : Set ℕ) := Finset.card_image_iff.1 hcard
  refine ⟨fun x => decide (2 * x ∈ H), List.all_eq_true.2 fun c hc => List.any_eq_true.2 ?_⟩
  obtain ⟨e, he, heH⟩ := hH (c.map litEl) (List.mem_append_right _ (List.mem_map_of_mem hc))
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
  refine ⟨l, hl, ?_⟩
  obtain ⟨s, x⟩ := l
  cases s
  · have hn : 2 * x ∉ H := fun h2 => by
      have h3 : litEl (false, x) = 2 * x + 1 := by simp [litEl]
      rw [h3] at heH
      have h4 : 2 * x = 2 * x + 1 := hinj h2 heH (by show 2 * x / 2 = (2 * x + 1) / 2; omega)
      omega
    simp [litEval, hn]
  · simpa [litEval, litEl] using heH

/-- The family of a formula: for a formula `f` whose variables are below `L`,
the pair sets `{2 x, 2 x + 1}` for `x < L` together with the sets of the
clauses have a hitting set with at most `L` elements exactly when `f` is
satisfiable. The pair sets may be listed in any order and with repetitions. -/
theorem hit_correct (L : ℕ) (f : Cnf) (P : List (List ℕ))
    (hP : ∀ S ∈ P, ∃ x < L, S = [2 * x, 2 * x + 1])
    (hP' : ∀ x < L, [2 * x, 2 * x + 1] ∈ P)
    (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L) :
    HasHit (P ++ clSets f) L ↔ Satisfiable f :=
  ⟨sat_of_hit L f P hP', fun ⟨σ, hσ⟩ => hit_of_sat L f P σ hP hv hσ⟩

/-- `hit_correct` for the pair sets in their natural order. -/
theorem hit_correct_pairSets (L : ℕ) (f : Cnf) (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L) :
    HasHit (pairSets L ++ clSets f) L ↔ Satisfiable f := by
  refine hit_correct L f _ (fun S hS => ?_) (fun x hx => ?_) hv
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hS
    exact ⟨x, List.mem_range.1 hx, rfl⟩
  · exact List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩

theorem hs_pairs_mem (S : List ℕ) : ∀ (n c : ℕ),
    S ∈ clSets (hsPairs c n) ↔ ∃ x, c ≤ x ∧ x < c + 2 * n ∧ S = [2 * x, 2 * x + 1] := by
  intro n
  induction n with
  | zero =>
    intro c
    simp [hsPairs, clSets]
    intro x h1 h2
    omega
  | succ n ih =>
    intro c
    have e : clSets (hsPairs c (n + 1)) =
        [2 * c, 2 * c + 1] :: [2 * (c + 1), 2 * (c + 1) + 1] :: clSets (hsPairs (c + 2) n) := by
      simp [hsPairs, clSets, pairCl, litEl]
    rw [e, List.mem_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨x, h1, h2, rfl⟩)
      · exact ⟨c, by omega, by omega, rfl⟩
      · exact ⟨c + 1, by omega, by omega, rfl⟩
      · exact ⟨x, by omega, by omega, rfl⟩
    · rintro ⟨x, h1, h2, rfl⟩
      by_cases h3 : x = c
      · exact Or.inl (by rw [h3])
      · by_cases h4 : x = c + 1
        · exact Or.inr (Or.inl (by rw [h4]))
        · exact Or.inr (Or.inr ⟨x, by omega, by omega, rfl⟩)

end HSet

end

/-! ## Part 3. The reduction writes the code of the family of a formula -/

section

open Turing Computability

namespace HSet

open CnfS

theorem hs_abs_pair (r : List AbsI) (c t : ℕ) :
    absF (hsPair ++ r) c t = encClause (pairCl c) ++ absF r (c + 1) t := by
  show true :: true :: (List.replicate c true ++ false :: true :: false ::
    (List.replicate c true ++ false :: false :: absF r (c + 1) t)) = _
  simp [encClause, encLit, pairCl]

theorem hs_abs_sep (s : Bool) (r : List AbsI) (c t : ℕ) :
    absF (hsSepI s ++ r) c t = (if s then [] else [false]) ++ absF r c t := by
  cases s <;> rfl

theorem hs_run_bits (w : List Bool) : ∀ (s : Bool) (c t : ℕ),
    absF (Universal.trRun hsδ hsFin s (w.map fun b => some (some b))) c t =
      (if s then [] else [false]) ++ w := by
  induction w with
  | nil => intro s c t; cases s <;> rfl
  | cons b w ih =>
    intro s c t
    show absF ((hsSepI s ++ [.lit b]) ++
      Universal.trRun hsδ hsFin true (w.map fun b => some (some b))) c t = _
    rw [List.append_assoc, hs_abs_sep]
    show _ ++ b :: absF (Universal.trRun hsδ hsFin true (w.map fun b => some (some b))) c t = _
    rw [ih true]
    rfl

theorem hs_run_inner (w : List Bool) : ∀ (n : ℕ) (s : Bool) (c t : ℕ),
    absF (Universal.trRun hsδ hsFin s (List.replicate n (some none) ++
      w.map fun b => some (some b))) c t =
      (if s then [] else [false]) ++ (encodeCnf (hsPairs c n) ++ w) := by
  intro n
  induction n with
  | zero =>
    intro s c t
    exact hs_run_bits w s c t
  | succ n ih =>
    intro s c t
    show absF ((hsSepI s ++ (hsPair ++ hsPair)) ++ Universal.trRun hsδ hsFin true
      (List.replicate n (some none) ++ w.map fun b => some (some b))) c t = _
    rw [List.append_assoc, hs_abs_sep, List.append_assoc, hs_abs_pair, hs_abs_pair, ih true]
    simp [hsPairs, encodeCnf]

theorem hs_run_outer (l : List (Option (Option Bool))) (c t : ℕ) : ∀ n : ℕ,
    absF (Universal.trRun hsδ hsFin false (List.replicate n none ++ l)) c t =
      List.replicate n true ++ absF (Universal.trRun hsδ hsFin false l) c t := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show true :: absF (Universal.trRun hsδ hsFin false (List.replicate n none ++ l)) c t = _
    rw [ih]
    rfl

/-- The output of the reduction, for every bitstring: the budget `2 |w|`, the
separator, the pair clauses of the variables below `2 |w|`, and `w` itself. -/
theorem hsRed_spec (w : List Bool) :
    hsRed w = List.replicate (2 * w.length) true ++
      false :: (encodeCnf (hsPairs 0 w.length) ++ w) := by
  have e : (List.replicate w.length none ++ w.map some).map some =
      List.replicate w.length (some (none : Option Bool)) ++ w.map fun b => some (some b) := by
    simp
  unfold hsRed
  rw [e, hs_run_outer, hs_run_inner]
  rfl

theorem hsRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits hsRed) := by
  obtain ⟨h0⟩ := Universal.padPoly Bool Polynomial.X
  obtain ⟨h0'⟩ := Universal.padPoly (Option Bool) Polynomial.X
  obtain ⟨h2⟩ := absComputable
  have h1 := Universal.transducerComputable
    (id : List (Option (Option Bool)) → List (Option (Option Bool))) hsδ hsFin false
  have h := compComputableInPolyTime
    (compComputableInPolyTime (compComputableInPolyTime h0 h0') h1) h2
  refine CSat.computable_congr h fun w => ?_
  simp [hsRed, two_mul]

/-! ### Decoding the output -/

theorem hs_K_replicate (k : ℕ) (v : List Bool) :
    hsK (List.replicate k true ++ false :: v) = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

theorem hs_Tl_replicate (k : ℕ) (v : List Bool) :
    hsTl (List.replicate k true ++ false :: v) = v := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem hs_decode_append (P : Cnf) (w : List Bool) :
    decodeCnf (encodeCnf P ++ w) = P ++ decodeCnf w := by
  unfold decodeCnf
  induction P with
  | nil => rfl
  | cons c P ih =>
    show grp [] (toks .tok ((encClause c ++ encodeCnf P) ++ w)) = _
    rw [List.append_assoc, toks_encClause, grp_lits, ih]
    rfl

/-- Decoding inverts encoding. -/
theorem decodeHS_encodeHS (F : List (List ℕ)) (k : ℕ) : decodeHS (encodeHS F k) = (F, k) := by
  unfold decodeHS encodeHS
  rw [hs_K_replicate, hs_Tl_replicate, decodeCnf_encodeCnf]
  simp [Function.comp_def, litEl_elLit]

theorem hsRed_decode (w : List Bool) :
    decodeHS (hsRed w) = (clSets (hsPairs 0 w.length) ++ clSets (decodeCnf w), 2 * w.length) := by
  rw [hsRed_spec]
  unfold decodeHS
  rw [hs_K_replicate, hs_Tl_replicate, hs_decode_append]
  simp [clSets]

/-- Correctness of the reduction, for every bitstring. -/
theorem hsRed_mem (w : List Bool) : w ∈ CnfSat ↔ hsRed w ∈ HittingSet := by
  show Satisfiable (decodeCnf w) ↔ HasHit (decodeHS (hsRed w)).1 (decodeHS (hsRed w)).2
  rw [hsRed_decode]
  refine (hit_correct (2 * w.length) (decodeCnf w) _ (fun S hS => ?_) (fun x hx => ?_)
    (fun c hc l hl => ?_)).symm
  · obtain ⟨x, -, h2, rfl⟩ := (hs_pairs_mem S _ _).1 hS
    exact ⟨x, by omega, rfl⟩
  · exact (hs_pairs_mem _ _ _).2 ⟨x, by omega, by omega, rfl⟩
  · have := decode_var_lt w c hc l hl
    omega

end HSet

end

/-! ## Part 4. The verifier -/

section

open Turing Computability

namespace HSet

open ISet CnfS Universal LTSRone

/-! ### The first test -/

/-- The tokeniser state of the output for a tokeniser state of the input. -/
def hgOm : Mode → Mode
  | .tok => .tok
  | .sign => .run true 0
  | .run s k => .run true (litEl (s, k))

/-- The state of the transducer for a tokeniser state of the input. -/
def hgSt : Mode → Option (Option Bool)
  | .tok => some none
  | .sign => some (some false)
  | .run _ _ => some (some true)

theorem hg_toks (w : List Bool) : ∀ m : Mode,
    toks (hgOm m) (trRun hgδ (fun _ => []) (hgSt m) w) =
      (toks m w).map (Option.map fun l => (true, litEl l)) := by
  induction w with
  | nil => intro m; cases m <;> rfl
  | cons a w ih =>
    intro m
    cases m with
    | tok =>
      cases a
      · exact congrArg (List.cons none) (ih .tok)
      · exact ih .sign
    | sign =>
      cases a
      · exact ih (.run false 0)
      · exact ih (.run true 0)
    | run s k =>
      cases a
      · exact congrArg (List.cons (some (true, litEl (s, k)))) (ih .tok)
      · have h := ih (.run s (k + 1))
        have e : litEl (s, k + 1) = litEl (s, k) + 1 + 1 := by simp [litEl]; omega
        simp only [hgOm, e] at h
        exact h

theorem hg_grp (p : Lit → Lit) (l : List Tok) : ∀ cur : Clause,
    grp (cur.map p) (l.map (Option.map p)) = (grp cur l).map (List.map p) := by
  induction l with
  | nil => intro cur; rfl
  | cons a l ih =>
    intro cur
    cases a with
    | none => exact congrArg (List.cons (cur.map p)) (ih [])
    | some x =>
      have h := ih (cur ++ [x])
      rw [List.map_append] at h
      exact h

theorem hg_pre (x : List Bool) :
    trRun hgδ (fun _ => []) none x = trRun hgδ (fun _ => []) (some none) (hsTl x) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases a
    · rfl
    · exact ih

/-- The formula of the first test, for every bitstring. -/
theorem hsG_decode (x : List Bool) :
    decodeCnf (hsG x) = (decodeCnf (hsTl x)).map (List.map fun l => (true, litEl l)) := by
  unfold hsG decodeCnf
  rw [hg_pre]
  have h := hg_toks (hsTl x) .tok
  have h2 := hg_grp (fun l => (true, litEl l)) (toks .tok (hsTl x)) []
  rw [← h2, ← h]
  rfl

theorem hsG_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits hsG) :=
  ⟨transducerComputable (id : List Bool → List Bool) hgδ (fun _ => []) none⟩

theorem hv_V1_iff (x c : List Bool) : hsV1 (x, c) = true ↔
    ∀ S ∈ (decodeHS x).1, ∃ e ∈ S, c.getD e false = true := by
  unfold hsV1 ccRed
  rw [cc_eval, hsG_decode]
  simp [cnfEval, clauseEval, litEval, decodeHS, -Prod.exists]

theorem hv_V1_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool hsV1) := by
  obtain ⟨h1⟩ := hsG_computable
  obtain ⟨h2⟩ := ccRed_computable
  obtain ⟨h3⟩ := CSat.evalComputable
  exact ⟨compComputableInPolyTime
    (pairMapComputableInPolyTime (compComputableInPolyTime h1 h2)) h3⟩

/-! ### The second test: at most `k` marks -/

theorem hb_cert (c : List Bool) (s : Bool) :
    trRun hbδ (fun _ => []) s (c.map Sum.inr) = c.flatMap fun b => if b then [false] else [] := by
  induction c generalizing s with
  | nil => rfl
  | cons b c ih =>
    show (hbδ s (.inr b)).2 ++ trRun hbδ (fun _ => []) (hbδ s (.inr b)).1 (c.map Sum.inr) = _
    cases s <;> exact congrArg (_ ++ ·) (ih _)

theorem hb_off (c x : List Bool) :
    trRun hbδ (fun _ => []) false (x.map Sum.inl ++ c.map Sum.inr) =
      c.flatMap fun b => if b then [false] else [] := by
  induction x with
  | nil => exact hb_cert c false
  | cons a x ih => exact ih

theorem hb_run (c x : List Bool) :
    trRun hbδ (fun _ => []) true (x.map Sum.inl ++ c.map Sum.inr) =
      List.replicate (hsK x) true ++ c.flatMap fun b => if b then [false] else [] := by
  induction x with
  | nil => exact hb_cert c true
  | cons a x ih =>
    cases a
    · exact hb_off c x
    · exact congrArg (List.cons true) ih

theorem hv_B_eq (x c : List Bool) : hsVB (x, c) = decide (hsK x < c.count true) := by
  show ((zipFun id (trRun hbδ (fun _ => []) true (x.map Sum.inl ++ c.map Sum.inr))).any
    fun q => q.1.isNone) = _
  rw [hb_run, DSet.dv_marks, zipFun, List.any_reverse, vf_zipB]
  simp [List.filter_append]

theorem hv_B_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool hsVB) :=
  ptComp (ptComp ⟨transducerComputable encodePair hbδ (fun _ => []) true⟩
    (zipComputable true id))
    ⟨anyComputableInPolyTime
      (id : List (Option Bool × Option Bool) → _) fun q => q.1.isNone⟩

/-! ### The verifier -/

theorem hv_V_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool hsV) := by
  obtain ⟨h1⟩ := hv_V1_computable
  obtain ⟨h2⟩ := hv_B_computable
  exact ⟨bothComputableInPolyTime (fun a b : Bool => a && !b) h1 h2⟩

theorem hv_V_iff (x c : List Bool) : hsV (x, c) = true ↔
    (∀ S ∈ (decodeHS x).1, ∃ e ∈ S, c.getD e false = true) ∧
      c.count true ≤ (decodeHS x).2 := by
  show (hsV1 (x, c) && !hsVB (x, c)) = true ↔ _
  rw [Bool.and_eq_true, hv_V1_iff, hv_B_eq]
  simp [decodeHS]

theorem hs_Tl_le (x : List Bool) : (hsTl x).length ≤ x.length := by
  induction x with
  | nil => exact Nat.le_refl 0
  | cons a x ih =>
    cases a
    · exact Nat.le_succ _
    · exact Nat.le_succ_of_le ih

/-- Every element of the decoded family is below twice the length of the
string. -/
theorem decodeHS_lt (x : List Bool) : ∀ S ∈ (decodeHS x).1, ∀ e ∈ S, e < 2 * x.length := by
  intro S hS e he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hS
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
  have h1 := decode_var_lt (hsTl x) c hc l hl
  have h2 := hs_Tl_le x
  have h3 : litEl l ≤ 2 * l.2 + 1 := by
    unfold litEl
    split <;> omega
  omega

/-- Correctness of the verifier, with certificates of length at most
`2 |x|`: the certificate marks the chosen elements. -/
theorem hv_correct (x : List Bool) :
    x ∈ HittingSet ↔ ∃ c : List Bool, c.length ≤ 2 * x.length ∧ hsV (x, c) = true := by
  show HasHit (decodeHS x).1 (decodeHS x).2 ↔ _
  have hlt := decodeHS_lt x
  have hV := fun c => hv_V_iff x c
  generalize (decodeHS x).1 = F at *
  generalize (decodeHS x).2 = k at *
  constructor
  · rintro ⟨H, hk, hH⟩
    have hget : ∀ j, ((List.range (2 * x.length)).map fun j => decide (j ∈ H)).getD j false
        = true ↔ j < 2 * x.length ∧ j ∈ H := by
      intro j
      by_cases hj : j < 2 * x.length
      · simp [List.getD_eq_getElem?_getD, hj]
      · simp [List.getD_eq_getElem?_getD, hj]
    refine ⟨(List.range (2 * x.length)).map fun j => decide (j ∈ H), by simp, ?_⟩
    rw [hV]
    refine ⟨fun S hS => ?_, ?_⟩
    · obtain ⟨e, he, heH⟩ := hH S hS
      exact ⟨e, he, (hget e).2 ⟨hlt S hS e he, heH⟩⟩
    · have h := vf_card ((List.range (2 * x.length)).map fun j => decide (j ∈ H)) (2 * x.length)
      rw [List.take_of_length_le (by simp)] at h
      rw [← h]
      refine le_trans (Finset.card_le_card fun j hj => ?_) hk
      exact ((hget j).1 (Finset.mem_filter.1 hj).2).2
  · rintro ⟨c, -, hc⟩
    rw [hV] at hc
    obtain ⟨h1, h2⟩ := hc
    refine ⟨(Finset.range c.length).filter fun v => c.getD v false = true, ?_, fun S hS => ?_⟩
    · have h := vf_card c c.length
      rw [List.take_length] at h
      rw [h]
      exact h2
    · obtain ⟨e, he, hce⟩ := h1 S hS
      refine ⟨e, he, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hce⟩⟩
      by_contra hl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hce
      simp at hce

end HSet

end

/-! ## Part 5. Soundness of the code format, sanity checks and the assembly -/

section

open Turing Computability

namespace HSet

open CnfS

/-! ### Soundness of the code format -/

/-- Soundness of the code format: the code of `(F, k)` is in the language
exactly when the family `F` has a hitting set with at most `k` elements. -/
theorem encodeHS_mem_hittingSet (F : List (List ℕ)) (k : ℕ) :
    encodeHS F k ∈ HittingSet ↔ HasHit F k := by
  show HasHit (decodeHS (encodeHS F k)).1 (decodeHS (encodeHS F k)).2 ↔ _
  rw [decodeHS_encodeHS]

/-- The code is injective. -/
theorem encodeHS_injective {F F' : List (List ℕ)} {k k' : ℕ}
    (h : encodeHS F k = encodeHS F' k') : F = F' ∧ k = k' := by
  have h' := congrArg decodeHS h
  rw [decodeHS_encodeHS, decodeHS_encodeHS] at h'
  exact Prod.ext_iff.1 h'

/-! ### The semantics is the standard one -/

/-- In terms of finite sets: some set with at most `k` elements meets every
set of the family. -/
theorem hasHit_iff_finset (F : List (List ℕ)) (k : ℕ) :
    HasHit F k ↔ ∃ H : Finset ℕ, H.card ≤ k ∧ ∀ S ∈ F, (S.toFinset ∩ H).Nonempty := by
  refine exists_congr fun H => and_congr_right fun _ => forall₂_congr fun S _ => ?_
  constructor
  · rintro ⟨e, he, heH⟩
    exact ⟨e, Finset.mem_inter.2 ⟨List.mem_toFinset.2 he, heH⟩⟩
  · rintro ⟨e, he⟩
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 he
    exact ⟨e, List.mem_toFinset.1 h1, h2⟩

/-- A hitting set may be taken inside the union of the family: this is why
no universe is part of an instance. -/
theorem hasHit_iff_union (F : List (List ℕ)) (k : ℕ) :
    HasHit F k ↔ ∃ H : Finset ℕ, H.card ≤ k ∧ Hits F H ∧ ∀ e ∈ H, ∃ S ∈ F, e ∈ S := by
  constructor
  · rintro ⟨H, hk, hH⟩
    refine ⟨H.filter fun e => e ∈ F.flatten, le_trans (Finset.card_filter_le _ _) hk,
      fun S hS => ?_, fun e he => ?_⟩
    · obtain ⟨e, he, heH⟩ := hH S hS
      exact ⟨e, he, Finset.mem_filter.2 ⟨heH, List.mem_flatten.2 ⟨S, hS, he⟩⟩⟩
    · exact List.mem_flatten.1 (Finset.mem_filter.1 he).2
  · rintro ⟨H, hk, hH, -⟩
    exact ⟨H, hk, hH⟩

/-- With an explicit universe `{0, …, n - 1}` containing every set of the
family, the hitting set may be required to lie in the universe. -/
theorem hasHit_iff_universe (F : List (List ℕ)) (n k : ℕ) (hn : ∀ S ∈ F, ∀ e ∈ S, e < n) :
    HasHit F k ↔ ∃ H : Finset ℕ, (∀ e ∈ H, e < n) ∧ H.card ≤ k ∧ Hits F H := by
  constructor
  · intro h
    obtain ⟨H, hk, hH, hU⟩ := (hasHit_iff_union F k).1 h
    refine ⟨H, fun e he => ?_, hk, hH⟩
    obtain ⟨S, hS, heS⟩ := hU e he
    exact hn S hS e heS
  · rintro ⟨H, -, hk, hH⟩
    exact ⟨H, hk, hH⟩

/-- Vertex Cover is the special case of Hitting Set in which the sets are the
edges with both endpoints in range. This is a statement about the two
predicates only; no machine computes this map here, because the edge list
precedes the number of vertices in the code of a graph. -/
theorem hasCover_iff_hasHit (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    VCov.HasCover n E k ↔
      HasHit ((E.filter fun e => decide (e.1 < n ∧ e.2 < n)).map fun e => [e.1, e.2]) k := by
  constructor
  · rintro ⟨C, ⟨-, hC⟩, hk⟩
    refine ⟨C, hk, fun S hS => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hS
    obtain ⟨heE, hd⟩ := List.mem_filter.1 he
    have hd' := of_decide_eq_true hd
    rcases hC e heE hd'.1 hd'.2 with h | h
    · exact ⟨e.1, by simp, h⟩
    · exact ⟨e.2, by simp, h⟩
  · rintro ⟨H, hk, hH⟩
    refine ⟨H.filter (· < n), ⟨fun v hv => (Finset.mem_filter.1 hv).2, fun e he h1 h2 => ?_⟩,
      le_trans (Finset.card_filter_le _ _) hk⟩
    obtain ⟨v, hv, hvH⟩ := hH [e.1, e.2]
      (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl (Finset.mem_filter.2 ⟨hvH, h1⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hvH, h2⟩)

/-! ### Duality with Set Cover (mathematics only) -/

/-- The universe `{0, …, n - 1}` is covered by at most `k` sets of the list
`G`: `I` is the set of the positions of the chosen sets. -/
def HasSetCover (G : List (List ℕ)) (n k : ℕ) : Prop :=
  ∃ I : Finset ℕ, I.card ≤ k ∧ (∀ i ∈ I, i < G.length) ∧ ∀ u < n, ∃ i ∈ I, u ∈ G.getD i []

/-- The dual family: for every element `e < N` the list of the positions of
the sets of `F` that contain `e`. -/
def dualFam (F : List (List ℕ)) (N : ℕ) : List (List ℕ) :=
  (List.range N).map fun e => (List.range F.length).filter fun j => decide (e ∈ F.getD j [])

theorem dualFam_getD (F : List (List ℕ)) (N e j : ℕ) (he : e < N) :
    j ∈ (dualFam F N).getD e [] ↔ j < F.length ∧ e ∈ F.getD j [] := by
  simp [dualFam, List.getD_eq_getElem?_getD, he]

/-- The duality between Hitting Set and Set Cover: a family whose elements
are below `N` has a hitting set with at most `k` elements exactly when the
positions of its sets are covered by at most `k` sets of the dual family. -/
theorem hasHit_iff_hasSetCover_dual (F : List (List ℕ)) (N k : ℕ)
    (hN : ∀ S ∈ F, ∀ e ∈ S, e < N) :
    HasHit F k ↔ HasSetCover (dualFam F N) F.length k := by
  have hlen : (dualFam F N).length = N := by simp [dualFam]
  constructor
  · intro h
    obtain ⟨H, hlt, hk, hH⟩ := (hasHit_iff_universe F N k hN).1 h
    refine ⟨H, hk, fun i hi => by rw [hlen]; exact hlt i hi, fun j hj => ?_⟩
    obtain ⟨e, he, heH⟩ := hH F[j] (List.getElem_mem hj)
    refine ⟨e, heH, (dualFam_getD F N e j (hlt e heH)).2 ⟨hj, ?_⟩⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact he
  · rintro ⟨I, hk, hI, hc⟩
    refine ⟨I, hk, fun S hS => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hS
    obtain ⟨i, hi, hji⟩ := hc j hj
    have h := ((dualFam_getD F N i j (by rw [← hlen]; exact hI i hi)).1 hji).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h
    exact ⟨i, h, hi⟩

/-! ### Sanity checks -/

/-- The empty family is hit by the empty set. -/
theorem hasHit_nil (k : ℕ) : HasHit [] k := ⟨∅, by simp, fun _ h => absurd h (by simp)⟩

theorem hasHit_mono {F : List (List ℕ)} {k k' : ℕ} (h : k ≤ k') : HasHit F k → HasHit F k' :=
  fun ⟨H, hk, hH⟩ => ⟨H, le_trans hk h, hH⟩

/-- A family containing the empty set has no hitting set. -/
theorem not_hasHit_of_nil_mem {F : List (List ℕ)} (k : ℕ) (h : [] ∈ F) : ¬ HasHit F k := by
  rintro ⟨H, -, hH⟩
  obtain ⟨e, he, -⟩ := hH [] h
  simp at he

/-- With budget `0` only the empty family is a yes-instance. -/
theorem hasHit_zero (F : List (List ℕ)) : HasHit F 0 ↔ F = [] := by
  constructor
  · rintro ⟨H, hk, hH⟩
    have hH0 : H = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    cases F with
    | nil => rfl
    | cons S F =>
      obtain ⟨e, -, he⟩ := hH S List.mem_cons_self
      rw [hH0] at he
      simp at he
  · rintro rfl
    exact hasHit_nil 0

/-- A family of non-empty sets is hit by choosing one element of each set. -/
theorem hasHit_of_length_le {F : List (List ℕ)} {k : ℕ} (hk : F.length ≤ k)
    (hne : [] ∉ F) : HasHit F k := by
  refine ⟨(F.map fun S => S.headD 0).toFinset,
    le_trans (List.toFinset_card_le _) (by simpa using hk), fun S hS => ?_⟩
  cases S with
  | nil => exact absurd hS hne
  | cons a S =>
    exact ⟨a, List.mem_cons_self, List.mem_toFinset.2 (List.mem_map.2 ⟨a :: S, hS, rfl⟩)⟩

theorem nil_mem_hittingSet : ([] : List Bool) ∈ HittingSet := hasHit_nil 0

/-- A string without `false` codes the empty family and is in the language. -/
theorem replicate_mem_hittingSet (k : ℕ) : List.replicate k true ∈ HittingSet := by
  have e : decodeHS (List.replicate k true) = ([], k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      exact Prod.ext h1 (congrArg (· + 1) h2)
  show HasHit (decodeHS (List.replicate k true)).1 (decodeHS (List.replicate k true)).2
  rw [e]
  exact hasHit_nil k

theorem emptySet_notMem_hittingSet (k : ℕ) : encodeHS [[]] k ∉ HittingSet := by
  rw [encodeHS_mem_hittingSet]
  exact not_hasHit_of_nil_mem k List.mem_cons_self

theorem chain_mem_hittingSet : encodeHS [[0, 1], [1, 2]] 1 ∈ HittingSet := by
  rw [encodeHS_mem_hittingSet]
  refine ⟨{1}, by simp, fun S hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl <;> exact ⟨1, by simp, by simp⟩

theorem disjoint_notMem_hittingSet : encodeHS [[0], [1]] 1 ∉ HittingSet := by
  rw [encodeHS_mem_hittingSet]
  rintro ⟨H, hk, hH⟩
  obtain ⟨a, ha, haH⟩ := hH [0] (by simp)
  obtain ⟨b, hb, hbH⟩ := hH [1] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  subst ha hb
  have : ({0, 1} : Finset ℕ).card ≤ H.card :=
    Finset.card_le_card fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  simp at this
  omega

theorem hittingSet_ne_zero : HittingSet ≠ (0 : Language Bool) := fun h => by
  have := nil_mem_hittingSet
  rw [h] at this
  exact this

theorem hittingSet_ne_top : HittingSet ≠ (⊤ : Language Bool) := fun h =>
  emptySet_notMem_hittingSet 0 (h ▸ trivial)

end HSet

/-! ### The theorems -/

theorem cnfSat_reducible_hittingSet : PolyTimeReducible CnfSat HittingSet :=
  ⟨HSet.hsRed, HSet.hsRed_computable, HSet.hsRed_mem⟩

/-- Hitting Set is in NP. -/
theorem inNP_hittingSet : InNP HittingSet :=
  ⟨HSet.hsV, Polynomial.C 2 * Polynomial.X, HSet.hv_V_computable, fun x => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact HSet.hv_correct x⟩

theorem npHard_hittingSet : NPHard HittingSet :=
  npHard_of_reducible npHard_cnfSat cnfSat_reducible_hittingSet

theorem hittingSet_npComplete : NPComplete HittingSet :=
  ⟨inNP_hittingSet, npHard_hittingSet⟩

theorem pEqNP_iff_inP_hittingSet : PEqNP ↔ InP HittingSet :=
  pEqNP_iff_npComplete_inP hittingSet_npComplete

theorem threeSat_reducible_hittingSet : PolyTimeReducible ThreeSat HittingSet :=
  npHard_hittingSet ThreeSat inNP_threeSat

theorem vertexCover_reducible_hittingSet : PolyTimeReducible VertexCover HittingSet :=
  npHard_hittingSet VertexCover inNP_vertexCover

theorem hittingSet_reducible_vertexCover : PolyTimeReducible HittingSet VertexCover :=
  npHard_vertexCover HittingSet inNP_hittingSet

end

#print axioms cnfSat_reducible_hittingSet
#print axioms inNP_hittingSet
#print axioms npHard_hittingSet
#print axioms hittingSet_npComplete
#print axioms pEqNP_iff_inP_hittingSet
#print axioms threeSat_reducible_hittingSet
#print axioms vertexCover_reducible_hittingSet
#print axioms hittingSet_reducible_vertexCover
#print axioms HSet.hit_correct
#print axioms HSet.hit_correct_pairSets
#print axioms HSet.hsRed_spec
#print axioms HSet.hsRed_computable
#print axioms HSet.hsRed_decode
#print axioms HSet.hsRed_mem
#print axioms HSet.hsG_decode
#print axioms HSet.hsG_computable
#print axioms HSet.hv_V1_computable
#print axioms HSet.hv_B_computable
#print axioms HSet.hv_V_computable
#print axioms HSet.hv_V_iff
#print axioms HSet.decodeHS_lt
#print axioms HSet.hv_correct
#print axioms HSet.decodeHS_encodeHS
#print axioms HSet.encodeHS_mem_hittingSet
#print axioms HSet.encodeHS_injective
#print axioms HSet.litEl_elLit
#print axioms HSet.elLit_litEl
#print axioms HSet.hasHit_iff_finset
#print axioms HSet.hasHit_iff_union
#print axioms HSet.hasHit_iff_universe
#print axioms HSet.hasCover_iff_hasHit
#print axioms HSet.hasHit_iff_hasSetCover_dual
#print axioms HSet.hasHit_nil
#print axioms HSet.hasHit_mono
#print axioms HSet.not_hasHit_of_nil_mem
#print axioms HSet.hasHit_zero
#print axioms HSet.hasHit_of_length_le
#print axioms HSet.nil_mem_hittingSet
#print axioms HSet.replicate_mem_hittingSet
#print axioms HSet.emptySet_notMem_hittingSet
#print axioms HSet.chain_mem_hittingSet
#print axioms HSet.disjoint_notMem_hittingSet
#print axioms HSet.hittingSet_ne_zero
#print axioms HSet.hittingSet_ne_top

end PvsNpCertificates
