module

public import PvsNpCertificates.IndependentSet
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Tactic

/-!
NP-completeness of VERTEX COVER, for the classes of `Statement.lean`:

    theorem independentSet_reducible_vertexCover : PolyTimeReducible IndependentSet VertexCover
    theorem vertexCover_reducible_independentSet : PolyTimeReducible VertexCover IndependentSet
    theorem threeSat_reducible_vertexCover : PolyTimeReducible ThreeSat VertexCover
    theorem inNP_vertexCover : InNP VertexCover
    theorem npHard_vertexCover : NPHard VertexCover
    theorem vertexCover_npComplete : NPComplete VertexCover
    theorem pEqNP_iff_inP_vertexCover : PEqNP ↔ InP VertexCover

All seven are proved unconditionally in this file, on top of
`independentSet_npComplete` (`IndependentSet.lean`). Nothing is conditional.
This is classical material (Karp 1972). Nothing here bears on whether
P = NP. CLIQUE is not treated in this file; it is formalized as a language
in `Clique.lean`. The complement of a graph needs a comparison of all pairs
of vertices, which is not a finite-state transducer followed by the counter
machine, and no such machine is written here. About cliques this file proves
only the restatement `VCov.isIndep_iff_isClique_compl` (an independent set
of a loop-free edge list is a clique of the complement, in Mathlib's sense);
it is a statement about sets, not a reduction.

## The language

Semantic objects (`namespace VCov`). As in `IndependentSet.lean` a graph is a
number `n` of vertices, named `0, …, n - 1`, and a list `E : List (ℕ × ℕ)` of
edges.

    def IsCover (n : ℕ) (E : List (ℕ × ℕ)) (C : Finset ℕ) : Prop :=
      (∀ v ∈ C, v < n) ∧ ∀ e ∈ E, e.1 < n → e.2 < n → e.1 ∈ C ∨ e.2 ∈ C
    def HasCover (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Prop :=
      ∃ C : Finset ℕ, IsCover n E C ∧ C.card ≤ k

The code format and the total decoder are those of Independent Set
(`ISet.encodeIS`, `ISet.decodeIS`): the codes of the edges, `false`,
`true ^ n`, `false`, `true ^ k`, all numbers in unary, an edge `(u, v)` being
`true`, `true ^ u`, `false`, `true ^ v`, `false`. Only the meaning of the
third component changes: it is now an upper bound on the size of a cover.

    def VertexCover : Language Bool :=
      {w | VCov.HasCover (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}

Soundness with respect to the semantics: for every `E`, `n`, `k`,
`encodeIS E n k ∈ VertexCover ↔ HasCover n E k`
(`VCov.encodeIS_mem_vertexCover`).

Conventions a reader must know.

* Repeated edges are allowed and an edge is unordered in effect.
* A loop `(u, u)` at a vertex `u < n` forces `u` into every cover
  (`VCov.isCover_loop`). This is the complement of the convention of
  `IndependentSet.lean`, where a loop forbids its vertex. For a list without
  loops, `IsCover` is `SimpleGraph.IsVertexCover` for the simple graph whose
  edges are the listed pairs with both endpoints below `n`
  (`VCov.isCover_iff_simpleGraph`).
* An edge with an endpoint `≥ n` is permitted in a code and imposes no
  condition. A cover consists of vertices `< n`, so it could not touch such
  an edge at that endpoint; ignoring these edges is what makes covers exactly
  the complements of independent sets (`VCov.isCover_iff_isIndep_compl`).
* Membership of an ill-formed string is membership of the instance that the
  total decoder returns. A string that ends inside the edge list decodes to
  `n = k = 0` and is in the language, in particular the empty string
  (`VCov.nil_mem_vertexCover`). A string that ends inside the run for `n`
  has `k = 0`. Whatever follows a `false` after the run for `k` is ignored.
* Whenever `n ≤ k` the instance is a yes-instance (`VCov.hasCover_of_le`).
* All numbers are unary, as for Independent Set; the binary variant is not
  formalized.

## Outline of the proof

1. Duality (Part 1, no machines). For `k ≤ n`, a cover with at most `k`
   vertices exists exactly when an independent set with at least `n - k`
   vertices does (`VCov.hasCover_iff_hasIndepSet`, from
   `ISet.hasIndepSet_iff_vertexCover`).
2. One instance transformation serves both directions:

       (E, n, k) ↦ (gad E, n + 2, n + 1 - k)        (truncated subtraction)

   where `gad E` raises every endpoint by two and adds the edge `(0, 1)` on
   the two new vertices. The new edge adds exactly one to the size of a
   largest independent set (`VCov.hasIndepSet_gad`), hence

       HasIndepSet n E k ↔ HasCover (n + 2) (gad E) (n + 1 - k)
       HasCover n E k ↔ HasIndepSet (n + 2) (gad E) (n + 1 - k)

   (`VCov.hasIndepSet_iff_hasCover_gad`, `VCov.hasCover_iff_hasIndepSet_gad`).
   The gadget is what handles `k > n`: there the first instance is a
   no-instance and the image has budget `0` with the edge `(0, 1)` uncovered.
   Without it an edgeless graph with `k > n` would be mapped to a
   yes-instance. The transformation maps loop-free graphs to loop-free
   graphs.
3. The machine (Part 2). No new machine is written. A six-state transducer
   copies the edges with shifted endpoints, adds the edge `(0, 1)` at the end
   of the edge list, copies the run for `n` behind two further `true`s while
   raising the counter of the counter machine of `CnfSat.lean` (`CnfS.absF`,
   `CnfS.absComputable`) to `n + 1`, lowers the counter once for each unit of
   `k` (the instruction `down` saturates at `0`) and writes the counter.
   `VCov.vcRed_spec` describes the decoded output for every bitstring: if
   the input ends inside the edge list then so does the output, and both
   decode to `n = k = 0`, a yes-instance of both languages; otherwise the
   output decodes to the transformed instance. `VCov.vcRed_encodeIS` is the
   statement on codes.
4. Assembly (Part 3). Hardness is `IndependentSet ≤ VertexCover` composed
   with the NP-hardness of Independent Set; membership in NP is
   `VertexCover ≤ IndependentSet` and `inNP_of_reducible`, so the verifier is
   that of Independent Set after the transformation.

Design alternatives that were rejected: the plain map `k ↦ n - k` without a
gadget (wrong for `k > n` on graphs without edges between vertices, and a
transducer cannot branch on a comparison of `k` with `n`); a direct
reduction from 3-SAT reusing the graph of `ISet.isRed` with target
`n - K` (the two counters cannot subtract, and a clause without literals
would need a decrement); a loop as forcing gadget (it would make the
hardness proof depend on the convention for loops, and it does not serve the
converse direction); a separate verifier for covers.
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. Vertex covers and the language -/

section

open Turing Computability

namespace VCov

open ISet CnfS

/-! ### Semantics -/

/-- `C` is a vertex cover of the graph with vertices `0, …, n - 1` and edge
list `E`: every element of `C` is a vertex, and every listed edge whose two
endpoints are vertices has an endpoint in `C`. -/
def IsCover (n : ℕ) (E : List (ℕ × ℕ)) (C : Finset ℕ) : Prop :=
  (∀ v ∈ C, v < n) ∧ ∀ e ∈ E, e.1 < n → e.2 < n → e.1 ∈ C ∨ e.2 ∈ C

/-- The graph `(n, E)` has a vertex cover with at most `k` vertices. -/
def HasCover (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ C : Finset ℕ, IsCover n E C ∧ C.card ≤ k

end VCov

/-- Vertex Cover: the bitstrings whose decoded instance `(E, n, k)` (the code
format and the total decoder of `IndependentSet`) has a vertex cover with at
most `k` vertices. -/
def VertexCover : Language Bool :=
  {w | VCov.HasCover (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}

namespace VCov

open ISet CnfS

/-! ### Covers and independent sets -/

/-- Among sets of vertices, the covers are the complements of the independent
sets. -/
theorem isCover_iff_isIndep_compl (n : ℕ) (E : List (ℕ × ℕ)) (C : Finset ℕ)
    (hC : ∀ v ∈ C, v < n) : IsCover n E C ↔ IsIndep n E (Finset.range n \ C) := by
  constructor
  · rintro ⟨-, hE⟩
    refine ⟨fun v hv => Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1, ?_⟩
    rintro e he ⟨h1, h2⟩
    rw [Finset.mem_sdiff, Finset.mem_range] at h1 h2
    rcases hE e he h1.1 h2.1 with h | h
    · exact h1.2 h
    · exact h2.2 h
  · rintro ⟨-, hE⟩
    refine ⟨hC, fun e he h1 h2 => ?_⟩
    by_contra hc
    rw [not_or] at hc
    exact hE e he ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr h1, hc.1⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr h2, hc.2⟩⟩

/-- A cover with at most `k ≤ n` vertices exists exactly when an independent
set with at least `n - k` vertices does. -/
theorem hasCover_iff_hasIndepSet (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) (hk : k ≤ n) :
    HasCover n E k ↔ HasIndepSet n E (n - k) := by
  rw [hasIndepSet_iff_vertexCover]
  constructor
  · rintro ⟨C, ⟨hC, hE⟩, hc⟩
    exact ⟨C, fun v hv => Finset.mem_range.mpr (hC v hv), by omega, hE⟩
  · rintro ⟨C, hC, hc, hE⟩
    exact ⟨C, ⟨fun v hv => Finset.mem_range.mp (hC hv), hE⟩, by omega⟩

/-- The set of all vertices is a cover. -/
theorem hasCover_of_le {n k : ℕ} (E : List (ℕ × ℕ)) (h : n ≤ k) : HasCover n E k :=
  ⟨Finset.range n, ⟨fun _ hv => Finset.mem_range.mp hv,
    fun _ _ h1 _ => Or.inl (Finset.mem_range.mpr h1)⟩, by rw [Finset.card_range]; exact h⟩

/-- A larger budget is easier to meet. -/
theorem hasCover_mono {n k k' : ℕ} {E : List (ℕ × ℕ)} (h : k ≤ k') :
    HasCover n E k → HasCover n E k' :=
  fun ⟨C, hC, hc⟩ => ⟨C, hC, hc.trans h⟩

/-! ### The gadget: shift the graph by two and add the edge `(0, 1)` -/

/-- The edge list of the shifted graph with one new edge `(0, 1)` on two new
vertices. -/
def gad (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.map (fun e => (e.1 + 2, e.2 + 2)) ++ [(0, 1)]

theorem gad_cons (e : ℕ × ℕ) (E : List (ℕ × ℕ)) :
    gad (e :: E) = (e.1 + 2, e.2 + 2) :: gad E := rfl

/-- The new edge contributes exactly one vertex to a largest independent
set. -/
theorem hasIndepSet_gad (n : ℕ) (E : List (ℕ × ℕ)) (j : ℕ) :
    HasIndepSet (n + 2) (gad E) (j + 1) ↔ HasIndepSet n E j := by
  constructor
  · rintro ⟨S, ⟨hS, hE⟩, hj⟩
    have h01 : ¬ (0 ∈ S ∧ 1 ∈ S) := hE (0, 1) (by simp [gad])
    refine ⟨(Finset.range n).filter (fun v => v + 2 ∈ S), ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    · rintro e he ⟨h1, h2⟩
      have hm : (e.1 + 2, e.2 + 2) ∈ gad E :=
        List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      exact hE _ hm ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    · have hsub : S ⊆ ((Finset.range n).filter (fun v => v + 2 ∈ S)).image (fun v => v + 2) ∪
          S.filter (fun v => v < 2) := by
        intro v hv
        rw [Finset.mem_union]
        by_cases h2 : v < 2
        · exact Or.inr (Finset.mem_filter.mpr ⟨hv, h2⟩)
        · refine Or.inl (Finset.mem_image.mpr ⟨v - 2, Finset.mem_filter.mpr ⟨?_, ?_⟩, by omega⟩)
          · have := hS v hv
            exact Finset.mem_range.mpr (by omega)
          · rw [(by omega : v - 2 + 2 = v)]
            exact hv
      have hsmall : (S.filter (fun v => v < 2)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        rw [Finset.mem_filter] at ha hb
        by_contra hab
        rcases (by omega : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h01 ⟨ha.1, hb.1⟩
        · exact h01 ⟨hb.1, ha.1⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le
        (((Finset.range n).filter (fun v => v + 2 ∈ S)).image (fun v => v + 2))
        (S.filter (fun v => v < 2))
      have h3 := Finset.card_image_le (s := (Finset.range n).filter (fun v => v + 2 ∈ S))
        (f := fun v => v + 2)
      omega
  · rintro ⟨S, ⟨hS, hE⟩, hj⟩
    have h0 : (0 : ℕ) ∉ S.image (fun v => v + 2) := by
      simp
    refine ⟨insert 0 (S.image (fun v => v + 2)), ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · omega
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        have := hS u hu
        omega
    · intro e he
      simp only [gad, List.mem_append, List.mem_map, List.mem_singleton] at he
      rcases he with ⟨e', he', rfl⟩ | rfl
      · rintro ⟨h1, h2⟩
        simp only [Finset.mem_insert, Finset.mem_image] at h1 h2
        have g1 : e'.1 ∈ S := by
          rcases h1 with h | ⟨u, hu, h⟩
          · omega
          · rw [(by omega : e'.1 = u)]
            exact hu
        have g2 : e'.2 ∈ S := by
          rcases h2 with h | ⟨u, hu, h⟩
          · omega
          · rw [(by omega : e'.2 = u)]
            exact hu
        exact hE e' he' ⟨g1, g2⟩
      · rintro ⟨-, h2⟩
        simp only [Finset.mem_insert, Finset.mem_image] at h2
        rcases h2 with h | ⟨u, -, h⟩ <;> omega
    · rw [Finset.card_insert_of_notMem h0,
        Finset.card_image_of_injective _ (fun a b (h : a + 2 = b + 2) => by omega)]
      omega

/-- The instance transformation, read from Independent Set to Vertex
Cover. -/
theorem hasIndepSet_iff_hasCover_gad (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    HasIndepSet n E k ↔ HasCover (n + 2) (gad E) (n + 1 - k) := by
  rw [hasCover_iff_hasIndepSet _ _ _ (by omega)]
  by_cases h : k ≤ n
  · rw [(by omega : n + 2 - (n + 1 - k) = k + 1), hasIndepSet_gad]
  · rw [(by omega : n + 2 - (n + 1 - k) = (n + 1) + 1), hasIndepSet_gad]
    exact ⟨fun h' => absurd h' (not_hasIndepSet_of_lt E (by omega)),
      fun h' => absurd h' (not_hasIndepSet_of_lt E (by omega))⟩

/-- The same instance transformation, read from Vertex Cover to Independent
Set. -/
theorem hasCover_iff_hasIndepSet_gad (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    HasCover n E k ↔ HasIndepSet (n + 2) (gad E) (n + 1 - k) := by
  by_cases h : k ≤ n
  · rw [(by omega : n + 1 - k = (n - k) + 1), hasIndepSet_gad, hasCover_iff_hasIndepSet _ _ _ h]
  · rw [(by omega : n + 1 - k = 0)]
    exact ⟨fun _ => hasIndepSet_zero _ _, fun _ => hasCover_of_le E (by omega)⟩

end VCov

end

/-! ## Part 2. The transformation as a machine -/

section

open Turing Computability

namespace VCov

open ISet CnfS

/-- The states of the transducer: edge boundary, first endpoint, second
endpoint, the run of the number of vertices, the run of the target, done. -/
inductive RQ
  | e0
  | eu
  | ev
  | nn
  | kk
  | dd
  deriving DecidableEq

instance rq_fintype : Fintype RQ :=
  ⟨{.e0, .eu, .ev, .nn, .kk, .dd}, fun x => by cases x <;> simp⟩

/-- The transition function. Edges are copied with both endpoints raised by
two; at the end of the edge list the edge `(0, 1)` is added; the run for `n`
is copied behind two further `true`s while the counter is raised to `n + 1`;
each unit of `k` lowers the counter, which is written at the end. -/
def rδ : RQ → Bool → RQ × List AbsI
  | .e0, true => (.eu, [.lit true, .lit true, .lit true])
  | .e0, false => (.nn, [.lit true, .lit false, .lit true, .lit false, .lit false,
      .lit true, .lit true, .tick])
  | .eu, true => (.eu, [.lit true])
  | .eu, false => (.ev, [.lit false, .lit true, .lit true])
  | .ev, true => (.ev, [.lit true])
  | .ev, false => (.e0, [.lit false])
  | .nn, true => (.nn, [.lit true, .tick])
  | .nn, false => (.kk, [.lit false])
  | .kk, true => (.kk, [.down])
  | .kk, false => (.dd, [.emitC])
  | .dd, _ => (.dd, [])

/-- The end-of-input output. -/
def rFin : RQ → List AbsI
  | .nn => [.lit false, .emitC]
  | .kk => [.emitC]
  | _ => []

/-- The transformation of codes: `(E, n, k) ↦ (gad E, n + 2, n + 1 - k)`. -/
def vcRed (w : List Bool) : List Bool :=
  absF (Universal.trRun rδ rFin .e0 w) 0 0

theorem r_dd (w : List Bool) : Universal.trRun rδ rFin .dd w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem r_kk (w : List Bool) : ∀ c t : ℕ,
    decK (absF (Universal.trRun rδ rFin .kk w) c t) = c - decK w := by
  induction w with
  | nil =>
    intro c t
    show decK (List.replicate c true ++ []) = _
    simp [decK_replicate, decK]
  | cons a w ih =>
    intro c t
    cases a with
    | false =>
      show decK (List.replicate c true ++ absF (Universal.trRun rδ rFin .dd w) c t) = _
      rw [r_dd]
      simp [decK_replicate, decK, absF]
    | true =>
      cases c with
      | zero =>
        show decK (absF (Universal.trRun rδ rFin .kk w) 0 t) = _
        rw [ih]
        simp
      | succ c =>
        show decK (absF (Universal.trRun rδ rFin .kk w) c (t + 1)) = _
        rw [ih]
        simp only [decK]
        omega

theorem r_nn (w : List Bool) : ∀ c t : ℕ,
    decN (absF (Universal.trRun rδ rFin .nn w) c t) =
      ((decN w).1, c + (decN w).1 - (decN w).2) := by
  induction w with
  | nil =>
    intro c t
    show decN (false :: (List.replicate c true ++ [])) = _
    simp [decN, decK_replicate]
  | cons a w ih =>
    intro c t
    cases a with
    | false =>
      show decN (false :: absF (Universal.trRun rδ rFin .kk w) c t) = _
      simp only [decN, r_kk]
      rfl
    | true =>
      show decN (true :: absF (Universal.trRun rδ rFin .nn w) (c + 1) t) = _
      simp only [decN, ih]
      congr 1
      omega

/-- The decoder state reached on the output when the decoder of the input is
in the given state. -/
def rSh : DMode → DMode
  | .e0 => .e0
  | .eu u => .eu (u + 2)
  | .ev u v => .ev (u + 2) (v + 2)

/-- The transducer state of a decoder state. -/
def rSt : DMode → RQ
  | .e0 => .e0
  | .eu _ => .eu
  | .ev _ _ => .ev

/-- Whether the decoder, started in the given state, reaches the end of the
edge list. -/
def rEnd : DMode → List Bool → Bool
  | _, [] => false
  | .e0, false :: _ => true
  | .e0, true :: w => rEnd (.eu 0) w
  | .eu u, true :: w => rEnd (.eu (u + 1)) w
  | .eu u, false :: w => rEnd (.ev u 0) w
  | .ev u v, true :: w => rEnd (.ev u (v + 1)) w
  | .ev _ _, false :: w => rEnd .e0 w

/-- The relation between the decoded input and the decoded output: either
the input ends inside the edge list (`b = false`) and so does the output, or
the output is the transformed instance. -/
def rRel (b : Bool) (x y : List (ℕ × ℕ) × ℕ × ℕ) : Prop :=
  (b = false ∧ x.2 = (0, 0) ∧ y.2 = (0, 0)) ∨ y = (gad x.1, x.2.1 + 2, x.2.1 + 1 - x.2.2)

theorem r_rel_cons (b : Bool) (u v : ℕ) (x y : List (ℕ × ℕ) × ℕ × ℕ) (h : rRel b x y) :
    rRel b ((u, v) :: x.1, x.2) ((u + 2, v + 2) :: y.1, y.2) := by
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rw [h]
    rfl

theorem r_run (w : List Bool) : ∀ m : DMode,
    rRel (rEnd m w) (decG m w)
      (decG (rSh m) (absF (Universal.trRun rδ rFin (rSt m) w) 0 0)) := by
  induction w with
  | nil =>
    intro m
    cases m <;> exact Or.inl ⟨rfl, rfl, rfl⟩
  | cons a w ih =>
    intro m
    cases m with
    | e0 =>
      cases a with
      | true => exact ih (.eu 0)
      | false =>
        refine Or.inr ?_
        show decG .e0 (true :: false :: true :: false :: false :: true :: true ::
          absF (Universal.trRun rδ rFin .nn w) 1 0) = _
        simp only [decG, decN, r_nn]
        simp only [gad, List.map_nil, List.nil_append, Prod.mk.injEq, true_and]
        omega
    | eu u =>
      cases a with
      | true => exact ih (.eu (u + 1))
      | false => exact ih (.ev u 0)
    | ev u v =>
      cases a with
      | true => exact ih (.ev u (v + 1))
      | false => exact r_rel_cons _ u v _ _ (ih .e0)

/-- The decoded output of the transformation, for an arbitrary string. -/
theorem vcRed_spec (w : List Bool) :
    rRel (rEnd .e0 w) (decodeIS w) (decodeIS (vcRed w)) :=
  r_run w .e0

theorem r_end_eu (a : ℕ) (w : List Bool) : ∀ u : ℕ,
    rEnd (.eu u) (List.replicate a true ++ false :: w) = rEnd (.ev (u + a) 0) w := by
  induction a with
  | zero => intro u; rfl
  | succ a ih =>
    intro u
    rw [List.replicate_succ, List.cons_append, rEnd, ih]
    congr 2
    omega

theorem r_end_ev (a u : ℕ) (w : List Bool) : ∀ v : ℕ,
    rEnd (.ev u v) (List.replicate a true ++ false :: w) = rEnd .e0 w := by
  induction a with
  | zero => intro v; rfl
  | succ a ih =>
    intro v
    rw [List.replicate_succ, List.cons_append, rEnd, ih]

theorem r_end_encodeIS (E : List (ℕ × ℕ)) (n k : ℕ) : rEnd .e0 (encodeIS E n k) = true := by
  unfold encodeIS
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨u, v⟩ := e
    have h : List.flatMap encEdge ((u, v) :: E) ++
        false :: (List.replicate n true ++ false :: List.replicate k true) =
        true :: (List.replicate u true ++ false :: (List.replicate v true ++ false ::
          (List.flatMap encEdge E ++
            false :: (List.replicate n true ++ false :: List.replicate k true)))) := by
      simp [encEdge]
    rw [h, rEnd, r_end_eu, r_end_ev, ih]

/-- On the code of an instance `(E, n, k)` the transformation yields a code
of `(gad E, n + 2, n + 1 - k)`. -/
theorem vcRed_encodeIS (E : List (ℕ × ℕ)) (n k : ℕ) :
    decodeIS (vcRed (encodeIS E n k)) = (gad E, n + 2, n + 1 - k) := by
  have h := vcRed_spec (encodeIS E n k)
  rw [decodeIS_encodeIS, r_end_encodeIS] at h
  rcases h with ⟨h1, -⟩ | h
  · exact absurd h1 (by simp)
  · exact h

theorem vcRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits vcRed) := by
  obtain ⟨h2⟩ := absComputable
  have h1 := Universal.transducerComputable (id : List Bool → List Bool) rδ rFin .e0
  exact ⟨compComputableInPolyTime h1 h2⟩

theorem vcRed_mem_vertexCover (w : List Bool) : w ∈ IndependentSet ↔ vcRed w ∈ VertexCover := by
  show HasIndepSet _ _ _ ↔ HasCover _ _ _
  rcases vcRed_spec w with ⟨-, h1, h2⟩ | h
  · have e1 : (decodeIS w).2.1 = 0 := congrArg Prod.fst h1
    have e2 : (decodeIS w).2.2 = 0 := congrArg Prod.snd h1
    have e3 : (decodeIS (vcRed w)).2.1 = 0 := congrArg Prod.fst h2
    rw [e2, e3]
    exact ⟨fun _ => hasCover_of_le _ (Nat.zero_le _), fun _ => hasIndepSet_zero _ _⟩
  · rw [h]
    exact hasIndepSet_iff_hasCover_gad _ _ _

theorem vcRed_mem_independentSet (w : List Bool) :
    w ∈ VertexCover ↔ vcRed w ∈ IndependentSet := by
  show HasCover _ _ _ ↔ HasIndepSet _ _ _
  rcases vcRed_spec w with ⟨-, h1, h2⟩ | h
  · have e1 : (decodeIS w).2.1 = 0 := congrArg Prod.fst h1
    have e4 : (decodeIS (vcRed w)).2.2 = 0 := congrArg Prod.snd h2
    rw [e1, e4]
    exact ⟨fun _ => hasIndepSet_zero _ _, fun _ => hasCover_of_le _ (Nat.zero_le _)⟩
  · rw [h]
    exact hasCover_iff_hasIndepSet_gad _ _ _

end VCov

end

/-! ## Part 3. Soundness of the code format, sanity checks and the assembly -/

section

open Turing Computability

namespace VCov

open ISet CnfS

/-! ### Soundness of the code format -/

/-- Soundness of the code format: the code of `(E, n, k)` is in the language
exactly when the graph `(n, E)` has a vertex cover with at most `k`
vertices. -/
theorem encodeIS_mem_vertexCover (E : List (ℕ × ℕ)) (n k : ℕ) :
    encodeIS E n k ∈ VertexCover ↔ HasCover n E k := by
  show HasCover (decodeIS (encodeIS E n k)).2.1 (decodeIS (encodeIS E n k)).1
    (decodeIS (encodeIS E n k)).2.2 ↔ _
  rw [decodeIS_encodeIS]

/-! ### The semantics is the standard one -/

/-- For a list of edges without loops, `IsCover` says that `C` is a set of
vertices below `n` which is a vertex cover, in Mathlib's sense, of the simple
graph on `ℕ` whose edges are the listed pairs with both endpoints below
`n`. -/
theorem isCover_iff_simpleGraph (n : ℕ) (E : List (ℕ × ℕ)) (C : Finset ℕ)
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    IsCover n E C ↔ (∀ v ∈ C, v < n) ∧
      (SimpleGraph.fromRel fun a b : ℕ => (a, b) ∈ E ∧ a < n ∧ b < n).IsVertexCover
        (C : Set ℕ) := by
  unfold IsCover
  refine and_congr_right fun _ => ?_
  constructor
  · intro h v w hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with ⟨h', h1, h2⟩ | ⟨h', h1, h2⟩
    · exact h _ h' h1 h2
    · exact (h _ h' h1 h2).symm
  · intro h e he h1 h2
    refine h (v := e.1) (w := e.2) ?_
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hE e he, Or.inl ⟨he, h1, h2⟩⟩

/-- A loop at a vertex forces that vertex into every cover. -/
theorem isCover_loop {n : ℕ} {E : List (ℕ × ℕ)} {C : Finset ℕ} (h : IsCover n E C) {u : ℕ}
    (hu : (u, u) ∈ E) (hn : u < n) : u ∈ C :=
  (h.2 _ hu hn hn).elim id id

/-- For a list of edges without loops, the independent sets are the sets of
vertices below `n` that are cliques, in Mathlib's sense, of the complement
of the simple graph whose edges are the listed pairs. This is a statement
about sets, not a reduction; CLIQUE as a language is in `Clique.lean`. -/
theorem isIndep_iff_isClique_compl (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ)
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    IsIndep n E S ↔ (∀ v ∈ S, v < n) ∧
      (SimpleGraph.fromRel fun a b : ℕ => (a, b) ∈ E)ᶜ.IsClique (S : Set ℕ) := by
  rw [isIndep_iff_simpleGraph n E S hE, SimpleGraph.isClique_compl]

/-! ### Sanity checks -/

theorem nil_mem_vertexCover : ([] : List Bool) ∈ VertexCover :=
  hasCover_of_le _ (Nat.le_refl 0)

/-- A single edge is covered by one vertex and not by none. -/
theorem edge_mem_vertexCover : encodeIS [(0, 1)] 2 1 ∈ VertexCover := by
  rw [encodeIS_mem_vertexCover]
  refine ⟨{0}, ⟨?_, ?_⟩, ?_⟩ <;> simp

theorem edge_notMem_vertexCover : encodeIS [(0, 1)] 2 0 ∉ VertexCover := by
  rw [encodeIS_mem_vertexCover]
  rintro ⟨C, ⟨-, hE⟩, hk⟩
  have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
  have := hE (0, 1) (by simp) (by simp) (by simp)
  simp [hC] at this

/-- A triangle is covered by two vertices and not by one. -/
theorem triangle_mem_vertexCover : encodeIS [(0, 1), (1, 2), (0, 2)] 3 2 ∈ VertexCover := by
  rw [encodeIS_mem_vertexCover]
  refine ⟨{0, 1}, ⟨?_, ?_⟩, ?_⟩ <;> simp

theorem triangle_notMem_vertexCover :
    encodeIS [(0, 1), (1, 2), (0, 2)] 3 1 ∉ VertexCover := by
  rw [encodeIS_mem_vertexCover]
  rintro ⟨C, ⟨-, hE⟩, hk⟩
  have h1 := Finset.card_le_one.mp hk
  have a := hE (0, 1) (by simp) (by simp) (by simp)
  have b := hE (1, 2) (by simp) (by simp) (by simp)
  have c := hE (0, 2) (by simp) (by simp) (by simp)
  simp only at a b c
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    first
      | exact absurd (h1 _ a _ b) (by decide)
      | exact absurd (h1 _ a _ c) (by decide)

theorem vertexCover_ne_zero : VertexCover ≠ (0 : Language Bool) := fun h => by
  have := nil_mem_vertexCover
  rw [h] at this
  exact this

theorem vertexCover_ne_top : VertexCover ≠ (⊤ : Language Bool) := fun h =>
  edge_notMem_vertexCover (h ▸ trivial)

end VCov

/-! ### The theorems -/

theorem independentSet_reducible_vertexCover : PolyTimeReducible IndependentSet VertexCover :=
  ⟨VCov.vcRed, VCov.vcRed_computable, VCov.vcRed_mem_vertexCover⟩

theorem vertexCover_reducible_independentSet : PolyTimeReducible VertexCover IndependentSet :=
  ⟨VCov.vcRed, VCov.vcRed_computable, VCov.vcRed_mem_independentSet⟩

theorem threeSat_reducible_vertexCover : PolyTimeReducible ThreeSat VertexCover :=
  polyTimeReducible_trans threeSat_reducible_independentSet independentSet_reducible_vertexCover

theorem inNP_vertexCover : InNP VertexCover :=
  inNP_of_reducible vertexCover_reducible_independentSet inNP_independentSet

theorem npHard_vertexCover : NPHard VertexCover :=
  npHard_of_reducible npHard_independentSet independentSet_reducible_vertexCover

theorem vertexCover_npComplete : NPComplete VertexCover :=
  ⟨inNP_vertexCover, npHard_vertexCover⟩

theorem pEqNP_iff_inP_vertexCover : PEqNP ↔ InP VertexCover :=
  pEqNP_iff_npComplete_inP vertexCover_npComplete

end

#print axioms independentSet_reducible_vertexCover
#print axioms vertexCover_reducible_independentSet
#print axioms threeSat_reducible_vertexCover
#print axioms inNP_vertexCover
#print axioms npHard_vertexCover
#print axioms vertexCover_npComplete
#print axioms pEqNP_iff_inP_vertexCover
#print axioms VCov.hasCover_iff_hasIndepSet
#print axioms VCov.hasIndepSet_gad
#print axioms VCov.hasIndepSet_iff_hasCover_gad
#print axioms VCov.hasCover_iff_hasIndepSet_gad
#print axioms VCov.vcRed_spec
#print axioms VCov.vcRed_encodeIS
#print axioms VCov.encodeIS_mem_vertexCover
#print axioms VCov.isCover_iff_simpleGraph
#print axioms VCov.isCover_iff_isIndep_compl
#print axioms VCov.isIndep_iff_isClique_compl
#print axioms VCov.vertexCover_ne_zero
#print axioms VCov.vertexCover_ne_top
#print axioms VCov.vcRed_mem_vertexCover
#print axioms VCov.vcRed_mem_independentSet
#print axioms VCov.vcRed_computable
#print axioms VCov.nil_mem_vertexCover
#print axioms VCov.isCover_loop
#print axioms VCov.hasCover_of_le

end PvsNpCertificates
