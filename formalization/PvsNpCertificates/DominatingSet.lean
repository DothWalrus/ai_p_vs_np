module

public import PvsNpCertificates.Clique
import Mathlib.Tactic

/-!
NP-completeness of DOMINATING SET, for the classes of `Statement.lean`:

    theorem cnfSat_reducible_dominatingSet : PolyTimeReducible CnfSat DominatingSet
    theorem inNP_dominatingSet : InNP DominatingSet
    theorem npHard_dominatingSet : NPHard DominatingSet
    theorem dominatingSet_npComplete : NPComplete DominatingSet
    theorem pEqNP_iff_inP_dominatingSet : PEqNP ↔ InP DominatingSet

All five are proved unconditionally in this file, on top of
`cnfSat_npComplete` (`CnfSat.lean`). Every stage is complete: the semantics
and the soundness of the code format, the graph-theoretic correctness of the
reduction, the reduction as a polynomial-time machine, and membership in NP
by a verifier. Nothing is conditional and nothing is left unproved. This is
classical material (Garey and Johnson 1979, problem GT2). Nothing here bears
on whether P = NP.

Three further statements, `threeSat_reducible_dominatingSet`,
`vertexCover_reducible_dominatingSet` and
`dominatingSet_reducible_vertexCover`, are corollaries of NP-hardness and
membership in NP: their reductions pass through the generic chain of
`Universal.lean` and `CircuitSat.lean`. They are not the textbook gadget
reductions between these problems, and no direct reduction from Vertex Cover
is formalized here (see the rejected alternatives below).

## The language

Semantic objects (`namespace DSet`). As in `IndependentSet.lean` a graph is a
number `n` of vertices, named `0, …, n - 1`, and a list `E : List (ℕ × ℕ)` of
edges.

    def IsDom (n : ℕ) (E : List (ℕ × ℕ)) (D : Finset ℕ) : Prop :=
      (∀ v ∈ D, v < n) ∧
        ∀ v < n, v ∈ D ∨ ∃ e ∈ E, (e.1 = v ∧ e.2 ∈ D) ∨ (e.2 = v ∧ e.1 ∈ D)
    def HasDom (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Prop :=
      ∃ D : Finset ℕ, IsDom n E D ∧ D.card ≤ k

The code format and the total decoder are those of Independent Set
(`ISet.encodeIS`, `ISet.decodeIS`): the codes of the edges, `false`,
`true ^ n`, `false`, `true ^ k`, all numbers in unary, an edge `(u, v)` being
`true`, `true ^ u`, `false`, `true ^ v`, `false`. The third component is an
upper bound on the size of a dominating set.

    def DominatingSet : Language Bool :=
      {w | DSet.HasDom (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}

Soundness with respect to the semantics: for every `E`, `n`, `k`,
`encodeIS E n k ∈ DominatingSet ↔ HasDom n E k`
(`DSet.encodeIS_mem_dominatingSet`).

Conventions a reader must know.

* A vertex dominates itself and the other endpoint of every listed edge at
  it, in either orientation. Repeated edges are allowed.
* A loop has no effect (`DSet.isDom_loop`), and an edge with an endpoint
  `≥ n` has no effect (`DSet.isDom_filter`): a dominating set consists of
  vertices `< n` and only vertices `< n` need to be dominated. The reduction
  below produces such out-of-range edges for an unfinished last clause.
* `IsDom n E D` says that `D` is a set of vertices below `n` such that every
  vertex below `n` is in `D` or adjacent to a member of `D` in the simple
  graph on `ℕ` whose edges are the listed pairs, for every edge list
  (`DSet.isDom_iff_simpleGraph`). The pinned Mathlib has no notion of a
  dominating set of a simple graph, so the comparison is with
  `SimpleGraph.Adj` only.
* Membership of an ill-formed string is membership of the instance that the
  total decoder returns. A string that ends inside the edge list decodes to
  `n = k = 0` and is in the language, in particular the empty string
  (`DSet.nil_mem_dominatingSet`). A string that ends inside the run for `n`
  has `k = 0`, so it is in the language exactly when `n = 0`. Whatever
  follows a `false` after the run for `k` is ignored.
* Whenever `n ≤ k` the instance is a yes-instance (`DSet.hasDom_of_le`); a
  graph without edges is a yes-instance exactly when `n ≤ k`
  (`DSet.hasDom_nil`), so isolated vertices must be chosen.
* All numbers, including `k`, are unary; the binary variant is not
  formalized.

## Outline of the proof

1. The graph of a formula (Part 2, no machines). For a formula `f` and a
   bound `L` on its variable indices the graph has, for each variable
   `x < L`, a triangle on the vertices `3 x` ("`x` is true"), `3 x + 1`
   ("`x` is false") and `3 x + 2` (`DSet.triE`), and for the clause number
   `j` the vertex `3 L + j`, joined to the vertex `DSet.litV l` of each of
   its literals (`DSet.cnfD`). The budget is `L`. `DSet.graph_correct`: this
   graph has a dominating set with at most `L` vertices exactly when `f` is
   satisfiable; edges whose first endpoint is not a vertex may be added
   freely. The vertex `3 x + 2` forces a chosen vertex in every triangle, so
   a dominating set within the budget chooses exactly one vertex per
   triangle and no clause vertex. Clauses of any width are allowed; an empty
   clause gives an isolated vertex and a no-instance. Variables below `L`
   that do not occur cost one vertex each and are covered by the budget.
2. The reduction (Part 3). The code `w` is padded with `|w|` marks
   (`Universal.padPoly`). A finite-state transducer emits, per mark, the
   instructions for one triangle, and then reads the formula code as
   `CnfS.toks` does, emitting one edge per literal; the counter machine of
   `CnfSat.lean` (`CnfS.absF`, `CnfS.absComputable`) writes the unary vertex
   numbers, the number of vertices and the budget. `DSet.dsRed_spec`
   identifies the output, for every bitstring, with the code of the graph of
   `decodeCnf w` with `L = |w|`, plus edges whose first endpoint is `≥ n`
   coming from the literals, complete or cut off, of an unclosed final clause, which `decodeCnf`
   drops. No new machine is written.
3. Membership in NP (Parts 4 and 5). No new machine is written either. A
   certificate `c` marks the chosen vertex `u` at position `2 u`. The
   verifier `DSet.vV` is the conjunction (`bothComputableInPolyTime`) of
   four tests. (a) The domination formula holds for `c`: `DSet.gD` writes a
   formula with one clause for each `i ≤ n` (`DSet.domCnf`), and its value on
   `c` is computed through `CnfS.ccRed` and `CSat.evalCode` (`CnfS.cc_eval`).
   (b) No odd position of `c` is marked. (c) No position `≥ 2 n` is marked.
   (d) At most `k` positions are marked. Tests (c) and (d) compare two unary
   quantities with the zip machine `LTSRone.zipComputable`, as in
   `IndependentSet.lean`. `DSet.dv_correct` is the correctness of the
   verifier, with certificates of length at most `2 |x|`, from the
   specification of `gD` as a hypothesis; `inNP_dominatingSet` supplies it
   with `DSet.gD_decode`.
   The formula of test (a) needs, for every vertex, the list of its
   neighbours, which a transducer cannot produce from an edge list. `gD` uses
   the reader and one round of `Clique.lean` (`Clq.t0δ`, `Clq.roundF`,
   `Clq.round_spec`): the word of the instance is repeated once per copy
   index `i = 0, …, n`, the index is written at the start of the copy, and
   every endpoint is compared with `i`. The writer `DSet.wδ` then emits the
   clause of `i`: the literal `2 i`, and for each edge `(a, b)` the literals
   `2 a`, `2 b` if `a = i`; the literal `2 a` if `a ≠ i` and `b = i`; and the
   literal `2 a + 1` otherwise. The first endpoint has been read before the
   comparison of the second is known, so its literal is kept open and is
   closed as `2 a` or as the odd, hence false, `2 a + 1`; this is why
   vertices sit at even positions and test (b) exists. Every clause also ends
   with the literal `1`, which closes the literal that is open after the last
   edge; it is at an odd position and hence false. Without test (b) a
   certificate with position 1 marked would satisfy every clause, so test (b)
   is needed for soundness. The clause of the copy
   `i = n`, which is not a vertex, is completed to a tautology.
   `DSet.gD_spec` identifies the output with the code of `domCnf` for every
   bitstring (when `n = 0` possibly for another edge list, which is then
   irrelevant).
4. Assembly (Part 6): soundness of the code format, the comparison with
   Mathlib's adjacency, sanity checks and the theorems.

Design alternatives that were rejected: the classical reduction from Vertex
Cover that adds a vertex for every edge (it is correct only without isolated
vertices, whose number a transducer cannot add to the budget, and it needs
the number of edges or of vertices before the edge list has been read); a
reduction from 3-SAT with a test of the clause width (not needed: the
construction is correct for every width, so the source is CNF-SAT);
membership in NP through the pair table of two rounds of `Clique.lean` (one
round suffices with the open literal); a certificate with a witness edge for
every vertex (the same comparisons again); a symmetric edge list written by
a transducer (the first endpoint would have to be repeated after the
second).
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. Dominating sets, the language and the definitions of the machines -/

section

open Turing Computability

namespace DSet

/-- `D` is a dominating set of the graph with vertices `0, …, n - 1` and edge
list `E`: every element of `D` is a vertex, and every vertex is in `D` or is
an endpoint of a listed edge whose other endpoint is in `D`. -/
def IsDom (n : ℕ) (E : List (ℕ × ℕ)) (D : Finset ℕ) : Prop :=
  (∀ v ∈ D, v < n) ∧
    ∀ v < n, v ∈ D ∨ ∃ e ∈ E, (e.1 = v ∧ e.2 ∈ D) ∨ (e.2 = v ∧ e.1 ∈ D)

/-- The graph `(n, E)` has a dominating set with at most `k` vertices. -/
def HasDom (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ D : Finset ℕ, IsDom n E D ∧ D.card ≤ k

end DSet

/-- Dominating Set: the bitstrings whose decoded instance `(E, n, k)` (the
code format and the total decoder of `IndependentSet`) has a dominating set
with at most `k` vertices. -/
def DominatingSet : Language Bool :=
  {w | DSet.HasDom (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}

namespace DSet

open ISet CnfS Clq

/-! ### The graph of a formula -/

/-- The vertex of a literal: variable `x` has the vertices `3 x` ("`x` is
true"), `3 x + 1` ("`x` is false") and `3 x + 2` (the forcing vertex). -/
def litV (l : Lit) : ℕ := 3 * l.2 + (if l.1 then 0 else 1)

/-- The triangles of the variables below `L`. -/
def triE (L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun x => [(3 * x, 3 * x + 1), (3 * x, 3 * x + 2), (3 * x + 1, 3 * x + 2)]

/-- The edges of a clause with vertex `b`: `b` is joined to its literals. -/
def clD (b : ℕ) (c : Clause) : List (ℕ × ℕ) := c.map fun l => (b, litV l)

/-- The clause edges of a formula whose first clause vertex is `b`. -/
def cnfD (b : ℕ) : Cnf → List (ℕ × ℕ)
  | [] => []
  | c :: f => clD b c ++ cnfD (b + 1) f

/-! ### The transducer from formula codes to graph codes -/

/-- Instructions for one variable triangle. -/
def dsPad : List AbsI :=
  [.lit true, .emitC, .lit false, .emitC, .lit true, .lit false,
   .lit true, .emitC, .lit false, .emitC, .lit true, .lit true, .lit false,
   .lit true, .emitC, .lit true, .lit false, .emitC, .lit true, .lit true, .lit false,
   .tick, .tick, .tick, .tick, .down]

/-- The transition function. The state is the tokeniser mode (`none` =
token, `some false` = sign, `some true` = inside a unary index). -/
def dsδ : Option Bool → Option Bool → Option Bool × List AbsI
  | s, none => (s, dsPad)
  | none, some false => (none, [.tick])
  | none, some true => (some false, [.lit true, .emitC, .lit false])
  | some false, some s => (some true, if s = true then [] else [.lit true])
  | some true, some true => (some true, [.lit true, .lit true, .lit true])
  | some true, some false => (none, [.lit false])

/-- The end-of-input output. -/
def dsFin : Option Bool → List AbsI
  | none => [.lit false, .emitC, .lit false, .emitT]
  | some _ => [.lit false, .lit false, .emitC, .lit false, .emitT]

/-- The reduction from formula codes to graph codes. -/
def dsRed (w : List Bool) : List Bool :=
  absF (Universal.trRun dsδ dsFin none (List.replicate w.length none ++ w.map some)) 0 0

/-! ### The formula of the verifier -/

/-- Only the initial run of a copy is followed by the copy index. -/
def selD : T0 → Bool
  | .rz => true
  | _ => false

/-- The states of the writer: the copy index, the first endpoint of an edge,
the second endpoint (ignored / copied), the rest of a copy. -/
inductive WQ
  | V
  | A
  | B0
  | B1
  | Z
  deriving DecidableEq

instance wq_fintype : Fintype WQ :=
  ⟨{.V, .A, .B0, .B1, .Z}, fun x => by cases x <;> simp⟩

/-- The writer of the domination formula. Vertex `u` is variable `2 u`. -/
def wδ : WQ → Option (Lt (Option (T0 × Fin 4))) → WQ × List Bool
  | s, none => (s, [])
  | .V, some .u => (.V, [true, true])
  | .A, some .u => (.A, [true, true])
  | .B1, some .u => (.B1, [true, true])
  | .B0, some .u => (.B0, [])
  | .Z, some .u => (.Z, [])
  | _, some (.e none) => (.A, [false, true, true])
  | _, some (.e (some (.rz, _))) => (.V, [true, true])
  | _, some (.e (some (.ra, r))) =>
    if r.val = 1 then (.B1, [false, true, true]) else (.B0, [])
  | .B1, some (.e (some (.rb, _))) => (.A, [false, true, true])
  | _, some (.e (some (.rb, r))) =>
    (.A, if r.val = 1 then [false, true, true] else [true, false, true, true])
  | _, some (.e (some (.re, _))) => (.Z, [true, false])
  | _, some (.e (some (.rn, r))) =>
    (.Z, if r.val = 1 then [true, true, false, true, false, false, false] else [false])
  | _, some (.e (some (_, _))) => (.Z, [])

/-- The code of the domination formula of an instance code. -/
def gD (x : List Bool) : List Bool :=
  Universal.trRun wδ (fun _ => []) .Z (roundF tk0 selD (Universal.trRun t0δ t0Fin .s0 x))

/-- The literals contributed by an edge to the clause of vertex `i`. -/
def lit3 (i : ℕ) (e : ℕ × ℕ) : Clause :=
  if e.1 = i then [(true, 2 * e.1), (true, 2 * e.2)]
  else if e.2 = i then [(true, 2 * e.1)] else [(true, 2 * e.1 + 1)]

/-- The clause of copy `i`; in the copy `i = n` it is a tautology. -/
def domCl (E : List (ℕ × ℕ)) (n i : ℕ) : Clause :=
  (true, 2 * i) :: (E.flatMap (lit3 i) ++
    ((true, 1) :: (if i = n then [(true, 0), (false, 0)] else [])))

/-- The domination formula. -/
def domCnf (E : List (ℕ × ℕ)) (n : ℕ) : Cnf := (List.range (n + 1)).map (domCl E n)

/-! ### The tests of the verifier -/

/-- The first test: the domination formula holds for the certificate. -/
def vV1 (p : List Bool × List Bool) : Bool := CSat.evalCode (ccRed (gD p.1)) p.2

/-- The parity transducer: the certificate bits at odd positions. -/
def parδ : Bool → Bool ⊕ Bool → Bool × List Bool
  | s, .inl _ => (s, [])
  | s, .inr b => (!s, [s && b])

/-- The second test, as computed: `true` when some odd position is marked. -/
def vP (p : List Bool × List Bool) : Bool :=
  (Universal.trRun parδ (fun _ => []) false (encodePair p)).any id

/-- The transducer of the third test: two `none` for every vertex. -/
def vaδ : VfQ → Bool ⊕ Bool → VfQ × List (Option Bool) :=
  vf_pδ [none, none] [] (fun b => [some b])

/-- The third test, as computed: `true` when a position `≥ 2 n` is marked. -/
def vA (p : List Bool × List Bool) : Bool :=
  (LTSRone.zipFun Option.isNone (Universal.trRun vaδ (fun _ => []) .e0 (encodePair p))).any vf_badA

/-- The transducer of the fourth test: `true` for every unit of the budget,
`false` for every mark. -/
def vbδ : VfQ → Bool ⊕ Bool → VfQ × List Bool :=
  vf_pδ [] [true] (fun b => if b then [false] else [])

/-- The fourth test, as computed: `true` when there are more than `k` marks. -/
def vB (p : List Bool × List Bool) : Bool :=
  (LTSRone.zipFun id (Universal.trRun vbδ (fun _ => []) .e0 (encodePair p))).any
    fun q => q.1.isNone

/-- The verifier. -/
def vV (p : List Bool × List Bool) : Bool :=
  (fun a b : Bool => a && b) (vV1 p)
    ((fun a b : Bool => !a && b) (vP p) ((fun a b : Bool => !a && !b) (vA p) (vB p)))

end DSet

end

/-! ## Part 2. Correctness of the graph of a formula (no machines) -/

section

open Turing Computability

namespace DSet

open ISet CnfS Clq

/-! ### The graph theorem -/

/-- The clause edges of a formula. -/
theorem gr_mem_cnfD (f : Cnf) (b : ℕ) (e : ℕ × ℕ) :
    e ∈ cnfD b f ↔ ∃ j c, f[j]? = some c ∧ ∃ l ∈ c, e = (b + j, litV l) := by
  induction f generalizing b with
  | nil => simp [cnfD]
  | cons c f ih =>
    simp only [cnfD, List.mem_append, ih, clD, List.mem_map]
    constructor
    · rintro (⟨l, hl, rfl⟩ | ⟨j, c', hj, l, hl, rfl⟩)
      · exact ⟨0, c, by simp, l, hl, by simp⟩
      · exact ⟨j + 1, c', by simpa using hj, l, hl, by
          rw [Prod.mk.injEq]; exact ⟨by omega, rfl⟩⟩
    · rintro ⟨j, c', hj, l, hl, rfl⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact Or.inl ⟨l, hl, by simp⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        exact Or.inr ⟨j, c', hj, l, hl, by rw [Prod.mk.injEq]; exact ⟨by omega, rfl⟩⟩

/-- The triangle edges. -/
theorem gr_mem_triE (L : ℕ) (e : ℕ × ℕ) :
    e ∈ triE L ↔ ∃ x < L, e = (3 * x, 3 * x + 1) ∨ e = (3 * x, 3 * x + 2) ∨
      e = (3 * x + 1, 3 * x + 2) := by
  simp [triE, List.mem_flatMap]

/-- The vertex of a literal is `0` or `1` modulo `3`. -/
theorem gr_litV_mod (l : Lit) : litV l % 3 ≠ 2 := by
  unfold litV
  split <;> omega

/-- The vertex of a literal lies in the triangle of its variable. -/
theorem gr_litV_lt (l : Lit) (L : ℕ) (h : l.2 < L) : litV l < 3 * L := by
  unfold litV
  split <;> omega

/-- From an assignment to a dominating set. -/
theorem gr_of_sat (L : ℕ) (f : Cnf) (J : List (ℕ × ℕ)) (σ : ℕ → Bool)
    (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L) (hσ : cnfEval σ f = true) :
    HasDom (3 * L + f.length) (triE L ++ (cnfD (3 * L) f ++ J)) L := by
  refine ⟨(Finset.range L).image fun x => 3 * x + (if σ x then 0 else 1), ⟨?_, ?_⟩, ?_⟩
  · intro v hvD
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hvD
    have := Finset.mem_range.1 hx
    split <;> omega
  · intro v hv'
    by_cases h3 : v < 3 * L
    · have hx : v / 3 < L := by omega
      have hmem : 3 * (v / 3) + (if σ (v / 3) then 0 else 1) ∈
          (Finset.range L).image fun x => 3 * x + (if σ x then 0 else 1) :=
        Finset.mem_image.2 ⟨v / 3, Finset.mem_range.2 hx, rfl⟩
      by_cases hin : v = 3 * (v / 3) + (if σ (v / 3) then 0 else 1)
      · left
        rw [hin]
        exact hmem
      · right
        cases hs : σ (v / 3)
        · rw [hs] at hin hmem
          simp only [Bool.false_eq_true, ite_false] at hin hmem
          have hc : v = 3 * (v / 3) ∨ v = 3 * (v / 3) + 2 := by omega
          rcases hc with hc | hc
          · exact ⟨(3 * (v / 3), 3 * (v / 3) + 1),
              List.mem_append_left _ ((gr_mem_triE L _).2 ⟨v / 3, hx, Or.inl rfl⟩),
              Or.inl ⟨hc.symm, hmem⟩⟩
          · exact ⟨(3 * (v / 3) + 1, 3 * (v / 3) + 2),
              List.mem_append_left _ ((gr_mem_triE L _).2 ⟨v / 3, hx, Or.inr (Or.inr rfl)⟩),
              Or.inr ⟨hc.symm, hmem⟩⟩
        · rw [hs] at hin hmem
          simp only [ite_true, Nat.add_zero] at hin hmem
          have hc : v = 3 * (v / 3) + 1 ∨ v = 3 * (v / 3) + 2 := by omega
          rcases hc with hc | hc
          · exact ⟨(3 * (v / 3), 3 * (v / 3) + 1),
              List.mem_append_left _ ((gr_mem_triE L _).2 ⟨v / 3, hx, Or.inl rfl⟩),
              Or.inr ⟨hc.symm, hmem⟩⟩
          · exact ⟨(3 * (v / 3), 3 * (v / 3) + 2),
              List.mem_append_left _ ((gr_mem_triE L _).2 ⟨v / 3, hx, Or.inr (Or.inl rfl)⟩),
              Or.inr ⟨hc.symm, hmem⟩⟩
    · right
      have hj : v - 3 * L < f.length := by omega
      have hget : f[v - 3 * L]? = some f[v - 3 * L] := List.getElem?_eq_getElem hj
      have hc : clauseEval σ f[v - 3 * L] = true :=
        (List.all_eq_true.1 hσ) _ (List.getElem_mem hj)
      obtain ⟨l, hl, hle⟩ := List.any_eq_true.1 hc
      refine ⟨(3 * L + (v - 3 * L), litV l), List.mem_append_right _ (List.mem_append_left _
        ((gr_mem_cnfD f _ _).2 ⟨_, _, hget, l, hl, rfl⟩)), Or.inl ⟨by simp only; omega, ?_⟩⟩
      refine Finset.mem_image.2 ⟨l.2, Finset.mem_range.2 ?_, ?_⟩
      · exact hv _ (List.getElem_mem hj) l hl
      · have : σ l.2 = l.1 := by simpa [litEval] using hle
        simp [litV, this]
  · exact (Finset.card_image_le).trans (by simp)

/-- A forcing vertex is dominated from inside its triangle. -/
theorem gr_force (L : ℕ) (f : Cnf) (J : List (ℕ × ℕ)) (D : Finset ℕ)
    (hJ : ∀ e ∈ J, 3 * L + f.length ≤ e.1)
    (hD : IsDom (3 * L + f.length) (triE L ++ (cnfD (3 * L) f ++ J)) D) (x : ℕ) (hx : x < L) :
    ∃ v ∈ D, v < 3 * L ∧ v / 3 = x := by
  rcases hD.2 (3 * x + 2) (by omega) with h | ⟨e, he, h⟩
  · exact ⟨_, h, by omega, by omega⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨y, hy, rfl | rfl | rfl⟩ := (gr_mem_triE L e).1 he
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only at h1 <;> omega
      · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp only at h1; omega
        · simp only at h1 h2
          exact ⟨_, h2, by omega, by omega⟩
      · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp only at h1; omega
        · simp only at h1 h2
          exact ⟨_, h2, by omega, by omega⟩
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨j, c, _, l, _, rfl⟩ := (gr_mem_cnfD f _ e).1 he
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · simp only at h1; omega
        · simp only at h1
          have := gr_litV_mod l
          omega
      · have h1 := hJ e he
        rcases h with ⟨h2, _⟩ | ⟨_, h2⟩
        · omega
        · have := hD.1 _ h2
          omega

/-- From a dominating set to an assignment. -/
theorem gr_to_sat (L : ℕ) (f : Cnf) (J : List (ℕ × ℕ)) (D : Finset ℕ)
    (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L) (hJ : ∀ e ∈ J, 3 * L + f.length ≤ e.1)
    (hD : IsDom (3 * L + f.length) (triE L ++ (cnfD (3 * L) f ++ J)) D) (hc : D.card ≤ L) :
    Satisfiable f := by
  have hsub : Finset.range L ⊆ (D.filter (· < 3 * L)).image (· / 3) := by
    intro x hx
    obtain ⟨v, hvD, hv3, hvx⟩ := gr_force L f J D hJ hD x (Finset.mem_range.1 hx)
    exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hvD, hv3⟩, hvx⟩
  have h1 : L ≤ ((D.filter (· < 3 * L)).image (· / 3)).card := by
    simpa using Finset.card_le_card hsub
  have h2 : ((D.filter (· < 3 * L)).image (· / 3)).card ≤ (D.filter (· < 3 * L)).card :=
    Finset.card_image_le
  have h3 : (D.filter (· < 3 * L)).card ≤ D.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hfe : D.filter (· < 3 * L) = D :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  rw [hfe] at h1 h2
  have hinj : Set.InjOn (· / 3) (D : Set ℕ) := Finset.card_image_iff.1 (by omega)
  have hlt : ∀ v ∈ D, v < 3 * L := fun v hvD => by
    rw [← hfe] at hvD
    exact (Finset.mem_filter.1 hvD).2
  refine ⟨fun x => decide (3 * x ∈ D), List.all_eq_true.2 fun c hcf => ?_⟩
  obtain ⟨j, hjl, rfl⟩ := List.mem_iff_getElem.1 hcf
  rcases hD.2 (3 * L + j) (by omega) with h | ⟨e, he, h⟩
  · have := hlt _ h
    omega
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨y, hy, rfl | rfl | rfl⟩ := (gr_mem_triE L e).1 he <;>
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only at h1 <;> omega
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨j', c, hj', l, hl, rfl⟩ := (gr_mem_cnfD f _ e).1 he
        rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · simp only at h1 h2
          have hjj : j' = j := by omega
          subst hjj
          rw [List.getElem?_eq_getElem hjl, Option.some.injEq] at hj'
          subst hj'
          refine List.any_eq_true.2 ⟨l, hl, ?_⟩
          obtain ⟨b, x⟩ := l
          cases b
          · have h2' : 3 * x + 1 ∈ D := by simpa [litV] using h2
            have hn : 3 * x ∉ D := fun h0 => by
              have := hinj h0 h2' (by simp only; omega)
              omega
            simp [litEval, hn]
          · have h2' : 3 * x ∈ D := by simpa [litV] using h2
            simp [litEval, h2']
        · simp only at h1
          have := gr_litV_lt l L (hv c (List.mem_of_getElem? hj') l hl)
          omega
      · have h1 := hJ e he
        rcases h with ⟨h2, _⟩ | ⟨_, h2⟩
        · omega
        · have := hD.1 _ h2
          omega

/-- The graph of a formula has a dominating set with at most `L` vertices
exactly when the formula is satisfiable. -/
theorem graph_correct (L : ℕ) (f : Cnf) (J : List (ℕ × ℕ))
    (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L) (hJ : ∀ e ∈ J, 3 * L + f.length ≤ e.1) :
    HasDom (3 * L + f.length) (triE L ++ (cnfD (3 * L) f ++ J)) L ↔ Satisfiable f :=
  ⟨fun ⟨D, hD, hc⟩ => gr_to_sat L f J D hv hJ hD hc, fun ⟨σ, hσ⟩ => gr_of_sat L f J σ hv hσ⟩

end DSet

end

/-! ## Part 3. The transducer writes the code of the graph of a formula -/

section

open Turing Computability

namespace DSet

open ISet CnfS Clq

/-- The part of the current edge that has already been written. -/
def dsPre : Mode → ℕ → List Bool
  | .tok, _ => []
  | .sign, b => true :: (List.replicate b true ++ [false])
  | .run s k, b =>
    true :: (List.replicate b true ++ false :: List.replicate (3 * k + if s = true then 0 else 1) true)

theorem ds_abs_pad (r : List AbsI) (v : ℕ) :
    absF (dsPad ++ r) (3 * v) v =
      [(3 * v, 3 * v + 1), (3 * v, 3 * v + 2), (3 * v + 1, 3 * v + 2)].flatMap encEdge ++
        absF r (3 * (v + 1)) (v + 1) := by
  show true :: (List.replicate (3 * v) true ++ false :: (List.replicate (3 * v) true ++
    true :: false :: true :: (List.replicate (3 * v) true ++ false ::
      (List.replicate (3 * v) true ++ true :: true :: false :: true ::
        (List.replicate (3 * v) true ++ true :: false :: (List.replicate (3 * v) true ++
          true :: true :: false :: absF r (3 * v + 3) (v + 1))))))) = _
  simp [encEdge, List.replicate_succ', Nat.mul_add]

theorem ds_abs_fin (m : Mode) (b t : ℕ) :
    ∃ J : List (ℕ × ℕ), (∀ e ∈ J, b ≤ e.1) ∧
      dsPre m b ++ absF (dsFin (isMd m)) b t =
        J.flatMap encEdge ++ false :: (List.replicate b true ++ false :: List.replicate t true) := by
  cases m with
  | tok => exact ⟨[], by simp, by simp [dsPre, dsFin, isMd, absF]⟩
  | sign => exact ⟨[(b, 0)], by simp, by simp [dsPre, dsFin, isMd, absF, encEdge]⟩
  | run s k =>
    exact ⟨[(b, 3 * k + if s = true then 0 else 1)], by simp,
      by simp [dsPre, dsFin, isMd, absF, encEdge]⟩

theorem ds_clD_ge (b : ℕ) (c : Clause) (e : ℕ × ℕ) (h : e ∈ clD b c) : b ≤ e.1 := by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
  exact Nat.le_refl b

theorem ds_stream (w : List Bool) : ∀ (m : Mode) (cur : Clause) (b t : ℕ),
    ∃ J : List (ℕ × ℕ), (∀ e ∈ J, b + (grp cur (toks m w)).length ≤ e.1) ∧
      (clD b cur).flatMap encEdge ++ (dsPre m b ++
          absF (Universal.trRun dsδ dsFin (isMd m) (w.map some)) b t) =
        encodeIS (cnfD b (grp cur (toks m w)) ++ J) (b + (grp cur (toks m w)).length) t := by
  induction w with
  | nil =>
    intro m cur b t
    have e : grp cur (toks m []) = [] := by cases m <;> rfl
    obtain ⟨J, hJ, h⟩ := ds_abs_fin m b t
    refine ⟨clD b cur ++ J, ?_, ?_⟩
    · intro x hx
      rw [e]
      rcases List.mem_append.1 hx with hx | hx
      · exact ds_clD_ge b cur x hx
      · exact hJ x hx
    · rw [e]
      show _ ++ (_ ++ absF (dsFin (isMd m)) b t) = _
      rw [h]
      simp [encodeIS, cnfD, List.flatMap_append]
  | cons a w ih =>
    intro m cur b t
    cases m with
    | tok =>
      cases a with
      | false =>
        obtain ⟨J, hJ, h⟩ := ih .tok [] (b + 1) t
        have e : grp cur (toks .tok (false :: w)) = cur :: grp [] (toks .tok w) := rfl
        refine ⟨J, ?_, ?_⟩
        · rw [e]
          intro x hx
          have := hJ x hx
          simp only [List.length_cons]
          omega
        · rw [e]
          have h' : absF (Universal.trRun dsδ dsFin none (w.map some)) (b + 1) t =
              encodeIS (cnfD (b + 1) (grp [] (toks .tok w)) ++ J)
                (b + 1 + (grp [] (toks .tok w)).length) t := by
            simpa [clD, dsPre, isMd] using h
          show _ ++ (_ ++ absF (Universal.trRun dsδ dsFin none (w.map some)) (b + 1) t) = _
          rw [h']
          show _ = encodeIS ((clD b cur ++ cnfD (b + 1) _) ++ J) _ _
          rw [List.append_assoc, is_enc_append]
          simp only [dsPre, List.nil_append, List.length_cons]
          rw [(by omega : b + ((grp [] (toks .tok w)).length + 1) =
            b + 1 + (grp [] (toks .tok w)).length), is_enc_append, is_enc_append]
      | true =>
        obtain ⟨J, hJ, h⟩ := ih .sign cur b t
        refine ⟨J, hJ, ?_⟩
        refine Eq.trans ?_ h
        show _ ++ (_ ++ (true :: (List.replicate b true ++ false ::
          absF (Universal.trRun dsδ dsFin (some false) (w.map some)) b t))) = _
        simp [dsPre, isMd]
    | sign =>
      obtain ⟨J, hJ, h⟩ := ih (.run a 0) cur b t
      rw [cc_toks_sign]
      refine ⟨J, hJ, ?_⟩
      refine Eq.trans ?_ h
      cases a
      · show _ ++ (_ ++ (true :: absF (Universal.trRun dsδ dsFin (some true) (w.map some)) b t)) = _
        simp [dsPre, isMd]
      · show _ ++ (_ ++ (absF (Universal.trRun dsδ dsFin (some true) (w.map some)) b t)) = _
        simp [dsPre, isMd]
    | run s k =>
      cases a with
      | true =>
        obtain ⟨J, hJ, h⟩ := ih (.run s (k + 1)) cur b t
        refine ⟨J, hJ, ?_⟩
        refine Eq.trans ?_ h
        show _ ++ (_ ++ (true :: true :: true ::
          absF (Universal.trRun dsδ dsFin (some true) (w.map some)) b t)) = _
        have e2 : ∀ c : ℕ, 3 * (k + 1) + c = (3 * k + c) + 3 := fun c => by omega
        simp [dsPre, isMd, e2, List.replicate_succ']
      | false =>
        obtain ⟨J, hJ, h⟩ := ih .tok (cur ++ [(s, k)]) b t
        have e : grp cur (toks (.run s k) (false :: w)) =
          grp (cur ++ [(s, k)]) (toks .tok w) := rfl
        rw [e]
        refine ⟨J, hJ, ?_⟩
        refine Eq.trans ?_ h
        show _ ++ (_ ++ (false ::
          absF (Universal.trRun dsδ dsFin none (w.map some)) b t)) = _
        simp [dsPre, isMd, clD, encEdge, litV]

theorem ds_pre (j : ℕ) : ∀ l : List (Option Bool),
    absF (Universal.trRun dsδ dsFin none (List.replicate j none ++ l)) 0 0 =
      (triE j).flatMap encEdge ++ absF (Universal.trRun dsδ dsFin none l) (3 * j) j := by
  induction j with
  | zero => intro l; rfl
  | succ j ih =>
    intro l
    have e : List.replicate (j + 1) (none : Option Bool) ++ l =
        List.replicate j none ++ (none :: l) := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [e, ih]
    show _ ++ absF (dsPad ++ Universal.trRun dsδ dsFin none l) (3 * j) j = _
    rw [ds_abs_pad]
    simp [triE, List.range_succ, List.flatMap_append]

/-- The output of the reduction is a code of the graph of the decoded
formula, with junk edges at vertices that are out of range. -/
theorem dsRed_spec (w : List Bool) :
    ∃ J : List (ℕ × ℕ), (∀ e ∈ J, 3 * w.length + (decodeCnf w).length ≤ e.1) ∧
      dsRed w = encodeIS (triE w.length ++ (cnfD (3 * w.length) (decodeCnf w) ++ J))
        (3 * w.length + (decodeCnf w).length) w.length := by
  obtain ⟨J, hJ, h⟩ := ds_stream w .tok [] (3 * w.length) w.length
  refine ⟨J, hJ, ?_⟩
  rw [is_enc_append]
  show absF _ 0 0 = _
  rw [ds_pre]
  congr 1

theorem dsRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits dsRed) := by
  obtain ⟨h0⟩ := Universal.padPoly Bool Polynomial.X
  obtain ⟨h2⟩ := absComputable
  have h1 := Universal.transducerComputable (id : List (Option Bool) → List (Option Bool))
    dsδ dsFin none
  have h := compComputableInPolyTime (compComputableInPolyTime h0 h1) h2
  refine CSat.computable_congr h fun w => ?_
  simp [dsRed]

end DSet

end

/-! ## Part 4. The writer of the domination formula -/

section

open Turing Computability

namespace DSet

open ISet CnfS Clq

/-- The run of the writer. -/
abbrev dwR (s : WQ) (z : List (Option (Lt (Option (T0 × Fin 4))))) : List Bool :=
  Universal.trRun wδ (fun _ => []) s z

theorem dw_none (s : WQ) : wδ s none = (s, []) := by
  cases s <;> rfl

theorem dw_filter (z : List (Option (Lt (Option (T0 × Fin 4))))) (s : WQ) :
    dwR s z = dwR s ((z.filterMap id).map some) := by
  induction z generalizing s with
  | nil => rfl
  | cons a z ih =>
    cases a with
    | none =>
      show (wδ s none).2 ++ dwR (wδ s none).1 z = _
      rw [dw_none]
      exact ih s
    | some a =>
      show (wδ s (some a)).2 ++ dwR (wδ s (some a)).1 z =
        (wδ s (some a)).2 ++ dwR (wδ s (some a)).1 ((z.filterMap id).map some)
      rw [ih]

/-- Whether the writer copies units in a state. -/
def dwOn : WQ → Bool
  | .V => true
  | .A => true
  | .B1 => true
  | _ => false

theorem dw_units (s : WQ) (x : ℕ) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR s (List.replicate x (some Lt.u) ++ rest) =
      List.replicate (if dwOn s then 2 * x else 0) true ++ dwR s rest := by
  induction x with
  | zero => cases s <;> rfl
  | succ x ih =>
    rw [List.replicate_succ, List.cons_append]
    cases s
    · show true :: true :: dwR .V _ = _
      rw [ih]
      simp [dwOn, Nat.mul_succ, List.replicate_succ]
    · show true :: true :: dwR .A _ = _
      rw [ih]
      simp [dwOn, Nat.mul_succ, List.replicate_succ]
    · refine (show dwR .B0 (some Lt.u :: _) = dwR .B0 _ from rfl).trans (ih.trans ?_)
      simp [dwOn]
    · show true :: true :: dwR .B1 _ = _
      rw [ih]
      simp [dwOn, Nat.mul_succ, List.replicate_succ]
    · refine (show dwR .Z (some Lt.u :: _) = dwR .Z _ from rfl).trans (ih.trans ?_)
      simp [dwOn]

theorem dw_rz (s : WQ) (r : Fin 4) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR s (some (Lt.e (some (T0.rz, r))) :: rest) = true :: true :: dwR .V rest := by
  cases s <;> rfl

theorem dw_val (s : WQ) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR s (some (Lt.e none) :: rest) = false :: true :: true :: dwR .A rest := by
  cases s <;> rfl

theorem dw_ra (r : Fin 4) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR .A (some (Lt.e (some (T0.ra, r))) :: rest) =
      if r.val = 1 then false :: true :: true :: dwR .B1 rest else dwR .B0 rest := by
  show (wδ .A (some (Lt.e (some (T0.ra, r))))).2 ++
    dwR (wδ .A (some (Lt.e (some (T0.ra, r))))).1 rest = _
  simp only [wδ]
  split_ifs <;> rfl

theorem dw_rb1 (r : Fin 4) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR .B1 (some (Lt.e (some (T0.rb, r))) :: rest) = false :: true :: true :: dwR .A rest :=
  rfl

theorem dw_rb0 (r : Fin 4) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR .B0 (some (Lt.e (some (T0.rb, r))) :: rest) =
      (if r.val = 1 then [false, true, true] else [true, false, true, true]) ++ dwR .A rest :=
  rfl

theorem dw_re (r : Fin 4) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR .A (some (Lt.e (some (T0.re, r))) :: rest) = true :: false :: dwR .Z rest :=
  rfl

theorem dw_rf (r : Fin 4) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR .Z (some (Lt.e (some (T0.rf, r))) :: rest) = dwR .Z rest :=
  rfl

theorem dw_rn (r : Fin 4) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR .Z (some (Lt.e (some (T0.rn, r))) :: rest) =
      (if r.val = 1 then [true, true, false, true, false, false, false] else [false]) ++
        dwR .Z rest :=
  rfl

theorem dw_rg (r : Fin 4) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR .Z (some (Lt.e (some (T0.rg, r))) :: rest) = dwR .Z rest :=
  rfl

theorem dw_rk (r : Fin 4) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR .Z (some (Lt.e (some (T0.rk, r))) :: rest) = dwR .Z rest :=
  rfl

theorem dw_cls (i a : ℕ) : (cls (i + 1 - a)).val = 1 ↔ a = i := by
  rw [wr_cls_one]
  omega

/-- The runs of an edge in copy `i`. -/
def dwEr (i : ℕ) (e : ℕ × ℕ) : List (Option (T0 × Fin 4) × ℕ) :=
  [(some (T0.ra, cls (i + 1 - e.1)), e.1), (some (T0.rb, cls (i + 1 - e.2)), e.2)]

theorem dw_edge (i : ℕ) (e : ℕ × ℕ) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    true :: true :: dwR .A ((wd (dwEr i e)).map some ++ rest) =
      (lit3 i e).flatMap encLit ++ true :: true :: dwR .A rest := by
  unfold dwEr
  rw [wr_wd_cons, wr_wd_cons, wr_wd_nil, dw_units, dw_ra]
  by_cases h1 : e.1 = i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((dw_cls i e.1).2 h1)), dw_units, dw_rb1]
    simp [lit3, h1, encLit, dwOn]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 ((dw_cls i e.1).1 h))), dw_units, dw_rb0]
    by_cases h2 : e.2 = i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((dw_cls i e.2).2 h2))]
      simp [lit3, h1, h2, encLit, dwOn]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 ((dw_cls i e.2).1 h)))]
      simp [lit3, h1, h2, encLit, dwOn, List.replicate_succ']

theorem dw_edges (i : ℕ) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    ∀ E : List (ℕ × ℕ),
      true :: true :: dwR .A ((wd (E.flatMap (dwEr i))).map some ++ rest) =
        (E.flatMap (lit3 i)).flatMap encLit ++ true :: true :: dwR .A rest := by
  intro E
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.flatMap_cons, wr_wd_append, dw_edge, ih, List.flatMap_cons, List.flatMap_append,
      List.append_assoc]

/-- The runs of copy `i`. -/
def dwCp (E : List (ℕ × ℕ)) (n k i : ℕ) : List (Option (T0 × Fin 4) × ℕ) :=
  (some (T0.rz, cls (i + 1 - 0)), 0) :: (none, i) :: (E.flatMap (dwEr i) ++
    [(some (T0.re, cls (i + 1 - 0)), 0), (some (T0.rf, cls (i + 1 - 0)), 0),
      (some (T0.rn, cls (i + 1 - n)), n), (some (T0.rg, cls (i + 1 - 0)), 0),
      (some (T0.rk, cls (i + 1 - k)), k)])

theorem dw_rnd (E : List (ℕ × ℕ)) (n k m : ℕ) :
    rnd m selD (runs0 E n k) = (List.range m).flatMap (dwCp E n k) := by
  unfold rnd runs0
  congr 1
  funext i
  simp [selD, dwCp, List.flatMap_append, List.flatMap_assoc]
  rfl

theorem dw_copy (E : List (ℕ × ℕ)) (n k i : ℕ) (s : WQ)
    (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    dwR s ((wd (dwCp E n k i)).map some ++ rest) = encClause (domCl E n i) ++ dwR .Z rest := by
  unfold dwCp
  rw [wr_wd_cons, wr_wd_cons, wr_wd_append, List.replicate_zero, List.nil_append, dw_rz,
    dw_units, dw_val]
  have h := dw_edges i ((wd [(some (T0.re, cls (i + 1 - 0)), 0), (some (T0.rf, cls (i + 1 - 0)), 0),
      (some (T0.rn, cls (i + 1 - n)), n), (some (T0.rg, cls (i + 1 - 0)), 0),
      (some (T0.rk, cls (i + 1 - k)), k)]).map some ++ rest) E
  have e : ∀ X : List Bool, true :: true :: (List.replicate (if dwOn .V then 2 * i else 0) true ++
      false :: true :: true :: X) = encLit (true, 2 * i) ++ true :: true :: X := by
    intro X
    simp [encLit, dwOn]
  rw [e, h, wr_wd_cons, wr_wd_cons, wr_wd_cons, wr_wd_cons, wr_wd_cons, wr_wd_nil,
    List.replicate_zero, List.nil_append, dw_re, List.nil_append, dw_rf, dw_units, dw_rn,
    List.nil_append, dw_rg, dw_units, dw_rk]
  by_cases hn : i = n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((dw_cls i n).2 hn.symm))]
    simp [encClause, domCl, encLit, dwOn, hn]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hn ((dw_cls i n).1 h).symm))]
    simp [encClause, domCl, encLit, dwOn, hn]

theorem dw_all (E : List (ℕ × ℕ)) (n k : ℕ) : ∀ (I : List ℕ) (s : WQ),
    dwR s ((wd (I.flatMap (dwCp E n k))).map some) = encodeCnf (I.map (domCl E n)) := by
  intro I
  induction I with
  | nil => intro s; rfl
  | cons i I ih =>
    intro s
    have h := dw_copy E n k i s ((wd (I.flatMap (dwCp E n k))).map some)
    have e := wr_wd_append (dwCp E n k i) (I.flatMap (dwCp E n k)) []
    simp only [List.append_nil] at e
    rw [List.flatMap_cons, e, h, ih]
    rfl

/-- The writer produces the code of the domination formula, for every
bitstring. The edge list may differ from the decoded one only when there is
no vertex. -/
theorem gD_spec (x : List Bool) :
    ∃ E' : List (ℕ × ℕ), gD x = encodeCnf (domCnf E' (decodeIS x).2.1) ∧
      (E' = (decodeIS x).1 ∨ (decodeIS x).2.1 = 0) := by
  obtain ⟨E', h1, h2, h3⟩ := reader_spec x
  refine ⟨E', ?_, h3⟩
  obtain ⟨a1, -⟩ := round_spec tk0 selD _ ((decodeIS x).2.1 + 1) T0.rz _ h1 h2 rfl
    (fun r hr => as_tk0 _ (as_tail0 E' _ _ r hr))
  have hr : rnd ((decodeIS x).2.1 + 1) selD (runs0 E' (decodeIS x).2.1 (decodeIS x).2.2) =
      (List.range ((decodeIS x).2.1 + 1)).flatMap
        (dwCp E' (decodeIS x).2.1 (decodeIS x).2.2) := dw_rnd _ _ _ _
  show dwR .Z _ = _
  rw [dw_filter]
  have a1' : (roundF tk0 selD (Universal.trRun t0δ t0Fin .s0 x)).filterMap id =
      wd (rnd ((decodeIS x).2.1 + 1) selD (runs0 E' (decodeIS x).2.1 (decodeIS x).2.2)) := a1
  rw [a1', hr, dw_all]
  rfl

theorem gD_decode (x : List Bool) :
    ∃ E' : List (ℕ × ℕ), decodeCnf (gD x) = domCnf E' (decodeIS x).2.1 ∧
      (E' = (decodeIS x).1 ∨ (decodeIS x).2.1 = 0) := by
  obtain ⟨E', h, h3⟩ := gD_spec x
  exact ⟨E', by rw [h, decodeCnf_encodeCnf], h3⟩

theorem gD_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits gD) := by
  have h1 := Universal.transducerComputable (id : List Bool → List Bool) t0δ t0Fin .s0
  obtain ⟨h2⟩ := round_computable tk0 selD
  have h4 := Universal.transducerComputable
    (id : List (Option (Lt (Option (T0 × Fin 4)))) → _) wδ (fun _ => []) .Z
  exact CSat.computable_congr
    (compComputableInPolyTime (compComputableInPolyTime h1 h2) h4) fun _ => rfl

end DSet

end

/-! ## Part 5. The verifier -/

section

open Turing Computability

namespace DSet

open ISet CnfS Clq Universal LTSRone

/-! ### The first test -/

theorem dv_V1_eq (x c : List Bool) :
    vV1 (x, c) = cnfEval (fun v => c.getD v false) (decodeCnf (gD x)) := by
  unfold vV1 ccRed
  rw [cc_eval]

theorem dv_V1_computable (hg : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits gD)) :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool vV1) := by
  obtain ⟨h1⟩ := hg
  obtain ⟨h2⟩ := ccRed_computable
  obtain ⟨h3⟩ := CSat.evalComputable
  exact ⟨compComputableInPolyTime
    (pairMapComputableInPolyTime (compComputableInPolyTime h1 h2)) h3⟩

/-! ### The second test: no mark at an odd position -/

theorem dv_getD_succ (b : Bool) (c : List Bool) (j : ℕ) :
    (b :: c).getD (j + 1) false = c.getD j false := by simp

theorem dv_par_x (l : List (Bool ⊕ Bool)) (s : Bool) (x : List Bool) :
    trRun parδ (fun _ => []) s (x.map Sum.inl ++ l) = trRun parδ (fun _ => []) s l := by
  induction x with
  | nil => rfl
  | cons a x ih => exact ih

theorem dv_par (c : List Bool) :
    ((trRun parδ (fun _ => []) false (c.map Sum.inr)).any id = true ↔
      ∃ j, c.getD (2 * j + 1) false = true) ∧
    ((trRun parδ (fun _ => []) true (c.map Sum.inr)).any id = true ↔
      ∃ j, c.getD (2 * j) false = true) := by
  induction c with
  | nil =>
    refine ⟨?_, ?_⟩
    · show ([] : List Bool).any id = true ↔ _
      simp
    · show ([] : List Bool).any id = true ↔ _
      simp
  | cons b c ih =>
    refine ⟨?_, ?_⟩
    · show ([false && b] ++ trRun parδ (fun _ => []) true (c.map Sum.inr)).any id = true ↔ _
      have e : ([false && b] ++ trRun parδ (fun _ => []) true (c.map Sum.inr)).any id =
          (trRun parδ (fun _ => []) true (c.map Sum.inr)).any id := by simp
      rw [e, ih.2]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j, by rw [dv_getD_succ]; exact hj⟩
      · rintro ⟨j, hj⟩
        exact ⟨j, by rw [dv_getD_succ] at hj; exact hj⟩
    · show ([true && b] ++ trRun parδ (fun _ => []) false (c.map Sum.inr)).any id = true ↔ _
      have e : ([true && b] ++ trRun parδ (fun _ => []) false (c.map Sum.inr)).any id =
          (b || (trRun parδ (fun _ => []) false (c.map Sum.inr)).any id) := by simp
      rw [e, Bool.or_eq_true, ih.1]
      constructor
      · rintro (hb | ⟨j, hj⟩)
        · exact ⟨0, by simpa using hb⟩
        · refine ⟨j + 1, ?_⟩
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, dv_getD_succ]
          exact hj
      · rintro ⟨j, hj⟩
        cases j with
        | zero => exact Or.inl (by simpa using hj)
        | succ j =>
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, dv_getD_succ] at hj
          exact Or.inr ⟨j, hj⟩

theorem dv_P_iff (x c : List Bool) :
    vP (x, c) = true ↔ ∃ j, c.getD (2 * j + 1) false = true := by
  show (trRun parδ (fun _ => []) false (x.map Sum.inl ++ c.map Sum.inr)).any id = true ↔ _
  rw [dv_par_x]
  exact (dv_par c).1

theorem dv_P_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool vP) :=
  ptComp ⟨transducerComputable encodePair parδ (fun _ => []) false⟩
    ⟨anyComputableInPolyTime (id : List Bool → List Bool) id⟩

/-! ### The third test: no mark at a position that is not a vertex -/

theorem dv_rep2 (n : ℕ) : (List.replicate n [(none : Option Bool), none]).flatten =
    List.replicate (2 * n) none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    rfl

theorem dv_A_eq (x c : List Bool) : vA (x, c) = (c.drop (2 * (decodeIS x).2.1)).any id := by
  have h := vf_p_run [(none : Option Bool), none] [] (fun b => [some b]) c x .e0
  have e : (List.replicate (decG .e0 x).2.1 [(none : Option Bool), none]).flatten ++
      ((List.replicate (decG .e0 x).2.2 ([] : List (Option Bool))).flatten ++
        c.flatMap (fun b => [some b])) =
      List.replicate (2 * (decodeIS x).2.1) none ++ c.map some := by
    rw [vf_flat, dv_rep2]
    simp [decodeIS]
  rw [e] at h
  show (zipFun Option.isNone (trRun (vf_pδ [(none : Option Bool), none] [] (fun b => [some b]))
    (fun _ => []) (vf_sh .e0) (x.map Sum.inl ++ c.map Sum.inr))).any vf_badA = _
  rw [h, zipFun, List.any_reverse, ← vf_zipA]
  congr 2
  · simp [List.filter_append, List.filter_map, Function.comp_def]
  · simp [List.filter_append, List.filter_map, Function.comp_def]

theorem dv_A_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool vA) :=
  ptComp (ptComp ⟨transducerComputable encodePair vaδ (fun _ => []) .e0⟩
    (zipComputable (none : Option Bool) Option.isNone))
    ⟨anyComputableInPolyTime
      (id : List (Option (Option Bool) × Option (Option Bool)) → _) vf_badA⟩

/-! ### The fourth test: at most `k` marks -/

theorem dv_marks (c : List Bool) :
    c.flatMap (fun b => if b then [false] else []) = List.replicate (c.count true) false := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    cases b
    · simpa using ih
    · simp [ih, List.replicate_succ]

theorem dv_B_eq (x c : List Bool) :
    vB (x, c) = decide ((decodeIS x).2.2 < c.count true) := by
  have h := vf_p_run ([] : List Bool) [true] (fun b => if b then [false] else []) c x .e0
  have e : (List.replicate (decG .e0 x).2.1 ([] : List Bool)).flatten ++
      ((List.replicate (decG .e0 x).2.2 [true]).flatten ++
        c.flatMap (fun b => if b then [false] else [])) =
      List.replicate (decodeIS x).2.2 true ++ List.replicate (c.count true) false := by
    rw [dv_marks]
    simp [decodeIS]
  rw [e] at h
  show ((zipFun id (trRun (vf_pδ ([] : List Bool) [true] (fun b => if b then [false] else []))
    (fun _ => []) (vf_sh .e0) (x.map Sum.inl ++ c.map Sum.inr))).any fun q => q.1.isNone) = _
  rw [h, zipFun, List.any_reverse, vf_zipB]
  simp [List.filter_append]

theorem dv_B_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool vB) :=
  ptComp (ptComp ⟨transducerComputable encodePair vbδ (fun _ => []) .e0⟩
    (zipComputable true id))
    ⟨anyComputableInPolyTime
      (id : List (Option Bool × Option Bool) → _) fun q => q.1.isNone⟩

/-! ### The verifier -/

theorem dv_V_computable (hg : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits gD)) :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool vV) := by
  obtain ⟨h1⟩ := dv_V1_computable hg
  obtain ⟨h2⟩ := dv_P_computable
  obtain ⟨h3⟩ := dv_A_computable
  obtain ⟨h4⟩ := dv_B_computable
  exact ⟨bothComputableInPolyTime (fun a b : Bool => a && b) h1
    (bothComputableInPolyTime (fun a b : Bool => !a && b) h2
      (bothComputableInPolyTime (fun a b : Bool => !a && !b) h3 h4))⟩

theorem dv_V_iff (x c : List Bool) : vV (x, c) = true ↔
    cnfEval (fun v => c.getD v false) (decodeCnf (gD x)) = true ∧
    (∀ j, c.getD (2 * j + 1) false = false) ∧
    (∀ b ∈ c.drop (2 * (decodeIS x).2.1), b = false) ∧ c.count true ≤ (decodeIS x).2.2 := by
  show (vV1 (x, c) && (!vP (x, c) && (!vA (x, c) && !vB (x, c)))) = true ↔ _
  have hP : (!vP (x, c)) = true ↔ ∀ j, c.getD (2 * j + 1) false = false := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, dv_P_iff]
    simp
  rw [Bool.and_eq_true, Bool.and_eq_true, hP, dv_V1_eq, dv_A_eq, dv_B_eq]
  simp

/-! ### The domination formula -/

theorem dv_lit3 (σ : ℕ → Bool) (hodd : ∀ j, σ (2 * j + 1) = false) (i : ℕ) (e : ℕ × ℕ) :
    (lit3 i e).any (litEval σ) = true ↔
      (e.1 = i ∧ (σ (2 * e.1) = true ∨ σ (2 * e.2) = true)) ∨
        (e.1 ≠ i ∧ e.2 = i ∧ σ (2 * e.1) = true) := by
  unfold lit3
  by_cases h1 : e.1 = i
  · simp [h1, litEval]
  · by_cases h2 : e.2 = i
    · simp [h1, h2, litEval]
    · simp [h1, h2, litEval, hodd]

theorem dv_cl (σ : ℕ → Bool) (hodd : ∀ j, σ (2 * j + 1) = false) (E : List (ℕ × ℕ))
    (n i : ℕ) (hi : i ≠ n) :
    clauseEval σ (domCl E n i) = true ↔ σ (2 * i) = true ∨ ∃ e ∈ E,
      (e.1 = i ∧ (σ (2 * e.1) = true ∨ σ (2 * e.2) = true)) ∨
        (e.1 ≠ i ∧ e.2 = i ∧ σ (2 * e.1) = true) := by
  have h1 : litEval σ (true, 1) = false := by
    have := hodd 0
    simpa [litEval] using this
  unfold domCl clauseEval
  simp only [hi, ↓reduceIte]
  rw [List.any_cons, List.any_append, List.any_flatMap, Bool.or_eq_true,
    Bool.or_eq_true, List.any_eq_true]
  simp only [dv_lit3 σ hodd, List.any_cons, List.any_nil, h1, Bool.or_false]
  simp [litEval]

theorem dv_cl_last (σ : ℕ → Bool) (E : List (ℕ × ℕ)) (n : ℕ) :
    clauseEval σ (domCl E n n) = true := by
  unfold domCl clauseEval
  cases h : σ 0 <;> simp [litEval, h]

theorem dv_cnf (σ : ℕ → Bool) (hodd : ∀ j, σ (2 * j + 1) = false) (E : List (ℕ × ℕ)) (n : ℕ) :
    cnfEval σ (domCnf E n) = true ↔ ∀ i < n, σ (2 * i) = true ∨ ∃ e ∈ E,
      (e.1 = i ∧ (σ (2 * e.1) = true ∨ σ (2 * e.2) = true)) ∨
        (e.1 ≠ i ∧ e.2 = i ∧ σ (2 * e.1) = true) := by
  unfold domCnf cnfEval
  rw [List.all_map, List.all_eq_true]
  constructor
  · intro h i hi
    exact (dv_cl σ hodd E n i hi.ne).1 (h i (List.mem_range.2 (by omega)))
  · intro h i hi
    by_cases e : i = n
    · subst e
      exact dv_cl_last σ E i
    · exact (dv_cl σ hodd E n i e).2 (h i (by have := List.mem_range.1 hi; omega))

/-! ### Correctness -/

theorem dv_correct
    (hspec : ∀ x : List Bool, ∃ E' : List (ℕ × ℕ),
      decodeCnf (gD x) = domCnf E' (decodeIS x).2.1 ∧
        (E' = (decodeIS x).1 ∨ (decodeIS x).2.1 = 0))
    (x : List Bool) :
    x ∈ DominatingSet ↔ ∃ c : List Bool, c.length ≤ 2 * x.length ∧ vV (x, c) = true := by
  show HasDom (decodeIS x).2.1 (decodeIS x).1 (decodeIS x).2.2 ↔ _
  obtain ⟨E', hE', hE⟩ := hspec x
  have hn : (decodeIS x).2.1 ≤ x.length := vf_decG_le x .e0
  have hV := fun c => dv_V_iff x c
  generalize (decodeIS x).2.1 = n at *
  generalize (decodeIS x).2.2 = k at *
  generalize (decodeIS x).1 = E at *
  constructor
  · rintro ⟨D, ⟨hD1, hD2⟩, hk⟩
    have hget : ∀ j, ((List.range (2 * n)).map
        fun j => decide (j % 2 = 0 ∧ j / 2 ∈ D)).getD j false = true ↔
          j % 2 = 0 ∧ j / 2 ∈ D := by
      intro j
      by_cases hj : j < 2 * n
      · simp [List.getD_eq_getElem?_getD, hj]
      · have : j / 2 ∉ D := fun h => by have := hD1 _ h; omega
        simp [List.getD_eq_getElem?_getD, hj, this]
    have hev : ∀ v, ((List.range (2 * n)).map
        fun j => decide (j % 2 = 0 ∧ j / 2 ∈ D)).getD (2 * v) false = true ↔ v ∈ D := by
      intro v
      rw [hget, show 2 * v / 2 = v by omega]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have hodd : ∀ j, ((List.range (2 * n)).map
        fun j => decide (j % 2 = 0 ∧ j / 2 ∈ D)).getD (2 * j + 1) false = false := by
      intro j
      rw [← Bool.not_eq_true, hget]
      omega
    refine ⟨(List.range (2 * n)).map fun j => decide (j % 2 = 0 ∧ j / 2 ∈ D), ?_, ?_⟩
    · rw [List.length_map, List.length_range]
      omega
    · rw [hV, hE']
      refine ⟨?_, hodd, ?_, ?_⟩
      · rw [dv_cnf _ hodd]
        intro i hi
        have hEE : E' = E := by
          rcases hE with h | h
          · exact h
          · omega
        rw [hEE]
        rcases hD2 i hi with h | ⟨e, he, h | h⟩
        · exact Or.inl ((hev i).2 h)
        · exact Or.inr ⟨e, he, Or.inl ⟨h.1, Or.inr ((hev _).2 h.2)⟩⟩
        · by_cases h1 : e.1 = i
          · exact Or.inr ⟨e, he, Or.inl ⟨h1, Or.inl ((hev _).2 h.2)⟩⟩
          · exact Or.inr ⟨e, he, Or.inr ⟨h1, h.1, (hev _).2 h.2⟩⟩
      · rw [List.drop_of_length_le (by simp)]
        simp
      · have h := vf_card ((List.range (2 * n)).map fun j => decide (j % 2 = 0 ∧ j / 2 ∈ D))
          (2 * n)
        rw [List.take_of_length_le (by simp)] at h
        have e : ((Finset.range (2 * n)).filter fun v =>
            ((List.range (2 * n)).map fun j => decide (j % 2 = 0 ∧ j / 2 ∈ D)).getD v false
              = true) = D.image (2 * ·) := by
          ext v
          rw [Finset.mem_filter, hget, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨-, h1, h2⟩
            exact ⟨v / 2, h2, by omega⟩
          · rintro ⟨w, hw, rfl⟩
            have := hD1 w hw
            exact ⟨by omega, by omega, by rw [show 2 * w / 2 = w by omega]; exact hw⟩
        rw [e, Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at h
        rw [← h]
        exact hk
  · rintro ⟨c, -, hc0⟩
    rw [hV, hE'] at hc0
    obtain ⟨h1, hodd, h2, h3⟩ := hc0
    rw [dv_cnf _ hodd] at h1
    have hlt : ∀ j, c.getD j false = true → j < 2 * n := by
      intro j hj
      by_contra hc
      have hjl : j < c.length := by
        by_contra hl
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hj
        simp at hj
      have hm : c[j] ∈ c.drop (2 * n) := by
        rw [List.mem_drop_iff_getElem]
        exact ⟨j - 2 * n, by omega, by congr 1; omega⟩
      have := h2 _ hm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl] at hj
      simp [this] at hj
    have hmem : ∀ v, c.getD (2 * v) false = true →
        v ∈ (Finset.range n).filter fun v => c.getD (2 * v) false = true := by
      intro v hv
      have := hlt _ hv
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hv⟩
    refine ⟨(Finset.range n).filter fun v => c.getD (2 * v) false = true,
      ⟨fun v hv => Finset.mem_range.1 (Finset.mem_filter.1 hv).1, fun i hi => ?_⟩, ?_⟩
    · have hEE : E' = E := by
        rcases hE with h | h
        · exact h
        · omega
      rw [hEE] at h1
      rcases h1 i hi with h | ⟨e, he, ⟨h, h' | h'⟩ | ⟨-, h, h'⟩⟩
      · exact Or.inl (hmem i h)
      · exact Or.inl (h ▸ hmem _ h')
      · exact Or.inr ⟨e, he, Or.inl ⟨h, hmem _ h'⟩⟩
      · exact Or.inr ⟨e, he, Or.inr ⟨h, hmem _ h'⟩⟩
    · have hc := vf_card c c.length
      rw [List.take_length] at hc
      refine le_trans ?_ (hc ▸ h3)
      rw [← Finset.card_image_of_injective _
        (show Function.Injective (2 * · : ℕ → ℕ) from fun a b h => by simpa using h)]
      refine Finset.card_le_card fun j hj => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hj
      have hv' := (Finset.mem_filter.1 hv).2
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hv'⟩
      by_contra hl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hv'
      simp at hv'

end DSet

end

/-! ## Part 6. Soundness of the code format, sanity checks and the assembly -/

section

open Turing Computability

namespace DSet

open ISet CnfS Clq

/-! ### Soundness of the code format -/

/-- Soundness of the code format: the code of `(E, n, k)` is in the language
exactly when the graph `(n, E)` has a dominating set with at most `k`
vertices. -/
theorem encodeIS_mem_dominatingSet (E : List (ℕ × ℕ)) (n k : ℕ) :
    encodeIS E n k ∈ DominatingSet ↔ HasDom n E k := by
  show HasDom (decodeIS (encodeIS E n k)).2.1 (decodeIS (encodeIS E n k)).1
    (decodeIS (encodeIS E n k)).2.2 ↔ _
  rw [decodeIS_encodeIS]

/-! ### The semantics is the standard one -/

/-- `IsDom` says that `D` is a set of vertices below `n` such that every
vertex below `n` is in `D` or adjacent to a member of `D` in the simple graph
on `ℕ` whose edges are the listed pairs. No hypothesis on loops, repeated
edges or out-of-range edges is needed. -/
theorem isDom_iff_simpleGraph (n : ℕ) (E : List (ℕ × ℕ)) (D : Finset ℕ) :
    IsDom n E D ↔ (∀ v ∈ D, v < n) ∧ ∀ v < n, v ∈ D ∨
      ∃ u ∈ D, (SimpleGraph.fromRel fun a b : ℕ => (a, b) ∈ E).Adj v u := by
  unfold IsDom
  refine and_congr_right fun _ => forall₂_congr fun v _ => ?_
  constructor
  · rintro (h | ⟨⟨a, b⟩, he, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩)
    · exact Or.inl h
    · by_cases hab : a = b
      · exact Or.inl (hab ▸ h)
      · exact Or.inr ⟨b, h, (SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, Or.inl he⟩⟩
    · by_cases hab : b = a
      · exact Or.inl (hab ▸ h)
      · exact Or.inr ⟨a, h, (SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, Or.inr he⟩⟩
  · rintro (h | ⟨u, hu, hadj⟩)
    · exact Or.inl h
    · rcases ((SimpleGraph.fromRel_adj _ _ _).1 hadj).2 with h | h
      · exact Or.inr ⟨(v, u), h, Or.inl ⟨rfl, hu⟩⟩
      · exact Or.inr ⟨(u, v), h, Or.inr ⟨rfl, hu⟩⟩

/-- Only the edges with both endpoints below `n` matter. -/
theorem isDom_filter (n : ℕ) (E : List (ℕ × ℕ)) (D : Finset ℕ) :
    IsDom n E D ↔ IsDom n (E.filter fun e => decide (e.1 < n ∧ e.2 < n)) D := by
  unfold IsDom
  refine and_congr_right fun hD => forall₂_congr fun v hv => or_congr_right ?_
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, List.mem_filter.2 ⟨he, ?_⟩, h⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simpa using ⟨hv, hD _ h⟩
    · simpa using ⟨hD _ h, hv⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, (List.mem_filter.1 he).1, h⟩

/-- A loop does not matter. -/
theorem isDom_loop (n u : ℕ) (E : List (ℕ × ℕ)) (D : Finset ℕ) :
    IsDom n ((u, u) :: E) D ↔ IsDom n E D := by
  unfold IsDom
  refine and_congr_right fun _ => forall₂_congr fun v _ => ?_
  constructor
  · rintro (h | ⟨e, he, h⟩)
    · exact Or.inl h
    · rcases List.mem_cons.1 he with rfl | he
      · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact Or.inl h
      · exact Or.inr ⟨e, he, h⟩
  · rintro (h | ⟨e, he, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h⟩

/-! ### Sanity checks -/

/-- The set of all vertices is dominating. -/
theorem hasDom_of_le {n k : ℕ} (E : List (ℕ × ℕ)) (h : n ≤ k) : HasDom n E k :=
  ⟨Finset.range n, ⟨fun _ hv => Finset.mem_range.mp hv,
    fun _ hv => Or.inl (Finset.mem_range.mpr hv)⟩, by rw [Finset.card_range]; exact h⟩

/-- A larger budget is easier to meet. -/
theorem hasDom_mono {n k k' : ℕ} {E : List (ℕ × ℕ)} (h : k ≤ k') :
    HasDom n E k → HasDom n E k' :=
  fun ⟨D, hD, hc⟩ => ⟨D, hD, hc.trans h⟩

/-- Without edges every vertex must be chosen. -/
theorem hasDom_nil (n k : ℕ) : HasDom n [] k ↔ n ≤ k := by
  constructor
  · rintro ⟨D, ⟨-, h⟩, hc⟩
    have hs : Finset.range n ⊆ D := fun v hv => by
      rcases h v (Finset.mem_range.1 hv) with h | ⟨e, he, -⟩
      · exact h
      · exact absurd he List.not_mem_nil
    have := Finset.card_le_card hs
    rw [Finset.card_range] at this
    omega
  · exact hasDom_of_le []

theorem nil_mem_dominatingSet : ([] : List Bool) ∈ DominatingSet :=
  hasDom_of_le _ (Nat.le_refl 0)

/-- The middle vertex of a path with three vertices dominates it. -/
theorem path_mem_dominatingSet : encodeIS [(0, 1), (1, 2)] 3 1 ∈ DominatingSet := by
  rw [encodeIS_mem_dominatingSet]
  refine ⟨{1}, ⟨by simp, fun v hv => ?_⟩, by simp⟩
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
  · exact Or.inr ⟨(0, 1), by simp, Or.inl ⟨rfl, by simp⟩⟩
  · exact Or.inl (by simp)
  · exact Or.inr ⟨(1, 2), by simp, Or.inr ⟨rfl, by simp⟩⟩

/-- Two vertices without an edge are not dominated by one vertex. -/
theorem isolated_notMem_dominatingSet : encodeIS [] 2 1 ∉ DominatingSet := by
  rw [encodeIS_mem_dominatingSet, hasDom_nil]
  omega

/-- Two disjoint edges are not dominated by one vertex. -/
theorem matching_notMem_dominatingSet :
    encodeIS [(0, 1), (2, 3)] 4 1 ∉ DominatingSet := by
  rw [encodeIS_mem_dominatingSet]
  rintro ⟨D, ⟨-, h⟩, hc⟩
  have h1 := Finset.card_le_one.mp hc
  have a := h 0 (by omega)
  have b := h 2 (by omega)
  have a' : 0 ∈ D ∨ 1 ∈ D := by
    rcases a with a | ⟨e, he, a⟩
    · exact Or.inl a
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rcases a with ⟨h0, a⟩ | ⟨h0, a⟩ <;>
        first | exact Or.inl a | exact Or.inr a | exact absurd h0 (by decide)
  have b' : 2 ∈ D ∨ 3 ∈ D := by
    rcases b with b | ⟨e, he, b⟩
    · exact Or.inl b
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rcases b with ⟨h0, b⟩ | ⟨h0, b⟩ <;>
        first | exact Or.inl b | exact Or.inr b | exact absurd h0 (by decide)
  rcases a' with a' | a' <;> rcases b' with b' | b' <;> exact absurd (h1 _ a' _ b') (by decide)

theorem dominatingSet_ne_zero : DominatingSet ≠ (0 : Language Bool) := fun h => by
  have := nil_mem_dominatingSet
  rw [h] at this
  exact this

theorem dominatingSet_ne_top : DominatingSet ≠ (⊤ : Language Bool) := fun h =>
  isolated_notMem_dominatingSet (h ▸ trivial)

/-! ### Correctness of the reduction -/

theorem dsRed_mem (w : List Bool) : w ∈ CnfSat ↔ dsRed w ∈ DominatingSet := by
  obtain ⟨J, hJ, h⟩ := dsRed_spec w
  show Satisfiable (decodeCnf w) ↔ HasDom (decodeIS (dsRed w)).2.1 (decodeIS (dsRed w)).1
    (decodeIS (dsRed w)).2.2
  rw [h, decodeIS_encodeIS]
  exact (graph_correct w.length (decodeCnf w) J (decode_var_lt w) hJ).symm

end DSet

/-! ### The theorems -/

theorem cnfSat_reducible_dominatingSet : PolyTimeReducible CnfSat DominatingSet :=
  ⟨DSet.dsRed, DSet.dsRed_computable, DSet.dsRed_mem⟩

/-- Dominating Set is in NP. -/
theorem inNP_dominatingSet : InNP DominatingSet :=
  ⟨DSet.vV, Polynomial.C 2 * Polynomial.X, DSet.dv_V_computable DSet.gD_computable, fun x => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact DSet.dv_correct DSet.gD_decode x⟩

theorem npHard_dominatingSet : NPHard DominatingSet :=
  npHard_of_reducible npHard_cnfSat cnfSat_reducible_dominatingSet

theorem dominatingSet_npComplete : NPComplete DominatingSet :=
  ⟨inNP_dominatingSet, npHard_dominatingSet⟩

theorem pEqNP_iff_inP_dominatingSet : PEqNP ↔ InP DominatingSet :=
  pEqNP_iff_npComplete_inP dominatingSet_npComplete

theorem threeSat_reducible_dominatingSet : PolyTimeReducible ThreeSat DominatingSet :=
  npHard_dominatingSet ThreeSat inNP_threeSat

theorem vertexCover_reducible_dominatingSet : PolyTimeReducible VertexCover DominatingSet :=
  npHard_dominatingSet VertexCover inNP_vertexCover

theorem dominatingSet_reducible_vertexCover : PolyTimeReducible DominatingSet VertexCover :=
  npHard_vertexCover DominatingSet inNP_dominatingSet

end

#print axioms cnfSat_reducible_dominatingSet
#print axioms inNP_dominatingSet
#print axioms npHard_dominatingSet
#print axioms dominatingSet_npComplete
#print axioms pEqNP_iff_inP_dominatingSet
#print axioms threeSat_reducible_dominatingSet
#print axioms vertexCover_reducible_dominatingSet
#print axioms dominatingSet_reducible_vertexCover
#print axioms DSet.graph_correct
#print axioms DSet.dsRed_spec
#print axioms DSet.dsRed_computable
#print axioms DSet.dsRed_mem
#print axioms DSet.gD_spec
#print axioms DSet.gD_computable
#print axioms DSet.dv_V_computable
#print axioms DSet.dv_correct
#print axioms DSet.encodeIS_mem_dominatingSet
#print axioms DSet.isDom_iff_simpleGraph
#print axioms DSet.isDom_filter
#print axioms DSet.isDom_loop
#print axioms DSet.hasDom_nil
#print axioms DSet.dominatingSet_ne_zero
#print axioms DSet.dominatingSet_ne_top

end PvsNpCertificates
