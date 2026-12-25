# Independent audit of `Clique.lean` (Clique is NP-complete)

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:

- [`Clique.lean`](../../formalization/PvsNpCertificates/Clique.lean)
  (2070 lines, SHA-256 `9c1bd671…21993714`), at commit `c721500`, clean
  working tree;
- its description in `docs/PROGRESS.md` (section "Clique is NP-complete"),
  `docs/LEAN_VERIFICATION.md`, `docs/GUIDE.md`, `README.md`, and, for
  completeness, `docs/RESEARCH_DIRECTION.md` and the header comment of the
  Lean file.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the languages `ThreeSat`, `IndependentSet` (with its code
`ISet.encodeIS` and decoder `ISet.decodeIS`) and `VertexCover` were audited
earlier ([Independent Set](2026-12-24-independent-set-independent-audit.md),
[Vertex Cover](2026-12-24-vertex-cover-independent-audit.md) and the reports
they cite) and were not re-audited. I only confirmed that this file uses
those same constants.

## Plain-language summary

The file claims a Lean proof that the Clique problem (does a graph have `k`
vertices that are pairwise joined by edges?) is NP-complete for this
repository's definitions. The Lean kernel accepted the file. This audit
checked what the kernel cannot: that the theorems say what the prose says,
that the language deserves the name "Clique", that the reduction is a genuine
and correct transformation in both directions, that membership in NP and
hardness do not depend on each other, and that the documents are accurate.

Outcome: **the theorems are as claimed and I found no flaw in them.** The
semantic definition is the textbook one for every edge list, with no
hypothesis on loops. The reduction is one fixed string transformation per
direction, proved to output exactly the canonical code of the transformed
instance for every bitstring. There is no defect of high or medium severity.
There are five low-severity documentation and evidence points (section 7):
a stale status line, one imprecise sentence ("wrong for `k ≤ 1`" should be
"wrong for `k = 1`", and only in one direction), an incomplete list of
conventions for ill-formed strings, stale header comments in two older Lean
files, and three load-bearing lemmas without their own axiom line.

This is classical material (Karp 1972). It says nothing about whether Clique
is in P, and nothing about P versus NP.

## Verification level

| Item | Level |
| --- | --- |
| The theorems of `Clique.lean` | kernel-checked (recompiled by me; output identical to the stored evidence) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| My re-derivation of the two transformations (section 3) | informal argument; the formal counterparts are `Clq.hasIndepSet_iff_hasClique_cg` and `Clq.hasClique_iff_hasIndepSet_cg` |
| Exhaustive comparison of `cgRed` with its specification on all 4095 bitstrings of length at most 11, and of the two pure equivalences on all 66 066 edge lists over `0..n` for `n ≤ 3` | numerical exploration by `#eval`, not proof (the general statements are kernel-checked in the file) |
| That hardness transfers to a strict code format (canonical codes, loop-free, all edges in range) | informal consequence of `Clq.cgRed_spec`, `Clq.mem_cgE` and `Clq.cgE_loopless`; not formalized as a statement |
| That the unary and binary encodings give polynomially equivalent problems | informal argument, not formalized (same as for Independent Set) |

I did not read tactic bodies line by line, did not run `lakew build`, the
replay script or the bootstrap, changed no Git state, used no network, and
edited no existing file. Scratch files were kept outside the repository and
are not part of it; the commands and results are reproduced here.

Replay:

```sh
cd formalization && ./lakew env lean PvsNpCertificates/Clique.lean
```

## 1. Exact statements

Printed with `pp.fullNames` (prefix `PvsNpCertificates.` dropped here):

```text
clique_npComplete : NPComplete Clique
independentSet_reducible_clique : PolyTimeReducible IndependentSet Clique
clique_reducible_independentSet : PolyTimeReducible Clique IndependentSet
threeSat_reducible_clique : PolyTimeReducible ThreeSat Clique
vertexCover_reducible_clique : PolyTimeReducible VertexCover Clique
clique_reducible_vertexCover : PolyTimeReducible Clique VertexCover
inNP_clique : InNP Clique
npHard_clique : NPHard Clique
pEqNP_iff_inP_clique : PEqNP ↔ InP Clique

Clq.hasIndepSet_iff_hasClique_cg : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ),
  ISet.HasIndepSet n E k ↔ Clq.HasClique (n + 1) (Clq.cgE false n E) (k + 1)
Clq.hasClique_iff_hasIndepSet_cg : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ),
  Clq.HasClique n E k ↔ ISet.HasIndepSet (n + 1) (Clq.cgE true n E) (k + 1)
Clq.cgRed_spec : ∀ (dir : Bool) (w : List Bool),
  Clq.cgRed dir w =
    ISet.encodeIS (Clq.cgE dir (ISet.decodeIS w).2.1 (ISet.decodeIS w).1)
      ((ISet.decodeIS w).2.1 + 1) ((ISet.decodeIS w).2.2 + 1)
Clq.cgRed_encodeIS : ∀ (dir : Bool) (E : List (ℕ × ℕ)) (n k : ℕ),
  Clq.cgRed dir (ISet.encodeIS E n k) = ISet.encodeIS (Clq.cgE dir n E) (n + 1) (k + 1)
Clq.cgRed_computable : ∀ (dir : Bool),
  Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits (Clq.cgRed dir))
Clq.cgRed_mem_clique : ∀ (w : List Bool),
  w ∈ IndependentSet ↔ Clq.cgRed false w ∈ Clique
Clq.cgRed_mem_independentSet : ∀ (w : List Bool),
  w ∈ Clique ↔ Clq.cgRed true w ∈ IndependentSet
Clq.encodeIS_mem_clique : ∀ (E : List (ℕ × ℕ)) (n k : ℕ),
  ISet.encodeIS E n k ∈ Clique ↔ Clq.HasClique n E k
Clq.isClq_iff_simpleGraph : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ),
  Clq.IsClq n E S ↔ (∀ v ∈ S, v < n) ∧ (SimpleGraph.fromRel fun a b => (a, b) ∈ E).IsClique ↑S
Clq.hasClique_iff_isNClique : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ),
  Clq.HasClique n E k ↔
    ∃ S, (∀ v ∈ S, v < n) ∧ (SimpleGraph.fromRel fun a b => (a, b) ∈ E).IsNClique k S
Clq.hasClique_iff_card_eq : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ),
  Clq.HasClique n E k ↔ ∃ S, Clq.IsClq n E S ∧ S.card = k
Clq.isClq_iff_isIndep_of_compl : ∀ {n : ℕ} {E E' : List (ℕ × ℕ)} (S : Finset ℕ),
  (∀ (u v : ℕ), u < n → v < n → ((u, v) ∈ E' ↔ u ≠ v ∧ (u, v) ∉ E ∧ (v, u) ∉ E)) →
    (Clq.IsClq n E S ↔ ISet.IsIndep n E' S)
Clq.isClq_congr : ∀ {n : ℕ} {E E' : List (ℕ × ℕ)} (S : Finset ℕ),
  (∀ (u v : ℕ), u < n → v < n → u ≠ v → ((u, v) ∈ E ∨ (v, u) ∈ E ↔ (u, v) ∈ E' ∨ (v, u) ∈ E')) →
    (Clq.IsClq n E S ↔ Clq.IsClq n E' S)
Clq.isClq_filter : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ),
  Clq.IsClq n E S ↔ Clq.IsClq n (E.filter fun e => decide (e.1 ≠ e.2 ∧ e.1 < n ∧ e.2 < n)) S
Clq.mem_cgE : ∀ (dir : Bool) (n : ℕ) (E : List (ℕ × ℕ)) (x y : ℕ),
  (x, y) ∈ Clq.cgE dir n E ↔ y ≤ n ∧ Clq.pairOk dir E x y = true
Clq.cg_pairOk : ∀ (dir : Bool) (E : List (ℕ × ℕ)) (x y : ℕ),
  Clq.pairOk dir E x y = true ↔
    x < y ∧ (dir = true → x ≠ 0) ∧ ∀ e ∈ E, ¬Clq.edgeBad dir x y e = true
Clq.cgE_loopless : ∀ (dir : Bool) (n : ℕ) (E : List (ℕ × ℕ)), ∀ e ∈ Clq.cgE dir n E, e.1 ≠ e.2
Clq.hasClique_zero : ∀ (n : ℕ) (E : List (ℕ × ℕ)), Clq.HasClique n E 0
Clq.hasClique_mono : ∀ {n k k' : ℕ} {E : List (ℕ × ℕ)}, k ≤ k' → Clq.HasClique n E k' → Clq.HasClique n E k
Clq.not_hasClique_of_lt : ∀ {n k : ℕ} (E : List (ℕ × ℕ)), n < k → ¬Clq.HasClique n E k
Clq.hasClique_one : ∀ {n : ℕ} (E : List (ℕ × ℕ)), 0 < n → Clq.HasClique n E 1
Clq.nil_mem_clique : [] ∈ Clique
Clq.triangle_mem_clique : ISet.encodeIS [(0, 1), (1, 2), (0, 2)] 3 3 ∈ Clique
Clq.path_notMem_clique : ISet.encodeIS [(0, 1), (1, 2)] 3 3 ∉ Clique
Clq.loop_notMem_clique : ISet.encodeIS [(0, 0), (1, 1)] 2 2 ∉ Clique
Clq.clique_ne_zero : Clique ≠ 0
Clq.clique_ne_top : Clique ≠ ⊤
```

Definitions, as printed:

```text
def Clq.IsClq : ℕ → List (ℕ × ℕ) → Finset ℕ → Prop :=
  fun n E S => (∀ v ∈ S, v < n) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (u, v) ∈ E ∨ (v, u) ∈ E
def Clq.HasClique : ℕ → List (ℕ × ℕ) → ℕ → Prop :=
  fun n E k => ∃ S, Clq.IsClq n E S ∧ k ≤ S.card
def Clique : Language Bool :=
  {w | Clq.HasClique (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}
def Clq.edgeBad : Bool → ℕ → ℕ → ℕ × ℕ → Bool :=
  fun dir x y e =>
    if dir = true then decide (e.1 + 1 = x) && decide (e.2 + 1 = y) || decide (e.1 + 1 = y) && decide (e.2 + 1 = x)
    else (decide (e.1 + 1 = x) || decide (e.1 + 1 = y)) && (decide (e.2 + 1 = x) || decide (e.2 + 1 = y))
def Clq.pairOk : Bool → List (ℕ × ℕ) → ℕ → ℕ → Bool :=
  fun dir E x y => decide (x < y) && (!dir || decide (x ≠ 0)) && !E.any (Clq.edgeBad dir x y)
def Clq.cgE : Bool → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) :=
  fun dir n E => (List.range (n + 1)).flatMap fun y => (List.range (n + 1)).flatMap fun x =>
    if Clq.pairOk dir E x y = true then [(x, y)] else []
def Clq.cgRed : Bool → List Bool → List Bool :=
  fun dir w =>
    Universal.trRun (Clq.cδ dir) (fun x => []) (Clq.CP.E, false, false, false)
      (Clq.roundF Clq.tk1 Clq.sel1 (Clq.roundF Clq.tk0 Clq.sel0 (Universal.trRun Clq.t0δ Clq.t0Fin Clq.Q0.s0 w)))
```

Findings.

- The nine headline theorems have no hypotheses, no implicit arguments and
  no instance arguments.
- `NPComplete`, `NPHard`, `PolyTimeReducible`, `InNP`, `InP`, `PEqNP`,
  `IndependentSet`, `VertexCover` and `ThreeSat` print as the existing
  definitions (`Statement.lean`, `Composition.lean`, `IndependentSet.lean`,
  `VertexCover.lean`, `CnfSat.lean`). A scan of the module's constants shows
  that it declares, outside the namespace `Clq`, exactly the language
  `Clique` and the nine theorems (plus one automatically generated equation
  lemma `CSat.repFun.eq_1`, which is harmless). Nothing is shadowed.
- `Clique` uses exactly `ISet.decodeIS`; only `HasIndepSet` is replaced by
  `HasClique`.
- `Clq.cgRed_spec` is an **equality of strings** for every `dir` and every
  bitstring `w`, with no well-formedness condition. This is stronger than
  the corresponding statement for Vertex Cover (which is about decoded
  values with an exceptional case).
- `Clq.cgRed_mem_clique` and `Clq.cgRed_mem_independentSet` are stated for
  **all** bitstrings.
- `Clq.cgRed_computable` is
  `Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (cgRed dir))` for
  each `dir`, the exact shape `PolyTimeReducible` asks for.
- Hypotheses elsewhere: only those visible above (`isClq_congr`,
  `isClq_iff_isIndep_of_compl`, the sanity lemmas). The two Mathlib bridges
  have none; see section 2.

## 2. Is this really Clique?

**Semantics.** A graph is a number `n` and a list of pairs `E`.
`IsClq n E S` says every element of `S` is below `n` and any two *distinct*
elements of `S` are joined by a listed pair in one of the two orientations.
`HasClique n E k` asks for such an `S` with at least `k` elements. This is
the textbook decision problem. Points checked:

- "At least `k`" and "exactly `k`" are equivalent, because a subset of a
  clique is a clique (`Clq.hasClique_iff_card_eq`, no side condition).
- The quantifier is over distinct `u`, `v`, so a single vertex is a clique
  whether or not it has a loop, and the empty set is a clique.
- The requirement `∀ v ∈ S, v < n` is present. Without it an instance could
  use names that are not vertices. In particular an edge to an out-of-range
  vertex cannot help: both members must be below `n`.

**Hand-built instances** (kernel-checked in scratch through
`Clq.encodeIS_mem_clique` and a decidable reformulation over subsets of
`range n`, itself proved equivalent to `HasClique`):

| Graph | `k` | Result |
| --- | --- | --- |
| one vertex, no edge | 1 | member |
| no vertex | 0 / 1 | member / not a member |
| one edge on 2 vertices, listed as `(0,1)` or as `(1,0)` | 2 | member |
| two isolated vertices | 1 / 2 | member / not a member |
| triangle | 3 / 4 | member / not a member |
| path on 3 vertices | 2 / 3 | member / not a member |
| K4 minus the edge `{2,3}` | 3 / 4 | member / not a member |
| K4 (one edge listed reversed) | 4 | member |
| edge `(0,2)` on 2 vertices (out of range) | 2 | not a member |
| edges `(0,2),(1,2)` on 2 vertices | 2 | not a member |
| edges `(0,2),(1,2),(0,1)` on 2 vertices | 3 | not a member |
| the same three edges on 3 vertices | 3 | member |
| loop `(0,0)` on 1 vertex | 1 / 2 | member / not a member |
| loops `(0,0),(1,1)` on 2 vertices | 2 | not a member |
| edges `(0,1),(1,0),(0,1)` on 2 vertices | 2 / 3 | member / not a member |

All agree with the textbook answers. The out-of-range rows confirm that a
listed pair with an endpoint `≥ n` never counts.

**Decoder on ill-formed strings** (kernel-checked by `decide`; `T`/`F` for
`true`/`false`):

| String | Decoded `(E, n, k)` | In `Clique`? |
| --- | --- | --- |
| empty | `([], 0, 0)` | yes (`Clq.nil_mem_clique`) |
| `T` (cut inside an edge) | `([], 0, 0)` | yes |
| `TTFT` (cut inside the second endpoint) | `([], 0, 0)` | yes |
| `TFTF TT` (cut inside a second edge) | `([(0,1)], 0, 0)` | yes |
| `F`, `FF` | `([], 0, 0)` | yes |
| `TFTF F T` (cut inside `n`) | `([(0,1)], 1, 0)` | yes |
| `TFTF F TT` (cut inside `n`) | `([(0,1)], 2, 0)` | yes |
| `TFTF F TT F` (no `k`) | `([(0,1)], 2, 0)` | yes |
| `TFTF F TT F TT` = `encodeIS [(0,1)] 2 2` | `([(0,1)], 2, 2)` | yes |
| the previous string `++ FTT` (trailing bits) | `([(0,1)], 2, 2)` | yes |
| `encodeIS [(0,1)] 2 2 ++ T` | `([(0,1)], 2, 3)` | **no** |
| `FFT` | `([], 0, 1)` | **no** |

Consequences, compared with the two neighbouring languages:

- Every string whose decoded `k` is `0` is a member (`Clq.hasClique_zero`;
  kernel-checked as a general scratch lemma). That covers every string that
  ends inside the edge list, inside the run for `n`, or before the run for
  `k`. This is the same as for Independent Set and **different from Vertex
  Cover**, where a string that ends before the run for `k` is a member only
  if no listed edge has both endpoints in range.
- A `true` appended to a code raises `k` by one, which can only turn a
  member into a non-member (`Clq.hasClique_mono`). Same as Independent Set,
  the opposite of Vertex Cover.
- Every instance with `k > n` is a non-member (`Clq.not_hasClique_of_lt`),
  as for Independent Set.
- One difference from Independent Set: every instance with `n ≥ 1` and
  `k ≤ 1` is a member whatever the edge list (`Clq.hasClique_one`), whereas
  for Independent Set a graph in which every vertex carries a loop has no
  independent set of size 1.

**Non-standard conventions, each assessed.**

| Convention | Assessment |
| --- | --- |
| A listed pair with an endpoint `≥ n` is allowed in a code and never joins anything | Acceptable and cannot trivialise the problem: such a pair could matter only if a clique could contain a vertex `≥ n`, which `IsClq` forbids. `Clq.isClq_filter` proves that deleting loops and out-of-range pairs changes no clique. Hardness is not obtained by hiding edges out of range: every pair of `cgE dir n E` satisfies `x < y ≤ n` (`Clq.mem_cgE`), so the images of both reductions are loop-free with all edges in range. |
| A loop `(u, u)` is allowed and has no effect | The standard reading for cliques (a clique condition concerns distinct vertices). It differs from Independent Set, where a loop forbids its vertex; the file states this and the reduction handles it (section 3). |
| Repeated pairs and both orientations allowed | Harmless; the condition is "some listed pair in either orientation". |
| `HasClique` asks for at least `k` | Equivalent to exactly `k` (`Clq.hasClique_iff_card_eq`). |
| All numbers in unary | Same assessment as for Independent Set: not a number problem; `k > n` is a no-instance regardless, so a unary `k` costs nothing for the interesting range. Informal; the binary variant is not formalized and the documents say so. |
| Total decoder; an ill-formed string is a member or not by its decoded instance | Legitimate for a total encoding, the same style as the earlier languages. Exact consequences are in the table and list above. |

**The bridges to Mathlib.** `SimpleGraph.IsClique G s` is `s.Pairwise G.Adj`
and `IsNClique G k s` is `IsClique` together with `s.card = k` (printed in
scratch). `SimpleGraph.fromRel r` has `Adj v w ↔ v ≠ w ∧ (r v w ∨ r w v)`.
So `Clq.isClq_iff_simpleGraph` says: `IsClq n E S` holds exactly when all
elements of `S` are below `n` and `S` is a clique, in Mathlib's sense, of
the simple graph on `ℕ` whose edges are the listed pairs, symmetrised and
with the diagonal removed. `Clq.hasClique_iff_isNClique` is the
decision-level version with "exactly `k`". Both are fair. Remarks:

- No loop-freeness hypothesis is needed and none is assumed, unlike the
  bridges for Independent Set and Vertex Cover. This is correct, because
  both sides ignore loops.
- The graph lives on the vertex type `ℕ` and contains the out-of-range
  pairs as edges; the restriction to `0..n-1` is carried by the condition
  on `S`. This is the same as cliques of the induced graph on `0..n-1`. It
  is not stated for a graph on `Fin n`; a possible addition, not a defect.
- `hasClique_iff_isNClique` is a bridge for the decision problem, which the
  Vertex Cover file did not have.

Judgement: `Clique` is the Clique decision problem in the total,
self-delimiting, unary encoding of `IndependentSet`, with error cases
resolved by the decoder. The name is fair, and the semantics needs fewer
caveats than those of the two neighbouring languages.

## 3. Is the reduction genuine and correct?

**What is in the file.** `cgE dir n E` lists pairs `(x, y)` with
`x < y ≤ n` on the vertex set `0..n`, where old vertex `v` is `v + 1` and
`0` is new (`Clq.mem_cgE`, `Clq.cg_pairOk`):

- `dir = false`: the pair is listed unless some `e ∈ E` has both `e.1 + 1`
  and `e.2 + 1` in `{x, y}`;
- `dir = true`: the pair is listed if `x ≠ 0` and no `e ∈ E` has
  `(e.1 + 1, e.2 + 1)` equal to `(x, y)` or `(y, x)`.

The instance map is `(E, n, k) ↦ (cgE dir n E, n + 1, k + 1)`. It is a
function of the instance only; it cannot depend on the answer.

**Independent derivation.** Write `α` for the largest size of an independent
set in the sense of `ISet.IsIndep` (members below `n`; no listed pair with
both entries in the set, so a looped vertex is excluded and out-of-range
pairs are vacuous) and `ω` for the largest size of a clique in the sense of
`IsClq`.

*Independent Set to Clique (`dir = false`).* Let `G = (n, E)` and
`G' = (n + 1, cgE false n E)`. Claim: `ω(G') = α(G) + 1`, hence
`α(G) ≥ k ⟺ ω(G') ≥ k + 1` for every `k`.

- `≥`: if `S` is independent in `G`, put `S' = {0} ∪ (S + 1)`. Take `a < b`
  in `S'`. If some `e ∈ E` had both raised endpoints in `{a, b}`, neither
  raised endpoint is `0`, so both `e.1` and `e.2` are in `S`, contradicting
  independence (this includes a loop at a member of `S`). So `(a, b)` is
  listed, `S'` is a clique, and `|S'| = |S| + 1`.
- `≤`: let `T` be a clique of `G'` with `|T| ≥ 2` and put
  `S = {v < n : v + 1 ∈ T}`, so `|S| ≥ |T| − 1`. If `e ∈ E` has
  `e.1, e.2 ∈ S` and `e.1 ≠ e.2`, the pair `{e.1 + 1, e.2 + 1}` lies in `T`
  and is excluded by `e`: contradiction. If `e` is a loop at `u ∈ S`, take
  any other `z ∈ T`; the pair `{z, u + 1}` contains both raised endpoints
  of `e` and is excluded: contradiction. So `S` is independent. If
  `|T| ≤ 1` the bound `|T| − 1 ≤ 0 ≤ α(G)` is trivial. (This is where the
  new vertex and the `+ 1` matter: a one-element clique of `G'` proves
  nothing about `G`, and that is harmless only because the target is
  `k + 1 ≥ 1` with `k = 0` being a yes-instance of Independent Set.)
- Special cases. Loops: a looped vertex `u` gives an `e` with both raised
  endpoints equal to `u + 1`, which excludes every pair containing `u + 1`,
  so `u + 1` is isolated in `G'`, as the documents say. Out-of-range pairs:
  if `e.1 ≥ n` then `e.1 + 1 > n ≥ y > x`, so `e` excludes nothing.
  `n = 0`: `G'` is one vertex, `ω = 1 = α + 1`. `k = 0`: both sides true.
  `k = 1`: `α ≥ 1` iff some vertex has no loop iff `0` has a neighbour in
  `G'` iff `ω(G') ≥ 2`. `k > n`: both sides false (`ω(G') ≤ n + 1 < k + 1`).

*Clique to Independent Set (`dir = true`).* Let `G'' = (n + 1, cgE true n E)`.
It is loop-free with all pairs in range, the vertex `0` is isolated, and two
distinct vertices `x, y ≥ 1` are adjacent in `G''` exactly when `x − 1` and
`y − 1` are not joined in `G` (in either orientation). So a set
`T ⊆ {0..n}` is independent in `G''` exactly when `(T ∖ {0}) − 1` is a
clique of `G`, and `0` can always be added. Hence `α(G'') = ω(G) + 1` and
`ω(G) ≥ k ⟺ α(G'') ≥ k + 1` for every `k`. Special cases: loops in `E`
would need `x = y`, impossible with `x < y`, so they are ignored, as in
`IsClq`; out-of-range pairs cannot equal a pair with `y ≤ n`; `n = 0` gives
one isolated vertex, `α = 1 = ω + 1`; `k > n` false on both sides.

Both derivations agree with the formal statements, which have no side
conditions.

*Why not the complement on the same vertex set?* With the same rule on the
vertices `0..n-1` one gets `ω = max(α, 1)` when `n ≥ 1` (a looped vertex is
isolated, but an isolated vertex is still a clique of size 1). So the plain
complement fails for Independent Set to Clique exactly at `k = 1`, on
graphs in which every vertex carries a loop: kernel-checked scratch example
`¬ HasIndepSet 1 [(0,0)] 1` while `HasClique 1 [] 1`. It is correct at
`k = 0` and for `k ≥ 2`, and it is correct for every `k` in the direction
Clique to Independent Set. The documents say "wrong for `k ≤ 1`"; see D2.

**The machine side.** `cgRed dir w` is, as printed above, a transducer run
(`t0δ`/`t0Fin`), two applications of `roundF`, and a transducer run
(`cδ dir`). `roundF` is `trRun ∘ absF ∘ trRun ∘ CSat.repFun`. All four
building blocks (`Universal.trRun`, `CSat.repFun` of `CircuitSat.lean`,
`CnfS.absF` of `CnfSat.lean`) and their computability theorems
(`Universal.transducerComputable`, `CSat.repComputable`,
`CnfS.absComputable`) predate the file; `cgRed_computable` only composes
them with `compComputableInPolyTime` and `CSat.computable_congr`. The new
objects are finite transition tables and their correctness proofs. "No new
Turing machine was written" is accurate in that sense. The only difference
between the two directions is the Boolean passed to the last transducer.

`cgRed_spec` then gives the string identity for every `w`. Note what it
implies about ill-formed input: the output is *always* a canonical code.
If `w` ends inside the edge list the reader closes the unfinished edge, but
then `n = 0` and `cgE dir 0 _ = []` (`Clq.cgE_zero`), so the possibly
different edge list does not show (`Clq.reader_spec` has exactly this
disjunction).

**Concrete evaluations** (scratch `#eval`; exploration only). In every row
the output string equals `encodeIS (cgE dir n E) (n + 1) (k + 1)` for the
decoded `(E, n, k)`.

| Input | Decoded input | Decoded `cgRed false` | Decoded `cgRed true` |
| --- | --- | --- | --- |
| empty | `([], 0, 0)` | `([], 1, 1)` (string `FTFT`) | `([], 1, 1)` (string `FTFT`) |
| `T`; `TTFT`; `F` | `([], 0, 0)` | `([], 1, 1)` | `([], 1, 1)` |
| `TFTF TT` | `([(0,1)], 0, 0)` | `([], 1, 1)` | `([], 1, 1)` |
| `FFT` | `([], 0, 1)` | `([], 1, 2)` | `([], 1, 2)` |
| `TFTF F T` | `([(0,1)], 1, 0)` | `([(0,1)], 2, 1)` | `([], 2, 1)` |
| `TFTF F TT`; `TFTF F TT F` | `([(0,1)], 2, 0)` | `([(0,1),(0,2)], 3, 1)` | `([], 3, 1)` |
| `encodeIS [(0,1)] 2 2` | | `([(0,1),(0,2)], 3, 3)` | `([], 3, 3)` |
| the same `++ FTTFT` | `([(0,1)], 2, 2)` | `([(0,1),(0,2)], 3, 3)` | `([], 3, 3)` |
| the same `++ T` | `([(0,1)], 2, 3)` | `([(0,1),(0,2)], 3, 4)` | `([], 3, 4)` |
| triangle, `n = 3`, `k = 3` | | `([(0,1),(0,2),(0,3)], 4, 4)` | `([], 4, 4)` |
| path `(0,1),(1,2)`, `n = 3`, `k = 3` | | `([(0,1),(0,2),(0,3),(1,3)], 4, 4)` | `([(1,3)], 4, 4)` |
| loops `(0,0),(1,1)`, `n = 2`, `k = 1` | | `([], 3, 2)` (all isolated) | `([(1,2)], 3, 2)` |
| `(0,7),(3,3),(1,0),(1,0)`, `n = 3`, `k = 5` | | `([(0,1),(0,2),(0,3),(1,3),(2,3)], 4, 6)` | `([(1,3),(2,3)], 4, 6)` |
| `encodeIS [] 0 3` | | `([], 1, 4)` | `([], 1, 4)` |
| `encodeIS [] 3 0` | | all six pairs on `0..3`, `4`, `1` | `([(1,2),(1,3),(2,3)], 4, 1)` |
| K4 minus `{2,3}`, `n = 4`, `k = 3` | | `([(0,1),(0,2),(0,3),(0,4),(3,4)], 5, 4)` | `([(3,4)], 5, 4)` |
| `cgRed true (cgRed false (encodeIS [(0,1)] 2 1))` | | | `([(2,3)], 4, 3)` |

Each row matches the hand computation (for example, in the row with
`(0,7),(3,3),(1,0),(1,0)` only the edge `{0,1}` is in range, so for
`dir = false` exactly the pair `{1,2}` is missing, and for `dir = true`
exactly the pairs `{1,3}`, `{2,3}` are listed).

Exhaustive checks by `#eval` (exploration): for all 4095 bitstrings of
length at most 11 and both directions, `cgRed dir w` equals the string
required by `cgRed_spec` (0 mismatches). Independently of the file's
predicates, with my own Boolean brute-force `α` and `ω`: for `n = 0, 1, 2, 3`
and all `2, 16, 512, 65536` edge lists that are sublists of the pairs over
`0..n` (so with loops, both orientations and out-of-range endpoints),
`ω(n + 1, cgE false n E) = α(n, E) + 1` and
`α(n + 1, cgE true n E) = ω(n, E) + 1` (0 mismatches). Also kernel-checked
by `decide`: `cgE false 2 [(0,1)] = [(0,1),(0,2)]`, `cgE true 2 [(0,1)] = []`,
`cgE true 2 [] = [(1,2)]`, `cgE false 1 [(0,0)] = []`.

Output length is quadratic in `n` (for example the 37-bit code of K4 minus
an edge with `k = 3` gives 43 bits for `dir = false`, and `encodeIS [] 6 3`
gives 163 bits for `dir = true`), as expected for a complement.

Side observation, not a defect: because the output is always a canonical,
loop-free code with all edges in range, the reduction from Independent Set
also shows hardness of Clique restricted to such strict codes. This is not
stated as a theorem.

## 4. No circularity between membership and hardness

```text
npHard_clique := npHard_of_reducible npHard_independentSet independentSet_reducible_clique
inNP_clique   := inNP_of_reducible clique_reducible_independentSet inNP_independentSet
independentSet_reducible_clique := ⟨Clq.cgRed false, Clq.cgRed_computable false, Clq.cgRed_mem_clique⟩
clique_reducible_independentSet := ⟨Clq.cgRed true, Clq.cgRed_computable true, Clq.cgRed_mem_independentSet⟩
```

(printed proof terms). `npHard_independentSet` and `inNP_independentSet`
are theorems of `IndependentSet.lean`, which is imported (through
`VertexCover.lean`) and cannot depend on `Clique.lean`.
`npHard_of_reducible` (`ReductionSanity.lean`), `inNP_of_reducible`
(`Closure.lean`), `polyTimeReducible_trans` and `pEqNP_iff_npComplete_inP`
(`Composition.lean`) predate the file. The two membership theorems are
`cgRed_spec` plus the soundness of the code plus one pure equivalence each;
none mentions `InNP` or `NPHard`. There is no circularity. The verifier for
Clique is the Independent Set verifier applied to `cgRed true w`, as the
header says. The reductions to and from Vertex Cover are compositions with
the two reductions of `VertexCover.lean`.

## 5. Hole search

Text search of the file for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `infix`, `#eval`, `partial`, `decreasing_by`,
`termination_by`, `import all`, `local`, `scoped`, `private`, `attribute`,
`noncomputable`: no hit outside prose (the words "instance" and "class" in
comments) and the declarations listed below. The imports are
`PvsNpCertificates.VertexCover`, `Mathlib.Combinatorics.SimpleGraph.Clique`
and `Mathlib.Tactic`. The only attribute is `@[expose] public section`. The
only commands that are not declarations are the twenty-five `#print axioms`
lines.

Environment scan (scratch metaprogram): the module declares 562 constants,
330 of them theorems; none is an axiom, an opaque constant, or an unsafe or
partial definition; no constant under `PvsNpCertificates` in the whole
environment is an axiom.

The class `Clq.TagCode G` has the fields `idx : G → ℕ`, `dec : ℕ → Option G`,
`bound : ℕ`, `idx_lt : ∀ g, idx g < bound` and
`dec_idx : ∀ g, dec (idx g) = some g`. It is a numbering of a finite tag
type, used to write a tag in unary. It carries two proof fields, and both
must be proved to build an instance; it is not a way to assume anything.
Its two instances are `t0_tagCode` (explicit tables `t0Idx`, `t0Dec` with
the proofs `t0Idx_lt`, `t0Dec_idx`, both by case analysis) and `opt_tagCode`
(built from a given instance, with the proofs `optIdx_lt`, `optDec_idx`).
`cgRed` uses them at the two concrete types `T0` and
`Option (T0 × Fin 4)`. The class appears as an argument only in the generic
lemmas about one round (`round_spec`, `round_computable`, which also takes
`Fintype G`); no headline theorem has an instance argument.

The other instances are `Fintype` instances for the finite state and tag
types (`lt_fintype` through an explicit equivalence with `Option G`;
`tpP_fintype`, `t0_fintype`, `q0_fintype`, `cp_fintype` written out with a
proof that the listed elements are all of them), the derived `DecidableEq`
instances, and the automatic `SizeOf` instances.

## 6. Recompilation and axiom lines

`./lakew env lean PvsNpCertificates/Clique.lean` exited with status 0 and
no warnings. Its output is **byte-identical** to
[`replay-Clique.txt`](../../formalization/evidence/replay-Clique.txt)
(twenty-five lines).

| Declaration | Named in | `#print axioms` line in the file | Axioms |
| --- | --- | --- | --- |
| `clique_npComplete` | PROGRESS, LEAN_VERIFICATION, GUIDE | yes | `propext`, `Classical.choice`, `Quot.sound` |
| `independentSet_reducible_clique` | PROGRESS, LEAN_VERIFICATION | yes | same three |
| `clique_reducible_independentSet`, `pEqNP_iff_inP_clique` | PROGRESS | yes | same three |
| `threeSat_reducible_clique`, `vertexCover_reducible_clique`, `clique_reducible_vertexCover`, `inNP_clique`, `npHard_clique` | file header | yes | same three |
| `Clq.hasIndepSet_iff_hasClique_cg`, `Clq.hasClique_iff_hasIndepSet_cg` | PROGRESS | yes | same three |
| `Clq.cgRed_spec`, `Clq.cgRed_computable` | PROGRESS, LEAN_VERIFICATION (`cgRed_spec`) | yes | same three |
| `Clq.cgRed_encodeIS`, `Clq.round_spec`, `Clq.writer_spec` | file header | yes | same three |
| `Clq.reader_spec` | file header | yes | `propext`, `Quot.sound` |
| `Clq.encodeIS_mem_clique` | LEAN_VERIFICATION | yes | same three |
| `Clq.isClq_iff_simpleGraph`, `Clq.isClq_iff_isIndep_of_compl` | PROGRESS | yes | same three |
| `Clq.hasClique_iff_isNClique`, `Clq.hasClique_iff_card_eq`, `Clq.isClq_filter` | file header | yes | same three |
| `Clq.clique_ne_zero`, `Clq.clique_ne_top` | — | yes | same three |
| `Clq.cgRed_mem_clique` | — | **no** | same three (printed in scratch) |
| `Clq.cgRed_mem_independentSet` | — | **no** | same three (scratch) |
| `Clq.round_computable` | — | **no** | same three (scratch) |
| `Clq.isClq_congr`, `Clq.nil_mem_clique`, `Clq.loop_notMem_clique` | file header | **no** | same three (scratch) |
| `Clq.mem_cgE`, `Clq.cgE_loopless` | file header | **no** | `propext`, `Quot.sound` (scratch) |
| `Clq.triangle_mem_clique`, `Clq.path_notMem_clique`, `Clq.hasClique_zero`, `Clq.hasClique_mono`, `Clq.hasClique_one`, `Clq.not_hasClique_of_lt` | — | **no** | same three (scratch) |

Every theorem named in `docs/PROGRESS.md`, `docs/LEAN_VERIFICATION.md` and
`docs/GUIDE.md` has its axiom line. The declarations without one are used
by a headline theorem that has one, or are leaves, so the stored evidence
covers the load-bearing ones transitively. No axiom other than the three
standard ones of classical Lean with Mathlib appears.

## 7. Defects and document sentences

No defect of high or medium severity. Low-severity points:

**D1 (low, stale status once this report is linked).** `docs/PROGRESS.md`:

> Status: **kernel-checked; headline statements confirmed by the synthesizing
> agent; not yet independently audited.** Classical (Karp 1972).

Replace with:

> Status: **kernel-checked; independently audited**
> ([report](../research/reports/2026-12-24-clique-independent-audit.md)).
> Classical (Karp 1972).

**D2 (low, imprecise reason).** `docs/PROGRESS.md`:

> This is not the textbook complement on
> the same vertex set: the extra vertex and `k + 1` are there because, with
> loops allowed in the code, the plain complement is wrong for `k ≤ 1`.

The plain complement is correct at `k = 0` (both sides are true) and for
`k ≥ 2`; it fails only at `k = 1`, only in the direction from Independent
Set to Clique, and only when every vertex carries a loop (section 3). In
the direction from Clique to Independent Set the plain complement would be
correct; there the extra vertex serves only the machine (the case `n = 0`),
as the file's header says. Replace with:

> This is not the textbook complement on
> the same vertex set. From Independent Set to Clique the plain complement
> is wrong at `k = 1` when every vertex carries a loop (such a graph has no
> independent vertex, but any single vertex is a clique); the extra vertex
> and `k + 1` repair this. From Clique to Independent Set the plain
> complement would be correct, and the same shape is used so that one
> machine serves both directions and the case `n = 0` needs no exception.

The same imprecision is in the header of `Clique.lean` in two places:
"hold for graphs with loops and for `k ≤ 1`" and "(wrong for graphs with
loops when `k ≤ 1`, …)". In both, `k ≤ 1` should read `k = 1`.

**D3 (low, incomplete list of conventions).** `docs/PROGRESS.md`:

> Conventions to know: all numbers in unary and the total decoder of
> Independent Set (a string ending inside the edge list decodes to `n = k = 0`
> and is a member, the empty string included); "at least `k`", proved
> equivalent to "exactly `k`"; loops, orientation, repeated edges and edges
> with an endpoint outside `0..n-1` are irrelevant for cliques.

Not false, but it omits the other ill-formed strings, and the Vertex Cover
section just above states a different behaviour for them, so a reader
cannot tell which applies. Replace with:

> Conventions to know: all numbers in unary and the total decoder of
> Independent Set. Every string whose decoded `k` is `0` is a member: a
> string that ends inside the edge list (it decodes to `n = k = 0`; the
> empty string included), inside the run for `n`, or before the run for `k`.
> This is the behaviour of Independent Set, not that of Vertex Cover. Text
> after a `false` that follows the run for `k` is ignored; a `true` appended
> to a code raises `k` by one and can only turn a member into a non-member.
> Every instance with `k > n` is a non-member, and every instance with
> `n ≥ 1` and `k ≤ 1` is a member. "At least `k`" is proved equivalent to
> "exactly `k`"; loops, orientation, repeated edges and edges with an
> endpoint outside `0..n-1` are irrelevant for cliques (in particular a
> loop does not forbid its vertex, unlike for Independent Set).

**D4 (low, stale comments in older Lean files; already acknowledged).** The
header of `IndependentSet.lean` ("CLIQUE and VERTEX COVER are not formalized
as languages") and the header and one docstring of `VertexCover.lean`
("CLIQUE is not formalized as a language: … no such machine is written
here") are now false. `docs/PROGRESS.md` already says so ("The docstrings
of `IndependentSet.lean` and `VertexCover.lean` predate it and still say
Clique is not formalized"). Correcting the comments changes no proof but
requires regenerating nothing except the files' hashes; do it at the next
edit of those files.

**D5 (low, evidence).** `Clq.cgRed_mem_clique`,
`Clq.cgRed_mem_independentSet` (the two facts the reductions are assembled
from) and `Clq.round_computable` have no `#print axioms` line. Add the three
lines and regenerate the evidence file. Not required for soundness.

**Optional additions, not defects.**

- A bridge for a graph on `Fin n`, or a statement in terms of Mathlib's
  `SimpleGraph.CliqueFree` for the induced graph.
- A corollary recording that the image of `cgRed dir` consists of canonical
  codes that are loop-free with all edges in range (immediate from
  `cgRed_spec`, `mem_cgE`, `cgE_loopless`), which is the precise content of
  "hardness does not rely on the lenient code format".
- `GUIDE.md`, row `Clique`, could add "loops and out-of-range edges are
  irrelevant" for symmetry with the row for Vertex Cover.

**Sentences checked and found accurate.** In `docs/PROGRESS.md`: the gloss
of `Clq.HasClique` ("some set of at least `k` vertices among `0..n-1` in
which every two distinct vertices are joined by a listed edge, in either
orientation"); "using the same code and total decoder as Independent Set";
"Both reductions use one map, `(E, n, k) ↦ (cgE dir n E, n + 1, k + 1)`: old
vertex `v` becomes `v + 1`, a new vertex `0` is added, and `cgE` is an
explicit complement edge list"; "The textbook statement on a common vertex
set is proved for sets only (`Clq.isClq_iff_isIndep_of_compl`)"; "The map is
computed, for every bitstring, by a pipeline of transducers, the repetition
function of `CircuitSat.lean` and the counter machine of `CnfSat.lean`, and
its output is exactly the canonical code (`Clq.cgRed_spec`,
`Clq.cgRed_computable`). No new Turing machine was written."; "The semantics
agrees with Mathlib's `SimpleGraph.IsClique` (`Clq.isClq_iff_simpleGraph`)"
(with the range condition on the set stated separately in the lemma, and no
hypothesis on loops); "This says nothing about whether Clique is in P".
`docs/LEAN_VERIFICATION.md` lists only names, all of which exist with the
stated meaning. `docs/GUIDE.md`, row `Clique`: accurate. `README.md`:
"…Independent Set, Vertex Cover and Clique are NP-complete, in total unary
encodings", with "binary encodings" listed as not established, is accurate.
`docs/RESEARCH_DIRECTION.md` lists Clique among the reductions done. The
header comment of `Clique.lean` matches the code apart from the two
occurrences of `k ≤ 1` noted under D2; in particular its statements that a
looped vertex becomes isolated for `dir = false`, that `0` is isolated for
`dir = true`, that an unfinished last edge can occur only with `n = 0`, and
that a string ending inside the run for `n` has `k = 0` are all correct.

## Unresolved steps and next obligations

- Nothing is unresolved in the proof.
- Not formalized, and stated as such: the binary-encoding variant; a strict
  code format; a bridge to a Mathlib graph on `Fin n`.
- Next concrete step if wanted: the document edits D1 to D3, the comment
  fixes of D2 and D4 in the Lean sources, and the three extra
  `#print axioms` lines of D5 (which change the evidence file).

## Scope and outcome of this review

Scope: statements, definitions, encoding conventions, the mathematical
content of both transformations, the composition of the machine, the
absence of circularity, a hole search including the class `TagCode`, a
recompilation, and the documents. Outcome: no flaw in the Lean development;
no high or medium defect; five low-severity documentation and evidence
points with replacement text. The reviewer did not write or edit the audited
file and had no part in its development.
