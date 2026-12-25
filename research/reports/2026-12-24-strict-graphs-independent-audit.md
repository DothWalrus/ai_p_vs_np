# Independent audit of `StrictGraphs.lean`

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:

- [`StrictGraphs.lean`](../../formalization/PvsNpCertificates/StrictGraphs.lean)
  (1330 lines, SHA-256 `dc733482…affb8807`), at commit `6288b21`, clean
  working tree;
- its description in `docs/PROGRESS.md` (section "Strict-format graph
  problems are NP-complete"), `docs/LEAN_VERIFICATION.md`, `docs/GUIDE.md`,
  `README.md`, and the header comment of the Lean file;
- statements in the earlier sections of `docs/PROGRESS.md` and in the
  [graph-problems synthesis](2026-12-24-graph-problems-synthesis.md) that the
  new file makes out of date.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the five lenient languages, the code `ISet.encodeIS` /
`ISet.decodeIS`, and the maps `Clq.cgRed`, `VCov.vcRed`, `TCol.tcRed`,
`DSet.dsRed` were audited earlier (see the reports linked from the
synthesis). I did not re-audit them; I confirmed that this file uses those
same constants.

## Plain-language summary

The five earlier graph results (Independent Set, Vertex Cover, Clique,
3-Colourability, Dominating Set) are about a forgiving input format: every
bitstring counts as some graph, and edge lists may contain loops and edges
that name non-existent vertices. The new file claims the five problems stay
NP-complete when only properly written inputs count: the string must be
exactly the code of an instance whose edges all join two different existing
vertices. The kernel accepted the file. What a human has to judge is whether
the strict format is what the prose says, and whether the hardness proofs
really land inside it.

Outcome: **the theorems are as claimed and I found no flaw in them. No defect
of high or medium severity.** The strict format is exactly "canonical string
+ all endpoints below `n` + no loop"; I checked the file's recogniser against
my own on all 524 287 bitstrings of length at most 18 (1281 strict codes, no
mismatch). Each of the five hardness proofs uses a map whose every value is
proved to be a strict code and whose correctness is proved for every input;
my own deciders found no mismatch on all short inputs. The double complement
used for 3-Colourability and Dominating Set does break on graphs with a loop
on a vertex (I give kernel-checked counterexamples), the documents say so,
and the two places where it is used are proved loop-free for all inputs.

Four low-severity wording points and a list of sentences elsewhere that are
now out of date are in section 8.

This is classical material. It says nothing about whether P = NP.

## Verification level

| Item | Level |
| --- | --- |
| The 91 theorems of `StrictGraphs.lean` | kernel-checked (recompiled by me; output byte-identical to the stored evidence) |
| That the statements match the prose, and that the format deserves the name "strict" | independently reviewed written judgement (this report), supported by kernel-checked scratch examples |
| 21 membership / non-membership examples for `StrictCode` (section 2) | kernel-checked in scratch (`decide` through `SGr.strictDec_iff`); not in the repository |
| `encodeIS E n k ∈ ThreeColorableStrict ↔ encodeIS E n k' ∈ ThreeColorableStrict` for all `E n k k'` | kernel-checked in scratch |
| Counterexamples for `SGr.simpE` on looped instances (section 4b) | kernel-checked in scratch |
| My re-derivation of `cgE_wf`, of the double complement and of the Vertex Cover chain (section 4) | informal argument; the formal counterparts are `SGr.cgE_wf`, `SGr.mem_simpE`, `SGr.colorable3_simpE`, `SGr.hasDom_simpE`, `SGr.vcRed_encodeIS_eq` |
| `SGr.strictDec` against my recogniser on all 524 287 bitstrings of length ≤ 18 | numerical exploration by `#eval`, not proof |
| The five composite reductions against my own parser and deciders on all short bitstrings (section 4d) | numerical exploration by `#eval`, not proof (the general statements are kernel-checked in the file) |
| A variant with `k` fixed for 3-Colourability, sorted or duplicate-free edge lists, binary numbers, adjacency matrices | not formalized; the documents do not claim them |

I did not read tactic bodies line by line. I read all definitions, all
statements, the header, and the proof terms of `inP_strictCode`,
`SGr.strictDec_iff`, `SGr.inNP_strictInf`, `SGr.npHard_strictInf`, the five
`npHard_…Strict`, `SGr.simpRed_tcRed_mem`, `SGr.simpRed_dsRed_mem`,
`SGr.cgRed_strict`, `SGr.vcRed_cgRed_strict`, `SGr.simpRed_strict`.

Scratch files (outside the repository, session-local, not kept): `S1.lean`
(statements, examples, counterexamples), `S2.lean` (recogniser and the three
complement reductions), `S3a`–`S3e.lean` (double complement, 3-Colourability,
Dominating Set), `S4.lean` (auxiliary statements). Their essential contents
are reproduced below.

## 1. Exact statements

Printed by `#check` / `#print` in a scratch file importing the module:

```lean
def SGr.WellFormed : List (ℕ × ℕ) → ℕ → Prop := fun E n => ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2
def StrictCode : Language Bool := {w | ∃ E n k, w = ISet.encodeIS E n k ∧ SGr.WellFormed E n}
def IndependentSetStrict : Language Bool := StrictCode ⊓ IndependentSet
def VertexCoverStrict    : Language Bool := StrictCode ⊓ VertexCover
def CliqueStrict         : Language Bool := StrictCode ⊓ Clique
def ThreeColorableStrict : Language Bool := StrictCode ⊓ ThreeColorable
def DominatingSetStrict  : Language Bool := StrictCode ⊓ DominatingSet
def SGr.strictDec : List Bool → Bool := fun w => !(canonFlags w).any id && !(violFlags w).any id
def SGr.simpE   : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) := fun n E => Clq.cgE true (n + 1) (Clq.cgE false n E)
def SGr.simpRed : List Bool → List Bool := fun w => Clq.cgRed true (Clq.cgRed false w)

inP_strictCode                      : InP StrictCode
independentSetStrict_npComplete     : NPComplete IndependentSetStrict
vertexCoverStrict_npComplete        : NPComplete VertexCoverStrict
cliqueStrict_npComplete             : NPComplete CliqueStrict
threeColorableStrict_npComplete     : NPComplete ThreeColorableStrict
dominatingSetStrict_npComplete      : NPComplete DominatingSetStrict
inNP_XStrict : InNP XStrict     npHard_XStrict : NPHard XStrict
pEqNP_iff_inP_XStrict : PEqNP ↔ InP XStrict            -- for each of the five X

SGr.strictDec_iff        : ∀ w, w ∈ StrictCode ↔ strictDec w = true
SGr.strictDec_computable : Nonempty (Turing.TM2ComputableInPolyTime encodeBits Computability.encodeBool strictDec)
SGr.canonFlags_iff : ∀ w, (canonFlags w).any id = false ↔ ∃ E n k, w = encodeIS E n k
SGr.violFlags_iff  : ∀ E n k, (violFlags (encodeIS E n k)).any id = false ↔ WellFormed E n
SGr.inNP_strictInf   : InNP L → InNP (StrictCode ⊓ L)
SGr.npHard_strictInf : NPHard A → ∀ f, Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits f) →
    (∀ w, f w ∈ StrictCode) → (∀ w, w ∈ A ↔ f w ∈ L) → NPHard (StrictCode ⊓ L)
SGr.vcRed_encodeIS_eq : ∀ E n k, VCov.vcRed (encodeIS E n k) = encodeIS (VCov.gad E) (n + 2) (n + 1 - k)
SGr.gad_wf   : WellFormed E n → WellFormed (VCov.gad E) (n + 2)
SGr.cgE_wf   : ∀ dir n E, WellFormed (Clq.cgE dir n E) (n + 1)
SGr.cgRed_strict : ∀ dir w, Clq.cgRed dir w ∈ StrictCode
SGr.vcRed_cgRed_strict : ∀ w, VCov.vcRed (Clq.cgRed true w) ∈ StrictCode
SGr.simpE_wf : ∀ n E, WellFormed (simpE n E) (n + 2)
SGr.simpRed_strict : ∀ w, ∃ E n k, simpRed w = encodeIS E n k ∧ WellFormed E n
SGr.mem_simpE : ∀ n E, (∀ e ∈ E, e.1 < n → e.2 < n → e.1 ≠ e.2) → ∀ x y,
    ((x, y) ∈ simpE n E ↔ x < y ∧ ∃ e ∈ E, e.1 < n ∧ e.2 < n ∧
      (e.1 + 2 = x ∧ e.2 + 2 = y ∨ e.2 + 2 = x ∧ e.1 + 2 = y))
SGr.colorable3_simpE : ∀ n E, (∀ e ∈ E, e.1 < n → e.2 < n → e.1 ≠ e.2) →
    (TCol.Colorable3 n E ↔ TCol.Colorable3 (n + 2) (simpE n E))
SGr.hasDom_simpE : ∀ n E k, (∀ e ∈ E, e.1 < n → e.2 < n → e.1 ≠ e.2) →
    (DSet.HasDom n E k ↔ DSet.HasDom (n + 2) (simpE n E) (k + 2))
SGr.tcRed_noLoop : ∀ w, ∀ e ∈ (decodeIS (TCol.tcRed w)).1,
    e.1 < (decodeIS (TCol.tcRed w)).2.1 → e.2 < (decodeIS (TCol.tcRed w)).2.1 → e.1 ≠ e.2
SGr.dsRed_noLoop : (the same statement with DSet.dsRed)
SGr.simpRed_tcRed_mem : ∀ w, w ∈ ThreeSat ↔ simpRed (TCol.tcRed w) ∈ ThreeColorable
SGr.simpRed_dsRed_mem : ∀ w, w ∈ CnfSat ↔ simpRed (DSet.dsRed w) ∈ DominatingSet
SGr.encodeIS_mem_strictCode : ∀ E n k, encodeIS E n k ∈ StrictCode ↔ WellFormed E n
SGr.strictCode_iff_decode : ∀ w, w ∈ StrictCode ↔
    w = encodeIS (decodeIS w).1 (decodeIS w).2.1 (decodeIS w).2.2 ∧ WellFormed (decodeIS w).1 (decodeIS w).2.1
SGr.mem_independentSetStrict : ∀ w, w ∈ IndependentSetStrict ↔
    ∃ E n k, w = encodeIS E n k ∧ WellFormed E n ∧ ISet.HasIndepSet n E k
  -- likewise mem_vertexCoverStrict (VCov.HasCover n E k), mem_cliqueStrict (Clq.HasClique n E k),
  -- mem_threeColorableStrict (TCol.Colorable3 n E), mem_dominatingSetStrict (DSet.HasDom n E k)
SGr.wf_isIndep_iff : WellFormed E n → ∀ S : Finset ℕ, (ISet.IsIndep n E S ↔
    (∀ v ∈ S, v < n) ∧ (SimpleGraph.fromRel fun a b => (a, b) ∈ E).IsIndepSet ↑S)
SGr.wf_isCover_iff : WellFormed E n → ∀ C : Finset ℕ, (VCov.IsCover n E C ↔
    (∀ v ∈ C, v < n) ∧ (SimpleGraph.fromRel fun a b => (a, b) ∈ E).IsVertexCover ↑C)
SGr.wf_colorable3_iff : WellFormed E n →
    (TCol.Colorable3 n E ↔ (SimpleGraph.fromRel fun a b : Fin n => (↑a, ↑b) ∈ E).Colorable 3)
```

Findings.

- All headline theorems are hypothesis-free. `InP`, `InNP`, `NPHard`,
  `NPComplete`, `PEqNP`, `PolyTimeReducible` print as the audited definitions
  of the repository; the five lenient languages are the constants of the five
  earlier files. `⊓` is intersection of languages
  (`mem_inf_iff : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B`; `w ∈ IndependentSetStrict ↔
  w ∈ StrictCode ∧ w ∈ IndependentSet` holds by `Iff.rfl`).
- No shadowing: the file declares nothing named like a standard notion. New
  top-level names are `StrictCode`, the five `…Strict` languages and their
  theorems; everything else is in the namespace `SGr`.
- `strictDec_iff` is stated for all `w`; `strictDec_computable` has exactly
  the type required by `InP` (input code `encodeBits`, output code
  `encodeBool`).

## 2. Is the strict format what it says?

**Definition.** `w ∈ StrictCode` iff `w` is literally `encodeIS E n k` for
some `E`, `n`, `k` with every listed pair `(u, v)` satisfying `u < n`,
`v < n`, `u ≠ v`. Since `decodeIS (encodeIS E n k) = (E, n, k)`, the instance
is unique (`strictCode_iff_decode`). `encodeIS E n k` is the edge codes
(`true, true^u, false, true^v, false` each), then `false, true^n, false,
true^k`.

**Examples**, all kernel-checked in scratch (`rw [strictDec_iff]; decide`,
or the file's own lemma):

| String | Strict code? | Remark |
| --- | --- | --- |
| `[]` | no | every code contains two `false`s; `nil_notMem_strictCode` |
| `[false]`, `[true]` | no | |
| `encodeIS [] 0 0 = [false, false]` | yes | the shortest strict code: no vertices, no edges |
| `encodeIS [] 0 5` | yes | `n = 0`, any `k` |
| `encodeIS [(0,1)] 2 0 = TFTF F TT F` | yes | one edge on two vertices |
| `encodeIS [(0,0)] 1 0`, `encodeIS [(5,5)] 2 0` | no | loop (in range / out of range) |
| `encodeIS [(0,2)] 2 0`, `encodeIS [(2,0)] 2 0` | no | endpoint `≥ n` |
| `encodeIS [(0,1)] 2 0 ++ [false]` | no | a `false` after the run for `k` |
| `encodeIS [(0,1)] 2 0 ++ [true]` | **yes** | it equals `encodeIS [(0,1)] 2 1`: an appended `true` lengthens `k` |
| `TFT`, `TFTF`, `TFTFF` | no | cut inside an edge; a complete edge with nothing after it; cut before the second separator |
| `encodeIS [(0,1),(0,1)] 2 0` | yes | repeated edge |
| `encodeIS [(0,1),(1,0)] 2 0` | yes | both orientations |
| `encodeIS [(1,2),(0,1)] 3 7` | yes | unsorted; `k > n` |

So the empty string, which is a member of all five lenient languages, is in
none of the strict ones.

**Exhaustive comparison (exploration).** I wrote a recogniser that uses no
repository function (a recursive-descent parser of the grammar above followed
by the three inequalities) and compared it with `SGr.strictDec`:

```text
all bitstrings of length ≤ 18: 524 287 strings, 1281 strict codes, 0 mismatches
```

**`StrictCode ⊓ L` is "canonical well-formed instance with the property".**
The five `mem_…Strict` theorems say exactly this, with the abstract
predicates `HasIndepSet n E k`, `HasCover n E k`, `HasClique n E k`,
`Colorable3 n E`, `HasDom n E k` on the right. On a well-formed instance the
conventions that made the five lenient languages disagree (loops,
out-of-range pairs, ill-formed strings) have nothing left to act on.

**Mathlib bridges.** With `WellFormed E n` as the only hypothesis:

- `wf_isIndep_iff`: `IsIndep n E S` iff `S` lies below `n` and is independent
  in Mathlib's sense in `SimpleGraph.fromRel (fun a b => (a, b) ∈ E)` on `ℕ`.
  This is the earlier bridge with its loop-free hypothesis discharged.
- `wf_isCover_iff`: likewise for `IsVertexCover`. This one is new in
  substance: the earlier `VCov.isCover_iff_simpleGraph` was about the graph
  *restricted to in-range endpoints*; here it is the graph of the listed
  pairs as they stand.
- `wf_colorable3_iff`: `Colorable3 n E` iff Mathlib's `Colorable 3` for the
  graph on `Fin n`.

These are correct and have no hidden side condition. Two limits a reader
should know (they are not defects): the first two are about individual vertex
sets on vertex type `ℕ`, with "the set lies below `n`" kept as an explicit
conjunct, and there is no statement at the level of the decision problem in
Mathlib's vocabulary; and nothing new is proved for Clique (the earlier
`Clq.isClq_iff_simpleGraph` already had no hypothesis) or for Dominating Set
(Mathlib has no dominating sets; `DSet.isDom_iff_simpleGraph` relates only
adjacency). The sentence in PROGRESS is slightly more sweeping than this
(D2).

**What the format does not require — my judgement.**

- *Repeated edges, both orientations, arbitrary order.* The format is "an
  edge list of a simple graph", not "a canonical description of a simple
  graph": one graph has infinitely many strict codes. This is the usual
  meaning of "edge-list input" in complexity theory, none of the five
  predicates depends on it, and the header, PROGRESS and GUIDE all say so. A
  reasonable reader would still call it a strict simple-graph format. A
  duplicate-free or sorted variant is not formalized and not claimed.
- *`k` unconstrained.* For Independent Set and Clique `k > n` gives
  no-instances, for Vertex Cover and Dominating Set `k ≥ n` gives
  yes-instances; harmless and standard.
- *`ThreeColorableStrict` carries an unused `k`.* Membership does not depend
  on it (kernel-checked in scratch: `encodeIS E n k ∈ ThreeColorableStrict ↔
  encodeIS E n k' ∈ ThreeColorableStrict`). It is a wart: a 3-colourability
  instance has a meaningless trailing number, and each graph-with-edge-list
  has one code per `k`. It does not weaken the theorem in any way that
  matters (the reduction's outputs all have the form `(E, n + 2, k + 2)`, and
  a variant with `k = 0` fixed would follow by deleting the trailing run,
  which is not formalized). The wart is stated in the docstring, the header,
  PROGRESS and GUIDE. I consider that sufficient.
- *`n = 0`.* Then `E = []`; the strict codes are `false, false, true^k`. The
  empty graph is a member of Independent Set and Clique only for `k = 0`,
  and of the other three for every `k`. Standard.
- *Numbers are unary.* Stated everywhere.

## 3. `inP_strictCode`

`strictDec w = !(canonFlags w).any id && !(violFlags w).any id`.

- `canonFlags` runs the five-state automaton `kδ` (states: edge boundary,
  first endpoint, second endpoint, run for `n`, run for `k`) with end output
  `kFin`: a flag at the end unless the state is "run for `k`", and a flag for
  any `false` read in that state. Reading the table: the accepted strings are
  `(true true* false true* false)* false true* false true*`, which is the
  grammar of `encodeIS`. `canonFlags_iff` states this for all `w`.
- `violFlags` reuses the run reader `Clq.t0δ` and one repetition round
  `Clq.roundF` (copies `i = 0, …, n`, every run compared with `i`), then the
  writer `vδ`. In copy `i` it flags an edge with both endpoints equal to `i`,
  and in copy `i = n` it flags if some endpoint is `≥ n`. A loop `(u, u)`
  with `u > n` is not seen as a loop but is caught as out of range, so the
  conjunction is right. `violFlags_iff` is stated only on canonical codes,
  which suffices because `strictDec_iff` first obtains the canonical form
  from `canonFlags_iff` (I read this proof term).
- Polynomial time: `canonAny_computable`, `violAny_computable` and
  `strictDec_computable` are compositions of machines built earlier; no new
  machine.

Exhaustive comparison with my recogniser: section 2 (524 287 strings, no
mismatch).

## 4. Hardness

From the proof terms (`#print`):

| Strict language | Source (`NPHard` fact used) | Map `f` | `∀ w, f w ∈ StrictCode` | `∀ w, w ∈ A ↔ f w ∈ L` |
| --- | --- | --- | --- | --- |
| `CliqueStrict` | `IndependentSet` (`npHard_independentSet`) | `Clq.cgRed false` | `SGr.cgRed_strict false` | `Clq.cgRed_mem_clique` |
| `IndependentSetStrict` | `Clique` (`npHard_clique`) | `Clq.cgRed true` | `SGr.cgRed_strict true` | `Clq.cgRed_mem_independentSet` |
| `VertexCoverStrict` | `Clique` (`npHard_clique`) | `w ↦ VCov.vcRed (Clq.cgRed true w)` | `SGr.vcRed_cgRed_strict` | `Clq.cgRed_mem_independentSet`, then `VCov.vcRed_mem_vertexCover` |
| `ThreeColorableStrict` | `ThreeSat` (`threeSat_npComplete.2`) | `w ↦ SGr.simpRed (TCol.tcRed w)` | `SGr.simpRed_strict` | `SGr.simpRed_tcRed_mem` |
| `DominatingSetStrict` | `CnfSat` (`cnfSat_npComplete.2`) | `w ↦ SGr.simpRed (DSet.dsRed w)` | `SGr.simpRed_strict` | `SGr.simpRed_dsRed_mem` |

Both required facts are stated for all `w` in each row, and
`SGr.npHard_strictInf` combines them in the obvious way (`f w ∈ StrictCode ⊓
L ↔ f w ∈ L` because `f w ∈ StrictCode` always).

### (a) Why `cgE dir n E` is well formed for `n + 1` vertices

`cgE dir n E` lists, for `y` and `x` in `0..n`, the pair `(x, y)` when
`pairOk dir E x y`, and `pairOk` begins with `x < y`. So every listed pair
has `x < y ≤ n`: both endpoints are below `n + 1` and they differ. Nothing
about `E` is used. Since `cgRed dir w` is literally the string
`encodeIS (cgE dir n E) (n + 1) (k + 1)` for the decoded `(E, n, k)`
(`Clq.cgRed_spec`, proved earlier for every `w`), every value of `cgRed` is a
strict code. This holds for ill-formed and looped inputs too.

### (b) The double complement

Write `F = cgE false n E` (vertices `0..n`; old vertex `v` is `v + 1`, `0` is
new) and `simpE n E = cgE true (n + 1) F` (vertices `0..n + 1`; a vertex `a`
of `F` is `a + 1`, `0` is new and isolated by definition). So an old vertex
`v` of `E` is `v + 2`.

- In `F`, a pair `x < y ≤ n` is an edge unless some `e ∈ E` has
  `{e.1 + 1, e.2 + 1} ⊆ {x, y}`. So: vertex `0` is joined to `v + 1` unless
  `v` carries a loop in `E`; `u + 1` and `v + 1` (`u ≠ v`, both `< n`) are
  joined unless `E` contains `(u, v)` or `(v, u)` or a loop at `u` or `v`.
  Pairs of `E` with an endpoint `≥ n` never matter.
- In `simpE`, a pair `1 ≤ x < y ≤ n + 1` is an edge iff `(x − 1, y − 1)` is
  **not** an edge of `F` (in either orientation). So vertex `1` is joined to
  `v + 2` iff `v` carries a loop; and `u + 2`, `v + 2` are joined iff `E`
  contains `(u, v)` or `(v, u)` or a loop at `u` or `v`.

Hence, **when no vertex below `n` carries a loop**, `simpE n E` is exactly:
each in-range edge of `E` once, as `(min + 2, max + 2)`; the vertices `0` and
`1` isolated; out-of-range pairs gone. This is `SGr.mem_simpE`.

- *3-colourability* is preserved: two isolated vertices can take any colour,
  the rest is the same graph renamed, and out-of-range pairs imposed nothing
  under the lenient semantics either (`SGr.colorable3_simpE`).
- *Dominating Set* goes from `k` to `k + 2`: an isolated vertex can only be
  dominated by itself, so `0` and `1` are in every dominating set and
  dominate nothing else; removing them gives a dominating set of the old
  graph with two fewer vertices, and conversely (`SGr.hasDom_simpE`). The
  map `(E, n, k) ↦ (simpE n E, n + 2, k + 2)` adds exactly two to the budget
  because each `cgRed` adds one to the third component.

**With a loop on a vertex below `n` the semantics is not preserved.** A
looped vertex `v` becomes adjacent to every other old vertex *and to the new
vertex `1`*. Counterexamples, kernel-checked in scratch:

```lean
example : simpE 1 [(0,0)] = [(1,2)] := by decide
example : ¬ TCol.Colorable3 1 [(0,0)]            -- a loop is never properly coloured
example : TCol.Colorable3 3 (simpE 1 [(0,0)])    -- a single edge on three vertices
example : simpE 3 [(0,0)] = [(1,2),(2,3),(2,4)] := by decide
example : ¬ DSet.HasDom 3 [(0,0)] 0              -- three isolated vertices, budget 0
example : DSet.HasDom 5 (simpE 3 [(0,0)]) 2      -- {0, 2} dominates
```

Exploration with the repository's `simpRed` on every bitstring of length
≤ 12 read as a lenient instance (8191 strings): all 8191 values are strict
codes with `n + 2` and `k + 2`; on the 7722 inputs with no in-range loop the
edge list equals my own "shift the in-range edges by two" list and both
problems are preserved (0 mismatches); on the 469 inputs with an in-range
loop, 3-colourability is changed in all 469 and Dominating Set in 355.

The documents say that `simpRed` is not semantics-preserving on looped
instances and is used only where no loop occurs (header lines 124–126;
PROGRESS). `SGr.tcRed_noLoop` and `SGr.dsRed_noLoop` are stated for all `w`,
for loops at in-range vertices, which is exactly the hypothesis of
`colorable3_simpE` and `hasDom_simpE`; `simpRed_tcRed_mem` and
`simpRed_dsRed_mem` apply them with no further assumption. The header's
description of what happens to a looped vertex omits the edge to the new
vertex `1` (D1).

### (c) Vertex Cover

`vcRed` was known, through the decoder, to send `(E, n, k)` to
`(gad E, n + 2, n + 1 − k)`, where `gad E` shifts every endpoint by two and
appends `(0, 1)`. For the strict format one needs the output *string*, and
`SGr.vcRed_encodeIS_eq` gives it: on a canonical code the output is the
canonical code. `gad` keeps well-formedness (shifted pairs stay distinct and
below `n + 2`; `(0, 1)` is fine since `n + 2 ≥ 2`), so `vcRed` maps strict
codes to strict codes. `vcRed` alone does not map every string to a strict
code, so the proof composes: Clique → Independent Set by `cgRed true` (always
a strict code), then Independent Set → Vertex Cover by `vcRed`
(`VCov.vcRed_mem_vertexCover`, for every string). The composite sends
`(E, n, k)` to a graph on `n + 3` vertices with budget `(n + 2) − (k + 1)`.

### (d) Exhaustive exploration of the five composites

My own tools: the parser of section 2 for the output; deciders by exhaustive
search over vertex subsets for Independent Set, Clique and Vertex Cover; a
depth-first 3-colouring search; a branching search for Dominating Set
(cross-checked against plain subset enumeration on all 8191 lenient
instances of length ≤ 12, no mismatch); truth-table satisfiability. Source
instances are obtained with the repository's (audited) decoders.

```text
(inputs, source yes-instances, outputs that are not strict codes, membership mismatches, wrong (n, k))
IndependentSet → CliqueStrict        via cgRed false,          length ≤ 13: (16383, 11965, 0, 0, 0)
Clique → IndependentSetStrict        via cgRed true,           length ≤ 13: (16383, 11713, 0, 0, 0)
Clique → VertexCoverStrict           via vcRed ∘ cgRed true,   length ≤ 13: (16383, 11713, 0, 0, 0)
ThreeSat → ThreeColorableStrict      via simpRed ∘ tcRed,      length ≤ 10: (2047, 690, 0, 0, –), up to 35 vertices
CnfSat → DominatingSetStrict         via simpRed ∘ dsRed,      length ≤ 10: (2047, 690, 0, 0, –), up to 42 vertices
```

Caveats, stated plainly.

- For the last two rows the Lean interpreter overflows its stack when it runs
  the repository's `simpRed` on the long outputs of `tcRed` / `dsRed` (the
  transducer runner is not tail-recursive). I therefore ran `simpRed` itself
  only for inputs of length ≤ 3 (15 inputs each, no mismatch) and, for length
  ≤ 10, applied my own implementation of the double complement to the
  decoded output of `tcRed` / `dsRed`. That implementation agrees with the
  parsed output of `simpRed` on all 1023 bitstrings of length ≤ 9; the
  identity for all strings is the kernel-checked `SGr.simpRed_spec`.
- On these 2047 inputs the outputs of `tcRed` and `dsRed` contain no loop at
  all (in range or not), and the double complement equals the shifted
  in-range edge list in every case.
- No formula with a clause of four literals fits in 10 bits, so on these
  inputs `ThreeSat` and `CnfSat` coincide and the width condition of
  `ThreeSat` is not exercised by this run.
- Negative controls: replacing `cgRed false` by the identity gives 1988
  non-strict outputs of 2047; swapping the two deciders for `cgRed false`
  gives 149 mismatches; lowering or raising the Dominating Set budget by one
  gives 198 and 142 mismatches of 511; deleting the last edge of the
  3-colouring output gives 2 mismatches of 511.

All of this is numerical exploration, not proof.

## 5. Circularity

`StrictGraphs.lean` imports the earlier files; none of them imports it (only
the root file `PvsNpCertificates.lean` does). The hardness facts used are
`npHard_independentSet` (from `threeSat_npComplete` and
`threeSat_reducible_independentSet`), `npHard_clique` (from
`npHard_independentSet` and `independentSet_reducible_clique`),
`threeSat_npComplete` and `cnfSat_npComplete`. No strict theorem is used to
prove another strict theorem's hardness, and none feeds back into a lenient
result. `IndependentSetStrict` is hard via the chain 3-SAT → Independent Set
→ Clique → (strict) Independent Set, which is a chain, not a cycle.

## 6. Hole search

In `StrictGraphs.lean`: no `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `#eval`, `partial`, `decreasing_by`,
`termination_by`, `import all`, `private`, `local`, `attribute` or `class`.
Present: `@[expose] public section` (the module-system convention of the
repository); one inductive type `SGr.KQ` with `deriving DecidableEq`; one
instance `SGr.kq_fintype : Fintype KQ` (needed by the transducer machine; its
proof is by cases); one `abbrev SGr.vrun`. Imports: `public import` of
`SetCover` and `ThreeColoring`, plain `import Mathlib.Tactic`.

## 7. Recompilation and evidence

```sh
cd formalization && ./lakew env lean PvsNpCertificates/StrictGraphs.lean
```

Output: 91 lines, byte-identical (`cmp`) to
[`replay-StrictGraphs.txt`](../../formalization/evidence/replay-StrictGraphs.txt).
The file has 91 theorems and 91 `#print axioms` lines; every theorem named in
the documents and in the header has one. Every line lists a subset of
`propext`, `Classical.choice`, `Quot.sound`. No failed check.

## 8. Defects and wording

No defect of high or medium severity. Low severity:

**D1 (low; header of the Lean file, lines 124–126).** "a looped vertex
becomes adjacent to every other old vertex" is incomplete: it also becomes
adjacent to the new vertex `1` (`simpE 3 [(0,0)] = [(1,2),(2,3),(2,4)]`).
Replacement: "a looped vertex becomes adjacent to every other old vertex and
to the new vertex `1`".

**D2 (low; PROGRESS).** "on well-formed instances the bridges to Mathlib's
notions hold without side conditions." Stronger than what is new.
Replacement: "for a well-formed instance, `SGr.wf_isIndep_iff`,
`SGr.wf_isCover_iff` and `SGr.wf_colorable3_iff` identify the independent
sets, the vertex covers (sets of vertices below `n`) and 3-colourability with
Mathlib's `IsIndepSet`, `IsVertexCover` and `Colorable 3` for the simple
graph of the listed pairs, with no loop-free hypothesis and no restriction to
in-range pairs. For cliques the earlier bridge already had no hypothesis;
Mathlib has no notion of dominating set."

**D3 (low; header, lines 50–52).** "An unfinished edge, a missing part or
anything after the target makes a string a non-member." A `true` appended to
a code is another strict code (with `k + 1`). Replacement: "An unfinished
edge, a missing part, or a `false` after the target (and so anything that
follows one) makes a string a non-member; a `true` appended to a code
lengthens the target."

**D4 (low; PROGRESS).** "`SGr.simpRed`, which removes out-of-range edges and
adds two isolated vertices." True only for instances with no loop on a
vertex; the next sentence says so, but the clause reads as unconditional.
Replacement: "`SGr.simpRed`, which, for an instance with no loop on a vertex,
removes out-of-range and repeated edges, raises every vertex by two and adds
two isolated vertices (budget `k + 2` for Dominating Set)".

**Status line (PROGRESS).** "kernel-checked; headline statements confirmed by
the synthesizing agent; not yet independently audited." Replacement:
"kernel-checked; independently audited
([report](../research/reports/2026-12-24-strict-graphs-independent-audit.md)),
no defect in the theorems."

`docs/LEAN_VERIFICATION.md`, the `StrictGraphs` row of `docs/GUIDE.md` and
the README row are accurate as they stand.

### Statements elsewhere that are now out of date

`docs/PROGRESS.md`, section "3-Colourability is NP-complete":

- "So for such ill-formed inputs the hardness proof relies on the convention
  that out-of-range edges are permitted in a code; a reduction into codes
  with all edges in range is not formalized." Replacement: "So for such
  ill-formed inputs this hardness proof relies on the convention that
  out-of-range edges are permitted in a code. A reduction into canonical
  codes with all edges in range and no loop is formalized separately
  (`threeColorableStrict_npComplete` in `StrictGraphs.lean`, section
  below)."
- "The file's docstring states that the edge lists produced by `tcRed` are
  loop-free; this is not formalized, and no theorem depends on it. The
  independent audit found the claim true (an informal argument from the
  bound on variable indices, and a check of all 8191 inputs of length at
  most 12)." Replacement: "That the edge lists produced by `tcRed` have no
  loop at a vertex is now proved for every input (`SGr.tcRed_noLoop` in
  `StrictGraphs.lean`), and `threeColorableStrict_npComplete` depends on it;
  loops at numbers that are not vertices are not covered by that theorem."

`docs/PROGRESS.md`, sections "Independent Set", "Vertex Cover", "Clique",
"Dominating Set": no sentence is false, but none points to the strict
results. Suggested addition at the end of each "Conventions to know"
paragraph: "For the version in which only canonical codes of loop-free
in-range edge lists are members, see `StrictGraphs.lean` (section below)."
The sentence in the Set Cover section ("NP-hardness for a strict format …
is not formalized") is about Set Cover and remains true.

`formalization/PvsNpCertificates/ThreeColoring.lean`, header lines 90–94
(source comment, outside the documents but the origin of the sentence
above): "The edge lists produced by `TCol.tcRed` contain no loop; this is
not formalized, and was confirmed only by testing in the independent audit".
Replacement: "The edge lists produced by `TCol.tcRed` contain no loop at a
vertex; this is proved in `StrictGraphs.lean` (`SGr.tcRed_noLoop`)".

[Graph-problems synthesis](2026-12-24-graph-problems-synthesis.md) (a dated
report about four files; I recommend a dated note at its top rather than
rewriting it):

- "**Numerical exploration only:** … and loop-freeness of the outputs of
  `TCol.tcRed`." Now proved for in-range loops (`SGr.tcRed_noLoop`).
- "**Informal argument only:** equivalence of the unary code with a binary
  one; transfer of hardness to a strict code format." The second half is now
  formalized.
- "**Strict-format reductions.** … For `Clique` the image of both reductions
  consists of such codes, but this is not stated as a theorem. … NP-hardness
  of the strict-format problems is classical but is not formalized here."
  Now stated (`SGr.cgRed_strict`) and formalized (the five
  `…Strict_npComplete`).
- "**Loop-freeness of the outputs of `TCol.tcRed`.** … No theorem depends on
  it." Now proved for in-range loops, and `npHard_threeColorableStrict`
  depends on it.

Suggested note: "Update 2026-12-24: hardness for a strict format, and the
absence of loops at vertices in the outputs of `TCol.tcRed`, were formalized
afterwards in `StrictGraphs.lean`; see the
[audit](2026-12-24-strict-graphs-independent-audit.md). The items on these
two points under 'What is not established' are superseded."

The earlier per-file audit reports also say that strict-format hardness is
not formalized; they are dated records of the state they audited and need no
change.

## Unresolved steps and next tests

- Nothing in the file is unresolved.
- Not formalized, and not claimed: a 3-colourability language without the
  unused `k`; duplicate-free or sorted edge lists; binary numbers; adjacency
  matrices; a general clean-up reduction from each lenient language to its
  strict version; strict formats for Hitting Set and Set Cover.
- Next concrete test, if wanted: define `ThreeColorableGraph := {w | ∃ E n,
  w = encodeIS E n 0 ∧ WellFormed E n ∧ Colorable3 n E}` and prove it
  NP-complete by composing `simpRed ∘ tcRed` with a transducer that deletes
  the trailing run.
- The width condition of `ThreeSat` was not exercised by my exploration of
  `simpRed ∘ tcRed` (inputs too short); it rests on the kernel-checked
  `TCol.tcRed_mem`, audited earlier with longer sampled inputs.

## Scope and outcome of this review

One reviewer, one pass, about 1330 lines of Lean and four documents.
Outcome: theorems confirmed as stated; format confirmed as described; four
low-severity wording points (D1–D4), one status line, and a list of
superseded sentences in earlier text. This review is itself an AI agent's
written judgement and has not been checked by a person.
