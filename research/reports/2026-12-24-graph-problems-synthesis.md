# Synthesis: four graph problems shown NP-complete (Independent Set, Vertex Cover, Clique, 3-Colourability)

> Update 2026-12-24: hardness for a strict format, and the absence of loops at
> vertices in the outputs of `TCol.tcRed`, were formalized afterwards in
> `StrictGraphs.lean`; see the
> [audit](2026-12-24-strict-graphs-independent-audit.md). The items on these
> two points under "What is not established" are superseded.

Date: 2026-12-24. This report continues
[the day-two synthesis](2026-12-24-day-two-synthesis.md). It collects what four
Lean files and their four independent audits establish, and records a
housekeeping pass made in response to those audits. It contains no new
mathematical claim.

## Plain-language summary

A decision problem is *NP-complete* if it is in NP (yes-answers have short
certificates that can be checked in polynomial time) and every problem in NP
can be translated into it by a polynomial-time map, called a *reduction*. The
repository already had Lean proofs that circuit satisfiability, CNF-SAT and
3-SAT are NP-complete. Four files now prove the same for four classical graph
problems, each for one specific way of writing a graph as a string of bits:

- **Independent Set**: does the graph have `k` vertices no two of which are
  joined by an edge?
- **Vertex Cover**: does it have at most `k` vertices that together touch
  every edge?
- **Clique**: does it have `k` vertices every two of which are joined?
- **3-Colourability**: can its vertices be given three colours so that no
  edge joins two vertices of the same colour?

Each file was audited by an independent reviewing agent. All four audits
found the theorems to be as claimed and reported no defect of high or medium
severity. They did find low-severity points in comments, documents and
evidence. This report's housekeeping pass applied the ones that concern the
Lean sources: stale or imprecise comments were corrected and 22 axiom-report
lines were added. No definition, theorem statement or proof was changed.

**These are textbook results (Karp 1972; Garey, Johnson and Stockmeyer 1976
for the colouring gadgets). They say nothing about whether any of the four
problems is in P, and nothing about whether P = NP.** The four languages
share one string format but do *not* treat loops, out-of-range edges and
ill-formed strings alike; the table in "Shared code and conventions" lists
the differences.

## What the four results establish

Lean sources are in `formalization/PvsNpCertificates/`. The names `InP`,
`InNP`, `PEqNP` (from `Statement.lean`), `PolyTimeReducible`, `NPHard`,
`NPComplete` (from `Composition.lean`) and `ThreeSat` (from `CnfSat.lean`)
are the previously audited definitions. `A ≤ B` below abbreviates
`PolyTimeReducible A B`.

| File | Language | Headline theorems (no hypotheses) |
| --- | --- | --- |
| [`IndependentSet.lean`](../../formalization/PvsNpCertificates/IndependentSet.lean) | `IndependentSet` | `independentSet_npComplete : NPComplete IndependentSet`; `inNP_independentSet`; `npHard_independentSet`; `threeSat_reducible_independentSet`; `pEqNP_iff_inP_independentSet : PEqNP ↔ InP IndependentSet` |
| [`VertexCover.lean`](../../formalization/PvsNpCertificates/VertexCover.lean) | `VertexCover` | `vertexCover_npComplete`; `inNP_vertexCover`; `npHard_vertexCover`; `independentSet_reducible_vertexCover`; `vertexCover_reducible_independentSet`; `threeSat_reducible_vertexCover`; `pEqNP_iff_inP_vertexCover` |
| [`Clique.lean`](../../formalization/PvsNpCertificates/Clique.lean) | `Clique` | `clique_npComplete`; `inNP_clique`; `npHard_clique`; `independentSet_reducible_clique`; `clique_reducible_independentSet`; `threeSat_reducible_clique`; `vertexCover_reducible_clique`; `clique_reducible_vertexCover`; `pEqNP_iff_inP_clique` |
| [`ThreeColoring.lean`](../../formalization/PvsNpCertificates/ThreeColoring.lean) | `ThreeColorable` | `threeColorable_npComplete`; `inNP_threeColorable`; `npHard_threeColorable`; `threeSat_reducible_threeColorable`; `pEqNP_iff_inP_threeColorable` |

The semantic definitions, as printed by Lean in the audits (a graph is a
number `n` of vertices, named `0, …, n - 1`, and a list `E` of pairs of
natural numbers):

```text
ISet.IsIndep n E S   := (∀ v ∈ S, v < n) ∧ ∀ e ∈ E, ¬(e.1 ∈ S ∧ e.2 ∈ S)
ISet.HasIndepSet n E k := ∃ S, ISet.IsIndep n E S ∧ k ≤ S.card
VCov.IsCover n E C   := (∀ v ∈ C, v < n) ∧ ∀ e ∈ E, e.1 < n → e.2 < n → e.1 ∈ C ∨ e.2 ∈ C
VCov.HasCover n E k  := ∃ C, VCov.IsCover n E C ∧ C.card ≤ k
Clq.IsClq n E S      := (∀ v ∈ S, v < n) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (u, v) ∈ E ∨ (v, u) ∈ E
Clq.HasClique n E k  := ∃ S, Clq.IsClq n E S ∧ k ≤ S.card
TCol.IsColoring n E col := ∀ e ∈ E, e.1 < n → e.2 < n → col e.1 ≠ col e.2     (col : ℕ → Fin 3)
TCol.Colorable3 n E  := ∃ col, TCol.IsColoring n E col
```

Each language is the set of bitstrings `w` whose decoded instance
`ISet.decodeIS w = (E, n, k)` satisfies the corresponding predicate
(`ThreeColorable` ignores `k`).

The statements `pEqNP_iff_inP_…` are instances of the general fact
`pEqNP_iff_npComplete_inP`: P = NP holds exactly when a given NP-complete
language is in P. They do not say which side holds.

## The reduction chain

```text
every language in NP  ≤  ThreeSat                         threeSat_npComplete (CnfSat.lean)

ThreeSat        ≤ IndependentSet    threeSat_reducible_independentSet      map ISet.isRed
IndependentSet  ≤ VertexCover       independentSet_reducible_vertexCover   map VCov.vcRed
VertexCover     ≤ IndependentSet    vertexCover_reducible_independentSet   map VCov.vcRed (the same map)
IndependentSet  ≤ Clique            independentSet_reducible_clique        map Clq.cgRed false
Clique          ≤ IndependentSet    clique_reducible_independentSet        map Clq.cgRed true
ThreeSat        ≤ ThreeColorable    threeSat_reducible_threeColorable      map TCol.tcRed

by composition (polyTimeReducible_trans):
ThreeSat ≤ VertexCover (threeSat_reducible_vertexCover), ThreeSat ≤ Clique (threeSat_reducible_clique),
VertexCover ≤ Clique (vertexCover_reducible_clique), Clique ≤ VertexCover (clique_reducible_vertexCover)
```

Each map is proved correct for **every** bitstring, with no well-formedness
hypothesis (`ISet.isRed_mem`, `VCov.vcRed_mem_vertexCover`,
`VCov.vcRed_mem_independentSet`, `Clq.cgRed_mem_clique`,
`Clq.cgRed_mem_independentSet`, `TCol.tcRed_mem`), and proved computable in
polynomial time (`ISet.isRed_computable`, `VCov.vcRed_computable`,
`Clq.cgRed_computable`, `TCol.tcRed_computable`).

How hardness and membership in NP are obtained:

| Language | NP-hard because | In NP because |
| --- | --- | --- |
| `IndependentSet` | `ThreeSat ≤ IndependentSet` and `threeSat_npComplete` | its own verifier `ISet.vf_V` (`ISet.vf_correct`, certificate length at most `|x|`) |
| `VertexCover` | `npHard_of_reducible` applied to `IndependentSet ≤ VertexCover` | `inNP_of_reducible` applied to `VertexCover ≤ IndependentSet` |
| `Clique` | `npHard_of_reducible` applied to `IndependentSet ≤ Clique` | `inNP_of_reducible` applied to `Clique ≤ IndependentSet` |
| `ThreeColorable` | `ThreeSat ≤ ThreeColorable` and `threeSat_npComplete` | its own verifier `TCol.np_V` (`TCol.np_correct`, certificate length at most `3|x|`) |

The audits checked that hardness and membership do not depend on each other
in any of the four files.

The instance transformations behind the maps:

- `ISet.isRed`: one edge per index below `|w|` (an upper bound on the
  variable indices), a clique on the first three literals of each clause,
  each such literal joined to the variable vertex that contradicts it;
  target `|w|` + number of clauses + number of clauses with more than three
  literals (`ISet.graph_correct`).
- `VCov.vcRed`: `(E, n, k) ↦ (gad E, n + 2, n + 1 - k)` with truncated
  subtraction, where `gad E` raises every endpoint by two and appends the
  edge `(0, 1)` (`VCov.hasIndepSet_iff_hasCover_gad`,
  `VCov.hasCover_iff_hasIndepSet_gad`).
- `Clq.cgRed dir`: `(E, n, k) ↦ (cgE dir n E, n + 1, k + 1)`, an explicit
  complement edge list on one more vertex
  (`Clq.hasIndepSet_iff_hasClique_cg`, `Clq.hasClique_iff_hasIndepSet_cg`).
  This is not the complement on the same vertex set. From Independent Set to
  Clique the plain complement is wrong at `k = 1` when every vertex carries
  a loop; it is correct at `k = 0`, for `k ≥ 2`, and in the direction from
  Clique to Independent Set.
- `TCol.tcRed`: a palette triangle, two joined vertices per index below
  `|w|`, and a chain of OR-gadgets per clause; an empty clause or a clause
  with more than three literals yields an edge no colouring can satisfy
  (`TCol.graph_correct`).

No new Turing machine was written in any of the four files. The maps are
assembled from machines built earlier (finite-state transducers via
`Universal.transducerComputable`, padding via `Universal.padPoly`, the
counter machine `CnfS.absComputable`, the repetition function
`CSat.repComputable`); the new objects are finite transition tables and
their correctness proofs.

## Shared code and conventions

**The shared code.** All four languages use the code and decoder defined in
`IndependentSet.lean`. Numbers are written in *unary* (the number `m` is `m`
copies of `true`). An edge `(u, v)` is coded as `true, true^u, false, true^v,
false`. An instance is coded as the codes of its edges, then `false`, then
`true^n`, then `false`, then `true^k` (`ISet.encodeIS E n k`). The decoder
`ISet.decodeIS` is *total*: it assigns an instance `(E, n, k)` to every
bitstring, including strings that are not codes. Round trip:
`ISet.decodeIS (ISet.encodeIS E n k) = (E, n, k)` for all `E`, `n`, `k`
(`ISet.decodeIS_encodeIS`). Hence, for every `E`, `n`, `k`:

```text
ISet.encodeIS_mem             : encodeIS E n k ∈ IndependentSet ↔ ISet.HasIndepSet n E k
VCov.encodeIS_mem_vertexCover : encodeIS E n k ∈ VertexCover    ↔ VCov.HasCover n E k
Clq.encodeIS_mem_clique       : encodeIS E n k ∈ Clique         ↔ Clq.HasClique n E k
TCol.encodeIS_mem             : encodeIS E n k ∈ ThreeColorable ↔ TCol.Colorable3 n E
```

Common to all four: repeated pairs and the orientation of a pair are
irrelevant; a pair may name a number that is not a vertex (an *out-of-range*
endpoint, `≥ n`) and may be a *loop* `(u, u)`; a string that is not a code
(an *ill-formed* string) is a member or not according to its decoded
instance.

**Where the four languages differ.** Collected from the four audits; "member"
means member of the language in that column.

| Situation | `IndependentSet` | `VertexCover` | `Clique` | `ThreeColorable` |
| --- | --- | --- | --- | --- |
| Meaning of `k` | at least `k` vertices (equivalent to exactly `k`) | at most `k` vertices (equivalent to exactly `k` when `k ≤ n`) | at least `k` vertices (equivalent to exactly `k`, `Clq.hasClique_iff_card_eq`) | ignored |
| Loop `(u, u)` with `u < n` | `u` is in no independent set (`ISet.isIndep_loop`) | `u` is in every cover (`VCov.isCover_loop`) | no effect: the clique condition concerns distinct vertices | the instance is a non-member (`TCol.not_colorable3_loop`) |
| Pair with an endpoint `≥ n` | imposes no condition | imposes no condition; the instance is the graph with such pairs deleted | never joins two vertices (`Clq.isClq_filter`) | imposes no condition (`TCol.colorable3_filter`) |
| Loop at a number `≥ n` | no condition | no condition | no effect | no condition (`TCol.outOfRange_mem_threeColorable`) |
| Empty string; any string that ends inside the edge list (decodes to `n = 0`, `k = 0`) | member (`ISet.nil_mem_independentSet`) | member (`VCov.nil_mem_vertexCover`) | member (`Clq.nil_mem_clique`) | member (`TCol.nil_mem_threeColorable`) |
| String that ends inside the run for `n`, or before the run for `k` (so `k = 0`) | member | member **only if** no listed pair has both endpoints in range | member | judged as the graph with the number of `true`s read so far as `n`; cutting a code inside the run for `n` can turn a non-member into a member, never the reverse |
| Bits after a `false` that follows the run for `k` | ignored | ignored | ignored | ignored; in fact everything after the `false` that ends the run for `n` is ignored |
| A `true` appended to a code | raises `k` by one; can turn a member into a non-member | raises `k` by one; can only turn a non-member into a member (`VCov.hasCover_mono`) | raises `k` by one; can only turn a member into a non-member (`Clq.hasClique_mono`) | no effect |
| Instances decided by the numbers alone | `k = 0`: member; `k > n`: non-member | `n ≤ k`: member (`VCov.hasCover_of_le`) | `k = 0`: member; `k > n`: non-member; `n ≥ 1` and `k ≤ 1`: member | `n = 0`: member |
| Agreement with Mathlib's notion | `ISet.isIndep_iff_simpleGraph`: for loop-free `E`, with `SimpleGraph.IsIndepSet` on vertex type `ℕ` | `VCov.isCover_iff_simpleGraph`: for loop-free `E`, with `SimpleGraph.IsVertexCover` of the graph restricted to in-range endpoints, on `ℕ` | `Clq.isClq_iff_simpleGraph`, `Clq.hasClique_iff_isNClique`: no loop hypothesis, on `ℕ` | `TCol.colorable3_iff_simpleGraph`: for loop-free `E`, with `SimpleGraph.Colorable 3` on `Fin n` |
| Can the reduction into this language output pairs with an endpoint `≥ n`? | yes, from 3-SAT: for a formula code whose last clause is not closed (the list `J` of `ISet.isRed_spec`) | `vcRed` keeps in-range pairs in range and out-of-range pairs out of range, so yes when the input has them | no: every output of `cgRed` is a canonical code with all pairs `x < y ≤ n` (`Clq.cgRed_spec`, `Clq.mem_cgE`, `Clq.cgE_loopless`) | yes, from 3-SAT: for a formula code whose last clause is not closed (the list `J` of `TCol.tcRed_spec`) |

Two consequences worth stating in words. First, the loop convention is
different in each of the four languages, so "the same graph" with loops is
not the same instance across them; the reductions are proved for the
conventions as they are. Second, the same ill-formed string can be a member
of one language and not of another for reasons that have nothing to do with
graphs: for example the string `TFTF F TT` (the edge `(0, 1)`, then `n = 2`
cut short, `k = 0`) is in `IndependentSet` and `Clique` but not in
`VertexCover`.

## What the audits checked and found

Reports:
[Independent Set](2026-12-24-independent-set-independent-audit.md),
[Vertex Cover](2026-12-24-vertex-cover-independent-audit.md),
[Clique](2026-12-24-clique-independent-audit.md),
[3-Colourability](2026-12-24-three-coloring-independent-audit.md).

Each audit:

- printed the exact statements and definitions and confirmed that the
  headline theorems have no hypotheses and use the previously audited
  constants, with nothing shadowed;
- judged whether the language deserves its name, using hand-built instances
  and the decoder's behaviour on ill-formed strings (kernel-checked in
  scratch files that are not in the repository);
- re-derived the correctness of the instance transformation by hand and
  compared the map with its specification on sample inputs;
- checked that membership in NP and hardness are independent;
- searched the file for holes and for non-standard commands, and scanned the
  compiled module for axioms;
- recompiled the file and found the output byte-identical to the stored
  evidence at that time.

Additional numerical exploration (by evaluation; **not** proof): the Clique
audit compared `cgRed` with its specification on all 4095 bitstrings of
length at most 11 and the two graph equivalences on 66 066 edge lists; the
3-Colourability audit compared colourability of the constructed graph with
satisfiability on 134 939 formulas and checked `tcRed` on all 8191
bitstrings of length at most 12. No mismatch was found. The general
statements these explore are kernel-checked in the files.

Outcome in all four: **no flaw in the Lean development; no defect of high or
medium severity.** The low-severity points were of four kinds:

1. Stale status lines and incomplete descriptions of conventions in
   `docs/PROGRESS.md`, `docs/GUIDE.md`, `README.md` and
   `docs/RESEARCH_DIRECTION.md`. These had already been applied before this
   report, except as noted under "Unresolved".
2. Stale or imprecise comments in the Lean sources: the headers of
   `IndependentSet.lean` and `VertexCover.lean` (and one docstring) still
   said Clique, or Clique and Vertex Cover, were not formalized; the header
   of `Clique.lean` said in two places that the plain complement is wrong
   for `k ≤ 1` where the truth is `k = 1`, in one direction, when every
   vertex carries a loop; the header of `ThreeColoring.lean` said the
   produced edge lists contain no loop "but this is not proved" without
   saying which lists.
3. Lemmas named in headers, or used to assemble the headline theorems, that
   had no axiom-report line of their own.
4. Optional additions (not defects), listed under "Next concrete
   obligations".

What the audits did **not** do: they did not read tactic proofs line by line
(these rest on the kernel); they did not re-audit `InP`, `InNP`,
`PolyTimeReducible`, `NPComplete`, `ThreeSat` or the shared code beyond its
first audit; they did not run the full build or the replay script.

One small slip in an audit, for the record: the Vertex Cover report places
`inNP_of_reducible` in `Composition.lean`; it is in `Closure.lean` (the
Clique report has it right). Nothing depends on this.

## Housekeeping done with this report

Changes to Lean sources were confined to comments and `#print axioms` lines
(a `#print axioms` line asks Lean to list the axioms a theorem depends on).
No definition, statement or proof was touched.

- Comments (kind 2 above): corrected in `IndependentSet.lean`,
  `VertexCover.lean`, `Clique.lean` and `ThreeColoring.lean`. The last now
  says that the loop-freeness claim concerns the edge lists produced by
  `TCol.tcRed`, is not formalized, and was confirmed only by testing in the
  audit.
- Axiom-report lines added (22):

  | File | New lines | Axioms printed |
  | --- | --- | --- |
  | `IndependentSet.lean` | `ISet.isRed_mem`, `ISet.isRed_computable`, `ISet.vf_correct`, `ISet.vf_V_iff`, `ISet.nil_mem_independentSet`, `ISet.isIndep_loop` | `propext`, `Classical.choice`, `Quot.sound` for each |
  | `VertexCover.lean` | `VCov.vcRed_mem_vertexCover`, `VCov.vcRed_mem_independentSet`, `VCov.vcRed_computable`, `VCov.nil_mem_vertexCover`, `VCov.isCover_loop`, `VCov.hasCover_of_le` | the same three for each |
  | `Clique.lean` | `Clq.cgRed_mem_clique`, `Clq.cgRed_mem_independentSet`, `Clq.round_computable` | the same three for each |
  | `ThreeColoring.lean` | `TCol.not_colorable3_loop`, `TCol.nil_mem_threeColorable`, `TCol.outOfRange_mem_threeColorable` | none; `propext`; `propext`, `Quot.sound` |
  | `CircuitSat.lean` | `CSat.ca_rep`, `CSat.tab_eval`, `CSat.reduction_exists` | the same three for each |
  | `CnfSat.lean` | `threeSat_eq` | the same three |

  The last two rows close the gap recorded in the day-two synthesis
  ("Next concrete obligations", item 1).
- `docs/PROGRESS.md`: two sentences that described the now-corrected
  comments as stale were removed, and the sentence about the loop-freeness
  claim was aligned with the new comment.

## Verification level

- **Kernel-checked (pinned Lean, per the four audits):** every theorem named
  in this report. Each audit recompiled its file and found the output
  identical to the stored evidence
  (`formalization/evidence/replay-IndependentSet.txt`,
  `replay-VertexCover.txt`, `replay-Clique.txt`,
  `replay-ThreeColoring.txt`).
- **After the housekeeping pass:** each of the six edited files was
  recompiled on its own with

  ```sh
  cd formalization && ./lakew env lean PvsNpCertificates/<File>.lean
  ```

  against the already built imports. Each run exited with status 0 and no
  warning, and its output was the stored evidence file followed by exactly
  the new lines of the table above. **Not done in this pass:** `lakew build`,
  the replay script `scripts/verify_lean_certificates.py`, and regeneration
  of the evidence files. Until those are run, the stored evidence files lack
  the 22 new lines.
- **Independently reviewed written judgement (not kernel-checked):** that the
  four languages are fairly named; that the conventions are as tabulated
  above.
- **Kernel-checked in audit scratch files only, not in the repository:** the
  hand-built instances, the decoder tables, and auxiliary lemmas such as
  "exactly `k`" for Independent Set and Vertex Cover, `HasCover n E k ↔
  HasCover n (in-range part of E) k`, and a bridge for `Colorable3` without
  the loop hypothesis.
- **Numerical exploration only:** the exhaustive and sampled comparisons
  listed in the previous section, and loop-freeness of the outputs of
  `TCol.tcRed`.
- **Informal argument only:** equivalence of the unary code with a binary
  one; transfer of hardness to a strict code format.
- **Not reviewed by anyone:** the bodies of the tactic proofs; this
  synthesis itself.

## What is not established

- **Nothing about P versus NP.** No statement here bears on `PEqNP` or
  `PNeNP`, and none says whether any of the four languages is in P.
- **Binary encodings.** All vertex names, `n` and `k` are in unary. That the
  problems with binary numbers are polynomially equivalent to these is an
  informal argument in the audits; it is not formalized.
- **Strict-format reductions.** A *strict* code would be a canonical code
  with no loop and no out-of-range pair. For `Clique` the image of both
  reductions consists of such codes, but this is not stated as a theorem.
  For `IndependentSet` and `ThreeColorable` the reductions from 3-SAT output
  out-of-range pairs when the input's last clause is not closed, so
  `threeSat_reducible_independentSet` and
  `threeSat_reducible_threeColorable` rely on the lenient format for such
  inputs; `VCov.vcRed` preserves whatever out-of-range pairs its input has.
  NP-hardness of the strict-format problems is classical but is not
  formalized here.
- **Loop-freeness of the outputs of `TCol.tcRed`.** Claimed in the file's
  header, now marked there as not formalized. The audit gave an informal
  argument and found no loop on all 8191 inputs of length at most 12. No
  theorem depends on it. The abstract edge lists of `TCol.graph_correct`
  *can* contain a loop when a variable index is not below `L`; the reduction
  always supplies `L = |w|`, for which `CnfS.decode_var_lt` gives the bound.
- **Decision-level bridges to Mathlib** for Independent Set, Vertex Cover
  and 3-Colourability without a loop-free hypothesis, and any bridge stated
  for a graph on `Fin n` for the first three languages.
- **The textbook complement** between cliques and independent sets on a
  common vertex set is proved for sets (`Clq.isClq_iff_isIndep_of_compl`,
  `VCov.isIndep_iff_isClique_compl`), not as a reduction between the
  languages.

## Unresolved

- The stored evidence files for the six edited sources predate the new
  `#print axioms` lines and must be regenerated; the full build and the
  replay have to be run to confirm the registered count.
- Lemmas still without an axiom-report line of their own, according to the
  audits' tables: `ISet.vf_V_computable`; `VCov.hasCover_mono` and the
  `VCov.edge_…` and `VCov.triangle_…` sanity lemmas; `Clq.isClq_congr`,
  `Clq.nil_mem_clique`, `Clq.loop_notMem_clique`, `Clq.mem_cgE`,
  `Clq.cgE_loopless`, `Clq.triangle_mem_clique`, `Clq.path_notMem_clique`,
  `Clq.hasClique_zero`, `Clq.hasClique_mono`, `Clq.hasClique_one`,
  `Clq.not_hasClique_of_lt`. The audits printed their axioms in scratch
  files (the three standard ones or a subset). Those used by a headline
  theorem are covered transitively by that theorem's line.
- `docs/GUIDE.md`, row `Clique`, does not mention that loops and
  out-of-range edges are irrelevant (an optional point of the Clique audit).
- No document outside `research/reports/` links to this report: neither
  `docs/PROGRESS.md` nor `README.md` links to any synthesis report, and
  `research/reports/README.md` keeps no list of reports.

## Next concrete obligations

1. Run `./formalization/lakew build` and the replay script, regenerate the
   six evidence files, and confirm that each differs from its predecessor by
   exactly the lines tabulated above.
2. State as a theorem that every output of `Clq.cgRed dir` is a canonical
   code that is loop-free with all pairs in range (immediate from
   `Clq.cgRed_spec`, `Clq.mem_cgE`, `Clq.cgE_loopless`).
3. Prove that the list `J` of `TCol.tcRed_spec` is empty for canonical
   formula codes and that the outputs of `TCol.tcRed` are loop-free; the
   same question for `J` in `ISet.isRed_spec`.
4. Prove in the repository the lemmas the Vertex Cover audit proved only in
   scratch: `gad` preserves loop-freeness and "all pairs in range", and
   `HasCover` is unchanged by deleting out-of-range pairs.
5. Weaken the hypothesis of `TCol.colorable3_iff_simpleGraph` to "no loop at
   a vertex", or add the hypothesis-free form from the audit.
6. If binary encodings are wanted, define them and prove the reductions to
   and from the unary code; nothing of this exists yet.

## Independent review

The four files were each reviewed by an independent adversarial agent that
had no part in writing them; scope and outcome are summarised above and
given in full in the four linked reports. This synthesis and the
housekeeping edits have not been independently reviewed. The edits are
checkable from the diff: every changed line of a Lean file lies inside a
comment or is a `#print axioms` line.
