# Independent audit of `UndirHamCycle.lean`

Date: 2026-12-30. Reviewer: independent adversarial agent. Scope:

- [`UndirHamCycle.lean`](../../formalization/PvsNpCertificates/UndirHamCycle.lean)
  (3096 lines, 173 theorems, SHA-256 `a35cbff3…e186997`), committed in
  `3f6416e` and unchanged since; reviewed at head `ff26f25`;
- its description in `docs/PROGRESS.md` (section "Undirected Hamiltonian
  Cycle is NP-complete (Lean)"), the `UndirHamCycle` row of `docs/GUIDE.md`,
  its entry in `docs/LEAN_VERIFICATION.md`, `README.md`, and the header
  comment of the Lean file. These texts were drafted by the proof agent; a
  sub-agent of the proof agent had compared them with the statements, which
  is not an independent review;
- the edits of commit `f848a99` to sentences elsewhere in `docs/GUIDE.md`,
  `docs/PROGRESS.md`, `docs/RESEARCH_DIRECTION.md`, `README.md` and the
  header of `HamCycle.lean` that used to say that the undirected problem was
  not formalized.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the graph code `ISet.encodeIS` / `ISet.decodeIS`, the language
`DirHamCycle` with `DHam.HamList`, `DHam.accB`, the certificate code and the
packer `DHam.vpδ`, the theorem `npHard_dirHamCycle`, the round `Clq.roundF`,
the counter machine `CnfS.absF`, the generic transducer machine, the scan
`anyComputableInPolyTime`, the combination `bothComputableInPolyTime` and
the negation `notComputableInPolyTime` were audited earlier
([statement](2026-12-23-statement-independent-audit.md),
[composition](2026-12-23-composition-counting-independent-audit.md),
[SAT](2026-12-24-sat-and-step-r1-independent-audit.md),
[Independent Set](2026-12-24-independent-set-independent-audit.md),
[Clique](2026-12-24-clique-independent-audit.md),
[universal language](2026-12-24-np-complete-independent-audit.md),
[closure](2026-12-24-closure-circuits-independent-audit.md),
[sanity checks](2026-12-23-sanity-checks-independent-audit.md),
[directed Hamiltonian cycle](2026-12-30-directed-hamiltonian-cycle-independent-audit.md)).
I did not re-audit them; I confirmed that this file uses those same
constants.

## Plain-language summary

An undirected graph is Hamiltonian if one can walk along its edges through
every vertex exactly once and arrive back at the start. The file claims a
Lean proof that deciding this is NP-complete: membership in NP by a verifier
that checks a listed cycle, and hardness by the classical "vertex splitting"
that turns a directed graph into an undirected one. The kernel accepted the
file. What a human has to judge is whether the language is this problem,
whether the comparison with Mathlib says what the documents say, whether the
splitting is the textbook one and is right in the small cases, whether the
machine computes it on every input, whether the verifier can be fooled, and
whether the documents say more than the theorems.

Outcome: **the theorems are as claimed and I found no flaw in them. No defect
of high or medium severity.**

- **The semantics is the undirected Hamiltonian cycle problem.** For three or
  more vertices `UHam.HasHamCycle n E` is the textbook definition: some
  cyclic arrangement of the numbers below `n`, each exactly once, in which
  neighbours in the arrangement are joined by a listed pair in one of the
  two orientations. Loops, the orientation, repeated pairs, the order of the
  list and pairs with a number `≥ n` do not matter (five theorems, and my
  tests). For fewer than three vertices the definition follows Mathlib: one
  vertex is a member, no vertex and two vertices are not. Only the
  one-vertex case differs from the plain textbook definition, and the
  documents do not say that it does (D1, low). Hardness does not depend on
  it: in scratch I proved, with the same map, that the variant without the
  convention is NP-hard.
- **The bridge to Mathlib says what the documents say.**
  `UHam.hasHamCycle_iff_isHamiltonian` has no hypothesis. Its right-hand
  side is `SimpleGraph.IsHamiltonian` of the simple graph on `Fin n` in
  which two different vertices are adjacent iff a listed pair joins them in
  one of the two orientations. It is a theorem about the definition and is
  not used as the definition, nor anywhere in the NP-completeness proof.
- **The splitting is the textbook one, with one added case.** Every vertex
  `v` becomes the path `3v, 3v+1, 3v+2` and every arc `(u, v)` the pair
  `(3u+2, 3v)`. The directed graph without vertices, which is a member of
  `DirHamCycle`, is mapped to a triangle. My own split graph equals the
  file's on every instance tried, and my two searches agree on all 66 067
  directed graphs with at most four vertices (loops included), on 66 066 arc
  lists in which endpoints may be out of range and on 531 with repeated
  arcs. The side condition of `UHam.split_iff` is needed; I kernel-checked a
  counterexample without it.
- **The reduction is computed as specified.** `UHam.uRed_spec` is a string
  equality for every bitstring. On all 2 097 151 bitstrings of length at
  most 20 the output equals the code that I build from my own decoding of
  the input, is a canonical code, carries the same `k`, and is a member of
  `UndirHamCycle` (my search) exactly when the input is a member of
  `DirHamCycle` (my search). 1 121 971 of these strings decode to a graph
  without vertices, where the two languages disagree; none is mishandled.
- **The verifier cannot be fooled, and this does not rest on my reading of
  it.** `UHam.uV_iff` says for every pair of bitstrings, with no hypothesis,
  that the verifier accepts exactly when the decoded instance has one
  vertex, or has at least three and the entries of the certificate are a
  Hamiltonian cycle of it in list form. I also failed to break it: 14 named
  attacks behave as predicted and the verifier agrees with my own acceptance
  condition on 162 600 further pairs.
- **The documents describe the file accurately.** I compared every sentence
  about this file with the printed statements and found no sentence that is
  stronger than what is proved. Findings (section 8): the one-vertex
  convention is not set against the textbook definition (D1); one sentence
  edited after the installation says "not proved anywhere in the
  repository" of strict formats and binary numbers, which holds only for the
  two Hamiltonian cycle problems (D2); the status line and the exception in
  the guide have to be updated after this audit (D3).

This is classical material (Karp 1972). It says nothing about whether
P = NP.

## Verification level

| Item | Level |
| --- | --- |
| The 173 theorems of `UndirHamCycle.lean` | kernel-checked (recompiled by me, about 13 s of processor time; output byte-identical to the stored evidence; recompiled once more with automatic implicit variables switched off) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| 5 statements `UHam.HasHamCycle n E` and 9 statements `¬ UHam.HasHamCycle n E` for hand-built graphs (section 2) | kernel-checked in scratch (`decide +kernel`; the negative ones through an enumeration lemma of mine built on `UHam.hasHamCycle_iff_list` and `UHam.uAccB_iff`) |
| `NPHard` for the language without the one-vertex convention, by the same map `UHam.uRed`; `¬ DHam.HasHamCycle 1 []` together with `UHam.HasHamCycle (sN 1) (sE ([] ++ [(0, 0)]) ++ sT 1)`, the counterexample to `split_iff` without its hypothesis | kernel-checked in scratch (axioms `propext`, `Classical.choice`, `Quot.sound`), built on the file's theorems; not in the repository |
| My re-derivation of the splitting argument (section 3) | informal argument; the formal counterparts are `UHam.split_complete` and `UHam.split_sound` |
| My deciders against the file's acceptance predicates over all orderings (70 162 undirected and 66 066 directed instances); the file's split graph against mine and directed against undirected Hamiltonicity (132 664 instances); `uRed w` against my own decoder, encoder and split graph, and membership of input and output (2 097 151 + 128 272 strings); `uV` against my own acceptance condition (162 600 pairs) | numerical exploration by `#eval` with my own implementations; evidence, not proof |
| Hamiltonian path; the travelling salesman problem; a strict format; binary vertex numbers; the variant without the one-vertex convention | not formalized; the documents say so, except for the last (D1) |

I did not read tactic bodies line by line. I read the header, the 24
definitions of the semantics, the split graph and the machines, the two
inductive types and the two instances, the full statements of the 78
theorems printed in section 1 and the first lines of all others, and the
proofs of `hasHamCycle_iff_list`, of the bridge (`ub_walk_of_chain` to
`hasHamCycle_iff_isHamiltonian`), of `split_zero`, `split_pos`, `split_iff`,
`up_perm_exists`, `up_core`, `split_sound`, `uVe_spec`, `uV_spec`, of the
four computability theorems and of the whole assembly part. The six
definitions that occur only inside proofs (`uv_nq`, `uv_st`, `uv_fold`,
`um_tr`, `um_st`, `um_pre`) I did not read.

## 1. Exact statements

Printed in scratch with `pp.fullNames`: 78 theorems of this file, 11
imported statements that its proofs rest on, and 26 definitions (17 of the
two Hamiltonian cycle files, the six classes, the three input codes). The
claims of the proof agent are verbatim what Lean prints:

```lean
def UHam.Adj (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)
def UHam.HasHamCycle (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  n = 1 ∨ (3 ≤ n ∧ ∃ s : Cycle ℕ, s.Nodup ∧ (∀ v, v ∈ s ↔ v < n) ∧ s.Chain (Adj E))
def UndirHamCycle : Language Bool :=
  {w | UHam.HasHamCycle (ISet.decodeIS w).2.1 (ISet.decodeIS w).1}
theorem inNP_undirHamCycle : InNP UndirHamCycle
theorem dirHamCycle_reducible_undirHamCycle : PolyTimeReducible DirHamCycle UndirHamCycle
theorem npHard_undirHamCycle : NPHard UndirHamCycle
theorem undirHamCycle_npComplete : NPComplete UndirHamCycle
theorem pEqNP_iff_inP_undirHamCycle : PEqNP ↔ InP UndirHamCycle
theorem UHam.hasHamCycle_iff_isHamiltonian (n : ℕ) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ (SimpleGraph.fromRel fun a b : Fin n => ((a : ℕ), (b : ℕ)) ∈ E).IsHamiltonian
theorem UHam.split_iff (n : ℕ) (E J : List (ℕ × ℕ)) (hJ : J = [] ∨ n = 0) :
    DHam.HasHamCycle n E ↔ HasHamCycle (sN n) (sE (E ++ J) ++ sT n)
theorem UHam.uRed_spec (w : List Bool) :
    uRed w = encodeIS (sE ((decodeIS w).1 ++ uOpen w) ++ sT (decodeIS w).2.1)
      (sN (decodeIS w).2.1) (decodeIS w).2.2
theorem UHam.uV_iff (x c : List Bool) :
    uV (x, c) = true ↔ (decodeIS x).2.1 = 1 ∨ (3 ≤ (decodeIS x).2.1 ∧
      HamList (Adj (decodeIS x).1) (fun v => v < (decodeIS x).2.1) (certList c))
```

- The five headline theorems have no argument at all. `InP`, `InNP`,
  `PEqNP`, `NPHard`, `NPComplete` and `PolyTimeReducible` print as the
  definitions of `Statement.lean` and `Composition.lean`
  (`PvsNpCertificates.InNP` and so on), `DirHamCycle` as the language of
  `HamCycle.lean`. `InNP` asks for a verifier `verify`, a polynomial `p`,
  `Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify)` and
  `x ∈ L ↔ ∃ c, c.length ≤ p.eval x.length ∧ verify (x, c) = true`.
- Name resolution. The file works inside `namespace UHam` with
  `open CnfS ISet Clq DHam`, and both `UHam` and `DHam` have a
  `HasHamCycle` and a `hasHamCycle_iff_list`. With full names: in
  `split_iff` and `split_pos` the left-hand side is `DHam.HasHamCycle` and
  the right-hand side `UHam.HasHamCycle`; `Adj` is `UHam.Adj`; `HamList`,
  `certList`, `encCert`, `accB` are `DHam`'s; `decodeIS`, `encodeIS`,
  `encEdge` are `ISet`'s. Nothing is shadowed.
- The bridge with `pp.explicit`: `@SimpleGraph.IsHamiltonian (Fin n)
  (instDecidableEqFin n) (Fin.fintype n) (SimpleGraph.fromRel fun a b =>
  (↑a, ↑b) ∈ E)`. The instances are the standard ones.
- Hypotheses, by a metaprogram over the constants of the module: of the 173
  theorems 124 have no hypothesis and 49 have one or more. The header's
  section "Hypotheses of helper theorems" names 48 of the 49 and states
  their hypotheses correctly; the remaining one is `UHam.split_noLoop`,
  whose only premise is the bounded quantifier `e ∈ sE E ++ sT n`. The
  module declares no axiom and no opaque constant.
- `uV_sound` holds for every certificate, of any length. `uV_complete`
  gives a certificate with `c.length ≤ x.length * x.length`, and
  `inNP_undirHamCycle` uses the polynomial `X * X`.

## 2. Is this the undirected Hamiltonian cycle problem?

### (a) What the definition says

`Cycle ℕ` is Mathlib's quotient of `List ℕ` by rotation. `s.Nodup` and
`v ∈ s` are the list notions, and `Cycle.Chain r ↑(a :: m)` is
`List.IsChain r (a :: m ++ [a])`. So for `3 ≤ n` the second disjunct of
`HasHamCycle n E` says: there is a list `v₁, …, vₙ` of the numbers below
`n`, each exactly once, with `Adj E vᵢ vᵢ₊₁` for all `i` and `Adj E vₙ v₁`.
`Adj E u v` holds iff `u ≠ v` and `(u, v)` or `(v, u)` is listed. That is the
textbook Hamiltonian cycle of the simple graph on `{0, …, n − 1}` whose
edges are the listed pairs: with `n ≥ 3` different vertices the `n` steps are
`n` different edges. The membership condition `v ∈ s ↔ v < n` is what keeps
a number `≥ n` out of the cycle; `Adj` itself does not mention `n`.

Theorems about the conventions, all without side conditions unless stated:
`hasHamCycle_noLoop` (loops can be dropped), `hasHamCycle_swap` (all pairs
reversed), `hasHamCycle_filter` (pairs with a number `≥ n` can be dropped),
`hasHamCycle_dedup`, `hasHamCycle_perm`, and the general
`hasHamCycle_congr` (only the adjacency between numbers below `n` matters).

### (b) The bridge to Mathlib

Read from Mathlib at the pinned revision
(`Mathlib/Combinatorics/SimpleGraph/Hamiltonian.lean`, `Basic.lean`,
`Mathlib/Data/List/Cycle.lean`):

- `SimpleGraph.fromRel r` has `Adj a b := a ≠ b ∧ (r a b ∨ r b a)`.
- `Walk.IsHamiltonian p` is `∀ a, p.support.count a = 1`;
  `Walk.IsHamiltonianCycle p` (for a closed walk) is `p.IsCycle` together
  with `p.tail.IsHamiltonian`: a cycle that, after its first step, visits
  every vertex exactly once.
- `SimpleGraph.IsHamiltonian G` is
  `Fintype.card α ≠ 1 → ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle`, with
  the remark "By convention, the singleton graph is considered to be
  Hamiltonian and the empty graph is not".

So the right-hand side of `hasHamCycle_iff_isHamiltonian` is: the simple
graph on `Fin n` whose edges are the listed pairs, with loops dropped
(`a ≠ b`), the orientation ignored (`r a b ∨ r b a`) and pairs with a number
`≥ n` ignored (such a pair is not of the form `(↑a, ↑b)` with `a b : Fin n`),
is Hamiltonian in Mathlib's sense. The theorem quantifies over every `n` and
every `E` and has no hypothesis. For `n = 0, 1, 2` its proof uses Mathlib's
`not_isHamiltonian_of_isEmpty`, `IsHamiltonian.of_card_eq_one` and
`not_isHamiltonian_of_card_eq_two`; for `3 ≤ n` it goes through
`hasHamCycle_iff_walk`, where the list `a :: m` becomes the closed walk with
support `a :: (m ++ [a])`. The documents describe this correctly. The bridge
compares one representation only (`fromRel` on `Fin n`), which the documents
also say.

### (c) Fewer than three vertices

| Vertices | The file, and Mathlib | A cycle through all vertices (at least three) | The cyclic arrangement alone |
| --- | --- | --- | --- |
| 0 | not a member (`not_hasHamCycle_zero`) | no | yes (`arrangement_zero`) |
| 1 | member, whatever is listed (`hasHamCycle_one`) | no | no (`not_arrangement_one`) |
| 2 | not a member, also with the edge (`not_hasHamCycle_two`) | no | yes iff the edge is listed (`arrangement_two`) |
| ≥ 3 | Hamiltonian cycle | the same | the same |

The second column is the definition of the graph theory textbooks (a
Hamiltonian cycle is a cycle that contains every vertex, and a cycle has at
least three vertices). The third column is what one gets when an ordering
`v₁, …, vₙ` with `{vᵢ, vᵢ₊₁}` and `{vₙ, v₁}` edges is read literally for
every `n`; the file proves the three `arrangement` theorems to show what its
case distinction changes.

My judgement: the conventions for no vertex and for two vertices agree with
the textbook definition. Membership of the graph with one vertex is a
convention of Mathlib, not the textbook definition. The header says that
Mathlib's conventions were "chosen for the convenience of the proof", "in
particular membership of every graph with one vertex", and
`docs/PROGRESS.md` and `docs/GUIDE.md` state the convention; none of them
says that the usual definition gives the opposite answer for one vertex
(D1). The choice is harmless for the result. The two languages differ
exactly on the strings that decode to `n = 1`, and the reduction never
produces such a string, because `sN n ≥ 3`. In scratch:

```lean
def HasHamCycleT (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  3 ≤ n ∧ ∃ s : Cycle ℕ, s.Nodup ∧ (∀ v, v ∈ s ↔ v < n) ∧ s.Chain (UHam.Adj E)
def UndirHamCycleT : Language Bool :=
  {w | HasHamCycleT (ISet.decodeIS w).2.1 (ISet.decodeIS w).1}
theorem red_T (w : List Bool) : w ∈ DirHamCycle ↔ UHam.uRed w ∈ UndirHamCycleT
theorem npHard_T : NPHard UndirHamCycleT
```

Both are kernel-checked with the standard axioms. Membership of
`UndirHamCycleT` in NP would need a verifier that rejects `n = 1`; I did not
write one.

### (d) The code, ill-formed strings, and the difference from `DirHamCycle`

The code is that of Independent Set: the codes of the pairs
(`true, true^u, false, true^v, false`), then `false, true^n, false, true^k`.
`encodeIS_mem_undirHamCycle` gives `encodeIS E n k ∈ UndirHamCycle ↔
HasHamCycle n E` for every `E`, `n`, `k`. The decoder is total. A string
that ends inside the pair list (at a pair boundary, inside a first or inside
a second number) decodes to the complete pairs read and to `n = 0`
(`decodeIS_cut_boundary`, `_first`, `_second`); a string that ends inside
the run for `n` decodes to the number of units read so far
(`decodeIS_cut_run`); what follows the `false` after the run for `k` is not
read. My own parser, written from this description, agrees with
`ISet.decodeIS` and with `UHam.uOpen` on all 2 097 151 bitstrings of length
at most 20.

The difference from `DirHamCycle` is the graph without vertices: there it is
a member (`DHam.hasHamCycle_zero`, the empty arrangement), here it is not.
Consequently the empty string and every string that ends inside the pair
list are members of `DirHamCycle` (`DHam.mem_dirHamCycle_of_zero`) and are
not members of `UndirHamCycle` (`nil_notMem_undirHamCycle`,
`cut_boundary_`, `cut_first_`, `cut_second_notMem_undirHamCycle`, in general
`notMem_undirHamCycle_of_zero`). The other differences are for one vertex
(directed: needs the loop; undirected: always a member) and two vertices
(directed: needs both arcs; undirected: never a member). By my deciders the
two languages disagree on 1 532 114 of the 2 097 151 bitstrings of length at
most 20. A consequence worth knowing: the code of a triangle cut after the
first unit of the run for `n` decodes to `n = 1` and is a member. The
documents state the rule from which this follows.

### (e) Hand-built instances

My decider tries all orderings (a depth-first search from the vertex 0, and
separately a brute force over all permutations of `0, …, n − 1`). For the
file I evaluated its acceptance predicate `UHam.uAccB E n` on all orderings
(`uAccB_iff` and `hasHamCycle_iff_list` are the kernel-checked links to
`HasHamCycle`) and the verifier machine `UHam.uV` on the canonical code with
the certificates of all orderings. Each instance was also evaluated with
"noise": all loops `(v, v)`, every pair three times (once reversed), and the
pairs `(n, n)`, `(0, n)`, `(n + 1, 0)`.

| Instance | Expected | All eight evaluations |
| --- | --- | --- |
| triangle; triangle listed as `(0,1), (2,1), (2,0)`; 4-cycle; `K4` minus an edge; `K4`; `K3,3`; prism | member | member |
| path on 3 vertices; star with three leaves; two disjoint triangles | not a member | not a member |
| Hamiltonian path but no cycle: path on 4 vertices; triangle with a pendant vertex; `K2,3` (every degree at least 2); two triangles sharing a vertex | not a member | not a member |
| the only cycle needs a number `≥ n`: 4-cycle listed with `n = 3`; 5-cycle listed with `n = 4`; 4-cycle plus an isolated fifth vertex | not a member | not a member |
| `n = 0` (empty list; with pairs) | not a member | not a member |
| `n = 1` (empty list; with the loop) | member | member |
| `n = 2` (no edge; the edge; the edge in both orientations) | not a member | not a member |

24 instances, 192 evaluations, no disagreement. Kernel-checked in scratch:
`HasHamCycle` for the triangle, the 4-cycle, the noisy `K4` minus an edge,
`K3,3` and the prism; `¬ HasHamCycle` for the path on 3 and on 4 vertices,
the star, the triangle with a pendant vertex, the 4-cycle with `n = 3`, the
5-cycle with `n = 4`, and the noisy path, star and 4-cycle with `n = 3`.

The Petersen graph (10 vertices, 15 edges): my search (also on the noisy
version) and my brute force over the 362 880 orderings that begin with 0
find no Hamiltonian cycle, and the file's `uAccB` accepts none of these
362 880 orderings. With the extra edge `{0, 2}` my list test and `uAccB`
both accept the same number, 8, of them.

Wider comparison of my decider with `uAccB` over all orderings: all 66 066
pair lists without repetition over `{0, …, n}²` for `n ≤ 3` (so with loops
and with pairs out of range) and all 4096 lists over the 12 ordered pairs of
four vertices: no disagreement. The numbers of members, 27 648 for `n = 3`
and 2430 for `n = 4`, are the ones I get by hand (`27 · 2¹⁰`;
`3 · 3⁴ + 6 · 3⁵ + 3⁶`).

## 3. The vertex splitting

### Exact description

```lean
def sE (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E.map fun e => (3 * e.1 + 2, 3 * e.2)
def sTri (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => [(3 * v, 3 * v + 1), (3 * v + 1, 3 * v + 2)]
def sT (n : ℕ) : List (ℕ × ℕ) := if n = 0 then [(0, 1), (1, 2), (2, 0)] else sTri n
def sN (n : ℕ) : ℕ := if n = 0 then 3 else 3 * n
```

For `n ≥ 1` the split graph of `(n, E)` has `3n` vertices; the vertex `v`
becomes the path `3v — 3v+1 — 3v+2` (entry, middle, exit), and every listed
pair `(u, v)` becomes the pair `(3u+2, 3v)`. `sE` is applied to every listed
pair, in the order of the list: a repeated arc gives a repeated pair, an arc
with an endpoint `≥ n` a pair with a number `≥ 3n`, a loop `(v, v)` the pair
`(3v+2, 3v)`.

This is the classical reduction from the directed to the undirected problem
(Karp 1972): every vertex is replaced by three vertices joined in a path,
and every arc `(u, v)` by an edge from the third vertex of `u` to the first
vertex of `v`. Here the three vertices of `u` are numbered `3u`, `3u+1`,
`3u+2`. The differences from the textbook:

1. `n = 0`. The textbook has no such case. Here the directed instance is a
   member and the graph without vertices is not, so `sN 0 = 3` and `sT 0` is
   a triangle. The images of the listed pairs are kept. They are harmless
   for two reasons: `split_zero` holds for an arbitrary list in front of the
   triangle; and in fact an image `(3u+2, 3v)` has both numbers below 3 only
   for `u = v = 0`, where it is the edge `(2, 0)` of the triangle, so the
   graph is exactly a triangle.
2. Loops, repeated arcs and arcs out of range are not removed. A loop
   matters only for `n = 1`: the directed graph with one vertex is a member
   exactly when `(0, 0)` is listed, and then `(2, 0)` closes the path
   `0, 1, 2` to a triangle. For `n ≥ 2` a loop is useless on both sides (a
   cycle through `3v, 3v+1, 3v+2` and back along the image would have only
   three vertices). With two vertices and both arcs the images `(2, 3)` and
   `(5, 0)` close the two paths to the cycle `0, 1, 2, 3, 4, 5`
   (`uRed_twoCycle`).

### `J` and the hypothesis of `split_iff`

`split_iff n E J hJ` is `split_pos` for `n ≥ 1` with `J = []`, and for
`n = 0` it is `split_zero` together with `DHam.hasHamCycle_zero`. `J` stands
for `uOpen w`, the unfinished pair that the transducer closes when the input
ends inside a pair (section 4); `uOpen_eq_nil` shows that it is empty unless
`n = 0`. The hypothesis `J = [] ∨ n = 0` is needed: for `n = 1`, `E = []`,
`J = [(0, 0)]` the left-hand side is false and the right-hand side is true
(the image `(2, 0)` closes the triangle). I kernel-checked both halves in
scratch. `uRed_mem` discharges the hypothesis with `uOpen_eq_nil`.

### My re-derivation (for `n ≥ 1`)

*From a directed cycle.* If `v₁ → v₂ → … → vₙ → v₁` is a Hamiltonian cycle,
replace every `vᵢ` by `3vᵢ, 3vᵢ+1, 3vᵢ+2`. Inside a triple the steps are the
fixed edges; the step from `3vᵢ+2` to `3vᵢ₊₁` is the image of the arc
`(vᵢ, vᵢ₊₁)`, and the closing step is the image of `(vₙ, v₁)`. All `3n ≥ 3`
numbers below `3n` occur once. For `n = 1` this is the triangle `0, 1, 2`
closed by the image of the loop.

*From a cycle of the split graph.* Residues modulo 3 tell the roles apart.
An image `(3u+2, 3v)` joins an exit with an entry, so a middle vertex `3v+1`
has exactly two neighbours, `3v` and `3v+2`. In a Hamiltonian cycle on at
least three vertices every vertex has two different neighbours on the
cycle, so the cycle contains `3v, 3v+1, 3v+2` consecutively for every `v`,
in this order or reversed. Orient the cycle so that the triple of the vertex
0 is passed from entry to exit. After an exit `3v+2` the next vertex is a
neighbour of it other than `3v+1`; the only other neighbours of an exit are
entries, so it is `3w` with `(v, w)` listed. The cycle neighbours of `3w+1`
are `3w` and `3w+2`, and `3w` was reached from outside, so the next vertex is
`3w+1` and the triple of `w` is passed from entry to exit as well. By
induction along the cycle every triple is passed forwards, and `v ↦ w` is a
cyclic permutation of the vertices along listed arcs: a directed
Hamiltonian cycle. (For `n = 1` the step after `2` is `0`, so `(0, 0)` is
listed.) An image with a number `≥ 3n` is never used, because the cycle
contains only numbers below `3n`.

`split_sound` formalizes exactly this: the successor permutation `τ` of the
cycle, `τ (τ x) ≠ x`, the inverse of `τ` if the triple of 0 is passed
backwards, `up_fwd_all` for "every triple forwards", `up_perm_exists` for
the permutation of the vertices, and `DHam.hs_hamList_of_perm`.

### Exploration (`#eval`, not proof)

My own split graph (my own function) against `sE E ++ sT n` and `sN n`, as
lists and as adjacency structures; and my directed search on `(n, E)`
against my undirected search on the file's split graph:

| Family | Instances | Directed members | Disagreements |
| --- | --- | --- | --- |
| all directed graphs with loops, `n = 0, 1, 2, 3, 4` | 1 + 2 + 16 + 512 + 65 536 | 1 + 1 + 4 + 120 + 19 104 | 0 |
| all arc lists over `{0, …, n}²` (endpoints may be out of range), `n ≤ 3` | 2 + 16 + 512 + 65 536 | 2 + 8 + 128 + 15 360 | 0 |
| `E ++ E.reverse ++ E` (repeated arcs), `n ≤ 3` | 531 | 126 | 0 |

The split lists are equal in every case (for `n = 0` to the images followed
by the triangle). My directed decider agrees with the file's `DHam.accB`
over all orderings on the 66 066 instances of the second row. Adding all
loops changes neither side for `n = 2, 3`.

## 4. The machine `uRed`

### What is proved

`uRed w = absF (trRun sδ sFin .e0 w) 0 0`: the transducer `sδ` (seven
states) writes instructions, and the counter machine `CnfS.absF` executes
them. `uRed_computable` composes the two existing machines. `uRed_spec` is
the string equality quoted in section 1, for every bitstring. Reading `sδ`
and `sFin`:

- in the pair list a pair marker is copied, every unit of a number is
  tripled, and the `false` after the first number is preceded by two more
  units: the pair `(u, v)` becomes the code of `(3u+2, 3v)`;
- the `false` that ends the pair list is held back; every unit of the run
  for `n` writes the pairs `(c, c+1)`, `(c+1, c+2)` with the counter `c` and
  adds 3 to it; the end of the run writes `false, true^c, false`; then the
  units of `k` are copied, and nothing is written after the next `false`;
- if the run for `n` is empty, the triangle and the number 3 are written;
- at the end of the input: inside a first number `u` the pair is closed as
  `(3u+2, 0)`, inside a second number as `(3u+2, 3v)`, and in both cases, as
  at a pair boundary, the triangle and `false, true^3, false` follow; inside
  the run for `n` after `m ≥ 1` units, `false, true^{3m}, false` follows.

So an input that ends inside the pair list is mapped to the code of a graph
on three vertices: the images of the complete pairs, the image of the closed
unfinished pair if there is one, the triangle; `k = 0`
(`uRed_cut_boundary`, `uRed_cut_first`, `uRed_cut_second`). An input that
ends inside the run for `n` after `m` units is mapped to
`encodeIS (sE E ++ sT m) (sN m) 0` (`uRed_cut_run`). Examples from my
evaluation: `[]` gives the triangle; `[true]` gives
`[(2,0), (0,1), (1,2), (2,0)]` on 3 vertices; `[true, true, false, true]`
gives `[(5,3), (0,1), (1,2), (2,0)]` on 3 vertices;
`[false, true, true]` gives `[(0,1), (1,2), (3,4), (4,5)]` on 6 vertices;
`[false, true, false, true, true]` and the same string followed by
`false, true, true` both give `[(0,1), (1,2)]` on 3 vertices with `k = 2`.

`k` is copied in every case: the third component of the output is
`(decodeIS w).2.2`. Every output is a canonical code: `uRed_spec` equates it
with a value of `encodeIS`. The output can contain repeated pairs and pairs
out of range, and no loop (`split_noLoop`); the documents say so.

`uRed_mem` is `uRed_spec`, `encodeIS_mem_undirHamCycle` and `split_iff`. It
holds for every bitstring; nothing is assumed about the input.

### Exploration (`#eval`, not proof)

For every string `w` I computed: `uRed w`; the code that I build from my own
parser, my own split graph and my own encoder; the right-hand side of
`uRed_spec` with the file's functions; my parse of the output and its
re-encoding; my directed search on my parse of `w` and my undirected search
on my parse of `uRed w`.

| Inputs | Strings | Output ≠ my code | Output not canonical | `k` not copied | `w ∈ Dir` ≠ `uRed w ∈ Undir` |
| --- | --- | --- | --- | --- | --- |
| all bitstrings of length ≤ 20 | 2 097 151 | 0 | 0 | 0 | 0 |
| codes of all directed graphs with `n ≤ 3`, `k ∈ {0, 2}`: every prefix and four extensions | 34 938 | 0 | 0 | 0 | 0 |
| the same for `n = 2` with arcs over `{0, 1, 2}²` | 33 280 | 0 | 0 | 0 | 0 |
| the same for 503 directed graphs with `n = 4` | 60 054 | 0 | 0 | 0 | 0 |

Among the strings of length at most 20, 1 210 372 are members of
`DirHamCycle` by my search: 1 121 971 decode to `n = 0`, 88 401 to
`n ≥ 1`; 97 228 end inside a pair. The extensions in the other rows are
`false`, `false, true, true, false, true`, `true` and `true, false, true`
appended to the code. The strings of the last three rows contain 2534,
2304 and 3054 members with `n ≥ 1`.

## 5. Is the NP verifier sound and complete?

### What is proved

`uV p = (uCl p).any (!·) || ((uCl p).any id && !uVe p)`. The classifier
`ncδ` follows the decoder on the instance and counts the units of `n` up to
three (`uCl_spec`: the output is `[false]` for `n = 1`, `[true]` for
`n ≥ 3`, empty otherwise). `uVe` is the error test of the directed verifier
with the writer `uwδ`, which counts a listed pair as the arc `(i, j)` when it
is `(i, j)` or `(j, i)`. `uV_spec` equates `uV (x, c)` with
`uAccB (decodeIS x).1 (decodeIS x).2.1 (certList c)` for every pair, and
`uAccB_iff` turns this into `uV_iff` (section 1). `uV_iff` has no hypothesis:
it covers ill-formed instances, arbitrary certificates and trailing bits.
`certList c` is the list of the lengths of the runs of `true` that are
closed by a `false`; units after the last `false` are dropped.

The theorem that connects the right-hand side of `uV_iff` with the semantics
is `UHam.hasHamCycle_iff_list`. `uV_sound` follows for every certificate.
`uV_complete`: for `n = 1` the empty certificate; otherwise `encCert l` for
a Hamiltonian list `l`, of length `Σ (v + 1) ≤ n · n` (`encCert_length_le`,
`hamList_length_lt`), and `n ≤ |x|` (`vf_decG_le`), so `|c| ≤ |x|²`. The
bound in `inNP_undirHamCycle` is this polynomial. `uV_computable` combines
two scans of the classifier's output, the error test (packer, two rounds,
writer, scan) and a negation; no new machine is written.

For an instance with one vertex every certificate is accepted. This is
consistent: such an instance is a member whatever is listed, soundness is
proved for every certificate, and the definition of NP asks only for the
existence of a certificate.

### Attempts to break it (`#eval`, not proof)

Named attacks, all with the predicted verdict: on the triangle listed as
`(0,1), (2,1), (2,0)` the certificates `0,1,1` (repeated vertex), `0,1,2,0`
(repeated at the end), `0,1` (missing vertex), `0,1,3` and `0,1,2,3` (entry
`≥ n`), the empty certificate and `true, true, true` are rejected, and
`1,0,2`, also followed by two units, is accepted; on the 4-cycle `0,2,1,3`
(non-adjacent step) is rejected and `2,1,0,3` accepted; on the path
`0 — 1 — 2` the list `0,1,2` (wrong closing step) is rejected; with all
loops listed, `0,0,1,2` (a step along a loop) is rejected, and with only the
loops listed `0,1,2` is rejected.

Against my own acceptance condition (my parser, my certificate reader, my
list test):

| Instance strings | Certificates | Pairs | Accepted | Disagreements |
| --- | --- | --- | --- | --- |
| the triangle listed as `(0,1), (2,1), (2,0)` | all of length ≤ 10 | 2047 | 30: the six orderings of `0, 1, 2`, each with up to four trailing units | 0 |
| the 4-cycle; `K4` minus the edge `{0, 2}` | all of length ≤ 11 | 2 × 4095 | 16 each: the eight orderings along the cycle, with at most one trailing unit | 0 |
| the path on 3 vertices; the path with all loops; the 4-cycle listed with `n = 3` | all of length ≤ 10 | 3 × 2047 | 0 | 0 |
| two vertices with the edge in both orientations; two vertices without pairs; five strings that decode to `n = 0` (`[]`, `[false]`, `[false, false, true]`, `[true, true]`, a code with `n = 0` and three pairs) | all of length ≤ 10 | 7 × 2047 | 0 | 0 |
| four strings that decode to `n = 1` (among them `[false, true]`, which ends inside the run for `n`, and a code that lists `(5, 7), (1, 0)`) | all of length ≤ 10 | 4 × 2047 | all | 0 |
| the triangle code followed by `false, true, false, false, true`; with `k = 2`; cut after the third unit of `n` | all of length ≤ 10 | 3 × 2047 | 30 each | 0 |
| the triangle code cut after the second unit of `n`, after the first, before the first, at the last pair boundary, inside the last pair | all of length ≤ 8 | 5 × 511 | 0, all, 0, 0, 0 | 0 |
| all 255 bitstrings of length ≤ 7 | all of length ≤ 7 | 65 025 | 10 965 = 43 · 255 | 0 |
| all 64 graphs on four vertices | the codes of all 781 lists of length ≤ 4 over `{0, …, 4}` | 49 984 | 96 = 3 · 8 + 6 · 8 + 24 | 0 |

162 600 pairs in all, no disagreement, and my certificate reader agrees with
`DHam.certList` on every certificate. The 10 965 accepted pairs of the
eighth row are a multiple of 255, as they must be if exactly the strings
that decode to `n = 1` are accepted, with every certificate. The 96 of the
last row is the number of orderings that are Hamiltonian cycles in the ten
Hamiltonian graphs on four labelled vertices (three 4-cycles and six graphs
`K4` minus an edge with 8 each, `K4` with 24). For the triangle, the 4-cycle
and `K4` minus an edge the shortest accepted certificate has 6, 10 and 10
symbols; the bounds `|x|²` are 400, 900 and 1369. In section 2(e) the
verifier was also run on the canonical codes of the 24 hand-built instances,
clean and noisy, with the certificates of all orderings.

## 6. Circularity; hole search

`npHard_undirHamCycle` is `npHard_of_reducible npHard_dirHamCycle
dirHamCycle_reducible_undirHamCycle`. `HamCycle.lean` imports `Clique`,
`Complement` and Mathlib only, and no other Lean file refers to a
declaration of this file (the root file imports it, and `HamCycle.lean`
names it in two comments), so hardness comes from the directed problem
through the reduction and nothing in the chain depends on this file.
Membership in NP does not use hardness. The bridge
`hasHamCycle_iff_isHamiltonian` and `hasHamCycle_iff_walk` are used nowhere
outside the bridge section; the definition, the verifier and the reduction
do not mention `SimpleGraph`.

Hole search outside the header comment: no `sorry`, `admit`, `axiom`
(other than in the 173 `#print axioms` lines), `native_decide`, `unsafe`,
`implemented_by`, `extern`, `opaque`, `set_option`, `macro`, `notation`,
`#eval`, `partial`, `decreasing_by`, `termination_by`, `import all`,
`private`, `attribute`, `class`, `noncomputable`. Two instances
(`sq_fintype`, `nq_fintype`, `Fintype` for the state types of the two new
transducers) and two `deriving DecidableEq`. The file is a module with
`@[expose] public section`, as the other files. `decide +kernel` occurs 18
times, each on a closed term (nine values of the verifier, four of the
reduction, three acceptance checks for the sanity examples, the output of
the triangle instructions, one base case); the axiom lines confirm that no
compiler axiom is involved. Plain `decide` is used only for closed facts
about numerals and about lists of at most three elements.

## 7. Recompilation and axiom lines

`cd formalization && ./lakew env lean PvsNpCertificates/UndirHamCycle.lean`:
exit code 0, no warning, 173 lines, byte-identical to
[`replay-UndirHamCycle.txt`](../../formalization/evidence/replay-UndirHamCycle.txt)
(SHA-256 `4f85a6b9…213810f` for both). The file has 173 theorems and 173 `#print axioms` lines, and the
two sets of names are equal. 89 lines report `propext`, `Classical.choice`,
`Quot.sound`; 46 `propext`, `Quot.sound`; 21 `propext`; 2 `Quot.sound`; 15
no axiom. The five headline theorems report the three standard axioms.

Automatic implicit variables. `formalization/lakefile.toml` switches them
off for the library, but a file compiled on its own does not receive the
option. I checked it in two ways: I recompiled the file with
`-DautoImplicit=false -DrelaxedAutoImplicit=false` (exit code 0, the same
output), and the build trace of the module in
`.lake/build/lib/lean/PvsNpCertificates/UndirHamCycle.trace` records both
options. The compiled library is newer than the sources of this file and of
`HamCycle.lean`.

## 8. Defects and document sentences

I compared every sentence of the PROGRESS section, of the GUIDE row, of the
entry in `docs/LEAN_VERIFICATION.md`, of the README sentence and of the
header comment with the printed statements. Every theorem that is named
exists and says what the sentence says; the nine names in
`docs/LEAN_VERIFICATION.md` exist; "about 3100 lines", "seven states",
"nine examples", `|x|^2` are correct. I found no sentence that claims more
than is proved. The replacements are in `replacements.json` in my scratch
directory; their numbers are given below.

**D1 (low; omission; `docs/PROGRESS.md`).** The documents present
membership of the graph with one vertex as Mathlib's convention, chosen for
convenience, but do not say that the plain textbook definition (a cycle
through all vertices) gives the opposite answer for that graph; the nearest
statement is that the condition on the cyclic arrangement alone "fails for
one vertex". A reader who compares the language with a textbook should be
told, together with the fact that makes it harmless: the two readings
differ only on strings that decode to `n = 1`, and the outputs of the
reduction have at least three vertices. Replacement 3 adds this to the
paragraph about the conventions. The variant is not formalized in the
repository; `npHard_T` above exists only in my scratch files.

**D2 (low; a sentence wider than the facts; `docs/PROGRESS.md`, and the
header of `HamCycle.lean`).** After the installation the "Not proved"
paragraph of the directed section was reworded to "Not proved anywhere in
the repository: Hamiltonian path … ; a strict format in which only canonical
codes are members …; the variant with binary vertex numbers." Read as
written this contradicts `StrictGraphs`, `SubsetSumStrict` and `Partition`,
which prove strict formats, and the binary results. What is meant, and
true, is: not for the two Hamiltonian cycle problems. Replacement 4 says so.
The header of `HamCycle.lean` has the same wording ("Anywhere in the
repository: … a strict format … ; binary vertex numbers; any restriction to
special graph classes"); replacement 5, a comment change, is for the
coordinator to schedule.

**D3 (required updates, not defects).** The status line of the PROGRESS
section still reads "not yet independently audited" (replacement 1).
`docs/GUIDE.md` says that each of the 50 files "except the most recent,
`UndirHamCycle`" is in the scope of a report (replacement 2). No total is
changed.

The other edits of commit `f848a99` are correct: the list of results, the
diagram (`Directed Hamiltonian Cycle ─── Undirected Hamiltonian Cycle`), the
paragraph and the table about strict formats, the `HamCycle` and
`StrictGraphs` rows and "What is not established" in `docs/GUIDE.md`; the
list near the end of `docs/PROGRESS.md`; `docs/RESEARCH_DIRECTION.md`;
`README.md`; lines 33 to 36 of the header of `HamCycle.lean`. I found no
sentence in these four documents, or in the synthesis reports under
`research/reports/` (none of which mentions Hamiltonian cycles), that the
file makes out of date beyond D3.

Notes that need no change:

- The GUIDE row says that the reduction "maps a directed instance without
  vertices to a triangle". The output can list further pairs (the images),
  but as a graph it is exactly a triangle (section 3, difference 1).
- The header's list of helper theorems with hypotheses is complete
  (section 1).
- `docs/LEAN_VERIFICATION.md` reports a recompilation of every registered
  file with the option against automatic implicit variables on 2026-12-25,
  before this file existed. Section 7 supplies the same check for this file.

## Non-standard conventions and my judgement

1. The Independent Set code with the third component `k` ignored and a total
   decoder: convenience, stated in all documents. Every bitstring is an
   instance; a strict format is not defined.
2. Mathlib's conventions for fewer than three vertices: convenience, stated.
   The one-vertex case deviates from the textbook definition (D1); the cases
   of no vertex and two vertices do not.
3. Loops, orientation, repetitions, order and pairs out of range are
   irrelevant: the natural reading of a pair list as a simple graph, stated,
   and proved as theorems.
4. A string that ends inside the pair list is not a member, the opposite of
   `DirHamCycle`: a consequence of 2 and of the total decoder, stated.
5. The certificate format of the directed problem, with units after the last
   `false` dropped; every certificate accepted for one vertex: convenience,
   stated.
6. In the reduction: the triangle for `n = 0` with the images kept, the
   closed unfinished pair, the copied `k`, the numbering `3v, 3v+1, 3v+2`:
   stated in the header and in `docs/PROGRESS.md`.

None of these weakens the theorem. The language is the undirected
Hamiltonian cycle problem on pair lists in a lenient unary format.

## Unresolved steps and next obligations

Nothing is open in the file. Not formalized, as the documents say:
Hamiltonian path, the travelling salesman problem, a strict format and
binary vertex numbers for the two Hamiltonian cycle problems, special graph
classes, a machine for the reduction from the undirected to the directed
problem. Not formalized and not yet said (D1): the variant in which the
graph with one vertex is not a member; its NP-hardness is immediate from
`uRed_spec` (scratch), its membership in NP needs the classifier to reject
`n = 1`.

## Scope and outcome of this review

Performed: exact statements and a census of hypotheses; reading of Mathlib's
`IsHamiltonian`, `IsHamiltonianCycle`, `fromRel`, `Cycle`, `Cycle.Nodup`,
`Cycle.Chain`; 24 hand-built instances and the Petersen graph against my
own deciders, 14 of the statements kernel-checked; an exact description of
the split graph, a comparison with the textbook reduction and an independent
re-derivation of both directions; a kernel-checked counterexample to
`split_iff` without its hypothesis and a kernel-checked hardness proof for
the variant without the one-vertex convention; `#eval` comparison of the
split graph and of directed with undirected Hamiltonicity on 132 664
instances, of the reduction with my own decoder, encoder and split graph and
of membership before and after on 2 225 423 strings, and of the verifier
with my own acceptance condition on 162 600 pairs; hole search;
recompilation, with and without the option against automatic implicit
variables, and comparison with the evidence; every sentence of the four
documents and of the header about this file, and the edits of `f848a99`,
compared with the statements.

Not covered by my tests: directed graphs with more than four vertices in the
comparison of the split graph (and with five or more vertices nothing but
the kernel-checked `split_iff`); bitstrings longer than 20 symbols other
than codes of directed graphs with at most four vertices, their prefixes and
four extensions, so that the only directed members with three or more
vertices among the exhaustively tested strings are the 20-symbol codes of
the directed triangle; my searches were compared with the search over all
orderings only up to four vertices (and on the hand-built instances up to
six, on the Petersen graph with the first vertex fixed); the verifier was
run only on instances with at most six vertices and, exhaustively, on
certificates of at most 11 symbols. Not performed: line-by-line reading of
tactic proofs (kernel-checked); a re-audit of `HamCycle.lean`, of the graph
code, of the imported machines and of Mathlib's definitions, which I read
but did not examine beyond their statements; an examination of the running
time beyond the type `TM2ComputableInPolyTime`; `lakew build` and the replay
script (not permitted in this review).

Verdict: **accepted. No high or medium defect.** The language is the
undirected Hamiltonian cycle problem on pair lists in the unary graph code
of `IndependentSet.lean`, with Mathlib's conventions for fewer than three
vertices; its definition is proved equivalent, without hypothesis, to
Mathlib's `SimpleGraph.IsHamiltonian` for the graph that the pair list
defines on `Fin n`; the reduction from the directed problem is the textbook
vertex splitting, with a triangle for the graph without vertices, and is
computed exactly as specified on every bitstring; the verifier's acceptance
is characterised exactly by a kernel-checked statement without side
conditions. Recommended document changes: D1, D2 (low) and the two updates
of D3.
