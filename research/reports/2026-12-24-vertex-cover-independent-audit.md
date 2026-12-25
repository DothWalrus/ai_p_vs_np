# Independent audit of `VertexCover.lean` (Vertex Cover is NP-complete)

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:

- [`VertexCover.lean`](../../formalization/PvsNpCertificates/VertexCover.lean)
  (709 lines, SHA-256 `07d06d1d…0e75b7c3`), at commit `4da24d7`, clean
  working tree;
- its description in `docs/PROGRESS.md` (section "Vertex Cover is
  NP-complete"), `docs/LEAN_VERIFICATION.md`, `docs/GUIDE.md` and
  `README.md`, and, for completeness, the neighbouring Independent Set
  section of `docs/PROGRESS.md` and `docs/RESEARCH_DIRECTION.md`.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the language `ThreeSat`, and the language `IndependentSet` with
its code `ISet.encodeIS` and decoder `ISet.decodeIS` were audited earlier
([Independent Set](2026-12-24-independent-set-independent-audit.md) and the
reports it cites) and were not re-audited. I only confirmed that this file
uses those same constants.

## Plain-language summary

The file claims a Lean proof that the Vertex Cover problem (does a graph have
at most `k` vertices that together touch every edge?) is NP-complete for this
repository's definitions. The Lean kernel accepted the file. This audit
checked what the kernel cannot: that the theorems say what the prose says,
that the language deserves the name "Vertex Cover", that the reduction is a
genuine and correct transformation in both directions, that membership in NP
and hardness do not depend on each other, and that the documents are
accurate.

Outcome: **the theorems are as claimed and I found no flaw in them.** The
semantic definition is the textbook one on every instance whose edges all lie
in range, and on other instances it is the textbook problem after the
out-of-range edges are deleted. The reduction is one fixed string
transformation, correct for every bitstring in both directions. There is no
defect of high or medium severity. There are six low-severity documentation
points (section 7): two sentences elsewhere in the documents that still say
Vertex Cover is not formalized, a stale status line, one ambiguous sentence,
one incomplete list of conventions, and three key lemmas without their own
axiom line.

This is classical material (Karp 1972). It says nothing about whether Vertex
Cover is in P, and nothing about P versus NP.

## Verification level

| Item | Level |
| --- | --- |
| The theorems of `VertexCover.lean` | kernel-checked (recompiled by me; output identical to the stored evidence) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| My re-derivation of the transformation's correctness (section 3) | informal argument; the formal counterparts are `VCov.hasIndepSet_iff_hasCover_gad` and `VCov.hasCover_iff_hasIndepSet_gad` |
| That a stricter code format (rejecting out-of-range edges) gives a polynomially equivalent problem | informal argument, not formalized |
| That the unary and binary encodings give polynomially equivalent problems | informal argument, not formalized (same as for Independent Set) |
| Evaluations of `vcRed` on sample strings by `#eval` | exploration, not proof; five of them are also kernel-checked by `decide` |

I did not read tactic bodies line by line, did not run `lakew build`, the
replay script or the bootstrap, changed no Git state, used no network, and
edited no existing file. Scratch files were kept outside the repository and
are not part of it; the commands and results are reproduced here.

Replay:

```sh
cd formalization && ./lakew env lean PvsNpCertificates/VertexCover.lean
```

## 1. Exact statements

Printed with `pp.fullNames` (prefix `PvsNpCertificates.` dropped here):

```text
vertexCover_npComplete : NPComplete VertexCover
independentSet_reducible_vertexCover : PolyTimeReducible IndependentSet VertexCover
vertexCover_reducible_independentSet : PolyTimeReducible VertexCover IndependentSet
threeSat_reducible_vertexCover : PolyTimeReducible ThreeSat VertexCover
inNP_vertexCover : InNP VertexCover
npHard_vertexCover : NPHard VertexCover
pEqNP_iff_inP_vertexCover : PEqNP ↔ InP VertexCover

VCov.hasCover_iff_hasIndepSet : ∀ (n : ℕ) (E : List (ℕ × ℕ)), ∀ k ≤ n,
  VCov.HasCover n E k ↔ ISet.HasIndepSet n E (n - k)
VCov.hasIndepSet_gad : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (j : ℕ),
  ISet.HasIndepSet (n + 2) (VCov.gad E) (j + 1) ↔ ISet.HasIndepSet n E j
VCov.hasIndepSet_iff_hasCover_gad : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ),
  ISet.HasIndepSet n E k ↔ VCov.HasCover (n + 2) (VCov.gad E) (n + 1 - k)
VCov.hasCover_iff_hasIndepSet_gad : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ),
  VCov.HasCover n E k ↔ ISet.HasIndepSet (n + 2) (VCov.gad E) (n + 1 - k)
VCov.vcRed_spec : ∀ (w : List Bool),
  VCov.rRel (VCov.rEnd ISet.DMode.e0 w) (ISet.decodeIS w) (ISet.decodeIS (VCov.vcRed w))
VCov.vcRed_encodeIS : ∀ (E : List (ℕ × ℕ)) (n k : ℕ),
  ISet.decodeIS (VCov.vcRed (ISet.encodeIS E n k)) = (VCov.gad E, n + 2, n + 1 - k)
VCov.vcRed_mem_vertexCover : ∀ (w : List Bool),
  w ∈ IndependentSet ↔ VCov.vcRed w ∈ VertexCover
VCov.vcRed_mem_independentSet : ∀ (w : List Bool),
  w ∈ VertexCover ↔ VCov.vcRed w ∈ IndependentSet
VCov.vcRed_computable :
  Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits VCov.vcRed)
VCov.encodeIS_mem_vertexCover : ∀ (E : List (ℕ × ℕ)) (n k : ℕ),
  ISet.encodeIS E n k ∈ VertexCover ↔ VCov.HasCover n E k
VCov.isCover_iff_simpleGraph : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (C : Finset ℕ),
  (∀ e ∈ E, e.1 ≠ e.2) →
    (VCov.IsCover n E C ↔ (∀ v ∈ C, v < n) ∧
      (SimpleGraph.fromRel fun a b => (a, b) ∈ E ∧ a < n ∧ b < n).IsVertexCover ↑C)
VCov.isCover_iff_isIndep_compl : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (C : Finset ℕ),
  (∀ v ∈ C, v < n) → (VCov.IsCover n E C ↔ ISet.IsIndep n E (Finset.range n \ C))
VCov.isIndep_iff_isClique_compl : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ),
  (∀ e ∈ E, e.1 ≠ e.2) →
    (ISet.IsIndep n E S ↔ (∀ v ∈ S, v < n) ∧
      (SimpleGraph.fromRel fun a b => (a, b) ∈ E)ᶜ.IsClique ↑S)
VCov.hasCover_of_le : ∀ {n k : ℕ} (E : List (ℕ × ℕ)), n ≤ k → VCov.HasCover n E k
VCov.hasCover_mono : ∀ {n k k' : ℕ} {E : List (ℕ × ℕ)},
  k ≤ k' → VCov.HasCover n E k → VCov.HasCover n E k'
VCov.isCover_loop : ∀ {n : ℕ} {E : List (ℕ × ℕ)} {C : Finset ℕ},
  VCov.IsCover n E C → ∀ {u : ℕ}, (u, u) ∈ E → u < n → u ∈ C
VCov.nil_mem_vertexCover : [] ∈ VertexCover
VCov.edge_mem_vertexCover : ISet.encodeIS [(0, 1)] 2 1 ∈ VertexCover
VCov.edge_notMem_vertexCover : ISet.encodeIS [(0, 1)] 2 0 ∉ VertexCover
VCov.triangle_mem_vertexCover : ISet.encodeIS [(0, 1), (1, 2), (0, 2)] 3 2 ∈ VertexCover
VCov.triangle_notMem_vertexCover : ISet.encodeIS [(0, 1), (1, 2), (0, 2)] 3 1 ∉ VertexCover
VCov.vertexCover_ne_zero : VertexCover ≠ 0
VCov.vertexCover_ne_top : VertexCover ≠ ⊤
```

Definitions, as printed:

```text
def VCov.IsCover : ℕ → List (ℕ × ℕ) → Finset ℕ → Prop :=
  fun n E C => (∀ v ∈ C, v < n) ∧ ∀ e ∈ E, e.1 < n → e.2 < n → e.1 ∈ C ∨ e.2 ∈ C
def VCov.HasCover : ℕ → List (ℕ × ℕ) → ℕ → Prop :=
  fun n E k => ∃ C, VCov.IsCover n E C ∧ C.card ≤ k
def VertexCover : Language Bool :=
  {w | VCov.HasCover (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}
def VCov.gad : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  fun E => List.map (fun e => (e.1 + 2, e.2 + 2)) E ++ [(0, 1)]
def VCov.vcRed : List Bool → List Bool :=
  fun w => CnfS.absF (Universal.trRun VCov.rδ VCov.rFin VCov.RQ.e0 w) 0 0
def VCov.rRel : Bool → List (ℕ × ℕ) × ℕ × ℕ → List (ℕ × ℕ) × ℕ × ℕ → Prop :=
  fun b x y => b = false ∧ x.2 = (0, 0) ∧ y.2 = (0, 0) ∨ y = (VCov.gad x.1, x.2.1 + 2, x.2.1 + 1 - x.2.2)
```

Findings.

- The seven headline theorems have no hypotheses and no hidden arguments.
- `NPComplete`, `NPHard`, `PolyTimeReducible`, `InNP`, `InP`, `PEqNP`,
  `IndependentSet` and `ThreeSat` print as the existing definitions of
  `Statement.lean`, `Composition.lean`, `IndependentSet.lean` and
  `CnfSat.lean`. The file declares none of these names; every name it
  declares is new (`VertexCover`, the seven theorems, and names under
  `VCov`). Nothing is shadowed.
- `VertexCover` uses exactly `ISet.decodeIS`, the decoder of
  `IndependentSet`; only `HasIndepSet` is replaced by `HasCover`.
- The two membership theorems `VCov.vcRed_mem_vertexCover` and
  `VCov.vcRed_mem_independentSet` are stated for **all** bitstrings `w`,
  with no well-formedness condition.
- The only hypotheses anywhere are `k ≤ n` in `hasCover_iff_hasIndepSet`
  (not strictly necessary: for `k > n` both sides are true, the right-hand
  side because `n - k = 0`; the hypothesis only makes the statement
  slightly weaker than it could be and is discharged at every use),
  `∀ v ∈ C, v < n` in `isCover_iff_isIndep_compl`, and loop-freeness
  in the two Mathlib bridges (necessary for the first; see section 2).

## 2. Is this really Vertex Cover?

**Semantics.** A graph is a number `n` and a list of pairs `E`.
`IsCover n E C` says every element of `C` is below `n` and every listed pair
with both entries below `n` has an entry in `C`. `HasCover n E k` asks for
such a `C` with at most `k` elements. On an instance whose listed pairs all
have both entries below `n` this is word for word the textbook decision
problem. Points checked:

- "At most `k`" and "exactly `k`" are equivalent for `k ≤ n`, because a
  superset (within the vertices) of a cover is a cover. Scratch lemma
  `hasCover_exact` (kernel-checked):
  `k ≤ n → (HasCover n E k ↔ ∃ C, IsCover n E C ∧ C.card = k)`.
- The condition is symmetric in the two endpoints, so a pair is an
  unordered edge in effect.
- The requirement `∀ v ∈ C, v < n` matters: without it a cover could use
  names that are not vertices. It is present.

**Hand-built instances** (kernel-checked in scratch through
`VCov.encodeIS_mem_vertexCover` and a decidable reformulation over subsets
of `range n`, itself proved equivalent to `HasCover`):

| Graph | `k` | Result |
| --- | --- | --- |
| one edge on 2 vertices | 0 / 1 | not a member / member |
| triangle | 1 / 2 | not a member / member |
| path on 3 vertices | 0 / 1 | not a member / member |
| star with 3 leaves (4 vertices) | 0 / 1 | not a member / member |
| two disjoint edges (4 vertices) | 1 / 2 | not a member / member |
| cycle on 5 vertices | 2 / 3 | not a member / member |
| edges `(1,0),(0,1),(1,0)` on 2 vertices | 0 / 1 | not a member / member |
| loop `(0,0)` on 1 vertex | 0 / 1 | not a member / member |
| loops `(0,0),(1,1)` on 2 vertices | 1 | not a member |
| edge `(0,5)` on 2 vertices | 0 | member (edge ignored) |
| loop `(5,5)` on 2 vertices | 0 | member (edge ignored) |
| edge `(0,1)` on 0 vertices | 0 | member (edge ignored) |
| edges `(0,5),(0,1)` on 2 vertices | 0 | not a member |

All agree with the textbook answers, with out-of-range edges deleted.

**Decoder on ill-formed strings** (kernel-checked by `decide`; `T`/`F` for
`true`/`false`):

| String | Decoded `(E, n, k)` | In `VertexCover`? |
| --- | --- | --- |
| empty | `([], 0, 0)` | yes (`VCov.nil_mem_vertexCover`) |
| `T` (cut inside an edge) | `([], 0, 0)` | yes |
| `TTFT` (cut inside the second endpoint) | `([], 0, 0)` | yes |
| `TFTF TT` (cut inside a second edge) | `([(0,1)], 0, 0)` | yes (no vertices, edge ignored) |
| `TFTF F T` (cut inside `n`, so far `n = 1`) | `([(0,1)], 1, 0)` | yes (edge out of range) |
| `TFTF F TT` (cut inside `n`) | `([(0,1)], 2, 0)` | **no** |
| `TFTF F TT F` (no `k`) | `([(0,1)], 2, 0)` | **no** |
| `TFTF F TT F T` = `encodeIS [(0,1)] 2 1` | `([(0,1)], 2, 1)` | yes |
| the previous string `++ FTT` (trailing bits) | `([(0,1)], 2, 1)` | yes |
| `TFTF F TT F ++ T` | `([(0,1)], 2, 1)` | yes |
| `FFT` | `([], 0, 1)` | yes |

Two differences from Independent Set follow from the change of meaning of
`k` and should be known:

- A string that ends before the run for `k` has `k = 0`. For Independent
  Set that makes it a member. For Vertex Cover it is a member only if no
  listed edge has both endpoints in range (the two "no" rows above).
  Strings that end inside the edge list are still always members
  (`n = 0`).
- A `true` appended to a code raises `k` by one, which here can only turn a
  non-member into a member (`VCov.hasCover_mono`).

**Non-standard conventions, each assessed.**

| Convention | Assessment |
| --- | --- |
| An edge with an endpoint `≥ n` is allowed in a code and imposes no condition | Acceptable, and it does not trivialise anything. (a) The language restricted to codes in which all edges are in range is exactly textbook Vertex Cover. (b) In general, `HasCover n E k ↔ HasCover n (E.filter in-range) k` (scratch lemma `hasCover_filter`, kernel-checked), so an instance means the textbook instance obtained by deleting those edges; deletion is an easy string operation, so the language reduces to the strict-format problem and hardness transfers to it (informal, not formalized). (c) Ignoring is forced by the choice to share the code with `IndependentSet`: there such edges also impose no condition, and with the opposite convention ("an out-of-range edge can never be covered") the complement duality `VCov.isCover_iff_isIndep_compl` would fail. (d) Hardness cannot be obtained by hiding edges out of range: the transformation `gad` shifts endpoints and `n` by the same amount, so an edge is in range after the transformation exactly when it was before, and the added edge `(0, 1)` is in range. Scratch lemma `gad_inrange` (kernel-checked): if all edges of `E` are below `n` then all edges of `gad E` are below `n + 2`. See the remark below on the composition with the 3-SAT reduction. |
| A loop `(u, u)` at `u < n` forces `u` into every cover | The usual meaning of a cover in a graph with loops, and the complement of the Independent Set convention (a loop forbids its vertex). Kernel-checked examples above. |
| Repeated edges and both orientations allowed | Harmless; the same condition repeated. |
| Every instance with `n ≤ k` is a yes-instance | Correct for the textbook problem (take all vertices); `VCov.hasCover_of_le`. It also shows that writing `k` in unary costs nothing: for `k ≥ n` the answer is yes regardless, and for `k < n` the unary `k` is shorter than the unary `n` already present. |
| All numbers in unary | Same assessment as for Independent Set: not a number problem; unary and binary codes are polynomially related for graph inputs. Informal; the binary variant is not formalized and the documents say so. |
| Total decoder; ill-formed strings are members or not by the decoded instance | Legitimate for a total encoding, the same style as the earlier languages. Exact consequences are in the table above. |
| `HasCover` asks for at most `k` | The textbook form; equivalent to exactly `k` when `k ≤ n`. |

**Remark on out-of-range edges in the composed reduction from 3-SAT.**
`threeSat_reducible_vertexCover` composes `ISet.isRed` with `vcRed`. The
outputs of `ISet.isRed` can contain out-of-range edges (the list `J` of
`ISet.isRed_spec`, used for an unclosed final clause), and `vcRed` keeps
them out of range. By `#eval` (exploration): for the well-formed code of
the formula `(x0 ∨ ¬x1) ∧ ¬x0` the output of `isRed` has 16 edges, all in
range; for the ill-formed string `TTFT` it has 6 edges, two of them out of
range (`(8,1)`, `(9,0)` with `n = 8`). So the composed reduction lands on
strictly well-formed Vertex Cover instances at least in the tested
well-formed case, but not for every input string. This does not affect any
theorem of the file; it means only that hardness of a strict-format variant
would need the deletion step of (b) or an argument about `J`. Not
formalized.

**The bridge `isCover_iff_simpleGraph`.** For a loop-free list `E` it says
`IsCover n E C` holds exactly when all elements of `C` are below `n` and `C`
is a vertex cover, in Mathlib's sense, of
`SimpleGraph.fromRel (fun a b => (a, b) ∈ E ∧ a < n ∧ b < n)`. Mathlib's
`SimpleGraph.IsVertexCover G c` unfolds to `∀ v w, G.Adj v w → v ∈ c ∨ w ∈ c`
(printed in scratch), and `fromRel` symmetrises the relation and removes the
diagonal. The bridge is fair. Remarks:

- The graph lives on the vertex type `ℕ` with the range condition built
  into the adjacency relation, not on `Fin n`. All vertices `≥ n` are
  isolated, so this is the graph on `0..n-1` in every respect that matters
  for covers.
- The graph is the one with out-of-range edges deleted, as it must be given
  the convention; the documents say "restricted to in-range endpoints".
- The loop-free hypothesis is necessary. Scratch counterexample
  (kernel-checked): with `E = [(0,0)]`, `n = 1`, `C = ∅`, the right-hand
  side holds (a simple graph has no loops) and `IsCover` fails.
- It is a bridge for the predicate "is a cover", not for the decision
  problem; there is no lemma relating `HasCover` to a minimum-cover notion
  in Mathlib. A possible addition, not a defect.

`isIndep_iff_isClique_compl` is a restatement of
`ISet.isIndep_iff_simpleGraph` through `SimpleGraph.isClique_compl`. It is
about sets in a graph on `ℕ`; no Clique language exists and the documents
say so.

Judgement: `VertexCover` is the Vertex Cover decision problem in the total,
self-delimiting, unary encoding of `IndependentSet`, with out-of-range edges
deleted by convention and error cases resolved by the decoder. The name is
fair provided the conventions are stated.

## 3. Is the reduction genuine and correct?

**What is in the file.** `gad E` adds two to both endpoints of every listed
edge and appends the edge `(0, 1)`. The transducer `rδ`/`rFin` has six
states (edge boundary, first endpoint, second endpoint, run for `n`, run for
`k`, done) and emits instructions for the counter machine `CnfS.absF` of
`CnfSat.lean`:

- at an edge start it writes the leading `true` and two more (the shift of
  the first endpoint); at the separator inside an edge it writes `false`
  and two `true`s (the shift of the second endpoint); other bits of an edge
  are copied;
- at the `false` that ends the edge list it writes the code `TFTF` of the
  edge `(0, 1)`, the separator, two `true`s, and raises the counter once;
- each `true` of the run for `n` is copied and raises the counter (so the
  counter reaches `n + 1`);
- each `true` of the run for `k` lowers the counter (saturating at `0`);
- at the end of the input, or at a `false` after the run for `k`, the
  counter is written in unary; anything after that `false` is dropped.

`vcRed w = absF (trRun rδ rFin e0 w) 0 0`. It does not look at anything
except the bits of `w`; in particular it cannot depend on whether the
instance is a yes-instance. `vcRed_computable` composes
`Universal.transducerComputable` with `CnfS.absComputable`; both existed
before this file. So the statement "no new Turing machine was written" is
accurate in the sense that the only new object is a finite transition
table.

**Specification.** `vcRed_spec` says, for every `w`: either the decoder
never reaches the end of the edge list on `w` (`rEnd .e0 w = false`), and
then both `w` and `vcRed w` decode to `n = k = 0`; or
`decodeIS (vcRed w) = (gad E, n + 2, n + 1 - k)` where
`(E, n, k) = decodeIS w`. (The second alternative is offered in both cases
by the form of `rRel`, which is harmless.) `vcRed_encodeIS` specialises to
codes. The two membership theorems follow by a case split, the first case
using that `(·, 0, 0)` is a yes-instance of both languages.

**Independent derivation of correctness.** Write `α(G)` for the largest
size of an independent set and `τ(G)` for the smallest size of a cover of
the graph `G = (n, E)` with out-of-range edges deleted (loops allowed: a
looped vertex is in every cover and in no independent set). Complements
within `0..n-1` exchange covers and independent sets, so `τ(G) = n − α(G)`.
Let `G' = (n + 2, gad E)`: a copy of `G` on the vertices `2..n+1` plus a
disjoint edge on the new vertices `0, 1`. An edge of `E` is in range in `G`
exactly when its shifted copy is in range in `G'`. Hence
`α(G') = α(G) + 1` and `τ(G') = n + 2 − α(G') = n + 1 − α(G) = τ(G) + 1`.
In particular `1 ≤ τ(G')`.

*Independent Set to Vertex Cover.* Claim:
`α(G) ≥ k ⟺ τ(G') ≤ n + 1 ∸ k` (truncated subtraction).

- `k ≤ n + 1`: no truncation; `τ(G') ≤ n + 1 − k ⟺ n + 1 − α(G) ≤ n + 1 − k ⟺ α(G) ≥ k`.
  This includes `k = n + 1`: both sides are false (`α(G) ≤ n`; `τ(G') ≥ 1 > 0`).
- `k > n + 1`: the budget is `0`; the left side is false since `α(G) ≤ n`;
  the right side is false since the edge `(0, 1)` needs a cover vertex.

So every Independent Set no-instance with `k > n` goes to budget `0` with
the edge `(0, 1)` uncovered, as the file's header says. Without the extra
edge, an edgeless graph with `k > n` would map to an edgeless graph with
budget `0`, a yes-instance; the gadget is needed.

*Vertex Cover to Independent Set.* Claim:
`τ(G) ≤ k ⟺ α(G') ≥ n + 1 ∸ k`.

- `k ≤ n`: `n + 1 − k ≥ 1`, and `α(G') ≥ n + 1 − k ⟺ α(G) ≥ n − k ⟺ τ(G) ≤ k`.
  For `k = n` the target is `1`; the left side is true (all vertices), and
  the right side is true because vertex `0` of `G'` carries no loop (all
  copied edges have endpoints `≥ 2`) and so `{0}` is independent.
- `k ≥ n + 1`: the target is `0`, always met; the left side is true as
  well.

Both directions agree with the formal statements
`hasIndepSet_iff_hasCover_gad` and `hasCover_iff_hasIndepSet_gad`, which
have no side conditions.

*Ill-formed input.* If the input ends inside the edge list, the transducer
has not yet seen the terminating `false`, so the output also ends inside
the edge list; both decode to `n = k = 0`. `(E, 0, 0)` is a yes-instance of
Independent Set (target `0`) and of Vertex Cover (no vertices, so no edge
in range). If the input ends inside the run for `n` or before the run for
`k`, the transducer has already written the gadget and writes the counter
at end of input, so the output is the transformed instance of the decoded
input.

**Concrete evaluations** (scratch `#eval`; rows marked † are also
kernel-checked by `decide`):

| Input | Decoded input | Decoded output of `vcRed` |
| --- | --- | --- |
| empty † | `([], 0, 0)` | `([], 0, 0)` (output is empty) |
| `T` | `([], 0, 0)` | `([], 0, 0)` (output `TTT`) |
| `TTFT` | `([], 0, 0)` | `([], 0, 0)` |
| `TFTF TT` | `([(0,1)], 0, 0)` | `([(2,3)], 0, 0)` |
| `F` | `([], 0, 0)` | `([(0,1)], 2, 1)` |
| `FF` | `([], 0, 0)` | `([(0,1)], 2, 1)` |
| `FFT` | `([], 0, 1)` | `([(0,1)], 2, 0)` |
| `FFTTT` | `([], 0, 3)` | `([(0,1)], 2, 0)` |
| `TFTF F TT` (cut inside `n`) † | `([(0,1)], 2, 0)` | `([(2,3),(0,1)], 4, 3)` |
| `TFTF F TT F` | `([(0,1)], 2, 0)` | `([(2,3),(0,1)], 4, 3)` |
| `encodeIS [(0,1)] 2 1` † | `([(0,1)], 2, 1)` | `([(2,3),(0,1)], 4, 2)` |
| the same `++ FTTFT` | `([(0,1)], 2, 1)` | `([(2,3),(0,1)], 4, 2)` |
| triangle, `n = 3`, `k = 1, 2, 3, 4, 7` | | `([(2,3),(3,4),(2,4),(0,1)], 5, 3 / 2 / 1 / 0 / 0)` |
| `encodeIS [] 0 0`, `encodeIS [] 0 1` | | `([(0,1)], 2, 1)`, `([(0,1)], 2, 0)` |
| `encodeIS [] 3 5` † | `([], 3, 5)` | `([(0,1)], 5, 0)` |
| `encodeIS [(0,7),(3,3)] 2 1` | out-of-range edges | `([(2,9),(5,5),(0,1)], 4, 2)` (still out of range) |
| `vcRed` applied twice to `encodeIS [(0,1)] 2 1` | | `([(4,5),(2,3),(0,1)], 6, 3)` |

Also kernel-checked: `vcRed (encodeIS [(0,1)] 2 1) = encodeIS (gad [(0,1)]) 4 2`
as strings; `vcRed (encodeIS [] 3 5) ∉ VertexCover` (the `k > n` case);
`vcRed (encodeIS [(0,1)] 2 1) ∈ VertexCover` and
`vcRed (encodeIS [(0,1)] 2 2) ∉ VertexCover`, matching that one edge has an
independent set of size 1 and none of size 2.

Every row agrees with `(gad E, n + 2, n + 1 ∸ k)` or with the
"ends inside the edge list" case.

Two side observations, neither a defect:

- The file proves that the *decoded* output on a code is the transformed
  instance (`vcRed_encodeIS`), not the string identity
  `vcRed (encodeIS E n k) = encodeIS (gad E) (n + 2) (n + 1 - k)`. The
  string identity holds in the tested case and is not needed.
- The header's sentence "The transformation maps loop-free graphs to
  loop-free graphs" is true but has no lemma in the file. Scratch lemma
  `gad_loopfree` (kernel-checked) proves it in three lines.

## 4. No circularity between membership and hardness

```text
npHard_vertexCover   := npHard_of_reducible npHard_independentSet independentSet_reducible_vertexCover
inNP_vertexCover     := inNP_of_reducible vertexCover_reducible_independentSet inNP_independentSet
```

`npHard_independentSet` and `inNP_independentSet` are theorems of
`IndependentSet.lean`, whose imports are `CnfSat`, `LeftToSolveR1`,
`Mathlib.Combinatorics.SimpleGraph.Clique` and `Mathlib.Tactic`; it cannot
depend on `VertexCover.lean`, which imports it. The two reductions are
built from `vcRed`, `vcRed_computable` and the two membership theorems,
none of which mentions `InNP` or `NPHard`. `npHard_of_reducible`
(`ReductionSanity.lean`) and `inNP_of_reducible` (`Composition.lean`)
predate the file. There is no circularity. The verifier for Vertex Cover is
the Independent Set verifier applied to `vcRed w`, as the header says.

## 5. Hole search

Text search of the file for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `#eval`, `partial`, `decreasing_by`,
`termination_by`, `import all`, `local`, `scoped`, `private`, `attribute`:
no hit outside ordinary prose words ("instance") and the nineteen
`#print axioms` lines. The imports are `PvsNpCertificates.IndependentSet`,
`Mathlib.Combinatorics.SimpleGraph.VertexCover` and `Mathlib.Tactic`.

Environment scan (scratch metaprogram): the module declares 145 constants,
none of them an axiom or an opaque constant; no constant under
`PvsNpCertificates` in the environment is an axiom. Instances declared:
`VCov.rq_fintype : Fintype RQ` (written out, with a proof that the six
listed states are all of them), the derived `DecidableEq RQ`, and the
automatic `SizeOf` instance of `RQ`. The only attribute is
`@[expose] public section`.

## 6. Recompilation and axiom lines

`./lakew env lean PvsNpCertificates/VertexCover.lean` exited with status 0
and no warnings. Its output is **byte-identical** to
[`replay-VertexCover.txt`](../../formalization/evidence/replay-VertexCover.txt)
(nineteen lines).

| Declaration | Named in | `#print axioms` line in the file | Axioms |
| --- | --- | --- | --- |
| `vertexCover_npComplete` | PROGRESS, LEAN_VERIFICATION, GUIDE | yes | `propext`, `Classical.choice`, `Quot.sound` |
| `independentSet_reducible_vertexCover` | PROGRESS, LEAN_VERIFICATION | yes | same three |
| `vertexCover_reducible_independentSet` | PROGRESS | yes | same three |
| `pEqNP_iff_inP_vertexCover` | PROGRESS | yes | same three |
| `threeSat_reducible_vertexCover`, `inNP_vertexCover`, `npHard_vertexCover` | file header | yes | same three |
| `VCov.hasIndepSet_iff_hasCover_gad`, `VCov.hasCover_iff_hasIndepSet_gad` | PROGRESS | yes | same three |
| `VCov.hasCover_iff_hasIndepSet`, `VCov.hasIndepSet_gad` | file header | yes | same three |
| `VCov.vcRed_spec`, `VCov.vcRed_encodeIS` | file header | yes | `propext`, `Quot.sound` |
| `VCov.encodeIS_mem_vertexCover` | LEAN_VERIFICATION | yes | same three |
| `VCov.isCover_iff_simpleGraph` | PROGRESS | yes | same three |
| `VCov.isIndep_iff_isClique_compl` | PROGRESS | yes | same three |
| `VCov.isCover_iff_isIndep_compl` | file header | yes | same three |
| `VCov.vertexCover_ne_zero`, `VCov.vertexCover_ne_top` | — | yes | same three |
| `VCov.vcRed_mem_vertexCover` | — | **no** | same three (printed in scratch) |
| `VCov.vcRed_mem_independentSet` | — | **no** | same three (scratch) |
| `VCov.vcRed_computable` | — | **no** | same three (scratch) |
| `VCov.nil_mem_vertexCover`, `VCov.isCover_loop`, `VCov.hasCover_of_le` | file header | **no** | same three (scratch) |
| `VCov.edge_*`, `VCov.triangle_*` | — | **no** | same three (scratch) |

Every theorem named in `docs/PROGRESS.md`, `docs/LEAN_VERIFICATION.md` and
`docs/GUIDE.md` has its axiom line. The declarations without one are used
by a headline theorem that has one (or, for the sanity lemmas, are leaves),
so the stored evidence covers the load-bearing ones transitively. The three
standard axioms are the usual ones of classical Lean with Mathlib; no other
axiom appears.

## 7. Defects and document sentences

No defect of high or medium severity. Low-severity points:

**D1 (low, contradiction between two sections).** `docs/PROGRESS.md`,
section "Independent Set is NP-complete":

> Clique and Vertex Cover are not
> formalized as languages; only the complement lemma
> `hasIndepSet_iff_vertexCover` is proved.

False since `VertexCover.lean` was added, and contradicted by the next
section. Replace with:

> Clique is not formalized as a language. Vertex Cover is, in
> `VertexCover.lean` (next section); the complement lemma
> `ISet.hasIndepSet_iff_vertexCover` is the set-level fact used there.

**D2 (low, same staleness).** `docs/GUIDE.md`, row `IndependentSet`, last
cell:

> All numbers, including `k`, in unary; every bitstring decodes to an
> instance; Clique and Vertex Cover are not formalized.

Replace the last clause with "Clique is not formalized."

**D3 (low, stale status once this report is linked).** `docs/PROGRESS.md`:

> Status: **kernel-checked; headline statements confirmed by the synthesizing
> agent; not yet independently audited.** Classical (Karp 1972).

Replace with:

> Status: **kernel-checked; independently audited**
> ([report](../research/reports/2026-12-24-vertex-cover-independent-audit.md)).
> Classical (Karp 1972).

**D4 (low, ambiguous sentence).** `docs/PROGRESS.md`:

> The extra edge makes the case `k > n` come out as a no-instance without any
> comparison (`VCov.hasIndepSet_iff_hasCover_gad`,
> `VCov.hasCover_iff_hasIndepSet_gad`).

Correct only for the direction from Independent Set; in the other direction
`k > n` is a yes-instance and must come out as one. Replace with:

> The extra edge makes the truncated subtraction correct without any
> comparison of `k` with `n`: an Independent Set instance with `k > n` (a
> no-instance) goes to budget `0` with the new edge uncovered, and a Vertex
> Cover instance with `k > n` (a yes-instance) goes to target `0`
> (`VCov.hasIndepSet_iff_hasCover_gad`,
> `VCov.hasCover_iff_hasIndepSet_gad`). Both reductions hold for every
> bitstring (`VCov.vcRed_mem_vertexCover`, `VCov.vcRed_mem_independentSet`).

**D5 (low, incomplete list of conventions).** `docs/PROGRESS.md`:

> Conventions to know: the same as for Independent Set (all numbers in unary;
> total decoder, under which the empty string is a member); edges with an
> endpoint outside `0..n-1` are ignored; a loop on an in-range vertex forces
> that vertex into every cover; every instance with `n ≤ k` is a yes-instance.

Not false, but "the same as for Independent Set" hides that the ill-formed
strings do not have the same membership. Replace with:

> Conventions to know: all numbers in unary and the total decoder of
> Independent Set. A string that ends inside the edge list decodes to
> `n = k = 0` and is a member (the empty string included). Unlike for
> Independent Set, a string that ends before the run for `k` (so `k = 0`) is
> a member only if no listed edge has both endpoints in range. Text after a
> `false` that follows the run for `k` is ignored; a `true` appended to a
> code raises the budget `k` by one. Edges with an endpoint outside `0..n-1`
> are ignored, so an instance means the graph with those edges deleted; a
> loop on an in-range vertex forces that vertex into every cover; every
> instance with `n ≤ k` is a yes-instance.

**D6 (low, evidence).** `VCov.vcRed_mem_vertexCover`,
`VCov.vcRed_mem_independentSet` and `VCov.vcRed_computable` are the three
facts the two reductions are assembled from and have no `#print axioms`
line. Add the three lines to the file and regenerate the evidence file. Not
required for soundness.

**Optional additions, not defects.**

- A lemma for the header's claim that `gad` preserves loop-freeness, and
  one that it preserves "all edges in range" (both three lines; see
  section 3).
- A lemma `HasCover n E k ↔ HasCover n (E.filter in-range) k`, which is the
  precise content of "out-of-range edges are ignored" (section 2).

**Sentences checked and found accurate.** In `docs/PROGRESS.md`: the gloss
of `VCov.HasCover` ("some set of at most `k` vertices among `0..n-1`
contains an endpoint of every edge whose endpoints are both in range");
"using the same code and total decoder as Independent Set"; "One instance
transformation serves both directions: `(E, n, k) ↦ (gad E, n + 2, n + 1 - k)`
with truncated subtraction, where `gad E` raises every endpoint by two and
adds one edge on two new vertices"; "The map is a transducer followed by
the counter machine of `CnfSat.lean`; no new Turing machine was written";
"For loop-free edge lists the semantics agrees with Mathlib's
`SimpleGraph.IsVertexCover` on the graph restricted to in-range endpoints";
"Clique is not formalized as a language … Only the set-level lemma
`VCov.isIndep_iff_isClique_compl` is proved"; "This says nothing about
whether Vertex Cover is in P". `docs/LEAN_VERIFICATION.md` lists only
names, all of which exist with the stated meaning. `docs/GUIDE.md`, row
`VertexCover`: accurate ("Same unary code and total decoder as Independent
Set; out-of-range edges ignored; Clique is not formalized"). `README.md`:
"…Independent Set and Vertex Cover are NP-complete, in total unary
encodings", with "binary encodings" listed as not established, is accurate.
`docs/RESEARCH_DIRECTION.md` already names Clique as the remaining example.
The header comment of the Lean file matches the code, including its list of
conventions and its statement about strings that end inside the run for
`n`.

## Unresolved steps and next obligations

- Nothing is unresolved in the proof.
- Not formalized, and stated as such: the binary-encoding variant; Clique
  as a language; a strict code format that rejects out-of-range edges; a
  bridge from `HasCover` to a Mathlib decision-level notion on `Fin n`.
- Next concrete step if wanted: the six document edits of section 7 and the
  three extra `#print axioms` lines; then, for Clique, a machine that
  writes the complement edge list.

## Scope and outcome of this review

Scope: statements, definitions, encoding conventions, the mathematical
content of the transformation in both directions, the absence of
circularity, a hole search, a recompilation, and the documents. Outcome: no
flaw in the Lean development; no high or medium defect; six low-severity
documentation and evidence points with replacement text. The reviewer did
not write or edit the audited file and had no part in its development.
