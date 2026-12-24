# Independent audit of `IndependentSet.lean` (Independent Set is NP-complete)

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:

- [`IndependentSet.lean`](../../formalization/PvsNpCertificates/IndependentSet.lean)
  (1724 lines, SHA-256 `82f9b1e4…2076e10`), at commit `26a7d25`, clean
  working tree;
- its description in `docs/PROGRESS.md` (section "Independent Set is
  NP-complete"), `docs/LEAN_VERIFICATION.md`, `README.md`, and, for
  completeness, `docs/GUIDE.md` and `docs/RESEARCH_DIRECTION.md`.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete` and the language `ThreeSat` with its decoder `CnfS.decodeCnf`
were audited earlier
([SAT and 3-SAT](2026-12-24-sat-and-step-r1-independent-audit.md),
[circuit SAT](2026-12-24-circuit-sat-independent-audit.md)) and were not
re-audited; I only confirmed that this file uses those same constants.

## Plain-language summary

The file claims a Lean proof that the Independent Set problem (does a graph
have `k` vertices no two of which are joined by an edge?) is NP-complete for
this repository's definitions. The Lean kernel accepted the file. This audit
checked what the kernel cannot: that the theorems say what the prose says,
that the language deserves the name "Independent Set", that hardness is a
genuine reduction from 3-SAT and not a trick, and that the documents are
accurate.

Outcome: **the theorems are as claimed and I found no flaw in them.** The
semantic definition is the textbook one. The language is Independent Set in
one specific total encoding with unary numbers. The reduction is a fixed
string transformation, correct for every bitstring. The verifier accepts
exactly the valid certificates. There is no defect of high or medium
severity. There are five low-severity documentation points (section 7): a
stale status line, two incomplete descriptions, three key lemmas without their
own axiom line, and three documents that do not yet mention the result.

This is classical material (Karp 1972). It says nothing about whether
Independent Set is in P, and nothing about P versus NP.

## Verification level

| Item | Level |
| --- | --- |
| The theorems of `IndependentSet.lean` | kernel-checked (recompiled by me; output identical to the stored evidence) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| That the unary and binary encodings give polynomially equivalent problems | informal argument, not formalized |
| My re-derivation of the reduction's correctness (section 3) | informal argument; the formal counterpart is `ISet.graph_correct` |
| Evaluations of `isRed` on sample strings by `#eval` | exploration, not proof; three of them are also kernel-checked by `decide` |

I did not read tactic bodies line by line, did not run `lakew build`, the
replay script or the bootstrap, changed no Git state, used no network, and
edited no existing file. Scratch files were kept outside the repository and
are not part of it; the commands and results are reproduced here.

Replay:

```sh
cd formalization && ./lakew env lean PvsNpCertificates/IndependentSet.lean
```

## 1. Exact statements

Printed with `pp.fullNames` (prefix `PvsNpCertificates.` dropped here):

```text
inNP_independentSet : InNP IndependentSet
threeSat_reducible_independentSet : PolyTimeReducible ThreeSat IndependentSet
npHard_independentSet : NPHard IndependentSet
independentSet_npComplete : NPComplete IndependentSet
pEqNP_iff_inP_independentSet : PEqNP ↔ InP IndependentSet

ISet.graph_correct : ∀ (L : ℕ) (f : CnfS.Cnf) (J : List (ℕ × ℕ)),
  (∀ c ∈ f, ∀ l ∈ c, l.2 < L) →
  (∀ e ∈ J, 2 * L + ISet.cnfV f ≤ e.1) →
  (ISet.HasIndepSet (2 * L + ISet.cnfV f)
      (ISet.pairE L ++ (ISet.cnfE (2 * L) f ++ J))
      (L + f.length + ISet.wideN f)
    ↔ (∀ c ∈ f, c.length ≤ 3) ∧ CnfS.Satisfiable f)
ISet.isRed_spec : ∀ (w : List Bool), ∃ J,
  (∀ e ∈ J, 2 * w.length + ISet.cnfV (CnfS.decodeCnf w) ≤ e.1) ∧
  ISet.isRed w = ISet.encodeIS
    (ISet.pairE w.length ++ (ISet.cnfE (2 * w.length) (CnfS.decodeCnf w) ++ J))
    (2 * w.length + ISet.cnfV (CnfS.decodeCnf w))
    (w.length + (CnfS.decodeCnf w).length + ISet.wideN (CnfS.decodeCnf w))
ISet.isRed_mem : ∀ (w : List Bool), w ∈ ThreeSat ↔ ISet.isRed w ∈ IndependentSet
ISet.isRed_computable :
  Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits ISet.isRed)
ISet.decodeIS_encodeIS : ∀ (E : List (ℕ × ℕ)) (n k : ℕ),
  ISet.decodeIS (ISet.encodeIS E n k) = (E, n, k)
ISet.encodeIS_mem : ∀ (E : List (ℕ × ℕ)) (n k : ℕ),
  ISet.encodeIS E n k ∈ IndependentSet ↔ ISet.HasIndepSet n E k
ISet.isIndep_iff_simpleGraph : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ),
  (∀ e ∈ E, e.1 ≠ e.2) →
  (ISet.IsIndep n E S ↔ (∀ v ∈ S, v < n) ∧
    (SimpleGraph.fromRel fun a b => (a, b) ∈ E).IsIndepSet ↑S)
ISet.hasIndepSet_iff_vertexCover : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ),
  ISet.HasIndepSet n E k ↔ ∃ C ⊆ Finset.range n, C.card + k ≤ n ∧
    ∀ e ∈ E, e.1 < n → e.2 < n → e.1 ∈ C ∨ e.2 ∈ C
ISet.vf_correct : ∀ (x : List Bool),
  x ∈ IndependentSet ↔ ∃ c, c.length ≤ x.length ∧ ISet.vf_V (x, c) = true
ISet.vf_V_iff : ∀ (x c : List Bool), ISet.vf_V (x, c) = true ↔
  (∀ e ∈ (ISet.decodeIS x).1, ¬(c.getD e.1 false = true ∧ c.getD e.2 false = true)) ∧
  (∀ b ∈ List.drop (ISet.decodeIS x).2.1 c, b = false) ∧
  (ISet.decodeIS x).2.2 ≤ List.count true c
ISet.nil_mem_independentSet : [] ∈ IndependentSet
ISet.independentSet_ne_zero : IndependentSet ≠ 0
ISet.independentSet_ne_top : IndependentSet ≠ ⊤

def IndependentSet : Language Bool :=
  {w | ISet.HasIndepSet (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}
def ISet.IsIndep : ℕ → List (ℕ × ℕ) → Finset ℕ → Prop :=
  fun n E S => (∀ v ∈ S, v < n) ∧ ∀ e ∈ E, ¬(e.1 ∈ S ∧ e.2 ∈ S)
def ISet.HasIndepSet : ℕ → List (ℕ × ℕ) → ℕ → Prop :=
  fun n E k => ∃ S, ISet.IsIndep n E S ∧ k ≤ S.card
```

- The five headline theorems take **no arguments**. The only `variable` line
  in the file (`{B : Type} (on ok : List B) (oc : Bool → List B)`) is inside
  `section Pair`, which is closed at line 1261, long before them.
- `graph_correct` has two hypotheses, both visible above and both discharged
  in `isRed_mem` (by `CnfS.decode_var_lt w` and by `isRed_spec`). They are
  not hidden hypotheses of the headline theorems.
- `NPComplete`, `NPHard`, `PolyTimeReducible` resolve to module `Composition`;
  `InNP`, `InP`, `PEqNP` to `Statement`; `ThreeSat` to `CnfSat`. They print
  as the previously audited definitions.
- Environment scan for constants whose last name component is one of
  `NPComplete`, `NPHard`, `InNP`, `InP`, `PEqNP`, `PNeNP`,
  `PolyTimeReducible`, `ThreeSat`, `CnfSat`, `IndependentSet`, `IsIndep`,
  `HasIndepSet`, `encodeIS`, `decodeIS`, `isRed`, `decodeCnf`, `absF`,
  `encodeBits`, `encodePair`, `encodeBool`, `TM2ComputableInPolyTime`,
  `Language`, `Satisfiable`, `trRun`, `padPoly`: **exactly one of each**.
  Nothing is shadowed.

## 2. Is this really Independent Set?

**Semantics.** A graph is a number `n` and a list of pairs `E`. `IsIndep n E S`
says every element of `S` is below `n` and no listed pair has both entries in
`S`. `HasIndepSet n E k` asks for such an `S` with at least `k` elements. This
is the textbook decision problem. Two routine points, both checked:

- "At least `k`" and "exactly `k`" are equivalent, because a subset of an
  independent set is independent. Scratch lemma `his_exact`:
  `HasIndepSet n E k ↔ ∃ S, IsIndep n E S ∧ S.card = k` (kernel-checked).
- The condition is symmetric in the two endpoints, so a pair is an unordered
  edge in effect.

**Encoding.** `encEdge (u, v) = true, true^u, false, true^v, false`.
`encodeIS E n k = (edge codes), false, true^n, false, true^k`.
`decodeIS_encodeIS` is stated for **all** `(E, n, k)` with no side condition.
Hence `encodeIS` is injective as a function of the triple (scratch `enc_inj`,
a one-line corollary). It is not surjective: `[true]` is not a code (scratch
`not_surj`). Every string has the same membership as the canonical code of
its decoded instance (scratch `mem_canon`).

**Decoder on small strings** (kernel-checked by `decide`; `T`/`F` for
`true`/`false`):

| String | Decoded `(E, n, k)` | Member? |
| --- | --- | --- |
| empty | `([], 0, 0)` | yes (`nil_mem_independentSet`) |
| `T` (cut inside an edge) | `([], 0, 0)` | yes |
| `TTFT` (cut inside the second endpoint) | `([], 0, 0)` | yes |
| `TTFTF` (one complete edge `(1,1)`, then end) | `([(1,1)], 0, 0)` | yes |
| `TFTF TT` (cut inside a second edge) | `([(0,1)], 0, 0)` | yes |
| `TFTF F TT` (cut inside `n`) | `([(0,1)], 2, 0)` | yes |
| `TFTF F TT F` (no `k`) | `([(0,1)], 2, 0)` | yes |
| `TFTF F TT F T` = `encodeIS [(0,1)] 2 1` | `([(0,1)], 2, 1)` | yes |
| the previous string `++ FTTFTTT` | `([(0,1)], 2, 1)` | yes |
| the previous-but-one string `++ T` | `([(0,1)], 2, 2)` | **no** |
| `F` | `([], 0, 0)` | yes |
| `FFT` | `([], 0, 1)` | no |

General facts behind the table, proved in scratch for all `E`, `n`, `k`:

- `garbage`: `decodeIS (encodeIS E n k ++ false :: g) = (E, n, k)` for every
  `g`. Whatever follows a `false` after the run for `k` is ignored.
- `enc_append_true`: `encodeIS E n k ++ [true] = encodeIS E n (k + 1)`. A
  `true` appended to a code is **not** ignored; it raises the target by one
  and can change membership (`encodeIS [] 3 3` is a member,
  `encodeIS [] 3 3 ++ [true]` is not).
- Every string that ends before the run for `k` begins has `k = 0` and is a
  member, since `HasIndepSet n E 0` always holds (`hasIndepSet_zero`).

**Hand-built instances** (kernel-checked through `encodeIS_mem` and a
decidable reformulation over subsets of `range n`):

| Graph | `k` | Result |
| --- | --- | --- |
| one edge on 2 vertices | 1 | member |
| one edge on 2 vertices | 2 | not a member |
| triangle | 1 | member |
| triangle | 2 | not a member |
| path on 3 vertices | 2 | member |
| path on 3 vertices | 3 | not a member |
| edges `(1,0),(0,1),(1,0)` on 2 vertices | 2 | not a member |
| loop `(0,0)` on 1 vertex | 1 | not a member |
| loop `(0,0)` on 2 vertices | 1 | member |
| edge `(0,5)` on 2 vertices | 2 | member |
| no edges, 3 vertices | 3 / 4 | member / not a member |

**Non-standard conventions, each assessed.**

| Convention | Assessment |
| --- | --- |
| Vertex names, `n` and `k` are in unary | Acceptable. This is not a number problem in which unary input changes the complexity. A graph with `n` vertices and `m` edges has a code of length at most about `2mn + 2n` here, against about `m log n` in binary, so the two codes are polynomially related whenever `n` is at most polynomial in the binary code length, as it is for adjacency lists or matrices. For `k`: instances with `k > n` are trivially negative (`not_hasIndepSet_of_lt`), and for `k ≤ n` the unary `k` is no longer than the unary `n` already present, so writing `k` in unary does not make the problem easier. The equivalence with a binary variant is an informal argument; it is not formalized, and the file and `README.md` say so. |
| Order of the code: edges, then `n`, then `k` | Cosmetic. Chosen so the reduction can write `n` after it has counted the vertices. |
| A loop `(u, u)` forbids `u` | The usual meaning of independence in a graph with loops. Mathlib's `SimpleGraph` has no loops, which is why the bridge lemma needs a loop-free hypothesis (below). |
| An edge with an endpoint `≥ n` is allowed and imposes no condition | Harmless: an independent set contains only vertices `< n`. The reduction uses this for the literals of an unclosed final clause. A stricter format would reject such codes; the choice only affects strings that a stricter format would call ill-formed. |
| Repeated edges and both orientations allowed | Harmless; same condition repeated. |
| Total decoder; ill-formed strings are members or not by the decoded instance | Legitimate for a total encoding, the same style as `CnfSat` and `CircuitSat`. Consequences that must be stated exactly: the empty string and every string that ends before the run for `k` are **members**; a string cut inside an edge loses that edge; text after a `false` that follows `k` is ignored; an appended `true` is not ignored. |
| `HasIndepSet` asks for at least `k` | Equivalent to exactly `k` (scratch `his_exact`). |

**The bridge `isIndep_iff_simpleGraph`.** For a loop-free list `E` it says
`IsIndep n E S` holds exactly when all elements of `S` are below `n` and `S`
is independent, in Mathlib's sense, in `SimpleGraph.fromRel (fun a b => (a, b) ∈ E)`.
`SimpleGraph.fromRel_adj` gives adjacency `a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)`
(rechecked in scratch), which is the simple graph whose edges are the listed
pairs. The bridge is fair. Three remarks:

- The graph lives on the vertex type `ℕ`, not on `Fin n`; the bound `v < n`
  is carried separately. That is a faithful way to state it.
- The loop-free hypothesis is necessary. Scratch counterexample: with
  `E = [(0,0)]`, `n = 1`, `S = {0}`, the right-hand side holds and
  `IsIndep` fails.
- It is a bridge for the predicate "is independent", not for the decision
  problem; there is no lemma relating `HasIndepSet` to, for example,
  Mathlib's `SimpleGraph.IsNIndepSet` on `Fin n`. This is a possible
  addition, not a defect.

`hasIndepSet_iff_vertexCover` is the usual complement statement: a set `C`
of vertices with `|C| + k ≤ n` meeting every edge both of whose endpoints are
vertices. It is a statement about finite sets only; no Vertex Cover language
is defined, and the documents say so.

Judgement: `IndependentSet` is the Independent Set decision problem in a
total, self-delimiting, unary encoding with error cases resolved by
convention. The name is fair provided the conventions are stated.

## 3. Is hardness genuine?

**Statement.** `NPHard IndependentSet` is
`∀ A, InNP A → PolyTimeReducible A IndependentSet`. The proof term is
transitivity through the audited `threeSat_npComplete` and
`threeSat_reducible_independentSet`, which is the triple
`⟨ISet.isRed, ISet.isRed_computable, ISet.isRed_mem⟩`.

**The reduction is a fixed string transformation.**

```lean
def isRed (w : List Bool) : List Bool :=
  absF (Universal.trRun isδ isFin isStart (List.replicate w.length none ++ w.map some)) 0 0
```

`isδ`, `isFin`, `isStart` are a finite-state transducer with state type
`Option Bool × Fin 5` (tokeniser mode and a literal counter capped at 4).
`absF` is the counter machine of `CnfSat.lean`. Nothing in `isRed` mentions
satisfiability, `ThreeSat` or any `Classical` choice; it is a computable
function (I evaluated it, below). `isRed_computable` composes
`Universal.padPoly Bool Polynomial.X`, `Universal.transducerComputable` and
`CnfS.absComputable`; no new Turing machine is defined in the file (no
`FinTM2` term occurs in it).

**`isRed_mem` is stated for all bitstrings** `w`, with no well-formedness
hypothesis: `w ∈ ThreeSat ↔ isRed w ∈ IndependentSet`. It follows from
`isRed_spec`, `encodeIS_mem` and `graph_correct` with `L = |w|`,
`f = decodeCnf w`.

**Independent re-derivation of the graph argument.** Let `f` have `m`
clauses and all variable indices below `L`. The graph has

- for each `x < L` an edge between `2x` ("x true") and `2x + 1` ("x false");
- for each clause, one vertex for each of its first three literals, pairwise
  joined, and each joined to the variable vertex that contradicts its literal
  (`confV (true, x) = 2x + 1`, `confV (false, x) = 2x`);
- target `k = L + m + (number of clauses with more than three literals)`.

An independent set has at most one vertex in each variable edge and at most
one in each clause clique, so at most `L + m'` vertices, where `m' ≤ m` is
the number of non-empty clauses.

- If some clause is wide, `k ≥ L + m + 1 > L + m'`: no-instance. This is
  required, because `ThreeSat` excludes such formulas even when satisfiable.
- If some clause is empty, `m' < m`, so `k > L + m'`: no-instance. Correct,
  since an empty clause is unsatisfiable.
- Otherwise `k = L + m` forces exactly one vertex in every variable edge and
  one in every clause. Put `σ x = true` iff `2x` is chosen. The chosen
  occurrence vertex of a clause belongs to a literal `l` whose contradicting
  vertex is not chosen, so the other vertex of that variable edge is chosen,
  which says `l` is true under `σ`. So `f` is satisfied.
- Conversely, from a satisfying `σ` with all clauses of width at most 3,
  choose `2x` or `2x + 1` according to `σ x` for every `x < L`, and in each
  clause the vertex of one true literal (every literal has a vertex because
  the width is at most 3). No edge is violated and the size is `L + m`.

Unused variables do no harm: `L = |w|` is only an upper bound on the indices
(`CnfS.decode_var_lt`), and the gadget of a variable that occurs nowhere is
an isolated edge that contributes exactly one vertex in either direction of
the argument. Junk edges `J` whose first endpoint is `≥ n` do no harm, since
that endpoint is never in an independent set. This is exactly the statement
of `graph_correct`, including its `wideN` term and its two hypotheses. The
construction is the variable-gadget form of the textbook reduction, and it is
correct.

**Evaluations** (`#eval decodeIS (isRed w)`; exploration, the first three
also kernel-checked by `decide` as equalities `isRed w = encodeIS …`):

| Input `w` | `decodeCnf w` | Output `(n, k)` and the clause edges | Expected | Agrees |
| --- | --- | --- | --- | --- |
| empty | `[]` | `(0, 0)`, no edges | yes-instance | yes |
| `F` | `[[]]` (one empty clause) | `(2, 2)`, edges `(0,1)` | no | yes |
| `TTFF` | `[[x₀]]` | `(9, 5)`; four gadget edges and `(8,1)` | yes | yes |
| `x₀ ∧ ¬x₀` (8 bits) | two unit clauses | `(18, 10)`; `(16,1)`, `(17,0)` | no | yes |
| `x₀ ∨ ¬x₁ ∨ x₂ ∨ ¬x₃`, closed (19 bits) | one clause of width 4 | `(41, 21)`; only three occurrence vertices; maximum is 20 | no | yes |
| four literals, clause never closed (12 bits) | `[]` | `(24, 12)`; edges at vertices 24, 25, 26, all `≥ n` | yes | yes |
| unit clause, then a literal cut inside its index | `[[x₀]]` | `(15, 8)`; junk edge `(15, 2)` | yes | yes |
| unit clause, then a complete literal, unclosed | `[[x₀]]` | `(17, 9)`; junk edge `(17, 2)` | yes | yes |

The wide-clause and unclosed-clause cases are also covered by kernel-checked
scratch examples derived from `isRed_mem`: the code of a closed clause of
width 4 maps outside `IndependentSet`; `isRed [F] ∉ IndependentSet`;
`isRed [] ∈ IndependentSet`.

Judgement: hardness is genuine.

## 4. Membership in NP

`InNP L` requires a function `verify`, a polynomial `p`, a polynomial-time
machine for `verify` on `encodePair`, and
`x ∈ L ↔ ∃ c, |c| ≤ p(|x|) ∧ verify (x, c) = true`. The witness is
`⟨ISet.vf_V, Polynomial.X, ISet.vf_V_computable, vf_correct⟩`.

`vf_V p = vf_V1 p && (!vf_A p && !vf_Bf p)`, assembled by
`bothComputableInPolyTime` from three previously built machines
(`CSat.evalComputable` after `CnfS.ccRed`; `LTSRone.zipComputable` twice).
`vf_V_iff` says `vf_V (x, c) = true` exactly when, with
`(E, n, k) = decodeIS x`:

1. no edge of `E` has both endpoints marked in `c` (bits read with default
   `false`);
2. every bit of `c` at a position `≥ n` is `false`;
3. `c` contains at least `k` bits `true`.

Reading `c` as the characteristic vector of `S = {v | c[v] = true}`, these
three conditions are `IsIndep n E S ∧ k ≤ |S|`. `vf_correct` states the
equivalence with membership and bounds the certificate by `|c| ≤ |x|`, which
suffices because `n ≤ |x|` (`vf_decG_le`). The verifier accepts exactly the
valid independent-set certificates. No circularity: the proof does not use
hardness of anything.

## 5. Hole search

Text search of the file for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `#eval`, `partial`, `decreasing_by`,
`termination_by`, `import all`, `local`, `scoped`, `private`: the only hits
are the thirteen `#print axioms` lines. The imports are
`PvsNpCertificates.CnfSat`, `PvsNpCertificates.LeftToSolveR1`,
`Mathlib.Combinatorics.SimpleGraph.Clique` and `Mathlib.Tactic`.

Environment scan: the module declares 502 constants, none of them an axiom
or an opaque constant; no module of the project declares an axiom. Instances
declared: `ISet.vf_fintype : Fintype VfQ` (written out, with a proof that the
six listed states are all of them), the derived `DecidableEq VfQ`, and the
automatic `SizeOf` instances of `DMode` and `VfQ`. No attribute other than
`@[expose] public section`.

## 6. Recompilation and axiom lines

`./lakew env lean PvsNpCertificates/IndependentSet.lean` exited with status 0
and no warnings. Its output is **byte-identical** to
[`replay-IndependentSet.txt`](../../formalization/evidence/replay-IndependentSet.txt).

| Declaration | Named in | `#print axioms` line in the file | Axioms |
| --- | --- | --- | --- |
| `inNP_independentSet` | file header | yes | `propext`, `Classical.choice`, `Quot.sound` |
| `threeSat_reducible_independentSet` | PROGRESS, LEAN_VERIFICATION | yes | same three |
| `npHard_independentSet` | file header | yes | same three |
| `independentSet_npComplete` | PROGRESS, LEAN_VERIFICATION | yes | same three |
| `pEqNP_iff_inP_independentSet` | PROGRESS | yes | same three |
| `ISet.graph_correct` | file header | yes | same three |
| `ISet.isRed_spec` | file header | yes | same three |
| `ISet.decodeIS_encodeIS` | PROGRESS (as an equation) | yes | `propext`, `Quot.sound` |
| `ISet.encodeIS_mem` | PROGRESS, LEAN_VERIFICATION | yes | same three |
| `ISet.isIndep_iff_simpleGraph` | PROGRESS | yes | same three |
| `ISet.hasIndepSet_iff_vertexCover` | PROGRESS | yes | same three |
| `ISet.independentSet_ne_zero`, `ISet.independentSet_ne_top` | — | yes | same three |
| `ISet.isRed_mem` | — | **no** | same three (printed in scratch) |
| `ISet.isRed_computable` | — | **no** | same three (scratch) |
| `ISet.vf_correct`, `ISet.vf_V_iff`, `ISet.vf_V_computable` | — | **no** | same three (scratch) |
| `ISet.nil_mem_independentSet`, `ISet.isIndep_loop` | file header | **no** | same three (scratch) |

Every theorem named in `docs/PROGRESS.md` and `docs/LEAN_VERIFICATION.md` has
its axiom line. The declarations without one are all used by a headline
theorem that has one, so the stored evidence covers them transitively.

## 7. Defects and document sentences

No defect of high or medium severity. Low-severity points:

**D1 (low, stale status).** `docs/PROGRESS.md`:

> Status: **kernel-checked; headline statements confirmed by the synthesizing
> agent; not yet independently audited.** Classical (Karp 1972).

Replace with:

> Status: **kernel-checked; independently audited**
> ([report](../research/reports/2026-12-24-independent-set-independent-audit.md)).
> Classical (Karp 1972).

**D2 (low, incomplete list of conventions).** `docs/PROGRESS.md`:

> the decoder is total, and a string cut off inside the edge list decodes to
> `n = k = 0` and is therefore a member (the empty string included).

True, but it understates which ill-formed strings are members and omits the
trailing-bit rule. Replace with:

> the decoder is total: a string that ends inside the edge list decodes to
> `n = k = 0`, and a string that ends before the run for `k` decodes to
> `k = 0`, so all such strings (the empty string included) are members; text
> after a `false` that follows the run for `k` is ignored, whereas a `true`
> appended to a code raises `k` by one.

**D3 (low, incomplete description of the reduction).** `docs/PROGRESS.md`:

> Hardness uses the variable-gadget form of the classical reduction from 3-SAT
> (an edge per variable, a clique per clause, each literal occurrence joined to
> the gadget vertex that contradicts it), computed by a transducer and the
> counter machine of `CnfSat.lean`.

Not false, but the construction that is proved differs in three ways a
reader should know. Replace with:

> Hardness uses the variable-gadget form of the classical reduction from
> 3-SAT: an edge for each index below `|w|` (an upper bound on the variable
> indices, so most gadgets are unused), a clique on the first three literals
> of each clause, and each such literal joined to the gadget vertex that
> contradicts it. The target is `|w|` plus the number of clauses plus the
> number of clauses with more than three literals, which makes every formula
> with a wide or an empty clause a no-instance (`ISet.graph_correct`). The
> map is computed, for every bitstring `w`, by a transducer and the counter
> machine of `CnfSat.lean` (`ISet.isRed_mem`).

**D4 (low, evidence).** `ISet.isRed_mem`, `ISet.isRed_computable` and
`ISet.vf_correct` are the three facts the headline theorems are assembled
from and have no `#print axioms` line. Add the three lines to the file and
regenerate the evidence file. Not required for soundness.

**D5 (low, documents that do not yet mention the result).**

- `README.md`, table row "Composition, reductions, closure, NP-completeness":
  the cell text mentions Independent Set but the module list reads
  "(`PvsNpCertificates.Composition`, `Closure`, `Universal`, `CircuitSat`,
  `CnfSat`)". Append `, `IndependentSet``.
- `docs/GUIDE.md`, table under "Reductions and NP-completeness": there is no
  row for this module. Suggested row: "`IndependentSet` | Independent Set (a
  graph has `k` pairwise non-adjacent vertices) is NP-complete. |
  `independentSet_npComplete` | All numbers, including `k`, in unary; every
  bitstring decodes to an instance; Clique and Vertex Cover are not
  formalized."
- `docs/RESEARCH_DIRECTION.md` lists "further Karp reductions from
  `ThreeSat`" as an open obligation without saying one is now done. Suggested
  wording: "further Karp reductions from `ThreeSat` beyond Independent Set
  (`IndependentSet.lean`), for example Clique and Vertex Cover as languages".

**Sentences checked and found accurate.** In `docs/PROGRESS.md`: the gloss of
`HasIndepSet`; "`decodeIS (encodeIS E n k) = (E, n, k)`, so
`encodeIS E n k ∈ IndependentSet ↔ HasIndepSet n E k`"; "all numbers,
including `k`, are in unary; the code lists the edges first, then `n`, then
`k`; a loop forbids its vertex; edges with an endpoint outside `0..n-1` are
allowed and impose no condition"; "Membership in NP combines existing
machines; no new Turing machine was written"; "Clique and Vertex Cover are
not formalized as languages". The sentence "For loop-free edge lists the
semantics agrees with Mathlib's `SimpleGraph.IsIndepSet`" is accurate; it
would be more exact as "…agrees with independence, in Mathlib's sense, in
the simple graph on `ℕ` whose edges are the listed pairs". In `README.md`:
"…and Independent Set are NP-complete, in total unary encodings", with
"binary encodings" listed as not shown, is accurate. `docs/LEAN_VERIFICATION.md`
lists only names, all of which exist with the stated meaning. The header
comment of the Lean file matches the code, including its list of
conventions.

## Unresolved steps and next obligations

- Nothing is unresolved in the proof.
- Not formalized, and stated as such: the binary-encoding variant; Clique and
  Vertex Cover as languages; a bridge from `HasIndepSet` to a Mathlib
  decision-level notion on `Fin n`.
- Next concrete step if wanted: define `VertexCover` and `Clique` as
  languages in the same code format and derive their NP-completeness from
  `hasIndepSet_iff_vertexCover` and graph complementation; the first needs
  only a transducer that rewrites `k` to `n - k`.

## Scope and outcome of this review

Scope: statements, definitions, encoding conventions, the mathematical
content of the reduction, the verifier's specification, a hole search, a
recompilation, and the documents. Outcome: no flaw in the Lean development;
five low-severity documentation and evidence points (D1–D5).
