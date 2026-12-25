# Independent audit of `DominatingSet.lean` (Dominating Set is NP-complete)

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:

- [`DominatingSet.lean`](../../formalization/PvsNpCertificates/DominatingSet.lean)
  (1489 lines, SHA-256 `f1bc041a…85c05d44`), at commit `d14aab3`, clean
  working tree;
- its description in `docs/PROGRESS.md` (section "Dominating Set is
  NP-complete"), `docs/LEAN_VERIFICATION.md`, `docs/GUIDE.md`, `README.md`,
  and the header comment of the Lean file.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the languages `CnfSat`, `ThreeSat`, `VertexCover` and the code
`ISet.encodeIS` / `ISet.decodeIS` were audited earlier
([Independent Set](2026-12-24-independent-set-independent-audit.md),
[3-Colourability](2026-12-24-three-coloring-independent-audit.md) and the
reports they cite) and were not re-audited. I only confirmed that this file
uses those same constants.

## Plain-language summary

The file claims a Lean proof that Dominating Set (does a graph have at most
`k` vertices such that every other vertex is adjacent to one of them?) is
NP-complete for this repository's definitions. The Lean kernel accepted the
file. This audit checked what the kernel cannot: that the theorems say what
the prose says, that the language deserves its name, that the reduction from
CNF-SAT is a genuine and correct transformation, that the NP verifier accepts
exactly the right certificates, and that the documents are accurate.

Outcome: **the theorems are as claimed and I found no flaw in them.** The
semantic definition is the textbook one once edges that mention a number that
is not a vertex are discarded. The reduction is one fixed string
transformation, proved correct for every bitstring. The verifier cannot be
cheated through the unused certificate positions. There is no defect of high
or medium severity. There are six low-severity or informational points about
documents and evidence (section 8). The most useful one for a reader: the
conventions sentence in `docs/PROGRESS.md` lists only one of the three kinds
of ill-formed string (it omits a string that ends inside the run for `n`,
which is a member only when that run is empty, and the ignored trailing
bits).

This is classical material (Garey and Johnson 1979, problem GT2). It says
nothing about whether Dominating Set is in P, and nothing about P versus NP.

## Verification level

| Item | Level |
| --- | --- |
| The theorems of `DominatingSet.lean` | kernel-checked (recompiled by me; output identical to the stored evidence) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| Hand-built instances (21 graph statements) and decoder behaviour on ill-formed strings (13 strings) | kernel-checked in scratch (`decide`, explicit dominating sets, two scratch lemmas for budgets 0 and 1) |
| A hypothesis-free bridge to the textbook form on `Fin n` (`HasDom n E k ↔ ∃ S : Finset (Fin n), |S| ≤ k ∧ every vertex is in S or adjacent to a member of S`) | kernel-checked in scratch (axioms `propext`, `Classical.choice`, `Quot.sound`); not in the repository |
| "A string that ends inside the run for `n` is a member exactly when that run is empty" for every edge list and run length | kernel-checked in scratch; not in the repository |
| My re-derivation of the gadget argument (section 3) and of the domination formula (section 4) | informal argument; the formal counterparts are `DSet.graph_correct` and `DSet.dv_cnf` / `DSet.dv_correct` |
| `HasDom (graph of f) L ↔ satisfiable` on 92 025 formulas (110 808 formula/parameter combinations), `dsRed` against its specification and against CNF-SAT membership on all 2047 bitstrings of length at most 10, the verifier against my own acceptance predicate on 65 130 (instance, certificate) pairs, and `gD` on all 8191 bitstrings of length at most 12 | numerical exploration by `#eval` with my own domination and satisfiability testers, not proof (the general statements are kernel-checked in the file) |
| That hardness transfers to a strict code format (all edges in range) | informal; not a consequence of `dsRed_spec` alone, see section 3 |

I did not read tactic bodies line by line (I read the definitions, the
statements, and the proofs of `gr_force`, `gr_to_sat`, `dv_correct`,
`dv_V_iff`, `dv_cl`, `dv_cnf`, `dsRed_mem`, `dsRed_computable`,
`gD_computable` and the assembly), did not run `lakew build`, the replay
script or the bootstrap, changed no Git state, used no network, and edited no
existing file. Scratch files were kept outside the repository and are not
part of it; the commands and results are reproduced here.

Replay:

```sh
cd formalization && ./lakew env lean PvsNpCertificates/DominatingSet.lean
```

## 1. Exact statements

Printed with `pp.fullNames` (prefix `PvsNpCertificates.` dropped here):

```text
dominatingSet_npComplete : NPComplete DominatingSet
cnfSat_reducible_dominatingSet : PolyTimeReducible CnfSat DominatingSet
inNP_dominatingSet : InNP DominatingSet
npHard_dominatingSet : NPHard DominatingSet
pEqNP_iff_inP_dominatingSet : PEqNP ↔ InP DominatingSet
threeSat_reducible_dominatingSet : PolyTimeReducible ThreeSat DominatingSet
vertexCover_reducible_dominatingSet : PolyTimeReducible VertexCover DominatingSet
dominatingSet_reducible_vertexCover : PolyTimeReducible DominatingSet VertexCover

def DominatingSet : Language Bool :=
  {w | DSet.HasDom (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}
def DSet.IsDom : ℕ → List (ℕ × ℕ) → Finset ℕ → Prop := fun n E D =>
  (∀ v ∈ D, v < n) ∧ ∀ v < n, v ∈ D ∨ ∃ e ∈ E, e.1 = v ∧ e.2 ∈ D ∨ e.2 = v ∧ e.1 ∈ D
def DSet.HasDom : ℕ → List (ℕ × ℕ) → ℕ → Prop := fun n E k => ∃ D, DSet.IsDom n E D ∧ D.card ≤ k

DSet.graph_correct : ∀ (L : ℕ) (f : CnfS.Cnf) (J : List (ℕ × ℕ)),
  (∀ c ∈ f, ∀ l ∈ c, l.2 < L) →
    (∀ e ∈ J, 3 * L + f.length ≤ e.1) →
      (DSet.HasDom (3 * L + f.length) (DSet.triE L ++ (DSet.cnfD (3 * L) f ++ J)) L ↔
        CnfS.Satisfiable f)
DSet.dsRed_spec : ∀ (w : List Bool),
  ∃ J, (∀ e ∈ J, 3 * w.length + (CnfS.decodeCnf w).length ≤ e.1) ∧
    DSet.dsRed w = ISet.encodeIS
      (DSet.triE w.length ++ (DSet.cnfD (3 * w.length) (CnfS.decodeCnf w) ++ J))
      (3 * w.length + (CnfS.decodeCnf w).length) w.length
DSet.dsRed_computable : Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits DSet.dsRed)
DSet.dsRed_mem : ∀ (w : List Bool), w ∈ CnfSat ↔ DSet.dsRed w ∈ DominatingSet

DSet.gD_spec : ∀ (x : List Bool), ∃ E',
  DSet.gD x = CnfS.encodeCnf (DSet.domCnf E' (ISet.decodeIS x).2.1) ∧
    (E' = (ISet.decodeIS x).1 ∨ (ISet.decodeIS x).2.1 = 0)
DSet.gD_decode : ∀ (x : List Bool), ∃ E',
  CnfS.decodeCnf (DSet.gD x) = DSet.domCnf E' (ISet.decodeIS x).2.1 ∧
    (E' = (ISet.decodeIS x).1 ∨ (ISet.decodeIS x).2.1 = 0)
DSet.gD_computable : Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits DSet.gD)
DSet.dv_V_computable :
  Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits DSet.gD) →
    Nonempty (Turing.TM2ComputableInPolyTime encodePair Computability.encodeBool DSet.vV)
DSet.dv_V_iff : ∀ (x c : List Bool), DSet.vV (x, c) = true ↔
  CnfS.cnfEval (fun v => c.getD v false) (CnfS.decodeCnf (DSet.gD x)) = true ∧
    (∀ (j : ℕ), c.getD (2 * j + 1) false = false) ∧
      (∀ b ∈ List.drop (2 * (ISet.decodeIS x).2.1) c, b = false) ∧
        List.count true c ≤ (ISet.decodeIS x).2.2
DSet.dv_correct :
  (∀ (x : List Bool), ∃ E',
      CnfS.decodeCnf (DSet.gD x) = DSet.domCnf E' (ISet.decodeIS x).2.1 ∧
        (E' = (ISet.decodeIS x).1 ∨ (ISet.decodeIS x).2.1 = 0)) →
    ∀ (x : List Bool),
      x ∈ DominatingSet ↔ ∃ c, c.length ≤ 2 * x.length ∧ DSet.vV (x, c) = true

DSet.encodeIS_mem_dominatingSet : ∀ (E : List (ℕ × ℕ)) (n k : ℕ),
  ISet.encodeIS E n k ∈ DominatingSet ↔ DSet.HasDom n E k
DSet.isDom_iff_simpleGraph : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (D : Finset ℕ),
  DSet.IsDom n E D ↔ (∀ v ∈ D, v < n) ∧
    ∀ v < n, v ∈ D ∨ ∃ u ∈ D, (SimpleGraph.fromRel fun a b => (a, b) ∈ E).Adj v u
DSet.isDom_filter : ∀ (n : ℕ) (E : List (ℕ × ℕ)) (D : Finset ℕ),
  DSet.IsDom n E D ↔ DSet.IsDom n (List.filter (fun e => decide (e.1 < n ∧ e.2 < n)) E) D
DSet.isDom_loop : ∀ (n u : ℕ) (E : List (ℕ × ℕ)) (D : Finset ℕ),
  DSet.IsDom n ((u, u) :: E) D ↔ DSet.IsDom n E D
DSet.hasDom_of_le : ∀ {n k : ℕ} (E : List (ℕ × ℕ)), n ≤ k → DSet.HasDom n E k
DSet.hasDom_mono : ∀ {n k k' : ℕ} {E : List (ℕ × ℕ)}, k ≤ k' → DSet.HasDom n E k → DSet.HasDom n E k'
DSet.hasDom_nil : ∀ (n k : ℕ), DSet.HasDom n [] k ↔ n ≤ k
DSet.nil_mem_dominatingSet : [] ∈ DominatingSet
DSet.path_mem_dominatingSet : ISet.encodeIS [(0, 1), (1, 2)] 3 1 ∈ DominatingSet
DSet.isolated_notMem_dominatingSet : ISet.encodeIS [] 2 1 ∉ DominatingSet
DSet.matching_notMem_dominatingSet : ISet.encodeIS [(0, 1), (2, 3)] 4 1 ∉ DominatingSet
DSet.dominatingSet_ne_zero : DominatingSet ≠ 0
DSet.dominatingSet_ne_top : DominatingSet ≠ ⊤
```

Findings.

- **The headline theorems have no hypotheses.** All eight are closed
  propositions.
- **Names resolve to the existing definitions, with no shadowing.** By
  module of definition: `InP`, `InNP`, `PEqNP` come from `Statement`;
  `PolyTimeReducible`, `NPHard`, `NPComplete` and
  `pEqNP_iff_npComplete_inP` from `Composition`; `npHard_of_reducible` from
  `ReductionSanity`; `CnfSat`, `ThreeSat`, `npHard_cnfSat`, `inNP_threeSat`
  from `CnfSat`; `VertexCover`, `inNP_vertexCover`, `npHard_vertexCover` from
  `VertexCover`; `ISet.encodeIS`, `ISet.decodeIS` from `IndependentSet`. A
  scan of the whole environment found exactly one constant with each of the
  final names `InNP`, `InP`, `PEqNP`, `NPHard`, `NPComplete`,
  `PolyTimeReducible`, `CnfSat`, `ThreeSat`, `VertexCover`, `DominatingSet`,
  `IsDom`, `HasDom`, `encodeIS`, `decodeIS`. `#print CnfSat` gives
  `{w | CnfS.Satisfiable (CnfS.decodeCnf w)}`, with no bound on the clause
  width, so `cnfSat_reducible_dominatingSet` really is from CNF-SAT.
- **`dv_correct` and `dv_V_computable` are conditional; `inNP_dominatingSet`
  is not.** The printed proof term of `inNP_dominatingSet` is

  ```text
  ⟨DSet.vV, Polynomial.C 2 * Polynomial.X,
    DSet.dv_V_computable DSet.gD_computable,
    fun x => … (DSet.dv_correct DSet.gD_decode x)⟩
  ```

  so the hypothesis `hg` is discharged by the theorem `gD_computable` and the
  hypothesis `hspec` by the theorem `gD_decode`, whose statement is
  syntactically the hypothesis. Both are proved without hypotheses and depend
  only on the three standard axioms (`gD_decode` checked in scratch;
  `gD_computable` has a line in the evidence file). The certificate bound is
  the polynomial `2 X`, evaluated to `2 * x.length`.
- `dsRed_mem` is `dsRed_spec`, then `decodeIS_encodeIS`, then
  `graph_correct w.length (decodeCnf w) J (decode_var_lt w) hJ`: the bound on
  variable indices is the proved `CnfS.decode_var_lt` (every index in
  `decodeCnf w` is below `|w|`), and the junk hypothesis is the one supplied
  by `dsRed_spec`.
- `cnfSat_reducible_dominatingSet` is `⟨DSet.dsRed, DSet.dsRed_computable,
  DSet.dsRed_mem⟩`: one fixed function, a machine for it, and correctness for
  every bitstring.

## 2. Is this really Dominating Set?

Textbook problem: given a finite simple graph `G = (V, E)` and a number `k`,
is there `S ⊆ V` with `|S| ≤ k` such that every vertex outside `S` has a
neighbour in `S`?

`IsDom n E D` says `D ⊆ {0, …, n-1}` and every `v < n` is in `D` or is an
endpoint of a listed pair whose other endpoint is in `D`, in either
orientation. `HasDom n E k` asks for such a `D` with at most `k` elements.
This is the textbook condition for the simple graph on `{0, …, n-1}` whose
edges are the listed pairs with both endpoints below `n` and distinct. I
checked this in the kernel, in scratch, as a statement without hypotheses:

```lean
theorem hasDom_iff_fin (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    HasDom n E k ↔ ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ v : Fin n, v ∈ S ∨ ∃ u ∈ S,
      (SimpleGraph.fromRel fun a b : Fin n => (a.1, b.1) ∈ E).Adj v u
```

(axioms: `propext`, `Classical.choice`, `Quot.sound`). The repository's own
bridge `isDom_iff_simpleGraph` is to a graph on all of `ℕ` and keeps the
range condition as separate conjuncts; it is correct, and the scratch lemma
shows that nothing is lost by it.

Conventions, each confirmed.

- **Loops have no effect.** `isDom_loop` (kernel-checked in the file). In
  particular a loop at an isolated vertex does not dominate it other than by
  membership: `¬ HasDom 2 [(0,0),(1,1)] 1` and `¬ HasDom 1 [(0,0)] 0`
  (scratch, kernel).
- **Out-of-range edges have no effect.** `isDom_filter` (kernel-checked in
  the file) removes every pair with an endpoint `≥ n`. The reason is as the
  task brief says: a pair `(v, u)` with `u ≥ n` could dominate `v` only if
  `u ∈ D`, and `D ⊆ [0, n)`; it could dominate `u` only if `u` needed
  dominating, and only vertices below `n` do. Scratch, kernel: adding
  `(v, u)` or `(u, v)` with `n ≤ u` to any list changes nothing;
  `¬ HasDom 5 [(5,0),(5,1),(5,2),(5,3),(5,4)] 1` (the "centre" 5 is not a
  vertex); `¬ HasDom 2 [(0,2),(1,2)] 1`; `¬ IsDom 2 [(0,2),(1,2)] {2}`.
- **`n ≤ k` is always a yes-instance** (`hasDom_of_le`), and `n = 0` is a
  yes-instance for every `k` and every edge list. Budget 0 is a yes-instance
  exactly when `n = 0` (scratch lemma `hasDom_zero`).
- **Repeated edges and both orientations are allowed** and behave as one
  undirected edge.
- **All numbers are unary.** Dominating Set has no numerical parameter that
  could be large (`k ≥ n` is trivial), so the unary code is polynomially
  related to any standard one. This is a harmless convention; the binary
  variant is not formalized and the documents say so.

The total decoder (kernel `decide` in scratch; `T` = `true`, `F` = `false`):

| String | Decoded `(E, n, k)` | Member? |
| --- | --- | --- |
| empty | `([], 0, 0)` | yes |
| `T` (cut in the first endpoint) | `([], 0, 0)` | yes |
| `TTFT` (cut in the second endpoint) | `([], 0, 0)` | yes |
| `TFTF` (ends right after an edge) | `([(0,1)], 0, 0)` | yes |
| `TFTF TT` (one edge, cut inside the next) | `([(0,1)], 0, 0)` | yes |
| `F` | `([], 0, 0)` | yes |
| `F TT` (cut inside the run for `n`) | `([], 2, 0)` | **no** |
| `TFTF F TT` | `([(0,1)], 2, 0)` | **no** |
| `F TT F` (no run for `k`) | `([], 2, 0)` | no |
| `F TT F T` | `([], 2, 1)` | no (two isolated vertices) |
| `F TT F TT F TTTFT` (trailing bits) | `([], 2, 2)` | yes; the bits after the `F` that ends `k` are ignored |
| `encodeIS [(0,1)] 2 1 ++ FTFFT` | `([(0,1)], 2, 1)` | yes |
| `encodeIS [(0,1)] 2 1 ++ T` | `([(0,1)], 2, 2)` | yes; a trailing `true` directly after the run for `k` extends that run |

General statement, kernel-checked in scratch: for every edge list `E` and
every `m`, the string `E.flatMap encEdge ++ false :: replicate m true` is in
`DominatingSet` exactly when `m = 0` (`cut_in_n`). So the three kinds of
ill-formed string behave differently: a cut inside the edge list is always a
member; a cut inside or right after the run for `n` is a member only when
`n = 0`; trailing bits after the `false` that ends `k` are ignored. The
header of the Lean file states all three correctly. `docs/PROGRESS.md` states
only the first (D1).

Hand-built instances, all kernel-checked in scratch, and all agreeing with my
two `#eval` testers:

| Graph | `k` | Result |
| --- | --- | --- |
| single vertex | 0 | no |
| single vertex | 1 | yes |
| one edge (either orientation) | 1 | yes |
| two isolated vertices | 1 | no |
| path on 3 vertices | 1 | yes |
| path on 4 vertices | 1 | no |
| path on 4 vertices | 2 | yes, `{1, 2}` |
| star with 4 leaves (mixed orientations) | 1 | yes |
| `C5` | 1 | no |
| `C5` | 2 | yes, `{0, 2}` |
| perfect matching on 4 vertices | 1 | no |
| perfect matching on 4 vertices | 2 | yes |
| two loops on 2 vertices | 1 | no |
| star whose centre is the non-vertex 5 | 1 | no |

The "no" results for `k = 1` use a scratch lemma `HasDom n E 1 ↔ n = 0 ∨ ∃ u
< n, IsDom n E {u}` and `decide`.

Judgement: **this is Dominating Set**, in a lenient unary edge-list code.
The only places where a reader could be surprised are the ill-formed strings
and the inert out-of-range edges; both are documented in the Lean header.

## 3. Is hardness genuine and correct?

### The construction

For a formula `f` (a list of clauses, a clause a list of literals
`(sign, variable)`) and a bound `L` on variable indices:

- `triE L`: for each `x < L` the triangle `(3x, 3x+1)`, `(3x, 3x+2)`,
  `(3x+1, 3x+2)`.
- `litV (s, x) = 3x` if `s` is `true`, `3x + 1` otherwise.
- `cnfD (3L) f`: for the clause number `j` and each literal `l` in it, the
  edge `(3L + j, litV l)`.
- `n = 3L + f.length`, budget `k = L`.

### My re-derivation

*Satisfiable ⇒ dominating set.* Given `σ`, take `D = {3x : σ x} ∪ {3x+1 : ¬σ
x}` for `x < L`. It has at most `L` elements. Each triangle contains one
element of `D`, so all triangle vertices are dominated. The clause `j` has a
true literal `l` with `l.2 < L`, and `litV l ∈ D`, so `3L + j` is dominated.

*Dominating set of size `≤ L` ⇒ satisfiable.* The neighbours of the forcing
vertex `3x + 2` are exactly `3x` and `3x + 1`: clause edges end at `litV l`,
which is `0` or `1` modulo 3, and start at clause vertices `≥ 3L`; a junk
edge has its first endpoint `≥ n`, which cannot be in `D`, and cannot be
`3x + 2 < n`. So `D` meets each of the `L` pairwise disjoint triangles.
Since `|D| ≤ L`, `D` has **exactly one vertex in each triangle and no other
vertex**; in particular no clause vertex is in `D`. This is the pigeonhole
step, and it is why the budget must be exactly `L`: with budget `L + 1` the
equivalence fails (numerical control below).

Put `σ x := (3x ∈ D)`. The clause vertex `3L + j` is not in `D`, so some
listed edge joins it to a member of `D`. Triangle edges do not touch it;
junk edges cannot help; clause edges of another clause `j'` have first
endpoint `3L + j' ≠ 3L + j` and second endpoint `litV l < 3L` (this uses the
bound `l.2 < L`). So the edge is `(3L + j, litV l)` for a literal `l` of the
clause `j` with `litV l ∈ D`. If `l = (true, x)` then `3x ∈ D` and `σ x` is
true. If `l = (false, x)` then `3x + 1 ∈ D`, hence `3x ∉ D` (one vertex per
triangle), and `σ x` is false. Either way the clause is satisfied.

This matches the formal proof (`gr_force`, `gr_to_sat`, `gr_of_sat`), which I
read after writing the above.

Special cases, each consistent with the theorem.

- **The dominating set picks the forcing vertex `3x + 2`.** Then neither
  `3x` nor `3x + 1` is in `D`, so the variable `x` dominates no clause
  vertex, and every clause is dominated through another variable. `σ x` is
  set to false, which is harmless because no clause relied on `x`.
- **Empty clause.** Its vertex is isolated, so it must be in `D`, which
  contradicts "no clause vertex in `D`". The instance is a no-instance and
  the formula is unsatisfiable.
- **Tautological clause** (`x` and `¬x`): its vertex is adjacent to `3x` and
  `3x + 1`. It is dominated unless `D` picks `3x + 2`; the formula direction
  only needs existence, and the converse direction satisfies the clause
  through whichever literal dominates it.
- **Repeated literals** give repeated edges, which are harmless.
- **Unused variables below `L`** cost one vertex each, and the budget `L`
  pays for them. In `dsRed`, `L = |w|`, which is an upper bound on every
  index (`decode_var_lt`), so almost all triangles are unused.
- **`L = 0`.** Then every clause is empty, `n = f.length`, the budget is 0,
  and the instance is a yes-instance exactly when `f = []`. `dsRed [] =
  [false, false] = encodeIS [] 0 0`.
- **Clauses of any width.** Nothing in the argument uses the width. The
  source language is `CnfSat` as defined in `CnfSat.lean` (section 1).
- **Junk edges** `J` with first endpoint `≥ n` are inert, by the argument
  above (their second endpoint may be any number, including a vertex).

The hypotheses of `graph_correct` are needed (`#eval`, my testers):

- a "junk" edge whose first endpoint is a vertex: `f = [[]]`, `L = 1`,
  `J = [(3, 0)]` is a yes-instance although `f` is unsatisfiable;
- a variable index `≥ L`: `f = [[x1]]`, `L = 1` is a no-instance although
  `f` is satisfiable;
- the budget: `f = [[x0], [¬x0]]`, `L = 1`, budget 2 is a yes-instance.

### Is it a genuine reduction?

Yes. `dsRed` is one fixed function `List Bool → List Bool`, defined as a
finite-state transducer run on the padded input followed by the counter
machine `CnfS.absF`. It does not inspect satisfiability. `dsRed_computable`
composes three existing polynomial-time machines (`Universal.padPoly`,
`Universal.transducerComputable`, `CnfS.absComputable`). `dsRed_spec`
identifies the output for **every** bitstring, and `dsRed_mem` gives
`w ∈ CnfSat ↔ dsRed w ∈ DominatingSet` for every bitstring, well-formed or
not.

### Junk edges and the strict format

When the input ends inside a clause, the output contains edges whose first
endpoint is exactly `n` (not a vertex). Examples (`#eval`):

```text
decodeIS (dsRed [T])       = ([(0,1),(0,2),(1,2),(3,0)], 3, 1)     -- cut after a literal marker
decodeIS (dsRed [T,T,F])   = (… three triangles …, (9,0)], 9, 3)   -- literal x0, clause not closed
decodeIS (dsRed [T,F,T])   = (… three triangles …, (9,4)], 9, 3)   -- cut inside an index
decodeIS (dsRed [T,T,F,F]) = (… four triangles …, (12,0)], 13, 4)  -- clause (x0): no junk
```

So a truncated literal also produces a junk edge, not only the completed
literals of an unclosed clause (D6). On canonical codes `encodeCnf f` there
is no junk and every edge is in range and loop-free: checked by `#eval` on
7311 formulas, and it follows informally from `ds_abs_fin` (the list `J` is
empty when the input ends at a clause boundary). The theorem as proved is
hardness for the lenient format. Hardness of a strict variant that rejects
out-of-range edges is not a consequence of `dsRed_spec` alone, because of
the ill-formed inputs; it would need the reduction composed with a
well-formedness test, or a statement about canonical codes only. The
documents do not claim it. `docs/PROGRESS.md` does state that the output can
contain such edges.

### Numerical exploration (not proof)

Testers written by me, independent of the file: `plainDom` (all subsets as
bitmasks), `smartDom` (branch on the closed neighbourhood of an undominated
vertex with the fewest neighbours), `mySat` (all assignments). The two
domination testers agree on all 32 768 edge sets over the names `0..4`
(loops allowed), read as 4-vertex and as 5-vertex instances, for `k = 0..5`.

`smartDom (3L + |f|) (triE L ++ cnfD (3L) f ++ J) L` against `mySat f`:

| Family | Parameters | Formulas | Satisfiable | Mismatches |
| --- | --- | --- | --- | --- |
| A: 2 variables, clauses = all literal lists of length ≤ 3 (repeats, tautologies, empty), ≤ 2 clauses | `L = 2`, no junk | 7311 | 7105 | 0 |
| A | `L = 3` (one unused variable) | 7311 | 7105 | 0 |
| A | `L = 2`, junk `(n,0), (n+3,1), (n,n), (n+1,4)` | 7311 | 7105 | 0 |
| B: 3 variables, clauses = all subsets of the 6 literals (width 0 to 6), ≤ 2 clauses | `L = 3`, no junk | 4161 | 4027 | 0 |
| B | `L = 3`, junk `(n,0), (n+1,3)` | 4161 | 4027 | 0 |
| C: 2 variables, clauses = subsets of the 4 literals, ≤ 4 clauses | `L = 2` | 69 905 | 47 201 | 0 |
| D: 3 variables, clauses = subsets of width ≤ 2, exactly 3 clauses | `L = 3` | 10 648 | 8757 | 0 |

`dsRed` on all bitstrings of length at most 10. For each `w` I decoded the
output with `decodeIS`, and checked: `n = 3|w| + |decodeCnf w|`; `k = |w|`;
the edge list starts with `triE |w| ++ cnfD (3|w|) (decodeCnf w)`; every
remaining edge has first endpoint `≥ n`; every variable index is below
`|w|`; re-encoding the decoded instance gives back the output; and
`smartDom` on the decoded instance equals `mySat (decodeCnf w)`.

| Lengths | Strings | Spec failures | Re-encoding failures | With junk edges | In CNF-SAT | Membership mismatches |
| --- | --- | --- | --- | --- | --- | --- |
| 0 to 7 | 255 | 0 | 0 | 203 | 106 | 0 |
| 8 | 256 | 0 | 0 | 205 | 92 | 0 |
| 9 | 512 | 0 | 0 | 409 | 172 | 0 |
| 10 | 1024 | 0 | 0 | 819 | 320 | 0 |

No mismatch anywhere.

## 4. Membership in NP

`dv_V_iff` (no hypotheses) states exactly what the verifier `vV` accepts: a
pair `(x, c)` with decoded instance `(E, n, k)` is accepted exactly when

1. the formula `decodeCnf (gD x)` is true under `v ↦ c.getD v false`;
2. no odd position of `c` is `true`;
3. no position `≥ 2n` of `c` is `true`;
4. `c` has at most `k` entries `true`.

The intended reading: vertex `u` is chosen when position `2u` is `true`.

### Why `domCnf` expresses domination

`domCnf E n` has one clause `domCl E n i` for each `i = 0, …, n`:

```text
domCl E n i = (true, 2i) :: (E.flatMap (lit3 i) ++ (true, 1) :: (if i = n then [(true,0),(false,0)] else []))
lit3 i (a, b) = [(true, 2a), (true, 2b)]   if a = i
              = [(true, 2a)]               if a ≠ i and b = i
              = [(true, 2a + 1)]           otherwise
```

Assume test 2 holds, so every odd position is false. Then for `i < n`:

- the literal `(true, 2i)` is true exactly when `i` is chosen;
- an edge `(i, b)` contributes `2i` (again "`i` chosen") and `2b` ("`b`
  chosen");
- an edge `(a, i)` with `a ≠ i` contributes `2a` ("`a` chosen");
- an edge that does not touch `i` contributes the odd literal `2a + 1`,
  which is false;
- the extra literal `(true, 1)` is at the odd position 1, hence false.

So the clause `i` is true exactly when `i` is chosen, or some edge `(i, b)`
has `b` chosen, or some edge `(a, i)` has `a` chosen: `i` is chosen or has a
chosen neighbour, in either orientation. A loop `(i, i)` contributes only
"`i` chosen". The clause of the copy `i = n` contains `(true, 0)` and
`(false, 0)` and is always true, so it adds no condition. Hence `domCnf E n`
holds exactly when every vertex `i < n` is chosen or has a chosen neighbour.
This is `dv_cnf` in the file.

Why the odd dummy literals exist: the writer `wδ` has already emitted the
start of a literal for the first endpoint `a` when it learns whether the
second endpoint equals `i`; it closes that literal as `2a` or as `2a + 1`.
Likewise a literal is always open at the end of the edge list, and the tag
`re` closes it as `(true, 1)` (`wδ … (.re, _) = [true, false]` after the
opening `[true, true]`). I traced `wδ` against `domCl` by hand; the formal
statement is `dw_copy` / `gD_spec`.

### Can a certificate cheat?

- **Odd positions.** If position 1 could be `true`, every clause would be
  satisfied by the literal `(true, 1)` and the verifier would accept every
  instance. Test 2 forbids every odd position, for all `j` (`∀ j, c.getD
  (2j + 1) false = false`), so this is closed. Test 2 is therefore essential
  for soundness, not a formality. Explicit check: `vV (encodeIS [] 2 1,
  [F, T]) = false` and `vV (encodeIS [] 2 2, [F, T]) = false`.
- **Positions `≥ 2n`.** An edge `(i, b)` with `b ≥ n` contributes the
  literal `2b`, which a certificate could try to set. Test 3 forbids every
  mark at a position `≥ 2n`. Explicit check: `vV (encodeIS [(0,2),(1,2)] 2 1,
  [F, F, F, F, T]) = false`. In the proof (`dv_correct`, second direction)
  the dominating set is `{v < n : c.getD (2v) false}`, and `hmem` shows that
  every marked even position is below `2n`, so a chosen neighbour is always a
  vertex.
- **The count.** Test 4 counts all `true` entries of `c`. Under tests 2 and
  3 these are exactly the chosen vertices, so `|D| ≤ k`.

### The case `n = 0` in `gD_spec`

`gD_spec` allows the formula to be `domCnf E' 0` for an edge list `E'`
different from the decoded one when `n = 0`. This is irrelevant: `domCnf E'
0 = [domCl E' 0 0]`, a single clause containing `(true, 0)` and
`(false, 0)`, true under every assignment; and `HasDom 0 E 0` holds for
every `E`. In `dv_correct` the equality `E' = E` is used only under a
hypothesis `i < n`. Numerically: of the 8191 bitstrings of length at most
12, `gD x` differs from `encodeCnf (domCnf E n)` (decoded `E`, `n`) for 1080,
all of them with `n = 0`, and in every one of them `decodeCnf (gD x)` is a
single clause that is true under the all-false assignment. These are the
strings that end inside the edge list, where the reader of `Clique.lean`
keeps a partial edge that `decodeIS` drops.

### The certificate length

Completeness uses the certificate `(List.range (2n)).map (j ↦ j even ∧ j/2 ∈
D)` of length `2n`, and `n ≤ |x|` by `ISet.vf_decG_le`. So the bound `2|x|`
is correct, and the polynomial in `inNP_dominatingSet` is `2X`.

### Numerical exploration (not proof)

I wrote the acceptance condition from the prose (`myAcc`: every marked
position is even and below `2n`; at most `k` marks; every vertex is marked or
joined to a marked vertex by a listed pair) and compared it with `vV`:

| Instances | Certificates | Pairs | Disagreements | Accepted |
| --- | --- | --- | --- | --- |
| 20 hand-built codes (the graphs of section 2, loops, out-of-range edges, repeated edges, `n = 0` with edges, `k > n`) | all of length ≤ 9 | 20 460 | 0 | 142 |
| `C5` with `k = 1, 2, 3` | all of length ≤ 11 | 12 285 | 0 | 86 |
| all 255 bitstrings of length ≤ 7 as instance strings (mostly ill-formed) | all of length ≤ 6 | 32 385 | 0 | 1340 |

`C5` with `k = 1` contributes no accepted certificate, as it should.

## 5. The three corollary reductions

From the printed proof terms:

```text
threeSat_reducible_dominatingSet    := npHard_dominatingSet ThreeSat inNP_threeSat
vertexCover_reducible_dominatingSet := npHard_dominatingSet VertexCover inNP_vertexCover
dominatingSet_reducible_vertexCover := npHard_vertexCover DominatingSet inNP_dominatingSet
npHard_dominatingSet                := npHard_of_reducible npHard_cnfSat cnfSat_reducible_dominatingSet
```

So all three are instances of NP-hardness applied to a language in NP. The
reductions they produce pass through the generic chain (universal language,
circuit satisfiability, CNF-SAT) and are not gadget reductions. In
particular the file contains **no** direct reduction from Vertex Cover, and
none from 3-SAT. The header of the Lean file says this ("They are not the
textbook gadget reductions between these problems, and no direct reduction
from Vertex Cover is formalized here"), and `docs/PROGRESS.md` says "are
corollaries of NP-hardness and membership in NP through the generic chain;
they are not gadget reductions". Both are accurate. `docs/GUIDE.md` and
`README.md` do not mention the corollaries.

## 6. Hole search

Counts of occurrences in the source (`grep`):

| Pattern | Count | Comment |
| --- | --- | --- |
| `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`, `notation`, `syntax`, `elab`, `#eval`, `partial`, `decreasing_by`, `termination_by`, `import all`, `private`, `protected`, `attribute`, `noncomputable`, `local`, `scoped` | 0 each | |
| `axiom` | 23 | all are the `#print axioms` commands at the end |
| `instance` | 8 | one declaration, `instance wq_fintype : Fintype WQ` (the five writer states, proved by cases); the rest is prose |
| `@[` | 1 | `@[expose] public section` |
| `class`, `reducible` | 3, 13 | prose ("classes") and theorem names only |

Other declarations of note: `inductive WQ … deriving DecidableEq`;
`abbrev dwR`. Imports: `public import PvsNpCertificates.Clique` and
`import Mathlib.Tactic`. There is no user-declared axiom, no class, no
notation and no attribute that could change the meaning of a statement.

## 7. Recompilation and axiom lines

```sh
cd formalization && ./lakew env lean PvsNpCertificates/DominatingSet.lean
```

Exit code 0, no warnings or errors, 23 lines of output, **identical**
(`diff`) to
[`replay-DominatingSet.txt`](../../formalization/evidence/replay-DominatingSet.txt).
Every line reports `[propext, Classical.choice, Quot.sound]`, except
`DSet.dsRed_spec`, which reports `[propext, Quot.sound]`.

Theorems named in the documents or in the header, and whether the evidence
file has a line for each:

| Theorem | Named in | Evidence line |
| --- | --- | --- |
| `dominatingSet_npComplete` | PROGRESS, LEAN_VERIFICATION, GUIDE, header | yes |
| `cnfSat_reducible_dominatingSet` | PROGRESS, LEAN_VERIFICATION, header | yes |
| `inNP_dominatingSet`, `npHard_dominatingSet` | header | yes |
| `pEqNP_iff_inP_dominatingSet` | PROGRESS, header | yes |
| `threeSat_reducible_dominatingSet`, `vertexCover_reducible_dominatingSet`, `dominatingSet_reducible_vertexCover` | PROGRESS, header | yes |
| `DSet.graph_correct` | PROGRESS, LEAN_VERIFICATION, header | yes |
| `DSet.dsRed_spec`, `DSet.dsRed_mem` | PROGRESS, header (`dsRed_spec`) | yes |
| `DSet.dsRed_computable`, `DSet.gD_computable`, `DSet.dv_V_computable` | (task list) | yes |
| `DSet.gD_spec`, `DSet.dv_correct` | PROGRESS, header | yes |
| `DSet.encodeIS_mem_dominatingSet` | LEAN_VERIFICATION, header | yes |
| `DSet.isDom_iff_simpleGraph`, `DSet.isDom_filter`, `DSet.isDom_loop` | PROGRESS, header | yes |
| `DSet.hasDom_nil` | header | yes |
| `DSet.dominatingSet_ne_zero`, `DSet.dominatingSet_ne_top` | (sanity) | yes |
| `DSet.hasDom_of_le`, `DSet.nil_mem_dominatingSet` | header | **no** (used by `hasDom_nil` and `dominatingSet_ne_zero`, which have lines) |
| `DSet.gD_decode`, `DSet.dv_V_iff` | (task list; used by `inNP_dominatingSet`) | **no** |
| `DSet.hasDom_mono`, `DSet.path_mem_dominatingSet`, `DSet.isolated_notMem_dominatingSet`, `DSet.matching_notMem_dominatingSet` | (sanity) | **no** |

I ran `#print axioms` in scratch on the eight theorems without a line; each
reports `[propext, Classical.choice, Quot.sound]`.

## 8. Defects and document sentences

No defect of high or medium severity. The following are low or
informational.

**D1 (low, documentation incomplete).** `docs/PROGRESS.md`, conventions
paragraph:

> total decoder (a string ending inside the edge list decodes to `n = k = 0`
> and is a member, the empty string included)

This lists one of three kinds of ill-formed string. A reader would wrongly
infer that every truncated string is a member. Replacement:

> total decoder: a string ending inside the edge list decodes to `n = k = 0`
> and is a member, the empty string included; a string ending inside or right
> after the run for `n` has `k = 0` and is a member only when `n = 0`;
> whatever follows the `false` that ends the run for `k` is ignored

(The Lean header already says this, correctly.)

**D2 (low, status line).** `docs/PROGRESS.md`:

> Status: **kernel-checked; headline statements confirmed by the synthesizing
> agent; not yet independently audited.**

Replacement after this audit:

> Status: **kernel-checked; independently audited
> ([report](../research/reports/2026-12-24-dominating-set-independent-audit.md)),
> no defect in the theorems.**

**D3 (low, documentation incomplete).** Header of the Lean file, outline
step 3, describes the clause of copy `i` as "the literal `2 i`, and for each
edge `(a, b)` the literals …". It omits the literal `(true, 1)` that ends
every clause in `domCl`, and nowhere says that test (b) is what makes the
verifier sound. Suggested addition after "this is why vertices sit at even
positions and test (b) exists":

> Every clause also ends with the literal `1`, which closes the literal that
> is open after the last edge. It is at an odd position and hence false.
> Without test (b) a certificate with position 1 marked would satisfy every
> clause, so test (b) is needed for soundness.

**D4 (low, wording).** Header: "`DSet.dv_correct` is the correctness of the
verifier, with certificates of length at most `2 |x|`"; `docs/PROGRESS.md`
cites "`DSet.gD_spec`, `DSet.dv_correct`" for membership in NP.
`dv_correct` has the hypothesis `hspec` (the specification of `gD`), and
`dv_V_computable` has the hypothesis `hg` (a machine for `gD`). Both are
discharged inside `inNP_dominatingSet` by the theorems `gD_decode` and
`gD_computable`, so nothing is conditional in the end, but the sentence
reads as if `dv_correct` were unconditional. Replacement for the header
sentence:

> `DSet.dv_correct` is the correctness of the verifier, with certificates of
> length at most `2 |x|`, from the specification of `gD` as a hypothesis;
> `inNP_dominatingSet` supplies it with `DSet.gD_decode`.

**D5 (low, evidence).** The evidence file has no `#print axioms` line for
`DSet.gD_decode`, `DSet.dv_V_iff`, `DSet.hasDom_of_le`, `DSet.hasDom_mono`,
`DSet.nil_mem_dominatingSet`, `DSet.path_mem_dominatingSet`,
`DSet.isolated_notMem_dominatingSet`, `DSet.matching_notMem_dominatingSet`.
Two of them (`hasDom_of_le`, `nil_mem_dominatingSet`) are cited in the header
as the source of a convention. All eight use only the three standard axioms
(checked in scratch). Adding the eight lines would close the gap.

**D6 (informational, wording).** Header, outline step 2: "plus edges whose
first endpoint is `≥ n` coming from the literals of an unclosed final clause,
which `decodeCnf` drops". A literal that is itself cut off also yields such
an edge (`dsRed [true]` contains `(3, 0)`; `dsRed [true, false, true]`
contains `(9, 4)`). Replacement: "coming from the literals, complete or cut
off, of an unclosed final clause". `docs/PROGRESS.md` ("When the last clause
of the input is not closed, the output contains edges that start at a number
that is not a vertex") is accurate as written.

Sentences checked and found accurate: the `docs/GUIDE.md` row ("at most `k`
vertices such that every other vertex is adjacent to one of them … Same unary
code and total decoder as Independent Set; loops and out-of-range edges have
no effect"); the `README.md` row ("… and Dominating Set are NP-complete, in
total unary encodings"; not claimed: "binary encodings"); the
`docs/LEAN_VERIFICATION.md` entry (five names, all present with evidence
lines); in `docs/PROGRESS.md` the description of `HasDom`, of the reduction
("a triangle per variable index below `|w|`, a vertex per clause joined to
the triangle vertices of its literals, and budget `|w|`"), "No new Turing
machine was written" (the file composes `padPoly`, `transducerComputable`,
`absComputable`, `round_computable`, `ccRed_computable`,
`CSat.evalComputable`, `zipComputable`, `anyComputableInPolyTime`,
`bothComputableInPolyTime`; it defines new transition functions for
transducers, not new machines), and the statement about the three
corollaries. The header's claim that the classical Vertex Cover reduction "is
correct only without isolated vertices" is true. The attribution "Garey and
Johnson 1979, problem GT2" is the right entry; note that their cited
transformation is from Vertex Cover, while the one formalized here is a
direct reduction from CNF-SAT, which the header makes clear.

## Non-standard conventions and my judgement

| Convention | Judgement |
| --- | --- |
| Unary numbers, edge-list code | Harmless for this problem; polynomially related to the usual code. The binary variant is not formalized, and the documents say so. |
| Loops and out-of-range edges are ignored rather than rejected | Acceptable; the language is the textbook problem on the filtered simple graph (scratch lemma `hasDom_iff_fin`). A reader must know that a "vertex" `≥ n` in an edge is not a vertex. |
| Total decoder; ill-formed strings are members according to the decoded instance | Acceptable and unavoidable for a language over all bitstrings. Three different behaviours (section 2); PROGRESS lists one (D1). |
| `n ≤ k` and `n = 0` are yes-instances | Standard. |
| Budget "at most `k`" | Standard. |
| Reduction uses `L = |w|` triangles and budget `|w|` | Correct; wasteful but polynomial. |
| Reduction output contains out-of-range edges on inputs with an unclosed clause | Correct under the lenient semantics; documented. Hardness for a strict format is not claimed and not proved. |

## Unresolved steps and next obligations

- Nothing in the theorems is unresolved.
- Optional: add the scratch bridge `hasDom_iff_fin` (or a `Fin n` version of
  `isDom_iff_simpleGraph`) to the file, so that the comparison with the
  textbook problem needs no separate range condition.
- Optional: apply D1 to D6 (document wording and eight `#print axioms`
  lines).
- Not formalized anywhere: a direct gadget reduction from Vertex Cover or
  3-SAT; hardness for a strict code format; the binary variant.

## Scope and outcome of this review

One independent adversarial pass over the statements, definitions, the
reduction, the verifier, the documents and the evidence, with scratch Lean
files outside the repository (kernel-checked lemmas and examples, and
`#eval` exploration with independently written testers). Outcome: the
claims hold as stated; no high or medium defect; six low or informational
points about documents and evidence, with replacement text above. This audit
did not re-audit the dependencies (`Clique.lean`, `IndependentSet.lean`,
`CnfSat.lean`, `Universal.lean`), which have their own reports, and did not
re-check tactic proofs, which is the kernel's job.
