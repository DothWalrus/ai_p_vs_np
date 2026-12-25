# Independent audit of `ThreeColoring.lean` (3-Colourability is NP-complete)

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:

- [`ThreeColoring.lean`](../../formalization/PvsNpCertificates/ThreeColoring.lean)
  (1625 lines, SHA-256 `dab7f84e…0c44b1db`), at commit `2594267`, clean
  working tree;
- its description in `docs/PROGRESS.md` (section "3-Colourability is
  NP-complete"), `docs/LEAN_VERIFICATION.md`, `docs/GUIDE.md`, `README.md`,
  and the header comment of the Lean file.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the language `ThreeSat` (with `CnfS.decodeCnf`, `CnfS.encodeCnf`)
and the code `ISet.encodeIS` / `ISet.decodeIS` were audited earlier
([Independent Set](2026-12-24-independent-set-independent-audit.md),
[Clique](2026-12-24-clique-independent-audit.md) and the reports they cite)
and were not re-audited. I only confirmed that this file uses those same
constants.

## Plain-language summary

The file claims a Lean proof that 3-Colourability (can the vertices of a
graph be coloured with three colours so that no edge joins two vertices of
the same colour?) is NP-complete for this repository's definitions. The Lean
kernel accepted the file. This audit checked what the kernel cannot: that the
theorems say what the prose says, that the language deserves its name, that
the reduction from 3-SAT is a genuine and correct transformation, that the
NP verifier accepts exactly the right certificates, and that the documents
are accurate.

Outcome: **the theorems are as claimed and I found no flaw in them.** The
semantic definition is the textbook one once edges that mention a number
that is not a vertex are discarded. The reduction is one fixed string
transformation, proved correct for every bitstring. There is no defect of
high or medium severity. There are five low-severity documentation and
evidence points (section 7). The most substantive one: the documents do not
say that, on a formula code whose last clause is not closed, the reduction's
*output* contains edges with an endpoint that is not a vertex, so the
hardness proof as written uses the lenient code format (only for such
ill-formed inputs; on canonical formula codes the output is a strict graph
code).

This is classical material (Karp 1972; Garey, Johnson and Stockmeyer 1976).
It says nothing about whether 3-Colourability is in P, and nothing about P
versus NP.

## Verification level

| Item | Level |
| --- | --- |
| The theorems of `ThreeColoring.lean` | kernel-checked (recompiled by me; output identical to the stored evidence) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| Hand-built instances (triangle, K4, C5, W5, out-of-range variants, loops) and decoder behaviour on ill-formed strings | kernel-checked in scratch (`decide`, explicit colourings, a finite case check over `Fin 3`) |
| A hypothesis-free bridge to Mathlib (`Colorable3 n E ↔ no in-range loop ∧ Colorable 3`) | kernel-checked in scratch (axioms `propext`, `Classical.choice`, `Quot.sound`); not in the repository |
| My re-derivation of the gadget argument (section 3) | informal argument; the formal counterpart is `TCol.graph_correct` |
| `Colorable3 (graph of f) ↔ width ≤ 3 ∧ satisfiable` on 134 939 formulas, and `tcRed` against its specification and against 3-SAT membership on all 8191 bitstrings of length at most 12 | numerical exploration by `#eval` with my own colouring and satisfiability testers, not proof (the general statements are kernel-checked in the file) |
| That the reduction's outputs are loop-free | informal argument plus the same numerical exploration; not formalized (the file says so) |
| That hardness transfers to a strict code format (loop-free, all edges in range) | informal; **not** a consequence of `tcRed_spec` alone, see section 3 and D2 |

I did not read tactic bodies line by line (I read the definitions, the
statements, and the proofs of `np_correct`, `np_V_iff`, `tcRed_mem`,
`tcRed_computable` and the assembly), did not run `lakew build`, the replay
script or the bootstrap, changed no Git state, used no network, and edited no
existing file. Scratch files were kept outside the repository and are not
part of it; the commands and results are reproduced here.

Replay:

```sh
cd formalization && ./lakew env lean PvsNpCertificates/ThreeColoring.lean
```

## 1. Exact statements

Printed with `pp.fullNames` (prefix `PvsNpCertificates.` dropped here):

```text
threeColorable_npComplete : NPComplete ThreeColorable
threeSat_reducible_threeColorable : PolyTimeReducible ThreeSat ThreeColorable
inNP_threeColorable : InNP ThreeColorable
npHard_threeColorable : NPHard ThreeColorable
pEqNP_iff_inP_threeColorable : PEqNP ↔ InP ThreeColorable

TCol.graph_correct : ∀ (L : ℕ) (f : CnfS.Cnf) (J : List (ℕ × ℕ)),
  (∀ c ∈ f, ∀ l ∈ c, l.2 < L) →
    (∀ e ∈ J, 4 + 2 * L + TCol.cnfV f ≤ e.1) →
      (TCol.Colorable3 (4 + 2 * L + TCol.cnfV f)
          (TCol.pairE L ++ (TCol.cnfE (4 + 2 * L) f ++ (J ++ TCol.palE))) ↔
        (∀ c ∈ f, c.length ≤ 3) ∧ CnfS.Satisfiable f)
TCol.tcRed_spec : ∀ (w : List Bool),
  ∃ J, (∀ e ∈ J, 4 + 2 * w.length + TCol.cnfV (CnfS.decodeCnf w) ≤ e.1) ∧
    TCol.tcRed w =
      ISet.encodeIS
        (TCol.pairE w.length ++ (TCol.cnfE (4 + 2 * w.length) (CnfS.decodeCnf w) ++ (J ++ TCol.palE)))
        (4 + 2 * w.length + TCol.cnfV (CnfS.decodeCnf w)) 0
TCol.tcRed_computable : Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits TCol.tcRed)
TCol.tcRed_mem : ∀ (w : List Bool), w ∈ ThreeSat ↔ TCol.tcRed w ∈ ThreeColorable
TCol.np_V_iff : ∀ (x c : List Bool),
  TCol.np_V (x, c) = true ↔
    (∀ v < (ISet.decodeIS x).2.1,
        c.getD (0 + 3 * v) false = true ∨ c.getD (1 + 3 * v) false = true ∨ c.getD (2 + 3 * v) false = true) ∧
      ∀ j < 3, ∀ e ∈ (ISet.decodeIS x).1,
        ¬(c.getD (j + 3 * e.1) false = true ∧ c.getD (j + 3 * e.2) false = true)
TCol.np_V_computable : Nonempty (Turing.TM2ComputableInPolyTime encodePair Computability.encodeBool TCol.np_V)
TCol.np_correct : ∀ (x : List Bool),
  x ∈ ThreeColorable ↔ ∃ c, c.length ≤ 3 * x.length ∧ TCol.np_V (x, c) = true
TCol.encodeIS_mem : ∀ (E : List (ℕ × ℕ)) (n k : ℕ),
  ISet.encodeIS E n k ∈ ThreeColorable ↔ TCol.Colorable3 n E
TCol.colorable3_iff_simpleGraph : ∀ (n : ℕ) (E : List (ℕ × ℕ)),
  (∀ e ∈ E, e.1 ≠ e.2) →
    (TCol.Colorable3 n E ↔ (SimpleGraph.fromRel fun (a b : Fin n) => (↑a, ↑b) ∈ E).Colorable 3)
TCol.colorable3_filter : ∀ (n : ℕ) (E : List (ℕ × ℕ)),
  TCol.Colorable3 n E ↔ TCol.Colorable3 n (E.filter fun e => decide (e.1 < n ∧ e.2 < n))
TCol.not_colorable3_loop : ∀ {n : ℕ} {E : List (ℕ × ℕ)} {u : ℕ}, (u, u) ∈ E → u < n → ¬TCol.Colorable3 n E
TCol.nil_mem_threeColorable : [] ∈ ThreeColorable
TCol.triangle_mem_threeColorable : ISet.encodeIS [(0, 1), (1, 2), (0, 2)] 3 0 ∈ ThreeColorable
TCol.k4_notMem_threeColorable : ISet.encodeIS [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 4 0 ∉ ThreeColorable
TCol.loop_notMem_threeColorable : ISet.encodeIS [(0, 0)] 1 0 ∉ ThreeColorable
TCol.outOfRange_mem_threeColorable : ISet.encodeIS [(0, 0)] 0 0 ∈ ThreeColorable
TCol.threeColorable_ne_zero : ThreeColorable ≠ 0
TCol.threeColorable_ne_top : ThreeColorable ≠ ⊤
```

Definitions, as printed:

```text
def TCol.IsColoring : ℕ → List (ℕ × ℕ) → (ℕ → Fin 3) → Prop :=
  fun n E col => ∀ e ∈ E, e.1 < n → e.2 < n → col e.1 ≠ col e.2
def TCol.Colorable3 : ℕ → List (ℕ × ℕ) → Prop := fun n E => ∃ col, TCol.IsColoring n E col
def ThreeColorable : Language Bool :=
  {w | TCol.Colorable3 (ISet.decodeIS w).2.1 (ISet.decodeIS w).1}
def ThreeSat : Language Bool :=
  {w | (∀ c ∈ CnfS.decodeCnf w, c.length ≤ 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}
def TCol.tcRed : List Bool → List Bool :=
  fun w => CnfS.absF (Universal.trRun TCol.tcδ TCol.tcFin TCol.tcStart
    (List.replicate w.length none ++ List.map some w)) 0 0
def TCol.np_V : List Bool × List Bool → Bool :=
  fun p => TCol.np_C p && (TCol.np_E 0 p && (TCol.np_E 1 p && TCol.np_E 2 p))
```

Findings.

- The five headline theorems have no hypotheses, no implicit arguments and
  no instance arguments. Their printed proof terms are
  `⟨inNP_threeColorable, npHard_threeColorable⟩`,
  `⟨TCol.tcRed, TCol.tcRed_computable, TCol.tcRed_mem⟩`,
  `fun A hA => polyTimeReducible_trans (threeSat_npComplete.2 A hA) threeSat_reducible_threeColorable`,
  `⟨TCol.np_V, C 3 * X, TCol.np_V_computable, … TCol.np_correct x⟩` and
  `pEqNP_iff_npComplete_inP threeColorable_npComplete`.
- `NPComplete`, `NPHard`, `PolyTimeReducible`, `InNP`, `InP`, `PEqNP` and
  `ThreeSat` print as the existing definitions (`Statement.lean`,
  `Composition.lean`, `CnfSat.lean`). A scan of the module's constants shows
  that it declares, outside the namespace `TCol` and apart from private
  auxiliaries, exactly the language `ThreeColorable` and the five theorems.
  Nothing is shadowed.
- Membership in NP and hardness are independent: `inNP_threeColorable` is
  built from the verifier `np_V` alone, `npHard_threeColorable` from `tcRed`
  and `threeSat_npComplete` (an imported file). Neither mentions the other.
- `TCol.tcRed_mem` and `TCol.np_correct` are stated for **all** bitstrings.
- `TCol.tcRed_spec` is an equality of strings for every `w`, but with an
  existentially quantified list `J` of extra edges whose first endpoint is
  at least the number of vertices. This is weaker in form than
  `Clq.cgRed_spec` (a plain equality with a canonical strict code); see
  section 3.
- Hypotheses elsewhere: `graph_correct` needs every variable index below
  `L` and every junk edge to start at a non-vertex; the first is necessary
  (section 3). `colorable3_iff_simpleGraph` needs a loop-free list; see
  section 2.
- Cosmetic: the names `TCol.encodeIS_mem`, `TCol.cnfE`, `TCol.cnfV`,
  `TCol.pairE` coincide, up to namespace, with `ISet.encodeIS_mem`,
  `ISet.cnfE`, `ISet.cnfV`, `ISet.pairE`. With both namespaces open the short
  names are ambiguous (Lean reports an error, it does not pick one
  silently). Not a defect.

## 2. Is this really 3-Colourability?

**Semantics.** A graph is a number `n` and a list of pairs `E`.
`IsColoring n E col` says that `col : ℕ → Fin 3` gives different colours to
the two entries of every listed pair whose entries are both below `n`.
`Colorable3 n E` asks for such a `col`. Points checked:

- Only the values of `col` below `n` matter, so "a function on all of `ℕ`"
  is the same as "a function on `0..n-1`" (this is the content of the
  Mathlib bridge below).
- Orientation and repetition of pairs are irrelevant (`≠` is symmetric).
- A loop `(u, u)` with `u < n` makes the graph non-colourable. This is the
  standard reading for graphs with loops.
- A pair with an entry `≥ n` imposes nothing. **This cannot trivialise the
  problem**: by `colorable3_filter`, `(n, E)` is colourable exactly when the
  graph on `0..n-1` with the in-range pairs is, and every graph on `0..n-1`
  is the in-range part of some code (its own). So the language restricted to
  codes with all pairs in range is textbook 3-Colourability (with loops
  meaning "no"), and the other codes are answered by an explicit, cheap
  normalisation. Lowering `n` can only turn a non-member into a member
  (kernel-checked scratch lemma: `m ≤ n → Colorable3 n E → Colorable3 m E`).
- `k` is ignored (`encodeIS_mem` holds for every `k`).
- Every instance with `n = 0` is a member, and every instance with `n ≤ 3`
  and no in-range loop is a member (kernel-checked scratch lemmas).

**Hand-built instances** (kernel-checked in scratch through
`TCol.encodeIS_mem`; "yes" by an explicit colouring, "no" by a `decide` over
all colour tuples in `Fin 3`; also confirmed by two independent Boolean
testers):

| Graph | `n` | Result |
| --- | --- | --- |
| triangle (with `k = 7`) | 3 | member |
| K4 (file), and K4 with reversed orientations and a repeated pair | 4 | not a member |
| C5 | 5 | member |
| wheel W5 = C5 plus a hub joined to all five | 6 | not a member |
| the same list with the hub out of range | 5 | member |
| K4 with vertex 3 out of range | 3 | member |
| loop `(0,0)` | 1 | not a member |
| edge `(0,1)` and loop `(1,1)` | 2 | not a member |
| edge `(0,1)` and loop `(2,2)` (out of range) | 2 | member |
| loop `(0,0)` | 0 | member |

All agree with the textbook answers after discarding out-of-range pairs.

**Decoder on ill-formed strings** (kernel-checked by `decide`; `T`/`F` for
`true`/`false`):

| String | Decoded `(E, n, k)` | In `ThreeColorable`? |
| --- | --- | --- |
| empty | `([], 0, 0)` | yes |
| `T`; `TTFT` (cut inside an edge) | `([], 0, 0)` | yes |
| `TFF TT` (loop, then cut inside the next edge) | `([(0,0)], 0, 0)` | yes |
| `TFF F` | `([(0,0)], 0, 0)` | yes |
| `TFF F T` (cut inside `n`) | `([(0,0)], 1, 0)` | **no** |
| `TFF F TT` | `([(0,0)], 2, 0)` | no |
| `TFF F T F TT` followed by `FTTFFT` (trailing bits) | `([(0,0)], 1, 2)` | no |
| `FFTFF` | `([], 0, 1)` | yes |
| `FTTTT` | `([], 4, 0)` | yes |
| code of K4 with `n = 4`, first 35 / 37 bits | K4 minus last edge / K4, `n = 0` | yes |
| the same, first 40 bits (cut inside `n`) | `(K4, 3, 0)` | **yes** |
| the same, first 41 bits (all of `n`, no closing `false`) | `(K4, 4, 0)` | no |
| the full code followed by `TTFTFF` | `(K4, 4, 2)` | no |

Of the 43 prefixes of the 42-bit code of K4 with `n = 4`, the first 41
(lengths 0 to 40) are members and the last two are not. Consequences:

- A string that ends inside the edge list is a member (`n = 0`).
- A string that ends inside the run for `n` is judged with the number of
  `true`s read so far as `n`; cutting a code there can turn a non-member
  into a member, never the reverse.
- Everything after the `false` that ends the run for `n` is ignored.

These match the file's header exactly.

**Non-standard conventions, each assessed.**

| Convention | Assessment |
| --- | --- |
| Colourings are functions on all of `ℕ` | Harmless; equivalent to functions on `Fin n` (bridge below). |
| A pair with an entry `≥ n` is allowed in a code and imposes nothing | Acceptable and cannot trivialise the problem (argument above, `colorable3_filter`). Unlike for Clique, the hardness proof **does** use it: the reduction's output contains such pairs on some ill-formed inputs (section 3). The verifier also meets such pairs and handles them correctly (section 4). |
| A loop on a vertex makes a non-member | Standard for graphs with loops; stated in the file and in `PROGRESS.md`. |
| Repeated pairs and both orientations allowed | Harmless. |
| `k` is present in the code and ignored | Harmless; a consequence of reusing the Independent Set code. A reader must know that two codes differing only in `k` are the same instance. |
| All numbers in unary | Not a number problem. A vertex that occurs in no edge is irrelevant, so the only loss against a binary code is a polynomial factor on graphs without isolated vertices. Informal; the binary variant is not formalized and the documents say so. |
| Total decoder; an ill-formed string is a member or not by its decoded instance | Legitimate for a total encoding, the same style as the earlier languages. Exact consequences are in the table above. |

**The bridge to Mathlib.** `SimpleGraph.fromRel r` has
`Adj v w ↔ v ≠ w ∧ (r v w ∨ r w v)`, and `G.Colorable 3` is
`Nonempty (G.Coloring (Fin 3))`. So `colorable3_iff_simpleGraph` says: for a
list without loops, `Colorable3 n E` holds exactly when the simple graph on
`Fin n` whose edges are the listed in-range pairs (symmetrised) is
3-colourable in Mathlib's sense. This is a fair bridge, and it is on the
right vertex type (`Fin n`, not `ℕ`). Remarks:

- The hypothesis `∀ e ∈ E, e.1 ≠ e.2` is stronger than needed: it also
  forbids loops at numbers that are not vertices, which neither side sees.
- The hypothesis can be removed altogether by stating the loop condition on
  the right. I proved in scratch (kernel-checked, same three axioms):

  ```text
  bridge' : ∀ (n : ℕ) (E : List (ℕ × ℕ)),
    TCol.Colorable3 n E ↔
      (∀ e ∈ E, e.1 < n → e.1 ≠ e.2) ∧
        (SimpleGraph.fromRel fun (a b : Fin n) => (↑a, ↑b) ∈ E).Colorable 3
  ```

  This is the complete description of `Colorable3` and confirms the reading
  above: "no loop on a vertex, and the simple graph on `Fin n` is
  3-colourable". It is a possible addition, not a defect.

Judgement: `ThreeColorable` is the 3-Colourability decision problem in the
total, self-delimiting, unary code of `IndependentSet`, with out-of-range
pairs discarded, loops meaning "no", `k` ignored and error cases resolved by
the decoder. The name is fair.

## 3. Is hardness genuine and correct?

**What is in the file.** For a formula `f` and a bound `L`:

- palette `palE`: vertices `0, 1, 2` (call them T, F, B) pairwise joined;
  vertex `3` joined to `0` and `2`;
- `pairE L`: for each `x < L`, vertices `4 + 2x` (literal `x`) and `5 + 2x`
  (literal `¬x`), joined to each other and to `2`;
- fresh vertices from `b = 4 + 2L`; in a clause with first fresh vertex `b`,
  the literal in position `i < 3` gets `p = b + 3i`, `p + 1`, `p + 2` with
  edges `(p, a)`, `(p, p+1)`, `(p+2, p)`, `(p+2, p+1)`, `(p+1, litV l)`,
  where `a = 3` for `i = 0` and `a = b + 3(i-1) + 2` otherwise;
- `closeE`: a clause with `m ≤ 3` literals gets `(a_m, 1)`, `(a_m, 2)` with
  `a_m` its last accumulator (`a_0 = 3`); a clause with `m > 3` gets `(3, 1)`;
- the next clause starts at `b + 3 · min m 3`; `n = 4 + 2L + cnfV f`.

The map is a function of the formula only; it cannot depend on the answer.
I wrote my own construction from the prose description and compared it, as
a set of pairs and in `n`, with the file's lists on every formula used
below: no difference.

**Independent derivation.** Fix a proper colouring and name the colours of
`0, 1, 2` T, F, B (distinct, a triangle).

- Vertex `3` is joined to T and B, so it has colour F. Hence the edge
  `(3, 1)` can never be satisfied.
- A literal vertex is joined to B, so it is T or F; the two vertices of a
  variable are joined, so exactly one is T. Put `σ x = true` iff vertex
  `4 + 2x` is T. Then a literal is true under `σ` iff its vertex is T. This
  needs the variable gadget to be present and in range, which is the
  hypothesis `l.2 < L`.
- The gadget. `p`, `p+1`, `p+2` form a triangle; `p ≠ a`; `p+1 ≠ lit`. By
  exhaustive enumeration (scratch `#eval`, and by hand), the set of possible
  colours of the output `p + 2` is:

  | accumulator | literal | possible outputs |
  | --- | --- | --- |
  | `x` | `x` (same colour, any of T, F, B) | `{x}` only |
  | different colours | | `{T, F, B}` (anything) |

  By hand for the forced case: `p ≠ x` and `p+1 ≠ x` and `p ≠ p+1`, so
  `{p, p+1}` are the two other colours and the output is `x`. So the gadget
  is an OR in the following precise sense: if accumulator and literal are
  both F the output is F; if at least one is T the output *can* be T (and
  can also be F or B).
- Colouring ⟹ satisfiable. Suppose a clause with `m ≤ 3` literals is false
  under `σ`. All its literal vertices are F and the first accumulator
  (vertex `3`) is F, so by induction along the chain every accumulator is F,
  including the last. But the last accumulator is joined to vertex `1`
  (colour F): contradiction. For `m = 0` the last accumulator is vertex `3`
  itself and the closing edge is `(3, 1)`. A clause with `m > 3` gives
  `(3, 1)` directly. So every clause has at most three literals and is true.
  Note that this direction never needs the outputs to be T or F; an output
  coloured B is allowed and does no harm.
- Satisfiable ⟹ colouring. Colour the palette T, F, B, vertex `3` F, and
  literal vertices by `σ`. Along each chain choose the output T as soon as
  the accumulator or the literal is T (possible by the table, with explicit
  colours `gr_P`, `gr_Q`, `gr_O` in the file, which I checked by hand:
  `a = T`: `(F, B, T)`; `a = F, l = T`: `(B, F, T)`; `a = l = F`:
  `(T, B, F)`), and F otherwise. A true clause with `1 ≤ m ≤ 3` literals has
  last accumulator T, which satisfies both closing edges (`≠ F`, `≠ B`).
  Gadgets of different clauses share no fresh vertex, so the choices do not
  interact.
- Special cases. Width 0: closing edges `(3,1)`, `(3,2)`, the first
  unsatisfiable; an empty clause is unsatisfiable, consistent. Width 1 and
  2: a shorter chain, same argument. Width > 3: three gadgets are still
  written (harmless) and `(3, 1)` kills the instance; consistent with
  `ThreeSat`, which requires width ≤ 3. Repeated literals: the same literal
  vertex is used by several gadgets, no conflict. Tautological clause: one
  of the two vertices is T. Unused variables below `L`: a vertex pair
  attached only to B, always colourable. Empty formula: palette plus
  variable gadgets, colourable; consistent (the empty formula is
  satisfiable).
- Range. With `l.2 < L` every edge of `pairE`, `cnfE` and `palE` has both
  endpoints below `n` (`gr_cnfE_range`, and by inspection). So the meaningful
  edges are all in range, and hardness is not obtained by hiding edges out
  of range. Only `J` is out of range, and `J` is not needed for the
  equivalence.
- Junk. An edge whose first endpoint is `≥ n` is skipped by `IsColoring`
  whatever its second endpoint, so adding `J` changes nothing.

The derivation agrees with `graph_correct`.

*The hypothesis `l.2 < L` is necessary.* For `L = 0` and
`f = [[(false, 0)]]` the file's lists give `n = 7` and the edge `(5, 5)`
(the vertex of `¬x₀` collides with the fresh vertex `p + 1`), so the graph
is not colourable although `f` is satisfiable (scratch `#eval`). The
reduction always supplies `L = |w|`, and `CnfS.decode_var_lt` gives
`l.2 < |w|`, so this does not arise.

**Brute force** (scratch `#eval`; exploration, not proof). Testers written
for this audit, independent of the file's predicates: an exhaustive
satisfiability test; a colourability test that colours the palette and
variable vertices by backtracking and then each connected component of the
rest independently; a second one that deletes vertices of degree at most 2
and backtracks; and a plain test over all `3^n` colourings. The three
colouring tests agree on all 32 768 lists of pairs `a ≤ b` over the names
`0..4` (loops included) for `n = 4` and `n = 5`. Comparison of
"file's graph is colourable" with "all widths ≤ 3 and satisfiable":

| Family | Formulas | Colourable | Mismatches |
| --- | --- | --- | --- |
| all formulas with at most 2 clauses of width 0 to 4 over two variables, `L = 2` | 116 623 | 7 105 | 0 |
| one clause of width 0 to 4 over two variables, `L ∈ {2, 3, 6}`, without and with five junk edges (first endpoint `≥ n`; second endpoint in range, out of range, or a loop) | 2 046 | 504 | 0 |
| three clauses of width 0 to 2 over two variables | 9 261 | 6 752 | 0 |
| pseudo-random, three variables, 1 to 10 clauses, widths 1 to 3 with a few of width 0 and 4 | 4 000 | 2 416 | 0 |
| pseudo-random, three variables, 2 to 14 clauses of width exactly 3 | 3 000 | 2 775 | 0 |
| the eight sign patterns on three variables, and each choice of seven of them | 9 | 8 | 0 |

Total 134 939 formulas (the first family includes the empty formula and
every single clause), 0 mismatches. The count 7 105 in the first row equals
the hand count (1 + 84 + 84² − 36). In every case the file's lists were
loop-free with all edges in range, and equal as sets to my own construction.

**The machine side.** `tcRed w` is, as printed, `absF` applied to a
transducer run on `w` padded in front with `|w|` marks. In
`tcRed_computable` it is the composition of `Universal.padPoly` (padding),
`Universal.transducerComputable` (the finite-state transducer `tcδ`,
`tcFin`) and `CnfS.absComputable` (the counter machine), via
`compComputableInPolyTime` and `CSat.computable_congr`; all four predate the
file. The new objects are a finite transition table and its correctness
proof. "No new Turing machine was written" is accurate in that sense. The
map is fixed; it does not consult the answer.

`tcRed_mem` is `tcRed_spec` + `encodeIS_mem` + `graph_correct` with
`L = |w|`, `f = decodeCnf w`, the `J` of the specification, and
`decode_var_lt`. The right-hand side of `graph_correct` is then literally
the definition of `w ∈ ThreeSat`.

**What `J` is.** `decodeCnf` drops the literals after the last
end-of-clause mark. The transducer cannot know that a clause will not be
closed, so it has already written their gadgets. Because the vertex counter
advances only when a clause is closed, those gadgets use fresh vertices
`≥ n`, and every gadget edge has a fresh vertex as its *first* endpoint. So
the output contains edges such as `(n, 3)` or `(n + 1, 4)` from a
non-vertex to a vertex. Numerically (all 2047 strings of length at most
10): `J` is empty exactly when `w` is a canonical code,
`encodeCnf (decodeCnf w) = w` (411 strings), and every edge of `J` has first
endpoint `≥ n`. Consequences:

- For canonical formula codes the output is a canonical graph code,
  loop-free, with all edges in range (observed; follows informally from the
  nil case of `tc_stream`).
- For the other inputs the output is a canonical code of the *lenient*
  format. So `threeSat_reducible_threeColorable` does not by itself give a
  reduction into strict codes. This differs from Clique, where the image of
  the reduction is strict. Hardness of the strict-format problem is of
  course classical, and would follow formally from a reduction that first
  normalises the formula code, or from the "open chain" variant the header
  lists as rejected; neither is formalized. See D2.

**Concrete evaluations** (scratch `#eval`; exploration only). For each row
I checked that the decoded output has `n = 4 + 2|w| + cnfV (decodeCnf w)`,
`k = 0`, edge list `pairE |w| ++ cnfE (4 + 2|w|) (decodeCnf w) ++ J ++ palE`
with every edge of `J` starting at `≥ n`, that the output string equals
`encodeIS` of the decoded triple, that no edge is a loop, and that all
edges other than `J` are in range ("spec ok"). "3-col" is my tester on the
decoded output, "3-SAT" my tester on `decodeCnf w`.

| Input `w` | `|w|` | output bits | `n` | edges | `J` | 3-col | 3-SAT |
| --- | --- | --- | --- | --- | --- | --- | --- |
| empty | 0 | 35 | 4 | 5 | none | yes | yes |
| `F` (one empty clause) | 1 | 83 | 6 | 10 (incl. `(3,1)`) | none | no | no |
| `T` | 1 | 145 | 6 | 13 | `(6,3),(6,7),(8,6),(8,7),(7,4)` | yes | yes |
| `TT` | 2 | 202 | 8 | 16 | `(8,3),(8,9),(10,8),(10,9),(9,4)` | yes | yes |
| `TTT` (cut inside an index) | 3 | 269 | 10 | 19 | `…,(11,6)` | yes | yes |
| code of `x₀` | 4 | 380 | 15 | 24 | none | yes | yes |
| the same without its last bit | 3 | 267 | 10 | 19 | `(10,3),(10,11),(12,10),(12,11),(11,4)` | yes | yes |
| `x₀ ∧ ¬x₀` | 8 | 1 044 | 26 | 43 | none | no | no |
| `x₀ ∨ ¬x₀` | 7 | 883 | 24 | 38 | none | yes | yes |
| `x₁ ∨ x₁ ∨ x₁` | 13 | 2 128 | 39 | 61 | none | yes | yes |
| one clause of width 4 | 15 | 2 433 | 43 | 66 | none | no | no |
| the same, clause not closed | 14 | 2 220 | 32 | 62 | 15 edges (three gadgets) | yes | yes |
| `x₀`, then unclosed `¬x₀, x₁` | 10 | 1 553 | 27 | 52 | 10 edges | yes | yes |
| eight sign patterns on three variables | 104 | 102 471 | 284 | 453 | none | no | no |
| seven of them | 91 | 78 957 | 249 | 397 | none | yes | yes |
| the eight, followed by `TFT` | 107 | 108 786 | 290 | 467 | 5 edges | no | no |
| the eight, last clause not closed | 103 | 100 586 | 273 | 448 | 15 edges | yes | yes |

"Spec ok" held in every row. For the empty input the output is
`TFTF TTFTTF TFTTF TTTTFF TTTTFTTF F TTTT F`, the code of the palette alone
with `n = 4`. For `F` the decoded output is
`[(4,5),(4,2),(5,2),(3,1),(3,2)] ++ palE` with `n = 6`.

Exhaustive check: for all 8191 bitstrings of length at most 12, "spec ok"
holds (0 failures) and "3-col = 3-SAT" holds (0 mismatches); 2412 are
members; 6552 have a non-empty `J`. The output is quadratic in `|w|`
(vertex numbers are unary and there are `|w|` variable gadgets), as the
table shows.

**Loop-freeness of the outputs** (claimed without proof in the header).
True. Argument: palette and variable edges are visibly not loops. In a
gadget with fresh vertices `p, p+1, p+2 ≥ b ≥ 4 + 2|w|`: the accumulator is
`3` or the previous output `p − 1`; the literal vertex is at most
`4 + 2(|w| − 1) + 1 < 4 + 2|w| ≤ p` because every variable index, including
that of a literal cut short by the end of the input, is below `|w|`. Closing
edges join an accumulator (`3` or `≥ b + 2`) to `1` and `2`, or are `(3,1)`.
The same holds for the gadgets in `J`. Confirmed on all 8191 strings above
and on the longer samples. Without the bound on variable indices the claim
is false for the abstract lists (the example `(5, 5)` above); the header's
sentence is about "the produced edge lists" and is correct for the
reduction.

## 4. Membership in NP

`np_V (x, c)` is the conjunction of a cover test and three edge tests.
`np_V_iff`: accepted iff (i) every `v < n` has at least one of the bits
`3v`, `3v + 1`, `3v + 2` of `c` set, and (ii) for each colour `j < 3` and
**every listed pair** `(u, v)` (in range or not, loop or not), the bits
`j + 3u` and `j + 3v` are not both set. Bits beyond the end of `c` read as
`false`.

Is `∃ c, |c| ≤ 3|x| ∧ np_V (x, c)` exactly 3-colourability of the decoded
graph? Yes (`np_correct`; I read its proof):

- Sound. Given an accepted `c`, let `col v` be the first permitted colour of
  `v` (colour 2 if none). For a listed pair with both entries below `n`,
  (i) gives that the bit `col u + 3u` and the bit `col v + 3v` are set; if
  `col u = col v = j` this contradicts (ii). So `col` is a proper colouring.
  A vertex with several permitted colours does no harm: (ii) forbids a
  common permitted colour on an edge, which is stronger than what the chosen
  colouring needs. A certificate permitting several colours is a "list"
  certificate from which any choice works.
- Complete. Given a colouring, take `np_cert n col`: length exactly `3n`,
  bit `j + 3v` set iff `v < n` and `col v = j` (`np_cert_get`). (i) holds.
  For (ii), if both bits are set for a listed pair then both entries are
  below `n` and have colour `j`, contradicting the colouring. In particular
  a pair with an entry `≥ n`, or a loop at a number `≥ n`, never has both
  bits set, because this certificate has no bit at positions `≥ 3n`. That
  is why quantifying (ii) over all listed pairs is harmless: the verifier
  is stricter than necessary on certificates that set bits for
  non-vertices, but the honest certificate never does.
- A loop at a vertex `u < n` is rejected by every certificate: (i) forces a
  permitted colour `j` at `u`, and (ii) for the pair `(u, u)` forbids it.
  Consistent with the semantics.
- Length. `3n ≤ 3|x|` because `n ≤ |x|` in the unary code
  (`ISet.vf_decG_le`). The polynomial in `inNP_threeColorable` is `3 · X`.

Evaluations of `np_V` (scratch `#eval`; exploration): triangle with the
certificate of the colouring `0, 1, 2`: accepted; the same followed by three
extra `true` bits: accepted (no listed pair involves vertex 3); certificate
too short to cover vertex 2: rejected; two adjacent vertices with the same
single colour: rejected; vertex 0 permitted colours 0 and 1 with vertex 1
permitted colour 1: rejected; path `0–1` on three vertices with bits
`TFT FTF TTT` (several permitted colours, none shared along the edge):
accepted; K4 with `n = 3` and the certificate of `0, 1, 2`: accepted; the
same certificate with a bit set for the non-vertex 3: rejected (the
strictness just described; harmless); edge `(0,1)` plus loop `(5,5)` with
`n = 2`: accepted; loop `(0,0)` with `n = 1`: rejected for `[T,F,F]` and
for `[]`; empty input with empty certificate: accepted; K4 with `n = 4`
against the certificates of sixteen colourings: all rejected.

`np_V_computable` composes `Universal.transducerComputable`,
`CnfS.absComputable`, `CnfS.ccRed_computable`, `CSat.evalComputable`,
`pairMapComputableInPolyTime`, `compComputableInPolyTime` and
`bothComputableInPolyTime`, all from earlier files. No new machine.

## 5. Hole search

Text search of the file for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `infix`, `#eval`, `partial`, `decreasing_by`,
`termination_by`, `import all`, `local`, `scoped`, `private`, `attribute`,
`noncomputable`, `instance`, `class`, `structure`, `inductive`, `deriving`,
`@[`: the only hits are the word "instance" in two comments and
`@[expose] public section`. The imports are
`PvsNpCertificates.IndependentSet`,
`Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex` and `Mathlib.Tactic`.
The only commands that are not declarations are the twenty `#print axioms`
lines. The file declares no class, no instance, no structure and no
inductive type (the state types are `abbrev`s of existing types).

Environment scan (scratch metaprogram): the module declares 368 constants,
287 of them theorems; none is an axiom or an opaque constant; no constant is
registered as an instance; the only non-safe constants are the four
compiler auxiliaries `cnfV._unsafe_rec`, `cnfE._unsafe_rec`,
`clE._unsafe_rec`, `np_cov._unsafe_rec`, which Lean generates for every
structurally recursive definition and which no proof can refer to; no
constant under `PvsNpCertificates` in the whole environment is an axiom.

## 6. Recompilation and axiom lines

`./lakew env lean PvsNpCertificates/ThreeColoring.lean` exited with status
0 and no warnings in about ten seconds. Its output is **byte-identical** to
[`replay-ThreeColoring.txt`](../../formalization/evidence/replay-ThreeColoring.txt)
(twenty lines).

| Declaration | Named in | `#print axioms` line in the file | Axioms |
| --- | --- | --- | --- |
| `threeColorable_npComplete` | PROGRESS, LEAN_VERIFICATION, GUIDE | yes | `propext`, `Classical.choice`, `Quot.sound` |
| `threeSat_reducible_threeColorable` | PROGRESS, LEAN_VERIFICATION | yes | same three |
| `pEqNP_iff_inP_threeColorable` | PROGRESS | yes | same three |
| `inNP_threeColorable`, `npHard_threeColorable` | file header | yes | same three |
| `TCol.graph_correct` | PROGRESS, LEAN_VERIFICATION | yes | same three |
| `TCol.tcRed_spec`, `TCol.tcRed_mem`, `TCol.np_correct` | PROGRESS | yes | same three |
| `TCol.tcRed_computable`, `TCol.np_V_iff`, `TCol.np_V_computable` | file header | yes | same three |
| `TCol.encodeIS_mem` | LEAN_VERIFICATION | yes | `propext`, `Quot.sound` |
| `TCol.colorable3_iff_simpleGraph` | PROGRESS | yes | same three |
| `TCol.colorable3_filter` | file header | yes | `propext` |
| `TCol.triangle_mem_threeColorable` | — | yes | `propext`, `Quot.sound` |
| `TCol.k4_notMem_threeColorable`, `TCol.loop_notMem_threeColorable` | file header (`loop_…`) | yes | same three |
| `TCol.threeColorable_ne_zero` | — | yes | `propext` |
| `TCol.threeColorable_ne_top` | — | yes | same three |
| `TCol.not_colorable3_loop` | file header | **no** | none (printed in scratch) |
| `TCol.nil_mem_threeColorable` | file header | **no** | `propext` (scratch) |
| `TCol.outOfRange_mem_threeColorable` | file header | **no** | `propext`, `Quot.sound` (scratch) |

Every theorem named in `docs/PROGRESS.md`, `docs/LEAN_VERIFICATION.md` and
`docs/GUIDE.md` has its axiom line. No axiom other than the three standard
ones of classical Lean with Mathlib appears.

## 7. Defects and document sentences

No defect of high or medium severity. Low-severity points:

**D1 (low, stale status once this report is linked).** `docs/PROGRESS.md`:

> Status: **kernel-checked; headline statements confirmed by the synthesizing
> agent; not yet independently audited.** Classical (Karp 1972; Garey, Johnson
> and Stockmeyer 1976).

Replace with:

> Status: **kernel-checked; independently audited**
> ([report](../research/reports/2026-12-24-three-coloring-independent-audit.md)).
> Classical (Karp 1972; Garey, Johnson and Stockmeyer 1976).

**D2 (low, incomplete: the reduction itself uses out-of-range edges).**
`docs/PROGRESS.md`:

> The map is computed for every bitstring by a
> transducer and the counter machine of `CnfSat.lean` (`TCol.tcRed_spec`,
> `TCol.tcRed_mem`).

Not false, but it omits the padding step, cites no computability theorem,
and hides the one place where this development differs from Clique: the
output is not always a strict graph code. Replace with:

> The map is computed for every bitstring by padding, a
> transducer and the counter machine of `CnfSat.lean`
> (`TCol.tcRed_computable`). Its output is the code of the graph of the
> decoded formula with one variable gadget for every index below `|w|`,
> plus, when the last clause of `w` is not closed, the gadget edges of its
> literals, all of which start at a number that is not a vertex and
> therefore impose nothing (`TCol.tcRed_spec`, `TCol.tcRed_mem`). So for
> such ill-formed inputs the hardness proof relies on the convention that
> out-of-range edges are permitted in a code; a reduction into codes with
> all edges in range is not formalized.

**D3 (low, incomplete list of conventions).** `docs/PROGRESS.md`:

> Conventions to know: all numbers in unary; total decoder (a string ending
> inside the edge list decodes to `n = 0` and is a member, the empty string
> included); edges with an endpoint outside `0..n-1` impose nothing; a loop on
> an in-range vertex makes the instance a non-member; the reduction emits a
> variable gadget for every index below `|w|`.

Not false. It omits the other ill-formed strings and the role of `k`.
Replace with:

> Conventions to know: all numbers in unary; the number `k` of the code is
> ignored, and so is everything after the `false` that ends the run for `n`;
> total decoder (a string ending inside the edge list decodes to `n = 0` and
> is a member, the empty string included; a string ending inside the run for
> `n` is judged with the number of `true`s read so far as `n`, so cutting a
> code there can turn a non-member into a member); edges with an endpoint
> outside `0..n-1` impose nothing (`TCol.colorable3_filter`), hence every
> instance with `n = 0` is a member; a loop on an in-range vertex makes the
> instance a non-member; the reduction emits a variable gadget for every
> index below `|w|`.

and the last sentence of that paragraph,

> The file's docstring claims without
> proof that the reduction's outputs are loop-free; no theorem depends on it.

can be sharpened to:

> The file's docstring claims without
> proof that the reduction's outputs are loop-free; no theorem depends on
> it. The independent audit found the claim true (an informal argument from
> the bound on variable indices, and a check of all 8191 inputs of length at
> most 12); it is not formalized.

**D4 (low, `docs/GUIDE.md` row omits the loop convention).**

> Same unary code and total decoder as Independent Set, with `k` ignored; out-of-range edges impose nothing.

Replace with:

> Same unary code and total decoder as Independent Set, with `k` ignored; out-of-range edges impose nothing (the reduction's output can contain some); a loop on a vertex makes a non-member.

**D5 (low, evidence).** `TCol.not_colorable3_loop`,
`TCol.nil_mem_threeColorable` and `TCol.outOfRange_mem_threeColorable` are
cited in the file's header as the evidence for three conventions and have no
`#print axioms` line. Add the three lines and regenerate the evidence file.
Not required for soundness (their axioms, printed in scratch, are in the
table of section 6).

**Optional additions, not defects.**

- The hypothesis-free bridge `bridge'` of section 2, or at least weakening
  the hypothesis of `colorable3_iff_simpleGraph` to
  `∀ e ∈ E, e.1 < n → e.1 ≠ e.2`.
- A lemma that `J = []` for canonical formula codes, and loop-freeness and
  in-range-ness of the output in that case; this would make "hardness for
  strict codes of canonical formulas" a statement instead of an observation.
- The header sentence "The produced edge lists contain no loop, but this is
  not proved" could say "the edge lists produced by `tcRed`", since the
  abstract lists of `graph_correct` can contain a loop when a variable index
  is not below `L`.
- Renaming `TCol.encodeIS_mem`, `TCol.cnfE`, `TCol.cnfV`, `TCol.pairE` to
  avoid the clash of short names with `ISet`.

**Sentences checked and found accurate.** In `docs/PROGRESS.md`: the gloss
of `TCol.Colorable3` ("some assignment of three colours gives different
colours to the endpoints of every listed edge whose endpoints are both among
`0..n-1`"); "using the code and total decoder of Independent Set with the
number `k` ignored"; "The gadgets are chained, one per literal, rather than
arranged as the usual two-gadget tree, so clauses of width one and two need
no padding; an empty clause or a clause with more than three literals
produces an edge no colouring can satisfy (`TCol.graph_correct`)" (the edge
is `(3, 1)` in both cases); "Membership in NP is a verifier assembled from
existing machines (`TCol.np_correct`). No new Turing machine was written.";
"For loop-free edge lists the semantics agrees with Mathlib's
`SimpleGraph.Colorable 3` on `Fin n`"; "This says nothing about whether
3-Colourability is in P". `docs/LEAN_VERIFICATION.md` lists only names, all
of which exist with the stated meaning. `README.md`: "… Clique and
3-Colourability are NP-complete, in total unary encodings", with "binary
encodings" listed as not established, is accurate.
`docs/RESEARCH_DIRECTION.md` lists 3-Colourability among the reductions
done. The header comment of `ThreeColoring.lean` matches the code in every
point I checked: the description of the graph, of `closeE` (including the
empty clause), of `tcRed_spec` and the origin of the junk edges, of the
certificate format and the reason out-of-range edges are harmless for the
verifier, the certificate bound `3|x|`, and the decoder conventions.

## Unresolved steps and next obligations

- Nothing is unresolved in the proof.
- Not formalized, and (after D2 and D3) stated as such: the binary-encoding
  variant; a reduction whose outputs are always strict codes; loop-freeness
  of the outputs; a bridge without the loop hypothesis.
- Next concrete step if wanted: the document edits D1 to D4, the three
  `#print axioms` lines of D5 (which change the evidence file), and
  optionally the lemma `J = []` for canonical formula codes.

## Scope and outcome of this review

Scope: statements, definitions, encoding conventions, the mathematical
content of the gadget reduction (re-derived by hand and tested by brute
force), the composition of the machine, the verifier and its certificate
format, a hole search, a recompilation, and the documents. Outcome: no flaw
in the Lean development; no high or medium defect; five low-severity
documentation and evidence points with replacement text. The reviewer did
not write or edit the audited file and had no part in its development.
