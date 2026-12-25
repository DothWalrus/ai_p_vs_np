# Independent audit of `HittingSet.lean` and `CoNP.lean`

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:

- [`HittingSet.lean`](../../formalization/PvsNpCertificates/HittingSet.lean)
  (1104 lines, SHA-256 `817eb967…29403575`) and
  [`CoNP.lean`](../../formalization/PvsNpCertificates/CoNP.lean) (401 lines,
  SHA-256 `7604852d…0f37bdc2a2`), at commit
  `bda2051`, clean working tree;
- their descriptions in `docs/PROGRESS.md` (sections "Hitting Set is
  NP-complete" and "coNP, coNP-completeness and NP versus coNP"),
  `docs/LEAN_VERIFICATION.md`, `docs/GUIDE.md`, `README.md`, and the header
  comments of the two Lean files.

The definitions `InP`, `InNP`, `PEqNP`, `PNeNP`, `PolyTimeReducible`,
`NPHard`, `NPComplete`, `InCoNP`, `complement`, the languages `CnfSat`,
`ThreeSat`, `CircuitSat`, `VertexCover` and the formula code
`CnfS.encodeCnf` / `CnfS.decodeCnf` were audited earlier (see
[Dominating Set](2026-12-24-dominating-set-independent-audit.md) and the
reports it cites) and were not re-audited. I only confirmed that the two
files use those same constants.

## Plain-language summary

**Part A.** `HittingSet.lean` claims a Lean proof that Hitting Set (given a
family of finite sets and a number `k`, are there at most `k` elements such
that every set contains one of them?) is NP-complete for this repository's
definitions. The kernel accepted the file. The main question for a human
reader is whether the way instances are written as bitstrings is honest,
because the code was chosen so that the reduction from CNF-SAT copies its
input.

Outcome: **the theorems are as claimed and I found no flaw in them. The
language is the genuine textbook problem.** The code is a relabelling of
elements, not a computation: an element `e` is written as a parity bit and
`e / 2` in unary, every family of lists of naturals and every budget has a
code, and decoding inverts encoding. The combinatorial predicate applied to
the decoded family is the textbook one. Hardness is not smuggled in by the
code: the reduction adds a real gadget (a pair `{2x, 2x+1}` per variable and
a budget) and the correctness theorem `HSet.hit_correct` does not mention
codes at all. The code is polynomially (linearly) related to a plain unary
code of elements. That last equivalence is **not formalized**, and the
documents do not say so; this is the most useful point for a reader (H1
below). There is no defect of high or medium severity; there are seven
low-severity or informational points about documents (section A6).

**Part B.** `CoNP.lean` adds the definitions of coNP-hardness,
coNP-completeness and the statement "NP = coNP", and 49 class-level theorems.
Outcome: **the definitions are the standard ones and the theorems are as
claimed.** Only the direction "P = NP implies NP = coNP" is proved; no
theorem states or implies the converse, and nothing decides `NPEqCoNP`.
Several theorems are restatements or one-line repackagings of earlier facts
(listed in section B3; the documents name two). One document phrase is
imprecise: the complement of `ThreeSat` is not "unsatisfiability" (it also
contains every satisfiable formula with a clause of more than three
literals). No defect of high or medium severity; four low or informational
points (section B4).

Both files are classical textbook material. Neither says anything about
whether P = NP or NP = coNP.

## Verification level

| Item | Level |
| --- | --- |
| The theorems of `HittingSet.lean` and `CoNP.lean` | kernel-checked (recompiled by me; output identical to the stored evidence) |
| That the statements match the prose and the textbook notions | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| A Boolean exhaustive checker `hitB` with `hitB F k = true ↔ HSet.HasHit F k` for all `F`, `k` | kernel-checked in scratch (axioms `propext`, `Classical.choice`, `Quot.sound`); not in the repository |
| 19 hand-built instance statements (section A2), 5 code strings, 8 decoder values on ill-formed strings | kernel-checked in scratch (`decide` through `hitB_iff`) |
| Length of a code: `|encodeHS F k| = k + 1 + Σ_S (1 + Σ_{e ∈ S} (e / 2 + 3))` | kernel-checked in scratch (`enc_len`; axioms `propext`, `Quot.sound`); not in the repository |
| The hypothesis "variables below `L`" of `hit_correct` is necessary | kernel-checked counterexample in scratch |
| A satisfiable formula whose code is in `complement ThreeSat` | kernel-checked in scratch |
| My re-derivation of the gadget argument (section A3) | informal argument; the formal counterpart is `HSet.hit_correct` |
| `HasHit (pairs ++ clause sets) L ↔ satisfiable` on 87 236 formulas (104 567 formula/parameter combinations); `hsRed` against my own specification and against CNF-SAT membership on all 2047 bitstrings of length at most 10; `decodeHS` against my own parser on all 16 383 bitstrings of length at most 13; the verifier against my own acceptance predicate on 132 090 (instance, certificate) pairs | numerical exploration by `#eval` with my own testers, not proof (the general statements are kernel-checked in the file) |
| Polynomial-time equivalence of this code with a plain unary element code | informal argument only; **not formalized anywhere** |
| Hardness for a strict code format (only strings in the range of `encodeHS`) | informal; not a consequence of `hsRed_spec` alone, see section A3 |

I did not read tactic bodies line by line (I read all definitions, all
statements, and the proofs of `hit_of_sat`, `sat_of_hit`, `hsRed_mem`,
`hsRed_computable`, `hv_correct`, `hv_V_iff`, `decodeHS_lt`,
`hasCover_iff_hasHit`, `hasHit_iff_hasSetCover_dual`, and every proof of
`CoNP.lean`, which are short).

Scratch files (outside the repository, session-local, not kept):
`S1.lean` (statements, `hitB_iff`, instances, decoder, `enc_len`), `S2.lean`
(reduction exploration), `S3.lean` (verifier exploration), `S4.lean`
(complement of `ThreeSat`), `S5.lean` (strict format). The essential contents
are reproduced below so that they can be rebuilt.

# Part A. `HittingSet.lean`

## A1. Exact statements

Printed by `#check` / `#print` in a scratch file importing the module:

```lean
def HSet.Hits   : List (List ℕ) → Finset ℕ → Prop := fun F H => ∀ S ∈ F, ∃ e ∈ S, e ∈ H
def HSet.HasHit : List (List ℕ) → ℕ → Prop := fun F k => ∃ H, H.card ≤ k ∧ Hits F H
def HSet.litEl  : Lit → ℕ := fun l => 2 * l.2 + if l.1 = true then 0 else 1
def HSet.elLit  : ℕ → Lit := fun e => (decide (e % 2 = 0), e / 2)
def HSet.encodeHS : List (List ℕ) → ℕ → List Bool :=
  fun F k => List.replicate k true ++ false :: encodeCnf (List.map (List.map elLit) F)
def HSet.decodeHS : List Bool → List (List ℕ) × ℕ :=
  fun w => (List.map (List.map litEl) (decodeCnf (hsTl w)), hsK w)
def HittingSet : Language Bool := {w | HasHit (decodeHS w).1 (decodeHS w).2}

hittingSet_npComplete        : NPComplete HittingSet
cnfSat_reducible_hittingSet  : PolyTimeReducible CnfSat HittingSet
inNP_hittingSet              : InNP HittingSet
npHard_hittingSet            : NPHard HittingSet
pEqNP_iff_inP_hittingSet     : PEqNP ↔ InP HittingSet
threeSat_reducible_hittingSet    : PolyTimeReducible ThreeSat HittingSet
vertexCover_reducible_hittingSet : PolyTimeReducible VertexCover HittingSet
hittingSet_reducible_vertexCover : PolyTimeReducible HittingSet VertexCover

HSet.hit_correct : ∀ (L : ℕ) (f : Cnf) (P : List (List ℕ)),
  (∀ S ∈ P, ∃ x < L, S = [2 * x, 2 * x + 1]) → (∀ x < L, [2 * x, 2 * x + 1] ∈ P) →
  (∀ c ∈ f, ∀ l ∈ c, l.2 < L) → (HasHit (P ++ clSets f) L ↔ Satisfiable f)
HSet.hsRed_spec : ∀ w, hsRed w =
  List.replicate (2 * w.length) true ++ false :: (encodeCnf (hsPairs 0 w.length) ++ w)
HSet.hsRed_decode : ∀ w, decodeHS (hsRed w) =
  (clSets (hsPairs 0 w.length) ++ clSets (decodeCnf w), 2 * w.length)
HSet.hsRed_computable : Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits hsRed)
HSet.hsRed_mem : ∀ w, w ∈ CnfSat ↔ hsRed w ∈ HittingSet
HSet.hv_V_iff : ∀ x c, hsV (x, c) = true ↔
  (∀ S ∈ (decodeHS x).1, ∃ e ∈ S, c.getD e false = true) ∧ List.count true c ≤ (decodeHS x).2
HSet.hv_correct : ∀ x, x ∈ HittingSet ↔ ∃ c, c.length ≤ 2 * x.length ∧ hsV (x, c) = true
HSet.decodeHS_lt : ∀ x, ∀ S ∈ (decodeHS x).1, ∀ e ∈ S, e < 2 * x.length
HSet.decodeHS_encodeHS : ∀ F k, decodeHS (encodeHS F k) = (F, k)
HSet.encodeHS_injective : encodeHS F k = encodeHS F' k' → F = F' ∧ k = k'
HSet.encodeHS_mem_hittingSet : ∀ F k, encodeHS F k ∈ HittingSet ↔ HasHit F k
HSet.hasHit_iff_union : ∀ F k, HasHit F k ↔ ∃ H, H.card ≤ k ∧ Hits F H ∧ ∀ e ∈ H, ∃ S ∈ F, e ∈ S
HSet.hasHit_iff_universe : ∀ F n k, (∀ S ∈ F, ∀ e ∈ S, e < n) →
  (HasHit F k ↔ ∃ H, (∀ e ∈ H, e < n) ∧ H.card ≤ k ∧ Hits F H)
HSet.hasCover_iff_hasHit : ∀ n E k, VCov.HasCover n E k ↔
  HasHit (List.map (fun e => [e.1, e.2]) (List.filter (fun e => decide (e.1 < n ∧ e.2 < n)) E)) k
HSet.hasHit_iff_hasSetCover_dual : ∀ F N k, (∀ S ∈ F, ∀ e ∈ S, e < N) →
  (HasHit F k ↔ HasSetCover (dualFam F N) F.length k)
```

Findings.

- The eight headline theorems have **no hypotheses**.
- `NPComplete`, `NPHard`, `PolyTimeReducible`, `InNP` print as the
  definitions of `Composition.lean` and `Statement.lean`
  (`NPComplete B := InNP B ∧ NPHard B`; reductions are many-one maps computed
  by `TM2ComputableInPolyTime encodeBits encodeBits`; `InNP` uses
  `encodePair` and `Computability.encodeBool`). The file defines no constant
  with any of these names; `HSet.hv_V_computable` has the type
  `Nonempty (TM2ComputableInPolyTime encodePair Computability.encodeBool HSet.hsV)`,
  the type `InNP` asks for. There is no shadowing.
- `hsRed` is one fixed function (`def`, no choice), and the same constant
  occurs in `hsRed_computable`, `hsRed_spec` and `hsRed_mem`.
- The hypotheses of `hit_correct` are stated in the documents and are
  satisfiable (`hit_correct_pairSets`). The hypothesis on the variables is
  necessary: kernel-checked in scratch, `[[(true, 5)]]` is satisfiable but
  `¬ HasHit (pairSets 1 ++ clSets [[(true, 5)]]) 1`.

## A2. Is this really Hitting Set, and is the code honest?

**The predicate.** `HasHit F k` says: some finite set `H` of naturals with
`|H| ≤ k` contains an element of every list of `F`. This is the textbook
predicate with "at most `k`". Order and repetition in the lists are
irrelevant because only membership is used (`hasHit_iff_finset` restates it
with `S.toFinset ∩ H` non-empty).

**No universe.** A textbook instance has a universe `U`, sets `S_i ⊆ U` and
`H ⊆ U`. Here `H` ranges over all finite sets of naturals.
`hasHit_iff_union` (no hypothesis) shows that `H` may be taken inside the
union of the family, and `hasHit_iff_universe` shows that for any
`n` with all sets inside `{0, …, n − 1}` the restriction `H ⊆ {0, …, n − 1}`
changes nothing. Both statements are exactly what is needed, and the second
has only the hypothesis that the universe contains the sets (an instance
violating it is ill-formed in the textbook sense). The universe-free
formulation is therefore equivalent to the textbook one. I agree with the
documents.

**The code.** An instance `(F, k)` is written `true^k`, `false`, then for
each set the codes of its elements followed by `false`; the element `e` is
`true`, a parity bit (`true` iff `e` is even), `true^(e/2)`, `false`.
Facts, all kernel-checked (in the file unless marked):

- `decodeHS (encodeHS F k) = (F, k)` for **all** `F : List (List ℕ)` and
  `k` (`decodeHS_encodeHS`), hence the code is injective and
  `encodeHS F k ∈ HittingSet ↔ HasHit F k`.
- The element code is a bijection `ℕ ↔ Lit = Bool × ℕ`
  (`litEl_elLit`, `elLit_litEl`): it is the usual numbering "`2x` for the
  literal `x`, `2x + 1` for `¬x`" read backwards.
- Every bitstring decodes to some instance (the decoder is a total
  function).
- The code is **not surjective**: the empty string is not a code (scratch),
  and of the 16 383 strings of length at most 13 exactly 3289 are codes
  (`#eval`). PROGRESS calls it "a bijective code of families"; it is an
  injective code with a left-inverse total decoder (H3).
- The code of `e` has length `e / 2 + 3`, and
  `|encodeHS F k| = k + 1 + Σ_S (1 + Σ_{e ∈ S} (e / 2 + 3))` (scratch
  `enc_len`). A plain unary code `true^e, false` has length `e + 1`. So the
  two lengths are within a factor of two up to an additive 3 per element
  (the plain code is shorter for `e ≤ 2`, equal for `e = 3, 4` and longer
  for `e ≥ 5`). The header
  phrase "within a factor two of unary" is right up to that additive
  constant.

**Is hardness smuggled in by the code?** No, for three reasons.

1. The decoder does no problem-specific computation. It relabels a literal
   token `(s, x)` as the number `2x + [s = false]`; everything else
   (budget, grouping into sets) is the plain reading of the string. The
   language is `HasHit` of the decoded family, and `HasHit` is the textbook
   predicate.
2. The correctness of the gadget, `hit_correct`, is a statement about
   families of lists of naturals and formulas; it does not mention any code.
   In the textbook reduction from SAT the elements are the literals and a
   clause *is* the set of its literals; that the clause part of the output is
   a copy of the input is that same fact, made visible by naming elements as
   literals. The reduction still has to add the pairs and the budget, and it
   does (`hsRed_spec`).
3. The problem would not become easy under plain unary element codes. Let
   `HittingSetU` be the same language with element `e` written `true^e,
   false` (with some separator convention). Converting this file's code to
   the plain one is a one-pass finite-state transducer (double each unary
   mark, add one mark when the parity bit is `false`). Converting back needs
   the parity of a run before its marks are written, so it is not a
   one-pass transducer, but it is an obvious linear-time two-pass
   computation. Both maps preserve the decoded instance, so the two
   languages are polynomial-time equivalent and both are NP-complete.

   **This equivalence is not formalized.** Neither `HittingSetU` nor either
   conversion exists in the repository. The header lists "elements in plain
   unary" under rejected alternatives and says the reduction would then need
   a doubling transducer; it does not say that the equivalence is unproved,
   and PROGRESS and GUIDE do not mention plain unary at all. Since the code
   was admittedly chosen for the convenience of the reduction, the documents
   should say this explicitly (H1).

Judgement: the code is a reasonable, honest unary-style code. A reader who
wants the theorem "Hitting Set with the plain unary code is NP-complete"
gets it only informally, by the argument above.

**Conventions for ill-formed strings** (kernel-checked values of `decodeHS`
in scratch):

| String | Decoded instance | Member? |
| --- | --- | --- |
| `[]` | `([], 0)` | yes |
| `111` (no `false`) | `([], 3)` | yes |
| `10` | `([], 1)` | yes |
| `000` | `([[], []], 0)` | no |
| `10 110` (element `0` complete, set not closed) | `([], 1)` | yes |
| `0 1100 1111` (set `{0}`, then an unfinished element) | `([[0]], 0)` | no |
| `0 1100 1` and `0 1100 10` (cut after the token bit or the parity bit) | `([[0]], 0)` | no |

So there are three behaviours: (i) no `false` at all: empty family, member;
(ii) everything after the last set-closing `false` is dropped, including
complete elements of an unclosed set; (iii) a consequence of (ii): a string
whose family part has no closed set is a member for every budget. The header
states (i) and (ii) precisely. PROGRESS states (i) and "an unfinished last
set is dropped", which covers (ii) tersely; acceptable (H5 suggests one more
clause).

**Hand-built instances** (all kernel-checked in scratch through `hitB_iff`):

| Family | Budget | Result |
| --- | --- | --- |
| `[]` | 0 | yes |
| `[[]]` | 0, 5 | no |
| `[[0]]` | 0 / 1 | no / yes |
| `[[0,1],[1,2]]` | 0 / 1 | no / yes |
| `[[0],[1]]` | 1 / 2 | no / yes |
| `[[0,1],[2,3],[4,5]]` | 2 / 3 | no / yes |
| triangle `[[0,1],[1,2],[0,2]]` | 1 / 2 | no / yes |
| `[[7,7,3],[3,100]]` (repetitions, large element) | 1 | yes |
| `[[7,7],[100]]` | 1 | no |

The triangle was also checked through the language
(`encodeHS … 1 ∉ HittingSet`, `encodeHS … 2 ∈ HittingSet`) and through
`hasCover_iff_hasHit` (`¬ VCov.HasCover 3 [(0,1),(1,2),(0,2)] 1`,
`VCov.HasCover 3 … 2`). Code strings checked by `decide`:
`encodeHS [] 0 = 0`, `encodeHS [[]] 2 = 1100`, `encodeHS [[0]] 1 = 10 110 0`,
`encodeHS [[1]] 0 = 0 100 0`, `encodeHS [[5,2]] 0 = 0 10110 1110 0`.

The scratch checker, for the record:

```lean
def hitB (F : List (List ℕ)) (k : ℕ) : Bool :=
  (F.flatten.dedup.sublists).any fun H =>
    decide (H.length ≤ k) && F.all fun S => S.any fun e => decide (e ∈ H)
theorem hitB_iff (F : List (List ℕ)) (k : ℕ) : hitB F k = true ↔ HasHit F k
```

(proved from `hasHit_iff_union`; the witness for `←` is
`F.flatten.dedup.filter (· ∈ H)`).

## A3. Is hardness genuine and correct?

### The construction

For a formula `f` with variables below `L`: the family is the pairs
`{2x, 2x + 1}` for `x < L` followed by, for each clause, the set of the
numbers `litEl l` of its literals; the budget is `L`.

### My re-derivation

*Satisfiable ⇒ hitting set.* For an assignment `σ` take
`H = {litEl (σ x, x) : x < L}`: at most `L` elements, one in each pair. A
clause has a true literal `l`, so `σ l.2 = l.1` and `litEl l ∈ H`, **provided
`l.2 < L`**. This is the only place where the bound on the variables is
used, and it is necessary (counterexample in A1).

*Hitting set ⇒ satisfiable.* Let `|H| ≤ L` hit everything. The `L` pairs are
pairwise disjoint and each contains an element of `H`, so `e ↦ e / 2` maps
`H` onto a superset of `{0, …, L − 1}`. Hence
`L ≤ |H / 2| ≤ |H| ≤ L`, so the halving map is injective on `H`. Two
consequences: `H` never contains both `2x` and `2x + 1`, and (not needed by
the proof, but answering the question in the task) `H` has no element
outside the pairs, because such an element would be an `(L + 1)`-st value of
the halving map or collide with one. So `H` is exactly one element per pair:
an assignment `σ x := (2x ∈ H)`. A clause set is hit by some `litEl l ∈ H`;
if `l` is positive, `2 l.2 ∈ H` and `σ` makes `l` true; if `l` is negative,
`2 l.2 + 1 ∈ H`, so `2 l.2 ∉ H` and `σ` makes `l` true. This direction does
not need the clause variables to be below `L`: a literal with a variable
`≥ L` cannot be in `H` at all. An empty clause gives an empty set, which
nothing hits, matching unsatisfiability. This is the argument of
`sat_of_hit` (which I read), and I find it correct.

### The machine-level reduction

`hsRed_spec`: `hsRed w = true^(2|w|), false, code of the pair clauses
x ∨ ¬x for x < 2|w|, w`. So `L = 2|w|` and the budget is `2|w|`.
`hsRed_decode` gives the decoded instance: pairs for `x < 2|w|`
(`hs_pairs_mem` identifies the sets of `hsPairs 0 |w|` with exactly these
pairs), then `clSets (decodeCnf w)`, and budget `2|w|`. `hsRed_mem` applies
`hit_correct` with `L = 2|w|`; the variable bound comes from
`CnfS.decode_var_lt : ∀ c ∈ decodeCnf w, ∀ l ∈ c, l.2 < w.length`, and
`|w| ≤ 2|w|`. The value `2|w|` rather than `|w|` (or the number of
variables) is only wasteful: unused variables get pairs and budget units
that cancel. For `w = []` the output is `[false]`, the empty family with
budget 0, a yes-instance, and the empty formula is satisfiable.

It is a genuine reduction: one fixed function, proved computable in
polynomial time on the repository's machines, with
`w ∈ CnfSat ↔ hsRed w ∈ HittingSet` for every bitstring. The output is the
gadget prefix followed by the input string unchanged, so the decoded formula
part is the same on both sides, including the dropping of an unfinished last
clause.

### Strict format

`hsRed w` is in the range of `encodeHS` exactly when `w` is itself a
canonical formula code (`encodeCnf (decodeCnf w) = w`): by `#eval`, 411 of
the 2047 strings of length at most 10 on both counts, and the two properties
agree on all 2047. For the other inputs the output carries the same trailing
junk as the input. Hardness of the strict language
`{encodeHS F k | HasHit F k}` therefore does not follow from `hsRed` alone
(one would first trim the input, or use hardness of CNF-SAT on canonical
codes). The file does not claim it. Informational.

### Numerical exploration (not proof)

With my own testers (a branch-and-bound hitting-set search with a
disjoint-packing bound, cross-validated against the exhaustive checker on
135 300 (family, budget) pairs over `{0, …, 4}` with 0 disagreements; a
brute-force satisfiability test; my own parser for instance codes):

| Test | Cases | Mismatches |
| --- | --- | --- |
| `HasHit (pairSets L ++ clSets f) L` vs satisfiable; 2 variables, all clauses, ≤ 3 clauses, `L ∈ {2, 3}`, both testers | 4369 formulas, 8738 combinations (3396 formulas satisfiable) | 0 |
| same; 3 variables, width ≤ 2, ≤ 3 clauses, `L ∈ {3, 4}` | 11 155 formulas, 22 310 combinations (9214 satisfiable) | 0 |
| same; 3 variables, width ≤ 3, ≤ 2 clauses, `L ∈ {3, 5}` | 1807 formulas, 3614 combinations | 0 |
| same; 2 variables, ≤ 4 clauses, `L = 2` | 69 905 formulas (47 201 satisfiable) | 0 |
| `decodeHS w` vs my parser, all `|w| ≤ 13` | 16 383 (3755 members) | 0 |
| `hsRed w` vs my own string specification, all `|w| ≤ 10` | 2047 | 0 |
| my parse of `hsRed w` vs (my pairs for `x < 2|w|`) ++ (sets of `decodeCnf w`), budget `2|w|` | 2047 | 0 |
| `hsRed w ∈ HittingSet` (my tester) vs `decodeCnf w` satisfiable | 2047 (690 yes, 1357 no) | 0 |

## A4. Membership in NP

`inNP_hittingSet` is `⟨hsV, C 2 * X, hv_V_computable, hv_correct⟩`,
unconditional. `hv_V_iff` characterises acceptance for **every** pair
`(x, c)`: every decoded set has an element `e` with `c[e] = true`, and the
number of `true` bits in the whole of `c` is at most the decoded budget.

- *Soundness.* The marked positions `{v < |c| : c[v]}` form a set of size
  `count true c ≤ k` that hits every set. All marks are counted, including
  those at positions that occur in no set or beyond any bound, so a
  certificate cannot gain anything from unused positions. The length bound
  is not used in this direction.
- *Completeness with the bound `2|x|`.* Given `H`, the certificate is the
  indicator of `H` on `{0, …, 2|x| − 1}`, of length exactly `2|x|`. Its mark
  count is at most `|H| ≤ k`. Every element of every decoded set is below
  `2|x|` (`decodeHS_lt`, from `decode_var_lt` on the family part and
  `litEl l ≤ 2 l.2 + 1`), so every hit is at a position inside the
  certificate. The bound is honest.

Exploration (`#eval`, not proof): `hsV (x, c)` against my own predicate for
all `|x| ≤ 7` and `|c| ≤ 8`: 130 305 pairs, 10 666 accepted, 0 mismatches;
on the codes of seven hand instances with all `|c| ≤ 7`: 1785 pairs, 0
mismatches and no acceptance of a no-instance; `x ∈ HittingSet` against
"some `c` with `|c| ≤ 2|x|` is accepted" for all `|x| ≤ 5`: 63 strings (35
members), 0 mismatches.

The verifier is the conjunction of two tests assembled from existing
machines. The file defines three new transition tables (`hsδ` for the
reduction, `hgδ` and `hbδ` for the verifier) that are run by the existing
generic transducer machine (`Universal.transducerComputable`). "No new
Turing machine was written" is true in that sense; see H6.

## A5. Corollaries and the two mathematical statements

- `threeSat_reducible_hittingSet`, `vertexCover_reducible_hittingSet`,
  `hittingSet_reducible_vertexCover` are the proof terms
  `npHard_hittingSet ThreeSat inNP_threeSat`,
  `npHard_hittingSet VertexCover inNP_vertexCover`,
  `npHard_vertexCover HittingSet inNP_hittingSet`. They are generic
  consequences of NP-hardness, not gadget reductions. The header, PROGRESS
  and the docstrings say so.
- `hasCover_iff_hasHit`: `VCov.HasCover n E k` (a set `C ⊆ {0..n−1}`,
  `|C| ≤ k`, containing an endpoint of every listed edge with both endpoints
  below `n`) holds iff the family of the lists `[u, v]` of the in-range
  edges has a hitting set of size at most `k`. This is the statement
  "Vertex Cover is Hitting Set with the edges as sets", with the
  repository's convention that out-of-range edges are ignored. A loop
  `(u, u)` becomes the one-element set `{u}`, consistently with
  `VCov.IsCover`. It is mathematics only, as the documents say; the map is
  not shown computable.
- `hasHit_iff_hasSetCover_dual`: `HasSetCover G n k` says that some set `I`
  of at most `k` positions of the list `G` covers `{0, …, n − 1}`; this is
  Set Cover with universe `{0, …, n − 1}` and the sets named by position.
  `dualFam F N` has `N` sets, the `e`-th being the positions of the sets of
  `F` that contain `e`. The theorem says, for `N` bounding the elements of
  `F`, that `F` has a hitting set of size `≤ k` iff the positions
  `{0, …, |F| − 1}` are covered by `≤ k` sets of the dual family. This is
  the standard duality and the hypothesis is necessary (elements `≥ N` have
  no dual set). Degenerate cases behave correctly (`F = []`: both sides
  true; `[] ∈ F`: both false). No language `SetCover` exists and nothing
  about its complexity is proved; header, PROGRESS and GUIDE say so.

## A6. Defects and document sentences (Part A)

No defect in the Lean statements. Document points, all low severity or
informational:

**H1 (low; the main point).** PROGRESS, on the code: "but a reader should
know that it was chosen so that the classical reduction from CNF-SAT …
copies the input formula verbatim after a prefix". This is candid about the
motive but stops short of the consequence a reader cares about. Add after
that sentence:

> The element code has length `e / 2 + 3`, within a factor of two (plus a
> constant) of plain unary. Polynomial-time equivalence with the language in
> which elements are written in plain unary is clear informally (a
> finite-state transducer converts in one direction and a two-pass linear
> computation in the other) but is not formalized; the theorem is about this
> code only.

GUIDE, notes column: replace "The code writes the family as a CNF code,
chosen so the reduction copies its input; Set Cover is not formalized." by

> The code writes the family as a CNF code (element `e` = literal with
> variable `e / 2`), chosen so the reduction copies its input; equivalence
> with a plain unary element code is not formalized; Set Cover is not
> formalized.

The header of the Lean file (rejected alternatives, "Elements in plain
unary …") should gain the same sentence.

**H2 (low).** PROGRESS: "(a pair `{2x, 2x+1}` per variable, a set per
clause, budget the number of variables)". The formalized reduction does not
use the number of variables of the formula: it writes a pair for every
`x < 2|w|` and the budget `2|w|`. Replacement:

> (a pair `{2x, 2x+1}` for every index `x < 2|w|`, where `w` is the input
> string, a set per clause, and budget `2|w|`; the textbook version uses the
> variables of the formula and their number)

**H3 (low).** PROGRESS: "This is a bijective code of families
(`HSet.decodeHS_encodeHS`, `HSet.encodeHS_injective`)". The code is
injective with a total left-inverse decoder; it is not onto the bitstrings
(the empty string is not a code). Replacement: "This is an injective code of
instances, inverted by the total decoder (…); the code of elements is a
bijection between naturals and literals (`HSet.litEl_elLit`,
`HSet.elLit_litEl`)".

**H4 (informational).** Header: "it is a bijective code of the natural
numbers and is within a factor two of unary". Precisely: the code of `e` has
`e / 2 + 3` bits against `e + 1`. Suggest "has length `e / 2 + 3`, within a
factor two of unary up to an additive constant".

**H5 (informational).** PROGRESS conventions sentence. Suggested addition
after "an unfinished last set is dropped": "(together with any complete
elements it contains, so a string whose family part closes no set is a
member for every budget)".

**H6 (informational).** PROGRESS: "No new Turing machine was written."
Suggested: "No new Turing machine was written: the file defines three
transition tables that are run by the existing generic transducer machine."

**H7 (informational).** Status line "not yet independently audited" can be
updated to refer to this report. Hardness for a strict code format and for
the plain unary code are not formalized (sections A2, A3).

LEAN_VERIFICATION and README contain no sentence stronger than proved for
this file (README: "in total unary encodings" is accurate).

# Part B. `CoNP.lean`

## B1. Exact statements and definitions

```lean
def complement : Language Bool → Language Bool := fun L => {x | x ∉ L}      -- Complement.lean
def InCoNP : Language Bool → Prop := fun L => InNP (complement L)            -- Closure.lean
def CoNPHard : Language Bool → Prop := fun L => ∀ A, InCoNP A → PolyTimeReducible A L
def CoNPComplete : Language Bool → Prop := fun L => InCoNP L ∧ CoNPHard L
def NPEqCoNP : Prop := ∀ L : Language Bool, InNP L ↔ InCoNP L

polyTimeReducible_complement_iff : ∀ A B, PolyTimeReducible A B ↔ PolyTimeReducible (complement A) (complement B)
npComplete_iff_coNPComplete_complement : ∀ L, NPComplete L ↔ CoNPComplete (complement L)
coNPComplete_complement_cnfSat : CoNPComplete (complement CnfSat)        -- likewise ThreeSat, CircuitSat
npEqCoNP_of_pEqNP : PEqNP → NPEqCoNP
pNeNP_of_not_npEqCoNP : ¬NPEqCoNP → PNeNP
npEqCoNP_iff_inNP_compl_cnfSat : NPEqCoNP ↔ InNP CnfSatᶜ
npEqCoNP_iff_inCoNP_of_npComplete : NPComplete L → (NPEqCoNP ↔ InCoNP L)
npEqCoNP_iff_np_subset_coNP : NPEqCoNP ↔ ∀ L, InNP L → InCoNP L
pEqNP_iff_coNPComplete_inP : CoNPComplete L → (PEqNP ↔ InP L)
exists_not_inNP_not_inCoNP : ∃ L, ¬InNP L ∧ ¬InCoNP L
```

Kernel-checked in scratch by `rfl`: `complement L = Lᶜ`,
`InCoNP L = InNP Lᶜ`, `NPEqCoNP = ∀ L, InNP L ↔ InNP Lᶜ`. The definitions
are the standard ones: coNP is the class of complements of NP languages;
coNP-hardness is with respect to the same many-one polynomial-time
reductions as NP-hardness; "NP = coNP" is equality of the two classes
(`npEqCoNP_iff_classes_eq` states it as an equality of sets of languages).
The file introduces no encoding and no machine. No name of the file clashes
with a theorem name elsewhere in the library (checked by search).

## B2. Direction and triviality

I read all 49 statements. The only statements connecting `PEqNP`/`PNeNP`
with `NPEqCoNP` are

- `npEqCoNP_of_pEqNP : PEqNP → NPEqCoNP`,
- `pNeNP_of_not_npEqCoNP : ¬NPEqCoNP → PNeNP` (its contrapositive),
- `pNeNP_of_not_inNP_compl_cnfSat : ¬InNP CnfSatᶜ → PNeNP` (the same, through
  `npEqCoNP_iff_inNP_compl_cnfSat`).

No theorem has `NPEqCoNP` (or an equivalent) as a hypothesis and `PEqNP` as
a conclusion; none proves `NPEqCoNP` or its negation.
`pEqNP_iff_coNPComplete_inP` is about `PEqNP` only (a coNP-complete language
is in P iff its NP-complete complement is, iff P = NP) and is the correct
standard fact; it does not relate the two questions. Every "iff" involving
`NPEqCoNP` is an equivalence between open statements. The docstrings and the
header repeat that the converse is not known and not claimed. Confirmed.

Statements that are true for trivial reasons (none is presented by the
documents as substantive, but a reader counting "49 theorems" should know):

| Theorem | Why trivial |
| --- | --- |
| `complement_eq_compl`, `mem_complement_iff`, `inCoNP_iff_inNP_compl` | `rfl` / `Iff.rfl` |
| `polyTimeReducible_compl_iff` | `polyTimeReducible_complement_iff` with `ᶜ` notation |
| `npEqCoNP_iff_inNP_compl_of_npComplete` | `npEqCoNP_iff_inCoNP_of_npComplete`, definitionally |
| `npEqCoNP_iff_classes_eq` | set extensionality |
| `coNPHard_iff_npHard_complement`, `coNPComplete_iff_npComplete_complement` | mirror images by `complement_complement` |
| `npEqCoNP_of_npComplete_inCoNP` | special case of `npEqCoNP_of_npHard_inCoNP` |
| `exists_coNPComplete`, the three `npEqCoNP_iff_inNP_compl_*` | instances |
| `inCoNP_empty`, `inCoNP_univ` | instances of `inCoNP_of_inP` |

No statement is vacuous: the hypotheses `NPComplete L` and `CoNPComplete L`
are satisfiable (`cnfSat_npComplete`, `exists_coNPComplete`).
`not_coNPHard_empty` and `not_coNPHard_univ` are the usual artefact of
many-one reductions. `exists_not_inNP_not_inCoNP` is a counting argument
(countably many languages in NP ∪ coNP); it gives no explicit or natural
language, and the header says "by counting".

The mathematical content of the file is: reductions commute with complement
(the same map), hence the hardness/completeness transfer; "one inclusion
suffices"; "an NP-hard language in coNP collapses NP and coNP" (uses
`inCoNP_of_reducible`); closure of coNP under union and intersection by De
Morgan; countability. All are one- to five-line proofs over earlier
theorems, as the documents say ("class-level reasoning only").

## B3. Overlap with earlier files

Named by the documents:

- `npEqCoNP_of_pEqNP` is literally `inNP_iff_inCoNP_of_pEqNP`
  (`Closure.lean`); kernel-checked `rfl` between the two constants.
- `pNeNP_of_not_npEqCoNP` follows from, and is slightly weaker in form than,
  `pNeNP_of_inNP_ne_inCoNP` (`Closure.lean`, per-language).

Others, not named:

- `polyTimeReducible_complement` (forward direction): the same construction
  is inlined in the proof of `inCoNP_of_reducible` (`Closure.lean`).
- `coNPComplete_reducible` mirrors the NP-complete version in
  `Closure.lean`.
- `inP_complement_iff` packages `inP_complement` (`Complement.lean`) with
  `complement_complement` (`Closure.lean`).
- `inCoNP_empty`, `inCoNP_univ` are `inCoNP_of_inP` applied to `inP_empty`,
  `inP_univ` (`ConstantMachine.lean`).
- `inNP_and_inCoNP_complement` is `inCoNP_complement_iff` rearranged.
- `countable_inCoNP`, `exists_not_inCoNP` are the images under complement of
  `countable_inNP`, `exists_not_inNP` (`NotAllInP.lean`).
- Outside the named files: `fc_P_ne_NP_of_NP_ne_coNP`
  (`FormalConjecturesBridge.lean`) is the same implication for the copied
  classes.

`inEXP_of_inCoNP` (`ExpTime.lean`) and `inPSPACE_of_inCoNP` (`PSpace.lean`)
are **not** restated in `CoNP.lean`; the header says so correctly.

## B4. Defects and document sentences (Part B)

No defect in the Lean statements.

**C1 (low).** PROGRESS: "the complements of `CnfSat`, `ThreeSat` and
`CircuitSat` (unsatisfiability) are coNP-complete". For `CnfSat` the
complement is exactly "the decoded formula is unsatisfiable" (the decoder is
total; `Iff.rfl` in scratch). For `ThreeSat` it is not: `ThreeSat` requires
every clause to have at most three literals, so its complement also contains
every satisfiable formula with a wider clause. Kernel-checked in scratch:
the code of `[[x0 ∨ x1 ∨ x2 ∨ x3]]` is in `CnfSat` and in
`complement ThreeSat`. For `CircuitSat` the complement contains every string
on which `CSat.evalCode` is constantly `false`, whatever that file's
convention for ill-formed strings makes of it. Replacement:

> the complements of `CnfSat` (CNF unsatisfiability), `ThreeSat` and
> `CircuitSat` are coNP-complete; the complement of `ThreeSat` also contains
> every formula with a clause of more than three literals;

The same imprecision is in the header of `CoNP.lean` ("the unsatisfiability
languages for the encodings of `CnfSat.lean` and `CircuitSat.lean`"); the
docstrings of the individual theorems are accurate ("The complement of
`ThreeSat`"). GUIDE and README say "unsatisfiability is coNP-complete",
which is accurate for `complement CnfSat`.

**C2 (low).** PROGRESS: "Two of the theorems restate facts already in
`Closure.lean` under the new name". Accurate but incomplete; suggested:

> Two of the theorems restate facts already in `Closure.lean` under the new
> name (`inNP_iff_inCoNP_of_pEqNP`, `pNeNP_of_inNP_ne_inCoNP`), and about a
> dozen more are definitional restatements, mirror images or instances of
> earlier facts (see the audit report); the new content is the transfer of
> reductions, hardness and completeness to complements, the equivalent
> forms of `NPEqCoNP`, and closure of coNP under union and intersection.

**C3 (informational).** PROGRESS: "sanity facts (… some language is in
neither NP nor coNP)". Suggest adding "by a counting argument; no explicit
language" as the header does.

**C4 (informational).** Status line "not independently audited" can be
updated to refer to this report.

The sentence "The converse is not known and not claimed" and "`NPEqCoNP` is
only a statement. Nothing here decides NP versus coNP or P versus NP" are
accurate. LEAN_VERIFICATION lists names only. README ("P = NP implies
NP = coNP … unsatisfiability is coNP-complete") is accurate.

# Both parts

## Hole search

Searched both files for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `#eval`, `partial`, `decreasing_by`,
`import all`, `instance`, `class`, `attribute`, `private`, `local`, and
attributes `@[…]`. The only hits are `@[expose] public section` (one per
file; the module-system directive used throughout the library) and the word
"instance" in prose. `HittingSet.lean` imports `PvsNpCertificates.DominatingSet`
(public) and `Mathlib.Tactic`; `CoNP.lean` imports `CnfSat` and `PSpace`
(public). Both are imported by the root `PvsNpCertificates.lean`.

## Recompilation and axiom lines

```
cd formalization && ./lakew env lean PvsNpCertificates/HittingSet.lean
cd formalization && ./lakew env lean PvsNpCertificates/CoNP.lean
```

Both exit with status 0 and no warning. The outputs are byte-identical to
[`replay-HittingSet.txt`](../../formalization/evidence/replay-HittingSet.txt)
(44 lines) and
[`replay-CoNP.txt`](../../formalization/evidence/replay-CoNP.txt) (49
lines).

- `HittingSet.lean`: 65 theorems, 44 with a `#print axioms` line. 36 lines
  list `[propext, Classical.choice, Quot.sound]`; 8 list
  `[propext, Quot.sound]` (`hsRed_spec`, `hsRed_decode`, `hsG_decode`,
  `decodeHS_lt`, `decodeHS_encodeHS`, `encodeHS_injective`, `litEl_elLit`,
  `elLit_litEl`). No other axiom. Every theorem named in PROGRESS,
  LEAN_VERIFICATION, GUIDE and the task list has a line
  (`hittingSet_npComplete`, `cnfSat_reducible_hittingSet`,
  `inNP_hittingSet`, `npHard_hittingSet`, `pEqNP_iff_inP_hittingSet`, the
  three corollaries, `hit_correct`, `hsRed_spec`, `hsRed_decode`,
  `hsRed_computable`, `hsRed_mem`, `hv_V_iff`, `hv_correct`, `decodeHS_lt`,
  `decodeHS_encodeHS`, `encodeHS_injective`, `encodeHS_mem_hittingSet`,
  `hasHit_iff_union`, `hasHit_iff_universe`, `hasCover_iff_hasHit`,
  `hasHit_iff_hasSetCover_dual`, and all sanity lemmas named in the header).
  The 21 theorems without a line are internal lemmas (`hit_of_sat`,
  `sat_of_hit`, `hs_pairs_mem`, `hs_abs_pair`, `hs_abs_sep`, `hs_run_bits`,
  `hs_run_inner`, `hs_run_outer`, `hs_K_replicate`, `hs_Tl_replicate`,
  `hs_decode_append`, `hg_toks`, `hg_grp`, `hg_pre`, `hv_V1_iff`, `hb_cert`,
  `hb_off`, `hb_run`, `hv_B_eq`, `hs_Tl_le`, `dualFam_getD`); all are used by
  theorems that have a line, so their axioms are covered.
- `CoNP.lean`: 49 theorems, 49 lines. 48 list
  `[propext, Classical.choice, Quot.sound]`; `mem_complement_iff` depends on
  no axioms. Every doc-named theorem has a line.

## Non-standard conventions and my judgement

| Convention | Judgement |
| --- | --- |
| Element `e` written as parity bit + `e / 2` in unary (a literal token of the formula code) | Honest relabelling; bijection ℕ ↔ literals; length within a factor two (plus 3) of plain unary. Chosen for the reduction's convenience, and the documents say that. Equivalence with plain unary is informal only and the documents should say so (H1). |
| Budget and elements in unary | Harmless for this problem; binary variants not formalized, and the header says so. |
| No universe; `H` any finite set of naturals | Equivalent to the textbook form (`hasHit_iff_union`, `hasHit_iff_universe`). |
| Sets are lists; repetitions and order allowed | Harmless; only membership matters. |
| Empty set allowed in a family (no-instance) | Standard. |
| Total decoder: no `false` ⇒ empty family, member; text after the last closed set dropped | Acceptable and unavoidable for a language over all bitstrings; documented. |
| Reduction uses indices `x < 2|w|` and budget `2|w|` | Correct; wasteful but polynomial. PROGRESS describes the textbook parameters instead (H2). |
| Reduction output carries the input's trailing junk | Correct under the lenient semantics. Hardness for a strict format is not claimed and not proved. |
| coNP defined through `complement`; coNP-hardness by many-one reductions | Standard. |
| "Unsatisfiability" for the complement of `ThreeSat` | Loose (C1): that complement also contains formulas with a wide clause. |

## Unresolved steps and next obligations

- Nothing in the theorems of either file is unresolved.
- Not formalized anywhere: Hitting Set with a plain unary (or binary)
  element code and its equivalence with `HittingSet`; hardness for a strict
  code format; the gadget reduction from Vertex Cover as a machine; Set
  Cover as a language.
- Optional: apply H1 to H7 and C1 to C4 (document wording). H1 is the one
  that matters for a reader judging the encoding.
- Optional: add `hitB` / `hitB_iff` (a decidable form of `HasHit`) to the
  file, so that instance checks can be done by `decide`.

## Scope and outcome of this review

One independent adversarial pass over the statements, definitions, the
code format, the reduction, the verifier, the class-level theorems, the
documents and the evidence, with scratch Lean files outside the repository
(kernel-checked lemmas and examples, and `#eval` exploration with
independently written testers). Outcome: the claims of both files hold as
stated; no high or medium defect; eleven low or informational points about
documents (H1 to H7, C1 to C4), with replacement text above. The Hitting Set
code is judged an honest encoding of the textbook problem, with the caveat
that its equivalence with a plain unary element code is an informal argument
and not a Lean theorem. This audit did not re-audit the dependencies
(`CnfSat.lean`, `Universal.lean`, `IndependentSet.lean`, `VertexCover.lean`,
`Closure.lean`, `Composition.lean`), which have their own reports, and did
not re-check tactic proofs, which is the kernel's job.
