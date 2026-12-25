# Independent audit of `SetCover.lean`

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:

- [`SetCover.lean`](../../formalization/PvsNpCertificates/SetCover.lean)
  (1876 lines, SHA-256 `8fed70de…69391c54c4a8445`), at commit `9cfcca7`,
  clean working tree;
- its description in `docs/PROGRESS.md` (section "Set Cover is NP-complete"),
  `docs/LEAN_VERIFICATION.md`, `docs/GUIDE.md`, `README.md`, and the header
  comment of the Lean file.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the languages `CnfSat`, `ThreeSat`, `HittingSet`, the predicate
`HSet.HasSetCover`, the duality `HSet.hasHit_iff_hasSetCover_dual` and the
formula code `CnfS.encodeCnf` / `CnfS.decodeCnf` were audited earlier (see
[Hitting Set and coNP](2026-12-24-hitting-set-conp-independent-audit.md) and
the reports it cites). I did not re-audit them; I confirmed that this file
uses those same constants.

## Plain-language summary

The file claims a Lean proof that Set Cover (given a family of sets, a
universe `{0, …, n − 1}` and a number `k`: do at most `k` of the sets
together contain every element of the universe?) is NP-complete for this
repository's definitions. The kernel accepted the file. What a human has to
judge is whether the language is the textbook problem under an honest way of
writing instances as bitstrings, and whether the reduction from Hitting Set
does real work.

Outcome: **the theorems are as claimed and I found no flaw in them. The
language is the textbook problem with an explicit universe, and the code is
honest**: an instance lists its sets one after another, each set lists its
elements, and an element `u` is `u` units after a fixed two-bit prefix. It is
not an element-side incidence list, so the problem is not Hitting Set
renamed. The reduction from Hitting Set really computes the transposed
(dual) family; I checked its output against my own computation on all 16 383
bitstrings of length at most 13, with no mismatch.

There is no defect of high or medium severity. The points a reader should
know, all about wording in the documents (section 8):

1. **The reduction never outputs a canonical code** (except when the input's
   family part is empty). Its output always ends with one extra set `{m}`
   whose element lies outside the universe and is written with the sign bit
   `false`, which `encodeSC` never produces. The reduction is correct because
   the decoder ignores that bit and the semantics ignores elements outside
   the universe. So the two "harmless" leniencies of the language are
   exactly the ones the hardness proof uses. Hardness for a strict format
   (only strings `encodeSC G n k`, or only sets inside the universe) is true
   by an easy informal clean-up but is **not formalized**. PROGRESS describes
   this output loosely ("can contain one element outside the universe") and
   does not mention the extra set or the sign bit (D1).
2. The sentence "Unlike the code of `HittingSet.lean`, it was not chosen to
   suit a reduction" is too strong (D2).
3. The list of conventions for ill-formed strings in PROGRESS omits the case
   of exactly one `false` (D3).

This is classical material. It says nothing about whether P = NP.

## Verification level

| Item | Level |
| --- | --- |
| The 94 theorems of `SetCover.lean` | kernel-checked (recompiled by me; output byte-identical to the stored evidence) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| A Boolean exhaustive checker `covB` with `covB G n k = true ↔ HSet.HasSetCover G n k` for all `G`, `n`, `k` | kernel-checked in scratch (axioms `propext`, `Classical.choice`, `Quot.sound`); not in the repository |
| 16 hand-built instance statements, 3 code strings, 11 decoder values and 3 membership statements on ill-formed strings (section 2) | kernel-checked in scratch (`decide +kernel`, through `covB_iff`) |
| `scRed [false,false]` equals a concrete string that is the code of no instance (`s0_not_code`) | kernel-checked in scratch (axioms `propext`, `Quot.sound`) |
| My re-derivation of the duality with junk (section 3) and of the verifier (section 4) | informal argument; the formal counterparts are `SCov.sp_hard`, `SCov.sp_cert` |
| `decodeSC (scRed w)` against my own dual family with junk, and `w ∈ HittingSet` against `scRed w ∈ SetCover` with my own deciders, all 16 383 bitstrings of length ≤ 13; `scForm x` against my own formula on the same strings; `scV` against my own acceptance predicate on 32 193 + 1143 pairs | numerical exploration by `#eval` with my own testers, not proof (the general statements are kernel-checked in the file) |
| Hardness for a strict code format, or for instances whose sets lie inside the universe | informal only; **not formalized anywhere** |
| The variant with the universe equal to the union of the family; binary encodings | not formalized; the documents say so |

I did not read tactic bodies line by line. I read all definitions, all
statements, the header, and the proofs of `sp_congr`, `sp_trFam_getD`,
`sp_eval`, `sp_mem_edges`, `sp_hard`, `scT_spec`, `scRed_decode`,
`scRed_mem`, `scForm_spec`, `scV_iff`, `scV_correct`, `decodeSC_encodeSC`,
`hasSetCover_iff_biUnion`, `hasSetCover_iff_subfamily` and the eight
headline proof terms.

Scratch files (outside the repository, session-local, not kept): `S1.lean`
(statements, `covB_iff`, instances, decoder values), `S2.lean` (reduction
exploration), `S3.lean` (verifier exploration), `S4.lean` (strict format).
The essential contents are reproduced below so that they can be rebuilt.

## 1. Exact statements

Printed by `#check` / `#print` in a scratch file importing the module:

```lean
def HSet.HasSetCover : List (List ℕ) → ℕ → ℕ → Prop := fun G n k =>
  ∃ I : Finset ℕ, I.card ≤ k ∧ (∀ i ∈ I, i < G.length) ∧ ∀ u < n, ∃ i ∈ I, u ∈ G.getD i []
def SCov.encodeSC : List (List ℕ) → ℕ → ℕ → List Bool := fun G n k =>
  List.replicate k true ++ false :: (List.replicate n true ++ false ::
    encodeCnf (List.map (List.map fun u => (true, u)) G))
def SCov.decodeSC : List Bool → List (List ℕ) × ℕ × ℕ := fun w =>
  (List.map (List.map Prod.snd) (decodeCnf (hsTl (hsTl w))), hsK (hsTl w), hsK w)
def SetCover : Language Bool := {w | HasSetCover (decodeSC w).1 (decodeSC w).2.1 (decodeSC w).2.2}

setCover_npComplete            : NPComplete SetCover
hittingSet_reducible_setCover  : PolyTimeReducible HittingSet SetCover
inNP_setCover                  : InNP SetCover
npHard_setCover                : NPHard SetCover
pEqNP_iff_inP_setCover         : PEqNP ↔ InP SetCover
cnfSat_reducible_setCover      : PolyTimeReducible CnfSat SetCover
threeSat_reducible_setCover    : PolyTimeReducible ThreeSat SetCover
setCover_reducible_hittingSet  : PolyTimeReducible SetCover HittingSet

SCov.scQ_spec : ∀ hs w, ∃ J, (∀ e ∈ J, 1 ≤ e.1 ∧ e.2 = (decodeCnf (qTl hs w)).length) ∧
  scQ hs w = ISet.encodeIS (List.replicate (hsK w) (0, 0) ++
    (incE (qVal hs) 0 (decodeCnf (qTl hs w)) ++ J)) (qN hs w) (decodeCnf (qTl hs w)).length
SCov.scT_spec : ∀ hs w, ∃ J, (∀ e ∈ J, e.2 = (decodeCnf (qTl hs w)).length) ∧
  scT hs w = List.replicate (hsK w) true ++ false ::
    (List.replicate (decodeCnf (qTl hs w)).length true ++ false ::
      encodeCnf (trCnf (List.replicate (hsK w) (0, 0) ++
        (incE (qVal hs) 0 (decodeCnf (qTl hs w)) ++ J)) (qN hs w) (decodeCnf (qTl hs w)).length))
SCov.scT_computable : ∀ hs, Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits (scT hs))
SCov.scRed_decode : ∀ w, ∃ J, (∀ e ∈ J, e.2 = (decodeCnf (hsTl w)).length) ∧
  decodeSC (scRed w) = (List.map (List.map Prod.snd)
    (trCnf (List.replicate (hsK w) (0, 0) ++ (incE (qVal true) 0 (decodeCnf (hsTl w)) ++ J))
      (2 * (hsTl w).length) (decodeCnf (hsTl w)).length), (decodeCnf (hsTl w)).length, hsK w)
SCov.scRed_mem : ∀ w, w ∈ HittingSet ↔ scRed w ∈ SetCover
SCov.scRed_computable : Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits scRed)
SCov.sp_hard : ∀ (C : Cnf) (k N : ℕ) (J : List (ℕ × ℕ)), (∀ e ∈ J, e.2 = C.length) →
  (∀ c ∈ C, ∀ l ∈ c, litEl l < N) →
  (HasHit (C.map (List.map litEl)) k ↔ HasSetCover (List.map (List.map Prod.snd)
    (trCnf (List.replicate k (0, 0) ++ (incE (qVal true) 0 C ++ J)) N C.length)) C.length k)
SCov.sp_cert : ∀ (C : Cnf) (n k L : ℕ) (J : List (ℕ × ℕ)), (∀ e ∈ J, e.2 = C.length) → C.length ≤ L →
  (HasSetCover (C.map (List.map Prod.snd)) n k ↔ ∃ c, c.length ≤ L ∧
    cnfEval (fun v => c.getD v false)
      (trCnf (List.replicate k (0, 0) ++ (incE (qVal false) 0 C ++ J)) n C.length) = true ∧
    List.count true c ≤ k)
SCov.scForm_spec : ∀ x, ∃ J, (∀ e ∈ J, e.2 = (decodeCnf (hsTl (hsTl x))).length) ∧
  scForm x = encodeCnf (trCnf (List.replicate (hsK x) (0, 0) ++
    (incE (qVal false) 0 (decodeCnf (hsTl (hsTl x))) ++ J)) (hsK (hsTl x))
    (decodeCnf (hsTl (hsTl x))).length)
SCov.scV_iff : ∀ x c, scV (x, c) = true ↔
  cnfEval (fun v => c.getD v false) (decodeCnf (scForm x)) = true ∧ List.count true c ≤ hsK x
SCov.scV_correct : ∀ x, x ∈ SetCover ↔ ∃ c, c.length ≤ x.length ∧ scV (x, c) = true
SCov.decodeSC_encodeSC : ∀ G n k, decodeSC (encodeSC G n k) = (G, n, k)
SCov.encodeSC_injective : encodeSC G n k = encodeSC G' n' k' → G = G' ∧ n = n' ∧ k = k'
SCov.encodeSC_mem_setCover : ∀ G n k, encodeSC G n k ∈ SetCover ↔ HasSetCover G n k
SCov.hasSetCover_iff_biUnion : ∀ G n k, HasSetCover G n k ↔
  ∃ I ⊆ Finset.range G.length, I.card ≤ k ∧ Finset.range n ⊆ I.biUnion fun i => (G.getD i []).toFinset
SCov.hasSetCover_iff_subfamily : ∀ G n k, HasSetCover G n k ↔
  ∃ T, (∀ S ∈ T, S ∈ G) ∧ T.length ≤ k ∧ ∀ u < n, ∃ S ∈ T, u ∈ S
```

Findings.

- The eight headline theorems have **no hypotheses**.
- `NPComplete`, `NPHard`, `PolyTimeReducible`, `InNP`, `InP`, `PEqNP` print
  as the definitions of `Composition.lean` and `Statement.lean`
  (`NPComplete B := InNP B ∧ NPHard B`; reductions computed by
  `TM2ComputableInPolyTime encodeBits encodeBits`; `InNP` with `encodePair`
  and `Computability.encodeBool`). `HittingSet` prints as
  `{w | HasHit (decodeHS w).1 (decodeHS w).2}`, the audited language. The
  file defines no constant with any of these names; its definitions are
  `encodeSC`, `decodeSC`, `SetCover` and machine parts in the namespace
  `SCov`. `SCov.scV_computable` has the type `InNP` asks for. No shadowing.
- `scRed` is one fixed function (`def scRed w := scT true w`, no choice);
  the same constant occurs in `scRed_computable`, `scRed_decode`,
  `scRed_mem`.
- `scV_iff` is not a combinatorial characterisation by itself: it refers to
  the formula `scForm x`. The combinatorial meaning needs `scForm_spec`
  (with the junk list `J` existentially quantified) and `sp_cert`. No
  document claims otherwise.
- The hypotheses of `sp_hard` and `sp_cert` are the ones stated in the
  header; `scT_spec` supplies them for every bitstring.

## 2. Is this really Set Cover, and is the code honest?

**The predicate.** `HasSetCover G n k`: a finite set `I` of at most `k`
positions of the list `G`, all below `|G|`, such that every `u < n` lies in
the set at some position of `I`. Compared with the textbook problem
(Garey–Johnson: a collection `C` of subsets of a finite set `S` and `k`; is
there a subcollection of at most `k` sets with union `S`?):

- *Explicit universe* `{0, …, n − 1}`: the textbook form. Karp's original
  form (universe = union of the family) is not formalized; header, PROGRESS
  and GUIDE say so.
- *Positions versus sub-family.* `hasSetCover_iff_subfamily` gives the
  textbook wording: some list `T` of members of `G` of length at most `k`
  covers the universe. `T` may repeat a set, which does not help; a family
  with repeated sets behaves as the family without them
  (`hasSetCover_append_dup`, and my instance `[[0],[0],[1]]`, `n = 2`: yes
  for `k = 2`, no for `k = 1`). `hasSetCover_iff_biUnion` is the same with
  finite sets. Both are stated without hypotheses and are the right
  statements.
- *Elements `≥ n` inside sets.* A textbook instance has `S_i ⊆ U`. Here such
  elements are allowed and ignored (`hasSetCover_congr_sets`): the instance
  behaves as the one with every set intersected with the universe. This is
  harmless as semantics, **but the reduction relies on it** (section 3).
- "At most `k`", lists with order and repetition inside a set: harmless.

**The code.** `true^k`, `false`, `true^n`, `false`, then for each set the
codes of its elements followed by `false`; the element `u` is `true`,
`true`, `true^u`, `false`.

- It lists **the sets with their elements**. It is not a list, per element,
  of the sets containing it, so the language is not Hitting Set under
  another name; converting between the two is the transposition that the
  reduction computes.
- `decodeSC (encodeSC G n k) = (G, n, k)` for **all** `G`, `n`, `k`; hence
  the code is injective and `encodeSC G n k ∈ SetCover ↔ HasSetCover G n k`.
- The element `u` takes `u + 3` bits against `u + 1` for a bare unary
  number. The two extra bits are the token bit of the formula code and its
  sign bit. So "plain unary" in PROGRESS and GUIDE is right up to this
  fixed prefix. Length of a code:
  `k + n + 2 + Σ_S (1 + Σ_{u ∈ S} (u + 3))`.
- The decoder ignores the sign bit (`decodeSC_sign`: the string with the
  element written `true, false, false` decodes like the code of
  `([[0]], 1, 1)`). This makes the *decoder* non-injective (several strings
  for one instance); the *encoder* is injective. As semantics this is
  harmless: both strings denote the same instance. It matters only for the
  strict-format question (section 3).
- Every bitstring decodes to an instance (total decoder). The code is not
  surjective (the empty string is not a code).

Judgement: an honest set-side unary code of the textbook explicit-universe
problem. No problem-specific computation hides in the decoder.

**Ill-formed strings** (values of `decodeSC`, kernel-checked in scratch;
`0`/`1` for `false`/`true`):

| String | Decoded (family, `n`, `k`) | Member? |
| --- | --- | --- |
| empty | `([], 0, 0)` | yes |
| `111` (no `false`) | `([], 0, 3)` | yes |
| `10` (one `false`, nothing after) | `([], 0, 1)` | yes |
| `1011` (one `false`) | `([], 2, 1)` | no |
| `011` | `([], 2, 0)` | no |
| `10 10 110` (set `{0}` not closed) | `([], 1, 1)` | no |
| `10 10 110 0` followed by `111` or `1` | `([[0]], 1, 1)` | yes |
| `10 10 110 0` followed by `0` | `([[0], []], 1, 1)` | yes |
| `0000` | `([[], []], 0, 0)` | yes |
| `10 10 100 0` (sign bit `false`) | `([[0]], 1, 1)` | yes |

So: no `false` ⇒ `n = 0`, member; exactly one `false` ⇒ empty family and
`n` = the number of `true` after it, member exactly when `n = 0`; after the
second `false`, everything after the last set-closing `false` is dropped,
including complete elements of an unclosed set. My own parser agrees with
`decodeSC` on all 16 383 strings of length at most 13 (`#eval`). The header
states all of this precisely. PROGRESS omits the one-`false` case (D3).

**Hand-built instances** (all kernel-checked in scratch through `covB_iff`):

| Family | `n` | Budget | Result |
| --- | --- | --- | --- |
| `[[5],[7,7]]` | 0 | 0 | yes |
| `[]` | 1 | 5 | no |
| `[[0]]` | 1 | 0 / 1 | no / yes |
| `[[0,1],[1,2],[2]]` | 3 | 1 / 2 | no / yes |
| `[[0],[1]]` | 2 | 1 / 2 | no / yes |
| `[[0,1,2]]` | 3 | 1 | yes |
| `[[0],[0],[1]]` | 2 | 1 / 2 | no / yes |
| `[[0],[2,3,9]]` (second set only has elements `≥ n`) | 2 | 2 | no |
| `[[0],[2,3,9],[1]]` | 2 | 2 | yes |
| `[[1,0,0,7]]` (order, repetition, large element) | 2 | 1 | yes |

Two were also checked through the language
(`encodeSC [[0,1],[1,2],[2]] 3 1 ∉ SetCover`,
`encodeSC [[0],[0],[1]] 2 2 ∈ SetCover`). Code strings checked:
`encodeSC [] 0 0 = 00`, `encodeSC [[0]] 1 1 = 10 10 110 0`,
`encodeSC [[2,0],[]] 3 0 = 0 1110 11110 110 0 0`.

The scratch checker:

```lean
def covB (G : List (List ℕ)) (n k : ℕ) : Bool :=
  (List.range G.length).sublists.any fun I =>
    decide (I.length ≤ k) && (List.range n).all fun u => I.any fun i => decide (u ∈ G.getD i [])
theorem covB_iff (G : List (List ℕ)) (n k : ℕ) : covB G n k = true ↔ HasSetCover G n k
```

(`→` with `I.toFinset`; `←` with `(List.range G.length).filter (· ∈ I)`.)

## 3. Is hardness genuine and correct?

### What the reduction outputs

For an input `w`, let `k` be its leading run of `true`, `v` the part after
the first `false`, `F = (F_0, …, F_{m−1})` the complete sets of `v` in the
element code of `HittingSet.lean`, and `N = 2|v|`. By `scRed_decode`, the
output decodes to budget `k`, universe `{0, …, m − 1}`, and the family

- for each `e < N`: the set `D_e` of the indices `j < m` with `e ∈ F_j`,
  plus possibly the element `m` (when `e` occurs in an unfinished last set
  of `v`; these are the junk edges `J`);
- if `N ≥ 1`: one more set `{m}` at position `N`.

I computed this family independently (my own parser of the Hitting Set code,
with the unclosed set's complete elements and a cut-off element as junk)
and compared it with `decodeSC (scRed w)` and with my own parse of the
output string, as lists with order and multiplicity:

| Test (`#eval`, all 16 383 bitstrings of length ≤ 13) | Mismatches |
| --- | --- |
| my Hitting Set parser vs `decodeHS`; my Set Cover parser vs `decodeSC` | 0 / 0 |
| `decodeSC (scRed w)` vs my dual family with junk | 0 |
| my own parse of the string `scRed w` vs the same | 0 |
| `w ∈ HittingSet` (my subset search on my parse) vs `scRed w ∈ SetCover` (my subset search over the useful sets) | 0 (3755 members, 12 628 non-members) |
| my Set Cover decider vs `covB` on `decodeSC w`, length ≤ 12 | 0 (4334 of 8191 members) |

The sample is not degenerate: 11 430 inputs have junk (and then the element
`m` occurs in a regular set), 11 094 have an empty set, 2483 have the empty
family, 8192 have budget 0. One printed example: budget 1, sets
`{0, 3}, {0}`, then the cut-off bits `111` (an unfinished element 2) gives
`([[0,1], [], [2], [0], [], …, [], [2]], 2, 1)` with 31 sets: `D_0 = {0,1}`,
`D_2 = {m}` (junk), `D_3 = {0}`, and the last set `{m}`, `m = 2`.

### My re-derivation

Let all elements of `F` be below `N` (true for `N = 2|v|` by
`decodeHS_lt`).

*Hitting set ⇒ cover.* Let `|H| ≤ k` hit every `F_j`. Elements of `H` that
are `≥ N` lie in no set and can be dropped. Choose the positions `e ∈ H`.
For `j < m` some `e ∈ H ∩ F_j` exists, so `j ∈ D_e`. At most `k` positions.

*Cover ⇒ hitting set.* Let `I` be at most `k` positions covering
`{0, …, m − 1}`. The set at position `N` is `{m}` and `m` is not in the
universe, so it covers nothing; the junk element `m` inside some `D_e` is
likewise not in the universe. Hence for every `j < m` there is `e ∈ I`,
`e < N`, with `j ∈ D_e` through a genuine incidence, i.e. `e ∈ F_j`. So
`H = I \ {N}` hits `F`.

*Why the junk is harmless.* The universe is exactly `{0, …, m − 1}`; every
piece of junk is the single value `m`. This is the content of the hypothesis
`∀ e ∈ J, e.2 = C.length` in `sp_hard` and of the third case of
`sp_trFam_getD`.

*Degenerate cases.* `F_j = []`: `j` lies in no `D_e` and `j ≠ m`, so no
cover exists for any budget; Hitting Set is a no-instance too. `m = 0`:
empty universe, yes; the empty family is a yes-instance of Hitting Set.
`k = 0`: a cover exists iff `m = 0`; a hitting set exists iff `F = []`.
`N = 0` forces `v = []` and `m = 0`. The number of sets `N + 1` plays no
role. This matches `sp_hard` (which I read) and I find it correct.

It is a genuine reduction: one fixed function, proved computable in
polynomial time (`scRed_computable`), with
`w ∈ HittingSet ↔ scRed w ∈ SetCover` for every bitstring, and it is not a
copy of its input: it regroups the incidences by element.

### The output is not a canonical code (main observation)

The last set `{m}` is written by the writer as the clause `¬m`, i.e. with
the sign bit `false`. `encodeSC` writes only the sign bit `true`. Therefore:

- By `#eval`, `encodeSC (decodeSC (scRed w)) ≠ scRed w` for 16 356 of the
  16 383 inputs of length at most 13. The 27 exceptions are exactly the
  inputs with an empty family part (`N = 0`).
- Kernel-checked in scratch: `scRed [false, false] = 0 10 0 0 1010 0`, which
  decodes to `([[], [], [1]], 1, 0)`, and
  `¬ ∃ G n k, encodeSC G n k = scRed [false, false]`.
- Independently of the sign bit, whenever `N ≥ 1` the output contains the
  set `{m}`, which is not a subset of the universe.

So the hardness proof uses both leniencies of the language (ignored sign
bit; elements outside the universe). Neither is a flaw: the language is
defined on all bitstrings and the theorem is about that language. But
NP-hardness of the strict language `{encodeSC G n k | HasSetCover G n k}`,
or of the textbook promise "every set is inside the universe", does not
follow from `scRed` alone. Informally it is immediate (drop the last set and
every element equal to `m`, write sign bits `true`; a polynomial-time
clean-up that preserves the answer), but this is **not formalized**, and the
header's "No strict format is treated" does not tell the reader that the
reduction's own output is outside the strict format. See D1.

The extra clause exists because the same function serves the verifier
(section 4), where `¬m` is needed. For hardness it is pure junk.

## 4. Membership in NP

`inNP_setCover` is `⟨scV, X, scV_computable, scV_correct⟩`, unconditional,
with certificate bound `|c| ≤ |x|`.

For `x` decoding to `(G, n, k)` with `m = |G|`, `scForm x` is (by
`scForm_spec`) the code of: for each `u < n` the clause of the positive
literals `j` for the sets `G_j ∋ u` (plus the literal `m` for junk
incidences of an unclosed last set), and, if `n ≠ 0`, the clause `¬m`. A
certificate `c` is read as the assignment `v ↦ c[v]` (`false` beyond its
length). `scV` accepts iff the formula holds and `count true c ≤ k`.

- *Soundness.* If `n = 0` the instance is a yes-instance and nothing is to
  show. Otherwise `c[m] = false`, so every clause `u` is satisfied by a
  marked `j < m` with `u ∈ G_j`; the marked positions below `m` are at most
  `count true c ≤ k` and form a cover.
- *What `¬m` does.* Without it, a string with an unclosed last set could be
  accepted by marking position `m`, although the decoder drops that set.
  Example (scratch): `x = 10 10 110` decodes to `([], 1, 1)`, a
  no-instance; its formula is `[[m]], [¬m]` with `m = 0`; no certificate of
  length ≤ 4 is accepted, whereas `c = 1` would satisfy the first clause
  alone.
- *Marks at positions above `m`* occur in no clause and only consume
  budget (all marks are counted). They cannot cheat.
- *Completeness and the bound.* The indicator of the cover on
  `{0, …, m − 1}` has length `m ≤ |x|` (`sp_decode_length_le`), leaves
  position `m` unmarked, and has at most `k` marks. The bound is honest.

Exploration (`#eval`, not proof), with my own formula and acceptance
predicate (`count true c ≤ k` and (`n = 0` or (`c[m] = false` and every
`u < n` lies in a marked set below `m`))):

| Test | Cases | Mismatches |
| --- | --- | --- |
| `scForm x` vs my expected formula (as strings and decoded), all `|x| ≤ 13` | 16 383 (5534 with junk and `n ≠ 0`) | 0 |
| `scV (x, c)` vs my predicate, all `|x| ≤ 8`, `|c| ≤ 5` | 32 193 (5705 accepted) | 0 |
| `scV` vs my predicate on the codes of 9 hand instances, all `|c| ≤ 6` | 1143 | 0; no no-instance accepted |
| `x ∈ SetCover` vs "some `c`, `|c| ≤ |x|`, accepted", all `|x| ≤ 6` | 127 (70 members) | 0 |

## 5. The corollaries

`cnfSat_reducible_setCover`, `threeSat_reducible_setCover`,
`setCover_reducible_hittingSet` print as the proof terms
`npHard_setCover CnfSat inNP_cnfSat`, `npHard_setCover ThreeSat inNP_threeSat`,
`npHard_hittingSet SetCover inNP_setCover`. They are generic consequences of
NP-hardness. The header and PROGRESS say so (PROGRESS names two of the
three). `npHard_setCover` is
`npHard_of_reducible npHard_hittingSet hittingSet_reducible_setCover`.

## 6. Hole search

Searched the file for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
`implemented_by`, `extern`, `opaque`, `set_option`, `macro`, `notation`,
`syntax`, `elab`, `#eval`, `partial`, `decreasing_by`, `termination_by`,
`import all`, `noncomputable`, `class`, `instance`, `attribute`, `private`,
`local`, `abbrev`, `deriving` and attributes `@[…]`. Hits:

- `@[expose] public section` (the module-system directive used throughout
  the library);
- two inductive types of transducer states, `PQ` and `SQ`, each with
  `deriving DecidableEq` and a `Fintype` instance (`pq_fintype`,
  `sq_fintype`) given by an explicit list; needed by the generic transducer
  machine; they concern only these new types;
- one `abbrev` (`swR`, an abbreviation for a transducer run);
- one `decide +kernel` (`decodeSC_sign`, kernel evaluation; "does not depend
  on any axioms").

Nothing else. Imports: `PvsNpCertificates.HittingSet` (public) and
`Mathlib.Tactic`. The file is imported by the root `PvsNpCertificates.lean`.

## 7. Recompilation and axiom lines

```
cd formalization && ./lakew env lean PvsNpCertificates/SetCover.lean
```

Exit status 0, no warning, about 12 s. The output is byte-identical to
[`replay-SetCover.txt`](../../formalization/evidence/replay-SetCover.txt)
(94 lines). The file has 94 theorems and 94 `#print axioms` lines, one for
every theorem (compared by name). 61 lines list
`[propext, Classical.choice, Quot.sound]`, 9 list `[propext, Quot.sound]`
(among them `decodeSC_encodeSC`, `encodeSC_injective`), 14 list `[propext]`,
10 depend on no axioms. No other axiom. Every theorem named in PROGRESS,
LEAN_VERIFICATION, GUIDE, the header and the task list has a line.

## 8. Defects and document sentences

No defect in the Lean statements. Document points:

**D1 (low; the main point).** PROGRESS: "The reduction's output has one set
for every index below twice the length of its input's family part, most of
them empty, and can contain one element outside the universe." Incomplete
and understated: there is one more set; the outside element is present
whenever the family part is non-empty, not only possibly; and the output is
not a canonical code. Replacement:

> The reduction's output has one set for every index below twice the length
> of its input's family part (most of them empty) and, when that part is
> non-empty, one extra last set `{m}`, where `m` is the size of the universe;
> the value `m` can also occur in other sets when the input ends with an
> unfinished set. This junk lies outside the universe and is written with
> the sign bit that the decoder ignores, so the output is in general not a
> string of the form `encodeSC G n k`. The reduction is correct for the
> language as defined; NP-hardness for a strict format, or for instances
> whose sets lie inside the universe, needs a further clean-up step that is
> not formalized.

The header of the Lean file ("What is not proved", item "No strict format is
treated") should gain the sentence: "The output of `scRed` is itself outside
the strict format whenever the family part of the input is non-empty (its
last set is written with the sign bit `false` and contains an element
outside the universe)."

**D2 (low).** PROGRESS: "Unlike the code of `HittingSet.lean`, it was not
chosen to suit a reduction." Too strong. What is true: the code is the
natural set-by-set listing and the reduction is not a copy of its input.
But the file's own "Rejected alternatives" record that the explicit
universe was preferred to the union of the family because of the reduction
(empty sets; "the budget precedes the family in the code"); the family is
stored in the formula container of `CnfSat.lean` so that existing machines
can be reused, which is where the ignored sign bit comes from; the budget
comes first so that the budget test of `HittingSet.lean` is reused; and the
reduction's output exploits the ignored sign bit and the tolerance of
elements outside the universe (D1). Replacement:

> Unlike the code of `HittingSet.lean`, it does not make the reduction a
> copy of its input: sets are listed with their elements, and the reduction
> has to transpose the incidence relation. Some conventions were still
> chosen for the convenience of the proof: the explicit universe, the
> budget in front, the reuse of the formula code (hence a two-bit prefix
> per element whose second bit is ignored), and the tolerance of elements
> outside the universe, which the reduction's output uses.

**D3 (low).** PROGRESS, conventions: "a string with no `false` decodes to
`n = 0` and is a member (the empty string included); an unfinished last set
is dropped." Add the missing case:

> a string with exactly one `false` has the empty family and is a member
> exactly when nothing follows that `false`; an unfinished last set is
> dropped together with its complete elements, as is anything else after
> the last closed set.

**D4 (informational).** PROGRESS: "elements are written in plain unary";
GUIDE: "elements in plain unary". Precisely, the element `u` is `true`,
`true`, `true^u`, `false` (`u + 3` bits). Suggest in PROGRESS: "written in
unary after a fixed two-bit prefix (`u + 3` bits for the element `u`)".

**D5 (informational).** PROGRESS: "No new Turing machine was written."
Suggested: "No new Turing machine was written: the file defines three
transition tables (`SCov.qδ`, `SCov.sδ`, `SCov.tlδ`) that are run by the
existing generic transducer machine, and reuses the counter machine of
`CnfSat.lean` and the round of `Clique.lean`."

**D6 (informational).** PROGRESS: "(for every element, the list of the sets
that contain it), using one repetition round of `Clique.lean` between a
reader and a writer transducer". Accurate; it omits the first stage (a
transducer and the counter machine that write the incidence list,
`SCov.scQ_spec`). Optional addition: "after a first transducer and the
counter machine of `CnfSat.lean` have written the incidence list".

**D7 (informational, outside this file).** The header of `HittingSet.lean`
still says "SET COVER is not formalized as a language" (lines 31–33) and
"No language `SetCover` is defined, no code format for it is fixed, and
neither its NP-hardness nor its membership in NP is proved: … a grouping
stage … that has not been written" (lines 168–172). True of that file, now
false of the repository. Suggest: "Set Cover is treated in `SetCover.lean`,
which uses this duality."

**D8 (informational).** Status line "not yet independently audited" can be
updated to refer to this report.

Sentences checked and found accurate: "some choice of at most `k` sets of
the family `G`, given by their positions, covers every number below `n`";
"The universe is explicit; the variant in which the universe is the union
of the family is not formalized"; "The same transposition, applied to a Set
Cover code, yields the formula evaluated by the NP verifier"; "are
corollaries of NP-completeness, not gadget reductions"; "the decoder ignores
the sign bit of the underlying literal code; elements at or above `n` may
occur in sets and are irrelevant". LEAN_VERIFICATION lists names only, all
of which exist. GUIDE's row is accurate ("machine-computed duality with
Hitting Set"; "Explicit universe; … the union-of-family variant is not
formalized"). README ("Hitting Set and Set Cover are NP-complete, in total
unary encodings"; "binary encodings" under not proved) is accurate. The
header of `SetCover.lean` is precise about the conventions, the junk and the
hypotheses of the helper theorems; its only omission is the one in D1.

## Non-standard conventions and my judgement

| Convention | Judgement |
| --- | --- |
| Explicit universe `{0, …, n − 1}`, `n` in unary | Textbook form. The union-of-family form is not formalized; documented. |
| Chosen sets given by positions | Equivalent to a sub-family of at most `k` sets (`hasSetCover_iff_subfamily`). |
| Repeated sets, repeated elements, order | Harmless (`hasSetCover_append_dup`, `hasSetCover_congr_sets`). |
| Sets may contain elements `≥ n`, which are ignored | Harmless as semantics; **used by the reduction's output** (set `{m}`). Hardness under "sets ⊆ universe" is informal only (D1). |
| Element `u` = two-bit prefix + `u` units; family stored as a formula code | Honest set-side unary code; `u + 3` bits. Chosen for machine reuse (D2, D4). |
| Sign bit ignored by the decoder | Non-injectivity of the decoder only; encoder injective with left inverse. **Used by the reduction's output**, which is therefore not a canonical code (D1). |
| Budget and universe size in unary | Harmless for this problem; binary variants not formalized; documented. |
| Total decoder: no `false` ⇒ member; one `false` ⇒ empty family; text after the last closed set dropped | Acceptable for a language over all bitstrings; header precise, PROGRESS incomplete (D3). |
| Reduction uses `N = 2·|family part|` dual sets | Correct bound on elements; wasteful but polynomial; documented. |
| Verifier formula has the extra clause `¬m` | Necessary: it stops a certificate from using incidences of a dropped unfinished set. |
| Corollary reductions are generic | Documented as such. |

## Unresolved steps and next obligations

- Nothing in the theorems of the file is unresolved.
- Not formalized anywhere: NP-hardness of Set Cover for a strict code
  format or with all sets inside the universe (a clean-up of the output of
  `scRed`); the union-of-family variant; binary encodings; the transposition
  from Set Cover to Hitting Set as a map between the two code formats; the
  textbook reductions from Vertex Cover or 3-SAT as machines.
- Optional: apply D1 to D8 (document wording). D1 is the one that matters
  for a reader judging the encoding.
- Optional: a writer variant for hardness that omits the last clause (the
  clause is needed only by the verifier) and a statement that the output of
  the reduction is then `encodeSC` of an instance when the input is a
  canonical Hitting Set code; this would give hardness on canonical codes
  up to the elements outside the universe.
- Optional: add `covB` / `covB_iff` to the file so that instance checks can
  be done by `decide`.

## Scope and outcome of this review

One independent adversarial pass over the statements, definitions, the code
format, the reduction, the verifier, the documents and the evidence, with
scratch Lean files outside the repository (kernel-checked lemmas and
examples, and `#eval` exploration with independently written parsers and
deciders). Outcome: the claims of the file hold as stated; no high or medium
defect; eight low or informational points about documents (D1 to D8), with
replacement text above. Set Cover as formalized is judged the genuine
textbook problem under an honest code, with the caveat that the reduction's
output is not a canonical code and contains a set outside the universe, so
hardness for a strict format is an informal consequence and not a Lean
theorem. This audit did not re-audit the dependencies (`HittingSet.lean`,
`CnfSat.lean`, `Clique.lean`, `Universal.lean`, `Composition.lean`), which
have their own reports, and did not re-check tactic proofs, which is the
kernel's job.
