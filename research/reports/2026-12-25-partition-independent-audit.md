# Independent audit of `Partition.lean`

Date: 2026-12-25. Reviewer: independent adversarial agent. Scope:

- [`Partition.lean`](../../formalization/PvsNpCertificates/Partition.lean)
  (2654 lines, 177 theorems, SHA-256 `c36c465f…339a4b3367`), committed in
  `cfd8ddd`;
- its description in `docs/PROGRESS.md` (section "Partition with binary
  numbers is NP-complete"), the `Partition` row of `docs/GUIDE.md`, its entry
  in `docs/LEAN_VERIFICATION.md`, `README.md`, and the header comment of the
  Lean file. These texts were drafted by the proof agent and had not been
  reviewed;
- statements elsewhere in `docs/PROGRESS.md`, `docs/GUIDE.md`,
  `docs/RESEARCH_DIRECTION.md` and `README.md` that the new file makes out
  of date.

While this review was under way three further commits were made (two audit
reports and `ExactThreeSat.lean`, head `c145ed8`). The audited file and its
evidence did not change; I repeated the recompilation at that head and
checked the proposed document changes against the documents as they stand
there. I did not audit the other new material.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the language `ThreeSat` with the formula code
`CnfS.encodeCnf` / `CnfS.decodeCnf`, the row code and the verifier tables of
`SubsetSum.lean`, the reduction `SSum.ssRed`, `SSum.red_correct`, the
normaliser `SSt.normF` and the automaton `SSt.canonDec` were audited earlier
([Subset Sum](2026-12-24-subset-sum-independent-audit.md),
[its strict format](2026-12-25-subset-sum-strict-independent-audit.md)). I
did not re-audit them; I confirmed that this file uses those same constants.

## Plain-language summary

Partition asks: given a list of natural numbers, can the positions of the
list be split into two groups with the same sum? The file claims a Lean proof
that this problem is NP-complete when the numbers are written in binary, and
that it stays NP-complete when only properly written inputs count as
members. The kernel accepted the file. What a human has to judge is whether
the language is the textbook problem, whether the reduction from 3-SAT does
real work, whether the NP verifier (which has to check two sums at once) can
be fooled, whether "strict" means what the prose says, and whether the
documents say more than the theorems.

Outcome: **the theorems are as claimed and I found no flaw in them. No defect
of high or medium severity.**

- **The semantics is the textbook one.** `Part.HasPart xs` asks for a
  sub-list with half the total. My own decider, which sends every position
  to one of two sides and compares the two sums, is proved equal to it for
  every list (kernel-checked in scratch). Numbers may be zero, equal numbers
  at two positions are two numbers, either side may be empty, the empty list
  is a yes-instance and an odd total is a no-instance.
- **The code is binary** and is the code of `SubsetSum.lean` without a target
  row: the number `2^20` takes 24 symbols.
- **The reduction is genuine and is computed as specified.** It writes the
  numbers that `SubsetSum.lean` writes for a formula and one more number
  `N = 2T − S`. `Part.ptRed w` equals my own independent implementation on
  all 32 767 bitstrings of length at most 14, on 500 pseudo-random longer
  ones and on 2979 hand-built and generated formulas, and my own Partition
  decider on the decoded output agrees with my own 3-SAT decider in every
  case.
- **The verifier is sound, and this does not rest on my reading of it.**
  `Part.pOK_sound` holds for every token list and every list of cells with no
  side condition, and `Part.ptV_iff` identifies the machine's function with
  that predicate for every pair of bitstrings. I also failed to break it: no
  certificate was accepted for a no-instance in 4 452 512 exhaustively
  enumerated pairs, 709 888 mutated near-honest certificates and 26 named
  attacks, and the verifier agreed with my own acceptance predicate on every
  one of 6 207 418 pairs.
- **The strict format is exactly "canonical code".** `PartitionCanon` is by
  definition the set of strings `Part.encodeP xs`; my own recogniser agrees
  with the file's decision function on all 524 287 bitstrings of length at
  most 18. The empty string is canonical here (it is the code of the empty
  list) although the reused normaliser sends it to `false, false`, the code
  of `[0]`; both lists are yes-instances, and
  `w ∈ Partition ↔ SSt.normF w ∈ PartitionStrict` is a theorem with no
  hypothesis.
- **The two statements relating Subset Sum and Partition are generic
  corollaries**, and every document that mentions them says so. No explicit
  map from Subset Sum to Partition is claimed.

Points a reader should know, all about wording or about other parts of the
documents (section 9):

1. `docs/PROGRESS.md` does not say that the balancing number has no digit in
   the variable columns (D1).
2. Five passages outside the Partition section are out of date or
   incomplete now: the list of limits at the end of `docs/PROGRESS.md` (D2),
   a remark in its section on strict graph formats (D3), the limits list of
   `docs/GUIDE.md` (D5), the README row, which lists the module but not the
   result (D6), and `docs/RESEARCH_DIRECTION.md`, which still names Partition
   as a reduction to be done (D7).
3. The `Partition` row of `docs/GUIDE.md` says the reduction "adds one
   balancing number to the Subset Sum instance"; the target of that instance
   is dropped (D4).
4. The Lean header omits one case of the verifier: a certificate that
   consists of its first row only is accepted only if that row is the number
   `0` (D8).

This is classical material (Karp 1972). It says nothing about whether
P = NP.

## Verification level

| Item | Level |
| --- | --- |
| The 177 theorems of `Partition.lean` | kernel-checked (recompiled by me twice, about 9 s; output byte-identical to the stored evidence) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| `splitRec xs 0 0 = true ↔ Part.HasPart xs` for my two-sided decider `splitRec`, for every list | kernel-checked in scratch (axioms `propext`, `Quot.sound`); not in the repository |
| 25 statements `HasPart l` / `¬ HasPart l` for hand-built lists, 14 membership statements for concrete strings, 18 decoder values, 11 code strings and lengths (section 2) | kernel-checked in scratch (`decide +kernel`, through my decider) |
| My own proof of the bridge lemma (`N + S = 2T` gives `HasPart (N :: xs) ↔ HasSub xs T`), `2 ≤ ndig c ≤ 5`, the empty string is canonical but not a fixed point of `SSt.normF`, the normaliser is not injective on canonical codes | kernel-checked in scratch (standard axioms); not in the repository |
| My re-derivation of the reduction (section 3) and of the verifier (section 4) | informal argument; the formal counterparts are `Part.ptRed_correct`, `Part.pOK_sound` |
| `ptRed w` against my own reduction and my Partition decider against my 3-SAT decider (36 246 inputs); `ptV` against my own acceptance predicate (6 207 418 pairs); `canonDecP` and `SSt.normF` against my own recogniser and normaliser (524 287 strings) | numerical exploration by `#eval` with my own testers, not proof (the general statements are kernel-checked in the file) |
| The textbook reduction from Subset Sum to Partition as an explicit map; Partition with unary numbers in P; other binary formats | not formalized; the documents say so |

I did not read tactic bodies line by line. I read the header, all 44
definitions, all statements, and the proofs of `hasPart_cons_iff_hasSub`,
`pp_col`, `pp_total`, `pp_rows_vals`, `ptRed_correct`, `ptV_iff`, `ps_chain`,
`ps_sum`, `pOK_sound`, `pOK_complete`, `ptV_correct`, `pr_tgtC_toks`,
`ptRed_spec`, `ptRed_computable`, `normF_eq_encodeP`,
`normF_mem_partitionStrict`, `ptRed_notMem_partitionCanon` and of the
fourteen headline theorems.

Scratch files (outside the repository, session-local, not kept): `S1.lean`
(statements), `S2.lean` (my decider, instances, decoder values), `S3*.lean`
(reduction), `S4*.lean` and `S7.lean` (verifier), `S5*.lean` (strict
format), `S6.lean` (scratch lemmas, digit checks). The essential contents
are reproduced below so that they can be rebuilt.

## 1. Exact statements

Printed by `#check` / `#print` in a scratch file importing the root module:

```lean
def Part.HasPart : List ℕ → Prop := fun xs => ∃ ys, ys.Sublist xs ∧ 2 * ys.sum = xs.sum
def Part.encodeP : List ℕ → List Bool := fun xs => SSum.encRows (List.map Nat.bits xs)
def Part.decodeP : List Bool → List ℕ := fun w => List.map SSum.bitsVal (SSum.ssRows w)
def Partition       : Language Bool := {w | Part.HasPart (List.map SSum.bitsVal (SSum.ssRows w))}
def PartitionCanon  : Language Bool := {w | ∃ xs, w = Part.encodeP xs}
def PartitionStrict : Language Bool := PartitionCanon ⊓ Partition

threeSat_reducible_partition        : PolyTimeReducible ThreeSat Partition
inNP_partition                      : InNP Partition
npHard_partition                    : NPHard Partition
partition_npComplete                : NPComplete Partition
pEqNP_iff_inP_partition             : PEqNP ↔ InP Partition
subsetSum_reducible_partition       : PolyTimeReducible SubsetSum Partition
partition_reducible_subsetSum       : PolyTimeReducible Partition SubsetSum
inP_partitionCanon                  : InP PartitionCanon
partition_reducible_partitionStrict : PolyTimeReducible Partition PartitionStrict
threeSat_reducible_partitionStrict  : PolyTimeReducible ThreeSat PartitionStrict
inNP_partitionStrict                : InNP PartitionStrict
npHard_partitionStrict              : NPHard PartitionStrict
partitionStrict_npComplete          : NPComplete PartitionStrict
pEqNP_iff_inP_partitionStrict       : PEqNP ↔ InP PartitionStrict

Part.hasPart_cons_iff_hasSub : N + xs.sum = 2 * T → (HasPart (N :: xs) ↔ SSum.HasSub xs T)
Part.pp_total      : ∀ L C, (∀ c ∈ C, ∀ l ∈ c, l.2 < L) →
  Nat.ofDigits 8 (List.map ndig C.reverse) + (List.map (Nat.ofDigits 8) (SSum.un_nums L C)).sum
    = 2 * Nat.ofDigits 8 (SSum.un_tgt L C)
Part.ptRed_correct : ∀ L C, (∀ c ∈ C, ∀ l ∈ c, l.2 < L) →
  (HasPart (List.map SSum.bitsVal (ptRows L C)) ↔ (∀ c ∈ C, List.length c ≤ 3) ∧ CnfS.Satisfiable C)
Part.ptRed_spec    : ∀ w, ptRed w = SSum.encRows (ptRows (w.length + 1) (CnfS.decodeCnf w))
Part.ptRed_mem     : ∀ w, w ∈ ThreeSat ↔ ptRed w ∈ Partition
Part.ptRed_computable : Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits ptRed)
Part.ptRed_notMem_partitionCanon : ∀ w, ptRed w ∉ PartitionCanon
Part.ptV_iff       : ∀ x c, ptV (x, c) = true ↔ pOK (SSum.ssToks false x) (cells6 c)
Part.pOK_sound     : ∀ T K, pOK T K → HasPart (List.map SSum.bitsVal (SSum.ssGrp [] T))
Part.pOK_complete  : ∀ T, HasPart (List.map SSum.bitsVal (SSum.ssGrp [] T)) →
  ∃ K, K.length ≤ (T.length + 1) * (T.length + 1) ∧ pOK T K
Part.ptV_correct   : ∀ x, x ∈ Partition ↔
  ∃ c, c.length ≤ 6 * ((x.length + 1) * (x.length + 1)) ∧ ptV (x, c) = true
Part.hasPart_iff_hasSub : HasPart xs ↔ ∃ h, xs.sum = 2 * h ∧ SSum.HasSub xs h
Part.hasPart_iff_mask   : HasPart xs ↔ ∃ m, m.length = xs.length ∧
  (selected numbers of xs.zip m).sum = (unselected numbers of xs.zip m).sum
Part.hasPart_iff_finset : HasPart xs ↔ ∃ I : Finset (Fin xs.length), ∑ i ∈ I, xs.get i = ∑ i ∈ Iᶜ, xs.get i
Part.decodeP_encodeP    : ∀ xs, decodeP (encodeP xs) = xs
Part.encodeP_mem_partition : ∀ xs, encodeP xs ∈ Partition ↔ HasPart xs
Part.mem_partitionStrict   : ∀ w, w ∈ PartitionStrict ↔ ∃ xs, w = encodeP xs ∧ HasPart xs
Part.mem_partitionCanon_iff : ∀ w, w ∈ PartitionCanon ↔ w = [] ∨ w ∈ SubsetSumCanon
Part.mem_partitionCanon_iff_rows : ∀ w, w ∈ PartitionCanon ↔ ∃ R, w = SSum.encRows R ∧ ∀ r ∈ R, SSt.CanonRow r
Part.canonDecP_iff     : ∀ w, w ∈ PartitionCanon ↔ canonDecP w = true
Part.normF_eq_encodeP  : ∀ w, SSt.normF w = encodeP (if SSum.ssRows w = [] then [0] else decodeP w)
Part.normF_mem_partitionStrict : ∀ w, w ∈ Partition ↔ SSt.normF w ∈ PartitionStrict
```

(The mask form is abbreviated here; the printed statement filters
`xs.zip m` by `p.2` and by `!p.2`.) `NPComplete`, `NPHard`, `InNP`, `InP`,
`PolyTimeReducible`, `PEqNP` print as the definitions of `Statement.lean` and
`Composition.lean`; `ThreeSat`, `SubsetSum` and `SubsetSumCanon` are the
existing constants. Each of these names has one definition in the project.
Nothing is shadowed: every name resolved without ambiguity, and the new
names live in `PvsNpCertificates` (three languages, fourteen theorems) or in
`PvsNpCertificates.Part`. The fourteen headline theorems have no hypotheses.
`partition_npComplete` and `partitionStrict_npComplete` depend on `propext`,
`Classical.choice`, `Quot.sound` only.

## 2. Is this Partition, with numbers in binary?

### (a) Semantics

`HasPart xs` asks for a `List.Sublist ys` of `xs` with `2 * ys.sum = xs.sum`.
A sub-list is a choice of positions, and the positions not chosen have the
sum `xs.sum - ys.sum`, so this is a split of the positions into two groups of
equal sum. The file proves this reading in three forms (`hasPart_iff_mask`,
`hasPart_iff_finset`, `hasPart_iff_hasSub`). I did not rely on them: my own
decider

```lean
def splitRec : List ℕ → ℕ → ℕ → Bool      -- remaining numbers, sum of side A, sum of side B
  | [], a, b => a == b
  | x :: xs, a, b => splitRec xs (a + x) b || splitRec xs a (b + x)
```

puts every position on one of two sides, and
`splitRec xs 0 0 = true ↔ Part.HasPart xs` is kernel-checked in scratch for
every list (by the invariant: `splitRec xs a b` holds exactly when some
sub-list `ys` of `xs` has `a + 2·Σys = b + Σxs`).

Consequences, all standard: equal numbers at two positions are two numbers;
a number `0` can go to either side; either side may be empty, so `[0]` and
the empty list are yes-instances; a list with an odd total is a no-instance.
The textbook problem is usually stated for positive integers; allowing `0`
changes nothing of substance, and the documents say that either part may be
empty.

Hand-built lists, each a kernel-checked statement about `Part.HasPart`
obtained through my decider:

| Yes-instances | No-instances |
| --- | --- |
| `[]`, `[0]`, `[0,0]`, `[0,0,0]`, `[1,1]`, `[1,2,3]`, `[3,1,1,2,2,1]`, `[2,2,2,2]`, `[5,5]`, `[3,5,7,1]` | `[1]`, `[2]`, `[1,2]`, `[0,1]`, `[1,1,1]`, `[2,2,2]` (even total), `[4,1,1]` (even total), `[5,5,5,5,4]` |
| `[2^20, 2^20]`, `[2^20+5, 2^20, 5]`, `[2^20, 2^19, 2^19]`, `[2^64, 1, 2^64−1]` | `[2^20, 2^20+2]`, `[2^20+1, 2^20]`, `[2^20, 2^19, 2^19−2]` |

### (b) The code is binary

The code is `SSum.encRows` applied to the bit rows of the numbers: bit 0 is
`true`, bit 1 is `false, true`, the end of a number is `false, false`, least
significant bit first. Every row is a number of the list; there is no target
row, no count and no width field. Kernel-checked: `encodeP [] = []`,
`encodeP [0] = false, false`, `encodeP [1] = false, true, false, false`,
`encodeP [2] = true, false, true, false, false`, the 13-symbol string of
`encodeP [3,5]`, and the lengths 24 for `[2^20]`, 42 for `[2^20 − 1]`, 48 for
`[2^20, 2^20]`, 57 for `[2^20+5, 2^20, 5]`. The codes of `[2^20, 2^20]` and
`[2^20+5, 2^20, 5]` are members of `Partition` and the code of
`[2^20+1, 2^20]` is not (kernel-checked).

No hidden unary component: the reduction writes numbers of at most
`3 (m + |w| + 1)` bits for `m` clauses (measured: a formula of 104 symbols
gives 227 numbers and 39 382 output symbols), and the certificate bound
`6 (|x| + 1)²` is a polynomial in the length of the binary code. For
`[2^20, 2^20]` (48 symbols) the file's honest certificate has 810 bits and
mine, at the least possible width, 396.

### (c) Decoder and ill-formed strings

`decodeP_encodeP` holds for all lists and gives `encodeP_injective`. Every
bitstring is decoded. Kernel-checked values of `decodeP`:

| String | Decoded list | Member |
| --- | --- | --- |
| empty; `true`; `true, true, true`; `false`; `false, true`; `false, true, false`; `true, false` | `[]` | yes |
| `false, false`; `false, false, false`; `false, false, true`; `false, false, false, true` | `[0]` | yes |
| `false, false, false, false` | `[0, 0]` | yes |
| `false, true, false, false` (= `encodeP [1]`) | `[1]` | no |
| `encodeP [1]` followed by `false, true` or by `false, true, false` | `[1]` | no |
| `encodeP [1,1]` | `[1, 1]` | yes |
| `encodeP [1,1]` followed by the unfinished number `false, true, false, true` | `[1, 1]` | yes |
| the number 1 with two leading zeros, then 1 | `[1, 1]` | yes |
| the number 2 with one leading zero | `[2]` | no |

So a string with no complete number is the empty list, a member (the empty
string and every `true^k` included); an unfinished last number is dropped; a
final single `false` is dropped; leading zeros do not change the value.
These are the conventions the documents state.

## 3. Is hardness genuine and correct?

### What the reduction outputs

For a formula `C` with `m` clauses and a bound `L` (base 8, least significant
digit first; the column `m − 1 − j` belongs to clause `j`, the column `m + x`
to the variable `x < L`), `ptDigs L C` lists

- the balancing number `N`: in the column of a clause `c` the digit
  `5 − |c|` if `|c| ≤ 3` and `5` otherwise; no digit in the variable
  columns;
- the tail of `SSum.redDigs L C`, that is, the Subset Sum instance of
  `SubsetSum.lean` without its target: for `k = 2L − 1, …, 0` the number of
  the literal `k` (digit 1 in its variable column; in a clause column the
  number of its occurrences if the clause has at most three literals, else
  0), and for every clause column the two slack numbers with the digits 2
  and 1.

`ptRows` writes every digit as three bits. `ptRed_spec` is a string equality
for every `w`, with `L = |w| + 1`. Examples: `ptRed []` is the 14-symbol code
of the rows of `[0, 1, 1]`; for the formula `(x₀ ∨ ¬x₁) ∧ x₁` (13 symbols)
the output has 33 numbers and 926 symbols, beginning with `N = 34` (octal),
and its normal form has 863 symbols.

### My re-derivation

*(1) The bridge lemma* `N + S = 2T → (HasPart (N :: xs) ↔ HasSub xs T)`, with
`S = xs.sum`. Left to right: a half `ys` of `N :: xs` has
`2·Σys = N + S = 2T`, so `Σys = T`. If `ys` does not use `N`, it is a
sub-list of `xs` with sum `T`. If `ys = N :: r`, then `N + Σr = T`, and the
positions of `xs` not in `r` have the sum `S − Σr = (2T − N) − (T − N) = T`.
Right to left: a sub-list of `xs` with sum `T` is a sub-list of `N :: xs`
with `2T = N + S`. The hypothesis is used in both directions. It is an
equation between natural numbers without subtraction, so it contains
`S ≤ 2T`; `N ≤ T` is neither assumed nor needed (if `N > T` the second case
cannot occur). Without the hypothesis the statement fails (`N = 0`,
`xs = [1]`, `T = 1`; kernel-checked in scratch). I proved the lemma again
independently in scratch.

*(2) The column totals.* Let all variables of `C` be below `L`. In the column
of a clause `c` with `|c| ≤ 3` the literal numbers contribute `|c|` in total
(each occurrence is counted in exactly one literal number) and the slacks 3:
total `|c| + 3`. In the column of a wider clause the literal numbers
contribute 0: total 3. In a variable column two literal numbers have the
digit 1: total 2. The target of `SubsetSum.lean` has the digits 4 and 1, so
`2T − S` has the digits `8 − (|c| + 3) = 5 − |c|`, `8 − 3 = 5` and
`2 − 2 = 0`: exactly `N`. This is `pp_col`.

*No carry argument is needed for the identity.* With `N` included every
clause column adds up to 8, which is not a digit. `pp_total` is stated for
`Nat.ofDigits 8` and proved through `SSum.ofDigits_colSum`
(`ofDigits` of the column sums is the sum of the `ofDigits`, for arbitrary
entries) and a digit-by-digit comparison of the column sums with those of
`[T, T]`. `Nat.ofDigits` is additive in the digit list whatever the size of
the entries, so `N + S = 2T` holds as an identity of numbers. Carries matter
only for `SSum.red_correct`, which is about the numbers without `N` and
whose column sums stay below 8; `N` enters only through the bridge lemma.
The hypothesis on `L` is needed: for `(x₀ ∨ x₁)` with `L = 1` the identity
fails (evaluated).

*(3) The digits of `N`* are 5, 4, 3, 2 for clauses of 0, 1, 2, 3 literals
and 5 for wider clauses, so `2 ≤ ndig c ≤ 5 < 8` (`pp_ndig_lt`; my scratch
lemma `ndig_range`), and three bits per digit write the value
(`pp_rows_vals` through `SSum.bitsVal_dig3`).

Together: `HasPart (N :: numbers) ↔ HasSub numbers T ↔` every clause has at
most three literals and `C` is satisfiable, which is `ptRed_correct`. An
empty clause or a wide clause gives a no-instance, as for `ThreeSat`.

By `#eval` on 18 formulas with two bounds each, using the file's digit lists
and my own column sums: the totals `|c| + 3`, `3`, `2` as predicted, the
digits of `N` as predicted, every column of the whole instance equal to
twice the target digit (largest total 8), and `N + S = 2T` as numbers.

### Exploration (`#eval`, not proof)

My implementation decodes the formula with my own tokenizer, computes every
number as a natural number (powers of 8, my own literal count) and writes my
own string with three bits per digit. Deciders: a truth-table 3-SAT test with
the width condition, and for Partition a search of the sums reachable by
sub-lists, pruned by `partial ≤ half ≤ partial + rest`, validated against
`splitRec` on 47 503 short lists (the outputs have up to 233 numbers, too
many for the naive search). The pseudo-random inputs come from a linear
congruential generator with fixed seeds. For each input I compared
`ptRed w` with my string, `decodeP (ptRed w)` with my numbers and with my
own row decoder, `decodeCnf w` with my formula decoder, and the two
deciders.

| Set | Count | Members of `ThreeSat` | String ≠ mine | Decoded ≠ mine | 3-SAT ≠ Partition |
| --- | --- | --- | --- | --- | --- |
| all bitstrings of length ≤ 14 | 32 767 | 8312 | 0 | 0 | 0 |
| 500 pseudo-random bitstrings of length 15 to 48 | 500 | 74 | 0 | 0 | 0 |
| hand-built formulas | 35 | 15 | 0 | 0 | 0 |
| the same with 7 unfinished tails each | 245 | 105 | 0 | 0 | 0 |
| one clause of up to 5 literals over `x₀, ¬x₀, x₁, ¬x₁` | 1365 | 84 | 0 | 0 | 0 |
| two clauses of up to 2 such literals | 441 | 384 | 0 | 0 | 0 |
| three clauses of up to 1 such literal | 125 | 28 | 0 | 0 | 0 |
| a wide clause and a clause of up to 2 literals, both orders | 168 | 0 | 0 | 0 | 0 |
| 600 pseudo-random formulas (1–5 clauses, 0–5 literals, variables 0–3) | 600 | 122 | 0 | 0 | 0 |

What was exercised:

- *Wide clauses*: 128 of the short bitstrings (96 of them satisfiable as
  CNF, so that only the width rule makes them no-instances), 75 of the
  pseudo-random ones and 1835 of the generated formulas (1659 satisfiable as
  CNF); clauses of 4 and 5 literals, tautological wide clauses, two wide
  clauses.
- *Empty clauses*: 24 123 of the bitstrings; hand-built: alone, first, last,
  twice.
- *Repeated literals*: 2880 of the bitstrings; hand-built: a literal two and
  three times, with its negation in the clause and outside.
- *Unfinished last clauses*: 26 212 of the bitstrings are not the exact code
  of their decoded formula; the 7 tails are an unfinished literal of three
  kinds, a complete literal without the end of its clause (which would make
  the formula unsatisfiable, or leave it satisfiable), four literals without
  the end of the clause (which would be wide), and two literals followed by
  an unfinished one. The answer never changed.
- Also: the empty formula, variables 5 and 7 only, all eight sign patterns
  on three variables (227 numbers) and seven of them, 2-CNF formulas, a
  three-literal clause with two and with three literals forced false.

`ptRed w` was never a canonical code (`canonDecP (ptRed w) = false` on all
32 767 bitstrings), in line with `ptRed_notMem_partitionCanon`: the row of
the literal 0 ends with the digit 1, written `true, false, false`.

## 4. Is the NP verifier sound?

### What is proved

`inNP_partition` supplies the verifier `ptV`, the polynomial
`6 (X + 1)(X + 1)`, `ptV_computable` and `ptV_correct`, which has no
hypothesis. Its soundness direction is

```
ptV (x, c) = true  →(ptV_iff)  pOK (ssToks false x) (cells6 c)  →(pOK_sound)  x ∈ Partition
```

`ptV_iff` holds for every pair of bitstrings. `pOK_sound` quantifies over
**every** list of tokens `T : List (Option Bool)` (not only the token lists
of bitstrings) and **every** list of six-bit cells `K`, with the single
hypothesis `pOK T K`; its conclusion is about `ssGrp [] T`, which for
`T = ssToks false x` is by definition the row list `ssRows x` in the
definition of `Partition`. There is no well-formedness hypothesis on the
certificate anywhere. `cells6` drops an incomplete last group of bits. So
soundness is settled by the kernel.

### My reading of `pOK`

A cell is `(a, b, q, r, q', r')`. `a = b = false` closes a row;
`a = false, b = true` is padding; `a = true` carries the number bit `b`. The
two projections `(a, b, q, r)` and `(a, b, q', r')` share `a` and `b`.

1. The cells after the first row end, without padding, spell a prefix of `T`
   whose remainder has no end-of-number token: the rows after the first are
   exactly the complete numbers of the instance, as written.
2. For each projection, the finite-state run of `SSum.v2δ` writes no error:
   the certificate is empty or ends just after a row end; padding comes last
   in every row; in every row after the first `q = r + (s ? x : 0)` bit by
   bit, with a carry that starts at 0 and must be 0 at the row end, where `s`
   is the `q` bit of the preceding row end; the last row has `r = 0`; a
   certificate with only its first row must have the number 0 in it.
3. For each projection, `sR <+: sL`: the `q` row of the second row is the
   padded number of the first row, and the `q` row of every later row is the
   `r` row of the row before. Row ends are part of the compared streams, so
   all rows have the same width.
4. `cpδ`: a row end with `q = q'` is the last cell.

### Why this forces one selection with both sums equal to `h`

By 2 either there is no cell at all or the cells are `ρ₀ e₀ ρ₁ e₁ … ρₙ eₙ`
with row ends `eᵢ`. If there is no cell, or `n = 0`, test 1 says that the
instance has no complete number, and the empty list is a yes-instance. The
bits `a, b` are common to both projections, so both see the same rows, the
same numbers `xᵢ` of `ρᵢ` and the same number `h` of `ρ₀` (`ps_real_pj`,
`ps_num_pj`); by 1 the `xᵢ` are the numbers of the instance. Let `sᵢ` be the
`q` bit and `s'ᵢ` the `q'` bit of `eᵢ₋₁`. Tests 2 and 3 on the first
projection give `h = q₁`, `qᵢ = rᵢ + sᵢ xᵢ`, `rᵢ = qᵢ₊₁`, `rₙ = 0` as exact
equalities of numbers below `2^W`, hence `h = Σ sᵢ xᵢ`; on the second
projection `h = Σ s'ᵢ xᵢ` (`ps_chain`). For `i ≤ n` the row end `eᵢ₋₁` is
followed by `eᵢ`, so it is not the last cell and test 4 gives `s'ᵢ = ¬sᵢ`
(`ps_sum`). The two selections are therefore one selection and its
complement, each with sum `h`: the selected rows are a sub-list with `2h`
equal to the total. Only `eₙ` is exempt from test 4, and its bits select no
row. The bits `q, r, q', r'` of the first row are read by no test, so they
cannot carry a second target.

### Attempts to break it (`#eval`, not proof)

I wrote my own acceptance predicate `myAcc` from the description above (rows
split at row ends, all quantities as natural numbers) and my own certificate
builder (rows, two arbitrary selection masks, a width, a first-row number,
all values reduced modulo `2^W`).

| Experiment | Pairs | Accepted | Accepted for a no-instance | `ptV ≠ myAcc` |
| --- | --- | --- | --- | --- |
| all `x` of length ≤ 7 × all `c` of length 0, 6, 12 | 1 061 055 | 50 119 | 0 | 0 |
| all `x` of length ≤ 4 × all `c` of length ≤ 13 (incomplete last cell) | 507 873 | 51 837 | 0 | 0 |
| 9 short `x` (length ≤ 2, `[0,0]`, `[1]`) × all `c` of length 18 | 2 359 296 | 74 752 | 0 | 0 |
| the no-instance `[1]`, honest shape at width 1, all `2^18` values of the other bits | 262 144 | 0 | 0 | 0 |
| a yes-instance (0 with a leading zero), the same shape | 262 144 | 4096 | – | 0 |
| 14 no-instances: every pair of masks, two widths, up to four first-row numbers, with every one-bit flip | 479 884 | 0 | 0 | 0 |
| 6 of them: complementary masks only, with every one-bit and two-bit flip | 218 106 | 0 | 0 | 0 |
| 3 no-instances written with leading zeros, as in the sixth row | 11 898 | 0 | 0 | 0 |
| 14 yes-instances (three written with leading zeros): the same mutations, two-bit flips for four of them | 1 045 018 | 4094 | – | 0 |

In the second row, dropping the incomplete last cell never changed the
answer. Of the 255 strings of length ≤ 7, 201 are members and 119 have an
accepted certificate of at most 12 bits.

Named attacks, with the tests that reported an error (V1; V2, V3 of the
first projection; V2′, V3′ of the second; V4):

| Attack | Instance | Errors |
| --- | --- | --- |
| both sums select the only number, `h = 2` | `[2]` | V4 only |
| neither sum selects it, `h = 0` | `[2]` | V4 only |
| one number on neither side, `h = 1` | `[1,1,5]` | V4 only |
| one number on both sides, `h = 6` | `[1,1,5]` | V4 only |
| complementary masks with different sums; the first row spells 1 and its `q'` bits spell 2 | `[1,2]` | V3′ |
| the same, the first row spells 2, or 3 | `[1,2]` | V3, or V3 and V3′ |
| carry out: both numbers selected at width 2, `4 ≡ 0`, `h = 0` | `[3,1]` | V2 only |
| the same at width 3 with the sum written out | `[3,1]` | V3 |
| rows of different widths (first row narrower, or wider) | `[3,1]` | V3, V3′ (and V2) |
| only the first sum selects the number, `h = 2`; the second sum writes 0, or claims `q' = 2` | `[2]` | V3′, or V2′ |
| the honest certificate of `[1,1]` | `[1,2]`, `[1,1,1]`, `[1]`, `[1]` with an unfinished second number | V1 |
| the honest certificate of `[1,1]`, then a third row on neither side | `[1,1,1]` | V4 only |
| the same without the last row end (trailing cell) | `[1,1,1]` | V1, V2, V2′, V4 |
| an unfinished second number spelled by a trailing cell | `[1]` followed by `false, true` | V2, V2′, V3′, V4 |
| the 1 selected by the second sum only, `h = 0` (two ways of writing its sums) | `[0,1]` | V2′; V3′ |
| padding before the number bit, so that 1 would count as 2 | `[1,2]` | V2, V2′ |
| the empty certificate | `[1]` | V1 |
| only a first row, spelling 1 | `[1]`, and the empty instance | V1, V2, V2′; V2, V2′ |

All 26 certificates aimed at a no-instance are rejected, and `ptV` agrees
with `myAcc` on each. Controls (12 further evaluations): the honest
certificate of `[1,1]` is accepted for `[1,1]`, also when an unfinished
number follows the instance, and with any of the four values of the
selection bits of the last cell; it is rejected for the same list written
with a leading zero (the cells must spell the rows as written), and when a
row end or a padding cell is appended; a lone first row spelling 0 is
accepted for the empty instance; the empty certificate is accepted for a
string with no complete number and rejected for `[1]`.

### Completeness and the bound

`pOK_complete` takes the honest certificate `certCells6` with first row
`Nat.bits h` and width `|T|`, the number of tokens. A row has at most `|T|`
bits and the total is below `2^|T|` (`pc_sum_lt`), so all partial sums fit.
There are at most `|T| + 1` rows of `|T| + 1` cells, hence at most
`(|T| + 1)²` cells and, with `|T| ≤ |x|`, at most `6 (|x| + 1)²` bits. The
bound is exact for the empty string (one cell). By `#eval`: for all 3758
members among the 8191 bitstrings of length ≤ 12, the file's honest
certificate and my own narrower one are accepted and within the bound; for
30 lists my builder's certificates at three widths are accepted for exactly
as many masks as there are solutions (10 for `[3,1,1,2,2,1]`, 8 for
`[1,…,7]`, none for the no-instances).

## 5. The strict format

`PartitionCanon` is by definition `{w | ∃ xs, w = encodeP xs}`, and
`mem_partitionStrict` shows that `PartitionCanon ⊓ Partition` is the set of
canonical codes of yes-instances. `mem_partitionCanon_iff_rows`: a canonical
code is the code of a list of rows none of which ends with a zero bit
(`SSt.CanonRow r` is `r.getLast? ≠ some false`); the list of rows may be
empty.

*The empty string.* It is `encodeP []`, so it is canonical and, the empty
list being a yes-instance, a member of `PartitionStrict`
(`nil_mem_partitionStrict`). It is not a canonical Subset Sum code, which is
why `canonDecP` is "`SSt.canonDec` accepts, or the string is empty"
(`canonDecP_iff`). The reused normaliser does not send it to itself:
`SSt.normF [] = false, false = encodeP [0]`. So, unlike in
`SubsetSumStrict.lean`, the canonical codes are not exactly the fixed points
of the normaliser, the normaliser changes the decoded list of a string with
no complete number from `[]` to `[0]`, and it is not injective on canonical
codes (kernel-checked in scratch). None of this matters for a many-one
reduction: `[]` and `[0]` are both yes-instances, and
`normF_mem_partitionStrict` holds for every `w`. The header and
`docs/PROGRESS.md` state this plainly.

By `#eval`, with my own recogniser (a scan: complete numbers only, no number
ending in a zero bit, nothing after the last end marker), my own normaliser
and my own decider, on all 524 287 bitstrings of length ≤ 18:

| Check | Mismatches |
| --- | --- |
| `canonDecP w` = my recogniser (9708 canonical codes) | 0 |
| `canonDecP w` = (`w` is my encoding of my decoding of `w`) | 0 |
| `SSt.normF w` = my normaliser; its value is canonical | 0 |
| `w ∈ Partition` ↔ `normF w` canonical and a member (121 619 members; 359 strict members) | 0 |
| the 17 709 strings with no complete number are members and are sent to `false, false` | 0 |
| canonical codes other than the empty string are fixed points | 0 |

*Which map proves hardness.* `npHard_partitionStrict` is
`npHard_of_reducible npHard_partition partition_reducible_partitionStrict`:
for a language `A` of NP the map is the generic reduction of `A` to
`ThreeSat`, then `Part.ptRed`, then `SSt.normF`. The explicit statement for
3-SAT is `threeSat_reducible_partitionStrict` with the map
`w ↦ SSt.normF (Part.ptRed w)`. The normaliser is needed, because `ptRed`
never writes a canonical code. `inNP_partitionStrict` is
`inNP_inf (inP_imp_inNP _ inP_partitionCanon) inNP_partition`.

## 6. The corollaries; circularity

```lean
theorem subsetSum_reducible_partition : PolyTimeReducible SubsetSum Partition :=
  npHard_partition SubsetSum inNP_subsetSum
theorem partition_reducible_subsetSum : PolyTimeReducible Partition SubsetSum :=
  npHard_subsetSum Partition inNP_partition
```

Both are instances of NP-hardness and pass through the generic chain. The
header, the docstrings and `docs/PROGRESS.md` say so, and `docs/GUIDE.md`
says "no explicit reduction from Subset Sum". Neither is used by any other
proof.

No circularity: `npHard_partition` is
`npHard_of_reducible npHard_threeSat threeSat_reducible_partition` and uses
no membership statement of this file; `inNP_partition` uses only the
verifier; the strict theorems use the lenient ones. The file imports
`SubsetSumStrict` (hence `SubsetSum`, `CnfSat`, …) and is imported only by
the root module.

## 7. Hole search

Text search of the file for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `partial`, `decreasing_by`, `termination_by`,
`private`, `local`, `scoped`, `#eval`, `import all`, `attribute`,
`irreducible`, `noncomputable`: no occurrence in code (`axiom` occurs only in
the 177 `#print axioms` lines; `instance` and `class` only inside prose
words). The only attribute is `@[expose] public section`. The file declares
no instance, class, structure or inductive type. `decide` is used on small
finite facts; `decide +kernel` only in three small `example`s, which prove
nothing that is used. Imports: `PvsNpCertificates.SubsetSumStrict`,
`Mathlib.Tactic`.

No Turing machine is defined in the file. `ptV_computable`,
`ptRed_computable`, `canonDecP_computable` and `normF_ptRed_computable` are
compositions of machines proved earlier, run on the five new tables
`pk6δ`, `pjδ` (a family of two), `afδ`, `cpδ`, `pwδ` and on tables of
`SubsetSum.lean` and `SubsetSumStrict.lean`.

## 8. Recompilation and axiom lines

```
cd formalization && ./lakew env lean PvsNpCertificates/Partition.lean
```

Exit code 0, no warnings, 177 output lines, byte-identical to
[`replay-Partition.txt`](../../formalization/evidence/replay-Partition.txt)
(at the commit of the file and again at `c145ed8`). The file has 177
theorems and 177 `#print axioms` lines, one per theorem in the same order,
none missing and none duplicated; no name contains a prime. Every line lists
a subset of `propext`, `Classical.choice`, `Quot.sound` (72 lines all three,
52 two, 40 one, 13 none).

## 9. Defects and document sentences

**D1 (low, PROGRESS; omission).** The description of the balancing number
gives its digits in the clause columns only. Replacement of "literals and
the digit `5` in the column of a longer clause (`Part.ndig`, …)":

> literals, the digit `5` in the column of a longer clause and no digit in
> the variable columns (`Part.ndig`, `Part.ptDigs`, `Part.ptRows`).

**D2 (low, PROGRESS, list of limits at the end; out of date).** "Strict
formats are formalized only for the five graph problems and for Subset Sum,
and binary encodings only in `SubsetSum.lean` (numbers) and `CnfSatBin.lean`
(variable indices)". Replacement:

> Strict formats are formalized only for the five graph problems, for Subset
> Sum and for Partition, and binary encodings only in `SubsetSum.lean` and
> `Partition.lean` (numbers, in one format) and `CnfSatBin.lean` (variable
> indices)

**D3 (low, PROGRESS, section on the strict graph formats; incomplete).** "No
general reduction from a lenient graph language to its strict version is
formalized (for Subset Sum one is; …)". Still true; Partition now has one
too. Replacement: "(for Subset Sum and for Partition one is; see the
sections on their strict formats below)".

**D4 (low, GUIDE, `Partition` row; loose).** "by a reduction from 3-SAT that
adds one balancing number to the Subset Sum instance". The Subset Sum
instance has a target, which is dropped, and "the Subset Sum instance" is
not explained in the row. Replacement: "by a reduction from 3-SAT that
writes the numbers of the Subset Sum instance of `SubsetSum`, without its
target, and one balancing number".

**D5 (low, GUIDE, limits list; out of date).** "strict formats … are treated
for the five graph problems and for Subset Sum) and unary indices and
numbers (binary numbers are treated for Subset Sum, …". Replacement: "… for
the five graph problems, for Subset Sum and for Partition) and unary indices
and numbers (binary numbers are treated for Subset Sum and for Partition,
…".

**D6 (low, README; incomplete).** The table row lists the module `Partition`
but its text names only Subset Sum. Replacement of "Subset Sum with numbers
in binary is NP-complete, also for a strict format in which only canonical
codes are members": "Subset Sum and Partition with numbers in binary are
NP-complete, each also for a strict format in which only canonical codes are
members".

**D7 (low, RESEARCH_DIRECTION; out of date).** The list of open obligations
names Partition as an example of a Karp reduction still to be formalized.
Replacement of the passage from "Cover, and Subset Sum in binary)" to
"`SubsetSumStrict.lean`).":

> Cover, and Subset Sum and Partition in binary), for example Hamiltonian
> cycle or 3-dimensional matching; the textbook reduction from Subset Sum to
> Partition as an explicit map; binary encodings of the graph and set
> problems; binary formats for Subset Sum and Partition other than the one
> formalized (their strict canonical versions are done, in
> `SubsetSumStrict.lean` and `Partition.lean`).

**D8 (low, Lean header; incomplete).** Outline item 4, tests (2), (3): "the
last row has `r = 0`". If the certificate has only its first row, the
condition is that the number `h` of that row is 0 (`SSum.v2δ` in its first
row; observed: a lone first row spelling 1 is rejected for the empty
instance). Suggested addition after "the last row has `r = 0`": "(a
certificate that has only its first row must have `h = 0`)".

**D9 (status line).** PROGRESS: "not yet independently audited" can be
replaced by "independently audited" with a link to this report.

Cosmetic, no change proposed: the theorem `Part.one_notMem_partition` is
about the list `[2]` ("one number"), not about the number one; the file has
"about 2700 lines" in PROGRESS and 2654 in fact.

**Checked and found adequate.**

- Every theorem and definition named in the PROGRESS section, the GUIDE row
  and the entry of `docs/LEAN_VERIFICATION.md` exists with the stated
  meaning, and every theorem among them has an axiom line.
- "Hardness is a reduction from 3-SAT, not from Subset Sum": exact. The
  explanation (the textbook map adds `2S − T` and `S + T` and needs the
  total `S`, hence binary addition by a machine, which the repository does
  not have) is accurate: a text search finds no machine in the project that
  adds binary numbers, and the audit of `SubsetSum.lean` found none.
- "so the balancing number plus the total of the other numbers is twice the
  old target (`Part.pp_total`; no condition on carries is needed)": exact,
  see section 3.
- "`Part.pOK_sound` holds for every certificate with no side hypothesis":
  exact. "`Part.ptV_correct` bounds the certificate by `6 (|x| + 1) ^ 2`
  bits": exact.
- "a row end that gives the same selection bit to both projections must be
  the last cell": exact.
- "No new Turing machine is defined … five new finite-state transition
  tables": exact.
- The strict format: "unlike in `SubsetSumStrict.lean`, the empty string is
  canonical and is a member of the strict language"; "a string with no
  complete number, the empty string included, is sent to `false, false`, the
  canonical code of the list `[0]`, and not to the empty string"; "for every
  `w`": all exact.
- The unary remark ("with numbers in unary Partition is solvable in
  polynomial time by dynamic programming, a remark that is not formalized")
  is clearly marked.
- "Not proved: … the textbook reduction from Subset Sum to Partition as an
  explicit map (… only corollaries …); an explicit reduction from the strict
  language to the lenient one; that Partition with unary numbers is in P":
  accurate and candid.
- GUIDE: "the empty string is a member of both languages"; "in the lenient
  language leading zeros are allowed and used by the reduction": exact.
- The Subset Sum sections of PROGRESS need no change ("the first result in
  this repository about numbers written in binary" remains true). The
  synthesis reports do not mention Partition or Subset Sum.

## Non-standard conventions and my judgement

- Natural numbers, zero included; a list, not a set; the empty list and
  `[0]` are yes-instances. A harmless generalisation of the textbook
  problem; stated.
- The code of `SubsetSum.lean` without a target: little-endian, a
  three-token prefix code, no count and no width field. Unusual, but a
  genuine binary positional code; the documents say it was chosen there for
  the convenience of the proofs.
- Lenient language: total decoder, leading zeros allowed and used by the
  reduction, trailing fragments dropped, a string with no complete number is
  the empty list and a member. Stated, and the strict language removes all
  of it.
- The reduction starts from 3-SAT and writes one balancing number first,
  and two numbers for every variable index below `|w| + 1` whether or not
  the variable occurs. Chosen because no adder machine exists; stated.
- The certificate has a first row that mirrors no number, two running sums
  in one cell, and a last row end exempt from the selection test. Stated.
- `PartitionStrict` is an intersection, and the normaliser of
  `SubsetSumStrict.lean` is reused unchanged, which sends strings with no
  complete number to the code of `[0]` rather than to the canonical empty
  string. Stated.
- "3-SAT" is the repository's `ThreeSat` (at most three literals, unary
  variable indices).

None of these weakens the theorems as stated. They limit what the theorems
say about other formats, and the documents say that no translation is
proved.

## Unresolved steps and next obligations

1. The textbook reduction from Subset Sum to Partition as an explicit
   polynomial-time map. It needs the total of the numbers, hence a machine
   that adds binary numbers. Not formalized.
2. Partition (and Subset Sum) with unary numbers in P. Not formalized; it
   would turn the remark "binary matters" into a theorem.
3. Other binary formats and translations between formats. Not formalized.
4. An explicit reduction from the strict language to the lenient one (send
   a non-canonical string to a fixed no-instance). Not formalized.

## Scope and outcome of this review

Performed: exact statements; semantic reading of every definition; a
kernel-checked scratch decider with 68 kernel-checked instances, code
strings and decoder values; independent re-derivation and scratch proof of
the bridge lemma; re-derivation of the column totals and of the verifier;
`#eval` comparison of the reduction with my own implementation and deciders
on 36 246 inputs, of the verifier with my own predicate on 6 207 418 pairs,
and of the strict-format functions with my own on 524 287 strings; hole
search; two recompilations and comparison with the evidence; every sentence
of the four documents about this file compared with the statements.

Not covered by my tests: bitstrings longer than 14 symbols other than 500
pseudo-random ones of at most 48 symbols and the generated formulas (at most
8 clauses, variable indices at most 7, clauses of at most 5 literals); the
Partition decider used on reduction outputs is a pruned search validated
against the naive one only on short lists; certificates of more than 18 bits
were tested only in one enumeration of a fixed shape (24 bits), as mutations
of honest-shaped ones (one-bit flips for 31 instances, two-bit flips for 10)
and as named attacks, not exhaustively or at random; instances with more
than four numbers appear only in the completeness tests; strict-format
comparisons stop at length 18. Not performed: line-by-line reading of tactic
proofs (kernel-checked); a re-audit of the imported machines and of
`SubsetSum.lean` and `SubsetSumStrict.lean`, which earlier reports cover;
`lakew build` and the replay script (not permitted in this review).

Verdict: **accepted. No high or medium defect.** The language is Partition
with binary numbers under the code of `SubsetSum.lean`; the reduction from
3-SAT is the base-8 construction of `SubsetSum.lean` with one balancing
number and is computed exactly as specified; the verifier's soundness is a
kernel-checked statement with no side conditions; the strict language is the
set of canonical codes of yes-instances. Recommended document changes: D1 to
D7 and D9; Lean header: D8.
