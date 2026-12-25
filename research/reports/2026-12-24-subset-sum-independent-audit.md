# Independent audit of `SubsetSum.lean`

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:

- [`SubsetSum.lean`](../../formalization/PvsNpCertificates/SubsetSum.lean)
  (4096 lines, SHA-256 `25ee856e…3001fc100a`), at commit `7b46f7a`, clean
  working tree;
- its description in `docs/PROGRESS.md` (section "Subset Sum with binary
  numbers is NP-complete"), `docs/LEAN_VERIFICATION.md`, `docs/GUIDE.md`,
  `README.md`, and the header comment of the Lean file.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the languages `CnfSat`, `ThreeSat` and the formula code
`CnfS.encodeCnf` / `CnfS.decodeCnf` were audited earlier. I did not re-audit
them; I confirmed that this file uses those same constants.

## Plain-language summary

The file claims a Lean proof that Subset Sum (given a list of natural numbers
and a target: do the numbers at some of the positions add up to the target?)
is NP-complete when the numbers are written in binary. The kernel accepted
the file. What a human has to judge is whether the language is the textbook
problem, whether the numbers are really written in binary, whether the
reduction from 3-SAT does real work, and whether the NP verifier, which
contains no adder machine, can be fooled.

Outcome: **the theorems are as claimed and I found no flaw in them.**

- **The code is binary.** A number `n` takes between `size n + 2` and
  `2 · size n + 2` symbols, where `size n` is its number of binary digits;
  `2^20` takes 24 symbols. There is no unary component in the language, in
  the reduction's output (numbers of up to `3(m + |w| + 1)` bits, total length
  quadratic in `|w|`) or in the certificate bound (`4(|x| + 1)²` bits, a
  polynomial in the binary length).
- **The semantics is the textbook one**: a choice of positions, each used at
  most once.
- **The verifier is sound, and this does not rest on my reading of it.**
  `SSum.vOK_sound` is stated for every token list and every list of cells
  with no side condition, and `SSum.ssV_iff` identifies the machine's function
  with that predicate for every pair of bitstrings. I also failed to break it
  experimentally: no certificate was accepted for a no-instance in 1 114 095
  exhaustively enumerated pairs and 550 720 mutated near-honest certificates.
- **The reduction is the classical one and is computed correctly.** Its
  output equals my own independent implementation on all 32 767 bitstrings of
  length at most 14 and on 20 hand-built formulas, and my own Subset Sum
  decider on the decoded output agrees with my own 3-SAT decider in every
  case.

There is no defect of high or medium severity. Points a reader should know,
all about wording or tooling (section 8):

1. **The reduction never outputs a canonical code.** Every number it writes
   has fixed three-bit digits, so the target always ends in leading zeros. So
   the leniency "leading zeros are allowed" is used by the hardness proof.
   Hardness for a strict format (only strings `encodeSS xs t`) is not
   formalized. The Lean header says the rows are non-canonical; PROGRESS does
   not (D1).
2. The sentence "No binary arithmetic machine and no other new Turing machine
   was written" is true as meant but incomplete and easy to misread (D2).
3. PROGRESS cites `SSum.noCarry_sum_eq_iff` for the hardness proof; that
   theorem is not used by it (D3).
4. One sentence in `docs/GUIDE.md` ("The binary variants are not formalized")
   is now out of date (D4).
5. The replay tool checked 255 of the 256 axiom lines because its pattern
   does not match a theorem name containing a prime (D6). The missed line is
   benign.

This is classical material (Karp 1972). It says nothing about whether P = NP.

## Verification level

| Item | Level |
| --- | --- |
| The 256 theorems of `SubsetSum.lean` | kernel-checked (recompiled by me in about 10 s; output byte-identical to the stored evidence) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| A Boolean decider `subB` with `subB xs t = true ↔ SSum.HasSub xs t` for all `xs`, `t` | kernel-checked in scratch (axioms `propext`, `Classical.choice`, `Quot.sound`); not in the repository |
| 14 hand-built membership statements, 4 code strings, 13 decoder values on ill-formed strings, 3 code lengths (section 2) | kernel-checked in scratch (`decide +kernel`, through `subB_iff`) |
| `ssRed_not_canonical : ∀ w xs t, ssRed w ≠ encodeSS xs t` | kernel-checked in scratch (same three axioms); not in the repository |
| `bs.length + 2 ≤ (encNum bs).length` (lower bound on the code length) | kernel-checked in scratch |
| My re-derivation of the no-carry argument (section 3) and of the verifier (section 4) | informal argument; the formal counterparts are `SSum.red_correct`, `SSum.vOK_sound` |
| `ssRed w` against my own reduction, and my Subset Sum decider against my 3-SAT decider, on all 32 767 bitstrings of length ≤ 14 and 20 hand-built formulas; `ssV` against my own acceptance predicate on 2 066 032 pairs | numerical exploration by `#eval` with my own testers, not proof (the general statements are kernel-checked in the file) |
| Hardness for a strict code format (canonical codes only, no leading zeros, no trailing fragment) | informal only; **not formalized anywhere** |
| Unary Subset Sum is in P; other binary formats | not formalized; the documents say so |

I did not read tactic bodies line by line. I read the header, all
definitions, all statements, and the proofs of `un_red_digs`, `red_correct`,
`un_noCarry_getD`, `noCarry_sum_eq_iff`, `ssV_iff`, `vOK_sound`,
`vOK_complete`, `ssV_correct`, `ssRed_spec`, `ssRed_computable`, `ssRed_mem`,
the three `vm_V*_computable` terms and the seven headline proof terms.

Scratch files (outside the repository, session-local, not kept): `S1.lean`
(statements, `subB_iff`, instances, decoder values), `S2*.lean` (reduction
exploration), `S3*.lean` (verifier exploration), `S4.lean` (non-canonical
output). The essential contents are reproduced below so that they can be
rebuilt.

## 1. Exact statements

Printed by `#check` / `#print` in a scratch file importing the module:

```lean
def SSum.HasSub : List ℕ → ℕ → Prop := fun xs t => ∃ ys, ys.Sublist xs ∧ ys.sum = t
def SSum.encodeSS : List ℕ → ℕ → List Bool := fun xs t => encRows (List.map Nat.bits (t :: xs))
def SSum.decodeSS : List Bool → List ℕ × ℕ := fun w =>
  ((List.map bitsVal (ssRows w)).tail, (List.map bitsVal (ssRows w)).headD 0)
def SubsetSum : Language Bool := {w | HasSub (decodeSS w).1 (decodeSS w).2}
def ThreeSat : Language Bool :=
  {w | (∀ c ∈ CnfS.decodeCnf w, List.length c ≤ 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}

subsetSum_npComplete          : NPComplete SubsetSum
threeSat_reducible_subsetSum  : PolyTimeReducible ThreeSat SubsetSum
inNP_subsetSum                : InNP SubsetSum
npHard_subsetSum              : NPHard SubsetSum
pEqNP_iff_inP_subsetSum       : PEqNP ↔ InP SubsetSum
cnfSat_reducible_subsetSum    : PolyTimeReducible CnfSat SubsetSum
subsetSum_reducible_threeSat  : PolyTimeReducible SubsetSum ThreeSat

decodeSS_encodeSS      : ∀ xs t, decodeSS (encodeSS xs t) = (xs, t)
encodeSS_injective     : encodeSS xs t = encodeSS xs' t' → xs = xs' ∧ t = t'
encodeSS_mem_subsetSum : ∀ xs t, encodeSS xs t ∈ SubsetSum ↔ HasSub xs t
encRows_mem_subsetSum  : ∀ r R, encRows (r :: R) ∈ SubsetSum ↔ HasSub (List.map bitsVal R) (bitsVal r)
bitsVal_bits           : ∀ n, bitsVal n.bits = n
bitsVal_append_false   : ∀ l k, bitsVal (l ++ List.replicate k false) = bitsVal l
encNum_bits_length_le  : ∀ n, (encNum n.bits).length ≤ 2 * n.size + 2
hasSub_iff_multiset    : HasSub xs t ↔ ∃ s ≤ ↑xs, s.sum = t
hasSub_iff_finset      : HasSub xs t ↔ ∃ I : Finset (Fin xs.length), ∑ i ∈ I, xs.get i = t
hasSub_iff_mask        : HasSub xs t ↔ ∃ m, m.length = xs.length ∧
                           (List.map (·.1) (List.filter (·.2) (xs.zip m))).sum = t
noCarry_sum_eq_iff     : 1 < b → ∀ D T, (∀ d ∈ colSum D, d < b) → (∀ d ∈ T, d < b) →
  (colSum D).length = T.length → ((List.map (Nat.ofDigits b) D).sum = Nat.ofDigits b T ↔ colSum D = T)
un_noCarry_getD        : 1 < b → ∀ D T, (∀ i, (List.map (fun d => d.getD i 0) D).sum < b) → (∀ d ∈ T, d < b) →
  ((List.map (Nat.ofDigits b) D).sum = Nat.ofDigits b T ↔ ∀ i, (List.map (fun d => d.getD i 0) D).sum = T.getD i 0)
ofDigits_colSum        : ∀ b D, Nat.ofDigits b (colSum D) = (List.map (Nat.ofDigits b) D).sum
bitsVal_dig3           : ∀ ds, (∀ d ∈ ds, d < 8) → bitsVal (List.flatMap dig3 ds) = Nat.ofDigits 8 ds
red_correct            : ∀ L C, (∀ c ∈ C, ∀ l ∈ c, l.2 < L) →
  (HasSub (List.map bitsVal (redRows L C)).tail ((List.map bitsVal (redRows L C)).headD 0) ↔
    (∀ c ∈ C, List.length c ≤ 3) ∧ CnfS.Satisfiable C)
ssRed_spec             : ∀ w, ssRed w = encRows (redRows (w.length + 1) (CnfS.decodeCnf w))
ssRed_computable       : Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits ssRed)
ssRed_mem              : ∀ w, w ∈ ThreeSat ↔ ssRed w ∈ SubsetSum
ssV_iff                : ∀ x c, ssV (x, c) = true ↔ vOK (ssToks false x) (ssCells c)
ssV_computable         : Nonempty (Turing.TM2ComputableInPolyTime encodePair Computability.encodeBool ssV)
vOK_sound              : ∀ T K, vOK T K →
  HasSub (List.map bitsVal (ssGrp [] T)).tail ((List.map bitsVal (ssGrp [] T)).headD 0)
vOK_complete           : ∀ T, HasSub (List.map bitsVal (ssGrp [] T)).tail ((List.map bitsVal (ssGrp [] T)).headD 0) →
  ∃ K, K.length ≤ (T.length + 1) * (T.length + 1) ∧ vOK T K
ssV_correct            : ∀ x, x ∈ SubsetSum ↔
  ∃ c, c.length ≤ 4 * ((x.length + 1) * (x.length + 1)) ∧ ssV (x, c) = true
```

`NPComplete`, `NPHard`, `InNP`, `PolyTimeReducible`, `PEqNP` print as the
definitions of `Statement.lean` / `Reductions.lean`; `ThreeSat` is the
existing constant with `CnfS.decodeCnf`. Nothing is shadowed: every name
resolved without ambiguity, and the new names live in `PvsNpCertificates`
(`SubsetSum`, the seven theorems) or `PvsNpCertificates.SSum`. The seven
headline theorems have no hypotheses. `subsetSum_npComplete` depends on
`propext`, `Classical.choice`, `Quot.sound` only.

## 2. Is this really Subset Sum in binary?

### (a) Semantics

`HasSub xs t` asks for a `List.Sublist` of `xs` with sum `t`. A sub-list is a
choice of positions: `hasSub_iff_finset` restates it as a finite set of
indices `I : Finset (Fin xs.length)` with `∑ i ∈ I, xs.get i = t`, and
`hasSub_iff_mask` as a Boolean mask of the same length. So equal numbers at
two positions can both be used, and one position cannot be used twice. Zero
entries are allowed and harmless. Target `0` is always a yes-instance (empty
choice, `hasSub_zero`). The empty list has only the sum `0` (`hasSub_nil`).
This is the textbook problem for a list (multiset) of natural numbers.

### (b) The code is binary

The three tokens are a prefix code: `true` (bit 0), `false, true` (bit 1),
`false, false` (end of number). A number with bit row `bs` therefore takes
between `|bs| + 2` and `2|bs| + 2` symbols. The upper bound is
`encNum_bits_length_le`; the lower bound I proved in scratch
(`encNum_len_ge`). Measured `(n, length, 2·size n + 2)`:

```
(0,2,2) (1,4,4) (2,5,6) (3,6,6) (4,6,8) (7,8,8) (8,7,10) (255,18,18) (256,12,20)
(2^20,24,44) (2^20+1,25,44) (2^64−1,130,130) (2^64,68,132)
```

Kernel-checked: `(encNum (Nat.bits (2^20))).length = 24`,
`(encNum (Nat.bits (2^20 − 1))).length = 42`, and the instance
`[2^20, 2^20 + 5]` with target `2^21 + 5` has a code of 77 symbols and is a
member, while target `2^21 + 4` is not.

No hidden unary component:

- the language has no length or width field;
- the reduction writes each number with three bits per base-8 digit; the
  target has `3(m + L)` bits, a literal number at most that, a slack number
  `3(p + 1)` bits, where `m` is the number of clauses and `L = |w| + 1`.
  There are `2L + 2m` numbers, so the output has `O(|w|²)` symbols. Measured:
  `|w| = 104` gives 226 numbers, 39 802 symbols and a target of 337 bits;
  `|w| = 60` gives 14 352 symbols. (The 3-SAT input itself has unary variable
  indices; that is the source language's convention and does not make the
  output unary: the output values are about `8^(m + |w|)`.)
- the certificate bound `4(|x| + 1)²` is a polynomial in the length of the
  binary code. Measured honest certificates: 80 bits for a 29-symbol
  instance, 276 bits for the 77-symbol instance above.

### (c) Decoder, injectivity, ill-formed strings

`decodeSS_encodeSS` holds for all instances and gives `encodeSS_injective`.
Leading zeros do not change the value (`bitsVal_append_false`), so a number
has many codes; the canonical code `encodeSS` uses `Nat.bits` (no leading
zeros, `0` is the empty row). The image of `encodeSS` is not characterised by
a theorem; every bitstring is decoded. Kernel-checked decoder values
(`decide +kernel`):

| String | `decodeSS` |
| --- | --- |
| empty | `([], 0)` |
| `true, true, true` | `([], 0)` |
| `false` | `([], 0)` |
| `false, true` | `([], 0)` |
| `false, true, false` | `([], 0)` |
| `false, false` (= `encodeSS [] 0`) | `([], 0)` |
| `false, false, false` | `([], 0)` |
| `false, true, false, false` (= `encodeSS [] 1`) | `([], 1)`, not a member |
| code of `[1]`, target `1`, then the unfinished number `false, true, false, true` | `([1], 1)` |
| `encodeSS [] 1` then `true, true, false` | `([], 1)` |
| target `1` and number `1` written with leading zeros | `([1], 1)` |
| `false, false, false, true, false, false` | `([1], 0)` |

So: a string with no complete number is the instance `([], 0)`, a member
(this includes the empty string and every `true^k`); a string that ends
inside a number loses that number; a final single `false` is dropped. These
are the conventions the documents state.

### (d) Hand-built instances

With my own decider `subB` and `subB_iff` (kernel-checked), each of the
following is a kernel-checked statement about `SubsetSum`:

| Instance | Result |
| --- | --- |
| `[3,5,7]`, targets 12, 15 | members |
| `[3,5,7]`, targets 4, 16 | not members |
| `[2,2]`, target 4 | member |
| `[2]`, target 4 | not a member |
| `[]`, target 0 | member |
| `[]`, target 1 | not a member |
| `[0,0]`, target 0 | member |
| `[0,0]`, target 1 | not a member |
| `[1,2,4,8]`, every target below 16 | members |
| `[1,2,4,8]`, target 16 | not a member |

Also kernel-checked: the literal 29-symbol string of `encodeSS [3,5,7] 12`,
and `encodeSS [0,0] 0 = false^6`.

## 3. Is hardness genuine and correct?

### What the reduction outputs

`redDigs L C` (base 8, least significant digit first, `m = |C|`): the column
`m − 1 − j` belongs to clause `j`, the column `m + x` to variable `x < L`.

- target: digit 4 in every clause column, digit 1 in every variable column;
- for each `k < 2L` (in the order `2L − 1, …, 0`), the literal `elLit k`
  (variable `k / 2`, positive iff `k` is even): digit 1 in its variable
  column, and in the column of clause `c` the digit `cdig k c`, which is the
  number of occurrences of the literal in `c` if `|c| ≤ 3` and `0` otherwise;
- for each clause column `p`, two slack numbers with the digit 2 and the
  digit 1 in that column.

`redRows` writes every digit as three bits. `ssRed_spec` is a string equality
for every `w` with `L = |w| + 1`, which exceeds every variable index of
`decodeCnf w`.

### My re-derivation

*No carries.* Clause column of a clause with at most three literals: the
literal numbers contribute, summed over all `k`, exactly the number of
literal occurrences in the clause, at most 3 (each occurrence is counted in
one literal number, since all variables are below `L`); the slacks add at
most `1 + 2`. Maximum 6. A wide clause's column: at most 3. Variable column:
two literal numbers with digit 1, maximum 2. All column sums of any
sub-family are below 8, and the target digits are below 8, so a sub-family
sums to the target exactly when every column sum equals the target digit
(`un_noCarry_getD`).

*Variable columns.* Target digit 1 with two candidates: exactly one of the
literals `x`, `¬x` is selected for every `x < L`. This defines an assignment;
a clause containing both `x` and `¬x` gets a contribution from exactly one of
them. A variable that does not occur has two equal numbers, one of which is
chosen.

*Clause columns.* Let `s` be the number of occurrences in the clause of
selected (true) literals, `0 ≤ s ≤ 3`. The slacks can add 0, 1, 2 or 3. The
digit 4 is reachable iff `s ≥ 1`. Repeated literals only raise `s` within
the bound 3. An empty clause has `s = 0`; a wide clause has digit 0 in every
literal number; in both cases 4 is out of reach, which matches `ThreeSat`
(an empty clause is unsatisfiable, a wide clause is excluded by definition).

This is what `red_correct` states. `noCarry_sum_eq_iff` is stated correctly
(base above 1, all column sums and target digits below the base, equal
lengths), but **`red_correct` does not use it**: the proof (`un_red_digs`)
uses the digit-by-digit form `un_noCarry_getD`, which has no length
hypothesis. The header says so; PROGRESS cites the unused theorem (D3).

### Exploration (`#eval`, not proof)

My own implementation computes the numbers as naturals directly from
`decodeCnf w` (powers of 8, my own literal count) and writes my own string
with `3·digits` bits per number. Deciders: reachable-sum search with the
generic bounds `partial ≤ t ≤ partial + rest` (validated against the naive
recursion on all strings of length ≤ 4), and a truth-table 3-SAT test with
the width condition.

| Set | Count | String ≠ mine | Decoded ≠ mine | 3-SAT ≠ Subset Sum |
| --- | --- | --- | --- | --- |
| all bitstrings of length ≤ 14 | 32 767 (8312 satisfiable 3-CNF; 128 with a wide clause; up to 58 numbers) | 0 | 0 | 0 |
| 20 hand-built formulas via `encodeCnf` | 20 | 0 | 0 | 0 |

The hand-built set contains: the empty formula; an empty clause; `x`;
`x ∧ ¬x`; a tautological clause, alone and beside an unsatisfiable pair; a
literal repeated two and three times, also with its negation; a clause of
four literals (distinct and repeated); variables 5 and 7 only; all eight
sign patterns on three variables (unsatisfiable, 226 numbers) and seven of
them (satisfiable); two unsatisfiable and one satisfiable 2-CNF; a
satisfiable formula with an empty clause appended; a three-literal clause
with two, and with three, literals forced false.

### The output is never a canonical code

Kernel-checked in scratch:

```lean
theorem ssRed_not_canonical (w : List Bool) (xs : List ℕ) (t : ℕ) : ssRed w ≠ encodeSS xs t
```

Reason: the target row ends with the digit 1 of the variable `|w|`, written
`true, false, false`, and `Nat.bits` never ends in `false`. For example
`ssRed [] ` is the 18-symbol string of three rows `1,0,0`, while
`encodeSS [1,1] 1` has 12 symbols. So the hardness theorem uses the
convention that leading zeros are allowed. Hardness for the strict language
of canonical codes is true by an easy informal clean-up (strip the leading
zeros of every row) but is **not formalized**, and that clean-up is not a
one-pass finite-state map.

## 4. Is the NP verifier sound?

### What is proved

`inNP_subsetSum` supplies the verifier `ssV`, the polynomial
`4 (X + 1)(X + 1)`, `ssV_computable` and `ssV_correct`. `ssV_correct` has no
hypothesis. Its soundness direction is

```
ssV (x, c) = true  →(ssV_iff)  vOK (ssToks false x) (ssCells c)  →(vOK_sound)  x ∈ SubsetSum
```

`ssV_iff` holds for every pair of bitstrings and `vOK_sound` for **every**
token list `T` and **every** cell list `K`, with the conclusion about
`ssGrp [] T`, which for `T = ssToks false x` is by definition the row list
used by `decodeSS x`. There is no well-formedness hypothesis on the
certificate anywhere. So soundness is settled by the kernel; no cleverly
malformed certificate can exist. `ssCells` drops an incomplete last group of
bits.

### My reading of `vOK`

A cell is `(a, b, q, r)`. `a = b = false` closes a row and its `q` is the
selection bit of the next row; `a = false, b = true` is padding; `a = true`
carries the number bit `b`.

1. `st1 K <+: T` and the rest of `T` has no end-of-number token: the
   non-padding cells of the certificate rows spell exactly the complete
   numbers of the instance, in order, with the same number of rows.
2. The finite-state run of `v2δ` on `K` writes no error: the certificate ends
   just after a row end (or is empty); padding never precedes a number bit in
   a row; in every row after the first `q = r + (s ? x : 0)` bit by bit with
   a carry starting at 0 and required to be 0 at the row end; the last row
   has `r = 0`; if there is only the first row, its number is 0.
3. `sR true K <+: sL true K`: the `q` row of row 1 is the padded target, and
   the `q` row of row `i + 1` is the `r` row of row `i`. The row ends are
   part of the compared streams, so all rows have the same width.

Hence with a common width `W`: target `= q₁`, `qᵢ = rᵢ + sᵢ xᵢ` as exact
`W`-bit equalities, `rᵢ = qᵢ₊₁`, `r_last = 0`, so the target is the sum of
the selected numbers. The selection bit is held in the state for the whole
row, so it cannot change inside a row. The empty certificate is accepted
exactly when the instance has no complete number, which is the member
`([], 0)`.

### Attempts to break it (`#eval`, not proof)

I wrote my own acceptance predicate `myAcc` from the description above (rows
split at closing cells, values as naturals) and my own certificate builder.

| Experiment | Pairs | Accepted | Accepted for a no-instance | `ssV ≠ myAcc` |
| --- | --- | --- | --- | --- |
| all `x` of length ≤ 7 × all `c` of length 0, 4, 8, 12 | 1 114 095 | 5367 | 0 | 0 |
| all `x` of length ≤ 4 × all `c` of length ≤ 12 (incomplete last cell) | 253 921 | – | 0 | 0 |
| 10 no-instances: near-honest certificates (every selection mask, two widths, sums reduced mod `2^W`, offsets 0–3), with every one-bit and two-bit flip | 550 720 | 0 | 0 | 0 |
| 5 yes-instances: honest-shaped certificates for every mask, two widths, with every one-bit and two-bit flip | 147 296 | 1318 | – | 0 |

In the second row, dropping the incomplete last cell never changed the
answer. Of the 255 strings of length ≤ 7, 207 are members and 163 have an
accepted certificate of at most 12 bits (the others need longer ones).

Named attacks on the no-instance `[2,3]` with target 1, all rejected: both
numbers selected with sums mod 4 (carry out of the top bit); a wrong sum in
one row; last row with `r ≠ 0`; padding before a number bit (shifted value);
a narrower row; a missing row; an extra row; the certificate of another
instance; cells after the last row; the empty certificate.

For 26 instances, the certificates built by my own builder at widths
`W`, `W + 1`, `W + 3` (`W` = longest row) are accepted for as many
selection masks as there are solutions (for example 3 for `[5,5,5]` with
target 10, 4 for `[0,0]` with target 0), and for none on the no-instances.

### Completeness and the bound

`vOK_complete` takes the honest certificate `certCells` at width `|T|` (the
number of tokens), with at most `(|T| + 1)²` cells; `ssV_correct` turns this
into `4(|x| + 1)²` bits using `|T| ≤ |x|`. The header's remark that the
width of the longest row suffices is true (my builder's certificates at that
width are accepted) but is not what the formal proof uses (D5).

## 5. The corollaries

```lean
theorem cnfSat_reducible_subsetSum : PolyTimeReducible CnfSat SubsetSum :=
  npHard_subsetSum CnfSat inNP_cnfSat
theorem subsetSum_reducible_threeSat : PolyTimeReducible SubsetSum ThreeSat :=
  npHard_threeSat SubsetSum inNP_subsetSum
```

Both are instances of NP-hardness and pass through the generic chain; they
are not gadget reductions. The header says so. `npHard_subsetSum` is
`npHard_of_reducible npHard_threeSat threeSat_reducible_subsetSum`;
`pEqNP_iff_inP_subsetSum` is `pEqNP_iff_npComplete_inP subsetSum_npComplete`.

## 6. Hole search

Text search of the file for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `partial`, `decreasing_by`, `termination_by`,
`private`, `local`, `scoped`, `#eval`, `import all`, `attribute`,
`irreducible`: no occurrence in code (the word "partial" occurs once in the
header prose). The only attribute is `@[expose] public section`. Instances:
`rt_fintype`, `rs_fintype`, `wm_fintype` and `rt_tagCode`, all on inductive
types defined in this file. `decide` is used on finite case splits;
`decide +kernel` only in six small `example`s (which have no axiom line and
prove nothing that is used). Imports: `PvsNpCertificates.SetCover`,
`Mathlib.Data.Nat.Digits.Defs`, `Mathlib.Tactic`.

No `FinTM2` machine is defined in the file. `ssV_computable` and
`ssRed_computable` are compositions of machines proved earlier.

## 7. Recompilation and axiom lines

```
cd formalization && ./lakew env lean PvsNpCertificates/SubsetSum.lean
```

Exit code 0, no warnings, 256 output lines, byte-identical to
[`replay-SubsetSum.txt`](../../formalization/evidence/replay-SubsetSum.txt).
The file has 256 theorems and 256 `#print axioms` lines, one per theorem, no
duplicate and none missing, so every theorem named in the documents has a
line. Every line lists a subset of `propext`, `Classical.choice`,
`Quot.sound`.

**256 lines against 255 checks.** The replay tool
(`scripts/verify_lean_certificates.py`) collects names with the pattern
`^#print axioms ([A-Za-z0-9_.]+)$`. The file contains the theorem
`SSum.rm_abs_lit'`; the prime is not in the character class, so line 4079 is
not collected and its axiom list is not compared with the allowed set. Lean
still printed it (evidence line 241: `depends on axioms: [propext]`), and a
hole in it would still have produced a warning, which the tool rejects. So
nothing is wrong with the result; the tool has a small gap (D6). This is the
only primed name on an axiom line in the repository.

## 8. Defects and document sentences

**D1 (low to medium, PROGRESS and GUIDE; omission).** PROGRESS says "Leading
zeros are allowed and irrelevant" but not that the hardness proof depends on
this. Suggested addition after "Other binary formats, and translations
between formats, are not formalized.":

> The reduction writes every number with fixed three-bit digits, so its
> output always has leading zeros and is never a canonical code
> `encodeSS xs t`. Hardness for a strict format that admits only canonical
> codes is not formalized.

GUIDE caveat, replacement: "One particular binary format (little-endian,
target first, leading zeros allowed and used by the reduction); other
formats and a strict canonical format are not formalized."

**D2 (low, PROGRESS; incomplete and easy to misread).** "No binary arithmetic
machine and no other new Turing machine was written; the file runs new
transition tables on the existing transducer, counter, repetition and
reversal machines." It is true that no machine is defined. But the list
omits the lockstep comparison machine (`LTSRone.zipComputable`), the padding
machine (`Universal.padPoly`), the scan (`anyComputableInPolyTime`) and the
combination of tests (`bothComputableInPolyTime`), and "no binary arithmetic
machine" can be read as "no machine does binary arithmetic", whereas the
table `v2δ` is a serial full-adder check. Replacement:

> No new Turing machine is defined. The verifier and the reduction are
> compositions of machines proved earlier (the generic finite-state
> transducer, padding, the lockstep comparison machine, the scan for an
> error symbol, the repetition round of `Clique.lean`, the counter machine of
> `CnfSat.lean`, reversal), run on six new finite-state transition tables
> (`pkδ`, `s1δ`, `v2δ`, `s3δ`, `rdδ`, `wδ`). Binary addition is never
> computed by a machine; it is checked: the certificate contains every
> partial sum, and `v2δ` checks each addition bit by bit with a carry.

**D3 (low, PROGRESS; citation).** "arranged so that no addition carries
(`SSum.noCarry_sum_eq_iff`, `SSum.red_correct`, …)". `noCarry_sum_eq_iff` is
correct but unused; `red_correct` rests on `SSum.un_noCarry_getD`.
Replacement: "(`SSum.un_noCarry_getD`, with the list form
`SSum.noCarry_sum_eq_iff` stated for reference; `SSum.red_correct`, …)".

**D4 (low, GUIDE, limits list; out of date).** "The NP-completeness results
use unary indices and decoders that accept every bitstring. The binary
variants are not formalized." Replacement:

> The NP-completeness results use decoders that accept every bitstring and,
> except for Subset Sum, unary indices and numbers. Binary variants of the
> other problems are not formalized.

Outside the assigned documents, `docs/RESEARCH_DIRECTION.md` (list of
unformalized items) still names Subset Sum as a further Karp reduction to
do; it should be removed from that list.

**D5 (low, Lean header; imprecise).** (i) "the reduction writes numbers with
`3 (|C| + L)` bits": this is the target; the other numbers have fewer.
Replacement: "with at most `3 (|C| + L)` bits". (ii) "The partial sums are
at most the target, so rows as wide as the longest row of the instance
suffice": true, but the formal certificate of `vOK_complete` has width
`|T|`, the number of tokens. Suggested addition: "(the formal proof takes
the width `|T|`, which is simpler and still quadratic)".

**D6 (low, tooling).** `scripts/verify_lean_certificates.py`: the pattern
`[A-Za-z0-9_.]+` skips names with a prime (and any non-ASCII name). Suggested
pattern: `^#print axioms (\S+)$`. Alternatively rename `rm_abs_lit'`. The
evidence line for it is present and lists only `propext`.

**D7 (status line).** PROGRESS: "not yet independently audited" can be
replaced by "independently audited" with a link to this report.

**Checked and found adequate.**

- The unary remark. PROGRESS: "with numbers in unary, Subset Sum is solvable
  in polynomial time by dynamic programming … That remark is not
  formalized." The header says "NOT formalized here". Clearly marked.
- "What is formalized is that the code of a number `n` has length at most
  `2 * Nat.size n + 2`": exact.
- The description of the code, the target-first order, dropped trailing
  fragments, the instance `([], 0)` for a string with no complete number,
  and "The token code, the target-first order and the little-endian order
  were chosen for the convenience of the reduction and of the verifier":
  accurate and candid.
- "an empty clause or a clause with more than three literals gives a
  no-instance": exact.
- `docs/LEAN_VERIFICATION.md` names `SubsetSum`, `subsetSum_npComplete`,
  `threeSat_reducible_subsetSum`, `SSum.red_correct`, `SSum.ssV_correct`,
  `SSum.encodeSS_mem_subsetSum`: all exist with the stated meaning and all
  theorems among them have an axiom line.
- README: "Subset Sum with numbers in binary is NP-complete": exact, for
  this code.

## Non-standard conventions and my judgement

- Little-endian numbers, target first, a three-token prefix code in which
  bit 0 is one symbol and bit 1 two symbols. Unusual but a genuine binary
  positional code; length is linear in the number of bits.
- Leading zeros allowed; the canonical code is not what the reduction
  emits (D1).
- Total decoder; a string with no complete number is the yes-instance
  `([], 0)`; trailing fragments are dropped. Harmless for NP-completeness of
  this language; a strict language is not formalized.
- "3-SAT" is the repository's `ThreeSat` (at most three literals, unary
  variable indices).

None of these weakens the theorem as stated. They limit what it says about
other formats, and the documents say that no translation is proved.

## Unresolved steps and next obligations

1. Hardness for canonical codes only: either a reduction that strips leading
   zeros, or a `StrictGraphs`-style argument. Not formalized. A first step
   would be `ssRed_not_canonical` (above) added to the file as a sanity lemma
   so that the limitation is recorded in Lean.
2. Unary Subset Sum in P (dynamic programming): not formalized; would make
   the "binary matters" remark a theorem.
3. Other binary formats (big-endian, width field) and translations: not
   formalized.
4. Fix the replay pattern (D6).

## Scope and outcome of this review

Performed: exact statements; semantic reading of every definition; kernel-
checked scratch decider, instances, decoder values, code lengths and the
non-canonicity theorem; independent re-derivation of the reduction and of the
verifier; `#eval` comparison of the reduction with my own implementation on
32 787 inputs and of the verifier with my own predicate on about two million
pairs; hole search; recompilation and comparison with the evidence; the
255/256 discrepancy explained; document sentences compared with the
statements.

Not performed: line-by-line reading of tactic proofs (kernel-checked); a
re-audit of the imported machines (`transducerComputable`, `zipComputable`,
`round_computable`, `absComputable`, `revComputable`, `padPoly`), which
earlier reports cover; `lakew build` and the replay script (not permitted in
this review).

Verdict: **accepted. No high or medium defect.** The language is Subset Sum
with binary numbers under an unusual but honest code; the reduction from
3-SAT is the classical base-8 construction and is computed exactly as
specified; the verifier's soundness is a kernel-checked statement with no
side conditions. Recommended document changes: D1 to D4 and D7; tooling:
D6.
