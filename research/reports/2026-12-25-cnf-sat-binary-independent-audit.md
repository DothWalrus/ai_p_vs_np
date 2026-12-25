# Independent audit of `CnfSatBin.lean`

Date: 2026-12-25. Reviewer: independent adversarial agent. Scope:

- [`CnfSatBin.lean`](../../formalization/PvsNpCertificates/CnfSatBin.lean)
  (3464 lines, 216 theorems, SHA-256 `7df1b877…49c403312`), added in commit
  `6e2db2c`; the documents were read at commit `cfd8ddd` and checked again
  at `20e91a8`, which did not change the sentences about this file;
- its description in `docs/PROGRESS.md` (section "CNF-SAT with binary variable
  indices is NP-complete"), `docs/GUIDE.md`, `docs/LEAN_VERIFICATION.md`,
  `README.md`, and the header comment of the Lean file;
- sentences elsewhere that the file makes out of date.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the languages `CnfSat`, `ThreeSat`, the semantics
`CnfS.Satisfiable`, the token code and the tokeniser of `SubsetSum.lean`
and the round of `Clique.lean` were audited earlier. I did not re-audit
them; I confirmed that this file uses those same constants.

## Plain-language summary

The earlier satisfiability results of this repository write the index of a
variable in unary: variable 5 is five marks. The file under audit claims a
Lean proof that satisfiability of CNF formulas stays NP-complete when the
indices are written in binary, and likewise for formulas with at most three
literals in a clause. The kernel accepted the file. What a reader has to
judge is whether the indices are really binary, whether the easy hardness
proof is honest, and whether the new NP verifier can be fooled.

Outcome: **the theorems are as claimed and I found no flaw in them.**

- **The code is binary.** A literal with the index `v` takes between
  `size v + 3` and `2 · size v + 4` symbols, where `size v` is the number of
  binary digits of `v`; the index `2^64` takes 69 or 70 symbols. The instance
  format has no unary part and no length field. Decoding inverts encoding for
  every formula, and the canonical code is injective.
- **Leading zeros are harmless.** The decoded formula depends on a numeral
  only through its value. `x₁ ∧ ¬x₁` written with two different numerals of
  the index 1 is not a member, in every variant I tried.
- **Hardness is a renaming, and the documents say so.** The reduction
  rewrites a unary index of `x` marks as `x` one bits, which is the binary
  numeral of `2^x − 1`. This is a legitimate many-one reduction, correct for
  every bitstring. It compresses nothing: on the code of a formula its
  output is never shorter than its input, and it uses only numerals of the
  form `11…1`. The hardness half of the theorem therefore carries no
  information beyond the unary theorem; the new content is membership in NP
  for the short binary instances.
- **The verifier is sound, and this does not rest on my reading of it.**
  `CBin.certOK_sound` is stated for every list of tokens and every list of
  certificate cells with no side condition, and `CBin.bV_iff` identifies the
  machine's function with that predicate for every pair of bitstrings. I also
  failed to break it by experiment: no certificate was accepted for an
  unsatisfiable formula in about 10.8 million exhaustively enumerated or
  mutated pairs of an instance and a certificate, and the verifier agreed
  with my own acceptance predicate on every pair on which I compared them
  (about 10.7 million; about 8 million of these were evaluated through the
  machine-free predicate that `CBin.bV_iff` identifies with the verifier).

There is no defect of high or medium severity. Four points of low severity,
all about wording (section 9):

1. A size example in PROGRESS and in the Lean header speaks of "the single
   literal" where the numbers are those of a one-clause formula (D1).
2. One convention is not stated: an empty row is never dropped. The string
   `false, false` is the formula with one empty clause and is not a member,
   and `false, false` appended to a canonical code makes it a non-member
   (D2).
3. The list "Not proved" does not name a reduction that writes the index `x`
   as the numeral of `x`; the reduction of the file writes `x` one bits, so
   hardness for consecutively numbered variables is not a separate theorem.
   The list also says that the numbers of "the other problems" remain unary,
   although Subset Sum is binary (D3).
4. Four sentences elsewhere are out of date or lack a pointer (D4).

This is classical material (Cook 1971, Levin 1973). It says nothing about
whether P = NP.

## Verification level

| Item | Level |
| --- | --- |
| The 216 theorems of `CnfSatBin.lean` | kernel-checked (recompiled by me in 11 s; output byte-identical to the stored evidence) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| A Boolean decider `satB` with `satB f = true ↔ CnfS.Satisfiable f` for every formula | kernel-checked in scratch (axioms `propext`, `Quot.sound`); not in the repository |
| 23 decoder values, one encoder value and 35 membership statements on hand-written bitstrings and hand-built formulas, 6 code lengths (section 2) | kernel-checked in scratch (`decide +kernel`, through `satB_iff`) |
| `Nat.size l.2 + 3 ≤ (SSum.encNum (CBin.litRow l)).length` (lower bound on the code of a literal) | kernel-checked in scratch |
| `rowsCnf_value_only`: two lists of rows that agree row by row in emptiness, sign and value of the numeral decode to the same formula | kernel-checked in scratch (no axioms) |
| `bV_sound : bV (x, c) = true → x ∈ CnfSatBin` and `bV_reject : x ∉ CnfSatBin → bV (x, c) = false`, for all `x`, `c` | kernel-checked in scratch (one line each from `bV_iff` and `certOK_sound`) |
| `u2b_indices`: every index of `decodeCnfB (u2b w)` has the form `2 ^ x − 1` | kernel-checked in scratch |
| My re-derivation of the reduction (section 3) and of the verifier (section 4) | informal argument; the formal counterparts are `CBin.u2b_spec`, `CBin.sat_rename`, `CBin.certOK_sound` |
| `u2b` against my own reduction and my own decoders and deciders on all 1 048 575 bitstrings of length ≤ 19, 24 hand-built and 20 000 pseudo-random formulas; the binary decoder, encoder and width automaton against mine on all 524 287 bitstrings of length ≤ 18 and 20 000 pseudo-random formulas; the verifier (`bV`, and for about 8 million pairs the Boolean form of `certOK`) against my own acceptance predicate on about 10.7 million pairs | numerical exploration by `#eval` with my own testers, not proof (the general statements are kernel-checked in the file) |
| A strict format (canonical codes only), other binary formats, a translation from binary to unary codes, hardness for consecutively numbered variables, exactly three literals | not formalized; the documents say so, except for the fourth item (D3) |

I did not read tactic bodies line by line. I read the header, all 71
definitions and instances, all statements, and the proofs of `bh_run`,
`u2b_spec`, `sat_rename`, `bw_fold`, `bVA_iff`, `sel_spec`, `cmp_spec`,
`bp_parse`, `bq_chain`, `bs_pw_val`, `bs_eval`, `certOK_sound`, `bc_blkLe`,
`bc_len`, `certOK_complete`, `bV_iff`, `bV_correct`, the three
`ma_V*_computable` terms and the thirteen headline proof terms.

Scratch files (outside the repository, session-local, not kept): `S1.lean`
(statements), `S2.lean` (decider, decoder values, membership), `S3*.lean`
(reduction and code), `S4*.lean` (verifier), `S5.lean` (one-line soundness,
value-only lemma), `S6.lean`, `S7.lean` (lengths, the cell table). The
essential contents are reproduced below so that they can be rebuilt. No
sub-agent was used.

## 1. Exact statements

Printed by `#check` / `#print` with full names in a scratch file importing
the whole project:

```lean
def CnfSatBin   : Language Bool := {w | CnfS.Satisfiable (CBin.decodeCnfB w)}
def Width3Bin   : Language Bool := {w | ∀ c ∈ CBin.decodeCnfB w, List.length c ≤ 3}
def ThreeSatBin : Language Bool :=
  {w | (∀ c ∈ CBin.decodeCnfB w, List.length c ≤ 3) ∧ CnfS.Satisfiable (CBin.decodeCnfB w)}
def CBin.decodeCnfB : List Bool → CnfS.Cnf := fun w => rowsCnf [] (SSum.ssRows w)
def CBin.encodeCnfB : CnfS.Cnf → List Bool := fun f => SSum.encRows (cnfRows f)
def CBin.litRow     : CnfS.Lit → List Bool := fun l => l.1 :: l.2.bits
def CBin.renCnf     : CnfS.Cnf → CnfS.Cnf := fun f => List.map (List.map fun l => (l.1, 2 ^ l.2 - 1)) f

cnfSat_reducible_cnfSatBin     : PolyTimeReducible CnfSat CnfSatBin
inNP_cnfSatBin                 : InNP CnfSatBin
npHard_cnfSatBin               : NPHard CnfSatBin
cnfSatBin_npComplete           : NPComplete CnfSatBin
pEqNP_iff_inP_cnfSatBin        : PEqNP ↔ InP CnfSatBin
cnfSatBin_reducible_cnfSat     : PolyTimeReducible CnfSatBin CnfSat
inP_width3Bin                  : InP Width3Bin
threeSatBin_eq                 : ThreeSatBin = Width3Bin ⊓ CnfSatBin
threeSat_reducible_threeSatBin : PolyTimeReducible ThreeSat ThreeSatBin
inNP_threeSatBin               : InNP ThreeSatBin
npHard_threeSatBin             : NPHard ThreeSatBin
threeSatBin_npComplete         : NPComplete ThreeSatBin
pEqNP_iff_inP_threeSatBin      : PEqNP ↔ InP ThreeSatBin

CBin.decodeCnfB_encodeCnfB    : ∀ f, decodeCnfB (encodeCnfB f) = f
CBin.encodeCnfB_injective     : Function.Injective encodeCnfB
CBin.encodeCnfB_mem_cnfSatBin : ∀ f, encodeCnfB f ∈ CnfSatBin ↔ CnfS.Satisfiable f
CBin.encLitB_length_le        : ∀ l, (SSum.encNum (litRow l)).length ≤ 2 * l.2.size + 4
CBin.bf_decode_var_lt         : ∀ w, ∀ c ∈ decodeCnfB w, ∀ l ∈ c, l.2 < 2 ^ w.length
CBin.bf_unit_two_pow_length   : ∀ s k, (encodeCnfB [[(s, 2 ^ k)]]).length ≤ 2 * k + 8 ∧
                                  (CnfS.encodeCnf [[(s, 2 ^ k)]]).length = 2 ^ k + 4
CBin.u2b_spec      : ∀ w, decodeCnfB (u2b w) = renCnf (CnfS.decodeCnf w)
CBin.u2b_encodeCnf : ∀ f, u2b (CnfS.encodeCnf f) = encodeCnfB (renCnf f)
CBin.u2b_length_le : ∀ w, (u2b w).length ≤ 2 * w.length
CBin.sat_rename    : ∀ g, Function.Injective g → ∀ f,
  CnfS.Satisfiable (List.map (List.map fun l => (l.1, g l.2)) f) ↔ CnfS.Satisfiable f
CBin.u2b_mem       : ∀ w, w ∈ CnfSat ↔ u2b w ∈ CnfSatBin
CBin.u2b_computable : Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits u2b)

def CBin.certOK : List (Option Bool) → List CK → Prop := fun T K =>
  (strip K <+: T ∧ ∀ u ∈ List.drop (strip K).length T, u ≠ none) ∧
    (Universal.trRun bδ bFin bInit K).any id = false ∧
      cmpS none (selAll K) (dropBlk (selAll K)) = true
CBin.bV_iff          : ∀ x c, bV (x, c) = true ↔ certOK (SSum.ssToks false x) (List.map kd (SSum.ssCells c))
CBin.certOK_sound    : ∀ (T : List (Option Bool)) (K : List CK), certOK T K →
  CnfS.Satisfiable (rowsCnf [] (SSum.ssGrp [] T))
CBin.certOK_complete : ∀ T, CnfS.Satisfiable (rowsCnf [] (SSum.ssGrp [] T)) →
  ∃ K, K.length ≤ 2 * ((T.length + 1) * (T.length + 1)) ∧ certOK T K
CBin.bV_correct      : ∀ x, x ∈ CnfSatBin ↔
  ∃ c, c.length ≤ 8 * ((x.length + 1) * (x.length + 1)) ∧ bV (x, c) = true
CBin.bV_computable   : Nonempty (Turing.TM2ComputableInPolyTime encodePair Computability.encodeBool bV)
```

`InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`, `NPComplete` print as
the definitions of `Statement.lean` and of the reductions file; `CnfSat`,
`ThreeSat` and `CnfS.Satisfiable` are the existing constants. Nothing is
shadowed: every short name resolved without ambiguity, and the new names
live in `PvsNpCertificates` (three languages, thirteen theorems) or in
`PvsNpCertificates.CBin`. The thirteen headline theorems have no hypotheses.
`cnfSatBin_npComplete` and `threeSatBin_npComplete` depend on `propext`,
`Classical.choice`, `Quot.sound` only. The examples `bV_accepts_example`,
`tampered_passes_two_tests` and `bV_rejects_tampered` are stated as in the
header and are proved by `decide +kernel` on small terms.

## 2. Is this CNF satisfiability with binary indices?

### (a) The format

A formula is a list of rows of bits. Rows are written with the token code of
`SubsetSum.lean`: bit 0 is `true`, bit 1 is `false, true`, the end of a row
is `false, false`. A row `s :: bs` is the literal with the sign `s` (`true`
positive) and the index `SSum.bitsVal bs`, the value of `bs` read least
significant bit first. The empty row closes a clause. The semantics is that
of `CnfSat.lean`: `∃ σ : ℕ → Bool`, every clause contains a literal
`(s, v)` with `σ v = s`.

This is a positional binary code. Measured lengths of the code of a literal
(index; positive; negative; `size + 3`; `2 · size + 4`):

```
(0; 4; 3; 3; 4)  (1; 6; 5; 4; 6)  (2; 7; 6; 5; 8)  (3; 8; 7; 5; 8)  (7; 10; 9; 6; 10)
(8; 9; 8; 7; 12)  (255; 20; 19; 11; 20)  (256; 14; 13; 12; 22)  (2^20 − 1; 44; 43; 23; 44)
(2^20; 26; 25; 24; 46)  (2^64 − 1; 132; 131; 67; 132)  (2^64; 70; 69; 68; 134)
```

The upper bound is `CBin.encLitB_length_le`; the lower bound `size + 3` I
proved in scratch. Kernel-checked: the code of `x_{2^20} ∧ ¬x_{2^20}` has 55
symbols and is not a member; `x_{2^20} ∧ ¬x_{2^20 + 1}` is a member; the
unary code of `x_{2^12} ∧ ¬x_{2^12}` already has 8200 symbols.

No hidden unary component in the instance format: there is no length field,
no width field and no count; a row is a sign bit and digits. Unary notation
does occur in two other places, and the documents say so in both cases: the
outputs of the hardness reduction use only numerals `11…1` (section 3), and
the certificate of the verifier carries identifiers in unary (section 4).
Neither affects the language. The certificate bound `8(|x| + 1)²` is a
polynomial in the length of the binary code, not in the values of the
indices.

### (b) Decoder, injectivity, leading zeros

`CBin.decodeCnfB_encodeCnfB` holds for every formula and gives
`CBin.encodeCnfB_injective`. The canonical code writes `Nat.bits v`, without
leading zeros; the index 0 has no digits. The decoder is total and accepts
leading zeros (zero bits at the end of a row). The decoded formula depends
on a numeral only through its value: this is the definition of `rowsCnf`,
which uses `bitsVal bs` and nothing else of `bs`; I stated it as
`rowsCnf_value_only` in scratch, and `CBin.rowsCnf_leading_zeros` is the
special case of one padded row. So two numerals of one index are the same
variable.

Kernel-checked decoder values on bitstrings written by hand (`T` = `true`,
`F` = `false`; my grouping by spaces):

| String | `decodeCnfB` |
| --- | --- |
| empty | `[]` |
| `T T T` (three zero bits, no end of row) | `[]` |
| `F` | `[]` |
| `F T` | `[]` |
| `F F` | `[[]]` |
| `F F F` | `[[]]` |
| `F F  F F` | `[[], []]` |
| `F T  F F` (the row of `x₀`, clause not closed) | `[]` |
| `F T  F F  F F` | `[[(true, 0)]]` |
| `T  F F  F F` | `[[(false, 0)]]` |
| `F T  F T  F F  F F  T  F T  F F  F F` (= `encodeCnfB` of `x₁ ∧ ¬x₁`) | `[[(true, 1)], [(false, 1)]]` |
| the same with the second index written `1 0` | `[[(true, 1)], [(false, 1)]]` |
| the indices written `1 0 0` and `1 0` | `[[(true, 1)], [(false, 1)]]` |
| `x₀ ∧ ¬x₀` with the numerals "empty" and `0 0` | `[[(true, 0)], [(false, 0)]]` |
| `x₂ ∧ ¬x₂` with the numerals `0 1` and `0 1 0` | `[[(true, 2)], [(false, 2)]]` |
| `F T  F T  F T  F F  F F` (sign 1, digits `1 1`) | `[[(true, 3)]]` |
| code of `x₁`, then the unfinished row `T  F T  T` | `[[(true, 1)]]` |
| code of `x₁`, then the row of `¬x₁` without an empty row | `[[(true, 1)]]` |
| the same followed by `F F` | `[[(true, 1)], [(false, 1)]]` |
| code of `x₁`, then `F` | `[[(true, 1)]]` |
| code of `x₁`, then `T` | `[[(true, 1)]]` |
| code of `x₁`, then `F F` | `[[(true, 1)], []]` |
| `F T  F T  F F  T  T  F T  F F  F F` | `[[(true, 1), (false, 2)]]` |

So: a string with no complete row is the empty formula, a member (this
includes the empty string and every `true^k`); bits after the last complete
row are dropped; the literals of a last clause that is not closed are
dropped. These are the conventions the documents state. One convention the
documents do not state: **an empty row is never dropped**. `false, false`
alone is the formula with one empty clause, and `false, false` appended to a
canonical code adds an empty clause; after a string that ends at the end of
a row it closes the clause that is being read (D2).

### (c) Membership of hand-built instances

With my own decider `satB` and `satB_iff` (kernel-checked), each line is a
kernel-checked statement about `CnfSatBin` or `ThreeSatBin`:

| Instance | Result |
| --- | --- |
| empty string; `T T T`; `F`; `F T`; `F T F F`; `F T F F F F` | members |
| `F F` | not a member |
| `x₁ ∧ ¬x₁`: canonical; second index `1 0`; indices `1 0 0` and `1 0` | not members |
| `x₀ ∧ ¬x₀` with the numerals "empty" and `0 0` | not a member |
| `x₂ ∧ ¬x₂` with the numerals `0 1` and `0 1 0` | not a member |
| `x₁ ∧ ¬x₂`; `x₁ ∧ ¬x₃`; `x₀ ∧ ¬x₁` | members |
| code of `x₁` followed by an unfinished row; by the unclosed literal `¬x₁`; by `F` | members |
| code of `x₁` and the unclosed literal `¬x₁`, then `F F`; code of `x₁`, then `F F` | not members |
| `x₁ ∧ ¬x₁` followed by `T T` | not a member |
| `x₁ ∨ ¬x₁` | member |
| the four clauses over `x₁, x₂` with all sign patterns; three of them | not a member; member |
| `x_{2^20} ∧ ¬x_{2^20}`; `x_{2^20} ∧ ¬x_{2^20 + 1}` | not a member; member |
| `ThreeSatBin`: the empty string; a clause of three literals; of four | member; member; not |
| `ThreeSatBin`: a clause of three equal literals; of four equal literals | member; not |
| `ThreeSatBin`: `x₀ ∧ (x₅ ∨ ¬x₅)`; the same with an empty clause | member; not |
| `ThreeSatBin`: `x₁`, then four literals in a clause that is not closed; the same closed | member; not |

### (d) Exploration of the code (`#eval`, not proof)

My own tokeniser, grouping, value function (a sum of powers of two),
encoder and truth-table decider, written without the file's functions.

| Set | Count | Mismatches |
| --- | --- | --- |
| all bitstrings of length ≤ 18: `decodeCnfB`, `SSum.ssRows`, the width automaton, `encodeCnfB` and decode-after-encode on the decoded formula, each against mine | 524 287 (283 079 nonempty formulas, 114 463 of them satisfiable; 1222 with a clause of more than three literals; largest index 2048) | 0 |
| pseudo-random formulas with indices from `0, 1, 2, 3, 5, 8, 13, 100, 1000, 2^20, 2^40 + 7, 2^64`: encoder against mine; decoder on the canonical code, on a code with up to three leading zeros per literal, with an unfinished row, a pending `false`, an unclosed last clause, one more empty row; the width automaton | 20 000 (12 196 satisfiable) | 0 |

## 3. Is hardness genuine?

### What the reduction does

`CBin.u2b` is one transducer with three states. It reads the unary code of
`CnfSat.lean`, in which a literal `(s, x)` is `true, s, true^x, false` and a
`false` at a token boundary closes a clause. It writes the sign as a bit, one
bit 1 for every mark, an end of row at the end of the literal and an empty
row at the end of a clause. The row of the literal is `s, 1, …, 1` with `x`
ones, and `x` ones are the numeral of `2^x − 1`. For example the unary code
of `(x₅ ∨ ¬x₃) ∧ ¬x₅` (24 symbols) is sent to a binary code of 40 symbols
that decodes to `(x₃₁ ∨ ¬x₇) ∧ ¬x₃₁`.

### My re-derivation

*Syntax.* The two decoders drop the same things: a literal cut short by the
end of the input becomes a row without an end, and both the unary and the
binary decoder drop an unfinished token; a clause that is not closed stays
not closed, and both drop its literals. Hence for every bitstring `w` the
output decodes to the formula of `w` with every index `x` replaced by
`2^x − 1`. This is `CBin.u2b_spec`.

*Semantics.* `x ↦ 2^x − 1` is injective. If `σ` satisfies the renamed
formula, `σ ∘ g` satisfies the original; conversely an assignment of the
original extends along the injection `g`. The number of literals in every
clause is unchanged. This is `CBin.sat_rename`, and it gives `CBin.u2b_mem`
and `CBin.u2b_mem_three` for every `w`.

*Time.* A finite-state transducer; the output has at most `2|w|` symbols.

### Judgement

It is a legitimate polynomial-time many-one reduction: one fixed map, and
`w ∈ CnfSat ↔ u2b w ∈ CnfSatBin` holds for all bitstrings, also ill-formed
ones. It is also as weak as a reduction can be, and the documents are candid
about this. The header ("nothing is compressed and nothing is computed about
the names"), PROGRESS ("should be stated plainly") and the GUIDE row all say
that the outputs use only numerals `11…1` with one digit per unary mark. I
add two consequences that the documents leave implicit:

- On the code of a formula the output is never shorter than the input (a
  literal of `x + 3` symbols becomes at least `2x + 3` symbols, the end of
  a clause two symbols instead of one; 40 against 24 symbols above). The
  hardness half of `cnfSatBin_npComplete` therefore says exactly what
  `npHard_cnfSat` says: the binary language contains a renamed copy of the
  unary one. What is new in this file is the membership half, for instances
  that can be exponentially shorter than their unary counterparts.
- Every index in every output has the form `2^x − 1` (`u2b_indices`,
  kernel-checked in scratch). So the reduction never produces a formula
  whose variables are numbered consecutively, except with at most the
  indices 0 and 1. NP-hardness of the language is not affected. Hardness of
  a sub-language of consecutively numbered formulas, and a reduction that
  writes the index `x` as the numeral of `x`, are not formalized, and the
  list "Not proved" does not mention this (D3).

On a canonical unary code the output is the canonical binary code
(`CBin.u2b_encodeCnf`), with no leading zeros. So, unlike the Subset Sum
reduction, the hardness proof does not use the tolerance of leading zeros.
It does use the total decoder: an ill-formed unary member such as
`true, true` is sent to `false, true`, which is not a canonical code.
Hardness for a strict format is not formalized; the documents say so.

### Exploration (`#eval`, not proof)

My own reduction works one literal at a time (it counts the marks of a
literal and writes the row), not as the three-state transducer.

| Set | Count | `u2b` ≠ mine | decoders ≠ mine | decoded output ≠ my renaming | unary SAT ≠ binary SAT (my deciders) | same for 3-SAT | `|u2b w| > 2|w|` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| all bitstrings of length ≤ 19 | 1 048 575 (1 007 495 nonempty formulas; 191 100 satisfiable) | 0 | 0 | 0 | 0 | 0 | 0 |
| hand-built formulas via `encodeCnf` | 24 | 0 | 0 | 0 | 0 | 0 | 0 |
| pseudo-random formulas, at most 5 clauses of at most 4 literals, indices 0 to 12 | 20 000 (12 202 satisfiable; 7723 with a clause of four literals) | 0 | 0 | 0 | 0 | 0 | 0 |

"Decoders ≠ mine" compares `CnfS.decodeCnf w` and `decodeCnfB (u2b w)` with
my two decoders. For the formulas the checks also include
`u2b (encodeCnf f) = encodeCnfB (renCnf f)` against my own binary encoder.
The hand-built set contains: the empty formula; one and two empty clauses;
`x₀`; `¬x₀`; `x₁ ∧ ¬x₁`; a tautological clause, alone and beside an
unsatisfiable pair; repeated literals; a clause of four literals; all eight
sign patterns on three variables and seven of them; two implication chains;
indices up to 12 (renamed to 4095).

## 4. The NP verifier

### What is proved, and for what

`inNP_cnfSatBin` supplies the verifier `CBin.bV`, the polynomial
`8 (X + 1)(X + 1)`, `CBin.bV_computable` and `CBin.bV_correct`.

- `CBin.bV_iff` holds for **every pair of bitstrings** `x`, `c`: `bV (x, c)`
  is true exactly when `certOK` holds of the tokens of `x` and the kinds of
  the four-bit cells of `c`. An incomplete last cell is dropped.
- `CBin.certOK_sound` holds for **every list of tokens `T` and every list of
  kinds `K`**, with the single hypothesis `certOK T K`. There is no
  well-formedness hypothesis on the certificate. Its conclusion is about
  `rowsCnf [] (SSum.ssGrp [] T)`, which for `T = SSum.ssToks false x` is
  `decodeCnfB x` by definition (`Iff.rfl` in scratch).
- `CBin.certOK_complete` gives, for every `T` whose formula is satisfiable,
  some `K` of at most `2(|T| + 1)²` cells with `certOK T K`.
- `CBin.bV_correct` has no hypothesis: `x ∈ CnfSatBin` exactly when some `c`
  of at most `8(|x| + 1)²` bits has `bV (x, c) = true`.

These statements are as general as they read. So soundness is settled by the
kernel: `bV (x, c) = true → x ∈ CnfSatBin` for all `x` and `c` is one line
from `bV_iff` and `certOK_sound` (`bV_sound` in scratch, three standard
axioms). No cleverly malformed certificate can exist. What follows is a
check that the predicate is what the prose says, and an attempt to break it
anyway.

### My reading of `certOK`

A cell has one of six kinds: `unit`, `sgn s`, `bit b`, `pad`, `endL v`,
`endC` (I checked the table of the header against `CBin.kd` by `rfl`; all
eight patterns with first bit 1 are `endC`).

1. *First test.* The tokens spelled by the cells (a sign or a name bit is a
   bit, `endL` and `endC` are ends of rows, `unit` and `pad` spell nothing)
   are a prefix of the tokens of the instance, and the rest of the instance
   has no end of a row. So the cells spell exactly the complete rows of the
   instance, in order, including the rows of a last clause that is not
   closed.
2. *Second test.* A finite-state run with no error: the cells are a sequence
   of items `unit^id sgn(s) bit* pad* endL(v)` and `endC`; the certificate
   does not end inside an item; a flag is set when an item has `s = v`,
   tested and cleared at every `endC`. So every closed clause contains a
   literal whose sign is its value. Padding cannot precede a name bit, so the
   name in the certificate is the name of the row followed by zeros.
3. *Third test.* For `i = 0, 1, …` below the number of cells, the literals
   with exactly `i` units, in their order of occurrence, each as its padded
   name and its value: this is one stream. An item with `id` units has more
   than `id` cells, so every literal is in the stream once
   (`CBin.bp_id_lt`). The stream is compared in lockstep with itself without
   its first literal: positions must face positions and ends must face ends,
   and at every pair of ends the first name is smaller, or the names are
   equal and so are the values.

*Why this forces consistency.* Two names of the same width are compared bit
by bit from the least significant bit, and the last differing position
decides. For bit lists of equal length that is the comparison of their
values; `CBin.bq_bits` and `CBin.bq_blk` state it with `SSum.bitsVal`, and
the relation between neighbours is `CBin.blkLe`: equal lengths, and
`bitsVal p < bitsVal q`, or `bitsVal p = bitsVal q` and equal values. So
along the stream all padded names have one width and their values do not
decrease. If two occurrences have names of equal value, every occurrence
between them in the stream has that value too, so every neighbouring pair
between them is in the second case, and the truth values agree along the
chain. Hence the map "value of the name ↦ truth value" is well defined on
the names that occur. Padding with zeros does not change a value
(`SSum.bitsVal_append_false`), and the decoder also uses only the value. So
leading-zero variants of one index are equal names for the test. With this
assignment every literal counted by the second test is true, so every closed
clause is true, and the decoded formula consists of the closed clauses only.

*The unclosed last clause.* Its literals must be mirrored (first test) and
must be consistent with all other occurrences (third test). They cannot
help: the flag of the second test is only tested at an `endC`, and the
`endC` cells are fixed by the first test. They cannot hurt: nothing requires
a true literal among them. This matches the decoder, which drops them.

*Completeness.* The honest certificate gives a row the identifier "number of
nonempty rows with a name of smaller value" (`CBin.rowId`), which is
strictly monotone in the value (`CBin.bc_rowId_lt`), pads every name to the
width `|T|`, and writes the value of a satisfying assignment. An item has at
most `|R| + |T| + 2` cells for `|R| ≤ |T|` rows, so there are at most
`|T|(2|T| + 2) ≤ 2(|T| + 1)²` cells, four bits each, and `|T| ≤ |x|`. The
identifiers need not be ranks and are not trusted: a certificate whose order
does not sort the names is rejected, also for a satisfiable formula.

### Attempts to break it (`#eval`, not proof)

`bV` evaluates. I wrote my own acceptance predicate `myAcc` from the three
paragraphs above (my own parser of items, my own rows of the instance, a
stable ordering by identifier, values as naturals) and my own honest
certificate (identifiers are ranks among the distinct values; any width).
"No-instance" is decided by my own truth-table test on my own decoding.

| Experiment | Pairs | Accepted | Accepted for a no-instance | `bV ≠ myAcc` |
| --- | --- | --- | --- | --- |
| all `x` of length ≤ 7 × all `c` of 0 to 3 cells (all 16 bit patterns per cell) | 1 114 095 | 391 | 0 | 0 |
| all `x` of length ≤ 4 × all `c` of length ≤ 10 (incomplete last cell) | 63 457 | 341 | 0 | – |
| every list of at most 6 cells (9 kinds) against the instance it spells; again with a trailing fragment appended to the instance | 2 × 597 871 | 2 × 649 | 0 | 0 |
| 11 no-instances with 1 to 4 literals (three of them also with a trailing fragment): every certificate that mirrors the rows, every choice of identifier (0 to 3 or 4), padding (0 to 1, 2 or 3) and value per literal | 565 800 | 0 | 0 | 0 |
| 8 yes-instances, the same family | 61 696 | 752 | – | 0 |
| `x₁ ∧ ¬x₁` (canonical; second index `1 0`): **every** certificate that passes the first test with at most 3 cells that spell nothing, hence every certificate of at most 11 (12) cells | 7 155 216 | 0 | 0 | 0 |
| control: the same enumeration for `x₁ ∨ ¬x₁` | 484 272 | 26 | – | 0 |
| 6 no-instances: honest-shaped certificates for every assignment at two widths, with every one-cell substitution, deletion, insertion and adjacent swap, and for four of them every two-cell substitution | 76 254 | 0 | 0 | 0 |
| 5 yes-instances, the same mutations (two-cell substitutions for three of them) | 74 000 | 568 | – | 0 |
| 300 pseudo-random formulas with leading zeros, trailing fragments and unclosed last clauses: 175 satisfiable, my certificate at the widths `W`, `W + 1`, `W + 3`; 125 unsatisfiable, an honest-shaped certificate for every assignment | 525 + 1261 | 525 + 0 | 0 | 0 |

In the first row `bV` also equals a Boolean transcription of `certOK` on
every pair; 191 of the 255 strings are members and 152 of them have an
accepted certificate of at most three cells. In the second row dropping the
incomplete last group never changed the answer. The two exhaustive
enumerations, their control and one of the four-literal families (331 776
certificates, paddings up to 2) were evaluated with the Boolean
transcription of `certOK`, which `bV_iff` identifies with `bV`; everything
else ran `bV` itself.

The no-instances of row 4: `x₁ ∧ ¬x₁` canonical, with the numerals `1` and
`1 0`, and `1 0 0` and `1`; `x₀ ∧ ¬x₀` with "empty" and `0`; `x₂ ∧ ¬x₂`
with `0 1` and `0 1 0`; `x₁` with an empty clause; `x₁ ∧ ¬x₁` followed by an
unclosed `x₁`, and by an unclosed `x₂`; `(x₁ ∨ x₂) ∧ ¬x₁ ∧ ¬x₂`;
`(x₁ ∨ ¬x₁) ∧ ¬x₁ ∧ x₁` with the four numerals `1`, `1`, `1 0`, `1 0 0`;
`x₁ ∧ (¬x₁ ∨ x₂) ∧ ¬x₂`.

Named attacks, all rejected; a test that reports the error is in brackets
(some of my certificates fail a second test as well):

- on `x₁ ∧ ¬x₁`: the name under two identifiers with the values true and
  false, in both orders, and under one identifier [third]; different padded
  widths under different identifiers [third]; the honest certificate of
  `x₁ ∧ ¬x₂` [first]; the certificate of `x₁ ∨ ¬x₁` [first]; a missing
  occurrence [first]; an extra occurrence [first]; a padding cell before a
  name bit [second]; the consistent certificate with both values true
  [second]; the empty certificate [first];
- leading-zero variants (`1` and `1 0`) with different values: padded to one
  width under one identifier or two [third]; without padding [third, width];
  the zero bit of the instance written as a padding cell [first]; the short
  name completed with a one bit instead of a zero [first]; the index 0 as
  "empty" and `0` [third];
- on `x₁ ∧ (¬x₁ ∨ x₂) ∧ ¬x₂` with `x₁` true and `x₂` false: the end of the
  second clause moved behind the literal of the third clause, so that the
  second clause looks satisfied by a literal of a later clause [first]; the
  ends in place [second];
- cells after the last row of the accepted certificate of `x₁ ∨ ¬x₁`: one or
  two units [second]; a padding cell [second]; an end of clause, a sign, a
  name bit, an end of literal [first]; a complete extra literal [first];
- `x₁` closed and `¬x₁` not closed (a member): without the item of the
  unclosed literal [first]; with an inconsistent value on it [third]; the
  honest certificate, which gives the false literal `¬x₁` the value true, is
  accepted;
- `x₁ ∧ ¬x₂`, a member: identifiers out of order [third]; identifiers 0
  and 3, in order but not ranks, accepted.

The honest certificate of the file (`CBin.certK` at the width `|T|`) was
accepted on 5 hand-built and 39 pseudo-random satisfiable instances, with at
most 225 cells and always within the bit bound; my narrower certificates
(the width of the longest name) on the same hand-built instances have 7 to
18 cells against 19 to 54.

## 5. At most three literals

`ThreeSatBin` requires at most three literals in every clause of the decoded
formula; clauses of width 0 to 2 and repeated literals are allowed, and a
last clause that is not closed is not counted (kernel-checked examples in
section 2). `threeSatBin_eq` is proved by `rfl`, and
`w ∈ Width3Bin ⊓ CnfSatBin ↔ w ∈ Width3Bin ∧ w ∈ CnfSatBin` is `Iff.rfl`.
`CBin.wbStep` keeps the number of literals of the current clause capped at
four, a pending `false`, whether the current row is empty, and a verdict; an
empty row tests the count and resets it, a nonempty row raises it.
`CBin.wb_decide` states that the automaton decides `Width3Bin` for every
bitstring. It agreed with my own width test on all 524 287 bitstrings of
length ≤ 18 and on 2 × 20 000 codes of pseudo-random formulas. Membership in
NP is `inNP_inf`; hardness is the same transducer (`CBin.u2b_mem_three`).
The variant with exactly three literals is not formalized; the documents say
so.

## 6. Circularity and the corollary

```lean
theorem npHard_cnfSatBin : NPHard CnfSatBin :=
  npHard_of_reducible npHard_cnfSat cnfSat_reducible_cnfSatBin
theorem inNP_cnfSatBin : InNP CnfSatBin := ⟨CBin.bV, …, CBin.bV_computable, …CBin.bV_correct…⟩
theorem cnfSatBin_reducible_cnfSat : PolyTimeReducible CnfSatBin CnfSat :=
  npHard_cnfSat CnfSatBin inNP_cnfSatBin
```

Hardness uses `npHard_cnfSat` (`CnfSat.lean`) and the transducer; membership
uses the direct verifier and nothing about hardness. The file is imported
only by the root file. `cnfSatBin_reducible_cnfSat` is an instance of the
NP-hardness of `CnfSat` and passes through the generic chain; it is not a
translation of binary indices into unary ones. The header and PROGRESS say
so.

## 7. Hole search

Text search of the code (comments stripped) for `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`,
`set_option`, `macro`, `notation`, `syntax`, `elab`, `#eval`, `partial`,
`decreasing_by`, `termination_by`, `private`, `local`, `scoped`,
`attribute`, `irreducible`, `noncomputable`, `import all`: no occurrence.
The only attribute is `@[expose] public section`. Instances: four `Fintype`
instances and `bt_tagCode : TagCode BT`, all on inductive types defined in
this file. `decide +kernel` occurs in the three sanity theorems on concrete
certificates, on small terms; plain `decide` on finite case splits. Imports:
`PvsNpCertificates.SubsetSum`, `Mathlib.Tactic`.

No Turing machine is defined in the file. `CBin.u2b_computable`,
`CBin.wb_computable` and `CBin.bV_computable` compose machines proved
earlier (the generic transducer, the lockstep machine, the round, reversal,
the scan, the combination of two tests) on eight new transition tables
(`ubδ`, `wbStep`, `aδ`, `bδ`, `rdδ`, `slδ`, `shδ`, `cmδ`) and the packer
table of `SubsetSum.lean`, as PROGRESS says.

## 8. Recompilation and axiom lines

```
cd formalization && ./lakew env lean PvsNpCertificates/CnfSatBin.lean
```

Exit code 0, no warnings, 216 output lines, byte-identical to
[`replay-CnfSatBin.txt`](../../formalization/evidence/replay-CnfSatBin.txt).
The file has 216 theorems and 216 `#print axioms` lines, one per theorem, no
duplicate and none missing, and no name with a prime. Every line lists a
subset of `propext`, `Classical.choice`, `Quot.sound` (60 lines all three, 60
without `Classical.choice`, 61 `propext` only, 35 no axioms).

## 9. Defects and document sentences

**D1 (low, PROGRESS and Lean header; imprecise).** "for the single literal
with the index `2 ^ k` the binary code has at most `2 k + 8` symbols while
the unary code of `CnfSat.lean` has `2 ^ k + 4`". The theorem
`CBin.bf_unit_two_pow_length` is about the formula `[[(s, 2 ^ k)]]`, one
clause with one literal. The literal alone has at most `2 k + 6` symbols
(`CBin.encLitB_length_le`) against `2 ^ k + 3`, so the sentence does not
agree with the bound two lines above it. Replacement: "for the formula that
consists of one literal with the index `2 ^ k`".

**D2 (low, PROGRESS and Lean header; a convention is missing).** "whatever
follows the last complete row is dropped" is true, but a reader can take it
to mean that trailing material never matters. An empty row is complete and
is never dropped: `false, false` alone decodes to `[[]]` and is not a member
(`CBin.emptyClause_notMem_cnfSatBin`), and `false, false` appended to a
canonical code adds an empty clause
(`CBin.bf_decodeCnfB_encodeCnfB_append_gen`). The
section on `CnfSat.lean` states the corresponding fact for the unary code;
this section should too.

**D3 (low, PROGRESS "Not proved" and Lean header; omission and one
inaccuracy).** (i) The list does not say that a reduction which writes the
index `x` as the numeral of `x` is not formalized, and that the outputs of
`CBin.u2b` contain only indices `2 ^ x − 1`, so that hardness for
consecutively numbered variables is not a separate theorem. The text on the
reduction is candid about the numerals; the list of what is not proved
should name the consequence. (ii) "binary encodings of the other problems of
the chain, whose numbers remain unary": Subset Sum and Partition are in
binary, and circuit satisfiability (unary wire references) is not a problem
"with numbers". Replacement: "binary encodings of circuit satisfiability and
of the graph and set problems, whose indices and numbers remain unary".

**D4 (low; sentences elsewhere that are out of date or lack a pointer).**

- `docs/RESEARCH_DIRECTION.md`, list of open obligations: "binary-index
  encodings of circuits and formulas". For CNF formulas one binary format is
  now formalized; for circuits none.
- `README.md`: the row lists the module `CnfSatBin` but its status text does
  not mention the result, and says that CNF-SAT and 3-SAT are NP-complete
  "in total unary encodings". The last column, "binary encodings of the
  graph and set problems", is still true; binary wire references for
  circuits are not covered either and can be named there.
- `research/reports/2026-12-24-day-two-synthesis.md`, "Unresolved": "Not
  formalized: binary-index encodings of circuits and formulas". A dated
  note is enough.
- `docs/PROGRESS.md`, section on `CnfSat.lean` ("variable indices are
  absolute but written in unary") and the `CnfSat` row of `docs/GUIDE.md`
  ("Unary variable indices"): true, and neither says that the binary variant
  is missing; a pointer to `CnfSatBin` helps the reader.

The "Limits" paragraph of `docs/GUIDE.md` and the last item of "What has not
been done?" in `docs/PROGRESS.md` were stale when this audit started and
were corrected in commit `4d6c003` while it ran; their present wording
("binary variable indices for CNF-SAT and 3-SAT in `CnfSatBin`", "binary
encodings only in `SubsetSum.lean` (numbers) and `CnfSatBin.lean` (variable
indices)") is accurate, except that `Partition.lean`, added since, is also
binary (outside this audit). The statements about circuits ("the
binary-reference variant is not formalized", PROGRESS and GUIDE) and about
the graph and set problems in the graph-problems synthesis remain true.

**D5 (status line).** PROGRESS: "not yet independently audited" can be
replaced by "independently audited" with a link to this report.

**Checked and found adequate.**

- Every other sentence of the PROGRESS section: the description of the code
  and of the canonical code; the three size statements; leading zeros, the
  dropped fragments and the unclosed last clause, the empty string; "at most
  three"; the statement that the format was chosen for the convenience of
  the proof; the description of the transducer and of what happens on
  ill-formed inputs; the three tests; "The identifiers are not trusted: they
  only fix an order, and the test checks that this order sorts the names";
  "for every certificate and with no side hypothesis"; the certificate
  bounds; the two tampered-certificate theorems; "No new Turing machine is
  defined" with its list of machines and "eight new finite-state transition
  tables"; `cnfSatBin_reducible_cnfSat` "is only a corollary".
- The GUIDE row: "One particular binary format … the hardness reduction only
  renames the variable `x` to `2^x - 1` … so nothing is compressed": exact
  and candid.
- `docs/LEAN_VERIFICATION.md` names `CnfSatBin`, `cnfSatBin_npComplete`,
  `cnfSat_reducible_cnfSatBin`, `inNP_cnfSatBin`, `threeSatBin_npComplete`,
  `CBin.u2b_spec`, `CBin.certOK_sound`, `CBin.bV_correct`,
  `CBin.encodeCnfB_mem_cnfSatBin`: all exist with the stated meaning and all
  theorems among them have an axiom line.
- The Lean header: I compared every sentence with the statements, including
  the list of hypotheses of the helper theorems and the cell table. Apart
  from D1 to D3 it is accurate.

## Non-standard conventions and my judgement

- A three-token prefix code in which bit 0 is one symbol and bit 1 two;
  little-endian numerals; the sign as the first bit of a row; the empty row
  as the end of a clause. Unusual, but a genuine positional binary code whose
  length is linear in the number of digits. Chosen to reuse the tokeniser
  and the packer of `SubsetSum.lean`; the documents say so.
- Leading zeros allowed and irrelevant. Harmless: the semantics depends on
  the value only. The reduction does not use this tolerance; the verifier's
  certificate does (it pads names).
- Total decoder: no string is ill-formed; a string with no complete row is
  the empty formula, a member; an unfinished row and the literals of an
  unclosed last clause are dropped; an empty row is always a clause end
  (D2). Harmless for NP-completeness of this language; a strict language is
  not formalized.
- Indices are arbitrary natural numbers; `0` is an index; nothing requires
  the variables to be numbered consecutively, and the reduction does not
  number them so (D3).
- "3-SAT" is "at most three literals", as in `CnfSat.lean`.

None of these weakens the theorems as stated. They limit what the theorems
say about other formats, and the documents say that no translation is
proved.

## What the tests did not cover

- The reduction on bitstrings longer than 19 other than codes of formulas;
  pseudo-random formulas with unary indices above 12.
- The verifier on certificates longer than a few hundred cells, on instances
  with more than a dozen literals, and on large ill-formed certificates
  other than mutations of honest ones. Exhaustive enumeration stops at three
  cells for arbitrary pairs, at six cells against the spelled instance, and
  at eleven or twelve cells for the two instances of the exhaustive row.
- The machines. I evaluated the functions `u2b`, `bV` and the automaton, not
  Turing machines. That these functions are computed in polynomial time is
  `CBin.u2b_computable`, `CBin.bV_computable`, `CBin.wb_computable`
  (kernel-checked compositions); I did not re-audit the imported machines.
- `#eval` of `bV` on certificates of a few hundred cells overflows the
  default interpreter stack, because `Universal.trRun` is not tail
  recursive; I ran those cases with a larger stack. This concerns evaluation
  only.

All of this is exploration. The general statements are the kernel-checked
theorems of the file.

## Unresolved steps and next obligations

1. A strict format in which only canonical codes are members, with a
   normaliser as in `SubsetSumStrict.lean`. Not formalized.
2. A reduction that writes the index `x` as the binary numeral of `x`
   (a counter from unary to binary), or a renumbering of the variables by
   rank from binary to unary. Either would relate the two codes on compactly
   numbered formulas; the present reduction does not. Not formalized.
3. Other formats (big-endian, DIMACS) and translations. Not formalized.
4. Exactly three literals per clause. Not formalized.
5. Optional sanity lemmas for the file, all proved in scratch in a few
   lines: `bV (x, c) = true → x ∈ CnfSatBin`; every index of
   `decodeCnfB (u2b w)` has the form `2 ^ x − 1`; the lower bound
   `Nat.size l.2 + 3` on the code of a literal; the value-only form of the
   leading-zeros lemma.

## Scope and outcome of this review

Performed: exact statements; semantic reading of every definition;
kernel-checked scratch decider, decoder values, membership statements, code
lengths and five small lemmas; independent re-derivation of the reduction
and of the verifier; `#eval` comparison of the reduction, the decoder, the
encoder and the width automaton with my own implementations on about 1.6
million inputs and of the verifier with my own acceptance predicate on about
10.7 million pairs; named attacks; hole search; recompilation and comparison
with the evidence; every sentence of the four documents and of the header
compared with the statements; stale sentences elsewhere.

Not performed: line-by-line reading of tactic proofs (kernel-checked); a
re-audit of the imported machines and of `CnfSat.lean`, `SubsetSum.lean`,
`Clique.lean`, which earlier reports cover; `lakew build` and the replay
script (not permitted in this review).

Verdict: **accepted. No high or medium defect.** The language is CNF
satisfiability with binary variable indices under an unusual but honest
code; the hardness reduction is a correct and openly trivial renaming; the
verifier's soundness is a kernel-checked statement with no side condition,
and I could not break it. Recommended document changes: D1 to D5.
