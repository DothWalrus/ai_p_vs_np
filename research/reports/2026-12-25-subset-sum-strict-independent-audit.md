# Independent audit of `SubsetSumStrict.lean`

Date: 2026-12-25. Reviewer: independent adversarial agent. Scope:

- [`SubsetSumStrict.lean`](../../formalization/PvsNpCertificates/SubsetSumStrict.lean)
  (1646 lines, SHA-256 `6cb1c64c…b9b165bf54`), at commit `97f17a0`, clean
  working tree;
- its description in `docs/PROGRESS.md` (section "Subset Sum is NP-complete
  for a strict format"), the `SubsetSumStrict` row of `docs/GUIDE.md`, its
  entry in `docs/LEAN_VERIFICATION.md`, `README.md`, and the header comment
  of the Lean file. These texts were drafted by the proof agent and had not
  been reviewed;
- statements elsewhere in `docs/PROGRESS.md`, `docs/GUIDE.md`,
  `docs/RESEARCH_DIRECTION.md` and `README.md` that the new file makes out
  of date.

While this review was under way two further modules were committed
(`CnfSatBin.lean` and `PolyHierarchy.lean`, head `b736cf7`). The audited file
and its evidence did not change; I repeated the recompilation at that commit
and checked the proposed document changes against the documents as they
stand there. I did not audit the two new modules.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the languages `SubsetSum` and `ThreeSat`, the code
`SSum.encodeSS` / `SSum.decodeSS`, the reduction `SSum.ssRed`, the verifier
`SSum.ssV`, the closure theorems `inNP_inf` and `inP_imp_inNP`, and the
machines `Universal.transducerComputable`, `CSat.revComputable`,
`anyComputableInPolyTime` and `compComputableInPolyTime` were audited
earlier; for Subset Sum see the
[audit of `SubsetSum.lean`](2026-12-24-subset-sum-independent-audit.md),
whose defect D1 this file is meant to close. I did not re-audit them; I
confirmed that this file uses those same constants.

## Plain-language summary

The earlier result on Subset Sum is about a forgiving input format: every
bitstring counts as some instance, numbers may carry leading zeros, and
whatever follows the last complete number is ignored. Its hardness proof
uses that freedom, because the reduction from 3-SAT always writes leading
zeros. The new file claims that the problem stays NP-complete when only
properly written inputs count: the string must be exactly the code of an
instance, with every number written without leading zeros. The kernel
accepted the file. What a human has to judge is whether "strict" means what
the prose says, whether the clean-up map is a genuine reduction on every
input, and whether the documents say more than the theorems.

Outcome: **the theorems are as claimed and I found no flaw in them. No defect
of high or medium severity.**

- **The strict format is exactly "canonical code".** `SubsetSumCanon` is by
  definition the set of strings `SSum.encodeSS xs t`. My own recogniser
  agrees with the file's automaton `SSt.canonDec` on all 2 097 151 bitstrings
  of length at most 20 (31 501 canonical codes), and the accepted strings are
  exactly the 31 501 values of `encodeSS` of those lengths, which I
  enumerated from the definition.
- **The normaliser is a genuine reduction, on every bitstring.**
  `SSt.normF_spec` and `SSt.normF_mem_subsetSumStrict` have no hypothesis.
  `SSt.normF` equals my own normaliser on the same 2 097 151 strings, on
  20 000 pseudo-random strings of up to 3000 symbols and on 20 000
  structured ones. The 46 366 strings of length at most 20 without a
  complete number all go to `false, false`, a member of both languages.
- **Hardness** is proved with the composite `w ↦ normF (ssRed w)`.
  `subsetSum_reducible_subsetSumStrict` is the normaliser alone; the hardness
  proof does not use it.
- **Membership in NP** is closure under intersection applied to
  `inP_subsetSumCanon` and `inNP_subsetSum`. No new verifier is written.
- **The transducer theorem** says exactly this: no `Universal.trRun`
  transducer on bits with a finite state type computes `normF`. One sentence
  of PROGRESS and two places of the Lean header say slightly more (D1, D2).

Points a reader should know, all about wording or about sentences that the
new file makes out of date (section 10):

1. "One pass from left to right does not suffice for this map" (PROGRESS) is
   stronger than the theorem. The theorem needs finitely many states; with
   the string read so far as state, a one-pass transducer computes the map
   (D1).
2. The header's summary line omits "deterministic", and its paragraph "Why
   the tokens are reversed" cites a theorem about one transducer on bits.
   The statement about a table on tokens needs closure of transducers under
   composition. I proved that in scratch; it is not in the repository (D2).
3. Seven sentences elsewhere are now out of date, ambiguous or incomplete:
   in PROGRESS the section on `SubsetSum.lean`, one sentence of the section
   on the strict graph formats and the last item of "What has not been
   done?"; in GUIDE the `SubsetSum` row and the limits list; one item of
   RESEARCH_DIRECTION; and the README row (D3 to D7).
4. The install script's "129 theorems" counts seven lines of the header
   comment. The file has 122 theorems and 122 axiom lines, one for each
   (D8).

This is classical material (Karp 1972, with a routine clean-up of the
instance format). It says nothing about whether P = NP.

## Verification level

| Item | Level |
| --- | --- |
| The 122 theorems of `SubsetSumStrict.lean` | kernel-checked (recompiled by me in about 7 s; output byte-identical to the stored evidence) |
| That the statements match the prose, and that the format deserves the name "strict" | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| `canon_iff'`: `w ∈ SubsetSumCanon ↔ w = encodeSS (decodeSS w).1 (decodeSS w).2`, proved from the definition and `SSum.decodeSS_encodeSS` only | kernel-checked in scratch (axioms `propext`, `Quot.sound`); the file has the same statement as `SSt.mem_subsetSumCanon_iff_decode` |
| 65 concrete statements (section 2c): membership and non-membership in `SubsetSumCanon`, `SubsetSumStrict` and `SubsetSum`, values of `normF`, `canonDec` and `decodeSS`, literal code strings | kernel-checked in scratch (mostly `decide` or `decide +kernel`); not in the repository |
| `noNumber` (section 3), `canon_suffix`, `canon_unique` | kernel-checked in scratch |
| `onePass_infinite_state`, `tr_comp`, `no_chain`, `no_chain'` (section 6) | kernel-checked in scratch (at most the three standard axioms); not in the repository |
| My re-derivations of the normaliser, of the automaton and of the transducer bound | informal argument; the formal counterparts are `SSt.normF_spec`, `SSt.canonDec_iff`, `SSt.normF_not_transducer` |
| `SSt.canonDec` and `SSt.normF` against my own recogniser and normaliser on all 2 097 151 bitstrings of length ≤ 20, on 20 000 pseudo-random and 20 000 structured strings; the image of `encodeSS` enumerated up to length 20 | numerical exploration by `#eval` with my own testers, not proof (the general statements are kernel-checked in the file) |
| `normF (ssRed w)` against my own normaliser, recogniser, 3-SAT decider and Subset Sum decider on all 16 383 bitstrings of length ≤ 13 and 16 hand-built formulas | numerical exploration, not proof |
| The conjunction `canonDec x && ssV (x, c)` on 572 591 855 pairs (section 5) | numerical exploration, not proof |
| Other binary formats; an explicit map from the strict to the lenient language; that no finite-state transducer is a reduction from the lenient to the strict language | not formalized; the documents say so |
| The transducer theorem for a chain of transducers (a table on the tokens) | not formalized in the repository (scratch only); the header does not say so (D2) |

I read the header, all definitions, all statements and all proofs once. I
did not check tactic steps; the kernel did. I looked closely at the proof
terms of the eight top-level theorems and at `normF_spec`, `st_toks`,
`canonDec_iff`, `cn_shape`, `normF_computable`, `canonDec_computable`,
`normF_mem_subsetSumStrict`, `ssRed_notMem_subsetSumCanon` and
`normF_not_transducer`.

Scratch files (outside the repository, session-local, not kept): `S1.lean`
(statements and proof terms), `S2*.lean` (recogniser, normaliser, image
enumeration), `S3.lean` and `S8.lean` (kernel-checked examples), `S4*.lean`
(composite reduction, long and structured strings), `S5.lean` (transducers),
`S6.lean` (list of all constants of the module), `S7*.lean` (verifier
conjunction), `S9.lean` (state counts). Their essential contents are
reproduced below.

## 1. Exact statements

Printed by `#check` / `#print` with full names in a scratch file that imports
the project (namespace prefixes removed here):

```lean
def SubsetSumCanon  : Language Bool := {w | ∃ xs t, w = SSum.encodeSS xs t}
def SubsetSumStrict : Language Bool := SubsetSumCanon ⊓ SubsetSum
def SSt.normF : List Bool → List Bool := fun w =>
  Universal.trRun SSt.wrδ (fun _ => []) ()
    (Universal.trRun SSt.stδ SSt.stFin SSt.NQ.init (SSum.ssToks false w).reverse).reverse
def SSt.canonDec : List Bool → Bool := fun w =>
  (Universal.trRun SSt.cnδ SSt.cnFin (some (false, SSt.CQ.o)) w).any id
def SSt.CanonRow : List Bool → Prop := fun r => r.getLast? ≠ some false
def SSt.strip    : List Bool → List Bool := fun r => (List.dropWhile (fun b => !b) r.reverse).reverse
def SSt.normRows : List (List Bool) → List (List Bool) := fun R => if R = [] then [[]] else R.map SSt.strip

inP_subsetSumCanon                  : InP SubsetSumCanon
subsetSum_reducible_subsetSumStrict : PolyTimeReducible SubsetSum SubsetSumStrict
threeSat_reducible_subsetSumStrict  : PolyTimeReducible ThreeSat SubsetSumStrict
inNP_subsetSumStrict                : InNP SubsetSumStrict
npHard_subsetSumStrict              : NPHard SubsetSumStrict
subsetSumStrict_npComplete          : NPComplete SubsetSumStrict
pEqNP_iff_inP_subsetSumStrict       : PEqNP ↔ InP SubsetSumStrict
subsetSumStrict_reducible_subsetSum : PolyTimeReducible SubsetSumStrict SubsetSum

SSt.normF_spec                   : ∀ w, normF w = encodeSS (decodeSS w).1 (decodeSS w).2
SSt.normF_rows                   : ∀ w, normF w = encRows (normRows (ssRows w))
SSt.normF_computable             : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits normF)
SSt.normF_mem_subsetSumStrict    : ∀ w, w ∈ SubsetSum ↔ normF w ∈ SubsetSumStrict
SSt.normF_mem_subsetSum          : ∀ w, w ∈ SubsetSum ↔ normF w ∈ SubsetSum
SSt.normF_mem_subsetSumCanon     : ∀ w, normF w ∈ SubsetSumCanon
SSt.decodeSS_normF               : ∀ w, decodeSS (normF w) = decodeSS w
SSt.normF_idem                   : ∀ w, normF (normF w) = normF w
SSt.normF_of_canon               : w ∈ SubsetSumCanon → normF w = w
SSt.normF_eq_self_iff            : ∀ w, normF w = w ↔ w ∈ SubsetSumCanon
SSt.normF_length_le              : ∀ w, (normF w).length ≤ w.length + 2
SSt.normF_length_le_of_rows      : ssRows w ≠ [] → (normF w).length ≤ w.length
SSt.normF_of_rows_nil            : ssRows w = [] → normF w = [false, false]
SSt.mem_subsetSumStrict          : ∀ w, w ∈ SubsetSumStrict ↔ ∃ xs t, w = encodeSS xs t ∧ HasSub xs t
SSt.mem_subsetSumCanon_iff_rows  : ∀ w, w ∈ SubsetSumCanon ↔ ∃ R, w = encRows R ∧ R ≠ [] ∧ ∀ r ∈ R, CanonRow r
SSt.mem_subsetSumCanon_iff_parse : ∀ w, w ∈ SubsetSumCanon ↔
                                     w = encRows (ssRows w) ∧ ssRows w ≠ [] ∧ ∀ r ∈ ssRows w, CanonRow r
SSt.mem_subsetSumCanon_iff_decode : ∀ w, w ∈ SubsetSumCanon ↔ w = encodeSS (decodeSS w).1 (decodeSS w).2
SSt.encRows_mem_subsetSumCanon   : ∀ R, encRows R ∈ SubsetSumCanon ↔ R ≠ [] ∧ ∀ r ∈ R, CanonRow r
SSt.canonRow_iff_bits            : ∀ r, CanonRow r ↔ (bitsVal r).bits = r
SSt.bits_bitsVal                 : ∀ r, (bitsVal r).bits = strip r
SSt.canonDec_iff                 : ∀ w, w ∈ SubsetSumCanon ↔ canonDec w = true
SSt.canonDec_computable          : Nonempty (TM2ComputableInPolyTime encodeBits encodeBool canonDec)
SSt.append_notMem_subsetSumCanon : ∀ R v, ssRows v = [] → v ≠ [] → encRows R ++ v ∉ SubsetSumCanon
SSt.trailing_notMem_subsetSumCanon : ∀ xs t b, encodeSS xs t ++ [b] ∉ SubsetSumCanon
SSt.exists_fragment              : ∀ w, ∃ v, w = encRows (ssRows w) ++ v ∧ ssRows v = []
SSt.ssRed_notMem_subsetSumCanon  : ∀ w, ssRed w ∉ SubsetSumCanon
SSt.normF_ssRed_mem              : ∀ w, w ∈ ThreeSat ↔ normF (ssRed w) ∈ SubsetSumStrict
SSt.normF_ssRed_spec             : ∀ w, normF (ssRed w) =
    encodeSS ((redRows (w.length + 1) (decodeCnf w)).map bitsVal).tail
      (((redRows (w.length + 1) (decodeCnf w)).map bitsVal).headD 0)
SSt.normF_ssRed_computable       : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits
                                     fun w => normF (ssRed w))
SSt.normF_not_transducer         : ∀ {S : Type} [Fintype S] (δ : S → Bool → S × List Bool)
    (fin : S → List Bool) (s₀ : S), ¬ ∀ w : List Bool, Universal.trRun δ fin s₀ w = normF w
SSt.canonCode_not_transducer     : the same binders,
    ¬ ∀ w, Universal.trRun δ fin s₀ w = encodeSS (decodeSS w).1 (decodeSS w).2
SSt.nil_notMem_subsetSumCanon    : [] ∉ SubsetSumCanon
SSt.subsetSumStrict_ne_subsetSum : SubsetSumStrict ≠ SubsetSum
```

`InP`, `InNP`, `PEqNP` print as the definitions of `Statement.lean`;
`PolyTimeReducible`, `NPHard`, `NPComplete` as those of `Composition.lean`;
`SubsetSum`, `ThreeSat`, `SSum.encodeSS`, `SSum.decodeSS`, `SSum.ssRows` are
the existing constants. `⊓` on `Language Bool` is intersection
(`mem_inf_iff` is `Iff.rfl`). Nothing is shadowed: the names
`SubsetSumCanon`, `SubsetSumStrict` and the namespace `SSt` occur in no other
file, and every name resolved without ambiguity. The eight top-level
theorems have no hypotheses. `subsetSumStrict_npComplete` depends on
`propext`, `Classical.choice`, `Quot.sound` only.

The headline claims rest on little that is new: the two language
definitions above, read against `SSum.encodeSS`.

## 2. Is the strict format what it says? (point a)

### (a) The definition and its characterisations

`SubsetSumCanon` is the range of `encodeSS` by definition, and
`encodeSS xs t = encRows ((t :: xs).map Nat.bits)`. So a canonical code is:
the target first, then the numbers; each number written as `Nat.bits`, least
significant bit first, with the three tokens of `SubsetSum.lean` (bit 0 is
`true`, bit 1 is `false, true`, end of number is `false, false`).
`encodeSS` is injective (`SSum.encodeSS_injective`), so canonical codes
correspond one to one to instances `(xs, t)`.

The three conditions of the documents follow from the kernel-checked
`SSt.mem_subsetSumCanon_iff_rows`, `SSt.mem_subsetSumCanon_iff_parse` and
`SSt.canonRow_iff_bits`:

- every row is `Nat.bits` of its value, which is the same as "the row does
  not end with a zero bit". In this little-endian code the final bit is the
  most significant one, so this is "no leading zero". Zero is the empty row;
  the row consisting of one zero bit is not canonical;
- there is at least one row, the target;
- the string is exactly the code of its rows: nothing follows the last
  end-of-number token.

Nothing else is required. Every `encodeSS xs t` is a member of
`SubsetSumCanon`, whatever the list (empty, zeros, repetitions, any order)
and whatever the target.

`SubsetSumStrict` is the intersection with the lenient language. By
`SSt.mem_subsetSumStrict` it is exactly the set of canonical codes of
yes-instances. It is neither empty nor everything, and it differs from the
lenient language (`SSt.subsetSumStrict_ne_subsetSum`).

### (b) My recogniser against `SSt.canonDec`

My recogniser shares no code with the file or with `SubsetSum.lean`: it does
not use `ssToks`, `ssGrp`, `Nat.bits`, `strip` or the automaton.

```lean
def myDigits : Nat → Nat → List Bool      -- fuel, n; least significant first; 0 is []
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (n % 2 == 1) :: myDigits f (n / 2)
def myVal : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * myVal l
-- returns the complete numbers and "the string ends exactly after an end of number"
def myParse : Nat → List Bool → List Bool → List (List Bool) → List (List Bool) × Bool
  | 0, _, _, acc => (acc.reverse, false)
  | _ + 1, [], cur, acc => (acc.reverse, cur.isEmpty)
  | _ + 1, [false], _, acc => (acc.reverse, false)
  | f + 1, true :: w, cur, acc => myParse f w (false :: cur) acc
  | f + 1, false :: true :: w, cur, acc => myParse f w (true :: cur) acc
  | f + 1, false :: false :: w, cur, acc => myParse f w [] (cur.reverse :: acc)
def myCanon (w : List Bool) : Bool :=
  let (rows, clean) := myParse (w.length + 1) w [] []
  clean && !rows.isEmpty && rows.all fun r => myDigits (r.length + 1) (myVal r) == r
```

So `myCanon` accepts a string when it consists of complete numbers only,
there is at least one, and every number is written exactly as the binary
digits of its value, computed by repeated division.

Result of `#eval` on **all 2 097 151 bitstrings of length at most 20**:
`SSt.canonDec` accepts 31 501 of them, and `canonDec w ≠ myCanon w` for
**none**. Accepted strings by length (none of length 0, 1 or 3):

| Length | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Codes | 1 | 2 | 1 | 5 | 5 | 14 | 19 | 42 | 66 | 131 | 221 | 417 | 728 | 1341 | 2380 | 4334 | 7753 | 14041 |

Two further checks of these numbers, neither of which uses my parser:

- *The image of `encodeSS`, from the definition.* I enumerated every
  instance `(t, xs)` whose code has at most 20 symbols, by depth-first
  search over the numbers below `2^18` grouped by the length of
  `encNum (Nat.bits m)`, and computed `SSum.encodeSS xs t` for each. There
  are 31 501 instances, with the same count for every length as in the
  table, and `canonDec` accepts every one of these codes. Since `encodeSS`
  is injective, the set accepted by `canonDec` and the image of `encodeSS`
  coincide on all strings of length at most 20.
- *A count by hand.* A canonical row has a code of length 2 (the empty row)
  or of length `k ≥ 4`, and there are `F(k − 3)` of the latter (`F` the
  Fibonacci numbers): the bits before the final one bit are free and cost
  one or two symbols each. Counting non-empty sequences of rows gives
  exactly the table (total 31 501).

### (c) Kernel-checked strings

For concrete strings I used my own bridge, proved in scratch from the
definition and from `SSum.decodeSS_encodeSS` only:

```lean
theorem canon_iff' (w : List Bool) :
    w ∈ SubsetSumCanon ↔ w = encodeSS (decodeSS w).1 (decodeSS w).2
```

With it, or directly from the definition, the kernel accepted the following
(65 `example`s in all, most of them by `decide` or `decide +kernel`):

| Statement | Result |
| --- | --- |
| `[]` | not canonical (every `encodeSS xs t` has at least two symbols) |
| `[false, false]` | equals `encodeSS [] 0`; canonical; in `SubsetSum` and in `SubsetSumStrict` |
| `encodeSS [3, 5, 7] 12` | the literal 29-symbol string; canonical; in `SubsetSumStrict` |
| `encodeSS [3, 5, 7] 4` | canonical; not in `SubsetSumStrict` |
| the code of `([3, 5, 7], 12)` with one zero bit appended to the target row, or to the row of 3, of 5 or of 7, or three zero bits appended to the row of 7 | not canonical (five statements) |
| the same with the zero bit on the row of 3 | decodes to `([3, 5, 7], 12)`; in `SubsetSum`; not in `SubsetSumStrict`; `normF` returns `encodeSS [3, 5, 7] 12` |
| `encRows [[false]]`, and a list with the row `[false]` in the middle | not canonical |
| the same list with the empty row instead | canonical, equal to `encodeSS [0, 5] 12` |
| `encodeSS [3, 5, 7] 12` followed by `true`, by `false`, by `false, true`, by `true, false, true, true` | not canonical |
| `encodeSS [3, 5, 7] 12` followed by `false, false` | equals `encodeSS [3, 5, 7, 0] 12` (another canonical code) |
| `[false, false, true]`, `[false, false, false]` | not canonical |
| `[true]`, `[false]`, `[true, true, true]`, `[false, true]`, `[false, true, false]`, `[true, false, true, true, false]` (no complete number) | not canonical; `normF` of each, and of `[]`, is `[false, false]` |
| instances `([2, 2], 4)`, `([0, 0], 0)`, `([], 0)`, `([1, 2, 4, 8], 15)`, `([1, 2, 4, 8], 11)`, `([2^20, 2^20 + 5], 2^21 + 5)` | canonical codes in `SubsetSumStrict` |
| instances `([2], 4)`, `([], 1)`, `([0, 0], 1)`, `([1, 2, 4, 8], 16)` | canonical codes not in `SubsetSumStrict` |
| `encRows [[true, false], [true]]` (target one with a leading zero, list `[1]`) | in `SubsetSum`; not in `SubsetSumStrict`; `normF` gives `encodeSS [1] 1` |

All six items of the brief are among them. Two further scratch theorems:
every canonical code ends with `false, false` (`canon_suffix`), and a
canonical code determines its instance (`canon_unique`).

A table of small strings by `#eval` (exploration; several rows are also
among the kernel-checked statements). Bitstrings are written with `1` for
`true` and `0` for `false`, so the tokens are `1` (bit 0), `01` (bit 1) and
`00` (end of number).

| String | `canonDec` | `normF` | Decoded | Lenient | Strict |
| --- | --- | --- | --- | --- | --- |
| empty | no | `00` | `([], 0)` | member | no |
| `1`, `0`, `111`, `01`, `010` | no | `00` | `([], 0)` | member | no |
| `00` | yes | `00` | `([], 0)` | member | member |
| `000`, `001` | no | `00` | `([], 0)` | member | no |
| `100` (zero written with one digit) | no | `00` | `([], 0)` | member | no |
| `01100` (one with a leading zero) | no | `0100` | `([], 1)` | no | no |
| `0100` | yes | `0100` | `([], 1)` | no | no |
| `01000100` | yes | itself | `([1], 1)` | member | member |
| `01000100` then `0101` | no | `01000100` | `([1], 1)` | member | no |
| `01000100` then `0` | no | `01000100` | `([1], 1)` | member | no |
| `01000100` then `00` | yes | itself | `([1, 0], 1)` | member | member |
| `011000100` (target with a leading zero) | no | `01000100` | `([1], 1)` | member | no |
| `0000` | yes | itself | `([0], 0)` | member | member |

### (d) Judgement

`SubsetSumCanon` is exactly the set of canonical codes in the sense asked:
target first, every row `Nat.bits` of its value, zero as the empty row, at
least the target row, nothing after the last terminator. The strict language
is the textbook form "the set of encodings of yes-instances" for this one
encoding; every other string is a non-member.

## 3. The normaliser (point b)

### What is proved, and why it is true

`SSt.normF_spec` holds for every bitstring: `normF w` is the canonical code
of the instance that the lenient decoder reads in `w`. My derivation of the
reduction property from it: `normF w` is a value of `encodeSS`, hence
canonical; decoding a canonical code returns its instance
(`decodeSS_encodeSS`), so `decodeSS (normF w) = decodeSS w`; membership in
the lenient language depends on the decoded instance only; hence
`normF w ∈ SubsetSumCanon ⊓ SubsetSum` exactly when `w ∈ SubsetSum`. This
is `SSt.normF_mem_subsetSumStrict`, **stated for all `w`** with no
hypothesis.

Why the five-stage map computes it: the tokeniser yields the tokens of `w`.
In the reversed token list, the tokens before the first end-of-number token
are the fragment after the last complete number, and the zero bits that
follow an end-of-number token are the final zero bits of a row. The
stripping table drops both, copies everything else and, if it never sees an
end-of-number token, writes one. Reversing back and writing the token codes
gives the code of the stripped rows, or `false, false`. A trace on the rows
`1,0,0` and `0,1` followed by the fragment `0,1` gave the tokens
`1,0,0,END,0,1,END,0,1`, the stripped reverse `END,1,0,END,1`, and the
output `encodeSS [2] 1`, with the decoded instance `([2], 1)` before and
after.

Polynomial time: `SSt.normF_computable` is a term built from
`Universal.transducerComputable` (three times), `CSat.revComputable` (twice)
and `compComputableInPolyTime` (four times), identified with `normF` by
`SSt.tk_run`. No machine is defined in the file.

### Exploration (`#eval`, not proof)

My normaliser uses the parser above, computes the value of every number as a
natural number and writes it with my own digit function:

```lean
def myNorm (w : List Bool) : List Bool :=
  let rows := (myParse (w.length + 1) w [] []).1
  if rows.isEmpty then [false, false] else rows.flatMap fun r => myEncNum (myVal r)
```

On all 2 097 151 bitstrings of length at most 20, each of the following
counts is **0**:

| Check | Mismatches |
| --- | --- |
| `SSt.normF w ≠ myNorm w` | 0 |
| `SSt.normF w ≠ encodeSS (decodeSS w).1 (decodeSS w).2`, with the repository's functions | 0 |
| my parser finds no complete number and `normF w ≠ [false, false]` (46 366 such strings) | 0 |
| `myCanon (normF w)` is false | 0 |
| `(normF w == w) ≠ canonDec w` | 0 |
| `normF w` longer than `w` by more than 2, or longer than `w` although `w` has a complete number | 0 |
| my decoded instance of `normF w` differs from that of `w` | 0 |
| `normF (normF w) ≠ normF w` | 0 |
| my lenient decider on `w` ≠ (my recogniser and my decider on `normF w`) | 0 |

By my deciders 1 196 023 of these strings are in the lenient language and
11 178 in the strict one. The number 46 366 of strings without a complete
number agrees with a count by hand (Fibonacci numbers again).

Longer strings:

- 20 000 pseudo-random strings of length 21 to 3000, at six densities of
  `true` between 1/16 and 250/256: no mismatch between `canonDec` and
  `myCanon`, between `normF` and `myNorm`, or between `normF` and
  `encodeSS ∘ decodeSS`; every normal form is canonical; 83 of the strings
  are canonical.
- 20 000 random instances (a target and up to seven numbers, each below
  `2^64`): the canonical code is accepted and is a fixed point in every
  case. With one to five zero bits appended to one number it is rejected in
  every case and `normF` returns the original code in every case. Followed
  by a non-empty fragment without a complete number it is rejected in every
  case and `normF` returns the original code in every case.
- 20 000 random lists of one to six rows of fewer than 40 random bits: the
  normal form of `encRows R` is the code of my stripped rows, and
  `canonDec (encRows R)` holds exactly when no row ends with a zero bit, in
  every case.

### Strings with no complete number

Kernel-checked in scratch, for every `w` with `ssRows w = []`:

```lean
theorem noNumber (w : List Bool) (h : ssRows w = []) :
    w ∈ SubsetSum ∧ w ∉ SubsetSumCanon ∧ SSt.normF w = [false, false] ∧
      [false, false] ∈ SubsetSumStrict ∧ [false, false] ∈ SubsetSum
```

So these strings (the empty string, strings of `true`, an unfinished number)
are members of the lenient language, are not canonical, and are sent to
`false, false`, the canonical code of `([], 0)` and a member of both
languages. A reduction has to send them to some member of the strict
language; the choice of `false, false` is the natural one and the documents
state it as a convention.

## 4. Hardness: which map proves it (point e)

From the printed proof terms:

```lean
theorem subsetSum_reducible_subsetSumStrict : PolyTimeReducible SubsetSum SubsetSumStrict :=
  ⟨SSt.normF, SSt.normF_computable, SSt.normF_mem_subsetSumStrict⟩
theorem threeSat_reducible_subsetSumStrict : PolyTimeReducible ThreeSat SubsetSumStrict :=
  ⟨fun w => SSt.normF (SSum.ssRed w), SSt.normF_ssRed_computable, SSt.normF_ssRed_mem⟩
theorem npHard_subsetSumStrict : NPHard SubsetSumStrict :=
  npHard_of_reducible npHard_threeSat threeSat_reducible_subsetSumStrict
```

- `subsetSum_reducible_subsetSumStrict` is the normaliser alone: one fixed
  map from the lenient language to the strict one, correct on every
  bitstring. It is a general lenient-to-strict reduction, unlike the
  reductions of `StrictGraphs.lean`.
- `npHard_subsetSumStrict` uses the composite `w ↦ normF (ssRed w)` after the
  generic reduction of an NP language to `ThreeSat`
  (`npHard_of_reducible` is `polyTimeReducible_trans`). It does not use
  `subsetSum_reducible_subsetSumStrict` or `npHard_subsetSum`. The
  correctness of the composite is
  `(ssRed_mem w).trans (normF_mem_subsetSumStrict (ssRed w))`.
- `subsetSumStrict_reducible_subsetSum` is
  `npHard_subsetSum SubsetSumStrict inNP_subsetSumStrict`: an instance of
  NP-hardness through the generic chain, not an explicit map. The documents
  say so.

`SSt.ssRed_notMem_subsetSumCanon` (the output of `ssRed` is never canonical,
because its target row ends with a zero bit) shows that the normaliser is
needed in the composite.

### Exploration of the composite (`#eval`, not proof)

My testers: the recogniser and normaliser above; a truth-table 3-SAT test on
`CnfS.decodeCnf w` with the width condition; a Subset Sum decider by
reachable sums `s` with `s ≤ t ≤ s + rest` (compared with the naive
recursion on the few instances with at most 12 numbers: no difference).

| Set | Count | `normF (ssRed w) ≠ myNorm (ssRed w)` | normal form not canonical | `ssRed w` canonical | normal form longer | decoded instance changed | 3-SAT ≠ strict membership |
| --- | --- | --- | --- | --- | --- | --- | --- |
| all bitstrings of length ≤ 13 | 16 383 (4490 in `ThreeSat` by my test; outputs up to 2540 symbols and 54 numbers) | 0 | 0 | 0 | 0 | 0 | 0 |
| 16 hand-built formulas via `encodeCnf` | 16 (9 in `ThreeSat` by my test; outputs up to 39 802 symbols and 226 numbers, normal forms up to 39 356 symbols) | 0 | 0 | 0 | 0 | 0 | 0 |

The hand-built set: the empty formula; an empty clause; `x`; `x ∧ ¬x`; a
tautological clause; a literal three times; a clause of four literals;
variables 5 and 7 only; the four sign patterns on two variables
(unsatisfiable) and three of them; all eight sign patterns on three
variables (unsatisfiable) and seven of them; a three-literal clause with
two, and with three, literals forced false; a satisfiable formula with an
empty clause appended; a clause with a literal, its negation and the literal
again, with the negation forced.

## 5. Membership in NP

`inNP_subsetSumStrict` is
`inNP_inf (inP_imp_inNP _ inP_subsetSumCanon) inNP_subsetSum`. What it
states is the definition of `InNP`: there are a polynomial-time `verify` and
a polynomial `p` with `x ∈ SubsetSumStrict ↔ ∃ c, c.length ≤ p(|x|) ∧
verify (x, c) = true` for **every** bitstring `x`. Soundness and
completeness are the two directions of this `↔`; the certificates range over
all bitstrings within the length bound, with no well-formedness condition.
The verifier is the one built by `inNP_inf` (audited with `Closure.lean`):
the conjunction of a verifier that runs the decider of canonical codes on
`x` and the verifier of the lenient language, each on its half of the
certificate and with the length checks added by `inNP_strict`. It is not
exposed as a term, so it cannot be run.

So soundness can fail only if `canonDec` accepted a non-canonical string or
`ssV` accepted a certificate for a no-instance. The first is excluded by
`SSt.canonDec_iff` and was not observed in section 2; the second was the
subject of the earlier audit. As a direct attempt I ran the conjunction
`canonDec x && ssV (x, c)` on all `x` of length at most 12 and all `c` of
length 0, 4, 8, 12 and 16: 572 591 855 pairs, of which 19 992 830 have a
canonical `x` (286 strings) and needed a run of `ssV`. 804 pairs are
accepted, **none for an `x` outside the strict language** (by my recogniser
and decider). Of the 102 members of length at most 12, six have an accepted
certificate among those enumerated; the others need longer ones. This run
attacks soundness only; completeness is the kernel-checked direction.

`inP_subsetSumCanon` is `⟨SSt.canonDec, SSt.canonDec_iff,
SSt.canonDec_computable⟩`. My reading of the automaton: a state is a pending
`false` and the class of the last token (one bit or nothing yet; zero bit;
end of number). An end-of-number token after a zero bit leads to the dead
state. The input is accepted when nothing is pending and the last token is
an end of number. This is "a non-empty sequence of complete rows none of
which ends with a zero bit"; the initial class "nothing yet" rejects the
empty string. The state type `Option (Bool × CQ)` has seven elements and all
seven are reached (kernel-checked in scratch).

## 6. The transducer theorem (point c)

### What it quantifies over

```lean
theorem SSt.normF_not_transducer {S : Type} [Fintype S] (δ : S → Bool → S × List Bool)
    (fin : S → List Bool) (s₀ : S) :
    ¬ ∀ w : List Bool, Universal.trRun δ fin s₀ w = normF w

def Universal.trRun {A B S : Type} (δ : S → A → S × List B) (fin : S → List B) : S → List A → List B
  | s, [] => fin s
  | s, a :: l => (δ s a).2 ++ trRun δ fin (δ s a).1 l
```

So: for every state type `S` in `Type` with a `Fintype` instance, every
table `δ` that reads one bit and returns the next state and a word of bits
(possibly empty), every final-output function `fin` and every start state,
the function computed on bitstrings read from the first symbol to the last
differs from `normF` somewhere. This is the class of deterministic
finite-state transducers with a final output word, with input and output
alphabet `Bool`. It is the class that `Universal.transducerComputable` turns
into machines, for these alphabets.

### Why no such transducer exists

Let `C` bound the length of every word that the transducer writes in one
step or at the end; `C` exists because `S` is finite. Read
`u = false, true, true^k` (a one bit and `k` zero bits) with `k = 5C`, and
let `o` be the output so far. If `false, false` follows, the whole output
must be `false, true, false, false` (the zero bits were leading zeros), so
`o` has at most 4 symbols. If `false, true, false, false` follows instead,
the input is canonical and must be reproduced: `k + 6` symbols. The
transducer then has to write at least `k + 2 = 5C + 2` symbols while reading
4 more symbols and ending, but it can write at most `5C`. This is the
file's proof, and the bound `C` is the only use of finiteness.

### What it does not say

1. *Finiteness is essential, not the single pass.* Kernel-checked in
   scratch:

   ```lean
   theorem onePass_infinite_state :
       ∃ (δ : List Bool → Bool → List Bool × List Bool) (fin : List Bool → List Bool),
         ∀ w : List Bool, Universal.trRun δ fin [] w = SSt.normF w
   ```

   (the state is the string read so far and everything is written at the
   end). So a one-pass device with unbounded memory computes the map. The
   theorem is about finitely many states.
2. *It is about deterministic transducers.* A nondeterministic finite-state
   transducer can guess whether a run of zero bits ends its row and check
   the guess (informal remark).
3. *It is about one transducer on bits.* The file's pipeline is "tokeniser;
   reversal; stripping table on tokens; reversal; writer". The question that
   motivates the reversal is whether a table that reads the tokens from left
   to right could replace the three middle stages. The theorem answers it
   only together with the closure of these transducers under composition.
   That closure is standard, and I proved it in scratch:

   ```lean
   theorem tr_comp (δ₁ : S → A → S × List B) (fin₁ : S → List B) (δ₂ : T → B → T × List C)
       (fin₂ : T → List C) (u : List A) (s : S) (t : T) :
       Universal.trRun (compδ δ₁ δ₂) (compFin fin₁ δ₂ fin₂) (s, t) u =
         Universal.trRun δ₂ fin₂ t (Universal.trRun δ₁ fin₁ s u)
   theorem no_chain {T : Type} [Fintype T] (δ : T → Option Bool → T × List (Option Bool))
       (fin : T → List (Option Bool)) (t₀ : T) :
       ¬ ∀ w : List Bool, Universal.trRun SSt.wrδ (fun _ => []) ()
           (Universal.trRun δ fin t₀ (SSum.ssToks false w)) = SSt.normF w
   ```

   (`compδ` runs the second table on each word written by the first, on the
   product of the state types.) `no_chain` is the statement that explains
   the design. It is not in the repository.
4. *It is not about reductions.* Some other map computed by a finite-state
   transducer might still be a reduction from the lenient to the strict
   language. The documents say this is not proved.

### The documents

- PROGRESS: "`SSt.normF_not_transducer` proves that no deterministic
  finite-state transducer of the kind run by the generic transducer machine
  (`Universal.trRun` with finitely many states) computes `SSt.normF` on the
  bits read from left to right." Exact.
- PROGRESS, the clause before it: "One pass from left to right does not
  suffice for this map". Stronger than the theorem when read alone (D1).
- Header: the paragraph that quotes the theorem is exact ("no deterministic
  finite-state transducer in the sense of `Universal.trRun` (a finite type
  of states, a word written for every symbol read, a word written at the end
  of the input) computes `normF`"), and it says that reductions are not
  covered. The summary line and the framing "Why the tokens are reversed …
  This is a theorem" go a little further (D2).

## 7. Circularity

None. `SubsetSum.lean` does not import this file. Hardness
(`npHard_threeSat`, `ssRed_mem`, `ssRed_computable`, the normaliser) and
membership (`inP_subsetSumCanon`, `inNP_subsetSum`, `inNP_inf`,
`inP_imp_inNP`) do not use each other.
`subsetSumStrict_reducible_subsetSum` uses `inNP_subsetSumStrict` and the
earlier `npHard_subsetSum`, and is used by nothing.
`subsetSum_reducible_subsetSumStrict` is used by nothing.

## 8. Hole search

Text search of the file for `sorry`, `admit`, `axiom` (outside the
`#print axioms` lines), `native_decide`, `unsafe`, `implemented_by`,
`extern`, `opaque`, `set_option`, `macro`, `notation`, `syntax`, `elab`,
`#eval`, `partial`, `decreasing_by`, `termination_by`, `import all`,
`private`, `protected`, `local`, `scoped`, `attribute`, `irreducible`,
`noncomputable`, `universe`, `variable`: no occurrence in code ("prefix" and
"class" occur in prose). The only attribute is `@[expose] public section`.
Instances: `nq_fintype` and `cq_fintype`, with explicit proofs, on the two
inductive types `NQ` and `CQ` defined in the file, which also derive
`DecidableEq`. All uses of `decide` are on small finite propositions; there
is no `decide +kernel`. No `example`. Imports:
`PvsNpCertificates.SubsetSum` and `Mathlib.Tactic`. No machine is defined.

A metaprogram listed every constant that the module adds to the environment:
222 constants, namely 151 theorem constants, 61 definitions and 10
constants of the two inductive types. None is an axiom, an opaque constant,
unsafe or partial, and **none of the 222 depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound`**.

## 9. Recompilation, axiom lines, and 129 against 122 (point d)

```
cd formalization && ./lakew env lean PvsNpCertificates/SubsetSumStrict.lean
```

Exit code 0, no warning, 122 output lines, byte-identical to
[`replay-SubsetSumStrict.txt`](../../formalization/evidence/replay-SubsetSumStrict.txt),
at the audited commit and again at `b736cf7`.
Every line names the expected theorem and lists a subset of `propext`,
`Classical.choice`, `Quot.sound` (30 lines with all three, 58 with
`propext` and `Quot.sound`, 31 with `propext` only, 3 with no axiom).

**The count 129.** The install script counts lines that match
`^\s*theorem `, with leading white space allowed. Seven of its 129 matches
are lines 10, 11, 13, 15, 16, 17 and 18 of the header comment, which quote
seven headline statements with an indentation of four spaces. Lines that
begin with `theorem` in column 0 number 122.

**One line per theorem.** A script that follows the `namespace` and `end`
lines and skips comments finds 122 theorem declarations and 122
`#print axioms` lines: the same 122 names in the same order (the eight
top-level theorems, then the 114 helper theorems in file order). No theorem
lacks a line, no line lacks a theorem, no name is repeated, and no name has
a prime. So there was nothing to print in addition.

The 29 theorem constants beyond the 122 are generated by Lean and have no
source line: six `sizeOf` lemmas and two constructor-index lemmas of the two
inductive types, the proof terms of the two `Fintype` instances and of the
two `DecidableEq` instances (six), seven equation lemmas, and eight private
auxiliary lemmas of tactic blocks. Their axioms are covered by the list of
section 8.

## 10. Defects and document sentences (with point f)

No defect of high or medium severity. Low severity:

**D1 (low; PROGRESS; stronger than proved when read alone).** "One pass from
left to right does not suffice for this map: `SSt.normF_not_transducer`
proves …". The theorem needs finitely many states (section 6, item 1), and
it is about one transducer on bits (item 3). Replacement for that sentence:

> A finite-state transducer cannot compute this map in one pass from left
> to right: `SSt.normF_not_transducer` proves that no deterministic
> finite-state transducer of the kind run by the generic transducer machine
> (`Universal.trRun` with finitely many states) computes `SSt.normF` on the
> bits read from left to right. The theorem is about a single transducer
> with finitely many states that reads the bits; it says nothing about
> one-pass machines with unbounded memory. That no table reading the tokens
> from left to right can stand in for the stripping table and the two
> reversals follows from it only together with the closure of these
> transducers under composition, which is not formalized.

**D2 (low; header of the Lean file).** (i) Line 25: "(vi) no left-to-right
finite-state transducer computes the normaliser". "Deterministic" is
missing; the theorem and the later paragraph have it. Replacement: "(vi) no
deterministic left-to-right finite-state transducer computes the
normaliser". (ii) Lines 174–183, "Why the tokens are reversed. … This is a
theorem": the theorem is about one transducer on bits. Suggested addition
after the sentence on `SSt.canonCode_not_transducer`: "Both theorems are
about ONE transducer with finitely many states that reads the bits. The
finiteness is needed: a transducer whose state is the string read so far
computes `normF` (immediate; not stated in this file). That no table on the
tokens read from left to right, placed between the tokeniser and the
writer, computes `normF` follows from the theorems because these
transducers are closed under composition; that step is NOT formalized."
Alternatively add `tr_comp` and `no_chain` (about 40 lines) to the file.

**D3 (low; PROGRESS, section "Subset Sum with binary numbers"; now false).**
"Hardness for a strict format that admits only canonical codes is not
formalized." Replacement: "Hardness for the strict format that admits only
canonical codes is proved in `SubsetSumStrict.lean` (next section), which
composes this reduction with a normaliser."

**D4 (low; GUIDE, `SubsetSum` row; now false).** "other formats and a strict
canonical format are not formalized." Replacement: "its strict canonical
version is in `SubsetSumStrict`; other formats are not formalized."

**D5 (low; out of date).**

- GUIDE, limits list: "The NP-completeness results use decoders that accept
  every bitstring and, except for Subset Sum, unary indices and numbers."
  The first half is out of date because of the strict formats, the second
  because of `CnfSatBin.lean`, committed during this review. Replacement:
  "Most NP-completeness results use decoders that accept every bitstring
  (strict formats, in which only canonical codes are members, are treated
  for the five graph problems and for Subset Sum) and unary indices and
  numbers (binary numbers are treated for Subset Sum, and binary variable
  indices for CNF-SAT and 3-SAT in `CnfSatBin`)."
- PROGRESS, last item of "What has not been done?": "The NP-completeness
  results use unary indices and total decoders; binary encodings and
  exactly-3-literal 3-SAT are not formalized." This was already out of date
  after `SubsetSum.lean` and `StrictGraphs.lean`. Replacement: "Most
  NP-completeness results use unary indices and total decoders. Strict
  formats are formalized only for the five graph problems and for Subset
  Sum, and binary encodings only in `SubsetSum.lean` (numbers) and
  `CnfSatBin.lean` (variable indices); other binary encodings and
  exactly-3-literal 3-SAT are not formalized."

  Both replacements name `CnfSatBin.lean` so that they are true of the
  repository as it stands; I did not audit that file, and its own audit may
  propose changes to the same two sentences.
- RESEARCH_DIRECTION, list of open obligations: "a strict canonical format
  for Subset Sum." Replacement: "binary formats for Subset Sum other than
  the one formalized (its strict canonical version is done, in
  `SubsetSumStrict.lean`)."

**D6 (low; README; incomplete).** The row lists the module
`SubsetSumStrict`, but its text says only "Subset Sum with numbers in binary
is NP-complete". Replacement: "Subset Sum with numbers in binary is
NP-complete, also for a strict format in which only canonical codes are
members".

**D7 (low; PROGRESS, section "Strict-format graph problems"; now
ambiguous).** "No general reduction from a lenient language to its strict
version is formalized." True of the graph languages only. Replacement: "No
general reduction from a lenient graph language to its strict version is
formalized (for Subset Sum one is; see the section on its strict format
below)."

**D8 (information; tooling).** The install script's count of theorems
includes indented lines of the header comment (section 9). Nothing is
missing. Suggested pattern: `^theorem `.

**Status line (PROGRESS).** "kernel-checked; not yet independently audited."
Replacement: "kernel-checked; independently audited", followed by a link to
this report, in the style of the neighbouring sections.

**Observation outside the brief.** GUIDE says "about 25,000 lines of
proofs". The Lean sources had 43 212 lines at the audited commit and have
48 777 at `b736cf7`. This was out of date before this file. Replacement:
"more than 48,000 lines".

**Checked and found adequate.**

- PROGRESS, the new section, every sentence other than D1: the three
  definitions; the list of theorems; "exactly when it is the canonical code
  of a yes-instance … no other string is a member"; the paragraph "What
  strict means here", including "zero is the empty row" and the three
  examples of non-canonical strings; "The list itself is not constrained";
  the paragraph on the normaliser, including "for every `w`" and "at most
  two symbols longer"; "this is a general reduction from the lenient
  language to the strict one"; the composite and
  `SSt.ssRed_notMem_subsetSumCanon`; "No new Turing machine is defined" and
  the count of machines; "a seven-state automaton"; the two conventions; the
  list of what is not proved.
- The `SubsetSumStrict` row of GUIDE: exact.
- `docs/LEAN_VERIFICATION.md` names `SubsetSumCanon`, `SubsetSumStrict`,
  `inP_subsetSumCanon`, `subsetSum_reducible_subsetSumStrict`,
  `subsetSumStrict_npComplete`, `SSt.normF_spec`, `SSt.mem_subsetSumStrict`:
  all exist with the stated meaning, and every theorem among them has an
  axiom line.
- The header of the Lean file, apart from D2: I compared every paragraph
  with the statements, including the list of hypotheses of helper theorems
  and the description of the three tables.
- The research syntheses do not mention Subset Sum. The earlier
  [audit of `SubsetSum.lean`](2026-12-24-subset-sum-independent-audit.md)
  says that hardness for a strict format is "not formalized anywhere"; it is
  a dated record of the state it audited and needs no change.

## Non-standard conventions and my judgement

- **The strict language is defined as an intersection**
  `SubsetSumCanon ⊓ SubsetSum`, for the convenience of the NP proof. The
  documents say so, and `SSt.mem_subsetSumStrict` gives the direct
  description. Harmless.
- **Zero is the empty row.** The numeral consisting of one zero digit is
  rejected by the strict format (`SSt.zeroDigit_notMem_subsetSumCanon`).
  This comes from `Nat.bits` and is unusual: a textbook format would write
  zero as `0`. PROGRESS states it ("zero is the empty row") without listing
  it among the conventions chosen for convenience. It does not affect the
  theorem.
- **Strings with no complete number go to `false, false`.** Forced up to the
  choice of the member; stated in the documents.
- **Strictness is syntactic only.** No bound on the target, no condition on
  the list. Stated.
- **Inherited from `SubsetSum.lean`:** the three-token code in which bit 0
  takes one symbol and bit 1 two, least significant bit first, target
  first; "3-SAT" is the repository's `ThreeSat` (at most three literals,
  unary variable indices). The section says that this is still the one
  binary format of that file and that no translation between formats is
  proved.
- **The tokens are read in reverse** by the stripping table, and the
  automaton has a dead state. Devices of the proof; the statements
  `SSt.normF_spec` and `SSt.canonDec_iff` do not mention them.

None of these weakens the theorem as stated. The result is NP-completeness
of the set of canonical codes of yes-instances for one binary encoding; it
says nothing about other encodings.

## What my tests did not cover

- Exhaustive tests stop at length 20 for strings and at length 13 for the
  inputs of the composite. Beyond that there are only sampled and structured
  strings of up to 3000 symbols and 16 formulas. The general statements are
  kernel-checked; the tests are exploration.
- No machine was run. The `TM2ComputableInPolyTime` terms are not executed
  and no running time was measured.
- The NP verifier inside `inNP_inf` is not exposed. I ran only the
  conjunction `canonDec x && ssV (x, c)`, without the packing of the two
  certificates and the length checks.
- My recogniser and normaliser read the three tokens as the documents
  describe them. An error shared by that description and my reading would
  escape the comparison with my parser; the enumeration of the image of
  `encodeSS`, which uses the repository's encoder, does not depend on it.
- I did not re-audit the imported machines, `ssRed`, `ssV`, `inNP_inf` or
  `inP_imp_inNP`, and I did not run `lakew build` or the replay script (not
  permitted in this review).

## Unresolved steps and next obligations

1. Nothing in the file is unresolved.
2. The chain form of the transducer theorem (`tr_comp`, `no_chain` above) is
   proved only in scratch. Either add it to the file or word the header as
   in D2.
3. An explicit map from the strict to the lenient language (the identity on
   canonical codes, a fixed canonical no-instance such as `encodeSS [] 1`
   elsewhere) is not formalized; only the corollary through the generic
   chain is.
4. Whether some deterministic finite-state transducer is a reduction from
   the lenient to the strict language is not settled.
5. Other binary formats (big-endian, a width field, zero written as `0`) and
   translations between formats; unary Subset Sum in P: not formalized.

## Scope and outcome of this review

One reviewer, one pass, 1646 lines of Lean and four documents. Performed:
exact statements and proof terms; reading of all definitions; kernel-checked
scratch bridge, 65 concrete statements and four theorems about transducers;
independent recogniser and normaliser compared exhaustively up to length 20
and on 20 000 pseudo-random and 20 000 structured test cases; enumeration of
the image of `encodeSS`; exploration of the composite on 16 399 inputs; an
attack on the verifier conjunction; hole search and a list of all 222
constants with their axioms; recompilation and comparison with the evidence;
the 129/122 discrepancy explained; every document sentence compared with the
statements.

Verdict: **accepted. No high or medium defect.** The strict language is the
set of canonical codes of yes-instances; the normaliser is one fixed
polynomial-time map that is a reduction from the lenient language on every
bitstring; hardness and membership are assembled from it and from audited
earlier results. Recommended document changes: D1, D3 to D7 and the status
line; in the Lean header: D2. This review is itself an AI agent's written
judgement and has not been checked by a person.
