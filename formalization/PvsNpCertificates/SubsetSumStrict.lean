module

public import PvsNpCertificates.SubsetSum
import Mathlib.Tactic

/-!
NP-completeness of SUBSET SUM with numbers in binary for a STRICT instance
format, for the classes of `Statement.lean`:

    theorem inP_subsetSumCanon : InP SubsetSumCanon
    theorem subsetSum_reducible_subsetSumStrict :
        PolyTimeReducible SubsetSum SubsetSumStrict
    theorem threeSat_reducible_subsetSumStrict :
        PolyTimeReducible ThreeSat SubsetSumStrict
    theorem inNP_subsetSumStrict : InNP SubsetSumStrict
    theorem npHard_subsetSumStrict : NPHard SubsetSumStrict
    theorem subsetSumStrict_npComplete : NPComplete SubsetSumStrict
    theorem pEqNP_iff_inP_subsetSumStrict : PEqNP ↔ InP SubsetSumStrict

All seven are proved unconditionally in this file, on top of
`SubsetSum.lean`. Every stage is complete: (i) canonical rows and canonical
codes; (ii) the normaliser `SSt.normF` and its exact specification for every
bitstring; (iii) the automaton that decides canonical codes; (iv) polynomial
time for both; (v) the assembly. A further result explains the design:
(vi) no deterministic left-to-right finite-state transducer computes the
normaliser. Nothing is conditional and nothing is left unproved. This is
classical material (Karp 1972, together with a routine normalisation of the
instance format). Nothing here bears on whether P = NP.

## Why this file exists

`SubsetSum.lean` proves Subset Sum NP-complete for a LENIENT code. The decoder
`SSum.decodeSS` is total: every bitstring is an instance, a number may be
written with leading zeros, whatever follows the last complete number is
dropped, and a string without a complete number is the instance with the
empty list and target `0`, a yes-instance. The reduction from 3-SAT of that
file writes fixed-width digits, and its output is never a canonical code
`SSum.encodeSS xs t` (`SSt.ssRed_notMem_subsetSumCanon`, proved here: its
first row ends with a zero bit). The audit of that file noted that hardness
for a strict format, in which only canonical codes are members, was not
formalized. This file formalizes it, with a normalisation map that is a
reduction from the lenient language to the strict one.

## The strict format

    def SubsetSumCanon : Language Bool :=
      {w | ∃ (xs : List ℕ) (t : ℕ), w = SSum.encodeSS xs t}
    def SubsetSumStrict : Language Bool := SubsetSumCanon ⊓ SubsetSum

Recall from `SubsetSum.lean` that
`SSum.encodeSS xs t = SSum.encRows ((t :: xs).map Nat.bits)`: the target comes
first, then the numbers of the list in order; a number is the row of its
binary digits `Nat.bits`, least significant bit first, without leading zeros
(the number `0` is the empty row); a row is written with the three tokens
bit 0 ↦ `true`, bit 1 ↦ `false, true`, end of number ↦ `false, false`.

`SSt.mem_subsetSumStrict`: a string is in the strict language exactly when it
is the canonical code of a yes-instance,

    w ∈ SubsetSumStrict ↔ ∃ xs t, w = SSum.encodeSS xs t ∧ SSum.HasSub xs t.

The canonical code is injective (`SSum.encodeSS_injective`), and a member of
the strict language is the canonical code of its own decoded instance
(`SSt.mem_subsetSumStrict_iff_decode`). On canonical codes the two languages
agree (`SSt.encodeSS_mem_subsetSumStrict`, `SSum.encodeSS_mem_subsetSum`).

What "strict" requires. Let `SSt.CanonRow r := r.getLast? ≠ some false` (the
row does not end with a zero bit). `SSt.mem_subsetSumCanon_iff_rows`:

    w ∈ SubsetSumCanon ↔ ∃ R, w = SSum.encRows R ∧ R ≠ [] ∧ ∀ r ∈ R, CanonRow r

and `SSt.mem_subsetSumCanon_iff_parse` is the same statement with
`R = SSum.ssRows w`, the parse of `w` by the lenient decoder. So a canonical
code is described by three conditions.

* Complete numbers only, and nothing after the last number. The string is
  exactly the code of its rows. A code of rows followed by a non-empty
  fragment without a complete number is not canonical
  (`SSt.append_notMem_subsetSumCanon`); in particular a canonical code
  followed by one more symbol is not (`SSt.trailing_notMem_subsetSumCanon`).
  Every bitstring is the code of its rows followed by a fragment without a
  complete number, and the rows are determined by this
  (`SSt.exists_fragment`, `SSt.fragment_unique`).
* At least one number, the target. The empty string and the strings
  `true ^ k` are not canonical (`SSt.nil_notMem_subsetSumCanon`,
  `SSt.replicate_true_notMem_subsetSumCanon`), although the lenient decoder
  reads them as the empty list with target `0`. The canonical code of that
  instance is `false, false` (`SSt.encodeSS_nil_zero`,
  `SSt.ff_mem_subsetSumCanon`).
* No leading zeros. No row ends with a zero bit; equivalently, every row is
  `Nat.bits` of its value (`SSt.canonRow_iff_bits`). The number zero is the
  empty row: the code of the single row `0` is not canonical
  (`SSt.zeroDigit_notMem_subsetSumCanon`), and neither is the code of the
  single row `1, 0`, the number one with a leading zero
  (`SSt.leadingZero_notMem_subsetSumCanon`). In general a code of rows is
  canonical exactly when there is at least one row and no row ends with a
  zero bit (`SSt.encRows_mem_subsetSumCanon`).

What is NOT required. Every `SSum.encodeSS xs t` is canonical
(`SSt.encodeSS_mem_subsetSumCanon`): the list may be empty, may contain `0`
and equal numbers, and is in any order, and the target is not bounded by the
sum of the list.

What stays as in `SubsetSum.lean`. This is still the ONE binary format of
that file: little-endian rows, the three-token prefix code, the target first,
no width field. Other binary formats (big-endian, a separator symbol, a width
field, decimal) are not formalized, and no translation between formats is
proved. The size of a code is as there: a number `n` takes at most
`2 * Nat.size n + 2` symbols (`SSum.encNum_bits_length_le`).

## The normaliser

    def SSt.normF (w : List Bool) : List Bool :=
      Universal.trRun wrδ (fun _ => []) ()
        (Universal.trRun stδ stFin .init (SSum.ssToks false w).reverse).reverse

`SSt.normF_spec`, for EVERY bitstring `w`:

    normF w = SSum.encodeSS (SSum.decodeSS w).1 (SSum.decodeSS w).2

So `normF w` is the canonical code of the instance that the lenient decoder
reads in `w`. In terms of rows (`SSt.normF_rows`):
`normF w = SSum.encRows (normRows (SSum.ssRows w))`, where `SSt.normRows R` is
`[[]]` if `R = []` and `R.map strip` otherwise, and `SSt.strip r` is the row
`r` without its final zero bits; `SSt.bits_bitsVal` states
`Nat.bits (bitsVal r) = strip r`. That is:

* a string with at least one complete number is sent to the code of its
  rows, with the leading zeros of every number deleted; the fragment after
  the last complete number is dropped (`SSt.normF_encRows_append`);
* a string without a complete number (for example the empty string, a
  string `true ^ k`, an unfinished number) is sent to `false, false`
  (`SSt.normF_of_rows_nil`, `SSt.normF_nil`, `SSt.normF_replicate_true`), the
  canonical code of the instance `([], 0)` that the lenient decoder assigns
  to it.

Consequences, each for every bitstring `w`:
`decodeSS (normF w) = decodeSS w` (`SSt.decodeSS_normF`);
`w ∈ SubsetSum ↔ normF w ∈ SubsetSum` (`SSt.normF_mem_subsetSum`);
`normF w ∈ SubsetSumCanon` (`SSt.normF_mem_subsetSumCanon`); the canonical
codes are exactly the fixed points (`SSt.normF_eq_self_iff`,
`SSt.normF_of_canon`, `SSt.normF_encodeSS`), and `normF` is idempotent
(`SSt.normF_idem`); `w ∈ SubsetSum ↔ normF w ∈ SubsetSumStrict`
(`SSt.normF_mem_subsetSumStrict`); `(normF w).length ≤ w.length + 2`, and
`(normF w).length ≤ w.length` if `w` has a complete number
(`SSt.normF_length_le`, `SSt.normF_length_le_of_rows`).

This is a GENERAL reduction from the lenient language to the strict one.
`StrictGraphs.lean` proceeds differently: its hardness proofs use reductions
all of whose values are strict codes, and it formalizes no reduction from a
lenient language to its strict version.

How it is computed (`SSt.normF_computable`). No new Turing machine is written.
The normaliser is a composition (`compComputableInPolyTime`) of five machines
taken from earlier files: the generic transducer with three new transition
tables, and reversal twice.

1. The tokeniser `SSt.tkδ`, run by the generic transducer
   (`Universal.transducerComputable`). It computes `SSum.ssToks false`
   (`SSt.tk_run`), a list over the three-letter alphabet `Option Bool`
   (`some b` is the bit `b`, `none` is the end of a number). A pending
   `false` at the end of the string is dropped.
2. Reversal (`CSat.revComputable`).
3. The stripping transducer `SSt.stδ` with three states, on the REVERSED
   tokens. Before the first end-of-number token it writes nothing (these
   tokens are the fragment after the last complete number). After an
   end-of-number token it drops zero bits up to the first one bit (these are
   the final zero bits of a row). After that it copies up to the next
   end-of-number token. At the end of the input it writes one end-of-number
   token if it has seen none (`SSt.stFin`).
4. Reversal.
5. The writer `SSt.wrδ`, which writes the code `SSt.tokCode` of each token.

Why the tokens are reversed. A transducer that reads the string from left to
right cannot delete the final zero bits of a row, because a run of zero bits
is final only if the end of the number follows it. This is a theorem:
`SSt.normF_not_transducer` says that no deterministic finite-state transducer
in the sense of `Universal.trRun` (a finite type of states, a word written
for every symbol read, a word written at the end of the input) computes
`normF`, and `SSt.canonCode_not_transducer` says the same of the map
`w ↦ encodeSS (decodeSS w).1 (decodeSS w).2`. Both theorems are about ONE
transducer with finitely many states that reads the bits. The finiteness is
needed: a transducer whose state is the string read so far computes `normF`
(immediate; not stated in this file). That no table on the tokens read from
left to right, placed between the tokeniser and the writer, computes `normF`
follows from the theorems because these transducers are closed under
composition; that step is NOT formalized. Nor do the theorems say that no
such transducer is a reduction from the lenient language to the strict one;
a reduction need not be this map. One further remark is NOT formalized: the
reversal is applied to tokens, not to bits, because the three bit codes form
a prefix code that is not a suffix code (`true` is a suffix of
`false, true`).

## Canonical codes are decidable in polynomial time

`SSt.canonDec w` runs the automaton `SSt.cnδ` with the generic transducer and
scans its output for `true` (`anyComputableInPolyTime`). A live state is a
pending `false` together with the class of the last token (a one bit or
nothing yet, a zero bit, an end of number); there is one dead state, entered
when an end-of-number token follows a zero bit; seven states in all. Nothing
is written before the end of the input, where `true` is written exactly if
nothing is pending and the last token is an end of number.
`SSt.canonDec_iff : w ∈ SubsetSumCanon ↔ canonDec w = true`, and
`SSt.canonDec_iff_normF : canonDec w = true ↔ normF w = w`.

## The theorems

* `inP_subsetSumCanon`: the decider is `SSt.canonDec`.
* `inNP_subsetSumStrict`: from `inNP_subsetSum`, `inP_imp_inNP` and
  `inNP_inf`.
* `subsetSum_reducible_subsetSumStrict`: the reduction is `SSt.normF`.
* `threeSat_reducible_subsetSumStrict`: the reduction is
  `w ↦ SSt.normF (SSum.ssRed w)`, the reduction of `SubsetSum.lean` followed
  by the normaliser (`SSt.normF_ssRed_mem`, `SSt.normF_ssRed_computable`). Its
  value is the canonical code of the instance whose target and numbers are
  the values of the rows `SSum.redRows` (`SSt.normF_ssRed_spec`).
* `npHard_subsetSumStrict`: from `npHard_threeSat` and the previous item.
* `subsetSumStrict_reducible_subsetSum` is a corollary of the NP-hardness of
  `SubsetSum`; its reduction passes through the generic chain of
  `Universal.lean` and `CircuitSat.lean` and is not an explicit map.

## Conventions chosen for the convenience of the proof

* `SubsetSumStrict` is defined as the intersection
  `SubsetSumCanon ⊓ SubsetSum`, so that membership in NP follows from closure
  under intersection; `SSt.mem_subsetSumStrict` is the direct description.
* `SSt.CanonRow` is the syntactic condition "does not end with a zero bit";
  its equivalence with "is `Nat.bits` of its value" is
  `SSt.canonRow_iff_bits`.
* The normaliser sends every string without a complete number to
  `false, false`, a member of the strict language. A reduction has to send
  these strings to some member of the strict language, because they are
  members of the lenient one (`SSum.mem_subsetSum_of_rows_nil`);
  `false, false` is the canonical code of the instance that the lenient
  decoder assigns to them.
* The dead state of the automaton and the reversed reading order of the
  stripping transducer are devices of the proof; the statements
  `SSt.canonDec_iff` and `SSt.normF_spec` do not mention them.

Hypotheses of helper theorems. `SSt.normF_spec`, `SSt.normF_rows`,
`SSt.canonDec_iff`, `SSt.normF_mem_subsetSumStrict`, `SSt.mem_subsetSumStrict`
and the top-level theorems have no hypotheses. The other helper theorems
carry exactly the hypotheses written in their statements; for example
`SSt.normF_encRows_append` needs a non-empty list of rows and a fragment
without a complete number, `SSt.bits_bitsVal_of_canon` a canonical row,
`SSt.cn_row` a canonical row that, if empty, does not follow a zero bit, and
`SSt.normF_not_transducer` a finite type of states (`Fintype`).

## What is not proved

* Other binary formats and translations between formats (see above).
* An explicit reduction from the strict language to the lenient one; only
  the corollary through the generic chain is stated.
* That no finite-state transducer reading from left to right is a reduction
  from the lenient language to the strict one (only that none computes the
  normaliser), and the remark about suffix codes.
* That Subset Sum with numbers in unary is in P (not formalized in
  `SubsetSum.lean` either).
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-! ## Part 1. Definitions -/

namespace SSt

open SSum

/-! ### Canonical rows -/

/-- A bit row (least significant bit first) is canonical: it does not end
with a zero bit, that is, the number has no leading zero. The empty row, the
number `0`, is canonical. -/
def CanonRow (r : List Bool) : Prop := r.getLast? ≠ some false

/-- The row without its final zero bits (the leading zeros of the number). -/
def strip (r : List Bool) : List Bool := (r.reverse.dropWhile fun b => !b).reverse

/-- The rows written by the normaliser for a string with the rows `R`: the
stripped rows, or one empty row (the target `0`) when there is no row. -/
def normRows (R : List (List Bool)) : List (List Bool) := if R = [] then [[]] else R.map strip

/-! ### The normaliser -/

/-- The tokeniser `SSum.ssToks` as a transducer; the state is a pending
`false`. -/
def tkδ : Bool → Bool → Bool × List (Option Bool)
  | false, true => (false, [some false])
  | false, false => (true, [])
  | true, true => (false, [some true])
  | true, false => (false, [none])

/-- The states of the stripping transducer, which reads the tokens in
REVERSE order: no end-of-number token seen yet; just after an end-of-number
token, or after zero bits that follow one (these are the final zero bits of a
row); after a one bit of the current row. -/
inductive NQ
  | init
  | skip
  | copy
  deriving DecidableEq

instance nq_fintype : Fintype NQ :=
  ⟨{.init, .skip, .copy}, fun x => by cases x <;> simp⟩

/-- The stripping transducer on the reversed token list. Tokens before the
first end-of-number token (the fragment after the last complete number) are
dropped; after an end-of-number token, zero bits are dropped up to the first
one bit; everything else is copied. -/
def stδ : NQ → Option Bool → NQ × List (Option Bool)
  | .init, some _ => (.init, [])
  | .init, none => (.skip, [none])
  | .skip, some false => (.skip, [])
  | .skip, some true => (.copy, [some true])
  | .skip, none => (.skip, [none])
  | .copy, some b => (.copy, [some b])
  | .copy, none => (.skip, [none])

/-- At the end of the input: if no end-of-number token was seen, write one
(the string had no complete number; the output is the code of the target `0`
with the empty list). -/
def stFin : NQ → List (Option Bool)
  | .init => [none]
  | _ => []

/-- The code of a token: a bit, or (`none`) the end of a number. -/
def tokCode : Option Bool → List Bool
  | some b => tokBit b
  | none => [false, false]

/-- The writer: a transducer with one state that writes the code of each
token. -/
def wrδ : Unit → Option Bool → Unit × List Bool := fun _ u => ((), tokCode u)

/-- The normaliser: tokenise, reverse, strip, reverse, write. -/
def normF (w : List Bool) : List Bool :=
  Universal.trRun wrδ (fun _ => []) ()
    (Universal.trRun stδ stFin .init (ssToks false w).reverse).reverse

/-! ### The automaton for canonical codes -/

/-- The class of the last token read: a one bit or nothing yet; a zero bit;
an end of number. -/
inductive CQ
  | o
  | z
  | t
  deriving DecidableEq

instance cq_fintype : Fintype CQ :=
  ⟨{.o, .z, .t}, fun x => by cases x <;> simp⟩

/-- The state after an end-of-number token: dead (`none`) if the last token
was a zero bit. -/
def cnEnd : CQ → Option (Bool × CQ)
  | .z => none
  | _ => some (false, .t)

/-- The automaton for canonical codes, as a transducer that writes nothing
before the end of the input. A live state is a pending `false` and the class
of the last token; `none` is the dead state. -/
def cnδ : Option (Bool × CQ) → Bool → Option (Bool × CQ) × List Bool
  | none, _ => (none, [])
  | some (false, _), true => (some (false, .z), [])
  | some (false, q), false => (some (true, q), [])
  | some (true, _), true => (some (false, .o), [])
  | some (true, q), false => (cnEnd q, [])

/-- At the end of the input the automaton writes `true` exactly when nothing
is pending and the last token is an end of number. -/
def cnFin : Option (Bool × CQ) → List Bool
  | some (false, .t) => [true]
  | _ => []

/-- The decision function for canonical codes. -/
def canonDec (w : List Bool) : Bool :=
  (Universal.trRun cnδ cnFin (some (false, .o)) w).any id

end SSt

/-- The canonical codes of Subset Sum instances: exactly the strings
`SSum.encodeSS xs t`. -/
def SubsetSumCanon : Language Bool :=
  {w | ∃ (xs : List ℕ) (t : ℕ), w = SSum.encodeSS xs t}

/-- Subset Sum for the strict format: the canonical codes of yes-instances. -/
def SubsetSumStrict : Language Bool := SubsetSumCanon ⊓ SubsetSum

/-! ## Part 2. Canonical rows -/

namespace SSt

open SSum

/-! ### Rows that do not end with a zero bit -/

theorem canonRow_nil : CanonRow [] := by
  unfold CanonRow
  simp

theorem canonRow_concat_true (l : List Bool) : CanonRow (l ++ [true]) := by
  unfold CanonRow
  simp

theorem not_canonRow_concat_false (l : List Bool) : ¬ CanonRow (l ++ [false]) := by
  unfold CanonRow
  simp

/-- A canonical row that is not empty ends with a one bit. -/
theorem canonRow_cases {r : List Bool} (h : CanonRow r) : r = [] ∨ ∃ l, r = l ++ [true] := by
  rcases List.eq_nil_or_concat' r with rfl | ⟨l, b, rfl⟩
  · exact Or.inl rfl
  · cases b
    · exact absurd h (not_canonRow_concat_false l)
    · exact Or.inr ⟨l, rfl⟩

theorem canonRow_cons {b : Bool} {r : List Bool} (h : CanonRow r) (hb : r = [] → b = true) :
    CanonRow (b :: r) := by
  cases r with
  | nil =>
    rw [hb rfl]
    exact canonRow_concat_true []
  | cons c l =>
    unfold CanonRow at h ⊢
    rwa [List.getLast?_cons_cons]

theorem canonRow_tail {b : Bool} {r : List Bool} (h : CanonRow (b :: r)) :
    CanonRow r ∧ (r = [] → b = true) := by
  cases r with
  | nil =>
    refine ⟨canonRow_nil, fun _ => ?_⟩
    cases b
    · exact absurd h (not_canonRow_concat_false [])
    · rfl
  | cons c l =>
    unfold CanonRow at h ⊢
    rw [List.getLast?_cons_cons] at h
    exact ⟨h, fun h' => absurd h' (by simp)⟩

/-- The binary digits of the value of a canonical row are the row. -/
theorem bits_bitsVal_of_canon : ∀ {r : List Bool}, CanonRow r → Nat.bits (bitsVal r) = r := by
  intro r
  induction r with
  | nil => intro _; exact Nat.zero_bits
  | cons b l ih =>
    intro h
    obtain ⟨h1, h2⟩ := canonRow_tail h
    have e := ih h1
    cases b with
    | true =>
      have e2 : bitsVal (true :: l) = 2 * bitsVal l + 1 := by
        rw [uf_bitsVal_cons]
        simp
        omega
      rw [e2, Nat.bit1_bits, e]
    | false =>
      have e2 : bitsVal (false :: l) = 2 * bitsVal l := by
        rw [uf_bitsVal_cons]
        simp
      have hne : bitsVal l ≠ 0 := by
        intro h0
        rw [h0, Nat.zero_bits] at e
        exact absurd (h2 e.symm) (by decide)
      rw [e2, Nat.bit0_bits _ hne, e]

/-- The binary digits of a number form a canonical row. -/
theorem canonRow_bits (n : ℕ) : CanonRow (Nat.bits n) := by
  induction n using Nat.binaryRec' with
  | zero =>
    rw [Nat.zero_bits]
    exact canonRow_nil
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    refine canonRow_cons ih fun h0 => h ?_
    have := bitsVal_bits n
    rw [h0] at this
    exact this.symm

/-- A row is canonical exactly when it is the list of binary digits of its
value. -/
theorem canonRow_iff_bits (r : List Bool) : CanonRow r ↔ Nat.bits (bitsVal r) = r :=
  ⟨bits_bitsVal_of_canon, fun h => h ▸ canonRow_bits (bitsVal r)⟩

/-! ### Stripping the final zero bits -/

theorem strip_nil : strip [] = [] := rfl

theorem strip_concat_false (l : List Bool) : strip (l ++ [false]) = strip l := by
  simp [strip]

theorem strip_concat_true (l : List Bool) : strip (l ++ [true]) = l ++ [true] := by
  simp [strip]

theorem canonRow_strip (r : List Bool) : CanonRow (strip r) := by
  induction r using List.reverseRecOn with
  | nil => exact canonRow_nil
  | append_singleton l b ih =>
    cases b
    · rwa [strip_concat_false]
    · rw [strip_concat_true]
      exact canonRow_concat_true l

theorem bitsVal_strip (r : List Bool) : bitsVal (strip r) = bitsVal r := by
  induction r using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    cases b
    · rw [strip_concat_false, ih]
      exact (bitsVal_append_false l 1).symm
    · rw [strip_concat_true]

theorem strip_of_canon {r : List Bool} (h : CanonRow r) : strip r = r := by
  rcases canonRow_cases h with rfl | ⟨l, rfl⟩
  · rfl
  · exact strip_concat_true l

/-- The binary digits of the value of a row are the row without its final
zero bits. -/
theorem bits_bitsVal (r : List Bool) : Nat.bits (bitsVal r) = strip r := by
  rw [← bitsVal_strip, bits_bitsVal_of_canon (canonRow_strip r)]

/-- A row is its stripped row followed by zero bits. -/
theorem strip_append_false (r : List Bool) : ∃ k : ℕ, r = strip r ++ List.replicate k false := by
  induction r using List.reverseRecOn with
  | nil => exact ⟨0, rfl⟩
  | append_singleton l b ih =>
    cases b
    · obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [strip_concat_false, List.replicate_succ', ← List.append_assoc, ← hk]
    · exact ⟨0, by rw [strip_concat_true]; simp⟩

theorem canonRow_iff_strip (r : List Bool) : CanonRow r ↔ strip r = r :=
  ⟨strip_of_canon, fun h => h ▸ canonRow_strip r⟩

theorem strip_idem (r : List Bool) : strip (strip r) = strip r :=
  strip_of_canon (canonRow_strip r)

end SSt

/-! ## Part 3. The normaliser -/

namespace SSt

open SSum

/-! ### The tokeniser -/

theorem tk_run (w : List Bool) : ∀ p : Bool,
    Universal.trRun tkδ (fun _ => []) p w = ssToks p w := by
  induction w with
  | nil => intro p; cases p <;> rfl
  | cons a w ih =>
    intro p
    cases p <;> cases a
    · exact ih true
    · exact congrArg (some false :: ·) (ih false)
    · exact congrArg (none :: ·) (ih false)
    · exact congrArg (some true :: ·) (ih false)

/-! ### The stripping transducer on the reversed tokens -/

/-- The run of the stripping transducer. -/
abbrev stRun (s : NQ) (l : List (Option Bool)) : List (Option Bool) :=
  Universal.trRun stδ stFin s l

/-- Before the first end-of-number token nothing is written. -/
theorem st_init (tl rest : List (Option Bool)) (h : ∀ u ∈ tl, u ≠ none) :
    stRun .init (tl ++ rest) = stRun .init rest := by
  induction tl with
  | nil => rfl
  | cons u tl ih =>
    cases u with
    | none => exact absurd rfl (h none (by simp))
    | some b => exact ih fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- After a one bit, bits are copied. -/
theorem st_copy (bs : List Bool) (rest : List (Option Bool)) :
    stRun .copy (bs.map some ++ rest) = bs.map some ++ stRun .copy rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg (some b :: ·) ih

/-- After an end-of-number token, zero bits are skipped up to the first one
bit. -/
theorem st_skip (rest : List (Option Bool)) (bs : List Bool) :
    ∃ s : NQ, s ≠ .init ∧ stRun .skip (bs.map some ++ rest) =
      (bs.dropWhile fun b => !b).map some ++ stRun s rest := by
  induction bs with
  | nil => exact ⟨.skip, by decide, rfl⟩
  | cons b bs ih =>
    cases b with
    | false => exact ih
    | true => exact ⟨.copy, by decide, congrArg (some true :: ·) (st_copy bs rest)⟩

/-- An end-of-number token and the reversed bits of a row. -/
theorem st_row (s : NQ) (r : List Bool) (rest : List (Option Bool)) :
    ∃ s' : NQ, s' ≠ .init ∧ stRun s (none :: (r.reverse.map some ++ rest)) =
      none :: ((r.reverse.dropWhile fun b => !b).map some ++ stRun s' rest) := by
  obtain ⟨s', h1, h2⟩ := st_skip rest r.reverse
  refine ⟨s', h1, ?_⟩
  cases s <;> exact congrArg (none :: ·) h2

/-- The reversed tokens of a list of rows. -/
def revSpell (L : List (List Bool)) : List (Option Bool) :=
  L.flatMap fun r => none :: r.reverse.map some

/-- The output on the reversed tokens of a list of rows. -/
def revStrip (L : List (List Bool)) : List (Option Bool) :=
  L.flatMap fun r => none :: (r.reverse.dropWhile fun b => !b).map some

theorem st_rows (L : List (List Bool)) : ∀ s : NQ, s ≠ .init →
    stRun s (revSpell L) = revStrip L := by
  induction L with
  | nil =>
    intro s hs
    cases s
    · exact absurd rfl hs
    · rfl
    · rfl
  | cons r L ih =>
    intro s _
    obtain ⟨s', h1, h2⟩ := st_row s r (revSpell L)
    show stRun s (none :: (r.reverse.map some ++ revSpell L)) = _
    rw [h2, ih s' h1]
    rfl

theorem st_rows_init (L : List (List Bool)) :
    stRun .init (revSpell L) = if L = [] then [none] else revStrip L := by
  cases L with
  | nil => rfl
  | cons r L =>
    obtain ⟨s', h1, h2⟩ := st_row .init r (revSpell L)
    show stRun .init (none :: (r.reverse.map some ++ revSpell L)) = _
    rw [h2, st_rows L s' h1]
    rfl

theorem revSpell_append (L L' : List (List Bool)) :
    revSpell (L ++ L') = revSpell L ++ revSpell L' := List.flatMap_append

theorem revStrip_append (L L' : List (List Bool)) :
    revStrip (L ++ L') = revStrip L ++ revStrip L' := List.flatMap_append

theorem reverse_spell (R : List (List Bool)) : (vc_spell R).reverse = revSpell R.reverse := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    show ((r.map some ++ [none]) ++ vc_spell R).reverse = _
    rw [List.reverse_append, ih, List.reverse_cons, revSpell_append]
    simp [revSpell]

theorem reverse_revStrip (R : List (List Bool)) :
    (revStrip R.reverse).reverse = vc_spell (R.map strip) := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    show _ = ((strip r).map some ++ [none]) ++ vc_spell (R.map strip)
    rw [← ih, List.reverse_cons, revStrip_append, List.reverse_append]
    simp [revStrip, strip]

/-- The stripping transducer on the reversed tokens of a bitstring. -/
theorem st_toks (T : List (Option Bool)) :
    (stRun .init T.reverse).reverse = vc_spell (normRows (ssGrp [] T)) := by
  obtain ⟨tl, h1, h2⟩ := vc_toks T []
  have e : T = vc_spell (ssGrp [] T) ++ tl := by simpa using h2
  have e2 : stRun .init T.reverse = stRun .init (revSpell (ssGrp [] T).reverse) := by
    conv_lhs => rw [e]
    rw [List.reverse_append, st_init _ _ fun u hu => h1 u (List.mem_reverse.mp hu), reverse_spell]
  rw [e2, st_rows_init]
  unfold normRows
  by_cases hR : ssGrp [] T = []
  · rw [hR]
    rfl
  · have hR' : (ssGrp [] T).reverse ≠ [] := by simpa using hR
    simp only [hR, hR', ite_false]
    exact reverse_revStrip _

/-! ### The writer -/

theorem wr_run (T : List (Option Bool)) :
    Universal.trRun wrδ (fun _ => []) () T = T.flatMap tokCode := by
  induction T with
  | nil => rfl
  | cons u T ih =>
    show tokCode u ++ Universal.trRun wrδ (fun _ => []) () T = _
    rw [ih, List.flatMap_cons]

theorem code_bits (bs : List Bool) : (bs.map some).flatMap tokCode = bs.flatMap tokBit := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]
    rfl

/-- The codes of the tokens of a list of rows form the code of the rows. -/
theorem code_spell (R : List (List Bool)) : (vc_spell R).flatMap tokCode = encRows R := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    show ((r.map some ++ [none]) ++ vc_spell R).flatMap tokCode = encNum r ++ encRows R
    rw [List.flatMap_append, List.flatMap_append, ih, code_bits]
    rfl

theorem wr_spell (R : List (List Bool)) :
    Universal.trRun wrδ (fun _ => []) () (vc_spell R) = encRows R := by
  rw [wr_run, code_spell]

/-! ### Every bitstring is a code of rows followed by a fragment -/

/-- The codes of the tokens of a bitstring spell the bitstring, except for a
pending `false` at the end. -/
theorem code_toks (w : List Bool) : ∀ p : Bool,
    ∃ v : List Bool, (v = [] ∨ v = [false]) ∧
      (bif p then false :: w else w) = (ssToks p w).flatMap tokCode ++ v := by
  induction w with
  | nil =>
    intro p
    cases p
    · exact ⟨[], Or.inl rfl, rfl⟩
    · exact ⟨[false], Or.inr rfl, rfl⟩
  | cons a w ih =>
    intro p
    cases p <;> cases a
    · exact ih true
    · obtain ⟨v, hv, e⟩ := ih false
      exact ⟨v, hv, congrArg (true :: ·) e⟩
    · obtain ⟨v, hv, e⟩ := ih false
      exact ⟨v, hv, congrArg (fun l => false :: false :: l) e⟩
    · obtain ⟨v, hv, e⟩ := ih false
      exact ⟨v, hv, congrArg (fun l => false :: true :: l) e⟩

theorem bits_of_ne_none (tl : List (Option Bool)) (h : ∀ u ∈ tl, u ≠ none) :
    ∃ bs : List Bool, tl = bs.map some := by
  induction tl with
  | nil => exact ⟨[], rfl⟩
  | cons u tl ih =>
    obtain ⟨bs, rfl⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    cases u with
    | none => exact absurd rfl (h none (by simp))
    | some b => exact ⟨b :: bs, rfl⟩

/-- Every bitstring is the code of its rows followed by a fragment without a
complete number. -/
theorem exists_fragment (w : List Bool) :
    ∃ v : List Bool, w = encRows (ssRows w) ++ v ∧ ssRows v = [] := by
  obtain ⟨v, hv, e⟩ := code_toks w false
  obtain ⟨tl, h1, h2⟩ := vc_toks (ssToks false w) []
  obtain ⟨bs, rfl⟩ := bits_of_ne_none tl h1
  have e1 : ssToks false w = vc_spell (ssRows w) ++ bs.map some := by
    simpa [ssRows] using h2
  have e2 : w = encRows (ssRows w) ++ (bs.flatMap tokBit ++ v) := by
    have e3 : w = (ssToks false w).flatMap tokCode ++ v := e
    rw [e1, List.flatMap_append, code_spell, code_bits, List.append_assoc] at e3
    exact e3
  refine ⟨bs.flatMap tokBit ++ v, e2, ?_⟩
  rcases hv with rfl | rfl
  · rw [List.append_nil]
    exact ssRows_bits bs
  · exact ssRows_bits_false bs

/-- The decomposition is unique. -/
theorem fragment_unique {w : List Bool} {R : List (List Bool)} {v : List Bool}
    (h : w = encRows R ++ v) (hv : ssRows v = []) : R = ssRows w := by
  rw [h, ssRows_encRows_append R v hv]

/-! ### The specification of the normaliser -/

/-- The normaliser in terms of rows, for every bitstring: the code of the
stripped rows of the string, or of one empty row if the string has no
complete number. -/
theorem normF_rows (w : List Bool) : normF w = encRows (normRows (ssRows w)) := by
  unfold normF
  rw [st_toks, wr_spell]
  rfl

theorem map_bits_bitsVal (R : List (List Bool)) :
    (R.map bitsVal).map Nat.bits = R.map strip := by
  induction R with
  | nil => rfl
  | cons r R ih => rw [List.map_cons, List.map_cons, List.map_cons, bits_bitsVal, ih]

theorem map_bits_bitsVal_of_canon (R : List (List Bool)) (h : ∀ r ∈ R, CanonRow r) :
    (R.map bitsVal).map Nat.bits = R := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    rw [List.map_cons, List.map_cons, bits_bitsVal_of_canon (h r (by simp)),
      ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr')]

/-- The canonical code of the instance given by the values of rows. -/
theorem encodeSS_map_bitsVal (r : List Bool) (R : List (List Bool)) :
    encodeSS (R.map bitsVal) (bitsVal r) = encRows ((r :: R).map strip) := by
  unfold encodeSS
  rw [← List.map_cons, map_bits_bitsVal]

/-- The canonical code of the decoded instance, in terms of rows. -/
theorem encodeSS_decode_rows (w : List Bool) :
    encodeSS (decodeSS w).1 (decodeSS w).2 = encRows (normRows (ssRows w)) := by
  unfold decodeSS normRows
  cases ssRows w with
  | nil => simp [encodeSS]
  | cons r R => simpa using encodeSS_map_bitsVal r R

/-- The normaliser writes the canonical code of the decoded instance, for
EVERY bitstring. -/
theorem normF_spec (w : List Bool) : normF w = encodeSS (decodeSS w).1 (decodeSS w).2 := by
  rw [normF_rows, encodeSS_decode_rows]

/-- The normaliser does not change the decoded instance. -/
theorem decodeSS_normF (w : List Bool) : decodeSS (normF w) = decodeSS w := by
  rw [normF_spec, decodeSS_encodeSS]

/-- The rows of the normal form. -/
theorem ssRows_normF (w : List Bool) : ssRows (normF w) = normRows (ssRows w) := by
  rw [normF_rows, ssRows_encRows]

/-- A string without a complete number is sent to `false, false`, the
canonical code of the empty list with target `0`. -/
theorem normF_of_rows_nil {w : List Bool} (h : ssRows w = []) : normF w = [false, false] := by
  rw [normF_rows, h]
  rfl

/-- On a code of at least one row followed by a fragment without a complete
number, the normaliser strips every row and drops the fragment. -/
theorem normF_encRows_append (R : List (List Bool)) (v : List Bool) (hR : R ≠ [])
    (hv : ssRows v = []) : normF (encRows R ++ v) = encRows (R.map strip) := by
  rw [normF_rows, ssRows_encRows_append R v hv]
  unfold normRows
  simp only [hR, ite_false]

theorem normF_encRows (R : List (List Bool)) (hR : R ≠ []) :
    normF (encRows R) = encRows (R.map strip) := by
  have h := normF_encRows_append R [] hR rfl
  rwa [List.append_nil] at h

/-- The normaliser preserves membership in the lenient language. -/
theorem normF_mem_subsetSum (w : List Bool) : w ∈ SubsetSum ↔ normF w ∈ SubsetSum := by
  show HasSub (decodeSS w).1 (decodeSS w).2 ↔
    HasSub (decodeSS (normF w)).1 (decodeSS (normF w)).2
  rw [decodeSS_normF]

/-! ### The normal form is not longer than the string -/

theorem encNum_strip_length_le (r : List Bool) :
    (encNum (strip r)).length ≤ (encNum r).length := by
  obtain ⟨k, hk⟩ := strip_append_false r
  conv_rhs => rw [hk]
  simp only [encNum, List.flatMap_append, List.length_append]
  omega

theorem encRows_strip_length_le (R : List (List Bool)) :
    (encRows (R.map strip)).length ≤ (encRows R).length := by
  induction R with
  | nil => exact Nat.le_refl _
  | cons r R ih =>
    show (encNum (strip r) ++ encRows (R.map strip)).length ≤ (encNum r ++ encRows R).length
    rw [List.length_append, List.length_append]
    have := encNum_strip_length_le r
    omega

/-- The code of the rows of a string is not longer than the string. -/
theorem encRows_ssRows_length_le (w : List Bool) : (encRows (ssRows w)).length ≤ w.length := by
  obtain ⟨v, h, -⟩ := exists_fragment w
  conv_rhs => rw [h]
  rw [List.length_append]
  omega

/-- If the string has a complete number, its normal form is not longer than
the string. -/
theorem normF_length_le_of_rows {w : List Bool} (h : ssRows w ≠ []) :
    (normF w).length ≤ w.length := by
  rw [normF_rows]
  unfold normRows
  simp only [h, ite_false]
  exact (encRows_strip_length_le _).trans (encRows_ssRows_length_le w)

/-- The normal form is at most two symbols longer than the string. -/
theorem normF_length_le (w : List Bool) : (normF w).length ≤ w.length + 2 := by
  by_cases h : ssRows w = []
  · rw [normF_of_rows_nil h]
    simp
  · exact (normF_length_le_of_rows h).trans (Nat.le_add_right _ _)

end SSt

/-! ## Part 4. Canonical codes -/

namespace SSt

open SSum

/-! ### Values and fixed points of the normaliser -/

theorem encodeSS_mem_subsetSumCanon (xs : List ℕ) (t : ℕ) : encodeSS xs t ∈ SubsetSumCanon :=
  ⟨xs, t, rfl⟩

/-- Every value of the normaliser is a canonical code. -/
theorem normF_mem_subsetSumCanon (w : List Bool) : normF w ∈ SubsetSumCanon :=
  ⟨_, _, normF_spec w⟩

/-- Canonical codes are fixed points of the normaliser. -/
theorem normF_encodeSS (xs : List ℕ) (t : ℕ) : normF (encodeSS xs t) = encodeSS xs t := by
  rw [normF_spec, decodeSS_encodeSS]

theorem normF_of_canon {w : List Bool} (h : w ∈ SubsetSumCanon) : normF w = w := by
  obtain ⟨xs, t, rfl⟩ := h
  exact normF_encodeSS xs t

/-- The normaliser is idempotent. -/
theorem normF_idem (w : List Bool) : normF (normF w) = normF w :=
  normF_of_canon (normF_mem_subsetSumCanon w)

/-- The canonical codes are exactly the fixed points of the normaliser. -/
theorem normF_eq_self_iff (w : List Bool) : normF w = w ↔ w ∈ SubsetSumCanon :=
  ⟨fun h => h ▸ normF_mem_subsetSumCanon w, normF_of_canon⟩

/-! ### Characterisations of the canonical codes -/

/-- A string is a canonical code exactly when it is the canonical code of its
own decoded instance. -/
theorem mem_subsetSumCanon_iff_decode (w : List Bool) :
    w ∈ SubsetSumCanon ↔ w = encodeSS (decodeSS w).1 (decodeSS w).2 := by
  constructor
  · rintro ⟨xs, t, rfl⟩
    rw [decodeSS_encodeSS]
  · intro h
    exact ⟨_, _, h⟩

/-- The code of rows is injective. -/
theorem encRows_injective {R R' : List (List Bool)} (h : encRows R = encRows R') : R = R' := by
  have h1 := congrArg ssRows h
  rwa [ssRows_encRows, ssRows_encRows] at h1

/-- Syntactic characterisation: a string is a canonical code exactly when it
is the code of a non-empty list of rows none of which ends with a zero bit. -/
theorem mem_subsetSumCanon_iff_rows (w : List Bool) :
    w ∈ SubsetSumCanon ↔
      ∃ R : List (List Bool), w = encRows R ∧ R ≠ [] ∧ ∀ r ∈ R, CanonRow r := by
  constructor
  · rintro ⟨xs, t, rfl⟩
    refine ⟨(t :: xs).map Nat.bits, rfl, by simp, ?_⟩
    intro r hr
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hr
    exact canonRow_bits n
  · rintro ⟨R, rfl, hne, hR⟩
    cases R with
    | nil => exact absurd rfl hne
    | cons r R =>
      refine ⟨R.map bitsVal, bitsVal r, ?_⟩
      show _ = encRows ((bitsVal r :: R.map bitsVal).map Nat.bits)
      rw [← List.map_cons, map_bits_bitsVal_of_canon _ hR]

/-- A code of rows is canonical exactly when there is at least one row and no
row ends with a zero bit. -/
theorem encRows_mem_subsetSumCanon (R : List (List Bool)) :
    encRows R ∈ SubsetSumCanon ↔ R ≠ [] ∧ ∀ r ∈ R, CanonRow r := by
  rw [mem_subsetSumCanon_iff_rows]
  constructor
  · rintro ⟨R', h, hne, hR⟩
    rw [encRows_injective h]
    exact ⟨hne, hR⟩
  · rintro ⟨hne, hR⟩
    exact ⟨R, rfl, hne, hR⟩

/-- Syntactic characterisation through the parse of the string: the string is
exactly the code of its complete numbers (so nothing follows the last
number), there is at least one number, and no number ends with a zero bit. -/
theorem mem_subsetSumCanon_iff_parse (w : List Bool) :
    w ∈ SubsetSumCanon ↔
      w = encRows (ssRows w) ∧ ssRows w ≠ [] ∧ ∀ r ∈ ssRows w, CanonRow r := by
  rw [mem_subsetSumCanon_iff_rows]
  constructor
  · rintro ⟨R, rfl, hne, hR⟩
    rw [ssRows_encRows]
    exact ⟨rfl, hne, hR⟩
  · rintro ⟨h, hne, hR⟩
    exact ⟨ssRows w, h, hne, hR⟩

/-- A code followed by a non-empty fragment without a complete number is not
a canonical code. -/
theorem append_notMem_subsetSumCanon (R : List (List Bool)) (v : List Bool)
    (hv : ssRows v = []) (hne : v ≠ []) : encRows R ++ v ∉ SubsetSumCanon := by
  rw [mem_subsetSumCanon_iff_parse, ssRows_encRows_append R v hv]
  rintro ⟨h, -, -⟩
  have h1 := congrArg List.length h
  rw [List.length_append] at h1
  have h2 : v.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
  omega

end SSt

/-! ## Part 5. The automaton for canonical codes -/

namespace SSt

open SSum

/-! ### Runs of the automaton -/

/-- The run of the automaton for canonical codes. -/
abbrev cnRun (s : Option (Bool × CQ)) (w : List Bool) : List Bool :=
  Universal.trRun cnδ cnFin s w

theorem cn_dead (w : List Bool) : cnRun none w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- The bits of a row lead from a live state without a pending `false` to
such a state. -/
theorem cn_bits (rest : List Bool) (bs : List Bool) : ∀ q : CQ,
    ∃ q' : CQ, cnRun (some (false, q)) (bs.flatMap tokBit ++ rest) =
      cnRun (some (false, q')) rest := by
  induction bs with
  | nil => exact fun q => ⟨q, rfl⟩
  | cons b bs ih =>
    intro q
    cases b
    · exact ih .z
    · exact ih .o

/-- A canonical row, with its end, leads to the state "end of number",
provided that an empty row does not follow a zero bit. -/
theorem cn_row (rest : List Bool) {r : List Bool} (hr : CanonRow r) {q : CQ}
    (hq : r = [] → q ≠ .z) :
    cnRun (some (false, q)) (encNum r ++ rest) = cnRun (some (false, .t)) rest := by
  rcases canonRow_cases hr with rfl | ⟨l, rfl⟩
  · have h := hq rfl
    cases q
    · rfl
    · exact absurd rfl h
    · rfl
  · obtain ⟨q', h⟩ := cn_bits ([false, true, false, false] ++ rest) l q
    have e : encNum (l ++ [true]) ++ rest =
        l.flatMap tokBit ++ ([false, true, false, false] ++ rest) := by
      simp [encNum, tokBit]
    rw [e, h]
    rfl

theorem cn_rows (R : List (List Bool)) (hR : ∀ r ∈ R, CanonRow r) :
    cnRun (some (false, .t)) (encRows R) = [true] := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    show cnRun (some (false, .t)) (encNum r ++ encRows R) = [true]
    rw [cn_row _ (hR r (by simp)) (fun _ => by decide),
      ih fun r' hr' => hR r' (List.mem_cons_of_mem _ hr')]

/-- The automaton accepts the code of a non-empty list of canonical rows. -/
theorem canonDec_encRows (R : List (List Bool)) (hne : R ≠ []) (hR : ∀ r ∈ R, CanonRow r) :
    canonDec (encRows R) = true := by
  cases R with
  | nil => exact absurd rfl hne
  | cons r R =>
    unfold canonDec
    show (cnRun (some (false, .o)) (encNum r ++ encRows R)).any id = true
    rw [cn_row _ (hR r (by simp)) (fun _ => by decide),
      cn_rows R fun r' hr' => hR r' (List.mem_cons_of_mem _ hr')]
    rfl

/-- If the automaton accepts from a live state `(p, q)`, then the rest of the
input, with the pending `false` put back in front, is the code of a list `R`
of canonical rows; if no row remains, the last token was an end of number;
and if the next row is empty, the last token was not a zero bit. -/
theorem cn_shape (w : List Bool) : ∀ (p : Bool) (q : CQ),
    (cnRun (some (p, q)) w).any id = true →
    ∃ R : List (List Bool), (bif p then false :: w else w) = encRows R ∧
      (∀ r ∈ R, CanonRow r) ∧ (R = [] → q = .t) ∧ (R.head? = some [] → q ≠ .z) := by
  induction w with
  | nil =>
    intro p q h
    have e : p = false ∧ q = .t := by
      cases p <;> cases q <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], rfl, by simp, fun _ => rfl, by simp⟩
  | cons a w ih =>
    intro p q h
    cases p with
    | false =>
      cases a with
      | true =>
        obtain ⟨R, e, hR, h1, h2⟩ := ih false .z h
        cases R with
        | nil => exact absurd (h1 rfl) (by decide)
        | cons r R =>
          have hr : r ≠ [] := fun h0 => h2 (by rw [h0]; rfl) rfl
          refine ⟨(false :: r) :: R, ?_, ?_, by simp, by simp⟩
          · show true :: w = _
            have e' : w = encRows (r :: R) := e
            rw [e']
            rfl
          · intro r' hr'
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact canonRow_cons (hR r (by simp)) fun h0 => absurd h0 hr
            · exact hR r' (List.mem_cons_of_mem _ hr')
      | false => exact ih true q h
    | true =>
      cases a with
      | true =>
        obtain ⟨R, e, hR, h1, h2⟩ := ih false .o h
        cases R with
        | nil => exact absurd (h1 rfl) (by decide)
        | cons r R =>
          refine ⟨(true :: r) :: R, ?_, ?_, by simp, by simp⟩
          · show false :: true :: w = _
            have e' : w = encRows (r :: R) := e
            rw [e']
            rfl
          · intro r' hr'
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact canonRow_cons (hR r (by simp)) fun _ => rfl
            · exact hR r' (List.mem_cons_of_mem _ hr')
      | false =>
        have key : (cnRun (some (false, .t)) w).any id = true → q ≠ .z →
            ∃ R : List (List Bool), (false :: false :: w) = encRows R ∧
              (∀ r ∈ R, CanonRow r) ∧ (R = [] → q = .t) ∧ (R.head? = some [] → q ≠ .z) := by
          intro h' hq
          obtain ⟨R, e, hR, -, -⟩ := ih false .t h'
          refine ⟨[] :: R, ?_, ?_, by simp, fun _ => hq⟩
          · have e' : w = encRows R := e
            rw [e']
            rfl
          · intro r' hr'
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact canonRow_nil
            · exact hR r' hr'
        cases q with
        | o => exact key h (by decide)
        | z =>
          have h' : (cnRun none w).any id = true := h
          rw [cn_dead] at h'
          exact absurd h' (by decide)
        | t => exact key h (by decide)

/-- The automaton accepts exactly the canonical codes. -/
theorem canonDec_iff (w : List Bool) : w ∈ SubsetSumCanon ↔ canonDec w = true := by
  rw [mem_subsetSumCanon_iff_rows]
  constructor
  · rintro ⟨R, rfl, hne, hR⟩
    exact canonDec_encRows R hne hR
  · intro h
    obtain ⟨R, e, hR, h1, -⟩ := cn_shape w false .o h
    exact ⟨R, e, fun h0 => absurd (h1 h0) (by decide), hR⟩

/-- The automaton accepts exactly the fixed points of the normaliser. -/
theorem canonDec_iff_normF (w : List Bool) : canonDec w = true ↔ normF w = w := by
  rw [← canonDec_iff, normF_eq_self_iff]

end SSt

/-! ## Part 6. Polynomial time, the strict language, the reduction from 3-SAT -/

namespace SSt

open SSum

/-! ### Polynomial time -/

/-- The decision function for canonical codes is computable in polynomial
time. -/
theorem canonDec_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool canonDec) :=
  ⟨compComputableInPolyTime
    (Universal.transducerComputable (id : List Bool → List Bool) cnδ cnFin (some (false, .o)))
    (anyComputableInPolyTime (id : List Bool → List Bool) id)⟩

/-- The normaliser is computable in polynomial time. -/
theorem normF_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits normF) := by
  have h1 := Universal.transducerComputable (id : List Bool → List Bool) tkδ (fun _ => []) false
  obtain ⟨h2⟩ := CSat.revComputable (Option Bool)
  have h3 := Universal.transducerComputable (id : List (Option Bool) → List (Option Bool))
    stδ stFin .init
  have h4 := Universal.transducerComputable (id : List (Option Bool) → List (Option Bool))
    wrδ (fun _ => []) ()
  have h := compComputableInPolyTime (compComputableInPolyTime (compComputableInPolyTime
    (compComputableInPolyTime h1 h2) h3) h2) h4
  refine CSat.computable_congr h fun w => ?_
  simp [normF, tk_run]

/-! ### The strict language -/

/-- A string is in the strict language exactly when it is the canonical code
of a yes-instance. -/
theorem mem_subsetSumStrict (w : List Bool) :
    w ∈ SubsetSumStrict ↔ ∃ (xs : List ℕ) (t : ℕ), w = encodeSS xs t ∧ HasSub xs t := by
  unfold SubsetSumStrict
  rw [mem_inf_iff]
  constructor
  · rintro ⟨⟨xs, t, rfl⟩, h⟩
    exact ⟨xs, t, rfl, (encodeSS_mem_subsetSum xs t).mp h⟩
  · rintro ⟨xs, t, rfl, h⟩
    exact ⟨⟨xs, t, rfl⟩, (encodeSS_mem_subsetSum xs t).mpr h⟩

/-- Membership of a canonical code in the strict language. -/
theorem encodeSS_mem_subsetSumStrict (xs : List ℕ) (t : ℕ) :
    encodeSS xs t ∈ SubsetSumStrict ↔ HasSub xs t := by
  unfold SubsetSumStrict
  rw [mem_inf_iff, encodeSS_mem_subsetSum]
  exact ⟨fun h => h.2, fun h => ⟨⟨xs, t, rfl⟩, h⟩⟩

/-- A member of the strict language is the canonical code of its decoded
instance, which is a yes-instance. -/
theorem mem_subsetSumStrict_iff_decode (w : List Bool) :
    w ∈ SubsetSumStrict ↔ w = encodeSS (decodeSS w).1 (decodeSS w).2 ∧
      HasSub (decodeSS w).1 (decodeSS w).2 := by
  unfold SubsetSumStrict
  rw [mem_inf_iff, mem_subsetSumCanon_iff_decode]
  exact Iff.rfl

/-- The strict language is a part of the lenient one. -/
theorem subsetSumStrict_le : SubsetSumStrict ≤ SubsetSum := fun w h =>
  ((mem_inf_iff _ _ w).mp h).2

/-- A string is in the strict language exactly when it is in the lenient
language and is a fixed point of the normaliser. -/
theorem mem_subsetSumStrict_iff_normF (w : List Bool) :
    w ∈ SubsetSumStrict ↔ normF w = w ∧ w ∈ SubsetSum := by
  unfold SubsetSumStrict
  rw [mem_inf_iff, normF_eq_self_iff]

/-- The normaliser is a reduction of the lenient language to the strict one,
correct on every bitstring. -/
theorem normF_mem_subsetSumStrict (w : List Bool) :
    w ∈ SubsetSum ↔ normF w ∈ SubsetSumStrict := by
  unfold SubsetSumStrict
  rw [mem_inf_iff, ← normF_mem_subsetSum]
  exact ⟨fun h => ⟨normF_mem_subsetSumCanon w, h⟩, fun h => h.2⟩

/-! ### The composition with the reduction from 3-SAT -/

theorem dig3_one : dig3 1 = [true, false, false] := by decide

/-- The output of the reduction from 3-SAT is never a canonical code: its
target row ends with a zero bit. So the normaliser is needed. -/
theorem ssRed_notMem_subsetSumCanon (w : List Bool) : ssRed w ∉ SubsetSumCanon := by
  rw [ssRed_spec, encRows_mem_subsetSumCanon]
  rintro ⟨-, h⟩
  have e : redRows (w.length + 1) (CnfS.decodeCnf w) =
      (((List.replicate (CnfS.decodeCnf w).length 4 ++ List.replicate w.length 1).flatMap dig3 ++
        [true, false]) ++ [false]) :: (un_nums (w.length + 1) (CnfS.decodeCnf w)).map
          fun ds => ds.flatMap dig3 := by
    unfold redRows
    rw [un_redDigs, List.map_cons, un_tgt, List.replicate_succ', ← List.append_assoc,
      List.flatMap_append, List.flatMap_singleton, dig3_one, List.append_assoc]
    rfl
  rw [e] at h
  exact not_canonRow_concat_false _ (h _ List.mem_cons_self)

/-- The normal form of the output of the reduction from 3-SAT: the canonical
code of the instance whose numbers are the values of the rows `redRows`. -/
theorem normF_ssRed_spec (w : List Bool) :
    normF (ssRed w) =
      encodeSS ((redRows (w.length + 1) (CnfS.decodeCnf w)).map bitsVal).tail
        (((redRows (w.length + 1) (CnfS.decodeCnf w)).map bitsVal).headD 0) := by
  rw [normF_spec, ssRed_decode]

/-- The output of the reduction from 3-SAT has at least one row. -/
theorem ssRows_ssRed_ne_nil (w : List Bool) : ssRows (ssRed w) ≠ [] := by
  rw [ssRed_spec, ssRows_encRows]
  unfold redRows
  rw [un_redDigs]
  simp

/-- The same normal form in terms of rows: the rows `redRows` of the reduction
without their final zero bits. -/
theorem normF_ssRed_rows (w : List Bool) :
    normF (ssRed w) = encRows ((redRows (w.length + 1) (CnfS.decodeCnf w)).map strip) := by
  have h := ssRows_ssRed_ne_nil w
  rw [ssRed_spec, ssRows_encRows] at h
  rw [ssRed_spec, normF_encRows _ h]

/-- Normalising does not lengthen the output of the reduction from 3-SAT. -/
theorem normF_ssRed_length_le (w : List Bool) : (normF (ssRed w)).length ≤ (ssRed w).length :=
  normF_length_le_of_rows (ssRows_ssRed_ne_nil w)

/-- The composite map `w ↦ normF (ssRed w)` is a reduction of 3-SAT to the
strict language, correct on every bitstring. -/
theorem normF_ssRed_mem (w : List Bool) : w ∈ ThreeSat ↔ normF (ssRed w) ∈ SubsetSumStrict :=
  (ssRed_mem w).trans (normF_mem_subsetSumStrict (ssRed w))

theorem normF_ssRed_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits fun w => normF (ssRed w)) := by
  obtain ⟨h1⟩ := ssRed_computable
  obtain ⟨h2⟩ := normF_computable
  exact CSat.computable_congr (compComputableInPolyTime h1 h2) fun _ => by
    simp only [Function.comp_apply]

end SSt

/-! ## Part 7. No left-to-right transducer computes the normaliser -/

namespace SSt

open SSum

/-! ### Splitting the run of a transducer -/

/-- The run of a transducer on `u ++ v` is a word that depends only on `u`,
followed by the run on `v` from the state reached after `u`. -/
theorem tr_split {A B S : Type} (δ : S → A → S × List B) (fin : S → List B) (u : List A) :
    ∀ s : S, ∃ (o : List B) (s' : S), ∀ v : List A,
      Universal.trRun δ fin s (u ++ v) = o ++ Universal.trRun δ fin s' v := by
  induction u with
  | nil => exact fun s => ⟨[], s, fun _ => rfl⟩
  | cons a u ih =>
    intro s
    obtain ⟨o, s', h⟩ := ih (δ s a).1
    refine ⟨(δ s a).2 ++ o, s', fun v => ?_⟩
    show (δ s a).2 ++ Universal.trRun δ fin (δ s a).1 (u ++ v) = _
    rw [h, List.append_assoc]

/-! ### Two families of strings -/

/-- The code of a row that begins with a one bit and `k` zero bits. -/
theorem encNum_one_zeros (k : ℕ) (bs : List Bool) :
    encNum (true :: (List.replicate k false ++ bs)) =
      ([false, true] ++ List.replicate k true) ++ encNum bs := by
  unfold encNum
  rw [List.flatMap_cons, List.flatMap_append, ← uf_replicate_true]
  simp [tokBit]

theorem strip_one_zeros (k : ℕ) : strip (true :: List.replicate k false) = [true] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ', ← List.cons_append, strip_concat_false, ih]

/-- A one bit, `k` zero bits and the end of the number: the zero bits are
deleted, and the normal form has four symbols. -/
theorem normF_one_zeros (k : ℕ) :
    normF (([false, true] ++ List.replicate k true) ++ [false, false]) =
      [false, true, false, false] := by
  have e : ([false, true] ++ List.replicate k true) ++ [false, false] =
      encRows [true :: List.replicate k false] := by
    have h := encNum_one_zeros k []
    rw [List.append_nil] at h
    show _ = encNum (true :: List.replicate k false) ++ []
    rw [h, List.append_nil]
    rfl
  rw [e, normF_encRows _ (by simp)]
  show encRows [strip (true :: List.replicate k false)] = _
  rw [strip_one_zeros]
  rfl

/-- A one bit, `k` zero bits, a one bit and the end of the number: a canonical
code, which is its own normal form. -/
theorem normF_one_zeros_one (k : ℕ) :
    normF (([false, true] ++ List.replicate k true) ++ [false, true, false, false]) =
      ([false, true] ++ List.replicate k true) ++ [false, true, false, false] := by
  have e : ([false, true] ++ List.replicate k true) ++ [false, true, false, false] =
      encRows [true :: (List.replicate k false ++ [true])] := by
    show _ = encNum (true :: (List.replicate k false ++ [true])) ++ []
    rw [encNum_one_zeros, List.append_nil]
    rfl
  rw [e]
  refine normF_of_canon ((encRows_mem_subsetSumCanon _).mpr ⟨by simp, fun r hr => ?_⟩)
  rw [List.mem_singleton.mp hr, ← List.cons_append]
  exact canonRow_concat_true _

/-! ### No left-to-right transducer -/

/-- No deterministic finite-state transducer in the sense of
`Universal.trRun` (finitely many states, a word written for every symbol
read, a word written at the end of the input) computes the normaliser on the
bits read from left to right. After a one bit and `k` zero bits it has
written at most four symbols, because the end of the number may follow; if a
one bit and the end of the number follow instead, it must write `k + 6`
symbols in all, with four more symbols to read. -/
theorem normF_not_transducer {S : Type} [Fintype S] (δ : S → Bool → S × List Bool)
    (fin : S → List Bool) (s₀ : S) :
    ¬ ∀ w : List Bool, Universal.trRun δ fin s₀ w = normF w := by
  intro h
  have hC : ∀ (l : List Bool) (s : S), (Universal.trRun δ fin s l).length ≤
      Universal.trC δ fin * (l.length + 1) := fun l =>
    Universal.tr_out_length δ fin (Universal.trC δ fin) (Universal.trC_spec δ fin) l
  obtain ⟨o, s', hs⟩ := tr_split δ fin
    ([false, true] ++ List.replicate (5 * Universal.trC δ fin) true) s₀
  have h1 := hs [false, false]
  have h2 := hs [false, true, false, false]
  rw [h, normF_one_zeros] at h1
  rw [h, normF_one_zeros_one] at h2
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  have b := hC [false, true, false, false] s'
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    at l1 l2 b
  omega

/-- The same statement for the specification: no such transducer writes, for
every bitstring, the canonical code of the decoded instance. -/
theorem canonCode_not_transducer {S : Type} [Fintype S] (δ : S → Bool → S × List Bool)
    (fin : S → List Bool) (s₀ : S) :
    ¬ ∀ w : List Bool,
      Universal.trRun δ fin s₀ w = encodeSS (decodeSS w).1 (decodeSS w).2 := fun h =>
  normF_not_transducer δ fin s₀ fun w => (h w).trans (normF_spec w).symm

end SSt

/-! ## Part 8. Sanity checks -/

namespace SSt

open SSum

/-! ### Concrete codes and strings -/

/-- The canonical code of the empty list with target `0`. -/
theorem encodeSS_nil_zero : encodeSS [] 0 = [false, false] := by
  simp [encodeSS, encRows, encNum]

/-- The canonical code of the list `[2]` with target `1`: the rows `1` and
`0, 1`. -/
theorem encodeSS_two_one :
    encodeSS [2] 1 = [false, true, false, false, true, false, true, false, false] := by
  have h2 : Nat.bits 2 = [false, true] := by
    rw [show (2 : ℕ) = 2 * 1 from rfl, Nat.bit0_bits 1 (by decide), Nat.one_bits]
  simp [encodeSS, encRows, encNum, tokBit, h2]

/-- `false, false` is a canonical code. -/
theorem ff_mem_subsetSumCanon : [false, false] ∈ SubsetSumCanon :=
  ⟨[], 0, encodeSS_nil_zero.symm⟩

/-- The empty string is not a canonical code, although the lenient decoder
reads it as the empty list with target `0`. -/
theorem nil_notMem_subsetSumCanon : ([] : List Bool) ∉ SubsetSumCanon := by
  rw [canonDec_iff]
  decide

/-- The empty string is not in the strict language; it is in the lenient one
(`SSum.nil_mem_subsetSum`). -/
theorem nil_notMem_subsetSumStrict : ([] : List Bool) ∉ SubsetSumStrict := fun h =>
  nil_notMem_subsetSumCanon ((mem_inf_iff _ _ _).mp h).1

/-- The strict language is a proper part of the lenient one. -/
theorem subsetSumStrict_ne_subsetSum : SubsetSumStrict ≠ SubsetSum := fun h =>
  nil_notMem_subsetSumStrict (h ▸ nil_mem_subsetSum)

/-- The number zero written with one digit `0` is not canonical: the
canonical row of zero is empty. -/
theorem zeroDigit_notMem_subsetSumCanon : encRows [[false]] ∉ SubsetSumCanon := by
  rw [encRows_mem_subsetSumCanon]
  rintro ⟨-, h⟩
  exact not_canonRow_concat_false [] (h _ (by simp))

/-- The number one written with a leading zero (bits `1, 0`, least
significant first) is not canonical. -/
theorem leadingZero_notMem_subsetSumCanon : encRows [[true, false]] ∉ SubsetSumCanon := by
  rw [encRows_mem_subsetSumCanon]
  rintro ⟨-, h⟩
  exact not_canonRow_concat_false [true] (h _ (by simp))

/-- Its normal form is the canonical code of the same instance. -/
theorem normF_leadingZero : normF (encRows [[true, false]]) = encRows [[true]] := by
  rw [normF_encRows _ (by simp)]
  rfl

/-- A canonical code followed by one more symbol is not canonical. -/
theorem trailing_notMem_subsetSumCanon (xs : List ℕ) (t : ℕ) (b : Bool) :
    encodeSS xs t ++ [b] ∉ SubsetSumCanon := by
  unfold encodeSS
  refine append_notMem_subsetSumCanon _ _ ?_ (by simp)
  cases b <;> rfl

/-- A string of `true` is not a canonical code. -/
theorem replicate_true_notMem_subsetSumCanon (k : ℕ) :
    List.replicate k true ∉ SubsetSumCanon := by
  rw [mem_subsetSumCanon_iff_parse, ssRows_replicate_true]
  rintro ⟨-, h, -⟩
  exact h rfl

/-- The normal form of the empty string. -/
theorem normF_nil : normF [] = [false, false] := normF_of_rows_nil rfl

/-- The normal form of a string of `true`. -/
theorem normF_replicate_true (k : ℕ) : normF (List.replicate k true) = [false, false] :=
  normF_of_rows_nil (ssRows_replicate_true k)

/-- A canonical code of a yes-instance, and one of a no-instance. -/
theorem yes_mem_subsetSumStrict : encodeSS [3, 5, 7] 12 ∈ SubsetSumStrict := by
  rw [encodeSS_mem_subsetSumStrict]
  exact ⟨[5, 7], by decide, rfl⟩

theorem no_notMem_subsetSumStrict : encodeSS [3, 5, 7] 4 ∉ SubsetSumStrict := by
  rw [encodeSS_mem_subsetSumStrict]
  simp [hasSub_cons, hasSub_nil]

end SSt

/-! ## Part 9. The theorems -/

/-- Being a canonical code of a Subset Sum instance is decidable in
polynomial time. -/
theorem inP_subsetSumCanon : InP SubsetSumCanon :=
  ⟨SSt.canonDec, SSt.canonDec_iff, SSt.canonDec_computable⟩

/-- The lenient language reduces to the strict one; the reduction is the
normaliser `SSt.normF`. -/
theorem subsetSum_reducible_subsetSumStrict : PolyTimeReducible SubsetSum SubsetSumStrict :=
  ⟨SSt.normF, SSt.normF_computable, SSt.normF_mem_subsetSumStrict⟩

/-- 3-SAT reduces to the strict language; the reduction is
`w ↦ SSt.normF (SSum.ssRed w)`. -/
theorem threeSat_reducible_subsetSumStrict : PolyTimeReducible ThreeSat SubsetSumStrict :=
  ⟨fun w => SSt.normF (SSum.ssRed w), SSt.normF_ssRed_computable, SSt.normF_ssRed_mem⟩

theorem inNP_subsetSumStrict : InNP SubsetSumStrict :=
  inNP_inf (inP_imp_inNP _ inP_subsetSumCanon) inNP_subsetSum

/-- The strict language is NP-hard, by the reduction
`w ↦ SSt.normF (SSum.ssRed w)` from 3-SAT. -/
theorem npHard_subsetSumStrict : NPHard SubsetSumStrict :=
  npHard_of_reducible npHard_threeSat threeSat_reducible_subsetSumStrict

/-- Subset Sum with binary numbers is NP-complete for the strict format. -/
theorem subsetSumStrict_npComplete : NPComplete SubsetSumStrict :=
  ⟨inNP_subsetSumStrict, npHard_subsetSumStrict⟩

theorem pEqNP_iff_inP_subsetSumStrict : PEqNP ↔ InP SubsetSumStrict :=
  pEqNP_iff_npComplete_inP subsetSumStrict_npComplete

/-- The converse reduction. It is a corollary of NP-hardness of `SubsetSum`
and passes through the generic chain; it is not an explicit map. -/
theorem subsetSumStrict_reducible_subsetSum : PolyTimeReducible SubsetSumStrict SubsetSum :=
  npHard_subsetSum SubsetSumStrict inNP_subsetSumStrict

#print axioms inP_subsetSumCanon
#print axioms subsetSum_reducible_subsetSumStrict
#print axioms threeSat_reducible_subsetSumStrict
#print axioms inNP_subsetSumStrict
#print axioms npHard_subsetSumStrict
#print axioms subsetSumStrict_npComplete
#print axioms pEqNP_iff_inP_subsetSumStrict
#print axioms subsetSumStrict_reducible_subsetSum
#print axioms SSt.canonRow_nil
#print axioms SSt.canonRow_concat_true
#print axioms SSt.not_canonRow_concat_false
#print axioms SSt.canonRow_cases
#print axioms SSt.canonRow_cons
#print axioms SSt.canonRow_tail
#print axioms SSt.bits_bitsVal_of_canon
#print axioms SSt.canonRow_bits
#print axioms SSt.canonRow_iff_bits
#print axioms SSt.strip_nil
#print axioms SSt.strip_concat_false
#print axioms SSt.strip_concat_true
#print axioms SSt.canonRow_strip
#print axioms SSt.bitsVal_strip
#print axioms SSt.strip_of_canon
#print axioms SSt.bits_bitsVal
#print axioms SSt.strip_append_false
#print axioms SSt.canonRow_iff_strip
#print axioms SSt.strip_idem
#print axioms SSt.tk_run
#print axioms SSt.st_init
#print axioms SSt.st_copy
#print axioms SSt.st_skip
#print axioms SSt.st_row
#print axioms SSt.st_rows
#print axioms SSt.st_rows_init
#print axioms SSt.revSpell_append
#print axioms SSt.revStrip_append
#print axioms SSt.reverse_spell
#print axioms SSt.reverse_revStrip
#print axioms SSt.st_toks
#print axioms SSt.wr_run
#print axioms SSt.code_bits
#print axioms SSt.code_spell
#print axioms SSt.wr_spell
#print axioms SSt.code_toks
#print axioms SSt.bits_of_ne_none
#print axioms SSt.exists_fragment
#print axioms SSt.fragment_unique
#print axioms SSt.normF_rows
#print axioms SSt.map_bits_bitsVal
#print axioms SSt.map_bits_bitsVal_of_canon
#print axioms SSt.encodeSS_map_bitsVal
#print axioms SSt.encodeSS_decode_rows
#print axioms SSt.normF_spec
#print axioms SSt.decodeSS_normF
#print axioms SSt.ssRows_normF
#print axioms SSt.normF_of_rows_nil
#print axioms SSt.normF_encRows_append
#print axioms SSt.normF_encRows
#print axioms SSt.normF_mem_subsetSum
#print axioms SSt.encNum_strip_length_le
#print axioms SSt.encRows_strip_length_le
#print axioms SSt.encRows_ssRows_length_le
#print axioms SSt.normF_length_le_of_rows
#print axioms SSt.normF_length_le
#print axioms SSt.encodeSS_mem_subsetSumCanon
#print axioms SSt.normF_mem_subsetSumCanon
#print axioms SSt.normF_encodeSS
#print axioms SSt.normF_of_canon
#print axioms SSt.normF_idem
#print axioms SSt.normF_eq_self_iff
#print axioms SSt.mem_subsetSumCanon_iff_decode
#print axioms SSt.encRows_injective
#print axioms SSt.mem_subsetSumCanon_iff_rows
#print axioms SSt.encRows_mem_subsetSumCanon
#print axioms SSt.mem_subsetSumCanon_iff_parse
#print axioms SSt.append_notMem_subsetSumCanon
#print axioms SSt.cn_dead
#print axioms SSt.cn_bits
#print axioms SSt.cn_row
#print axioms SSt.cn_rows
#print axioms SSt.canonDec_encRows
#print axioms SSt.cn_shape
#print axioms SSt.canonDec_iff
#print axioms SSt.canonDec_iff_normF
#print axioms SSt.canonDec_computable
#print axioms SSt.normF_computable
#print axioms SSt.mem_subsetSumStrict
#print axioms SSt.encodeSS_mem_subsetSumStrict
#print axioms SSt.mem_subsetSumStrict_iff_decode
#print axioms SSt.subsetSumStrict_le
#print axioms SSt.mem_subsetSumStrict_iff_normF
#print axioms SSt.normF_mem_subsetSumStrict
#print axioms SSt.dig3_one
#print axioms SSt.ssRed_notMem_subsetSumCanon
#print axioms SSt.normF_ssRed_spec
#print axioms SSt.ssRows_ssRed_ne_nil
#print axioms SSt.normF_ssRed_rows
#print axioms SSt.normF_ssRed_length_le
#print axioms SSt.normF_ssRed_mem
#print axioms SSt.normF_ssRed_computable
#print axioms SSt.tr_split
#print axioms SSt.encNum_one_zeros
#print axioms SSt.strip_one_zeros
#print axioms SSt.normF_one_zeros
#print axioms SSt.normF_one_zeros_one
#print axioms SSt.normF_not_transducer
#print axioms SSt.canonCode_not_transducer
#print axioms SSt.encodeSS_nil_zero
#print axioms SSt.encodeSS_two_one
#print axioms SSt.ff_mem_subsetSumCanon
#print axioms SSt.nil_notMem_subsetSumCanon
#print axioms SSt.nil_notMem_subsetSumStrict
#print axioms SSt.subsetSumStrict_ne_subsetSum
#print axioms SSt.zeroDigit_notMem_subsetSumCanon
#print axioms SSt.leadingZero_notMem_subsetSumCanon
#print axioms SSt.normF_leadingZero
#print axioms SSt.trailing_notMem_subsetSumCanon
#print axioms SSt.replicate_true_notMem_subsetSumCanon
#print axioms SSt.normF_nil
#print axioms SSt.normF_replicate_true
#print axioms SSt.yes_mem_subsetSumStrict
#print axioms SSt.no_notMem_subsetSumStrict

end PvsNpCertificates
