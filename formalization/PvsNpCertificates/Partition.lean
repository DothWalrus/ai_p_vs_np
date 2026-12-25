module

public import PvsNpCertificates.SubsetSumStrict
import Mathlib.Tactic

/-!
NP-completeness of PARTITION with numbers written in BINARY, for the classes
of `Statement.lean`:

    theorem threeSat_reducible_partition : PolyTimeReducible ThreeSat Partition
    theorem inNP_partition : InNP Partition
    theorem npHard_partition : NPHard Partition
    theorem partition_npComplete : NPComplete Partition
    theorem pEqNP_iff_inP_partition : PEqNP ↔ InP Partition

and for a STRICT format, in which only canonical codes are members:

    theorem inP_partitionCanon : InP PartitionCanon
    theorem partition_reducible_partitionStrict :
        PolyTimeReducible Partition PartitionStrict
    theorem threeSat_reducible_partitionStrict :
        PolyTimeReducible ThreeSat PartitionStrict
    theorem inNP_partitionStrict : InNP PartitionStrict
    theorem npHard_partitionStrict : NPHard PartitionStrict
    theorem partitionStrict_npComplete : NPComplete PartitionStrict
    theorem pEqNP_iff_inP_partitionStrict : PEqNP ↔ InP PartitionStrict

All of them are proved unconditionally in this file, on top of
`threeSat_npComplete` (`CnfSat.lean`), `SubsetSum.lean` and
`SubsetSumStrict.lean`. Every stage is complete: (i) the semantics, the code
and the soundness of the code; (ii) the machine-free correctness of the
reduction from 3-SAT; (iii) the reduction as a polynomial-time machine;
(iv) membership in NP by a verifier; (v) the assembly; (vi) the strict
format. Nothing is conditional and nothing is left unproved. This is
classical material (Karp 1972, with a routine normalisation of the instance
format). Nothing here bears on whether P = NP.

Two further statements, `subsetSum_reducible_partition` and
`partition_reducible_subsetSum`, are corollaries of NP-hardness and
membership in NP; their reductions pass through the generic chain of
`Universal.lean` and `CircuitSat.lean` and are not explicit maps on
instances. In particular the classical reduction from Subset Sum to
Partition is NOT formalized as a map (see "What is not proved").

## The language

Semantics (`namespace Part`). An instance is a list of natural numbers.

    def HasPart (xs : List ℕ) : Prop :=
      ∃ ys : List ℕ, ys.Sublist xs ∧ 2 * ys.sum = xs.sum

Some sub-list has half the total; a sub-list is a choice of positions, so
the two parts are the chosen positions and the others. Equivalent forms: an
even total `2 h` together with a sub-list of sum `h` in the sense of
`SSum.HasSub` (`Part.hasPart_iff_hasSub`); a Boolean mask whose selected and
unselected parts have the same sum (`Part.hasPart_iff_mask`); a set of
positions whose sum equals the sum over the complementary set
(`Part.hasPart_iff_finset`). The predicate does not depend on the order of
the list (`Part.hasPart_perm`), a list with an odd total is a no-instance
(`Part.not_hasPart_of_odd`), and a number `0` may be removed
(`Part.hasPart_cons_zero`).

The code format is the row code of `SubsetSum.lean` WITHOUT a target: every
row is a number of the list. A number is a row of bits, LEAST SIGNIFICANT BIT
FIRST; the three tokens are written with the prefix code

    bit 0          ↦  true
    bit 1          ↦  false, true
    end of number  ↦  false, false

(`SSum.tokBit`, `SSum.encNum`, `SSum.encRows`; the total decoder
`SSum.ssRows` splits a bitstring into rows and `SSum.bitsVal` is the value of
a row).

    def encodeP (xs : List ℕ) : List Bool := encRows (xs.map Nat.bits)
    def decodeP (w : List Bool) : List ℕ := (ssRows w).map bitsVal

    def Partition : Language Bool :=
      {w | Part.HasPart ((SSum.ssRows w).map SSum.bitsVal)}

Soundness with respect to the semantics. `encodeP` is the canonical code
(`Nat.bits`: no leading zeros, and `0` is the empty row).
`decodeP (encodeP xs) = xs` (`Part.decodeP_encodeP`), the canonical code is
injective (`Part.encodeP_injective`), `w ∈ Partition ↔ HasPart (decodeP w)`
(`Part.mem_partition_iff`, by definition), and
`encodeP xs ∈ Partition ↔ HasPart xs` (`Part.encodeP_mem_partition`). For
arbitrary rows `encRows R ∈ Partition ↔ HasPart (R.map bitsVal)`
(`Part.encRows_mem_partition`): membership depends only on the values of the
rows.

Conventions a reader must know.

* Leading zeros (bits `0` at the end of a row, the most significant end) are
  allowed and do not change the value (`SSum.bitsVal_append_false`). The
  empty row is the number `0`. The reduction below writes rows of fixed
  three-bit digits, which in general have leading zeros.
* Every bitstring is the code of some instance; no string is rejected as
  ill-formed. Whatever follows the last complete number is dropped
  (`Part.encRows_append_mem_partition`).
* A string without a complete number is the EMPTY LIST of numbers, which is
  a yes-instance (`Part.hasPart_nil`, `Part.mem_partition_of_rows_nil`); in
  particular the empty string (`Part.nil_mem_partition`) and `true ^ k`
  (`Part.replicate_true_mem_partition`).
* Either part may be empty: the single number `0` is a yes-instance
  (`Part.hasPart_zero`), while the single number `2` is a no-instance
  (`Part.not_hasPart_two`). Equal numbers at two positions are two numbers
  (`Part.hasPart_one_one`). Further examples: `Part.hasPart_one_two_three`,
  `Part.not_hasPart_one_two`, `Part.hasPart_six`, `Part.yes_mem_partition`,
  `Part.no_notMem_partition`, `Part.one_notMem_partition`,
  `Part.zero_mem_partition`.
* The numbers are written in binary. With the numbers in unary, Partition is
  decided in polynomial time by dynamic programming over the possible sums,
  so a unary version would be a different and easy problem. That remark is
  standard and is NOT formalized here.
* The format (prefix code, little-endian rows, no width field) is the one
  chosen in `SubsetSum.lean` for the convenience of its proofs. Other binary
  formats (big-endian, fixed-width matrices, a width field, decimal) are not
  formalized, and no translation between formats is proved.

## Outline of the proof

1. Soundness of the code and sanity lemmas (Part 2).

2. The pure reduction (Part 3, no machines). The instance of a formula `C`
   with all variables below `L` consists of the numbers of the Subset Sum
   instance of `SubsetSum.lean` (`SSum.redDigs`, base `8`, with `m = |C|`:
   the column `m - 1 - j` belongs to the clause number `j` and the column
   `m + x` to the variable `x`), WITHOUT its target, and of ONE more number:

   * for every literal `k < 2 L` a number with the digit `1` in the column
     of its variable and, in the column of a clause `c`, the number of
     occurrences of the literal in `c` if `c` has at most three literals,
     and `0` otherwise (`SSum.cdig`);
   * for every clause column two slack numbers, with the digit `1` and the
     digit `2` in that column;
   * the balancing number, with the digit `Part.ndig c` in the column of the
     clause `c`: `5 - |c|` if `c` has at most three literals and `5`
     otherwise; it has no digit in the variable columns.

       def ndig (c : Clause) : ℕ := if c.length ≤ 3 then 5 - c.length else 5
       def ptDigs (L : ℕ) (C : Cnf) : List (List ℕ) :=
         C.reverse.map ndig :: (redDigs L C).tail
       def ptRows (L : ℕ) (C : Cnf) : List (List Bool) :=
         (ptDigs L C).map fun ds => ds.flatMap dig3

   The balancing number comes first; three bits per digit. In every clause
   column the digits of all numbers add up to `8` and in every variable
   column to `2`, twice the digits `4` and `1` of the target of
   `SubsetSum.lean` (`Part.pp_col`). Hence the balancing number plus the total of the other
   numbers is twice that target (`Part.pp_total`; values in base `8`, and no
   condition on carries is needed for this identity). The general fact
   `Part.hasPart_cons_iff_hasSub`,

       N + xs.sum = 2 * T  →  (HasPart (N :: xs) ↔ SSum.HasSub xs T),

   then turns the correctness theorem `SSum.red_correct` of `SubsetSum.lean`
   into `Part.ptRed_correct`: if all variables of `C` are below `L`, then

       HasPart ((ptRows L C).map bitsVal) ↔
         (∀ c ∈ C, c.length ≤ 3) ∧ Satisfiable C.

   As there, repeated literals count with multiplicity, tautological clauses
   are allowed, an empty clause or a clause with more than three literals
   gives a no-instance, and the variables below `L` need not occur in `C`.

   This differs from the textbook reduction, which maps an arbitrary Subset
   Sum instance with total `S` and target `T` to a Partition instance by
   adding the two numbers `2 S - T` and `S + T`. That map needs the total of
   the numbers, hence binary addition, and is not available as a machine
   here; the reduction of this file starts from 3-SAT instead, and for the
   particular instances above the single number `2 T - S` suffices and can
   be written digit by digit.

3. The reduction as a machine (Part 7). No new machine is written.
   `Part.ptRed` is the pipeline of `SSum.ssRed`: padding with `|w| + 1` marks
   (`Universal.padPoly`), the reader `SSum.rdδ`, one round of `Clique.lean`
   (`Clq.roundF`), a writer of instructions for the counter machine of
   `CnfSat.lean` (`CnfS.absF`), that machine, and a reversal
   (`CSat.revComputable`). Only the writer is new: `Part.pwδ` agrees with
   `SSum.wδ` outside the two modes that `SSum.wδ` uses for its last copy of
   the word (`Part.pr_agree`). In that copy it writes the balancing number
   instead of the target: nothing for the variable columns, and for each
   clause the digit `ndig`, for which it counts the literals of the clause up
   to four in its finite state. `Part.pr_transfer` shows that the two writers
   write the same on the earlier copies, so the lemmas of `SubsetSum.lean`
   about those copies are reused. `Part.ptRed_spec`, for every bitstring `w`:

       ptRed w = encRows (ptRows (|w| + 1) (decodeCnf w))

   An unfinished last clause of `w` is dropped by `decodeCnf` and ignored by
   the writer. `Part.ptRed_mem`: `w ∈ ThreeSat ↔ ptRed w ∈ Partition` for
   every bitstring. The bound `L = |w| + 1` exceeds every variable index of
   `decodeCnf w` (`CnfS.decode_var_lt`). The instance has
   `1 + (2 L + 2 |C|)` rows (`Part.ptRows_length`).

4. Membership in NP (Parts 4 to 6). No new machine is written, and there is
   still no machine that adds binary numbers: the certificate carries the
   arithmetic, as in `SubsetSum.lean`. A certificate is a list of cells of
   six bits `(a, b, q, r, q', r')` (`Part.Cell6`). Its two projections
   `(a, b, q, r)` (`Part.pj1`) and `(a, b, q', r')` (`Part.pj2`) are
   certificates in the cell format of `SubsetSum.lean`: `a = b = false` ends
   a row, and then `q` (for the second projection `q'`) is the selection bit
   of the next row; `a = false, b = true` is a padding position; `a = true`
   carries the bit `b` of the number of the row; `q, r` and `q', r'` are bits
   of two running sums. The FIRST ROW of the certificate mirrors no row of
   the instance: it carries a number `h` (the half) and plays the part of
   the target row of `SubsetSum.lean` for both projections. The verifier
   `Part.ptV` packs the pair (transducer `Part.pk6δ`) and runs six tests,
   combined by `bothComputableInPolyTime`; in terms of the tokens `T` of the
   instance and the cells `K` (`Part.pOK`):
   (1) the rows after the first row of the certificate (`Part.aft`), without
   their padding positions, spell `T` up to a final fragment of `T` without
   an end of number (lockstep machine `LTSRone.zipComputable`);
   (2), (3) each of the two projections passes the second and the third test
   of `SubsetSum.lean` (`SSum.v2δ`, `SSum.sR`, `SSum.sL`): the certificate
   ends at the start of a row, padding positions come last in each row, in
   every row after the first `q = r + x` with carries and no carry out,
   where `x` is the number of the row if the row is selected and `0`
   otherwise, the last row has `r = 0` (a certificate that has only its
   first row must have `h = 0`), and the `q` row of each row after
   the first equals the `r` row of the row before, where for the second row
   the padded number `h` of the first row takes the place of an `r` row;
   (4) a row end whose two selection bits are EQUAL is the last cell of the
   certificate (transducer `Part.cpδ`), so the two selections are
   complementary on the rows of the instance.
   So the first projection shows that `h` is the sum of the selected rows
   and the second that `h` is the sum of the others. `Part.ptV_iff`
   identifies the verifier with the tests; `Part.pOK_sound` (for every
   certificate, with no side hypothesis) and `Part.pOK_complete` are
   soundness and completeness, with certificates of at most `6 (|x| + 1) ^ 2`
   bits (`Part.ptV_correct`). The honest certificate is `Part.certCells6`
   with `h` written by `Nat.bits` and rows as wide as the number of tokens
   of the instance; its projections are the honest certificates
   `SSum.certCells` of `SubsetSum.lean` for the selection and for the
   complementary selection (`Part.pc_cells_pj1`, `Part.pc_cells_pj2`).
   Soundness reuses the row lemmas of `SubsetSum.lean` with a
   selection-explicit form of its chain lemma (`Part.ps_chain`).

## The strict format

    def PartitionCanon : Language Bool :=
      {w | ∃ xs : List ℕ, w = Part.encodeP xs}
    def PartitionStrict : Language Bool := PartitionCanon ⊓ Partition

`Part.mem_partitionStrict`: a string is in the strict language exactly when
it is the canonical code of a yes-instance,

    w ∈ PartitionStrict ↔ ∃ xs, w = encodeP xs ∧ HasPart xs.

What "strict" requires (`Part.mem_partitionCanon_iff_rows`): the string is
exactly the code of a list of rows none of which ends with a zero bit
(`SSt.CanonRow`). So every number is written as `Nat.bits` of its value,
without leading zeros, zero is the empty row, and nothing follows the last
number. Equivalently the string is the canonical code of its own decoded
list (`Part.mem_partitionCanon_iff_decode`), or: it is the empty string or a
canonical code `SSum.encodeSS xs t` of `SubsetSumStrict.lean`
(`Part.mem_partitionCanon_iff`, with `Part.encodeP_cons`: the first number
takes the place of the target). Unlike there, the EMPTY STRING is canonical:
it is the code of the empty list (`Part.encodeP_nil`), a yes-instance, and
so it is a member of the strict language (`Part.nil_mem_partitionStrict`).
The string `true`, which has no complete number, is not canonical
(`Part.true_notMem_partitionCanon`), nor is the code of the number one with
a leading zero (`Part.leadingZero_notMem_partitionCanon`); the strict
language is a proper part of the lenient one
(`Part.partitionStrict_ne_partition`, `Part.partitionStrict_le`). The list
itself is not constrained: every `encodeP xs` is canonical
(`Part.encodeP_mem_partitionCanon`), so the list may be empty and may
contain zeros and repeated numbers, in any order.

The reduction from the lenient language is the normaliser `SSt.normF` of
`SubsetSumStrict.lean`, unchanged. `Part.normF_eq_encodeP`, for every
bitstring `w`:

    SSt.normF w = encodeP (if ssRows w = [] then [0] else decodeP w)

So a string with at least one complete number is sent to the canonical code
of its decoded list, and a string without a complete number (the empty
string included, `SSt.normF_nil`) is sent to `false, false`, the canonical
code of the list `[0]` (`Part.normF_of_rows_nil`), NOT to the code of the
empty list that the lenient decoder reads in it. Both `[]` and `[0]` are
yes-instances, so membership is preserved, for every bitstring:
`w ∈ Partition ↔ SSt.normF w ∈ Partition` (`Part.normF_mem_partition`) and
`w ∈ Partition ↔ SSt.normF w ∈ PartitionStrict`
(`Part.normF_mem_partitionStrict`). Every value of the normaliser is a
canonical code (`Part.normF_mem_partitionCanon`), and the canonical codes of
non-empty lists are fixed points (`Part.normF_encodeP`). Canonical codes are
decided by `Part.canonDecP`: the automaton `SSt.canonDec` of
`SubsetSumStrict.lean` accepts, or the string is empty
(`Part.canonDecP_iff`, `Part.canonDecP_computable`).

* `inP_partitionCanon`: the decider is `Part.canonDecP`.
* `partition_reducible_partitionStrict`: the reduction is `SSt.normF`.
* `threeSat_reducible_partitionStrict`: the reduction is
  `w ↦ SSt.normF (Part.ptRed w)` (`Part.normF_ptRed_mem`); its value is the
  canonical code of the list of the values of the rows `Part.ptRows`
  (`Part.normF_ptRed_spec`). `Part.ptRed` alone never outputs a canonical
  code (`Part.ptRed_notMem_partitionCanon`).
* `inNP_partitionStrict`: from `inNP_partition`, `inP_imp_inNP` and
  `inNP_inf`.
* `npHard_partitionStrict`: from `npHard_partition` and
  `partition_reducible_partitionStrict`.

## Hypotheses of helper theorems

`Part.ptRed_spec`, `Part.ptRed_mem`, `Part.ptV_iff`, `Part.ptV_correct` and
the top-level theorems have no hypotheses; `Part.pOK_sound` has no
hypothesis besides the acceptance `pOK T K`.
`Part.ptRed_correct` and `Part.pp_total` assume that every variable of the
formula is below `L` (nothing is assumed about `L` itself);
`Part.hasPart_cons_iff_hasSub` assumes `N + xs.sum = 2 * T`;
`Part.pOK_complete` assumes that the rows of the tokens form a yes-instance;
`Part.encRows_append_mem_partition` and `Part.normF_of_rows_nil` assume a
string without a complete number; `Part.normF_encodeP` assumes a non-empty
list. `Part.normF_eq_encodeP`, `Part.normF_mem_partitionStrict` and
`Part.mem_partitionStrict` have no hypotheses. The other helper theorems
carry exactly the hypotheses written in their statements.

## Conventions chosen for the convenience of the proof

* The code is the one of `SubsetSum.lean`, so that its decoder, its reduction
  pipeline and its verifier tests can be reused.
* The reduction uses one balancing number, written first, instead of the two
  numbers of the textbook reduction (see above).
* The certificate has a first row that mirrors no instance row and two
  running sums in one cell; the last row end of a certificate is exempt from
  the test of the selection bits, because its selection bits select nothing.
* `PartitionStrict` is defined as the intersection
  `PartitionCanon ⊓ Partition`, so that membership in NP follows from
  closure under intersection; `Part.mem_partitionStrict` is the direct
  description. The normaliser of `SubsetSumStrict.lean` is reused unchanged,
  which is why strings without a complete number are sent to the code of
  the list `[0]`.

## What is not proved

* Other binary formats and translations between formats.
* The classical reduction from Subset Sum to Partition as an explicit map
  (only the corollary `subsetSum_reducible_partition` through the generic
  chain is stated).
* An explicit reduction from the strict language to the lenient one.
* That Partition with numbers in unary is in P, and strong or weak
  NP-completeness in the sense of pseudo-polynomial algorithms.
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. The languages and the definitions of the machines -/

section

open Turing Computability

namespace Part

open CnfS Clq HSet SSum

/-! ### Semantics -/

/-- Some sub-list of `xs` (a choice of positions) has half the total: twice
its sum is the sum of `xs`. -/
def HasPart (xs : List ℕ) : Prop := ∃ ys : List ℕ, ys.Sublist xs ∧ 2 * ys.sum = xs.sum

/-! ### The code format -/

/-- The canonical code of a list of numbers: each number in binary without
leading zeros (`Nat.bits`), in the row code of `SubsetSum.lean`. There is no
target row. -/
def encodeP (xs : List ℕ) : List Bool := encRows (xs.map Nat.bits)

/-- The total decoder: the values of the rows of a bitstring. -/
def decodeP (w : List Bool) : List ℕ := (ssRows w).map bitsVal

/-! ### The reduction from 3-SAT: the numbers -/

/-- The digit of the balancing number in the column of the clause `c`: `5`
minus the number of literals if the clause has at most three literals, and
`5` otherwise. -/
def ndig (c : Clause) : ℕ := if c.length ≤ 3 then 5 - c.length else 5

/-- The digit lists (base `8`, least significant first) of the instance for
the formula `C` and the bound `L` on its variables: the balancing number,
with one digit for each clause column, and then the numbers of
`SSum.redDigs` without the target (the literal numbers `2 L - 1, …, 0` and two
slack numbers for each clause column). -/
def ptDigs (L : ℕ) (C : Cnf) : List (List ℕ) := C.reverse.map ndig :: (redDigs L C).tail

/-- The bit rows of the instance, three bits per digit. -/
def ptRows (L : ℕ) (C : Cnf) : List (List Bool) := (ptDigs L C).map fun ds => ds.flatMap dig3

/-! ### The reduction from 3-SAT: the machine -/

/-- The writer: the writer `SSum.wδ` of `SubsetSum.lean`, except in its two
last modes. In the last copy it writes nothing for the units of the
copy-index run, counts the width of each clause (up to `4`) and writes the
digit `ndig` at the end of the clause. -/
def pwδ : WS → Option (Lt (Option (RT × Fin 4))) → WS × List AbsI
  | (.tgtB, a, p), some .u => ((.tgtB, a, p), [])
  | (.tgtC, a, mt, wi), some (.e (some (.lit, _))) => ((.tgtC, a, mt, finInc wi), [])
  | (.tgtC, a, _, wi), some (.e (some (.cl, _))) =>
    ((.tgtC, a, 0, 0), wLit (rdig (if wi.val ≤ 3 then 5 - wi.val else 5)))
  | s, x => wδ s x

/-- The reduction from 3-SAT: the pipeline of `SSum.ssRed` with the writer
`pwδ`. -/
def ptRed (w : List Bool) : List Bool :=
  (absF (Universal.trRun pwδ (fun _ => []) (.cnt, 0, 0, 0)
    (roundF tkR selR (Universal.trRun rdδ rdFin .init (ssPad w)))) 0 0).reverse

/-! ### The verifier -/

/-- A cell of a certificate, six bits `(a, b, q, r, q', r')`: the cell
`(a, b, q, r)` of `SubsetSum.lean` for a first running sum and the cell
`(a, b, q', r')` for a second one. -/
abbrev Cell6 : Type := Bool × Bool × Bool × Bool × Bool × Bool

/-- The cell of the first running sum. -/
def pj1 (c : Cell6) : Cell := (c.1, c.2.1, c.2.2.1, c.2.2.2.1)

/-- The cell of the second running sum. -/
def pj2 (c : Cell6) : Cell := (c.1, c.2.1, c.2.2.2.2.1, c.2.2.2.2.2)

/-- The cells of a certificate: groups of six bits; an incomplete last group
is dropped. -/
def cells6 : List Bool → List Cell6
  | a :: b :: q :: r :: q' :: r' :: l => (a, b, q, r, q', r') :: cells6 l
  | _ => []

/-- The state of the packer: a pending `false` of the instance, and the bits
of the current certificate cell read so far. -/
abbrev PkS6 : Type :=
  Bool × Option (Bool × Option (Bool × Option (Bool × Option (Bool × Option Bool))))

/-- The packer: tokens of the instance and cells of the certificate. -/
def pk6δ : PkS6 → Bool ⊕ Bool → PkS6 × List (Option Bool ⊕ Cell6)
  | (false, k), .inl true => ((false, k), [.inl (some false)])
  | (false, k), .inl false => ((true, k), [])
  | (true, k), .inl b => ((false, k), [.inl (if b then some true else none)])
  | (p, none), .inr a => ((p, some (a, none)), [])
  | (p, some (a, none)), .inr b => ((p, some (a, some (b, none))), [])
  | (p, some (a, some (b, none))), .inr q => ((p, some (a, some (b, some (q, none)))), [])
  | (p, some (a, some (b, some (q, none)))), .inr r =>
    ((p, some (a, some (b, some (q, some (r, none))))), [])
  | (p, some (a, some (b, some (q, some (r, none))))), .inr q' =>
    ((p, some (a, some (b, some (q, some (r, some q'))))), [])
  | (p, some (a, some (b, some (q, some (r, some q'))))), .inr r' =>
    ((p, none), [.inr (a, b, q, r, q', r')])

/-- The packed pair. -/
def ptPack (p : List Bool × List Bool) : List (Option Bool ⊕ Cell6) :=
  Universal.trRun pk6δ (fun _ => []) (false, none) (encodePair p)

/-- The projection of the packed pair to the first (`false`) or the second
(`true`) running sum. -/
def pjδ (i : Bool) : Unit → Option Bool ⊕ Cell6 → Unit × List (Option Bool ⊕ Cell)
  | _, .inl t => ((), [.inl t])
  | _, .inr c => ((), [.inr (if i then pj2 c else pj1 c)])

/-- The projection to the first running sum without the first row of the
certificate. The state says whether the end of the first row has been
read. -/
def afδ : Bool → Option Bool ⊕ Cell6 → Bool × List (Option Bool ⊕ Cell)
  | s, .inl t => (s, [.inl t])
  | true, .inr c => (true, [.inr (pj1 c)])
  | false, .inr c => (!c.1 && !c.2.1, [])

/-- The test of the selection bits; an error is written as `true`. The state
says that the last cell ended a row and gave the same selection bit to both
running sums; then no cell may follow. -/
def cpδ : Bool → Option Bool ⊕ Cell6 → Bool × List Bool
  | s, .inl _ => (s, [])
  | s, .inr (a, b, q, _, q', _) => (!a && !b && (q == q'), if s then [true] else [])

/-- The cells after the first row. -/
def aft : List Cell → List Cell
  | [] => []
  | (a, b, _, _) :: K => if !a && !b then K else aft K

def ptV1 (p : List Bool × List Bool) : Bool :=
  (LTSRone.zipFun Sum.isLeft (Universal.trRun s1δ (fun _ => []) ()
    (Universal.trRun afδ (fun _ => []) false (ptPack p)))).any bad1

def ptV2 (i : Bool) (p : List Bool × List Bool) : Bool :=
  (Universal.trRun v2δ v2Fin v2Init (Universal.trRun (pjδ i) (fun _ => []) () (ptPack p))).any id

def ptV3 (i : Bool) (p : List Bool × List Bool) : Bool :=
  (LTSRone.zipFun Sum.isLeft (Universal.trRun s3δ (fun _ => []) true
    (Universal.trRun (pjδ i) (fun _ => []) () (ptPack p)))).any bad3

def ptV4 (p : List Bool × List Bool) : Bool :=
  (Universal.trRun cpδ (fun _ => []) false (ptPack p)).any id

/-- The verifier: none of the six tests finds an error. -/
def ptV (p : List Bool × List Bool) : Bool :=
  (fun a b : Bool => a && !b) ((fun a b : Bool => a && !b) ((fun a b : Bool => a && !b)
    ((fun a b : Bool => a && !b) ((fun a b : Bool => !a && !b) (ptV1 p) (ptV2 false p))
      (ptV3 false p)) (ptV2 true p)) (ptV3 true p)) (ptV4 p)

/-- The tests of the verifier, for the tokens `T` of an instance and the
cells `K` of a certificate: the rows after the first row of the certificate
spell the instance; each of the two projections passes the second and the
third test of `SubsetSum.lean`; the selection bits of the two projections are
complementary. -/
def pOK (T : List (Option Bool)) (K : List Cell6) : Prop :=
  (st1 (aft (K.map pj1)) <+: T ∧ ∀ u ∈ T.drop (st1 (aft (K.map pj1))).length, u ≠ none) ∧
    ((Universal.trRun v2δ v2Fin v2Init ((K.map pj1).map Sum.inr)).any id = false ∧
      sR true (K.map pj1) <+: sL true (K.map pj1)) ∧
    ((Universal.trRun v2δ v2Fin v2Init ((K.map pj2).map Sum.inr)).any id = false ∧
      sR true (K.map pj2) <+: sL true (K.map pj2)) ∧
    (Universal.trRun cpδ (fun _ => []) false (K.map Sum.inr)).any id = false

/-! ### The honest certificate -/

/-- The complementary selection. -/
def flipSel (l : List (List Bool × Bool)) : List (List Bool × Bool) :=
  l.map fun p => (p.1, !p.2)

/-- The cells of a row of width `W`: the bits `x` of the number, padded, with
the bits of `q`, `r`, `q'` and `r'`. -/
def certBody6 (W : ℕ) (x : List Bool) (q r q' r' : ℕ) : List Cell6 :=
  (List.range W).map fun k =>
    (decide (k < x.length), if k < x.length then x.getD k false else true, q.testBit k,
      r.testBit k, q'.testBit k, r'.testBit k)

/-- The rows after the first: the first running sum adds the selected rows,
the second one the others. -/
def certRows6 (W : ℕ) : List (List Bool × Bool) → List Cell6
  | [] => []
  | p :: l =>
    certBody6 W p.1 ((if p.2 then bitsVal p.1 else 0) + selSum l) (selSum l)
        ((if !p.2 then bitsVal p.1 else 0) + selSum (flipSel l)) (selSum (flipSel l)) ++
      (false, false, nextSel l, false, nextSel (flipSel l), false) :: certRows6 W l

/-- The cells of the honest certificate for the first row `r0` (the half)
and the rows `l` with their selection bits, at width `W`. -/
def certCells6 (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool)) : List Cell6 :=
  certBody6 W r0 0 0 0 0 ++
    (false, false, nextSel l, false, nextSel (flipSel l), false) :: certRows6 W l

/-- A cell as six bits. -/
def cellBits6 (c : Cell6) : List Bool := [c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2]

end Part

/-- PARTITION, with numbers in binary: the bitstrings whose rows, read as
numbers, have a sub-list with half the total. Every row is a number; there is
no target. -/
def Partition : Language Bool := {w | Part.HasPart ((SSum.ssRows w).map SSum.bitsVal)}

/-- The canonical codes of lists of numbers: exactly the strings
`Part.encodeP xs`. -/
def PartitionCanon : Language Bool := {w | ∃ xs : List ℕ, w = Part.encodeP xs}

/-- Partition for the strict format: the canonical codes of yes-instances. -/
def PartitionStrict : Language Bool := PartitionCanon ⊓ Partition

end

/-! ## Part 2. Soundness of the code format and sanity checks -/

section

open Turing Computability

namespace Part

open CnfS Clq HSet SSum

/-! ## Soundness of the code format and sanity checks -/

/-! ### The semantics -/

/-- The empty list is a yes-instance. -/
theorem hasPart_nil : HasPart [] := ⟨[], List.Sublist.refl _, rfl⟩

/-- A yes-instance has an even total `2 * h` and a sub-list of sum `h`. -/
theorem hasPart_iff_hasSub (xs : List ℕ) :
    HasPart xs ↔ ∃ h : ℕ, xs.sum = 2 * h ∧ HasSub xs h := by
  constructor
  · rintro ⟨ys, hs, h⟩
    exact ⟨ys.sum, h.symm, ys, hs, rfl⟩
  · rintro ⟨h, hx, ys, hs, rfl⟩
    exact ⟨ys, hs, hx.symm⟩

/-- A list with an odd total is a no-instance. -/
theorem not_hasPart_of_odd {xs : List ℕ} (h : xs.sum % 2 = 1) : ¬ HasPart xs := by
  rintro ⟨ys, _, h2⟩
  omega

/-- the complement of a sub-list -/
theorem pf_sublist_compl {ys xs : List ℕ} (h : ys.Sublist xs) :
    ∃ zs : List ℕ, zs.Sublist xs ∧ ys.sum + zs.sum = xs.sum := by
  induction h with
  | slnil => exact ⟨[], List.Sublist.refl _, rfl⟩
  | cons a _ ih =>
    obtain ⟨zs, hz, hs⟩ := ih
    exact ⟨a :: zs, hz.cons_cons a, by rw [List.sum_cons, List.sum_cons]; omega⟩
  | cons_cons a _ ih =>
    obtain ⟨zs, hz, hs⟩ := ih
    exact ⟨zs, hz.cons a, by rw [List.sum_cons, List.sum_cons]; omega⟩

/-- the selected and the unselected part of a list add up to its sum -/
theorem pf_mask_sum (xs : List ℕ) (m : List Bool) (hm : m.length = xs.length) :
    (((xs.zip m).filter fun p => p.2).map fun p => p.1).sum +
      (((xs.zip m).filter fun p => !p.2).map fun p => p.1).sum = xs.sum := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    cases m with
    | nil => simp at hm
    | cons b m =>
      have h := ih m (by simpa using hm)
      cases b
      · show (((xs.zip m).filter fun p => p.2).map fun p => p.1).sum +
          (a + (((xs.zip m).filter fun p => !p.2).map fun p => p.1).sum) = a + xs.sum
        omega
      · show (a + (((xs.zip m).filter fun p => p.2).map fun p => p.1).sum) +
          (((xs.zip m).filter fun p => !p.2).map fun p => p.1).sum = a + xs.sum
        omega

/-- a mask splitting the list into two parts of equal sum -/
theorem hasPart_iff_mask (xs : List ℕ) :
    HasPart xs ↔ ∃ m : List Bool, m.length = xs.length ∧
      (((xs.zip m).filter fun p => p.2).map fun p => p.1).sum =
        (((xs.zip m).filter fun p => !p.2).map fun p => p.1).sum := by
  rw [hasPart_iff_hasSub]
  constructor
  · rintro ⟨h, hx, hsub⟩
    obtain ⟨m, hm, hsel⟩ := (hasSub_iff_mask xs h).mp hsub
    have h1 := pf_mask_sum xs m hm
    exact ⟨m, hm, by omega⟩
  · rintro ⟨m, hm, heq⟩
    have h1 := pf_mask_sum xs m hm
    refine ⟨(((xs.zip m).filter fun p => p.2).map fun p => p.1).sum, ?_,
      (hasSub_iff_mask xs _).mpr ⟨m, hm, rfl⟩⟩
    omega

/-- a set of positions whose sum equals the sum of the other positions -/
theorem hasPart_iff_finset (xs : List ℕ) :
    HasPart xs ↔ ∃ I : Finset (Fin xs.length), ∑ i ∈ I, xs.get i = ∑ i ∈ Iᶜ, xs.get i := by
  have h2 : ∑ i : Fin xs.length, xs.get i = xs.sum := by
    rw [← Fin.sum_ofFn, List.ofFn_get]
  rw [hasPart_iff_hasSub]
  constructor
  · rintro ⟨h, hx, hsub⟩
    obtain ⟨I, hI⟩ := (hasSub_iff_finset xs h).mp hsub
    have h1 := Finset.sum_add_sum_compl I xs.get
    exact ⟨I, by omega⟩
  · rintro ⟨I, hI⟩
    have h1 := Finset.sum_add_sum_compl I xs.get
    refine ⟨∑ i ∈ I, xs.get i, ?_, (hasSub_iff_finset xs _).mpr ⟨I, rfl⟩⟩
    omega

/-- Being a yes-instance does not depend on the order of the numbers. -/
theorem hasPart_perm {xs ys : List ℕ} (h : xs.Perm ys) : HasPart xs ↔ HasPart ys := by
  rw [hasPart_iff_hasSub, hasPart_iff_hasSub, h.sum_eq]
  exact exists_congr fun t => and_congr_right fun _ => hasSub_perm h t

/-- A number `0` may be removed. -/
theorem hasPart_cons_zero (xs : List ℕ) : HasPart (0 :: xs) ↔ HasPart xs := by
  constructor
  · rintro ⟨ys, hs, h⟩
    rw [List.sum_cons, Nat.zero_add] at h
    rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, rfl, h1⟩
    · exact ⟨ys, h1, h⟩
    · rw [List.sum_cons, Nat.zero_add] at h
      exact ⟨r, h1, h⟩
  · rintro ⟨ys, hs, h⟩
    refine ⟨ys, hs.cons 0, ?_⟩
    rw [List.sum_cons, Nat.zero_add]
    exact h

/-! ### The code -/

/-- The decoder inverts the encoder. -/
theorem decodeP_encodeP (xs : List ℕ) : decodeP (encodeP xs) = xs := by
  unfold decodeP encodeP
  rw [ssRows_encRows, uf_map_bitsVal_bits]

/-- The encoder is injective. -/
theorem encodeP_injective {xs ys : List ℕ} (h : encodeP xs = encodeP ys) : xs = ys := by
  have h1 := decodeP_encodeP xs
  rw [h, decodeP_encodeP] at h1
  exact h1.symm

/-! ### The language -/

/-- A string is a member iff the decoded list is a yes-instance. -/
theorem mem_partition_iff (w : List Bool) : w ∈ Partition ↔ HasPart (decodeP w) := Iff.rfl

/-- Membership of a canonical code. -/
theorem encodeP_mem_partition (xs : List ℕ) : encodeP xs ∈ Partition ↔ HasPart xs := by
  rw [mem_partition_iff, decodeP_encodeP]

/-- Membership of a code of rows depends only on the values of the rows. -/
theorem encRows_mem_partition (R : List (List Bool)) :
    encRows R ∈ Partition ↔ HasPart (R.map bitsVal) := by
  show HasPart ((ssRows (encRows R)).map bitsVal) ↔ _
  rw [ssRows_encRows]

/-- A trailing fragment without a complete number does not change membership. -/
theorem encRows_append_mem_partition (R : List (List Bool)) (v : List Bool)
    (hv : ssRows v = []) : encRows R ++ v ∈ Partition ↔ HasPart (R.map bitsVal) := by
  show HasPart ((ssRows (encRows R ++ v)).map bitsVal) ↔ _
  rw [ssRows_encRows_append R v hv]

/-- A string without a complete number is a member (the empty list of numbers). -/
theorem mem_partition_of_rows_nil {w : List Bool} (h : ssRows w = []) : w ∈ Partition := by
  show HasPart ((ssRows w).map bitsVal)
  rw [h]
  exact hasPart_nil

/-- The empty string is a member. -/
theorem nil_mem_partition : ([] : List Bool) ∈ Partition := mem_partition_of_rows_nil rfl

/-- A string of `true` is a member: it has no row. -/
theorem replicate_true_mem_partition (k : ℕ) : List.replicate k true ∈ Partition :=
  mem_partition_of_rows_nil (ssRows_replicate_true k)

/-! ### Examples -/

/-- Two equal numbers form a yes-instance. -/
theorem hasPart_one_one : HasPart [1, 1] := ⟨[1], by decide, rfl⟩

/-- `1 + 2 = 3`. -/
theorem hasPart_one_two_three : HasPart [1, 2, 3] := ⟨[3], by decide, rfl⟩

/-- The total `3` is odd. -/
theorem not_hasPart_one_two : ¬ HasPart [1, 2] := not_hasPart_of_odd (by decide)

/-- The single number `0` is a yes-instance (the empty sub-list). -/
theorem hasPart_zero : HasPart [0] := ⟨[], List.nil_sublist _, rfl⟩

/-- A single positive number cannot be split, even if it is even. -/
theorem not_hasPart_two : ¬ HasPart [2] := by
  rw [hasPart_iff_hasSub]
  rintro ⟨h, hx, hs⟩
  rw [hasSub_cons, hasSub_nil, hasSub_nil] at hs
  have hx2 : 2 = 2 * h := hx
  omega

/-- `3 + 2 = 1 + 1 + 2 + 1`. -/
theorem hasPart_six : HasPart [3, 1, 1, 2, 2, 1] := ⟨[3, 2], by decide, rfl⟩

/-- A canonical code of a yes-instance is a member. -/
theorem yes_mem_partition : encodeP [3, 1, 1, 2, 2, 1] ∈ Partition :=
  (encodeP_mem_partition _).mpr hasPart_six

/-- A canonical code of a no-instance (odd total) is not a member. -/
theorem no_notMem_partition : encodeP [1, 2] ∉ Partition := fun h =>
  not_hasPart_one_two ((encodeP_mem_partition _).mp h)

/-- The canonical code of the single number `2` is not a member. -/
theorem one_notMem_partition : encodeP [2] ∉ Partition := fun h =>
  not_hasPart_two ((encodeP_mem_partition _).mp h)

/-- The code of the single number `0` is a member. -/
theorem zero_mem_partition : encodeP [0] ∈ Partition :=
  (encodeP_mem_partition _).mpr hasPart_zero

/-- The language is not empty. -/
theorem partition_ne_zero : Partition ≠ (0 : Language Bool) := fun h => by
  have := nil_mem_partition
  rw [h] at this
  exact this

/-- The language is not the set of all strings. -/
theorem partition_ne_top : Partition ≠ (⊤ : Language Bool) := fun h =>
  no_notMem_partition (h ▸ trivial)

end Part

end

/-! ## Part 3. The numbers of a formula and the correctness of the reduction (no machines) -/

section

open Turing Computability

namespace Part

open CnfS Clq HSet SSum

/-! ### One more number turns Subset Sum into Partition -/

/-- If `N` plus the total of `xs` is twice `T`, then `N :: xs` has a sub-list
with half the total iff some sub-list of `xs` has sum `T`. -/
theorem hasPart_cons_iff_hasSub {N T : ℕ} {xs : List ℕ} (h : N + xs.sum = 2 * T) :
    HasPart (N :: xs) ↔ HasSub xs T := by
  constructor
  · rintro ⟨ys, hys, hsum⟩
    rw [List.sum_cons] at hsum
    rcases List.sublist_cons_iff.mp hys with h1 | ⟨r, rfl, h1⟩
    · exact ⟨ys, h1, by omega⟩
    · obtain ⟨zs, hz, hs⟩ := pf_sublist_compl h1
      rw [List.sum_cons] at hsum
      exact ⟨zs, hz, by omega⟩
  · rintro ⟨ys, hys, rfl⟩
    exact ⟨ys, hys.cons N, by rw [List.sum_cons]; omega⟩

/-! ### The total of the numbers of the Subset Sum instance -/

theorem pp_sum_range {M : Type} [AddCommMonoid M] (F : ℕ → M) : ∀ n : ℕ,
    ((List.range n).reverse.map F).sum = ∑ k ∈ Finset.range n, F k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.sum_cons, pp_sum_range F n, Finset.sum_range_succ, add_comm]

theorem pp_sum_slack {M : Type} [AddCommMonoid M] (e : ℕ → M) : ∀ n : ℕ,
    ((List.range n).flatMap fun p => [2 • e p, e p]).sum = ∑ p ∈ Finset.range n, 3 • e p
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.sum_append,
      pp_sum_slack e n, Finset.sum_range_succ]
    congr 1
    simp [succ_nsmul]

/-- The column sums of all the numbers: every literal number and three units
of slack in every clause column. -/
theorem pp_total_col (L : ℕ) (C : Cnf) :
    ((un_nums L C).map un_dg).sum = un_col L C (fun _ => true) (fun _ => 3) := by
  rw [un_map_nums, List.sum_append, pp_sum_range, pp_sum_slack]
  simp [un_col]

/-- The literal numbers together have, in the column of a clause with at
most three literals, the number of its literals. -/
theorem pp_clause_total (L : ℕ) (c : Clause) (hc : ∀ l ∈ c, l.2 < L) (h3 : c.length ≤ 3) :
    ∑ k ∈ Finset.range (2 * L), (if (fun _ : ℕ => true) k = true then cdig k c else 0) =
      c.length := by
  rw [un_clause_sum_eq L (fun _ => true) c hc h3]
  simp

/-- Column by column, the balancing number and all the numbers of the Subset
Sum instance add up to twice the target digit. -/
theorem pp_col (L : ℕ) (C : Cnf) (hv : ∀ c ∈ C, ∀ l ∈ c, l.2 < L) (i : ℕ) :
    (C.reverse.map ndig).getD i 0 + un_col L C (fun _ => true) (fun _ => 3) i =
      2 * un_dg (un_tgt L C) i := by
  by_cases hi : i < C.reverse.length
  · have hi' : i < C.length := by simpa using hi
    have hc : C.reverse[i] ∈ C := List.mem_reverse.1 (List.getElem_mem hi)
    have hN : (C.reverse.map ndig).getD i 0 = ndig C.reverse[i] := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    rw [un_col_lt L C _ _ i hi, un_tgt_apply, hN, ite_eq_left hi']
    by_cases h3 : C.reverse[i].length ≤ 3
    · rw [pp_clause_total L _ (hv _ hc) h3]
      unfold ndig
      rw [ite_eq_left h3]
      omega
    · rw [un_clause_sum_zero L _ _ h3]
      unfold ndig
      rw [ite_eq_right h3]
  · have hi' : ¬ i < C.length := by simpa using hi
    obtain ⟨x, rfl⟩ : ∃ x, i = C.length + x := ⟨i - C.length, by omega⟩
    have hN : (C.reverse.map ndig).getD (C.length + x) 0 = 0 :=
      List.getD_eq_default _ _ (by simp)
    rw [un_col_ge, un_tgt_apply, hN, ite_eq_right hi']
    by_cases hx : x < L
    · have hb : C.length + x < C.length + L := by omega
      rw [ite_eq_left hx, ite_eq_left hb]
      rfl
    · have hb : ¬ C.length + x < C.length + L := by omega
      rw [ite_eq_right hx, ite_eq_right hb]

/-- The balancing number plus the total of the numbers of the Subset Sum
instance is twice its target (values in base `8`; no condition on carries is
needed). -/
theorem pp_total (L : ℕ) (C : Cnf) (hv : ∀ c ∈ C, ∀ l ∈ c, l.2 < L) :
    Nat.ofDigits 8 (C.reverse.map ndig) + ((un_nums L C).map (Nat.ofDigits 8)).sum =
      2 * Nat.ofDigits 8 (un_tgt L C) := by
  have h1 := ofDigits_colSum 8 (C.reverse.map ndig :: un_nums L C)
  have h2 := ofDigits_colSum 8 [un_tgt L C, un_tgt L C]
  rw [List.map_cons, List.sum_cons] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
  rw [← h1, two_mul, ← h2]
  refine un_ofDigits_congr 8 _ _ fun i => ?_
  rw [un_getD_colSum, un_getD_colSum, List.map_cons, List.sum_cons, un_map_dg_sum, pp_total_col]
  have h := pp_col L C hv i
  show _ = un_dg (un_tgt L C) i + (un_dg (un_tgt L C) i + 0)
  omega

/-! ### The correctness of the reduction -/

theorem pp_ndig_lt (c : Clause) : ndig c < 8 := by
  unfold ndig
  split_ifs <;> omega

/-- The values of the bit rows: the value of the balancing number, then the
values of the rows of the Subset Sum instance without its target. -/
theorem pp_rows_vals (L : ℕ) (C : Cnf) :
    (ptRows L C).map bitsVal =
      Nat.ofDigits 8 (C.reverse.map ndig) :: ((redRows L C).map bitsVal).tail := by
  have h : ∀ d ∈ C.reverse.map ndig, d < 8 := by
    intro d hd
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd
    exact pp_ndig_lt c
  show bitsVal ((C.reverse.map ndig).flatMap dig3) ::
    (((redDigs L C).tail.map fun ds => ds.flatMap dig3).map bitsVal) = _
  rw [bitsVal_dig3 _ h]
  rfl

/-- The correctness of the reduction from 3-SAT: the instance of PARTITION
for the formula `C` with variables below `L` has a sub-list with half the
total iff every clause of `C` has at most three literals and `C` is
satisfiable. -/
theorem ptRed_correct (L : ℕ) (C : Cnf) (hv : ∀ c ∈ C, ∀ l ∈ c, l.2 < L) :
    HasPart ((ptRows L C).map bitsVal) ↔ (∀ c ∈ C, c.length ≤ 3) ∧ Satisfiable C := by
  have hT : ((redRows L C).map bitsVal).headD 0 = Nat.ofDigits 8 (un_tgt L C) := by
    rw [un_rows_digs]
    rfl
  have hX : ((redRows L C).map bitsVal).tail = (un_nums L C).map (Nat.ofDigits 8) := by
    rw [un_rows_digs]
    rfl
  rw [pp_rows_vals, ← red_correct L C hv, hT, hX]
  exact hasPart_cons_iff_hasSub (pp_total L C hv)

end Part

end

/-! ## Part 4. The verifier computes the tests -/

section

open Turing Computability

namespace Part

open CnfS Clq HSet SSum

/-! ### The packer -/

theorem pm_pk_cert (p : Bool) : ∀ c : List Bool,
    Universal.trRun pk6δ (fun _ => []) (p, none) (c.map Sum.inr) = (cells6 c).map Sum.inr
  | [] => rfl
  | [_] => by cases p <;> rfl
  | [_, _] => by cases p <;> rfl
  | [_, _, _] => by cases p <;> rfl
  | [_, _, _, _] => by cases p <;> rfl
  | [_, _, _, _, _] => by cases p <;> rfl
  | a :: b :: q :: r :: q' :: r' :: l => by
    have ih := pm_pk_cert p l
    have h : Universal.trRun pk6δ (fun _ => []) (p, none)
        ((a :: b :: q :: r :: q' :: r' :: l).map Sum.inr) =
        Sum.inr (a, b, q, r, q', r') ::
          Universal.trRun pk6δ (fun _ => []) (p, none) (l.map Sum.inr) := by
      cases p <;> rfl
    rw [h, ih]
    rfl

theorem pm_pk_run (c : List Bool) : ∀ (x : List Bool) (p : Bool),
    Universal.trRun pk6δ (fun _ => []) (p, none) (x.map Sum.inl ++ c.map Sum.inr) =
      (ssToks p x).map Sum.inl ++ (cells6 c).map Sum.inr
  | [], p => pm_pk_cert p c
  | true :: x, false => congrArg (List.cons (Sum.inl (some false))) (pm_pk_run c x false)
  | false :: x, false => pm_pk_run c x true
  | true :: x, true => congrArg (List.cons (Sum.inl (some true))) (pm_pk_run c x false)
  | false :: x, true => congrArg (List.cons (Sum.inl none)) (pm_pk_run c x false)

/-- The packed pair: the tokens of the instance, then the cells of the
certificate. -/
theorem pm_pack (x c : List Bool) :
    ptPack (x, c) = (ssToks false x).map Sum.inl ++ (cells6 c).map Sum.inr :=
  pm_pk_run c x false

/-! ### The projections -/

theorem pm_pj1_cert (K : List Cell6) :
    Universal.trRun (pjδ false) (fun _ => []) () (K.map Sum.inr) = (K.map pj1).map Sum.inr := by
  induction K with
  | nil => rfl
  | cons c K ih => exact congrArg (List.cons (Sum.inr (pj1 c))) ih

theorem pm_pj2_cert (K : List Cell6) :
    Universal.trRun (pjδ true) (fun _ => []) () (K.map Sum.inr) = (K.map pj2).map Sum.inr := by
  induction K with
  | nil => rfl
  | cons c K ih => exact congrArg (List.cons (Sum.inr (pj2 c))) ih

/-- The first projection of the packed pair. -/
theorem pm_pj1_run (T : List (Option Bool)) (K : List Cell6) :
    Universal.trRun (pjδ false) (fun _ => []) () (T.map Sum.inl ++ K.map Sum.inr) =
      T.map Sum.inl ++ (K.map pj1).map Sum.inr := by
  induction T with
  | nil => exact pm_pj1_cert K
  | cons t T ih => exact congrArg (List.cons (Sum.inl t)) ih

/-- The second projection of the packed pair. -/
theorem pm_pj2_run (T : List (Option Bool)) (K : List Cell6) :
    Universal.trRun (pjδ true) (fun _ => []) () (T.map Sum.inl ++ K.map Sum.inr) =
      T.map Sum.inl ++ (K.map pj2).map Sum.inr := by
  induction T with
  | nil => exact pm_pj2_cert K
  | cons t T ih => exact congrArg (List.cons (Sum.inl t)) ih

theorem pm_af_true (K : List Cell6) :
    Universal.trRun afδ (fun _ => []) true (K.map Sum.inr) = (K.map pj1).map Sum.inr := by
  induction K with
  | nil => rfl
  | cons c K ih => exact congrArg (List.cons (Sum.inr (pj1 c))) ih

theorem pm_af_false (K : List Cell6) :
    Universal.trRun afδ (fun _ => []) false (K.map Sum.inr) =
      (aft (K.map pj1)).map Sum.inr := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    obtain ⟨a, b, q, r, q', r'⟩ := c
    cases a <;> cases b
    · exact pm_af_true K
    · exact ih
    · exact ih
    · exact ih

/-- The first projection of the packed pair without the first row of the
certificate. -/
theorem pm_af_run (T : List (Option Bool)) (K : List Cell6) :
    Universal.trRun afδ (fun _ => []) false (T.map Sum.inl ++ K.map Sum.inr) =
      T.map Sum.inl ++ (aft (K.map pj1)).map Sum.inr := by
  induction T with
  | nil => exact pm_af_false K
  | cons t T ih => exact congrArg (List.cons (Sum.inl t)) ih

/-! ### The first test -/

theorem pm_V1_iff (x c : List Bool) : ptV1 (x, c) = false ↔
    st1 (aft ((cells6 c).map pj1)) <+: ssToks false x ∧
      ∀ u ∈ (ssToks false x).drop (st1 (aft ((cells6 c).map pj1))).length, u ≠ none := by
  unfold ptV1
  rw [pm_pack, pm_af_run, vm_s1_run, LTSRone.zipFun, List.any_reverse, vm_filtL, vm_filtR]
  exact vm_zip1 _ _

/-! ### The second test -/

theorem pm_V2_eq1 (x c : List Bool) : ptV2 false (x, c) =
    (Universal.trRun v2δ v2Fin v2Init (((cells6 c).map pj1).map Sum.inr)).any id := by
  unfold ptV2
  rw [pm_pack, pm_pj1_run, vm_v2_skip]

theorem pm_V2_eq2 (x c : List Bool) : ptV2 true (x, c) =
    (Universal.trRun v2δ v2Fin v2Init (((cells6 c).map pj2).map Sum.inr)).any id := by
  unfold ptV2
  rw [pm_pack, pm_pj2_run, vm_v2_skip]

/-! ### The third test -/

theorem pm_V3_iff1 (x c : List Bool) : ptV3 false (x, c) = false ↔
    sR true ((cells6 c).map pj1) <+: sL true ((cells6 c).map pj1) := by
  unfold ptV3
  rw [pm_pack, pm_pj1_run, vm_s3_skip, LTSRone.zipFun, List.any_reverse, vm_s3_filtL,
    vm_s3_filtR]
  exact vm_zip3 _ _

theorem pm_V3_iff2 (x c : List Bool) : ptV3 true (x, c) = false ↔
    sR true ((cells6 c).map pj2) <+: sL true ((cells6 c).map pj2) := by
  unfold ptV3
  rw [pm_pack, pm_pj2_run, vm_s3_skip, LTSRone.zipFun, List.any_reverse, vm_s3_filtL,
    vm_s3_filtR]
  exact vm_zip3 _ _

/-! ### The fourth test -/

theorem pm_cp_skip (T : List (Option Bool)) (L : List (Option Bool ⊕ Cell6)) (s : Bool) :
    Universal.trRun cpδ (fun _ => []) s (T.map Sum.inl ++ L) =
      Universal.trRun cpδ (fun _ => []) s L := by
  induction T with
  | nil => rfl
  | cons t T ih => exact ih

theorem pm_V4_eq (x c : List Bool) : ptV4 (x, c) =
    (Universal.trRun cpδ (fun _ => []) false ((cells6 c).map Sum.inr)).any id := by
  unfold ptV4
  rw [pm_pack, pm_cp_skip]

/-! ### The verifier -/

/-- The verifier computes the pure tests on the tokens of the instance and
the cells of the certificate. -/
theorem ptV_iff (x c : List Bool) : ptV (x, c) = true ↔ pOK (ssToks false x) (cells6 c) := by
  show (((((!ptV1 (x, c) && !ptV2 false (x, c)) && !ptV3 false (x, c)) && !ptV2 true (x, c)) &&
    !ptV3 true (x, c)) && !ptV4 (x, c)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_true',
    Bool.not_eq_true', Bool.not_eq_true', pm_V1_iff, pm_V2_eq1, pm_V3_iff1, pm_V2_eq2,
    pm_V3_iff2, pm_V4_eq]
  unfold pOK
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

theorem pm_V1_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool ptV1) :=
  LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp
    ⟨Universal.transducerComputable encodePair pk6δ (fun _ => []) (false, none)⟩
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ Cell6) → _) afδ (fun _ => [])
      false⟩)
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ Cell) → _) s1δ (fun _ => []) ()⟩)
    (LTSRone.zipComputable (Sum.inl none : VG) Sum.isLeft))
    ⟨anyComputableInPolyTime (id : List (Option VG × Option VG) → _) bad1⟩

theorem pm_V2_computable (i : Bool) :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool (ptV2 i)) :=
  LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp
    ⟨Universal.transducerComputable encodePair pk6δ (fun _ => []) (false, none)⟩
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ Cell6) → _) (pjδ i) (fun _ => [])
      ()⟩)
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ Cell) → _) v2δ v2Fin v2Init⟩)
    ⟨anyComputableInPolyTime (id : List Bool → _) id⟩

theorem pm_V3_computable (i : Bool) :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool (ptV3 i)) :=
  LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp
    ⟨Universal.transducerComputable encodePair pk6δ (fun _ => []) (false, none)⟩
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ Cell6) → _) (pjδ i) (fun _ => [])
      ()⟩)
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ Cell) → _) s3δ (fun _ => [])
      true⟩)
    (LTSRone.zipComputable (Sum.inl none : VG) Sum.isLeft))
    ⟨anyComputableInPolyTime (id : List (Option VG × Option VG) → _) bad3⟩

theorem pm_V4_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool ptV4) :=
  LTSRone.ptComp (LTSRone.ptComp
    ⟨Universal.transducerComputable encodePair pk6δ (fun _ => []) (false, none)⟩
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ Cell6) → _) cpδ (fun _ => [])
      false⟩)
    ⟨anyComputableInPolyTime (id : List Bool → _) id⟩

/-- The verifier is computable in polynomial time. -/
theorem ptV_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool ptV) := by
  obtain ⟨h1⟩ := pm_V1_computable
  obtain ⟨h2⟩ := pm_V2_computable false
  obtain ⟨h3⟩ := pm_V3_computable false
  obtain ⟨h4⟩ := pm_V2_computable true
  obtain ⟨h5⟩ := pm_V3_computable true
  obtain ⟨h6⟩ := pm_V4_computable
  exact ⟨bothComputableInPolyTime (fun a b : Bool => a && !b)
    (bothComputableInPolyTime (fun a b : Bool => a && !b)
      (bothComputableInPolyTime (fun a b : Bool => a && !b)
        (bothComputableInPolyTime (fun a b : Bool => a && !b)
          (bothComputableInPolyTime (fun a b : Bool => !a && !b) h1 h2) h3) h4) h5) h6⟩

/-! ### Sanity checks -/

example : aft [(true, true, false, false), (false, false, true, false),
    (true, false, true, true)] = [(true, false, true, true)] := by decide +kernel

end Part

end

/-! ## Part 5. Soundness of the tests -/

section

open Turing Computability

namespace Part

open CnfS Clq HSet SSum

/-! ### Soundness of the tests of the verifier -/

/-! #### The sum of a running sum, with its selection -/

/-- The sum of the rows selected by a running sum: the first row by the
given bit, each later row by the `q` bit of the row end before it. -/
def ps_selTot : Bool → List (List Cell × Bool × Bool) → ℕ
  | _, [] => 0
  | s, p :: L => (if s then bitsVal (vs_real p.1) else 0) + ps_selTot p.2.1 L

/-- `vs_chain` with the selection made explicit. -/
theorem ps_chain (L : List (List Cell × Bool × Bool)) (hL : ∀ p ∈ L, vs_ns p.1)
    (s z : Bool) (P : List Bool) (hz : z = true → bitsVal P = 0)
    (h2 : vs_ok (false, s, false, false, true, z, true) (vs_flat L))
    (h3 : sR false (vs_flat L) <+: P.map some ++ none :: sL false (vs_flat L)) :
    bitsVal P = ps_selTot s L := by
  induction L generalizing s z P with
  | nil =>
    have : z = true := by
      rw [vs_flat, vs_ok_nil] at h2
      simpa [v2Fin] using h2
    simp [hz this, ps_selTot]
  | cons p L ih =>
    have hp := hL p (by simp)
    rw [vs_flat] at h2 h3
    obtain ⟨-, i2, i5, z', i3, i4⟩ := vs_v2_row _ hp _ _ _ _ _ _ _ _ _ h2
    rw [vs_sR_row _ hp, vs_sL_row _ hp] at h3
    obtain ⟨hQ, h3'⟩ := vs_prefix_key _ _ _ _ h3
    have ih' := ih (fun p' hp' => hL p' (by simp [hp'])) _ z' (vs_r p.1)
      (fun h => (i3 h).2) i4 h3'
    rw [hQ, i2] at i5
    rw [ps_selTot, ← ih']
    cases s <;> simp at i5 ⊢ <;> omega

/-! #### Rows of six-bit cells -/

/-- The cells of a list of rows of six-bit cells, each with the four free
bits of its row end. -/
def ps_flat : List (List Cell6 × Bool × Bool × Bool × Bool) → List Cell6
  | [] => []
  | p :: L => p.1 ++ (false, false, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) :: ps_flat L

/-- The row of the first running sum. -/
def ps_row1 (p : List Cell6 × Bool × Bool × Bool × Bool) : List Cell × Bool × Bool :=
  (p.1.map pj1, p.2.1, p.2.2.1)

/-- The row of the second running sum. -/
def ps_row2 (p : List Cell6 × Bool × Bool × Bool × Bool) : List Cell × Bool × Bool :=
  (p.1.map pj2, p.2.2.2.1, p.2.2.2.2)

/-- No cell of the row is a row end. -/
def ps_ns (ρ : List Cell6) : Prop := ∀ c ∈ ρ, (c.1 || c.2.1) = true

theorem ps_flat_pj1 (L : List (List Cell6 × Bool × Bool × Bool × Bool)) :
    (ps_flat L).map pj1 = vs_flat (L.map ps_row1) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show (p.1 ++ (false, false, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) :: ps_flat L).map pj1 =
      p.1.map pj1 ++ (false, false, p.2.1, p.2.2.1) :: vs_flat (L.map ps_row1)
    rw [List.map_append, List.map_cons, ih]
    rfl

theorem ps_flat_pj2 (L : List (List Cell6 × Bool × Bool × Bool × Bool)) :
    (ps_flat L).map pj2 = vs_flat (L.map ps_row2) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show (p.1 ++ (false, false, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) :: ps_flat L).map pj2 =
      p.1.map pj2 ++ (false, false, p.2.2.2.1, p.2.2.2.2) :: vs_flat (L.map ps_row2)
    rw [List.map_append, List.map_cons, ih]
    rfl

theorem ps_ns_pj1 {ρ : List Cell6} (h : ps_ns ρ) : vs_ns (ρ.map pj1) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  exact h d hd

theorem ps_ns_pj2 {ρ : List Cell6} (h : ps_ns ρ) : vs_ns (ρ.map pj2) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  exact h d hd

theorem ps_real_pj (ρ : List Cell6) : vs_real (ρ.map pj2) = vs_real (ρ.map pj1) := by
  induction ρ with
  | nil => rfl
  | cons c ρ ih =>
    show (if c.1 then c.2.1 :: vs_real (ρ.map pj2) else vs_real (ρ.map pj2)) =
      if c.1 then c.2.1 :: vs_real (ρ.map pj1) else vs_real (ρ.map pj1)
    rw [ih]

theorem ps_num_pj (ρ : List Cell6) : vs_num (ρ.map pj2) = vs_num (ρ.map pj1) := by
  induction ρ with
  | nil => rfl
  | cons c ρ ih =>
    show (c.1 && c.2.1) :: vs_num (ρ.map pj2) = (c.1 && c.2.1) :: vs_num (ρ.map pj1)
    rw [ih]

theorem ps_flat_ne (L : List (List Cell6 × Bool × Bool × Bool × Bool)) (h : L ≠ []) :
    ps_flat L ≠ [] := by
  cases L with
  | nil => exact absurd rfl h
  | cons p L => simp [ps_flat]

theorem ps_parse (K : List Cell6) :
    ∃ L t, (∀ p ∈ L, ps_ns p.1) ∧ ps_ns t ∧ K = ps_flat L ++ t := by
  induction K with
  | nil => exact ⟨[], [], by simp, by simp [ps_ns], rfl⟩
  | cons c K ih =>
    obtain ⟨L, t, hL, ht, rfl⟩ := ih
    obtain ⟨a, b, q, r, q', r'⟩ := c
    by_cases hc : (a || b) = true
    · cases L with
      | nil =>
        refine ⟨[], (a, b, q, r, q', r') :: t, by simp, ?_, by simp [ps_flat]⟩
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hc
        · exact ht d hd
      | cons p L =>
        refine ⟨((a, b, q, r, q', r') :: p.1, p.2) :: L, t, ?_, ht, by simp [ps_flat]⟩
        intro p' hp'
        rcases List.mem_cons.1 hp' with rfl | hp'
        · intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact hc
          · exact hL p (by simp) d hd
        · exact hL p' (by simp [hp'])
    · have hab : a = false ∧ b = false := by simpa using hc
      obtain ⟨rfl, rfl⟩ := hab
      exact ⟨([], q, r, q', r') :: L, t, by
        intro p' hp'
        rcases List.mem_cons.1 hp' with rfl | hp'
        · simp [ps_ns]
        · exact hL p' hp', ht, by simp [ps_flat]⟩

/-- The rows of a certificate whose first projection passes the second
test. -/
theorem ps_rows (K : List Cell6) (σ : V2S) (h : vs_ok σ (K.map pj1)) :
    ∃ L, (∀ p ∈ L, ps_ns p.1) ∧ K = ps_flat L := by
  obtain ⟨L, t, hL, ht, rfl⟩ := ps_parse K
  by_cases hne : t = []
  · exact ⟨L, hL, by simp [hne]⟩
  · rw [List.map_append] at h
    exact absurd h (vs_ok_append_tail _ (t.map pj1) (ps_ns_pj1 ht) (by simpa using hne) σ)

theorem ps_aft_row (ρ : List Cell) (hρ : vs_ns ρ) (q r : Bool) (K : List Cell) :
    aft (ρ ++ (false, false, q, r) :: K) = K := by
  induction ρ with
  | nil => simp [aft]
  | cons c ρ ih =>
    obtain ⟨hc, hρ'⟩ := vs_ns_cons hρ
    have ih' := ih hρ'
    obtain ⟨a, b, q', r'⟩ := c
    cases a <;> cases b <;> simp_all [aft]

/-! #### The fourth test -/

/-- The fourth test finds no error on the cells `K`, from the state `s`. -/
def ps_cp (s : Bool) (K : List Cell6) : Prop :=
  (Universal.trRun cpδ (fun _ => []) s (K.map Sum.inr)).any id = false

theorem ps_cp_cons (s : Bool) (c : Cell6) (K : List Cell6) :
    ps_cp s (c :: K) ↔ s = false ∧ ps_cp (!c.1 && !c.2.1 && (c.2.2.1 == c.2.2.2.2.1)) K := by
  obtain ⟨a, b, q, r, q', r'⟩ := c
  show ((cpδ s (.inr (a, b, q, r, q', r'))).2 ++ _).any id = false ↔ _
  rw [List.any_append, Bool.or_eq_false_iff]
  cases s <;> simp [cpδ, ps_cp]

theorem ps_cp_row (ρ : List Cell6) (q r q' r' : Bool) (K : List Cell6) (s : Bool)
    (h : ps_cp s (ρ ++ (false, false, q, r, q', r') :: K)) : ps_cp (q == q') K := by
  induction ρ generalizing s with
  | nil =>
    rw [List.nil_append] at h
    simpa using ((ps_cp_cons _ _ _).1 h).2
  | cons c ρ ih =>
    rw [List.cons_append] at h
    exact ih _ ((ps_cp_cons _ _ _).1 h).2

theorem ps_cp_ne (s : Bool) (K : List Cell6) (h : ps_cp s K) (hne : K ≠ []) : s = false := by
  cases K with
  | nil => exact absurd rfl hne
  | cons c K => exact ((ps_cp_cons _ _ _).1 h).1

/-- The two selections of an accepted certificate are complementary: the two
running sums add up to the total. -/
theorem ps_sum (L : List (List Cell6 × Bool × Bool × Bool × Bool)) (σ s s' : Bool)
    (h : ps_cp σ (ps_flat L)) (hs : L ≠ [] → s' = !s) :
    ps_selTot s (L.map ps_row1) + ps_selTot s' (L.map ps_row2) =
      ((L.map ps_row1).map fun p => bitsVal (vs_real p.1)).sum := by
  induction L generalizing σ s s' with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨ρ, q, r, q', r'⟩ := p
    have hs' : s' = !s := hs (by simp)
    have h' : ps_cp (q == q') (ps_flat L) := ps_cp_row ρ q r q' r' (ps_flat L) σ h
    have ih' := ih (q == q') q q' h' (fun hne => by
      have := ps_cp_ne _ _ h' (ps_flat_ne L hne)
      revert this
      cases q <;> cases q' <;> simp)
    show ((if s then bitsVal (vs_real (ρ.map pj1)) else 0) + ps_selTot q (L.map ps_row1)) +
        ((if s' then bitsVal (vs_real (ρ.map pj2)) else 0) + ps_selTot q' (L.map ps_row2)) =
      bitsVal (vs_real (ρ.map pj1)) + ((L.map ps_row1).map fun p => bitsVal (vs_real p.1)).sum
    rw [← ih', hs', ps_real_pj]
    cases s <;> simp <;> omega

/-! #### Soundness -/

/-- Soundness of the tests: an accepted certificate gives a sub-list with
half the total. -/
theorem pOK_sound (T : List (Option Bool)) (K : List Cell6) (h : pOK T K) :
    HasPart ((ssGrp [] T).map bitsVal) := by
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h3⟩, ⟨h2', h3'⟩, h4⟩ := h
  obtain ⟨L, hL, rfl⟩ := ps_rows K v2Init h2
  cases L with
  | nil =>
    have h0 : ∀ u ∈ T, u ≠ none := h1'
    rw [vs_grp_rest T h0 []]
    exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons p L =>
    obtain ⟨ρ, q, r, q', r'⟩ := p
    have hρ : ps_ns ρ := hL (ρ, q, r, q', r') (by simp)
    have hL1 : ∀ p ∈ L.map ps_row1, vs_ns p.1 := by
      intro p hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact ps_ns_pj1 (hL p' (by simp [hp']))
    have hL2 : ∀ p ∈ L.map ps_row2, vs_ns p.1 := by
      intro p hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact ps_ns_pj2 (hL p' (by simp [hp']))
    have e1 : (ps_flat ((ρ, q, r, q', r') :: L)).map pj1 =
        ρ.map pj1 ++ (false, false, q, r) :: vs_flat (L.map ps_row1) := ps_flat_pj1 _
    have e2 : (ps_flat ((ρ, q, r, q', r') :: L)).map pj2 =
        ρ.map pj2 ++ (false, false, q', r') :: vs_flat (L.map ps_row2) := ps_flat_pj2 _
    rw [e1] at h1 h1' h2 h3
    rw [e2] at h2' h3'
    rw [ps_aft_row _ (ps_ns_pj1 hρ)] at h1 h1'
    obtain ⟨l, rfl⟩ := h1
    rw [List.drop_left] at h1'
    rw [vs_grp_flat _ hL1 l h1']
    -- the first running sum
    obtain ⟨-, -, z, i3, i4⟩ := vs_v2_row0 _ (ps_ns_pj1 hρ) _ _ _ _ _ _ _ _ _ h2
    rw [vs_sR_row0 _ (ps_ns_pj1 hρ), vs_sL_row0 _ (ps_ns_pj1 hρ)] at h3
    obtain ⟨ys, hys, hsum⟩ := vs_chain _ hL1 _ z (vs_num (ρ.map pj1)) (fun h => (i3 h).2) i4 h3
    have c1 := ps_chain _ hL1 _ z (vs_num (ρ.map pj1)) (fun h => (i3 h).2) i4 h3
    -- the second running sum
    obtain ⟨-, -, z', j3, j4⟩ := vs_v2_row0 _ (ps_ns_pj2 hρ) _ _ _ _ _ _ _ _ _ h2'
    rw [vs_sR_row0 _ (ps_ns_pj2 hρ), vs_sL_row0 _ (ps_ns_pj2 hρ)] at h3'
    have c2 := ps_chain _ hL2 _ z' (vs_num (ρ.map pj2)) (fun h => (j3 h).2) j4 h3'
    rw [ps_num_pj] at c2
    -- the selections are complementary
    have h4' : ps_cp (q == q') (ps_flat L) := ps_cp_row ρ q r q' r' (ps_flat L) false h4
    have hs := ps_sum L (q == q') q q' h4' (fun hne => by
      have := ps_cp_ne _ _ h4' (ps_flat_ne L hne)
      revert this
      cases q <;> cases q' <;> simp)
    have hmm : ((L.map ps_row1).map fun p => vs_real p.1).map bitsVal =
        (L.map ps_row1).map fun p => bitsVal (vs_real p.1) := List.map_map
    rw [hmm]
    exact ⟨ys, hys, by omega⟩

end Part

end

/-! ## Part 6. The honest certificate passes the tests -/

section

open Turing Computability

namespace Part

open CnfS Clq HSet SSum

/-! ### Completeness of the tests: the honest certificate -/

/-! #### Cells and bits -/

theorem cells6_cellBits6 (K : List Cell6) : cells6 (K.flatMap cellBits6) = K := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    obtain ⟨a, b, q, r, q', r'⟩ := c
    show cells6 (a :: b :: q :: r :: q' :: r' :: K.flatMap cellBits6) = _
    simp [cells6, ih]

theorem cellBits6_length (K : List Cell6) : (K.flatMap cellBits6).length = 6 * K.length := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [cellBits6, List.length_cons, List.length_nil]
    omega

/-! #### The two projections of the honest certificate -/

theorem pc_body_pj1 (W : ℕ) (x : List Bool) (q r q' r' : ℕ) :
    (certBody6 W x q r q' r').map pj1 = certBody W x q r := by
  unfold certBody6 certBody
  rw [List.map_map]
  rfl

theorem pc_body_pj2 (W : ℕ) (x : List Bool) (q r q' r' : ℕ) :
    (certBody6 W x q r q' r').map pj2 = certBody W x q' r' := by
  unfold certBody6 certBody
  rw [List.map_map]
  rfl

theorem pc_rows_pj1 (W : ℕ) (l : List (List Bool × Bool)) :
    (certRows6 W l).map pj1 = certRows W l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    show (certBody6 W p.1 ((if p.2 then bitsVal p.1 else 0) + selSum l) (selSum l)
        ((if !p.2 then bitsVal p.1 else 0) + selSum (flipSel l)) (selSum (flipSel l)) ++
      (false, false, nextSel l, false, nextSel (flipSel l), false) :: certRows6 W l).map pj1 =
      certBody W p.1 ((if p.2 then bitsVal p.1 else 0) + selSum l) (selSum l) ++
        (false, false, nextSel l, false) :: certRows W l
    rw [List.map_append, List.map_cons, pc_body_pj1, ih]
    rfl

theorem pc_rows_pj2 (W : ℕ) (l : List (List Bool × Bool)) :
    (certRows6 W l).map pj2 = certRows W (flipSel l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    show (certBody6 W p.1 ((if p.2 then bitsVal p.1 else 0) + selSum l) (selSum l)
        ((if !p.2 then bitsVal p.1 else 0) + selSum (flipSel l)) (selSum (flipSel l)) ++
      (false, false, nextSel l, false, nextSel (flipSel l), false) :: certRows6 W l).map pj2 =
      certBody W p.1 ((if !p.2 then bitsVal p.1 else 0) + selSum (flipSel l))
          (selSum (flipSel l)) ++
        (false, false, nextSel (flipSel l), false) :: certRows W (flipSel l)
    rw [List.map_append, List.map_cons, pc_body_pj2, ih]
    rfl

/-- The first projection of the honest certificate is the honest certificate
of `SubsetSum.lean` for the same selection. -/
theorem pc_cells_pj1 (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool)) :
    (certCells6 W r0 l).map pj1 = certCells W r0 l := by
  unfold certCells6 certCells
  rw [List.map_append, List.map_cons, pc_body_pj1, pc_rows_pj1]
  rfl

/-- The second projection of the honest certificate is the honest certificate
of `SubsetSum.lean` for the complementary selection. -/
theorem pc_cells_pj2 (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool)) :
    (certCells6 W r0 l).map pj2 = certCells W r0 (flipSel l) := by
  unfold certCells6 certCells
  rw [List.map_append, List.map_cons, pc_body_pj2, pc_rows_pj2]
  rfl

theorem pc_cells_length (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool)) :
    (certCells6 W r0 l).length = (l.length + 1) * (W + 1) := by
  rw [← List.length_map (f := pj1), pc_cells_pj1, vc_cells_length]

/-! #### The first test -/

theorem pc_aft_row (ρ : List Cell) (hρ : vs_ns ρ) (q r : Bool) (K : List Cell) :
    aft (ρ ++ (false, false, q, r) :: K) = K := by
  induction ρ with
  | nil => rfl
  | cons c ρ ih =>
    obtain ⟨hc, hρ'⟩ := vs_ns_cons hρ
    obtain ⟨a, b, q', r'⟩ := c
    have h : (!a && !b) = false := by
      cases a <;> cases b <;> simp_all
    show (if (!a && !b) = true then ρ ++ (false, false, q, r) :: K
      else aft (ρ ++ (false, false, q, r) :: K)) = K
    rw [h]
    exact ih hρ'

theorem pc_body_ns (W : ℕ) (x : List Bool) (q r : ℕ) : vs_ns (certBody W x q r) := by
  intro c hc
  simp only [certBody, List.mem_map, List.mem_range] at hc
  obtain ⟨k, -, rfl⟩ := hc
  by_cases h : k < x.length <;> simp [h]

/-- The cells after the first row of the honest certificate of
`SubsetSum.lean`. -/
theorem pc_aft_cells (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool)) :
    aft (certCells W r0 l) = certRows W l :=
  pc_aft_row _ (pc_body_ns W r0 0 0) _ _ _

theorem pc_drop_eq {α : Type} (S tl T : List α) (h : T = S ++ tl) : T.drop S.length = tl := by
  subst h
  exact List.drop_left

/-! #### The fourth test -/

theorem pc_body6_ns (W : ℕ) (x : List Bool) (q r q' r' : ℕ) :
    ∀ c ∈ certBody6 W x q r q' r', (c.1 || c.2.1) = true := by
  intro c hc
  simp only [certBody6, List.mem_map, List.mem_range] at hc
  obtain ⟨k, -, rfl⟩ := hc
  by_cases h : k < x.length <;> simp [h]

/-- Cells that do not end a row write nothing and leave the state `false`. -/
theorem pc_cp_ns (ρ : List Cell6) (hρ : ∀ c ∈ ρ, (c.1 || c.2.1) = true) (rest : List Cell6) :
    Universal.trRun cpδ (fun _ => []) false ((ρ ++ rest).map Sum.inr) =
      Universal.trRun cpδ (fun _ => []) false (rest.map Sum.inr) := by
  induction ρ with
  | nil => rfl
  | cons c ρ ih =>
    obtain ⟨a, b, q, r, q', r'⟩ := c
    have hc : (a || b) = true := hρ (a, b, q, r, q', r') (by simp)
    have h : (!a && !b && (q == q')) = false := by
      cases a <;> cases b <;> simp_all
    have e : Universal.trRun cpδ (fun _ => []) false
        (((a, b, q, r, q', r') :: ρ ++ rest).map Sum.inr) =
        Universal.trRun cpδ (fun _ => []) (!a && !b && (q == q')) ((ρ ++ rest).map Sum.inr) := rfl
    rw [e, h]
    exact ih fun d hd => hρ d (by simp [hd])

theorem pc_cp_sep (s q r q' r' : Bool) (K : List Cell6) :
    Universal.trRun cpδ (fun _ => []) s (((false, false, q, r, q', r') :: K).map Sum.inr) =
      (if s then [true] else []) ++
        Universal.trRun cpδ (fun _ => []) (q == q') (K.map Sum.inr) := rfl

theorem pc_nextSel_flip (l : List (List Bool × Bool)) (hl : l ≠ []) :
    (nextSel l == nextSel (flipSel l)) = false := by
  cases l with
  | nil => exact absurd rfl hl
  | cons p l =>
    show (p.2 == !p.2) = false
    cases p.2 <;> rfl

/-- The rows after the first pass the fourth test. -/
theorem pc_cp_rows (W : ℕ) : ∀ (l : List (List Bool × Bool)) (s : Bool), (l ≠ [] → s = false) →
    Universal.trRun cpδ (fun _ => []) s ((certRows6 W l).map Sum.inr) = [] := by
  intro l
  induction l with
  | nil =>
    intro s _
    rfl
  | cons p l ih =>
    intro s hs
    obtain rfl : s = false := hs (by simp)
    show Universal.trRun cpδ (fun _ => []) false
      ((certBody6 W p.1 ((if p.2 then bitsVal p.1 else 0) + selSum l) (selSum l)
        ((if !p.2 then bitsVal p.1 else 0) + selSum (flipSel l)) (selSum (flipSel l)) ++
      (false, false, nextSel l, false, nextSel (flipSel l), false) ::
        certRows6 W l).map Sum.inr) = []
    rw [pc_cp_ns _ (pc_body6_ns _ _ _ _ _ _), pc_cp_sep, ih _ (pc_nextSel_flip l)]
    rfl

/-- The honest certificate passes the fourth test. -/
theorem pc_cp_cells (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool)) :
    Universal.trRun cpδ (fun _ => []) false ((certCells6 W r0 l).map Sum.inr) = [] := by
  show Universal.trRun cpδ (fun _ => []) false
    ((certBody6 W r0 0 0 0 0 ++ (false, false, nextSel l, false, nextSel (flipSel l), false) ::
      certRows6 W l).map Sum.inr) = []
  rw [pc_cp_ns _ (pc_body6_ns _ _ _ _ _ _), pc_cp_sep, pc_cp_rows W l _ (pc_nextSel_flip l)]
  rfl

/-! #### The selection and the width -/

/-- The two selections share out the total. -/
theorem pc_selSum_flip (l : List (List Bool × Bool)) :
    selSum l + selSum (flipSel l) = ((l.map Prod.fst).map bitsVal).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, s⟩ := p
    have e3 : ((((x, s) :: l).map Prod.fst).map bitsVal).sum =
        bitsVal x + ((l.map Prod.fst).map bitsVal).sum := by
      rw [List.map_cons, List.map_cons, List.sum_cons]
    rw [e3, ← ih]
    cases s
    · show (0 + selSum l) + (bitsVal x + selSum (flipSel l)) =
        bitsVal x + (selSum l + selSum (flipSel l))
      omega
    · show (bitsVal x + selSum l) + (0 + selSum (flipSel l)) =
        bitsVal x + (selSum l + selSum (flipSel l))
      omega

theorem pc_pow_add (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + (b + 1)) := by
  have h1 : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ (a + (b + 1)) = 2 ^ (a + b) * 2 := by rw [← Nat.add_assoc, pow_succ]
  omega

/-- The total of the rows of a token list is below two to its length. -/
theorem pc_sum_lt : ∀ (T : List (Option Bool)) (cur : List Bool),
    ((ssGrp cur T).map bitsVal).sum < 2 ^ (cur.length + T.length) := by
  intro T
  induction T with
  | nil =>
    intro cur
    simp [ssGrp]
  | cons t T ih =>
    intro cur
    cases t with
    | none =>
      have h1 := ih []
      have h2 := vc_bitsVal_lt cur
      have h3 := pc_pow_add cur.length T.length
      simp only [List.length_nil, Nat.zero_add] at h1
      simp only [ssGrp, List.map_cons, List.sum_cons, List.length_cons]
      omega
    | some b =>
      have h1 := ih (cur ++ [b])
      have e : (cur ++ [b]).length + T.length = cur.length + (T.length + 1) := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [e] at h1
      simpa only [ssGrp, List.length_cons] using h1

/-! #### The tests -/

/-- The honest certificate passes the tests. -/
theorem pc_cells_ok (T : List (Option Bool)) (W : ℕ) (r0 : List Bool)
    (l : List (List Bool × Bool)) (hT : ssGrp [] T = l.map Prod.fst)
    (h0 : r0.length ≤ W) (hl : ∀ p ∈ l, p.1.length ≤ W) (hs : bitsVal r0 = selSum l)
    (hs' : bitsVal r0 = selSum (flipSel l)) :
    pOK T (certCells6 W r0 l) := by
  obtain ⟨tl, ht1, ht2⟩ := vc_toks T []
  simp only [List.map_nil, List.nil_append] at ht2
  have hl' : ∀ p ∈ flipSel l, p.1.length ≤ W := by
    intro p hp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    exact hl p0 hp0
  have hst : st1 (aft ((certCells6 W r0 l).map pj1)) = vc_spell (ssGrp [] T) := by
    rw [pc_cells_pj1, pc_aft_cells, vc_st1_rows W l hl, hT]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hst]
    exact ⟨tl, ht2.symm⟩
  · rw [hst, pc_drop_eq _ tl T ht2]
    exact ht1
  · rw [pc_cells_pj1, vc_v2_cells W r0 l h0 hl hs]
    rfl
  · rw [pc_cells_pj1]
    exact vc_v3_cells W r0 l hs
  · rw [pc_cells_pj2, vc_v2_cells W r0 (flipSel l) h0 hl' hs']
    rfl
  · rw [pc_cells_pj2]
    exact vc_v3_cells W r0 (flipSel l) hs'
  · rw [pc_cp_cells]
    rfl

/-- Completeness of the tests: a yes-instance has a certificate of at most
quadratic length that passes them. -/
theorem pOK_complete (T : List (Option Bool)) (h : HasPart ((ssGrp [] T).map bitsVal)) :
    ∃ K : List Cell6, K.length ≤ (T.length + 1) * (T.length + 1) ∧ pOK T K := by
  obtain ⟨ys, hy1, hy2⟩ := h
  obtain ⟨l, hl1, hl2⟩ := vc_sel (ssGrp [] T) ys hy1
  have hfl := pc_selSum_flip l
  rw [hl1, hl2] at hfl
  have hl3 : selSum (flipSel l) = ys.sum := by omega
  have hlen := vc_grp_len T []
  have hcount := vc_grp_count T []
  have hll : l.length = (ssGrp [] T).length := by rw [← hl1, List.length_map]
  have hlt : ys.sum < 2 ^ T.length := by
    have h1 := pc_sum_lt T []
    have h2 := uf_sublist_sum_le hy1
    simp only [List.length_nil, Nat.zero_add] at h1
    omega
  have h0 : (Nat.bits ys.sum).length ≤ T.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.2 hlt
  have hl : ∀ p ∈ l, p.1.length ≤ T.length := by
    intro p hp
    have hp' : p.1 ∈ ssGrp [] T := by
      rw [← hl1]
      exact List.mem_map_of_mem hp
    simpa using hlen p.1 hp'
  refine ⟨certCells6 T.length (Nat.bits ys.sum) l, ?_, ?_⟩
  · rw [pc_cells_length, hll]
    exact Nat.mul_le_mul (by omega) le_rfl
  · exact pc_cells_ok T T.length (Nat.bits ys.sum) l hl1.symm h0 hl
      (by rw [bitsVal_bits, hl2]) (by rw [bitsVal_bits, hl3])

/-! #### Sanity -/

example : (certCells6 2 [true, true] [([true], true), ([false, true], true),
    ([true, true], false)]).map pj2 =
    certCells 2 [true, true] [([true], false), ([false, true], false), ([true, true], true)] := by
  decide +kernel

example : Universal.trRun cpδ (fun _ => []) false
    ((certCells6 2 [true, true] [([true], true), ([false, true], true),
      ([true, true], false)]).map Sum.inr) = [] := by decide +kernel

end Part

end

/-! ## Part 7. The writer, the counter machine and the specification of the reduction -/

section

open Turing Computability

namespace Part

open CnfS Clq HSet SSum

/-! ### The writer of the reduction -/

/-- The run of the writer `pwδ`. -/
abbrev prW (s : WS) (z : List rmA) : List AbsI := Universal.trRun pwδ (fun _ => []) s z

theorem pr_none (s : WS) : pwδ s none = (s, []) := by
  obtain ⟨m, a, mt, w⟩ := s
  cases m <;> rfl

theorem pr_filter (z : List rmA) (s : WS) : prW s z = prW s ((z.filterMap id).map some) := by
  induction z generalizing s with
  | nil => rfl
  | cons a z ih =>
    cases a with
    | none =>
      show (pwδ s none).2 ++ prW (pwδ s none).1 z = _
      rw [pr_none]
      exact ih s
    | some a =>
      show (pwδ s (some a)).2 ++ prW (pwδ s (some a)).1 z =
        (pwδ s (some a)).2 ++ prW (pwδ s (some a)).1 ((z.filterMap id).map some)
      rw [ih]

/-! #### The two writers agree before the last copy -/

/-- The two modes in which the writer `pwδ` differs from `SSum.wδ`. -/
def pr_bad : WM → Bool
  | .tgtB => true
  | .tgtC => true
  | _ => false

/-- The tag of the end of the long run with the class `1`. -/
def pr_tg : Option (RT × Fin 4) → Bool
  | some (.lam, r) => decide (r.val = 1)
  | _ => false

/-- The letter that ends the long run with the class `1`: the only letter on
which `SSum.wδ` enters one of the two modes. -/
def pr_lam1 : rmA → Bool
  | some (.e g) => pr_tg g
  | _ => false

theorem pr_agree (s : WS) (a : rmA) (h : pr_bad s.1 = false) : pwδ s a = wδ s a := by
  obtain ⟨m, a', mt, w⟩ := s
  cases m
  case tgtB => exact absurd h (by simp [pr_bad])
  case tgtC => exact absurd h (by simp [pr_bad])
  all_goals rfl

theorem pr_stay (s : WS) (a : rmA) (h : pr_bad s.1 = false) (ha : pr_lam1 a = false) :
    pr_bad (wδ s a).1.1 = false := by
  obtain ⟨m, a', mt, w⟩ := s
  rcases a with _ | (_ | (_ | ⟨g, r⟩))
  · cases m <;> first | rfl | exact h
  · cases m <;> first | rfl | exact h
  · cases m <;> first | rfl | exact h
  · cases g <;> cases m <;> fin_cases r <;> first | rfl | exact h | exact ha

/-- On a word without the letter `pr_lam1`, from a mode other than the two
last ones, the writer `pwδ` writes what `SSum.wδ` writes. -/
theorem pr_transfer (rest : List rmA) : ∀ (x : List rmA) (s : WS), pr_bad s.1 = false →
    (∀ a ∈ x, pr_lam1 a = false) → ∃ s' : WS, prW s (x ++ rest) = rmW s x ++ prW s' rest := by
  intro x
  induction x with
  | nil =>
    intro s _ _
    exact ⟨s, rfl⟩
  | cons a x ih =>
    intro s hs hx
    obtain ⟨s', e⟩ := ih (wδ s a).1 (pr_stay s a hs (hx a (by simp)))
      (fun b hb => hx b (by simp [hb]))
    refine ⟨s', ?_⟩
    show (pwδ s a).2 ++ prW (pwδ s a).1 (x ++ rest) =
      ((wδ s a).2 ++ rmW (wδ s a).1 x) ++ prW s' rest
    rw [pr_agree s a hs, e, List.append_assoc]

theorem pr_wd_ok (Rs : List (Option (RT × Fin 4) × ℕ)) (h : ∀ r ∈ Rs, pr_tg r.1 = false) :
    ∀ a ∈ (wd Rs).map some, pr_lam1 a = false := by
  intro a ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  unfold wd at hl
  obtain ⟨r, hr, hl'⟩ := List.mem_flatMap.1 hl
  rcases List.mem_append.1 hl' with h1 | h1
  · obtain rfl := (List.mem_replicate.1 h1).2
    rfl
  · obtain rfl := List.mem_singleton.1 h1
    exact h r hr

theorem pr_cp_ok (L : ℕ) (T : List Tok) (J : List ℕ) (i : ℕ) (hi : i ≠ 2 * L + 2) :
    ∀ r ∈ rmCp L T J i, pr_tg r.1 = false := by
  intro r hr
  unfold rmCp at hr
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hr
  rcases hr with rfl | rfl | rfl | ⟨t, -, rfl⟩ | ⟨n, -, rfl⟩
  · rfl
  · show decide ((cls (i + 1 - (2 * L + 2))).val = 1) = false
    rw [decide_eq_false_iff_not, DSet.dw_cls]
    exact fun e => hi e.symm
  · rfl
  · cases t <;> rfl
  · rfl

theorem pr_pre_ok (L : ℕ) (T : List Tok) (J : List ℕ) :
    ∀ a ∈ (wd ((List.range (2 * L + 2)).flatMap (rmCp L T J))).map some, pr_lam1 a = false := by
  refine pr_wd_ok _ fun r hr => ?_
  obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr
  have := List.mem_range.1 hi
  exact pr_cp_ok L T J i (by omega) r hr'

theorem pr_range2 {α : Type} (f : ℕ → List α) (n : ℕ) :
    (List.range (n + 2)).flatMap f =
      f 0 ++ (f 1 ++ (List.range n).flatMap fun k => f (k + 2)) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.range_succ_eq_map,
    List.flatMap_cons, List.flatMap_map]

/-- The instructions written by `SSum.wδ` on the copies before the last one. -/
theorem pr_prefix (L : ℕ) (T : List Tok) (J : List ℕ) :
    rmW (.cnt, 0, 0, 0) ((wd ((List.range (2 * L + 2)).flatMap (rmCp L T J))).map some) =
      ((grp [] T).flatMap fun _ => rmB .cnt) ++ (((grp [] T).flatMap fun _ => rmB .slk) ++
        ((List.range (2 * L)).flatMap fun k =>
          wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ (grp [] T).map (cdig k))))) := by
  obtain ⟨s', e⟩ := rm_lits L T J [] (List.range (2 * L)) (fun k hk => by
      have := List.mem_range.1 hk
      omega) (.slk, 0, 0, 0)
  rw [pr_range2, ← List.append_nil (List.map some _), wr_wd_append, wr_wd_append, rm_copy0,
    rm_copy1, e]
  show _ ++ (_ ++ (_ ++ [])) = _
  rw [List.append_nil]

/-! #### The last copy -/

theorem pr_z (s : WS) (r : Fin 4) (rest : List rmA) :
    prW s (some (Lt.e (some (RT.z, r))) :: rest) =
      prW (if r.val = 1 then .cnt else if r.val = 2 then .slk else .two, 0, 0, 0) rest := by
  obtain ⟨m, a, mt, w⟩ := s
  cases m <;> rfl

theorem pr_units_two (a mt : Fin 4) (w : Fin 5) (x : ℕ) (rest : List rmA) :
    prW (.two, a, mt, w) (List.replicate x (some Lt.u) ++ rest) = prW (.two, a, mt, w) rest := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

theorem pr_two_lam (a mt : Fin 4) (w : Fin 5) (rest : List rmA) :
    prW (.two, a, mt, w) (some (Lt.e (some (RT.lam, 1))) :: rest) =
      wSep ++ prW (.tgtB, 0, 0, 0) rest := rfl

theorem pr_units_tgtB (a mt : Fin 4) (w : Fin 5) (x : ℕ) (rest : List rmA) :
    prW (.tgtB, a, mt, w) (List.replicate x (some Lt.u) ++ rest) =
      prW (.tgtB, a, mt, w) rest := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

theorem pr_enone (a mt : Fin 4) (w : Fin 5) (rest : List rmA) :
    prW (.tgtB, a, mt, w) (some (Lt.e none) :: rest) = prW (.tgtC, 0, 0, 0) rest := rfl

theorem pr_units_tgtC (a mt : Fin 4) (w : Fin 5) (x : ℕ) (rest : List rmA) :
    prW (.tgtC, a, mt, w) (List.replicate x (some Lt.u) ++ rest) =
      prW (.tgtC, a, mt, w) rest := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

theorem pr_ejunk (a mt : Fin 4) (w : Fin 5) (r : Fin 4) (rest : List rmA) :
    prW (.tgtC, a, mt, w) (some (Lt.e (some (RT.junk, r))) :: rest) =
      prW (.tgtC, a, mt, w) rest := rfl

theorem pr_junk (a mt : Fin 4) (w : Fin 5) (i : ℕ) (rest : List rmA) : ∀ J : List ℕ,
    prW (.tgtC, a, mt, w) ((wd (J.map (rmJr i))).map some ++ rest) =
      prW (.tgtC, a, mt, w) rest := by
  intro J
  induction J with
  | nil => rfl
  | cons n J ih =>
    rw [List.map_cons]
    unfold rmJr
    rw [wr_wd_cons, pr_units_tgtC, pr_ejunk]
    exact ih

/-- In the last copy the writer counts the width of every clause and writes
its digit `ndig`. -/
theorem pr_tgtC_toks (i : ℕ) (rest : List rmA) : ∀ (T : List Tok) (cur : Clause)
    (a mt : Fin 4) (w : Fin 5), w.val = min cur.length 4 →
    ∃ s' : WS, s'.1 = .tgtC ∧
      prW (.tgtC, a, mt, w) ((wd (T.map (rmTr i))).map some ++ rest) =
        rmDs ((grp cur T).map ndig) ++ prW s' rest := by
  intro T
  induction T with
  | nil =>
    intro cur a mt w _
    exact ⟨_, rfl, rfl⟩
  | cons t T ih =>
    intro cur a mt w hw
    cases t with
    | none =>
      obtain ⟨s', hs', e⟩ := ih [] a 0 0 rfl
      refine ⟨s', hs', ?_⟩
      rw [List.map_cons]
      show prW _ ((wd ((some (RT.cl, cls (i + 1 - 0)), 0) :: _)).map some ++ rest) =
        rmDs (List.map ndig (cur :: grp [] T)) ++ _
      rw [wr_wd_cons, List.replicate_zero, List.nil_append]
      show wLit (rdig (if w.val ≤ 3 then 5 - w.val else 5)) ++ prW (.tgtC, a, 0, 0) _ = _
      rw [e, List.map_cons, rm_Ds_cons, List.append_assoc]
      have hd : (if w.val ≤ 3 then 5 - w.val else 5) = ndig cur := by
        unfold ndig
        by_cases h : cur.length ≤ 3
        · rw [ite_eq_left h, ite_eq_left (by omega)]
          omega
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [hd]
    | some l =>
      obtain ⟨s', hs', e⟩ := ih (cur ++ [l]) a mt (finInc w)
        (by
          rw [rm_finInc_val, List.length_append, List.length_singleton]
          omega)
      refine ⟨s', hs', ?_⟩
      rw [List.map_cons]
      show prW _ ((wd ((some (RT.lit, cls (i + 1 - (litEl l + 2))), litEl l + 2) ::
        _)).map some ++ rest) = rmDs (List.map ndig (grp (cur ++ [l]) T)) ++ _
      rw [wr_wd_cons, pr_units_tgtC]
      exact e

theorem pr_cls1 (L : ℕ) : cls (2 * L + 2 + 1 - (2 * L + 2)) = 1 :=
  Fin.ext ((DSet.dw_cls (2 * L + 2) (2 * L + 2)).2 rfl)

/-- The instructions written in the last copy, from any state. -/
theorem pr_copy_last (L : ℕ) (T : List Tok) (J : List ℕ) (s : WS) (rest : List rmA) :
    ∃ s' : WS, prW s ((wd (rmCp L T J (2 * L + 2))).map some ++ rest) =
      (wSep ++ rmDs ((grp [] T).map ndig)) ++ prW s' rest := by
  obtain ⟨⟨m, a, mt, w⟩, hs', e⟩ := pr_tgtC_toks (2 * L + 2)
    ((wd (J.map (rmJr (2 * L + 2)))).map some ++ rest) T [] 0 0 0 rfl
  obtain rfl : m = .tgtC := hs'
  refine ⟨(.tgtC, a, mt, w), ?_⟩
  unfold rmCp
  rw [wr_wd_cons, List.replicate_zero, List.nil_append, wr_wd_cons, wr_wd_cons, wr_wd_append,
    pr_z, ite_eq_right (by rw [rm_cls3]; decide), ite_eq_right (by rw [rm_cls3]; decide),
    pr_units_two, pr_cls1, pr_two_lam, pr_units_tgtB, pr_enone, e, pr_junk, List.append_assoc]

/-- The instructions written by the writer on the word of all copies. -/
theorem pr_writer (L : ℕ) (T : List Tok) (J : List ℕ) :
    prW (.cnt, 0, 0, 0) ((wd ((List.range (2 * L + 3)).flatMap (rmCp L T J))).map some) =
      ((grp [] T).flatMap fun _ => rmB .cnt) ++ (((grp [] T).flatMap fun _ => rmB .slk) ++
        (((List.range (2 * L)).flatMap fun k =>
          wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ (grp [] T).map (cdig k)))) ++
          (wSep ++ rmDs ((grp [] T).map ndig)))) := by
  obtain ⟨s1, e1⟩ := pr_transfer ((wd (rmCp L T J (2 * L + 2))).map some ++ [])
    ((wd ((List.range (2 * L + 2)).flatMap (rmCp L T J))).map some) (.cnt, 0, 0, 0) rfl
    (pr_pre_ok L T J)
  obtain ⟨s2, e2⟩ := pr_copy_last L T J s1 []
  show prW _ ((wd ((List.range (2 * L + 2 + 1)).flatMap (rmCp L T J))).map some) = _
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
    ← List.append_nil (List.map some _), wr_wd_append, e1, pr_prefix, e2]
  show (_ ++ (_ ++ _)) ++ ((_ ++ _) ++ []) = _
  simp only [List.append_assoc, List.append_nil]

/-! ### The counter machine, the reversal and the specification -/

/-- The bits written by the counter machine, before the final reversal. -/
theorem pr_abs_all (L : ℕ) (C : Cnf) :
    absF ((C.flatMap fun _ => rmB .cnt) ++ ((C.flatMap fun _ => rmB .slk) ++
        (((List.range (2 * L)).flatMap fun k =>
          wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ C.map (cdig k)))) ++
          (wSep ++ rmDs (C.map ndig))))) 0 0 =
      rmSlk C.length ++ (((List.range (2 * L)).flatMap fun k =>
        (encNum ((C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])).flatMap
          dig3)).reverse) ++
        (encNum ((C.reverse.map ndig).flatMap dig3)).reverse) := by
  have e : (((List.range (2 * L)).flatMap fun k =>
      wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ C.map (cdig k)))) ++
      (wSep ++ rmDs (C.map ndig))) =
      wLit (((List.range (2 * L)).flatMap fun k =>
        (encNum ((C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])).flatMap
          dig3)).reverse) ++
        (encNum ((C.reverse.map ndig).flatMap dig3)).reverse) := by
    have e1 : ∀ k, wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ C.map (cdig k))) =
        wLit (encNum ((C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])).flatMap
          dig3)).reverse := fun k => rm_num _ _ (by simp)
    have e2 : wSep ++ rmDs (C.map ndig) =
        wLit (encNum ((C.reverse.map ndig).flatMap dig3)).reverse :=
      rm_num _ _ (by simp)
    simp only [e1, e2]
    simp [wLit, List.map_flatMap]
  rw [e, rm_abs_ticks, Nat.zero_add, rm_abs_slk, rm_abs_lit']

theorem pr_final (L : ℕ) (C : Cnf) :
    (rmSlk C.length ++ (((List.range (2 * L)).flatMap fun k =>
        (encNum ((C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])).flatMap
          dig3)).reverse) ++
        (encNum ((C.reverse.map ndig).flatMap dig3)).reverse)).reverse
      = encRows (ptRows L C) := by
  rw [List.reverse_append, List.reverse_append, List.reverse_reverse, rm_slk_rev,
    List.reverse_flatMap]
  simp [-List.map_reverse, encRows, ptRows, ptDigs, redDigs, List.flatMap_map,
    List.flatMap_append, List.flatMap_assoc, Function.comp_def]

/-- The reduction machine writes the code of the instance `ptRows`, for every
bitstring. -/
theorem ptRed_spec (w : List Bool) :
    ptRed w = encRows (ptRows (w.length + 1) (decodeCnf w)) := by
  unfold ptRed
  show (absF (prW (.cnt, 0, 0, 0) (roundF tkR selR (rmRd .init (ssPad w)))) 0 0).reverse = _
  rw [pr_filter, rm_round, pr_writer]
  show (absF _ 0 0).reverse = encRows (ptRows (w.length + 1) (grp [] (toks .tok w)))
  rw [pr_abs_all, pr_final]

/-- The reduction machine is computable in polynomial time. -/
theorem ptRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits ptRed) := by
  obtain ⟨h0⟩ := Universal.padPoly Bool (Polynomial.X + 1)
  have h1 := Universal.transducerComputable (id : List (Option Bool) → List (Option Bool))
    rdδ rdFin .init
  obtain ⟨h2⟩ := round_computable tkR selR
  have h3 := Universal.transducerComputable (id : List rmA → List rmA) pwδ (fun _ => [])
    (.cnt, 0, 0, 0)
  obtain ⟨h4⟩ := absComputable
  obtain ⟨h5⟩ := CSat.revComputable Bool
  have h := compComputableInPolyTime (compComputableInPolyTime (compComputableInPolyTime
    (compComputableInPolyTime (compComputableInPolyTime h0 h1) h2) h3) h4) h5
  refine CSat.computable_congr h fun w => ?_
  simp [ptRed, ssPad]

end Part

end

/-! ## Part 8. The assembly -/

section

open Turing Computability

namespace Part

open CnfS Clq HSet SSum

/-! ### The verifier -/

/-- The verifier is correct, with certificates of length at most
`6 (|x| + 1) ^ 2`. -/
theorem ptV_correct (x : List Bool) :
    x ∈ Partition ↔
      ∃ c : List Bool, c.length ≤ 6 * ((x.length + 1) * (x.length + 1)) ∧ ptV (x, c) = true := by
  constructor
  · intro h
    obtain ⟨K, hK, hv⟩ := pOK_complete (ssToks false x) h
    refine ⟨K.flatMap cellBits6, ?_, ?_⟩
    · have h1 := ssToks_length_le false x
      have h2 : (ssToks false x).length + 1 ≤ x.length + 1 := Nat.succ_le_succ h1
      rw [cellBits6_length]
      exact Nat.mul_le_mul_left 6 (hK.trans (Nat.mul_le_mul h2 h2))
    · rw [ptV_iff, cells6_cellBits6]
      exact hv
  · rintro ⟨c, -, hc⟩
    exact pOK_sound _ _ ((ptV_iff x c).1 hc)

/-! ### The reduction from 3-SAT -/

/-- The output of the reduction decodes to the values of the rows of the
instance of the formula. -/
theorem ptRed_decode (w : List Bool) :
    decodeP (ptRed w) = (ptRows (w.length + 1) (decodeCnf w)).map bitsVal := by
  unfold decodeP
  rw [ptRed_spec, ssRows_encRows]

/-- The number of rows of the instance: the balancing number, two numbers for
every variable below `L` and two slack numbers for every clause. -/
theorem ptRows_length (L : ℕ) (C : Cnf) : (ptRows L C).length = 1 + (2 * L + 2 * C.length) := by
  have h : ∀ n : ℕ, ((List.range n).flatMap fun p =>
      [List.replicate p 0 ++ [2], List.replicate p 0 ++ [1]]).length = 2 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
      show 2 * n + 2 = 2 * (n + 1)
      omega
  simp only [ptRows, ptDigs, redDigs, List.tail_cons, List.length_map, List.length_cons,
    List.length_append, List.length_reverse, List.length_range, h]
  omega

/-- The reduction is correct on every bitstring. -/
theorem ptRed_mem (w : List Bool) : w ∈ ThreeSat ↔ ptRed w ∈ Partition := by
  have hv : ∀ c ∈ decodeCnf w, ∀ l ∈ c, l.2 < w.length + 1 := fun c hc l hl =>
    Nat.lt_succ_of_lt (decode_var_lt w c hc l hl)
  rw [mem_partition_iff, ptRed_decode]
  exact (ptRed_correct (w.length + 1) (decodeCnf w) hv).symm

end Part

/-! ### The theorems -/

/-- 3-SAT reduces to Partition; the reduction is `Part.ptRed`. -/
theorem threeSat_reducible_partition : PolyTimeReducible ThreeSat Partition :=
  ⟨Part.ptRed, Part.ptRed_computable, Part.ptRed_mem⟩

/-- Partition, with numbers in binary, is in NP. -/
theorem inNP_partition : InNP Partition :=
  ⟨Part.ptV, Polynomial.C 6 * ((Polynomial.X + 1) * (Polynomial.X + 1)), Part.ptV_computable,
    fun x => by
      have e : (Polynomial.C 6 * ((Polynomial.X + 1) * (Polynomial.X + 1)) :
          Polynomial ℕ).eval x.length = 6 * ((x.length + 1) * (x.length + 1)) := by simp
      rw [e]
      exact Part.ptV_correct x⟩

theorem npHard_partition : NPHard Partition :=
  npHard_of_reducible npHard_threeSat threeSat_reducible_partition

/-- Partition, with numbers in binary, is NP-complete. -/
theorem partition_npComplete : NPComplete Partition :=
  ⟨inNP_partition, npHard_partition⟩

theorem pEqNP_iff_inP_partition : PEqNP ↔ InP Partition :=
  pEqNP_iff_npComplete_inP partition_npComplete

/-- A corollary of NP-hardness and membership in NP. Its reduction passes
through the generic chain and is not an explicit map on instances. -/
theorem subsetSum_reducible_partition : PolyTimeReducible SubsetSum Partition :=
  npHard_partition SubsetSum inNP_subsetSum

/-- A corollary of NP-hardness and membership in NP. Its reduction passes
through the generic chain and is not an explicit map on instances. -/
theorem partition_reducible_subsetSum : PolyTimeReducible Partition SubsetSum :=
  npHard_subsetSum Partition inNP_partition

end

/-! ## Part 9. The strict format -/

section

open Turing Computability

namespace Part

open CnfS Clq HSet SSum

/-! ### Canonical codes -/

/-- The canonical code of the empty list is the empty string. -/
theorem encodeP_nil : encodeP [] = [] := rfl

/-- The canonical code of a non-empty list is the canonical Subset Sum code
with the first number as the target. -/
theorem encodeP_cons (t : ℕ) (xs : List ℕ) : encodeP (t :: xs) = encodeSS xs t := rfl

theorem encodeP_mem_partitionCanon (xs : List ℕ) : encodeP xs ∈ PartitionCanon := ⟨xs, rfl⟩

/-- The canonical codes of lists of numbers are the empty string and the
canonical codes of Subset Sum instances. -/
theorem mem_partitionCanon_iff (w : List Bool) :
    w ∈ PartitionCanon ↔ w = [] ∨ w ∈ SubsetSumCanon := by
  constructor
  · rintro ⟨xs, rfl⟩
    cases xs with
    | nil => exact Or.inl rfl
    | cons t xs => exact Or.inr ⟨xs, t, rfl⟩
  · rintro (rfl | ⟨xs, t, rfl⟩)
    · exact ⟨[], rfl⟩
    · exact ⟨t :: xs, rfl⟩

/-- Syntactic characterisation: a string is a canonical code exactly when it
is the code of a list of rows none of which ends with a zero bit. The list
may be empty. -/
theorem mem_partitionCanon_iff_rows (w : List Bool) :
    w ∈ PartitionCanon ↔ ∃ R : List (List Bool), w = encRows R ∧ ∀ r ∈ R, SSt.CanonRow r := by
  rw [mem_partitionCanon_iff, SSt.mem_subsetSumCanon_iff_rows]
  constructor
  · rintro (rfl | ⟨R, rfl, -, hR⟩)
    · exact ⟨[], rfl, fun r hr => absurd hr List.not_mem_nil⟩
    · exact ⟨R, rfl, hR⟩
  · rintro ⟨R, rfl, hR⟩
    by_cases hne : R = []
    · left
      rw [hne]
      rfl
    · right
      exact ⟨R, rfl, hne, hR⟩

/-- A string is a canonical code exactly when it is the canonical code of its
own decoded list. -/
theorem mem_partitionCanon_iff_decode (w : List Bool) :
    w ∈ PartitionCanon ↔ w = encodeP (decodeP w) := by
  constructor
  · rintro ⟨xs, rfl⟩
    rw [decodeP_encodeP]
  · intro h
    exact ⟨_, h⟩

/-- The decision function for canonical codes: the automaton of
`SubsetSumStrict.lean` accepts, or the string is empty. -/
def canonDecP (w : List Bool) : Bool :=
  (fun u v : Bool => u || !v) (SSt.canonDec w) ((encodeBits w).any fun _ => true)

theorem canonDecP_iff (w : List Bool) : w ∈ PartitionCanon ↔ canonDecP w = true := by
  rw [mem_partitionCanon_iff, SSt.canonDec_iff]
  cases w with
  | nil => simp [canonDecP, encodeBits]
  | cons a w => simp [canonDecP, encodeBits]

theorem canonDecP_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool canonDecP) := by
  obtain ⟨h1⟩ := SSt.canonDec_computable
  exact ⟨bothComputableInPolyTime (fun u v : Bool => u || !v) h1
    (anyComputableInPolyTime encodeBits fun _ => true)⟩

/-! ### The normaliser of `SubsetSumStrict.lean` on lists of numbers -/

theorem px_normRows (R : List (List Bool)) :
    SSt.normRows R = (if R = [] then [0] else R.map bitsVal).map Nat.bits := by
  unfold SSt.normRows
  by_cases h : R = []
  · rw [ite_eq_left h, ite_eq_left h]
    simp
  · rw [ite_eq_right h, ite_eq_right h, SSt.map_bits_bitsVal]

/-- The normaliser writes the canonical code of the decoded list, for every
bitstring; a string without a complete number is sent to the code of the
list `[0]`. -/
theorem normF_eq_encodeP (w : List Bool) :
    SSt.normF w = encodeP (if ssRows w = [] then [0] else decodeP w) := by
  rw [SSt.normF_rows, px_normRows]
  rfl

/-- Every value of the normaliser is a canonical code. -/
theorem normF_mem_partitionCanon (w : List Bool) : SSt.normF w ∈ PartitionCanon :=
  ⟨_, normF_eq_encodeP w⟩

theorem decodeP_normF (w : List Bool) :
    decodeP (SSt.normF w) = if ssRows w = [] then [0] else decodeP w := by
  rw [normF_eq_encodeP, decodeP_encodeP]

/-- A string without a complete number is sent to `false, false`, the
canonical code of the list `[0]`. -/
theorem normF_of_rows_nil {w : List Bool} (h : ssRows w = []) :
    SSt.normF w = encodeP [0] ∧ encodeP [0] = [false, false] := by
  rw [normF_eq_encodeP, ite_eq_left h]
  exact ⟨rfl, by simp [encodeP, encRows, encNum]⟩

/-- A canonical code of a non-empty list is a fixed point of the
normaliser. -/
theorem normF_encodeP (xs : List ℕ) (h : xs ≠ []) : SSt.normF (encodeP xs) = encodeP xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons t xs => exact SSt.normF_encodeSS xs t

/-- The normaliser preserves membership: the empty list and the list `[0]`
are both yes-instances. -/
theorem normF_mem_partition (w : List Bool) : w ∈ Partition ↔ SSt.normF w ∈ Partition := by
  rw [mem_partition_iff, mem_partition_iff, decodeP_normF]
  by_cases h : ssRows w = []
  · rw [ite_eq_left h]
    have e : decodeP w = [] := by
      unfold decodeP
      rw [h]
      rfl
    rw [e]
    exact ⟨fun _ => hasPart_zero, fun _ => hasPart_nil⟩
  · rw [ite_eq_right h]

/-! ### The strict language -/

/-- A string is in the strict language exactly when it is the canonical code
of a yes-instance. -/
theorem mem_partitionStrict (w : List Bool) :
    w ∈ PartitionStrict ↔ ∃ xs : List ℕ, w = encodeP xs ∧ HasPart xs := by
  unfold PartitionStrict
  rw [mem_inf_iff]
  constructor
  · rintro ⟨⟨xs, rfl⟩, h⟩
    exact ⟨xs, rfl, (encodeP_mem_partition xs).mp h⟩
  · rintro ⟨xs, rfl, h⟩
    exact ⟨⟨xs, rfl⟩, (encodeP_mem_partition xs).mpr h⟩

/-- Membership of a canonical code in the strict language. -/
theorem encodeP_mem_partitionStrict (xs : List ℕ) :
    encodeP xs ∈ PartitionStrict ↔ HasPart xs := by
  unfold PartitionStrict
  rw [mem_inf_iff, encodeP_mem_partition]
  exact ⟨fun h => h.2, fun h => ⟨⟨xs, rfl⟩, h⟩⟩

/-- The strict language is a part of the lenient one. -/
theorem partitionStrict_le : PartitionStrict ≤ Partition := fun w h =>
  ((mem_inf_iff _ _ w).mp h).2

/-- The normaliser is a reduction of the lenient language to the strict one,
correct on every bitstring. -/
theorem normF_mem_partitionStrict (w : List Bool) :
    w ∈ Partition ↔ SSt.normF w ∈ PartitionStrict := by
  unfold PartitionStrict
  rw [mem_inf_iff, ← normF_mem_partition]
  exact ⟨fun h => ⟨normF_mem_partitionCanon w, h⟩, fun h => h.2⟩

/-! ### The composition with the reduction from 3-SAT -/

theorem px_ptRed_rows_ne (w : List Bool) : ssRows (ptRed w) ≠ [] := by
  rw [ptRed_spec, ssRows_encRows]
  intro h
  have h1 := congrArg List.length h
  rw [ptRows_length, List.length_nil] at h1
  omega

/-- The normal form of the output of the reduction from 3-SAT: the canonical
code of the list of the values of the rows `ptRows`. -/
theorem normF_ptRed_spec (w : List Bool) :
    SSt.normF (ptRed w) = encodeP ((ptRows (w.length + 1) (decodeCnf w)).map bitsVal) := by
  rw [normF_eq_encodeP, ite_eq_right (px_ptRed_rows_ne w), ptRed_decode]

/-- The output of the reduction from 3-SAT is never a canonical code: the row
of the literal `0` ends with a zero bit. So the normaliser is needed. -/
theorem ptRed_notMem_partitionCanon (w : List Bool) : ptRed w ∉ PartitionCanon := by
  rw [mem_partitionCanon_iff_rows]
  rintro ⟨R, h, hR⟩
  rw [ptRed_spec] at h
  obtain rfl := SSt.encRows_injective h
  have hmem : (un_lit (decodeCnf w) 0).flatMap dig3 ∈ ptRows (w.length + 1) (decodeCnf w) := by
    refine List.mem_map.2 ⟨un_lit (decodeCnf w) 0, ?_, rfl⟩
    show un_lit (decodeCnf w) 0 ∈
      (decodeCnf w).reverse.map ndig :: un_nums (w.length + 1) (decodeCnf w)
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨0, ?_, rfl⟩))
    simp
  have e : (un_lit (decodeCnf w) 0).flatMap dig3 =
      (((decodeCnf w).reverse.map (cdig 0)).flatMap dig3 ++ [true, false]) ++ [false] := by
    show ((decodeCnf w).reverse.map (cdig 0) ++ [1]).flatMap dig3 = _
    rw [List.flatMap_append, List.flatMap_singleton, SSt.dig3_one, List.append_assoc]
    rfl
  exact SSt.not_canonRow_concat_false _ (e ▸ hR _ hmem)

/-- The composite map `w ↦ normF (ptRed w)` is a reduction of 3-SAT to the
strict language, correct on every bitstring. -/
theorem normF_ptRed_mem (w : List Bool) : w ∈ ThreeSat ↔ SSt.normF (ptRed w) ∈ PartitionStrict :=
  (ptRed_mem w).trans (normF_mem_partitionStrict (ptRed w))

theorem normF_ptRed_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits fun w => SSt.normF (ptRed w)) := by
  obtain ⟨h1⟩ := ptRed_computable
  obtain ⟨h2⟩ := SSt.normF_computable
  exact CSat.computable_congr (compComputableInPolyTime h1 h2) fun _ => by
    simp only [Function.comp_apply]

/-! ### Sanity checks -/

/-- The empty string is the canonical code of the empty list, a
yes-instance; so it is in the strict language. -/
theorem nil_mem_partitionStrict : ([] : List Bool) ∈ PartitionStrict :=
  (mem_partitionStrict []).mpr ⟨[], rfl, hasPart_nil⟩

/-- A string without a complete number, other than the empty string, is not
a canonical code. -/
theorem true_notMem_partitionCanon : [true] ∉ PartitionCanon := by
  rw [mem_partitionCanon_iff]
  rintro (h | h)
  · exact absurd h (by simp)
  · exact SSt.replicate_true_notMem_subsetSumCanon 1 h

/-- The strict language is a proper part of the lenient one. -/
theorem partitionStrict_ne_partition : PartitionStrict ≠ Partition := fun h => by
  have h1 : [true] ∈ Partition := replicate_true_mem_partition 1
  rw [← h] at h1
  exact true_notMem_partitionCanon ((mem_inf_iff _ _ _).mp h1).1

/-- The number one written with a leading zero is not canonical. -/
theorem leadingZero_notMem_partitionCanon : encRows [[true, false]] ∉ PartitionCanon := by
  rw [mem_partitionCanon_iff]
  rintro (h | h)
  · exact absurd h (by simp [encRows, encNum, tokBit])
  · exact SSt.leadingZero_notMem_subsetSumCanon h

/-- A canonical code of a yes-instance, and one of a no-instance. -/
theorem yes_mem_partitionStrict : encodeP [3, 1, 1, 2, 2, 1] ∈ PartitionStrict :=
  (encodeP_mem_partitionStrict _).mpr hasPart_six

theorem no_notMem_partitionStrict : encodeP [1, 2] ∉ PartitionStrict := fun h =>
  not_hasPart_one_two ((encodeP_mem_partitionStrict _).mp h)

end Part

/-! ### The theorems for the strict format -/

/-- Being a canonical code of a list of numbers is decidable in polynomial
time. -/
theorem inP_partitionCanon : InP PartitionCanon :=
  ⟨Part.canonDecP, Part.canonDecP_iff, Part.canonDecP_computable⟩

/-- The lenient language reduces to the strict one; the reduction is the
normaliser `SSt.normF` of `SubsetSumStrict.lean`. -/
theorem partition_reducible_partitionStrict : PolyTimeReducible Partition PartitionStrict :=
  ⟨SSt.normF, SSt.normF_computable, Part.normF_mem_partitionStrict⟩

/-- 3-SAT reduces to the strict language; the reduction is
`w ↦ SSt.normF (Part.ptRed w)`. -/
theorem threeSat_reducible_partitionStrict : PolyTimeReducible ThreeSat PartitionStrict :=
  ⟨fun w => SSt.normF (Part.ptRed w), Part.normF_ptRed_computable, Part.normF_ptRed_mem⟩

theorem inNP_partitionStrict : InNP PartitionStrict :=
  inNP_inf (inP_imp_inNP _ inP_partitionCanon) inNP_partition

/-- The strict language is NP-hard, by the normaliser `SSt.normF` as a
reduction from `Partition`. -/
theorem npHard_partitionStrict : NPHard PartitionStrict :=
  npHard_of_reducible npHard_partition partition_reducible_partitionStrict

/-- Partition with binary numbers is NP-complete for the strict format. -/
theorem partitionStrict_npComplete : NPComplete PartitionStrict :=
  ⟨inNP_partitionStrict, npHard_partitionStrict⟩

theorem pEqNP_iff_inP_partitionStrict : PEqNP ↔ InP PartitionStrict :=
  pEqNP_iff_npComplete_inP partitionStrict_npComplete

end

#print axioms threeSat_reducible_partition
#print axioms inNP_partition
#print axioms npHard_partition
#print axioms partition_npComplete
#print axioms pEqNP_iff_inP_partition
#print axioms subsetSum_reducible_partition
#print axioms partition_reducible_subsetSum
#print axioms inP_partitionCanon
#print axioms partition_reducible_partitionStrict
#print axioms threeSat_reducible_partitionStrict
#print axioms inNP_partitionStrict
#print axioms npHard_partitionStrict
#print axioms partitionStrict_npComplete
#print axioms pEqNP_iff_inP_partitionStrict
#print axioms Part.hasPart_nil
#print axioms Part.hasPart_iff_hasSub
#print axioms Part.not_hasPart_of_odd
#print axioms Part.pf_sublist_compl
#print axioms Part.pf_mask_sum
#print axioms Part.hasPart_iff_mask
#print axioms Part.hasPart_iff_finset
#print axioms Part.hasPart_perm
#print axioms Part.hasPart_cons_zero
#print axioms Part.decodeP_encodeP
#print axioms Part.encodeP_injective
#print axioms Part.mem_partition_iff
#print axioms Part.encodeP_mem_partition
#print axioms Part.encRows_mem_partition
#print axioms Part.encRows_append_mem_partition
#print axioms Part.mem_partition_of_rows_nil
#print axioms Part.nil_mem_partition
#print axioms Part.replicate_true_mem_partition
#print axioms Part.hasPart_one_one
#print axioms Part.hasPart_one_two_three
#print axioms Part.not_hasPart_one_two
#print axioms Part.hasPart_zero
#print axioms Part.not_hasPart_two
#print axioms Part.hasPart_six
#print axioms Part.yes_mem_partition
#print axioms Part.no_notMem_partition
#print axioms Part.one_notMem_partition
#print axioms Part.zero_mem_partition
#print axioms Part.partition_ne_zero
#print axioms Part.partition_ne_top
#print axioms Part.hasPart_cons_iff_hasSub
#print axioms Part.pp_sum_range
#print axioms Part.pp_sum_slack
#print axioms Part.pp_total_col
#print axioms Part.pp_clause_total
#print axioms Part.pp_col
#print axioms Part.pp_total
#print axioms Part.pp_ndig_lt
#print axioms Part.pp_rows_vals
#print axioms Part.ptRed_correct
#print axioms Part.pm_pk_cert
#print axioms Part.pm_pk_run
#print axioms Part.pm_pack
#print axioms Part.pm_pj1_cert
#print axioms Part.pm_pj2_cert
#print axioms Part.pm_pj1_run
#print axioms Part.pm_pj2_run
#print axioms Part.pm_af_true
#print axioms Part.pm_af_false
#print axioms Part.pm_af_run
#print axioms Part.pm_V1_iff
#print axioms Part.pm_V2_eq1
#print axioms Part.pm_V2_eq2
#print axioms Part.pm_V3_iff1
#print axioms Part.pm_V3_iff2
#print axioms Part.pm_cp_skip
#print axioms Part.pm_V4_eq
#print axioms Part.ptV_iff
#print axioms Part.pm_V1_computable
#print axioms Part.pm_V2_computable
#print axioms Part.pm_V3_computable
#print axioms Part.pm_V4_computable
#print axioms Part.ptV_computable
#print axioms Part.ps_chain
#print axioms Part.ps_flat_pj1
#print axioms Part.ps_flat_pj2
#print axioms Part.ps_ns_pj1
#print axioms Part.ps_ns_pj2
#print axioms Part.ps_real_pj
#print axioms Part.ps_num_pj
#print axioms Part.ps_flat_ne
#print axioms Part.ps_parse
#print axioms Part.ps_rows
#print axioms Part.ps_aft_row
#print axioms Part.ps_cp_cons
#print axioms Part.ps_cp_row
#print axioms Part.ps_cp_ne
#print axioms Part.ps_sum
#print axioms Part.pOK_sound
#print axioms Part.cells6_cellBits6
#print axioms Part.cellBits6_length
#print axioms Part.pc_body_pj1
#print axioms Part.pc_body_pj2
#print axioms Part.pc_rows_pj1
#print axioms Part.pc_rows_pj2
#print axioms Part.pc_cells_pj1
#print axioms Part.pc_cells_pj2
#print axioms Part.pc_cells_length
#print axioms Part.pc_aft_row
#print axioms Part.pc_body_ns
#print axioms Part.pc_aft_cells
#print axioms Part.pc_drop_eq
#print axioms Part.pc_body6_ns
#print axioms Part.pc_cp_ns
#print axioms Part.pc_cp_sep
#print axioms Part.pc_nextSel_flip
#print axioms Part.pc_cp_rows
#print axioms Part.pc_cp_cells
#print axioms Part.pc_selSum_flip
#print axioms Part.pc_pow_add
#print axioms Part.pc_sum_lt
#print axioms Part.pc_cells_ok
#print axioms Part.pOK_complete
#print axioms Part.pr_none
#print axioms Part.pr_filter
#print axioms Part.pr_agree
#print axioms Part.pr_stay
#print axioms Part.pr_transfer
#print axioms Part.pr_wd_ok
#print axioms Part.pr_cp_ok
#print axioms Part.pr_pre_ok
#print axioms Part.pr_range2
#print axioms Part.pr_prefix
#print axioms Part.pr_z
#print axioms Part.pr_units_two
#print axioms Part.pr_two_lam
#print axioms Part.pr_units_tgtB
#print axioms Part.pr_enone
#print axioms Part.pr_units_tgtC
#print axioms Part.pr_ejunk
#print axioms Part.pr_junk
#print axioms Part.pr_tgtC_toks
#print axioms Part.pr_cls1
#print axioms Part.pr_copy_last
#print axioms Part.pr_writer
#print axioms Part.pr_abs_all
#print axioms Part.pr_final
#print axioms Part.ptRed_spec
#print axioms Part.ptRed_computable
#print axioms Part.ptV_correct
#print axioms Part.ptRed_decode
#print axioms Part.ptRows_length
#print axioms Part.ptRed_mem
#print axioms Part.encodeP_nil
#print axioms Part.encodeP_cons
#print axioms Part.encodeP_mem_partitionCanon
#print axioms Part.mem_partitionCanon_iff
#print axioms Part.mem_partitionCanon_iff_rows
#print axioms Part.mem_partitionCanon_iff_decode
#print axioms Part.canonDecP_iff
#print axioms Part.canonDecP_computable
#print axioms Part.px_normRows
#print axioms Part.normF_eq_encodeP
#print axioms Part.normF_mem_partitionCanon
#print axioms Part.decodeP_normF
#print axioms Part.normF_of_rows_nil
#print axioms Part.normF_encodeP
#print axioms Part.normF_mem_partition
#print axioms Part.mem_partitionStrict
#print axioms Part.encodeP_mem_partitionStrict
#print axioms Part.partitionStrict_le
#print axioms Part.normF_mem_partitionStrict
#print axioms Part.px_ptRed_rows_ne
#print axioms Part.normF_ptRed_spec
#print axioms Part.ptRed_notMem_partitionCanon
#print axioms Part.normF_ptRed_mem
#print axioms Part.normF_ptRed_computable
#print axioms Part.nil_mem_partitionStrict
#print axioms Part.true_notMem_partitionCanon
#print axioms Part.partitionStrict_ne_partition
#print axioms Part.leadingZero_notMem_partitionCanon
#print axioms Part.yes_mem_partitionStrict
#print axioms Part.no_notMem_partitionStrict

end PvsNpCertificates
