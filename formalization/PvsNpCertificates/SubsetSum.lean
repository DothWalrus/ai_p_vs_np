module

public import PvsNpCertificates.SetCover
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

/-!
NP-completeness of SUBSET SUM with numbers written in BINARY, for the classes
of `Statement.lean`:

    theorem threeSat_reducible_subsetSum : PolyTimeReducible ThreeSat SubsetSum
    theorem inNP_subsetSum : InNP SubsetSum
    theorem npHard_subsetSum : NPHard SubsetSum
    theorem subsetSum_npComplete : NPComplete SubsetSum
    theorem pEqNP_iff_inP_subsetSum : PEqNP ↔ InP SubsetSum

All five are proved unconditionally in this file, on top of
`threeSat_npComplete` (`CnfSat.lean`). Every stage is complete: (i) the
semantics, the binary code and the soundness of the code; (ii) membership in
NP by a verifier; (iii) the no-carry theorem for digit vectors and the
machine-free correctness of the reduction; (iv) the reduction as a
polynomial-time machine; (v) the assembly. Nothing is conditional and nothing
is left unproved. This is classical material (Karp 1972). Nothing here bears
on whether P = NP.

Two further statements, `cnfSat_reducible_subsetSum` and
`subsetSum_reducible_threeSat`, are corollaries of NP-hardness and membership
in NP; their reductions pass through the generic chain of `Universal.lean`
and `CircuitSat.lean` and are not gadget reductions.

## Why binary

This is the first language of the chain in which numbers are written in
binary; the ten earlier ones write every number in unary. Here the choice
matters. With the numbers in unary, Subset Sum is decided in polynomial time
by dynamic programming over the possible sums, so a unary version would be a
different and easy problem, and its NP-completeness would be equivalent to
P = NP. That remark about the unary version is standard and is NOT formalized
here. What is formalized is that the code below is binary in size: a number
`n` is written with at most `2 * Nat.size n + 2` symbols
(`SSum.encNum_bits_length_le`, and `SSum.bits_length_lt : n < 2 ^ (bits n).length`),
and the reduction writes numbers with `3 (|C| + L)` bits, whose values are
exponential in the size of the formula.

## The language

Semantics (`namespace SSum`). An instance is a list of natural numbers and a
target.

    def HasSub (xs : List ℕ) (t : ℕ) : Prop := ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = t

A sub-list is a choice of positions, so a number that occurs twice may be
used twice and a number that occurs once only once
(`SSum.twice_mem_subsetSum`, `SSum.once_notMem_subsetSum`). Equivalent forms:
a sub-multiset (`SSum.hasSub_iff_multiset`), a set of positions
(`SSum.hasSub_iff_finset`), a Boolean mask (`SSum.hasSub_iff_mask`); the
predicate does not depend on the order of the list (`SSum.hasSub_perm`).

The code format. A number is a row of bits, LEAST SIGNIFICANT BIT FIRST
(little-endian). Three tokens are written with a prefix code:

    bit 0          ↦  true
    bit 1          ↦  false, true
    end of number  ↦  false, false

    def bitsVal : List Bool → ℕ                  -- the value of a row
    def tokBit (b : Bool) : List Bool := if b then [false, true] else [true]
    def encNum (bs : List Bool) : List Bool := bs.flatMap tokBit ++ [false, false]
    def encRows (R : List (List Bool)) : List Bool := R.flatMap encNum
    def encodeSS (xs : List ℕ) (t : ℕ) : List Bool := encRows ((t :: xs).map Nat.bits)

The TARGET IS THE FIRST NUMBER; the numbers of the list follow in order.
There is no width field: every number has its own length. The total decoder:

    def ssToks : Bool → List Bool → List (Option Bool)       -- tokens
    def ssGrp : List Bool → List (Option Bool) → List (List Bool)   -- rows
    def ssRows (w : List Bool) : List (List Bool) := ssGrp [] (ssToks false w)
    def decodeSS (w : List Bool) : List ℕ × ℕ :=
      (((ssRows w).map bitsVal).tail, ((ssRows w).map bitsVal).headD 0)

    def SubsetSum : Language Bool :=
      {w | SSum.HasSub (SSum.decodeSS w).1 (SSum.decodeSS w).2}

Soundness with respect to the semantics. `encodeSS` is the canonical code
(`Nat.bits`: no leading zeros, and `0` is the empty row).
`decodeSS (encodeSS xs t) = (xs, t)` (`SSum.decodeSS_encodeSS`), the canonical
code is injective (`SSum.encodeSS_injective`), and
`encodeSS xs t ∈ SubsetSum ↔ HasSub xs t` (`SSum.encodeSS_mem_subsetSum`).
For arbitrary rows `ssRows (encRows R) = R` (`SSum.ssRows_encRows`) and
`encRows (r :: R) ∈ SubsetSum ↔ HasSub (R.map bitsVal) (bitsVal r)`
(`SSum.encRows_mem_subsetSum`): membership depends only on the values of the
rows.

Conventions a reader must know.

* Leading zeros (bits `0` at the end of a row, the most significant end) are
  allowed and do not change the value (`SSum.bitsVal_append_false`). The
  empty row is the number `0`. So a number has many codes; the canonical one
  is the shortest. The reduction below writes non-canonical rows (fixed
  three-bit digits).
* Every bitstring is the code of some instance; no string is rejected as
  ill-formed. Whatever follows the last complete number (the last
  `false, false` in token position) is dropped: bits of an unfinished number
  and a final pending `false` (`SSum.ssRows_encRows_append`,
  `SSum.ssRows_bits`, `SSum.ssRows_bits_false`).
* A string without a complete number is the instance with the empty list and
  target `0`, which is a yes-instance (`SSum.mem_subsetSum_of_rows_nil`); in
  particular the empty string (`SSum.nil_mem_subsetSum`) and `true ^ k`
  (`SSum.replicate_true_mem_subsetSum`).
* The empty sub-list is allowed: target `0` is always a yes-instance
  (`SSum.hasSub_zero`); the empty list has only the sum `0`
  (`SSum.hasSub_nil`).
* The prefix code of the three tokens is not the most common one. It was
  chosen for proof convenience: a run `true ^ k`, which the counter machine
  of `CnfSat.lean` writes in one instruction, is `k` zero bits, and this is
  how the reduction writes the zero digits below a slack digit. The
  target-first order and the little-endian order were chosen for the
  verifier, which adds with a carry from the least significant bit. Other
  binary formats (big-endian, fixed-width matrices, a width field, decimal,
  strict formats that reject strings with trailing fragments or leading
  zeros) are not formalized, and no translation between formats is proved.

## Outline of the proof

1. Soundness of the code and sanity lemmas (Part 2).

2. The pure reduction (Part 3, no machines). `SSum.colSum` is the columnwise
   sum of digit lists, the shorter lists padded with zeros.
   `SSum.ofDigits_colSum`: the sum of the values in base `b` is the value of
   the column sums (for arbitrary digits). `SSum.noCarry_sum_eq_iff`, the
   no-carry theorem: if all column sums and all digits of `T` are below
   `b` and the lengths agree, then the values sum to the value of `T` exactly
   when the column sums are the digits of `T` (`SSum.un_noCarry_getD` is the
   digit-by-digit form without the length hypothesis, which is the one used).
   The instance of a formula `C` with all variables below `L`, in base `8`
   (`SSum.redDigs`, three bits per digit: `SSum.redRows`), with `m = |C|`:
   the column `m - 1 - j` belongs to the clause number `j` and the column
   `m + x` to the variable `x`;

   * target: digit `4` in every clause column, `1` in every variable column;
   * for every literal `k < 2 L` (the variable `k / 2`, positive when `k` is
     even) a number with the digit `1` in the column of its variable and, in
     the column of a clause `c`, the number of occurrences of the literal in
     `c` if `c` has at most three literals, and `0` otherwise (`SSum.cdig`);
   * for every clause column two slack numbers, with the digit `1` and the
     digit `2` in that column.

   A column sum is at most `3 + 3 = 6 < 8`, so there are no carries.
   `SSum.red_correct`: the instance is a yes-instance exactly when every
   clause has at most three literals and the formula is satisfiable. Repeated
   literals count with multiplicity, tautological clauses are allowed, an
   empty clause and a clause with more than three literals make the target
   digit `4` unreachable, and a variable below `L` that does not occur simply
   has two numbers of which one is chosen.

3. Membership in NP (Parts 4 to 6). No new machine is written. A certificate
   is a list of cells of four bits `(a, b, q, r)`, in rows of a common width
   that mirror the rows of the instance: `a = b = false` ends a row and its
   `q` is the selection bit of the next row; `a = false, b = true` is a
   padding position; `a = true` carries the bit `b` of the number of the
   row; `q` and `r` are bits of two numbers. In the honest certificate
   (`SSum.certCells`) the `r` of a row is the sum of the selected numbers
   after it and `q = r +` the number of the row if it is selected. The
   verifier `SSum.ssV` first packs the pair (transducer `SSum.pkδ`: tokens of
   the instance, cells of the certificate) and runs three tests, combined by
   `bothComputableInPolyTime`:
   (a) the tokens of the instance equal the rows of the certificate without
   the padding positions, by the lockstep machine `LTSRone.zipComputable` and
   a scan;
   (b) a finite-state test of the certificate alone (transducer `SSum.v2δ`):
   it ends at the start of a row, padding positions come last in each row,
   in every row after the first `q = r + x` with carries from the least
   significant bit and no carry out, where `x` is the number of the row if
   selected and `0` otherwise, and the last row has `r = 0`;
   (c) the `q` row of each row after the first equals the `r` row of the row
   before (for the first row: the padded target itself), again in lockstep.
   `SSum.ssV_iff` identifies the verifier with the three tests on tokens and
   cells (`SSum.vOK`); `SSum.vOK_sound` and `SSum.vOK_complete` are soundness
   and completeness, with certificates of at most `4 (|x| + 1) ^ 2` bits
   (`SSum.ssV_correct`). The partial sums are at most the target, so rows as
   wide as the longest row of the instance suffice.

4. The reduction as a machine (Parts 7 to 9). No new machine is written.
   `SSum.ssRed` is: padding with `|w| + 1` marks (`Universal.padPoly`); the
   reader `SSum.rdδ`, which writes a marked word of runs (a literal `(s, x)`
   is a run of length `2 x + 2` or `2 x + 3`); one round of `Clique.lean`
   (`Clq.roundF`, one copy of the word per mark, every run compared with the
   copy index); the writer `SSum.wδ`, which writes instructions for the
   counter machine of `CnfSat.lean` (`CnfS.absF`); that machine; and a
   reversal (`CSat.revComputable`). The copy `0` counts the clauses, the copy
   `1` writes the slack numbers, a later copy writes one literal number, the
   last copy writes the target; everything is written reversed, most
   significant digit first, so that after the reversal the target comes
   first. `SSum.ssRed_spec`, for every bitstring `w`:

       ssRed w = encRows (redRows (|w| + 1) (decodeCnf w))

   An unfinished last clause of `w` is dropped by `decodeCnf` and ignored by
   the writer. `SSum.ssRed_mem`: `w ∈ ThreeSat ↔ ssRed w ∈ SubsetSum` for
   every bitstring. The bound `L = |w| + 1` exceeds every variable index of
   `decodeCnf w` (`CnfS.decode_var_lt`).

Design alternatives that were rejected: a fixed-width matrix format (row
boundaries are then not visible to a finite-state test); a verifier through a
circuit or formula for an adder chain (`inNP_of_reducible`; the wiring needs
unary offsets of the size of the width); a certificate without padding marks
(rows of different lengths cannot be compared in lockstep); the target last
(the verifier would have to recognise the last row before reading it); the
usual token code `true b` / `false` (zero digits would not be runs of one
symbol and a further transducer would be needed); a reduction from Hitting
Set, Set Cover or Vertex Cover (a budget would have to be written in binary).
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. The language and the definitions of the machines -/

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### Semantics -/

/-- Some sub-list of `xs` (a choice of positions, so a sub-multiset) has sum
`t`. -/
def HasSub (xs : List ℕ) (t : ℕ) : Prop := ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = t

/-! ### The code format -/

/-- The value of a bit list, least significant bit first. Trailing `false`
bits (leading zeros) do not change the value. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsVal l

/-- The code of a bit: `0` is written `true`, `1` is written `false, true`. -/
def tokBit (b : Bool) : List Bool := if b then [false, true] else [true]

/-- The code of a number given by its bits, least significant first: the
codes of the bits, then `false, false`. -/
def encNum (bs : List Bool) : List Bool := bs.flatMap tokBit ++ [false, false]

/-- The code of a list of bit rows. -/
def encRows (R : List (List Bool)) : List Bool := R.flatMap encNum

/-- The canonical code of an instance: the target, then the numbers, each in
binary without leading zeros (`Nat.bits`). -/
def encodeSS (xs : List ℕ) (t : ℕ) : List Bool := encRows ((t :: xs).map Nat.bits)

/-- Split a bitstring into tokens: `some b` is the bit `b`, `none` is the end
of a number. The state records a pending `false`. A pending `false` at the
end of the string is dropped. -/
def ssToks : Bool → List Bool → List (Option Bool)
  | _, [] => []
  | false, true :: w => some false :: ssToks false w
  | false, false :: w => ssToks true w
  | true, true :: w => some true :: ssToks false w
  | true, false :: w => none :: ssToks false w

/-- Group tokens into bit rows; `cur` holds the bits of the number being
read. Bits after the last end-of-number token are dropped. -/
def ssGrp : List Bool → List (Option Bool) → List (List Bool)
  | _, [] => []
  | cur, none :: l => cur :: ssGrp [] l
  | cur, some b :: l => ssGrp (cur ++ [b]) l

/-- The bit rows of a bitstring. -/
def ssRows (w : List Bool) : List (List Bool) := ssGrp [] (ssToks false w)

/-- The total decoder: the numbers after the first one, and the first number
as the target (`0` if there is no complete number). -/
def decodeSS (w : List Bool) : List ℕ × ℕ :=
  (((ssRows w).map bitsVal).tail, ((ssRows w).map bitsVal).headD 0)

/-! ### The verifier -/

/-- A cell of a certificate, four bits `(a, b, q, r)`: `a = b = false` ends a
row (and `q` then says whether the next row is selected); `a = false`,
`b = true` is a padding position; `a = true` is a position carrying the bit
`b` of the number of the row. `q` and `r` are the bits of two running sums. -/
abbrev Cell : Type := Bool × Bool × Bool × Bool

/-- The symbols compared in lockstep: a bit or (`none`) the end of a row;
`inl` for the first stream, `inr` for the second. -/
abbrev VG : Type := Option Bool ⊕ Option Bool

/-- The state of the packer: a pending `false` of the instance, and the bits
of the current certificate cell read so far. -/
abbrev PkS : Type := Bool × Option (Bool × Option (Bool × Option Bool))

/-- The packer: tokens of the instance and cells of the certificate. -/
def pkδ : PkS → Bool ⊕ Bool → PkS × List (Option Bool ⊕ Cell)
  | (false, k), .inl true => ((false, k), [.inl (some false)])
  | (false, k), .inl false => ((true, k), [])
  | (true, k), .inl b => ((false, k), [.inl (if b then some true else none)])
  | (p, none), .inr a => ((p, some (a, none)), [])
  | (p, some (a, none)), .inr b => ((p, some (a, some (b, none))), [])
  | (p, some (a, some (b, none))), .inr q => ((p, some (a, some (b, some q))), [])
  | (p, some (a, some (b, some q))), .inr r => ((p, none), [.inr (a, b, q, r)])

/-- The packed pair. -/
def ssPack (p : List Bool × List Bool) : List (Option Bool ⊕ Cell) :=
  Universal.trRun pkδ (fun _ => []) (false, none) (encodePair p)

/-- First test, the streams: the tokens of the instance against the rows of
the certificate without the padding positions. -/
def s1δ : Unit → Option Bool ⊕ Cell → Unit × List VG
  | _, .inl t => ((), [.inl t])
  | _, .inr (a, b, _, _) =>
    ((), if a then [.inr (some b)] else if b then [] else [.inr none])

/-- A bad pair of the first test: different symbols, a symbol of the
certificate without partner, or an end of a number without partner. -/
def bad1 : Option VG × Option VG → Bool
  | (some (.inl a), some (.inr b)) => !decide (a = b)
  | (some (.inl a), none) => a.isNone
  | (none, some _) => true
  | _ => false

/-- The state of the second test: in the first row, the selection bit of the
row, the carry, a padding position has been seen in the row, the `r` bits of
the row are zero so far, the `r` bits of the last complete row were zero, the
row is empty so far. -/
abbrev V2S : Type := Bool × Bool × Bool × Bool × Bool × Bool × Bool

/-- Second test, on the certificate alone; an error is written as `true`.
In every row the padding positions come last. In the rows after the first,
`q = r + x` with `x` the number of the row if the row is selected and `0`
otherwise. -/
def v2δ : V2S → Option Bool ⊕ Cell → V2S × List Bool
  | σ, .inl _ => (σ, [])
  | (row0, s, cy, pd, zc, zl, _), .inr (a, b, q, r) =>
    if !a && !b then ((false, q, false, false, true, zc, true), if cy then [true] else [])
    else if row0 then
      ((true, s, false, pd || !a, zc && !(a && b), zl, false), if pd && a then [true] else [])
    else
      ((false, s, (r && (s && (a && b))) || (r && cy) || ((s && (a && b)) && cy), pd || !a,
          zc && !r, zl, false),
        if (pd && a) || !decide (q = xor (xor r (s && (a && b))) cy) then [true] else [])

/-- At the end the certificate must be at the start of a row, and the last
row must have had `r = 0` (in the first row: the number itself is `0`). -/
def v2Fin : V2S → List Bool
  | (_, _, _, _, _, zl, st) => if st && zl then [] else [true]

def v2Init : V2S := (true, false, false, false, true, true, true)

/-- Third test, the streams: the `r` rows (in the first row the number
itself, padded) against the `q` rows of the rows after the first. The state
records whether the first row is being read. -/
def s3δ : Bool → Option Bool ⊕ Cell → Bool × List VG
  | s, .inl _ => (s, [])
  | row0, .inr (a, b, q, r) =>
    if !a && !b then (false, if row0 then [.inl none] else [.inl none, .inr none])
    else (row0, if row0 then [.inl (some (a && b))] else [.inl (some r), .inr (some q)])

/-- A bad pair of the third test: different symbols, or a symbol of the
second stream without partner. -/
def bad3 : Option VG × Option VG → Bool
  | (some (.inl a), some (.inr b)) => !decide (a = b)
  | (none, some _) => true
  | _ => false

def ssV1 (p : List Bool × List Bool) : Bool :=
  (LTSRone.zipFun Sum.isLeft (Universal.trRun s1δ (fun _ => []) () (ssPack p))).any bad1

def ssV2 (p : List Bool × List Bool) : Bool :=
  (Universal.trRun v2δ v2Fin v2Init (ssPack p)).any id

def ssV3 (p : List Bool × List Bool) : Bool :=
  (LTSRone.zipFun Sum.isLeft (Universal.trRun s3δ (fun _ => []) true (ssPack p))).any bad3

/-- The verifier: none of the three tests finds an error. -/
def ssV (p : List Bool × List Bool) : Bool :=
  (fun a b : Bool => a && !b) ((fun a b : Bool => !a && !b) (ssV1 p) (ssV2 p)) (ssV3 p)

/-! ### The tests of the verifier on tokens and cells -/

/-- The cells of a certificate: groups of four bits; an incomplete last group
is dropped. -/
def ssCells : List Bool → List Cell
  | a :: b :: q :: r :: l => (a, b, q, r) :: ssCells l
  | _ => []

/-- The second stream of the first test. -/
def st1 (K : List Cell) : List (Option Bool) :=
  K.flatMap fun c => if c.1 then [some c.2.1] else if c.2.1 then [] else [none]

/-- The first stream of the third test; the argument says whether the first
row is being read. -/
def sL : Bool → List Cell → List (Option Bool)
  | _, [] => []
  | row0, (a, b, _, r) :: K =>
    if !a && !b then none :: sL false K else some (if row0 then a && b else r) :: sL row0 K

/-- The second stream of the third test. -/
def sR : Bool → List Cell → List (Option Bool)
  | _, [] => []
  | row0, (a, b, q, _) :: K =>
    if !a && !b then (if row0 then [] else [none]) ++ sR false K
    else (if row0 then [] else [some q]) ++ sR row0 K

/-- The three tests, for the tokens `T` of an instance and the cells `K` of a
certificate. -/
def vOK (T : List (Option Bool)) (K : List Cell) : Prop :=
  (st1 K <+: T ∧ ∀ u ∈ T.drop (st1 K).length, u ≠ none) ∧
    (Universal.trRun v2δ v2Fin v2Init (K.map Sum.inr)).any id = false ∧
    sR true K <+: sL true K

/-! ### The honest certificate -/

/-- The cells of a row of width `W`: the bits `x` of the number, padded, with
the bits of `q` and `r`. -/
def certBody (W : ℕ) (x : List Bool) (q r : ℕ) : List Cell :=
  (List.range W).map fun k =>
    (decide (k < x.length), if k < x.length then x.getD k false else true, q.testBit k,
      r.testBit k)

/-- The selection bit of the next row. -/
def nextSel : List (List Bool × Bool) → Bool
  | [] => false
  | p :: _ => p.2

/-- The sum of the selected rows. -/
def selSum : List (List Bool × Bool) → ℕ
  | [] => 0
  | p :: l => (if p.2 then bitsVal p.1 else 0) + selSum l

/-- The rows after the first. -/
def certRows (W : ℕ) : List (List Bool × Bool) → List Cell
  | [] => []
  | p :: l => certBody W p.1 ((if p.2 then bitsVal p.1 else 0) + selSum l) (selSum l) ++
      (false, false, nextSel l, false) :: certRows W l

/-- The cells of the honest certificate for the target row `r0` and the rows
`l` with their selection bits, at width `W`. -/
def certCells (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool)) : List Cell :=
  certBody W r0 0 0 ++ (false, false, nextSel l, false) :: certRows W l

/-- A cell as four bits. -/
def cellBits (c : Cell) : List Bool := [c.1, c.2.1, c.2.2.1, c.2.2.2]

/-! ### The reduction from 3-SAT: the numbers -/

/-- A digit below `8` as three bits, least significant first. -/
def dig3 (d : ℕ) : List Bool := [d.testBit 0, d.testBit 1, d.testBit 2]

/-- The digit of the literal number `k` in the column of the clause `c`: the
number of occurrences of the literal `elLit k`; `0` if the clause has more
than three literals. -/
def cdig (k : ℕ) (c : Clause) : ℕ := if c.length ≤ 3 then c.count (elLit k) else 0

/-- The digit lists (base `8`, least significant first) of the instance for
the formula `C` and the bound `L` on its variables: the target, the literal
numbers `2 L - 1, …, 0`, and two slack numbers for each clause column. The
column of the clause number `j` is the digit `|C| - 1 - j`; the column of the
variable `x` is the digit `|C| + x`. -/
def redDigs (L : ℕ) (C : Cnf) : List (List ℕ) :=
  (List.replicate C.length 4 ++ List.replicate L 1) ::
    ((List.range (2 * L)).reverse.map (fun k =>
        C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])) ++
      (List.range C.length).flatMap fun p =>
        [List.replicate p 0 ++ [2], List.replicate p 0 ++ [1]])

/-- The bit rows of the instance. -/
def redRows (L : ℕ) (C : Cnf) : List (List Bool) := (redDigs L C).map fun ds => ds.flatMap dig3

/-! ### The reduction from 3-SAT: the machine -/

/-- The tags of the runs: the first run, the long run, the end of a literal,
the end of a clause, the end of an unfinished literal. -/
inductive RT
  | z
  | lam
  | lit
  | cl
  | junk
  deriving DecidableEq

instance rt_fintype : Fintype RT :=
  ⟨{.z, .lam, .lit, .cl, .junk}, fun x => by cases x <;> simp⟩

def rtIdx : RT → ℕ
  | .z => 0
  | .lam => 1
  | .lit => 2
  | .cl => 3
  | .junk => 4

def rtDec : ℕ → Option RT
  | 0 => some .z
  | 1 => some .lam
  | 2 => some .lit
  | 3 => some .cl
  | 4 => some .junk
  | _ => none

theorem rtIdx_lt (g : RT) : rtIdx g < 5 := by cases g <;> decide

theorem rtDec_idx (g : RT) : rtDec (rtIdx g) = some g := by cases g <;> rfl

instance rt_tagCode : TagCode RT := ⟨rtIdx, rtDec, 5, rtIdx_lt, rtDec_idx⟩

/-- Only the first run raises the counter. -/
def tkR : RT → Bool
  | .z => true
  | _ => false

/-- The copy index is written after the long run. -/
def selR : RT → Bool
  | .lam => true
  | _ => false

/-- The states of the reader: before the first mark, in the marks, and the
states of the tokeniser of formulas. -/
inductive RS
  | init
  | pad
  | tok
  | sign
  | run
  deriving DecidableEq

instance rs_fintype : Fintype RS :=
  ⟨{.init, .pad, .tok, .sign, .run}, fun x => by cases x <;> simp⟩

/-- The first run, three marks and two units of the long run. -/
def rdPre : List (Option (Lt RT)) := [some (.e .z), none, none, none, some .u, some .u]

/-- Two marks and two units of the long run. -/
def rdPad : List (Option (Lt RT)) := [none, none, some .u, some .u]

/-- The reader on a bit of the formula. The literal `(s, x)` becomes a run of
length `2 x + 2` (if `s`) or `2 x + 3`, the end of a clause an empty run. -/
def rdBit : RS → Bool → RS × List (Option (Lt RT))
  | .sign, s => (.run, if s then [some .u, some .u] else [some .u, some .u, some .u])
  | .run, true => (.run, [some .u, some .u])
  | .run, false => (.tok, [some (.e .lit)])
  | _, false => (.tok, [some (.e .cl)])
  | _, true => (.sign, [])

/-- The reader, on a padded formula code. -/
def rdδ : RS → Option Bool → RS × List (Option (Lt RT))
  | .init, none => (.pad, rdPre ++ rdPad)
  | .pad, none => (.pad, rdPad)
  | s, none => (s, [])
  | .pad, some b => ((rdBit .tok b).1, some (.e .lam) :: (rdBit .tok b).2)
  | .init, some b => rdBit .tok b
  | s, some b => rdBit s b

def rdFin : RS → List (Option (Lt RT))
  | .pad => [some (.e .lam)]
  | .run => [some (.e .junk)]
  | _ => []

/-- The modes of the writer: the copy `0` (counting the clauses), the copy
`1` (the slack numbers), a later copy before the end of the long run, a
literal copy in the copy-index run and in the formula, the target copy in the
copy-index run and in the formula. -/
inductive WM
  | cnt
  | slk
  | two
  | litB
  | litC
  | tgtB
  | tgtC
  deriving DecidableEq

instance wm_fintype : Fintype WM :=
  ⟨{.cnt, .slk, .two, .litB, .litC, .tgtB, .tgtC}, fun x => by cases x <;> simp⟩

/-- The reversed code of a digit: its bits, most significant first, each as
the reversed code of a bit. -/
def rdig (d : ℕ) : List Bool := ((dig3 d).flatMap tokBit).reverse

def wLit (l : List Bool) : List AbsI := l.map AbsI.lit

/-- The reversed end of a number. -/
def wSep : List AbsI := [.lit false, .lit false]

/-- The phase of the units of the copy-index run: `0`, `1`, even and at
least `2`, odd and at least `3`. -/
def unitPh (a : Fin 4) : Fin 4 := if a.val = 3 then 2 else finInc a

/-- The state of the writer: the mode, the phase of the units, the number of
matching literals of the clause (up to `3`) and its width (up to `4`). -/
abbrev WS : Type := WM × Fin 4 × Fin 4 × Fin 5

/-- The writer: instructions for the counter machine, which then writes the
reversed code. -/
def wδ : WS → Option (Lt (Option (RT × Fin 4))) → WS × List AbsI
  | s, none => (s, [])
  | _, some (.e (some (.z, r))) =>
    ((if r.val = 1 then .cnt else if r.val = 2 then .slk else .two, 0, 0, 0), [])
  | (.two, _), some (.e (some (.lam, r))) =>
    if r.val = 1 then ((.tgtB, 0, 0, 0), wSep) else ((.litB, 0, 0, 0), wSep ++ wLit (rdig 1))
  | (.litB, a, p), some .u => ((.litB, unitPh a, p), if a.val = 3 then wLit (rdig 0) else [])
  | (.tgtB, a, p), some .u => ((.tgtB, unitPh a, p), if a.val = 3 then wLit (rdig 1) else [])
  | (.litB, _), some (.e none) => ((.litC, 0, 0, 0), [])
  | (.tgtB, _), some (.e none) => ((.tgtC, 0, 0, 0), [])
  | (.litC, a, mt, wd), some (.e (some (.lit, r))) =>
    ((.litC, a, if r.val = 1 then finInc mt else mt, finInc wd), [])
  | (.litC, a, mt, wd), some (.e (some (.cl, _))) =>
    ((.litC, a, 0, 0), wLit (rdig (if wd.val ≤ 3 then mt.val else 0)))
  | (.tgtC, p), some (.e (some (.cl, _))) => ((.tgtC, p), wLit (rdig 4))
  | (.cnt, p), some (.e (some (.cl, _))) => ((.cnt, p), [.tick, .tick, .tick])
  | (.slk, p), some (.e (some (.cl, _))) =>
    ((.slk, p), [.down, .down, .down] ++ ((wSep ++ wLit (rdig 1) ++ [.emitC]) ++
      (wSep ++ wLit (rdig 2) ++ [.emitC])))
  | s, _ => (s, [])

/-- The padded formula code: `|w| + 1` marks, then `w`. -/
def ssPad (w : List Bool) : List (Option Bool) :=
  List.replicate (w.length + 1) none ++ w.map some

/-- The reduction from 3-SAT. -/
def ssRed (w : List Bool) : List Bool :=
  (absF (Universal.trRun wδ (fun _ => []) (.cnt, 0, 0, 0)
    (roundF tkR selR (Universal.trRun rdδ rdFin .init (ssPad w)))) 0 0).reverse

end SSum

/-- SUBSET SUM, with numbers in binary: the bitstrings whose decoded instance
`(xs, t)` has a sub-list of `xs` with sum `t`. -/
def SubsetSum : Language Bool :=
  {w | SSum.HasSub (SSum.decodeSS w).1 (SSum.decodeSS w).2}

end

/-! ## Part 2. Soundness of the code format and sanity checks -/

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### Values of bit lists -/

/-- The binary digits of `n` have value `n`. -/
theorem bitsVal_bits (n : ℕ) : bitsVal (Nat.bits n) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsVal]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    show (if b then 1 else 0) + 2 * bitsVal (Nat.bits n) = Nat.bit b n
    rw [ih, Nat.bit_val]
    cases b
    · simp
    · simp
      omega

/-- Leading zeros do not change the value. -/
theorem bitsVal_append_false (l : List Bool) (k : ℕ) :
    bitsVal (l ++ List.replicate k false) = bitsVal l := by
  induction l with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      show (if false then 1 else 0) + 2 * bitsVal ([] ++ List.replicate k false) = bitsVal []
      rw [ih]
      rfl
  | cons b l ih =>
    show (if b then 1 else 0) + 2 * bitsVal (l ++ List.replicate k false) = _
    rw [ih]
    rfl

theorem uf_bitsVal_nil : bitsVal [] = 0 := rfl

theorem uf_bitsVal_cons (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = (if b then 1 else 0) + 2 * bitsVal l := rfl

/-- A bit list of length `k` has value below `2 ^ k`. -/
theorem uf_bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
    rw [uf_bitsVal_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- The number of binary digits of `n` is `Nat.size n`. -/
theorem bits_length_eq_size (n : ℕ) : (Nat.bits n).length = Nat.size n :=
  Nat.size_eq_bits_len n

/-- A number is below two to the number of its binary digits. -/
theorem bits_length_lt (n : ℕ) : n < 2 ^ (Nat.bits n).length := by
  rw [Nat.size_eq_bits_len]
  exact Nat.lt_size_self n

/-! ### The tokeniser and the grouper -/

/-- The tokeniser never writes more tokens than it reads bits. -/
theorem ssToks_length_le (p : Bool) (w : List Bool) : (ssToks p w).length ≤ w.length := by
  induction w generalizing p with
  | nil => cases p <;> exact Nat.le_refl 0
  | cons a w ih =>
    have h1 := ih false
    have h2 := ih true
    cases p <;> cases a <;> simp only [ssToks, List.length_cons] <;> omega

theorem uf_toks_tokBit (b : Bool) (w : List Bool) :
    ssToks false (tokBit b ++ w) = some b :: ssToks false w := by
  cases b <;> rfl

theorem uf_toks_bits (bs w : List Bool) :
    ssToks false (bs.flatMap tokBit ++ w) = bs.map some ++ ssToks false w := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.append_assoc, uf_toks_tokBit, ih]
    rfl

theorem uf_toks_encNum (bs w : List Bool) :
    ssToks false (encNum bs ++ w) = bs.map some ++ none :: ssToks false w := by
  unfold encNum
  rw [List.append_assoc, uf_toks_bits]
  rfl

theorem uf_grp_bits (cur bs : List Bool) (l : List (Option Bool)) :
    ssGrp cur (bs.map some ++ l) = ssGrp (cur ++ bs) l := by
  induction bs generalizing cur with
  | nil => simp
  | cons b bs ih =>
    show ssGrp (cur ++ [b]) (bs.map some ++ l) = _
    rw [ih]
    simp

theorem uf_grp_row (cur bs : List Bool) (l : List (Option Bool)) :
    ssGrp cur (bs.map some ++ none :: l) = (cur ++ bs) :: ssGrp [] l := by
  rw [uf_grp_bits]
  rfl

/-- The tokens of a code of rows followed by anything. -/
theorem uf_toks_encRows (R : List (List Bool)) (v : List Bool) :
    ssToks false (encRows R ++ v) =
      (R.flatMap fun r => r.map some ++ [none]) ++ ssToks false v := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    show ssToks false ((encNum r ++ encRows R) ++ v) = _
    rw [List.append_assoc, uf_toks_encNum, ih]
    simp

/-- The tokens of a code of rows. -/
theorem ssToks_encRows (R : List (List Bool)) :
    ssToks false (encRows R) = R.flatMap fun r => r.map some ++ [none] := by
  have h := uf_toks_encRows R []
  simpa [ssToks] using h

theorem uf_rows_encNum (bs v : List Bool) : ssRows (encNum bs ++ v) = bs :: ssRows v := by
  unfold ssRows
  rw [uf_toks_encNum, uf_grp_row]
  rfl

/-- The rows of a code followed by any string: the rows of the code, then
the rows of the string. -/
theorem ssRows_encRows_append_gen (R : List (List Bool)) (v : List Bool) :
    ssRows (encRows R ++ v) = R ++ ssRows v := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    show ssRows ((encNum r ++ encRows R) ++ v) = _
    rw [List.append_assoc, uf_rows_encNum, ih]
    rfl

/-- A trailing fragment without a complete number is dropped. -/
theorem ssRows_encRows_append (R : List (List Bool)) (v : List Bool) (hv : ssRows v = []) :
    ssRows (encRows R ++ v) = R := by
  rw [ssRows_encRows_append_gen, hv, List.append_nil]

/-- The decoder inverts the encoder on rows. -/
theorem ssRows_encRows (R : List (List Bool)) : ssRows (encRows R) = R := by
  have h := ssRows_encRows_append R [] rfl
  rwa [List.append_nil] at h

theorem uf_grp_map_some (cur bs : List Bool) : ssGrp cur (bs.map some) = [] := by
  have h := uf_grp_bits cur bs []
  rw [List.append_nil] at h
  rw [h]
  rfl

/-- Bits without an end-of-number token give no row. -/
theorem ssRows_bits (bs : List Bool) : ssRows (bs.flatMap tokBit) = [] := by
  have h := uf_toks_bits bs []
  rw [List.append_nil] at h
  unfold ssRows
  rw [h]
  show ssGrp [] (bs.map some ++ []) = []
  rw [List.append_nil, uf_grp_map_some]

/-- Bits and a pending `false` give no row. -/
theorem ssRows_bits_false (bs : List Bool) : ssRows (bs.flatMap tokBit ++ [false]) = [] := by
  unfold ssRows
  rw [uf_toks_bits]
  show ssGrp [] (bs.map some ++ []) = []
  rw [List.append_nil, uf_grp_map_some]

theorem uf_replicate_true (k : ℕ) :
    List.replicate k true = (List.replicate k false).flatMap tokBit := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, ← ih]
    rfl

/-- A string of `true` has no row. -/
theorem ssRows_replicate_true (k : ℕ) : ssRows (List.replicate k true) = [] := by
  rw [uf_replicate_true, ssRows_bits]

/-- A code followed by bits without an end-of-number token. -/
theorem ssRows_encRows_bits (R : List (List Bool)) (bs : List Bool) :
    ssRows (encRows R ++ bs.flatMap tokBit) = R :=
  ssRows_encRows_append R _ (ssRows_bits bs)

/-! ### The decoder -/

/-- The decoded instance of a code of rows: the values of the rows. -/
theorem decodeSS_encRows (R : List (List Bool)) :
    decodeSS (encRows R) = ((R.map bitsVal).tail, (R.map bitsVal).headD 0) := by
  unfold decodeSS
  rw [ssRows_encRows]

/-- A trailing fragment without a complete number does not change the
decoded instance. -/
theorem decodeSS_encRows_append (R : List (List Bool)) (v : List Bool) (hv : ssRows v = []) :
    decodeSS (encRows R ++ v) = ((R.map bitsVal).tail, (R.map bitsVal).headD 0) := by
  unfold decodeSS
  rw [ssRows_encRows_append R v hv]

theorem uf_map_bitsVal_bits (l : List ℕ) : (l.map Nat.bits).map bitsVal = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, ih, bitsVal_bits]

/-- The decoder inverts the encoder. -/
theorem decodeSS_encodeSS (xs : List ℕ) (t : ℕ) : decodeSS (encodeSS xs t) = (xs, t) := by
  unfold encodeSS
  rw [decodeSS_encRows, uf_map_bitsVal_bits]
  rfl

/-- The encoder is injective. -/
theorem encodeSS_injective {xs xs' : List ℕ} {t t' : ℕ}
    (h : encodeSS xs t = encodeSS xs' t') : xs = xs' ∧ t = t' := by
  have h1 := decodeSS_encodeSS xs t
  rw [h, decodeSS_encodeSS] at h1
  exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩

/-- A string without a complete number decodes to the empty instance with
target `0`. -/
theorem decodeSS_of_rows_nil {w : List Bool} (h : ssRows w = []) : decodeSS w = ([], 0) := by
  unfold decodeSS
  rw [h]
  rfl

/-! ### The code is binary in size -/

theorem uf_tokBit_length_le (b : Bool) : (tokBit b).length ≤ 2 := by
  cases b <;> decide

theorem uf_flatMap_tokBit_length_le (bs : List Bool) :
    (bs.flatMap tokBit).length ≤ 2 * bs.length := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    have := uf_tokBit_length_le b
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- The code of a row has at most two bits per bit of the row, plus two. -/
theorem encNum_length_le (bs : List Bool) : (encNum bs).length ≤ 2 * bs.length + 2 := by
  have := uf_flatMap_tokBit_length_le bs
  unfold encNum
  rw [List.length_append]
  simpa using this

/-- The code of a number is logarithmic in its value. -/
theorem encNum_bits_length_le (n : ℕ) : (encNum (Nat.bits n)).length ≤ 2 * Nat.size n + 2 := by
  have := encNum_length_le (Nat.bits n)
  rwa [Nat.size_eq_bits_len] at this

/-! ### The semantics -/

theorem hasSub_nil (t : ℕ) : HasSub [] t ↔ t = 0 := by
  constructor
  · rintro ⟨ys, hs, rfl⟩
    rw [List.sublist_nil.mp hs]
    rfl
  · rintro rfl
    exact ⟨[], List.Sublist.refl _, rfl⟩

theorem hasSub_cons (a : ℕ) (xs : List ℕ) (t : ℕ) :
    HasSub (a :: xs) t ↔ HasSub xs t ∨ (a ≤ t ∧ HasSub xs (t - a)) := by
  constructor
  · rintro ⟨ys, hs, rfl⟩
    rcases List.sublist_cons_iff.mp hs with h | ⟨r, rfl, h⟩
    · exact Or.inl ⟨ys, h, rfl⟩
    · refine Or.inr ⟨by simp, r, h, by simp⟩
  · rintro (⟨ys, hs, rfl⟩ | ⟨hat, ys, hs, hsum⟩)
    · exact ⟨ys, hs.cons a, rfl⟩
    · exact ⟨a :: ys, hs.cons_cons a, by rw [List.sum_cons, hsum]; omega⟩

theorem hasSub_zero (xs : List ℕ) : HasSub xs 0 := ⟨[], List.nil_sublist xs, rfl⟩

theorem hasSub_sum (xs : List ℕ) : HasSub xs xs.sum := ⟨xs, List.Sublist.refl xs, rfl⟩

theorem uf_sublist_sum_le {ys xs : List ℕ} (h : ys.Sublist xs) : ys.sum ≤ xs.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => rw [List.sum_cons]; omega
  | cons_cons a _ ih => rw [List.sum_cons, List.sum_cons]; omega

/-- The target of a yes-instance is at most the sum of the numbers. -/
theorem hasSub_le_sum {xs : List ℕ} {t : ℕ} (h : HasSub xs t) : t ≤ xs.sum := by
  obtain ⟨ys, hs, rfl⟩ := h
  exact uf_sublist_sum_le hs

theorem not_hasSub_of_sum_lt {xs : List ℕ} {t : ℕ} (h : xs.sum < t) : ¬ HasSub xs t :=
  fun h' => Nat.not_le.mpr h (hasSub_le_sum h')

/-- Sub-lists are sub-multisets. -/
theorem hasSub_iff_multiset (xs : List ℕ) (t : ℕ) :
    HasSub xs t ↔ ∃ s : Multiset ℕ, s ≤ (xs : Multiset ℕ) ∧ s.sum = t := by
  constructor
  · rintro ⟨ys, hs, rfl⟩
    exact ⟨(ys : Multiset ℕ), Multiset.coe_le.mpr hs.subperm, by simp⟩
  · rintro ⟨s, hs, rfl⟩
    induction s using Quotient.inductionOn with
    | h l =>
      obtain ⟨l', hp, hl⟩ := Multiset.coe_le.mp hs
      refine ⟨l', hl, ?_⟩
      rw [hp.sum_eq]
      simp

theorem hasSub_perm {xs ys : List ℕ} (h : xs.Perm ys) (t : ℕ) :
    HasSub xs t ↔ HasSub ys t := by
  rw [hasSub_iff_multiset, hasSub_iff_multiset, Multiset.coe_eq_coe.mpr h]

/-- A sub-list is a set of positions. -/
theorem hasSub_iff_finset (xs : List ℕ) (t : ℕ) :
    HasSub xs t ↔ ∃ I : Finset (Fin xs.length), ∑ i ∈ I, xs.get i = t := by
  constructor
  · rintro ⟨ys, hs, rfl⟩
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
    refine ⟨Finset.univ.map f.toEmbedding, ?_⟩
    rw [Finset.sum_map]
    have h1 : ∀ i : Fin ys.length, xs.get (f.toEmbedding i) = ys.get i := fun i => (hf i).symm
    simp only [h1]
    rw [← Fin.sum_ofFn, List.ofFn_get]
  · rintro ⟨I, rfl⟩
    rw [hasSub_iff_multiset]
    refine ⟨I.val.map xs.get, ?_, rfl⟩
    have h1 : (xs : Multiset ℕ) = (Finset.univ : Finset (Fin xs.length)).val.map xs.get := by
      rw [Fin.univ_val_map, List.ofFn_get]
    rw [h1]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ I))

/-- A sub-list is a Boolean mask. -/
theorem hasSub_iff_mask (xs : List ℕ) (t : ℕ) :
    HasSub xs t ↔ ∃ m : List Bool, m.length = xs.length ∧
      (((xs.zip m).filter fun p => p.2).map fun p => p.1).sum = t := by
  induction xs generalizing t with
  | nil =>
    rw [hasSub_nil]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨m, _, h⟩
      rw [← h]
      rfl
  | cons a xs ih =>
    rw [hasSub_cons, ih, ih]
    constructor
    · rintro (⟨m, hm, h⟩ | ⟨hat, m, hm, h⟩)
      · exact ⟨false :: m, by simp [hm], by simpa using h⟩
      · refine ⟨true :: m, by simp [hm], ?_⟩
        simp only [List.zip_cons_cons, List.filter_cons_of_pos, List.map_cons, List.sum_cons, h]
        omega
    · rintro ⟨m, hm, h⟩
      cases m with
      | nil => simp at hm
      | cons b m =>
        have hm' : m.length = xs.length := by simpa using hm
        cases b
        · exact Or.inl ⟨m, hm', by simpa using h⟩
        · simp only [List.zip_cons_cons, List.filter_cons_of_pos, List.map_cons,
            List.sum_cons] at h
          exact Or.inr ⟨by omega, m, hm', by omega⟩

/-! ### The language -/

/-- Membership of a canonical code. -/
theorem encodeSS_mem_subsetSum (xs : List ℕ) (t : ℕ) :
    encodeSS xs t ∈ SubsetSum ↔ HasSub xs t := by
  show HasSub (decodeSS (encodeSS xs t)).1 (decodeSS (encodeSS xs t)).2 ↔ _
  rw [decodeSS_encodeSS]

/-- Membership of a code of rows depends only on the values of the rows,
whatever their leading zeros. -/
theorem encRows_mem_subsetSum (r : List Bool) (R : List (List Bool)) :
    encRows (r :: R) ∈ SubsetSum ↔ HasSub (R.map bitsVal) (bitsVal r) := by
  show HasSub (decodeSS (encRows (r :: R))).1 (decodeSS (encRows (r :: R))).2 ↔ _
  rw [decodeSS_encRows]
  rfl

/-- A string without a complete number is a member (empty instance, target `0`). -/
theorem mem_subsetSum_of_rows_nil {w : List Bool} (h : ssRows w = []) : w ∈ SubsetSum := by
  show HasSub (decodeSS w).1 (decodeSS w).2
  rw [decodeSS_of_rows_nil h]
  exact hasSub_zero []

theorem nil_mem_subsetSum : ([] : List Bool) ∈ SubsetSum := mem_subsetSum_of_rows_nil rfl

theorem replicate_true_mem_subsetSum (k : ℕ) : List.replicate k true ∈ SubsetSum :=
  mem_subsetSum_of_rows_nil (ssRows_replicate_true k)

/-- A code with target `0` is a member. -/
theorem encodeSS_zero_mem_subsetSum (xs : List ℕ) : encodeSS xs 0 ∈ SubsetSum :=
  (encodeSS_mem_subsetSum xs 0).mpr (hasSub_zero xs)

theorem encodeSS_nil_zero_mem_subsetSum : encodeSS [] 0 ∈ SubsetSum :=
  encodeSS_zero_mem_subsetSum []

theorem encodeSS_nil_succ_notMem_subsetSum (t : ℕ) : encodeSS [] (t + 1) ∉ SubsetSum := by
  rw [encodeSS_mem_subsetSum, hasSub_nil]
  omega

theorem yes_mem_subsetSum : encodeSS [3, 5, 7] 12 ∈ SubsetSum := by
  rw [encodeSS_mem_subsetSum]
  exact ⟨[5, 7], by decide, rfl⟩

theorem no_notMem_subsetSum : encodeSS [3, 5, 7] 4 ∉ SubsetSum := by
  rw [encodeSS_mem_subsetSum]
  simp [hasSub_cons, hasSub_nil]

/-- Equal numbers at two positions may both be used. -/
theorem twice_mem_subsetSum : encodeSS [2, 2] 4 ∈ SubsetSum := by
  rw [encodeSS_mem_subsetSum]
  exact hasSub_sum [2, 2]

/-- A number may be used only once per position. -/
theorem once_notMem_subsetSum : encodeSS [2] 4 ∉ SubsetSum := by
  rw [encodeSS_mem_subsetSum]
  simp [hasSub_cons, hasSub_nil]

theorem subsetSum_ne_zero : SubsetSum ≠ (0 : Language Bool) := fun h => by
  have := nil_mem_subsetSum
  rw [h] at this
  exact this

theorem subsetSum_ne_top : SubsetSum ≠ (⊤ : Language Bool) := fun h =>
  encodeSS_nil_succ_notMem_subsetSum 0 (h ▸ trivial)

end SSum

end

/-! ## Part 3. The no-carry theorem and the numbers of a formula (no machines) -/

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### The no-carry theorem -/

/-- The digitwise sum of two digit lists, the shorter one padded with zeros. -/
def un_addPad : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) :: un_addPad l l'

/-- The columnwise sum of a list of digit lists (least significant digit
first), shorter lists padded with zeros. -/
def colSum : List (List ℕ) → List ℕ
  | [] => []
  | d :: D => un_addPad d (colSum D)

theorem un_ofDigits_addPad (b : ℕ) : ∀ l l' : List ℕ,
    Nat.ofDigits b (un_addPad l l') = Nat.ofDigits b l + Nat.ofDigits b l'
  | [], l => by simp [un_addPad]
  | a :: l, [] => by simp [un_addPad]
  | a :: l, c :: l' => by
    simp only [un_addPad, Nat.ofDigits_cons, un_ofDigits_addPad b l l']
    ring

theorem un_getD_addPad : ∀ (l l' : List ℕ) (i : ℕ),
    (un_addPad l l').getD i 0 = l.getD i 0 + l'.getD i 0
  | [], l, i => by simp [un_addPad]
  | a :: l, [], i => by simp [un_addPad]
  | a :: l, c :: l', 0 => by simp [un_addPad]
  | a :: l, c :: l', i + 1 => by simpa [un_addPad] using un_getD_addPad l l' i

/-- The value of the columnwise sum is the sum of the values (any base). -/
theorem ofDigits_colSum (b : ℕ) (D : List (List ℕ)) :
    Nat.ofDigits b (colSum D) = (D.map (Nat.ofDigits b)).sum := by
  induction D with
  | nil => simp [colSum]
  | cons d D ih => simp [colSum, un_ofDigits_addPad, ih]

/-- The digit `i` of the columnwise sum is the sum of the digits `i`. -/
theorem un_getD_colSum (D : List (List ℕ)) (i : ℕ) :
    (colSum D).getD i 0 = (D.map fun d => d.getD i 0).sum := by
  induction D with
  | nil => simp [colSum]
  | cons d D ih => simp only [colSum, un_getD_addPad, ih, List.map_cons, List.sum_cons]

/-- The no-carry theorem: if all column sums are below the base, the numbers
sum to the value of `T` iff the column sums are the digits of `T`. -/
theorem noCarry_sum_eq_iff {b : ℕ} (hb : 1 < b) (D : List (List ℕ)) (T : List ℕ)
    (hD : ∀ d ∈ colSum D, d < b) (hT : ∀ d ∈ T, d < b)
    (hlen : (colSum D).length = T.length) :
    (D.map (Nat.ofDigits b)).sum = Nat.ofDigits b T ↔ colSum D = T := by
  rw [← ofDigits_colSum]
  constructor
  · intro h
    exact Nat.ofDigits_inj_of_len_eq hb hlen hD hT h
  · rintro rfl
    rfl

theorem un_getD_ofDigits {b : ℕ} (hb : 1 < b) : ∀ (l : List ℕ), (∀ d ∈ l, d < b) →
    ∀ i, l.getD i 0 = Nat.ofDigits b l / b ^ i % b
  | [], _, i => by simp
  | d :: l, h, 0 => by
    have hd : d < b := h d (by simp)
    simp [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  | d :: l, h, i + 1 => by
    have hd : d < b := h d (by simp)
    have h1 : (d + b * Nat.ofDigits b l) / b = Nat.ofDigits b l := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, zero_add]
    have h2 := un_getD_ofDigits hb l (fun x hx => h x (by simp [hx])) i
    simp only [List.getD_cons_succ, Nat.ofDigits_cons, pow_succ']
    rw [← Nat.div_div_eq_div_mul, h1, h2]

theorem un_ofDigits_zero (b : ℕ) : ∀ l : List ℕ, (∀ i, l.getD i 0 = 0) → Nat.ofDigits b l = 0
  | [], _ => by simp
  | d :: l, h => by
    have h0 := h 0
    have h1 := un_ofDigits_zero b l fun i => by simpa using h (i + 1)
    simp only [List.getD_cons_zero] at h0
    simp [Nat.ofDigits_cons, h0, h1]

theorem un_ofDigits_congr (b : ℕ) : ∀ l l' : List ℕ, (∀ i, l.getD i 0 = l'.getD i 0) →
    Nat.ofDigits b l = Nat.ofDigits b l'
  | [], l', h => by
    rw [un_ofDigits_zero b l' fun i => by simpa using (h i).symm]
    simp
  | d :: l, [], h => by
    rw [un_ofDigits_zero b (d :: l) fun i => by simpa using h i]
    simp
  | d :: l, c :: l', h => by
    have h0 := h 0
    have h1 := un_ofDigits_congr b l l' fun i => by simpa using h (i + 1)
    simp only [List.getD_cons_zero] at h0
    simp [Nat.ofDigits_cons, h0, h1]

/-- Two digit lists with digits below the base have the same value iff they
agree digit by digit (padding with zeros). -/
theorem un_ofDigits_inj_getD {b : ℕ} (hb : 1 < b) (l l' : List ℕ) (h : ∀ d ∈ l, d < b)
    (h' : ∀ d ∈ l', d < b) :
    Nat.ofDigits b l = Nat.ofDigits b l' ↔ ∀ i, l.getD i 0 = l'.getD i 0 := by
  constructor
  · intro e i
    rw [un_getD_ofDigits hb l h, un_getD_ofDigits hb l' h', e]
  · exact un_ofDigits_congr b l l'

/-- The no-carry theorem, digit by digit and without a condition on the
lengths: if all column sums are below the base, the numbers sum to the value
of `T` iff every column sum is the corresponding digit of `T`. -/
theorem un_noCarry_getD {b : ℕ} (hb : 1 < b) (D : List (List ℕ)) (T : List ℕ)
    (hD : ∀ i, (D.map fun d => d.getD i 0).sum < b) (hT : ∀ d ∈ T, d < b) :
    (D.map (Nat.ofDigits b)).sum = Nat.ofDigits b T ↔
      ∀ i, (D.map fun d => d.getD i 0).sum = T.getD i 0 := by
  rw [← ofDigits_colSum, un_ofDigits_inj_getD hb _ _ _ hT]
  · simp only [un_getD_colSum]
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have := hD i
    rw [← un_getD_colSum, List.getD_eq_getElem _ _ hi] at this
    exact this

/-! ### Three bits per digit -/

theorem un_bitsVal_dig3_append (d : ℕ) (h : d < 8) (l : List Bool) :
    bitsVal (dig3 d ++ l) = d + 8 * bitsVal l := by
  interval_cases d <;> simp [dig3, bitsVal, Nat.testBit] <;> omega

/-- The bit row of a list of digits below `8` has the value of the digit
list in base `8`. -/
theorem bitsVal_dig3 (ds : List ℕ) (h : ∀ d ∈ ds, d < 8) :
    bitsVal (ds.flatMap dig3) = Nat.ofDigits 8 ds := by
  induction ds with
  | nil => simp [bitsVal]
  | cons d ds ih =>
    rw [List.flatMap_cons, un_bitsVal_dig3_append d (h d (by simp)),
      ih fun x hx => h x (by simp [hx]), Nat.ofDigits_cons]

/-! ### Sums of sub-lists -/

theorem un_sum_apply (l : List (ℕ → ℕ)) (i : ℕ) : l.sum i = (l.map fun f => f i).sum := by
  induction l with
  | nil => simp
  | cons f l ih => simp [ih]

theorem un_sub_range_fwd {M : Type} [AddCommMonoid M] (F : ℕ → M) : ∀ (n : ℕ) (a : List M),
    a.Sublist ((List.range n).reverse.map F) →
      ∃ s : ℕ → Bool, a.sum = ∑ k ∈ Finset.range n, if s k = true then F k else 0 := by
  intro n
  induction n with
  | zero =>
    intro a h
    refine ⟨fun _ => false, ?_⟩
    have : a = [] := by simpa using h
    simp [this]
  | succ n ih =>
    intro a h
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons] at h
    rcases List.sublist_cons_iff.1 h with h1 | ⟨r, rfl, h1⟩
    · obtain ⟨s, hs⟩ := ih a h1
      refine ⟨fun k => if k = n then false else s k, ?_⟩
      rw [Finset.sum_range_succ, hs]
      simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ n := by have := Finset.mem_range.1 hk; omega
      simp [hne]
    · obtain ⟨s, hs⟩ := ih r h1
      refine ⟨fun k => if k = n then true else s k, ?_⟩
      rw [Finset.sum_range_succ, List.sum_cons, hs, add_comm]
      simp only [ite_true]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ n := by have := Finset.mem_range.1 hk; omega
      simp [hne]

theorem un_sub_range_bwd {M : Type} [AddCommMonoid M] (F : ℕ → M) (s : ℕ → Bool) : ∀ n : ℕ,
    ∃ a : List M, a.Sublist ((List.range n).reverse.map F) ∧
      a.sum = ∑ k ∈ Finset.range n, if s k = true then F k else 0 := by
  intro n
  induction n with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, hs⟩ := ih
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, Finset.sum_range_succ]
    by_cases h : s n = true
    · exact ⟨F n :: a, ha.cons_cons _, by simp [hs, h, add_comm]⟩
    · exact ⟨a, ha.cons _, by simp [hs, h]⟩

theorem un_sub_pair_fwd {M : Type} [AddCommMonoid M] (x : M) (b : List M)
    (h : b.Sublist [2 • x, x]) : ∃ j : ℕ, j ≤ 3 ∧ b.sum = j • x := by
  rcases List.sublist_cons_iff.1 h with h1 | ⟨r, rfl, h1⟩ <;>
    rcases List.sublist_cons_iff.1 h1 with h2 | ⟨r', rfl, h2⟩ <;>
    obtain rfl := List.sublist_nil.1 h2
  · exact ⟨0, by omega, by simp⟩
  · exact ⟨1, by omega, by simp⟩
  · exact ⟨2, by omega, by simp⟩
  · exact ⟨3, by omega, by simp [succ_nsmul]⟩

theorem un_sub_pair_bwd {M : Type} [AddCommMonoid M] (x : M) (j : ℕ) (hj : j ≤ 3) :
    ∃ b : List M, b.Sublist [2 • x, x] ∧ b.sum = j • x := by
  interval_cases j
  · exact ⟨[], by simp, by simp⟩
  · exact ⟨[x], by simp, by simp⟩
  · exact ⟨[2 • x], by simp, by simp⟩
  · exact ⟨[2 • x, x], by simp, by simp [succ_nsmul]⟩

theorem un_sub_slack_fwd {M : Type} [AddCommMonoid M] (e : ℕ → M) : ∀ (n : ℕ) (b : List M),
    b.Sublist ((List.range n).flatMap fun p => [2 • e p, e p]) →
      ∃ w : ℕ → ℕ, (∀ p, w p ≤ 3) ∧ b.sum = ∑ p ∈ Finset.range n, w p • e p := by
  intro n
  induction n with
  | zero =>
    intro b h
    refine ⟨fun _ => 0, by simp, ?_⟩
    have : b = [] := by simpa using h
    simp [this]
  | succ n ih =>
    intro b h
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h
    obtain ⟨b1, b2, rfl, h1, h2⟩ := List.sublist_append_iff.1 h
    obtain ⟨w, hw, hs⟩ := ih b1 h1
    obtain ⟨j, hj, hjs⟩ := un_sub_pair_fwd (e n) b2 h2
    refine ⟨fun p => if p = n then j else w p, fun p => ?_, ?_⟩
    · by_cases hp : p = n
      · simp [hp, hj]
      · simp [hp, hw p]
    · rw [Finset.sum_range_succ, List.sum_append, hs, hjs]
      simp only [ite_true]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ n := by have := Finset.mem_range.1 hk; omega
      simp [hne]

theorem un_sub_slack_bwd {M : Type} [AddCommMonoid M] (e : ℕ → M) (w : ℕ → ℕ)
    (hw : ∀ p, w p ≤ 3) : ∀ n : ℕ,
    ∃ b : List M, b.Sublist ((List.range n).flatMap fun p => [2 • e p, e p]) ∧
      b.sum = ∑ p ∈ Finset.range n, w p • e p := by
  intro n
  induction n with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨b1, h1, hs⟩ := ih
    obtain ⟨b2, h2, hjs⟩ := un_sub_pair_bwd (e n) (w n) (hw n)
    refine ⟨b1 ++ b2, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact h1.append h2
    · rw [Finset.sum_range_succ, List.sum_append, hs, hjs]

end SSum

end

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### The digits of the numbers of the reduction -/

/-- A digit list as a function of the column. -/
def un_dg (d : List ℕ) : ℕ → ℕ := fun i => d.getD i 0

/-- The target digits. -/
def un_tgt (L : ℕ) (C : Cnf) : List ℕ := List.replicate C.length 4 ++ List.replicate L 1

/-- The digits of the literal number `k`. -/
def un_lit (C : Cnf) (k : ℕ) : List ℕ :=
  C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])

/-- The digit lists of the numbers. -/
def un_nums (L : ℕ) (C : Cnf) : List (List ℕ) :=
  (List.range (2 * L)).reverse.map (un_lit C) ++
    (List.range C.length).flatMap fun p =>
      [List.replicate p 0 ++ [2], List.replicate p 0 ++ [1]]

theorem un_redDigs (L : ℕ) (C : Cnf) : redDigs L C = un_tgt L C :: un_nums L C := rfl

/-- The unit digit list of the column `p`, as a function. -/
def un_e (p : ℕ) : ℕ → ℕ := un_dg (List.replicate p 0 ++ [1])

/-- The column sums of the selection `s` of literal numbers with the slack
amounts `w`. -/
def un_col (L : ℕ) (C : Cnf) (s : ℕ → Bool) (w : ℕ → ℕ) : ℕ → ℕ :=
  (∑ k ∈ Finset.range (2 * L), if s k = true then un_dg (un_lit C k) else 0) +
    ∑ p ∈ Finset.range C.length, w p • un_e p

theorem un_getD_rep (v : ℕ) : ∀ (p i : ℕ),
    (List.replicate p 0 ++ [v]).getD i 0 = if i = p then v else 0
  | 0, 0 => by simp
  | 0, i + 1 => by simp
  | p + 1, 0 => by simp [List.replicate_succ]
  | p + 1, i + 1 => by
    rw [List.replicate_succ, List.cons_append, List.getD_cons_succ, un_getD_rep v p i]
    simp

theorem un_e_apply (p i : ℕ) : un_e p i = if i = p then 1 else 0 := un_getD_rep 1 p i

theorem un_dg_two (p : ℕ) : un_dg (List.replicate p 0 ++ [2]) = 2 • un_e p := by
  funext i
  rw [Pi.smul_apply, un_e_apply]
  show (List.replicate p 0 ++ [2]).getD i 0 = _
  rw [un_getD_rep]
  split_ifs <;> simp

theorem un_map_nums (L : ℕ) (C : Cnf) :
    (un_nums L C).map un_dg = (List.range (2 * L)).reverse.map (fun k => un_dg (un_lit C k)) ++
      (List.range C.length).flatMap fun p => [2 • un_e p, un_e p] := by
  simp only [un_nums, List.map_append, List.map_map, List.map_flatMap, List.map_cons,
    List.map_nil, un_dg_two]
  rfl

theorem un_tgt_apply (L : ℕ) (C : Cnf) (i : ℕ) :
    un_dg (un_tgt L C) i = if i < C.length then 4 else if i < C.length + L then 1 else 0 := by
  show (List.replicate C.length 4 ++ List.replicate L 1).getD i 0 = _
  by_cases h1 : i < C.length
  · rw [List.getD_append _ _ _ _ (by simpa using h1), List.getD_replicate _ h1]
    simp [h1]
  · rw [List.getD_append_right _ _ _ _ (by simpa using h1)]
    simp only [List.length_replicate]
    by_cases h2 : i < C.length + L
    · rw [List.getD_replicate _ (by omega)]
      simp [h1, h2]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp [h1, h2]

theorem un_lit_lt (C : Cnf) (k i : ℕ) (hi : i < C.reverse.length) :
    un_dg (un_lit C k) i = cdig k (C.reverse[i]) := by
  show (C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])).getD i 0 = _
  rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem un_lit_ge (C : Cnf) (k x : ℕ) :
    un_dg (un_lit C k) (C.length + x) = if x = k / 2 then 1 else 0 := by
  show (C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])).getD (C.length + x) 0 = _
  rw [List.getD_append_right _ _ _ _ (by simp), un_getD_rep]
  simp

theorem un_col_apply (L : ℕ) (C : Cnf) (s : ℕ → Bool) (w : ℕ → ℕ) (i : ℕ) :
    un_col L C s w i =
      (∑ k ∈ Finset.range (2 * L), if s k = true then un_dg (un_lit C k) i else 0) +
        ∑ p ∈ Finset.range C.length, w p * (if i = p then 1 else 0) := by
  simp only [un_col, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, un_e_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> rfl

theorem un_col_lt (L : ℕ) (C : Cnf) (s : ℕ → Bool) (w : ℕ → ℕ) (i : ℕ)
    (hi : i < C.reverse.length) :
    un_col L C s w i =
      (∑ k ∈ Finset.range (2 * L), if s k = true then cdig k (C.reverse[i]) else 0) + w i := by
  rw [un_col_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [un_lit_lt C k i hi]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro p _ hp
      simp [Ne.symm hp]
    · intro h
      exact absurd (Finset.mem_range.2 (by simpa using hi)) h

theorem un_sum_pairs (g : ℕ → ℕ) : ∀ L : ℕ,
    ∑ k ∈ Finset.range (2 * L), g k = ∑ x ∈ Finset.range L, (g (2 * x) + g (2 * x + 1))
  | 0 => by simp
  | L + 1 => by
    rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      un_sum_pairs g L, Finset.sum_range_succ, add_assoc]

theorem un_col_ge (L : ℕ) (C : Cnf) (s : ℕ → Bool) (w : ℕ → ℕ) (x : ℕ) :
    un_col L C s w (C.length + x) =
      if x < L then (if s (2 * x) = true then 1 else 0) + (if s (2 * x + 1) = true then 1 else 0)
      else 0 := by
  rw [un_col_apply]
  have h0 : ∑ p ∈ Finset.range C.length, w p * (if C.length + x = p then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hne : ¬ C.length + x = p := by have := Finset.mem_range.1 hp; omega
    simp [hne]
  rw [h0, add_zero, un_sum_pairs]
  have h1 : ∀ y ∈ Finset.range L,
      ((if s (2 * y) = true then un_dg (un_lit C (2 * y)) (C.length + x) else 0) +
        (if s (2 * y + 1) = true then un_dg (un_lit C (2 * y + 1)) (C.length + x) else 0)) =
      if x = y then (if s (2 * y) = true then 1 else 0) + (if s (2 * y + 1) = true then 1 else 0)
      else 0 := by
    intro y _
    rw [un_lit_ge, un_lit_ge, show 2 * y / 2 = y by omega, show (2 * y + 1) / 2 = y by omega]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
  simp

/-! ### Sub-lists of the numbers and column sums -/

theorem un_sub_col (L : ℕ) (C : Cnf) (D : List (List ℕ)) (h : D.Sublist (un_nums L C)) :
    ∃ (s : ℕ → Bool) (w : ℕ → ℕ), (∀ p, w p ≤ 3) ∧ (D.map un_dg).sum = un_col L C s w := by
  have h1 := h.map un_dg
  rw [un_map_nums] at h1
  obtain ⟨a, b, hab, ha, hb⟩ := List.sublist_append_iff.1 h1
  obtain ⟨s, hs⟩ := un_sub_range_fwd _ _ a ha
  obtain ⟨w, hw, hws⟩ := un_sub_slack_fwd _ _ b hb
  exact ⟨s, w, hw, by rw [hab, List.sum_append, hs, hws]; rfl⟩

theorem un_col_sub (L : ℕ) (C : Cnf) (s : ℕ → Bool) (w : ℕ → ℕ) (hw : ∀ p, w p ≤ 3) :
    ∃ D : List (List ℕ), D.Sublist (un_nums L C) ∧ (D.map un_dg).sum = un_col L C s w := by
  obtain ⟨a, ha, hs⟩ := un_sub_range_bwd (fun k => un_dg (un_lit C k)) s (2 * L)
  obtain ⟨b, hb, hws⟩ := un_sub_slack_bwd un_e w hw C.length
  have h1 : (a ++ b).Sublist ((un_nums L C).map un_dg) := by
    rw [un_map_nums]
    exact ha.append hb
  obtain ⟨D, hD, hDe⟩ := List.sublist_map_iff.1 h1
  exact ⟨D, hD, by rw [← hDe, List.sum_append, hs, hws]; rfl⟩

theorem un_map_dg_sum (D : List (List ℕ)) (i : ℕ) :
    (D.map fun d => d.getD i 0).sum = (D.map un_dg).sum i := by
  rw [un_sum_apply, List.map_map]
  rfl

/-! ### The clause columns -/

theorem un_litEl_lt (L : ℕ) (l : Lit) (h : l.2 < L) : litEl l < 2 * L := by
  unfold litEl
  split_ifs <;> omega

theorem un_count_sum (L : ℕ) (s : ℕ → Bool) : ∀ (c : Clause), (∀ l ∈ c, l.2 < L) →
    ∑ k ∈ Finset.range (2 * L), (if s k = true then c.count (elLit k) else 0) =
      c.countP fun l => s (litEl l)
  | [], _ => by simp
  | l :: c, h => by
    have ih := un_count_sum L s c fun l' hl' => h l' (by simp [hl'])
    have h1 : ∀ k ∈ Finset.range (2 * L),
        (if s k = true then (l :: c).count (elLit k) else 0) =
          (if s k = true then c.count (elLit k) else 0) +
            if litEl l = k then (if s k = true then 1 else 0) else 0 := by
      intro k _
      rw [List.count_cons]
      by_cases hk : litEl l = k
      · subst hk
        simp [elLit_litEl]
        split_ifs <;> rfl
      · have hne : l ≠ elLit k := fun e => hk (by rw [e, litEl_elLit])
        simp [hk, hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      List.countP_cons]
    simp [un_litEl_lt L l (h l (by simp))]

theorem un_clause_sum_eq (L : ℕ) (s : ℕ → Bool) (c : Clause) (hc : ∀ l ∈ c, l.2 < L)
    (h3 : c.length ≤ 3) :
    ∑ k ∈ Finset.range (2 * L), (if s k = true then cdig k c else 0) =
      c.countP fun l => s (litEl l) := by
  rw [← un_count_sum L s c hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [cdig, h3]

theorem un_clause_sum_zero (L : ℕ) (s : ℕ → Bool) (c : Clause) (h3 : ¬ c.length ≤ 3) :
    ∑ k ∈ Finset.range (2 * L), (if s k = true then cdig k c else 0) = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [cdig, h3]

theorem un_clause_sum_le (L : ℕ) (s : ℕ → Bool) (c : Clause) (hc : ∀ l ∈ c, l.2 < L) :
    ∑ k ∈ Finset.range (2 * L), (if s k = true then cdig k c else 0) ≤ 3 := by
  by_cases h3 : c.length ≤ 3
  · rw [un_clause_sum_eq L s c hc h3]
    exact le_trans List.countP_le_length h3
  · rw [un_clause_sum_zero L s c h3]
    omega

/-- All column sums of a selection are below `8`. -/
theorem un_col_lt_eight (L : ℕ) (C : Cnf) (hv : ∀ c ∈ C, ∀ l ∈ c, l.2 < L) (s : ℕ → Bool)
    (w : ℕ → ℕ) (hw : ∀ p, w p ≤ 3) (i : ℕ) : un_col L C s w i < 8 := by
  by_cases hi : i < C.reverse.length
  · rw [un_col_lt L C s w i hi]
    have hc : C.reverse[i] ∈ C := List.mem_reverse.1 (List.getElem_mem hi)
    have := un_clause_sum_le L s _ (hv _ hc)
    have := hw i
    omega
  · obtain ⟨x, rfl⟩ : ∃ x, i = C.length + x := ⟨i - C.length, by simp at hi; omega⟩
    rw [un_col_ge]
    split_ifs <;> omega

/-! ### The correctness of the reduction -/

theorem un_core_fwd (L : ℕ) (C : Cnf) (hv : ∀ c ∈ C, ∀ l ∈ c, l.2 < L) (s : ℕ → Bool)
    (w : ℕ → ℕ) (hw : ∀ p, w p ≤ 3) (h : ∀ i, un_col L C s w i = un_dg (un_tgt L C) i) :
    (∀ c ∈ C, c.length ≤ 3) ∧ Satisfiable C := by
  have hvar : ∀ x, x < L → s (2 * x + 1) = !s (2 * x) := by
    intro x hx
    have := h (C.length + x)
    rw [un_col_ge, un_tgt_apply] at this
    have ha : ¬ C.length + x < C.length := by omega
    have hb : C.length + x < C.length + L := by omega
    simp only [hx, ha, hb, ↓reduceIte] at this
    revert this
    cases s (2 * x) <;> cases s (2 * x + 1) <;> simp
  have hlit : ∀ l : Lit, l.2 < L → s (litEl l) = litEval (fun x => s (2 * x)) l := by
    rintro ⟨b, x⟩ hx
    cases b
    · simp [litEl, litEval, hvar x hx]
    · simp [litEl, litEval]
  have hcl : ∀ c ∈ C, c.length ≤ 3 ∧ clauseEval (fun x => s (2 * x)) c = true := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.2 hc)
    have hcol := h i
    have hi' : i < C.length := by simpa using hi
    rw [un_col_lt L C s w i hi, un_tgt_apply] at hcol
    simp only [hi', ↓reduceIte] at hcol
    have hwi := hw i
    by_cases h3 : C.reverse[i].length ≤ 3
    · refine ⟨h3, ?_⟩
      rw [un_clause_sum_eq L s _ (hv _ hc) h3] at hcol
      have hpos : 0 < List.countP (fun l => s (litEl l)) C.reverse[i] := by omega
      obtain ⟨l, hl, hsl⟩ := List.countP_pos_iff.1 hpos
      rw [hlit l (hv _ hc l hl)] at hsl
      exact List.any_eq_true.2 ⟨l, hl, hsl⟩
    · rw [un_clause_sum_zero L s _ h3] at hcol
      omega
  exact ⟨fun c hc => (hcl c hc).1, fun x => s (2 * x),
    List.all_eq_true.2 fun c hc => (hcl c hc).2⟩

theorem un_core_bwd (L : ℕ) (C : Cnf) (hv : ∀ c ∈ C, ∀ l ∈ c, l.2 < L)
    (h3 : ∀ c ∈ C, c.length ≤ 3) (σ : ℕ → Bool) (hσ : cnfEval σ C = true) :
    ∃ (s : ℕ → Bool) (w : ℕ → ℕ), (∀ p, w p ≤ 3) ∧
      ∀ i, un_col L C s w i = un_dg (un_tgt L C) i := by
  let s : ℕ → Bool := fun k => litEval σ (elLit k)
  let A : ℕ → ℕ := fun i =>
    ∑ k ∈ Finset.range (2 * L), if s k = true then cdig k (C.reverse.getD i []) else 0
  refine ⟨s, fun i => if 1 ≤ A i then 4 - A i else 0, fun p => ?_, fun i => ?_⟩
  · show (if 1 ≤ A p then 4 - A p else 0) ≤ 3
    split_ifs <;> omega
  · by_cases hi : i < C.reverse.length
    · have hi' : i < C.length := by simpa using hi
      have hc : C.reverse[i] ∈ C := List.mem_reverse.1 (List.getElem_mem hi)
      have hA : A i = List.countP (fun l => s (litEl l)) C.reverse[i] := by
        show ∑ k ∈ Finset.range (2 * L),
          (if s k = true then cdig k (C.reverse.getD i []) else 0) = _
        rw [List.getD_eq_getElem _ _ hi, un_clause_sum_eq L s _ (hv _ hc) (h3 _ hc)]
      have hle : A i ≤ 3 := by
        rw [hA]
        exact le_trans List.countP_le_length (h3 _ hc)
      have hpos : 1 ≤ A i := by
        rw [hA]
        obtain ⟨l, hl, hsl⟩ := List.any_eq_true.1 (List.all_eq_true.1 hσ _ hc)
        exact List.countP_pos_iff.2 ⟨l, hl, by show litEval σ (elLit (litEl l)) = true
                                               rw [elLit_litEl]; exact hsl⟩
      rw [un_col_lt L C s _ i hi, un_tgt_apply, un_clause_sum_eq L s _ (hv _ hc) (h3 _ hc),
        ← hA]
      simp only [hi', hpos, ↓reduceIte]
      omega
    · have hi' : ¬ i < C.length := by simpa using hi
      obtain ⟨x, rfl⟩ : ∃ x, i = C.length + x := ⟨i - C.length, by omega⟩
      rw [un_col_ge, un_tgt_apply]
      have ha : ¬ C.length + x < C.length := by omega
      by_cases hx : x < L
      · have hb : C.length + x < C.length + L := by omega
        simp only [hx, ha, hb, ↓reduceIte]
        show (if litEval σ (elLit (2 * x)) = true then 1 else 0) +
          (if litEval σ (elLit (2 * x + 1)) = true then 1 else 0) = 1
        have e0 : elLit (2 * x) = (true, x) := by simp [elLit]
        have e1 : elLit (2 * x + 1) = (false, x) := by
          simp only [elLit, Prod.mk.injEq, decide_eq_false_iff_not]
          omega
        rw [e0, e1]
        cases hx' : σ x <;> simp [litEval, hx']
      · have hb : ¬ C.length + x < C.length + L := by omega
        simp only [hx, ha, hb, ↓reduceIte]

theorem un_tgt_lt (L : ℕ) (C : Cnf) : ∀ d ∈ un_tgt L C, d < 8 := by
  intro d hd
  simp only [un_tgt, List.mem_append, List.mem_replicate] at hd
  omega

/-- The correctness of the reduction for the numbers given by their digit
lists in base `8`. -/
theorem un_red_digs (L : ℕ) (C : Cnf) (hv : ∀ c ∈ C, ∀ l ∈ c, l.2 < L) :
    HasSub ((redDigs L C).map (Nat.ofDigits 8)).tail
        (((redDigs L C).map (Nat.ofDigits 8)).headD 0) ↔
      (∀ c ∈ C, c.length ≤ 3) ∧ Satisfiable C := by
  rw [un_redDigs]
  show HasSub ((un_nums L C).map (Nat.ofDigits 8)) (Nat.ofDigits 8 (un_tgt L C)) ↔ _
  constructor
  · rintro ⟨ys, hys, hsum⟩
    obtain ⟨D, hD, rfl⟩ := List.sublist_map_iff.1 hys
    obtain ⟨s, w, hw, hcol⟩ := un_sub_col L C D hD
    have hlt : ∀ i, (D.map fun d => d.getD i 0).sum < 8 := by
      intro i
      rw [un_map_dg_sum, hcol]
      exact un_col_lt_eight L C hv s w hw i
    have h := (un_noCarry_getD (by norm_num) D (un_tgt L C) hlt (un_tgt_lt L C)).1 hsum
    refine un_core_fwd L C hv s w hw fun i => ?_
    rw [← hcol, ← un_map_dg_sum]
    exact h i
  · rintro ⟨h3, σ, hσ⟩
    obtain ⟨s, w, hw, h⟩ := un_core_bwd L C hv h3 σ hσ
    obtain ⟨D, hD, hcol⟩ := un_col_sub L C s w hw
    have hlt : ∀ i, (D.map fun d => d.getD i 0).sum < 8 := by
      intro i
      rw [un_map_dg_sum, hcol]
      exact un_col_lt_eight L C hv s w hw i
    refine ⟨D.map (Nat.ofDigits 8), hD.map _,
      (un_noCarry_getD (by norm_num) D (un_tgt L C) hlt (un_tgt_lt L C)).2 fun i => ?_⟩
    rw [un_map_dg_sum, hcol]
    exact h i

theorem un_cdig_le (k : ℕ) (c : Clause) : cdig k c ≤ 3 := by
  unfold cdig
  split_ifs with h
  · exact le_trans List.count_le_length h
  · omega

theorem un_redDigs_lt (L : ℕ) (C : Cnf) : ∀ ds ∈ redDigs L C, ∀ d ∈ ds, d < 8 := by
  intro ds hds d hd
  rw [un_redDigs, List.mem_cons] at hds
  rcases hds with rfl | hds
  · exact un_tgt_lt L C d hd
  · simp only [un_nums, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hds
    rcases hds with ⟨k, _, rfl⟩ | ⟨p, _, rfl | rfl⟩
    · simp only [un_lit, List.mem_append, List.mem_map, List.mem_replicate, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with ⟨c, _, rfl⟩ | h | h
      · have := un_cdig_le k c
        omega
      · omega
      · omega
    · simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      omega
    · simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      omega

/-- The values of the bit rows are the values of the digit lists. -/
theorem un_rows_digs (L : ℕ) (C : Cnf) :
    (redRows L C).map bitsVal = (redDigs L C).map (Nat.ofDigits 8) := by
  unfold redRows
  rw [List.map_map]
  exact List.map_congr_left fun ds hds => bitsVal_dig3 ds (un_redDigs_lt L C ds hds)

/-- The correctness of the reduction from 3-SAT: the instance of SUBSET SUM
for the formula `C` with variables below `L` has a solution iff every clause
of `C` has at most three literals and `C` is satisfiable. -/
theorem red_correct (L : ℕ) (C : Cnf) (hv : ∀ c ∈ C, ∀ l ∈ c, l.2 < L) :
    HasSub ((redRows L C).map bitsVal).tail (((redRows L C).map bitsVal).headD 0) ↔
      (∀ c ∈ C, c.length ≤ 3) ∧ Satisfiable C := by
  rw [un_rows_digs]
  exact un_red_digs L C hv

end SSum

end

/-! ## Part 4. The verifier computes the three tests -/

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### The packer -/

theorem vm_pk_cert (p : Bool) : ∀ c : List Bool,
    Universal.trRun pkδ (fun _ => []) (p, none) (c.map Sum.inr) = (ssCells c).map Sum.inr
  | [] => rfl
  | [_] => by cases p <;> rfl
  | [_, _] => by cases p <;> rfl
  | [_, _, _] => by cases p <;> rfl
  | a :: b :: q :: r :: l => by
    have ih := vm_pk_cert p l
    have h : Universal.trRun pkδ (fun _ => []) (p, none) ((a :: b :: q :: r :: l).map Sum.inr) =
        Sum.inr (a, b, q, r) :: Universal.trRun pkδ (fun _ => []) (p, none) (l.map Sum.inr) := by
      cases p <;> rfl
    rw [h, ih]
    rfl

theorem vm_pk_run (c : List Bool) : ∀ (x : List Bool) (p : Bool),
    Universal.trRun pkδ (fun _ => []) (p, none) (x.map Sum.inl ++ c.map Sum.inr) =
      (ssToks p x).map Sum.inl ++ (ssCells c).map Sum.inr
  | [], p => vm_pk_cert p c
  | true :: x, false => congrArg (List.cons (Sum.inl (some false))) (vm_pk_run c x false)
  | false :: x, false => vm_pk_run c x true
  | true :: x, true => congrArg (List.cons (Sum.inl (some true))) (vm_pk_run c x false)
  | false :: x, true => congrArg (List.cons (Sum.inl none)) (vm_pk_run c x false)

/-- The packed pair: the tokens of the instance, then the cells of the
certificate. -/
theorem vm_pack (x c : List Bool) :
    ssPack (x, c) = (ssToks false x).map Sum.inl ++ (ssCells c).map Sum.inr :=
  vm_pk_run c x false

/-! ### Filtering the two streams -/

theorem vm_filtL {α β : Type} (A : List α) (B : List β) :
    (A.map Sum.inl ++ B.map Sum.inr : List (α ⊕ β)).filter Sum.isLeft = A.map Sum.inl := by
  induction A with
  | nil => induction B with
    | nil => rfl
    | cons b B ih => exact ih
  | cons a A ih => exact congrArg (List.cons (Sum.inl a)) ih

theorem vm_filtR {α β : Type} (A : List α) (B : List β) :
    (A.map Sum.inl ++ B.map Sum.inr : List (α ⊕ β)).filter (fun g => !Sum.isLeft g) =
      B.map Sum.inr := by
  induction A with
  | nil => induction B with
    | nil => rfl
    | cons b B ih => exact congrArg (List.cons (Sum.inr b)) ih
  | cons a A ih => exact ih

/-! ### The first test -/

theorem vm_s1_cert (K : List Cell) :
    Universal.trRun s1δ (fun _ => []) () (K.map Sum.inr) = (st1 K).map Sum.inr := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    obtain ⟨a, b, q, r⟩ := c
    show (s1δ () (.inr (a, b, q, r))).2 ++
      Universal.trRun s1δ (fun _ => []) () (K.map Sum.inr) = _
    rw [ih]
    cases a <;> cases b <;> simp [s1δ, st1]

theorem vm_s1_run (T : List (Option Bool)) (K : List Cell) :
    Universal.trRun s1δ (fun _ => []) () (T.map Sum.inl ++ K.map Sum.inr) =
      T.map Sum.inl ++ (st1 K).map Sum.inr := by
  induction T with
  | nil => exact vm_s1_cert K
  | cons t T ih => exact congrArg (List.cons (Sum.inl t)) ih

theorem vm_zip1 : ∀ A B : List (Option Bool),
    (LTSRone.zipPad (A.map Sum.inl) (B.map Sum.inr : List VG)).any bad1 = false ↔
      B <+: A ∧ ∀ u ∈ A.drop B.length, u ≠ none
  | [], [] => by simp [LTSRone.zipPad]
  | [], b :: B => by simp [LTSRone.zipPad, bad1]
  | a :: A, [] => by
    have ih := vm_zip1 A []
    simp only [List.map_nil, List.nil_prefix, List.length_nil, List.drop_zero, true_and] at ih
    cases a <;> simp [LTSRone.zipPad, bad1, ih]
  | a :: A, b :: B => by
    have ih := vm_zip1 A B
    simp only [List.map_cons, LTSRone.zipPad, List.any_cons, Bool.or_eq_false_iff, ih,
      List.cons_prefix_cons, List.length_cons, List.drop_succ_cons, bad1]
    simp only [Bool.not_eq_false', decide_eq_true_eq, and_assoc]
    exact and_congr_left' eq_comm

theorem vm_V1_iff (x c : List Bool) : ssV1 (x, c) = false ↔
    st1 (ssCells c) <+: ssToks false x ∧
      ∀ u ∈ (ssToks false x).drop (st1 (ssCells c)).length, u ≠ none := by
  unfold ssV1
  rw [vm_pack, vm_s1_run, LTSRone.zipFun, List.any_reverse, vm_filtL, vm_filtR]
  exact vm_zip1 _ _

/-! ### The second test -/

theorem vm_v2_skip (T : List (Option Bool)) (L : List (Option Bool ⊕ Cell)) (σ : V2S) :
    Universal.trRun v2δ v2Fin σ (T.map Sum.inl ++ L) = Universal.trRun v2δ v2Fin σ L := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := σ
    exact ih

theorem vm_V2_eq (x c : List Bool) : ssV2 (x, c) =
    (Universal.trRun v2δ v2Fin v2Init ((ssCells c).map Sum.inr)).any id := by
  unfold ssV2
  rw [vm_pack, vm_v2_skip]

/-! ### The third test -/

theorem vm_s3_skip (T : List (Option Bool)) (L : List (Option Bool ⊕ Cell)) (s : Bool) :
    Universal.trRun s3δ (fun _ => []) s (T.map Sum.inl ++ L) =
      Universal.trRun s3δ (fun _ => []) s L := by
  induction T with
  | nil => rfl
  | cons t T ih => cases s <;> exact ih

theorem vm_s3_step (s : Bool) (c : Cell) (K : List Cell) :
    Universal.trRun s3δ (fun _ => []) s ((c :: K).map Sum.inr) =
      (s3δ s (.inr c)).2 ++ Universal.trRun s3δ (fun _ => []) (s3δ s (.inr c)).1
        (K.map Sum.inr) := rfl

theorem vm_s3_filtL (K : List Cell) : ∀ s : Bool,
    (Universal.trRun s3δ (fun _ => []) s (K.map Sum.inr)).filter Sum.isLeft =
      (sL s K).map Sum.inl := by
  induction K with
  | nil => intro s; rfl
  | cons c K ih =>
    intro s
    obtain ⟨a, b, q, r⟩ := c
    rw [vm_s3_step, List.filter_append, ih]
    cases a <;> cases b <;> cases s <;> rfl

theorem vm_s3_filtR (K : List Cell) : ∀ s : Bool,
    (Universal.trRun s3δ (fun _ => []) s (K.map Sum.inr)).filter (fun g => !Sum.isLeft g) =
      (sR s K).map Sum.inr := by
  induction K with
  | nil => intro s; rfl
  | cons c K ih =>
    intro s
    obtain ⟨a, b, q, r⟩ := c
    rw [vm_s3_step, List.filter_append, ih]
    cases a <;> cases b <;> cases s <;> rfl

theorem vm_zip3 : ∀ A B : List (Option Bool),
    (LTSRone.zipPad (A.map Sum.inl) (B.map Sum.inr : List VG)).any bad3 = false ↔ B <+: A
  | [], [] => by simp [LTSRone.zipPad]
  | [], b :: B => by simp [LTSRone.zipPad, bad3]
  | a :: A, [] => by
    have ih := vm_zip3 A []
    simp only [List.map_nil, List.nil_prefix, iff_true] at ih
    simp [LTSRone.zipPad, bad3, ih]
  | a :: A, b :: B => by
    have ih := vm_zip3 A B
    simp only [List.map_cons, LTSRone.zipPad, List.any_cons, Bool.or_eq_false_iff, ih,
      List.cons_prefix_cons, bad3]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact and_congr_left' eq_comm

theorem vm_V3_iff (x c : List Bool) : ssV3 (x, c) = false ↔
    sR true (ssCells c) <+: sL true (ssCells c) := by
  unfold ssV3
  rw [vm_pack, vm_s3_skip, LTSRone.zipFun, List.any_reverse, vm_s3_filtL, vm_s3_filtR]
  exact vm_zip3 _ _

/-! ### The verifier -/

/-- The verifier computes the three pure tests on the tokens of the instance
and the cells of the certificate. -/
theorem ssV_iff (x c : List Bool) :
    ssV (x, c) = true ↔ vOK (ssToks false x) (ssCells c) := by
  show ((!ssV1 (x, c) && !ssV2 (x, c)) && !ssV3 (x, c)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    Bool.not_eq_true', vm_V1_iff, vm_V2_eq, vm_V3_iff]
  exact and_assoc

theorem vm_V1_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool ssV1) :=
  LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp
    ⟨Universal.transducerComputable encodePair pkδ (fun _ => []) (false, none)⟩
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ Cell) → _) s1δ (fun _ => []) ()⟩)
    (LTSRone.zipComputable (Sum.inl none : VG) Sum.isLeft))
    ⟨anyComputableInPolyTime (id : List (Option VG × Option VG) → _) bad1⟩

theorem vm_V2_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool ssV2) :=
  LTSRone.ptComp (LTSRone.ptComp
    ⟨Universal.transducerComputable encodePair pkδ (fun _ => []) (false, none)⟩
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ Cell) → _) v2δ v2Fin v2Init⟩)
    ⟨anyComputableInPolyTime (id : List Bool → _) id⟩

theorem vm_V3_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool ssV3) :=
  LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp
    ⟨Universal.transducerComputable encodePair pkδ (fun _ => []) (false, none)⟩
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ Cell) → _) s3δ (fun _ => []) true⟩)
    (LTSRone.zipComputable (Sum.inl none : VG) Sum.isLeft))
    ⟨anyComputableInPolyTime (id : List (Option VG × Option VG) → _) bad3⟩

/-- The verifier is computable in polynomial time. -/
theorem ssV_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool ssV) := by
  obtain ⟨h1⟩ := vm_V1_computable
  obtain ⟨h2⟩ := vm_V2_computable
  obtain ⟨h3⟩ := vm_V3_computable
  exact ⟨bothComputableInPolyTime (fun a b : Bool => a && !b)
    (bothComputableInPolyTime (fun a b : Bool => !a && !b) h1 h2) h3⟩

/-! ### Sanity checks -/

example : ssPack ([true, false, true, false, false], [true, false, true, true, false]) =
    [.inl (some false), .inl (some true), .inl none, .inr (true, false, true, true)] := by
  decide +kernel

example : st1 (ssCells [true, true, false, false, false, true, false, false,
    false, false, true, false]) = [some true, none] := by decide +kernel

example : sL true [(true, true, false, false), (false, false, true, false),
    (true, false, true, true)] = [some true, none, some true] := by decide +kernel

example : sR true [(true, true, false, false), (false, false, true, false),
    (true, false, true, true)] = [some true] := by decide +kernel

end SSum

end

/-! ## Part 5. Soundness of the three tests -/

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### Soundness of the pure tests of the verifier -/

/-- The second test finds no error on the cells `K`, from the state `σ`. -/
def vs_ok (σ : V2S) (K : List Cell) : Prop :=
  (Universal.trRun v2δ v2Fin σ (K.map Sum.inr)).any id = false

/-- The bits of the real positions of a row. -/
def vs_real : List Cell → List Bool
  | [] => []
  | c :: ρ => if c.1 then c.2.1 :: vs_real ρ else vs_real ρ

/-- The number bits of a row, a padding position counting as `false`. -/
def vs_num (ρ : List Cell) : List Bool := ρ.map fun c => c.1 && c.2.1

/-- The `q` bits of a row. -/
def vs_q (ρ : List Cell) : List Bool := ρ.map fun c => c.2.2.1

/-- The `r` bits of a row. -/
def vs_r (ρ : List Cell) : List Bool := ρ.map fun c => c.2.2.2

/-- The cells of a list of rows, each with the two free bits of its
separator. -/
def vs_flat : List (List Cell × Bool × Bool) → List Cell
  | [] => []
  | p :: L => p.1 ++ (false, false, p.2.1, p.2.2) :: vs_flat L

/-- No cell of the row is a separator. -/
def vs_ns (ρ : List Cell) : Prop := ∀ c ∈ ρ, (c.1 || c.2.1) = true

theorem vs_ns_cons {c : Cell} {ρ : List Cell} (h : vs_ns (c :: ρ)) :
    (c.1 || c.2.1) = true ∧ vs_ns ρ :=
  ⟨h c (by simp), fun d hd => h d (by simp [hd])⟩

theorem vs_ok_nil (σ : V2S) : vs_ok σ [] ↔ (v2Fin σ).any id = false := Iff.rfl

theorem vs_ok_cons (σ : V2S) (c : Cell) (K : List Cell) :
    vs_ok σ (c :: K) ↔ (v2δ σ (.inr c)).2.any id = false ∧ vs_ok (v2δ σ (.inr c)).1 K := by
  show ((v2δ σ (.inr c)).2 ++ _).any id = false ↔ _
  rw [List.any_append, Bool.or_eq_false_iff]
  rfl

theorem vs_ok_sep (row0 s cy pd zc zl st q r : Bool) (K : List Cell) :
    vs_ok (row0, s, cy, pd, zc, zl, st) ((false, false, q, r) :: K) ↔
      cy = false ∧ vs_ok (false, q, false, false, true, zc, true) K := by
  rw [vs_ok_cons]
  cases cy <;> simp [v2δ]

theorem vs_ok_row0 (s cy pd zc zl st a b q r : Bool) (K : List Cell) (hab : (a || b) = true) :
    vs_ok (true, s, cy, pd, zc, zl, st) ((a, b, q, r) :: K) ↔
      (pd && a) = false ∧ vs_ok (true, s, false, pd || !a, zc && !(a && b), zl, false) K := by
  rw [vs_ok_cons]
  cases a <;> cases b <;> cases pd <;> simp_all [v2δ]

theorem vs_ok_rowS (s cy pd zc zl st a b q r : Bool) (K : List Cell) (hab : (a || b) = true) :
    vs_ok (false, s, cy, pd, zc, zl, st) ((a, b, q, r) :: K) ↔
      ((pd && a) = false ∧ q = xor (xor r (s && (a && b))) cy) ∧
        vs_ok (false, s, (r && (s && (a && b))) || (r && cy) || ((s && (a && b)) && cy),
          pd || !a, zc && !r, zl, false) K := by
  rw [vs_ok_cons]
  cases a <;> cases b <;> cases pd <;> simp_all [v2δ]

/-! #### Bit lists -/

theorem vs_bitsVal_false (l : List Bool) (h : ∀ b ∈ l, b = false) : bitsVal l = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : b = false := h b (by simp)
    have := ih fun c hc => h c (by simp [hc])
    simp [bitsVal, hb, this]

theorem vs_real_pad (ρ : List Cell) (h : ∀ c ∈ ρ, c.1 = false) : vs_real ρ = [] := by
  induction ρ with
  | nil => rfl
  | cons c ρ ih =>
    have hc : c.1 = false := h c (by simp)
    simp [vs_real, hc, ih fun d hd => h d (by simp [hd])]

theorem vs_num_pad (ρ : List Cell) (h : ∀ c ∈ ρ, c.1 = false) : bitsVal (vs_num ρ) = 0 := by
  apply vs_bitsVal_false
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  simp [h c hc]

theorem vs_prefix_key (a b : List Bool) (u v : List (Option Bool))
    (h : a.map some ++ none :: u <+: b.map some ++ none :: v) : a = b ∧ u <+: v := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, (List.cons_prefix_cons.1 h).2⟩
    | cons y b => simpa using (List.cons_prefix_cons.1 h).1
  | cons x a ih =>
    cases b with
    | nil => simpa using (List.cons_prefix_cons.1 h).1
    | cons y b =>
      have h' := List.cons_prefix_cons.1 h
      obtain ⟨h1, h2⟩ := ih b h'.2
      have hxy : x = y := by simpa using h'.1
      exact ⟨by rw [hxy, h1], h2⟩

/-! #### The streams on a row -/

theorem vs_st1_row (ρ : List Cell) (hρ : vs_ns ρ) (q r : Bool) (K : List Cell) :
    st1 (ρ ++ (false, false, q, r) :: K) = (vs_real ρ).map some ++ none :: st1 K := by
  induction ρ with
  | nil => simp [st1, vs_real]
  | cons c ρ ih =>
    obtain ⟨hc, hρ'⟩ := vs_ns_cons hρ
    have ih' := ih hρ'
    obtain ⟨a, b, q', r'⟩ := c
    simp only [st1] at ih' ⊢
    cases a <;> cases b <;> simp_all [vs_real]

theorem vs_sL_row0 (ρ : List Cell) (hρ : vs_ns ρ) (q r : Bool) (K : List Cell) :
    sL true (ρ ++ (false, false, q, r) :: K) = (vs_num ρ).map some ++ none :: sL false K := by
  induction ρ with
  | nil => simp [sL, vs_num]
  | cons c ρ ih =>
    obtain ⟨hc, hρ'⟩ := vs_ns_cons hρ
    have ih' := ih hρ'
    obtain ⟨a, b, q', r'⟩ := c
    cases a <;> cases b <;> simp_all [sL, vs_num]

theorem vs_sL_row (ρ : List Cell) (hρ : vs_ns ρ) (q r : Bool) (K : List Cell) :
    sL false (ρ ++ (false, false, q, r) :: K) = (vs_r ρ).map some ++ none :: sL false K := by
  induction ρ with
  | nil => simp [sL, vs_r]
  | cons c ρ ih =>
    obtain ⟨hc, hρ'⟩ := vs_ns_cons hρ
    have ih' := ih hρ'
    obtain ⟨a, b, q', r'⟩ := c
    cases a <;> cases b <;> simp_all [sL, vs_r]

theorem vs_sR_row0 (ρ : List Cell) (hρ : vs_ns ρ) (q r : Bool) (K : List Cell) :
    sR true (ρ ++ (false, false, q, r) :: K) = sR false K := by
  induction ρ with
  | nil => simp [sR]
  | cons c ρ ih =>
    obtain ⟨hc, hρ'⟩ := vs_ns_cons hρ
    have ih' := ih hρ'
    obtain ⟨a, b, q', r'⟩ := c
    cases a <;> cases b <;> simp_all [sR]

theorem vs_sR_row (ρ : List Cell) (hρ : vs_ns ρ) (q r : Bool) (K : List Cell) :
    sR false (ρ ++ (false, false, q, r) :: K) = (vs_q ρ).map some ++ none :: sR false K := by
  induction ρ with
  | nil => simp [sR, vs_q]
  | cons c ρ ih =>
    obtain ⟨hc, hρ'⟩ := vs_ns_cons hρ
    have ih' := ih hρ'
    obtain ⟨a, b, q', r'⟩ := c
    cases a <;> cases b <;> simp_all [sR, vs_q]

/-! #### The second test on a row -/

/-- The first row: the padding comes last, and the flag handed on says
whether the number is zero. -/
theorem vs_v2_row0 (ρ : List Cell) (hρ : vs_ns ρ) (q r : Bool) (K : List Cell)
    (s cy pd zc zl st : Bool)
    (h : vs_ok (true, s, cy, pd, zc, zl, st) (ρ ++ (false, false, q, r) :: K)) :
    (pd = true → ∀ c ∈ ρ, c.1 = false) ∧ bitsVal (vs_num ρ) = bitsVal (vs_real ρ) ∧
      ∃ z, (z = true → zc = true ∧ bitsVal (vs_num ρ) = 0) ∧
        vs_ok (false, q, false, false, true, z, true) K := by
  induction ρ generalizing cy pd zc st with
  | nil =>
    refine ⟨by simp, rfl, zc, fun hz => ⟨hz, rfl⟩, ?_⟩
    exact ((vs_ok_sep _ _ _ _ _ _ _ _ _ _).1 h).2
  | cons c ρ ih =>
    obtain ⟨hc, hρ'⟩ := vs_ns_cons hρ
    obtain ⟨a, b, q', r'⟩ := c
    obtain ⟨h1, h2⟩ := (vs_ok_row0 _ _ _ _ _ _ _ _ _ _ _ hc).1 h
    obtain ⟨i1, i2, z, i3, i4⟩ := ih hρ' _ _ _ _ h2
    cases a with
    | true =>
      have hpd : pd = false := by simpa using h1
      subst hpd
      refine ⟨by simp, ?_, z, ?_, i4⟩
      · simp only [vs_num, vs_real, List.map_cons, bitsVal, Bool.true_and, ite_true] at i2 ⊢
        rw [i2]
      · intro hz
        obtain ⟨j1, j2⟩ := i3 hz
        have hz' : zc = true ∧ b = false := by simpa using j1
        simp only [vs_num, List.map_cons, bitsVal] at j2 ⊢
        simp [hz'.1, hz'.2, j2]
    | false =>
      have hall : ∀ c ∈ ρ, c.1 = false := i1 (by simp)
      have hn := vs_num_pad ρ hall
      refine ⟨fun _ d hd => ?_, ?_, z, ?_, i4⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · rfl
        · exact hall d hd
      · have hr := vs_real_pad ρ hall
        simp only [vs_num, List.map_cons, bitsVal] at hn ⊢
        simp [vs_real, hr, bitsVal, hn]
      · intro hz
        obtain ⟨j1, -⟩ := i3 hz
        have hz' : zc = true := by simpa using j1
        simp only [vs_num, List.map_cons, bitsVal] at hn ⊢
        simp [hz', hn]

/-- A later row: the padding comes last, `q = r + s x` with the carries, and
the flag handed on says whether `r` is zero. -/
theorem vs_v2_row (ρ : List Cell) (hρ : vs_ns ρ) (q r : Bool) (K : List Cell)
    (s cy pd zc zl st : Bool)
    (h : vs_ok (false, s, cy, pd, zc, zl, st) (ρ ++ (false, false, q, r) :: K)) :
    (pd = true → ∀ c ∈ ρ, c.1 = false) ∧ bitsVal (vs_num ρ) = bitsVal (vs_real ρ) ∧
      bitsVal (vs_q ρ) = bitsVal (vs_r ρ) + (if s then bitsVal (vs_num ρ) else 0) +
        (if cy then 1 else 0) ∧
      ∃ z, (z = true → zc = true ∧ bitsVal (vs_r ρ) = 0) ∧
        vs_ok (false, q, false, false, true, z, true) K := by
  induction ρ generalizing cy pd zc st with
  | nil =>
    obtain ⟨h1, h2⟩ := (vs_ok_sep _ _ _ _ _ _ _ _ _ _).1 h
    refine ⟨by simp, rfl, ?_, zc, fun hz => ⟨hz, rfl⟩, h2⟩
    subst h1
    cases s <;> simp [vs_q, vs_r, vs_num, bitsVal]
  | cons c ρ ih =>
    obtain ⟨hc, hρ'⟩ := vs_ns_cons hρ
    obtain ⟨a, b, q', r'⟩ := c
    obtain ⟨⟨h1, hq⟩, h2⟩ := (vs_ok_rowS _ _ _ _ _ _ _ _ _ _ _ hc).1 h
    obtain ⟨i1, i2, i5, z, i3, i4⟩ := ih hρ' _ _ _ _ h2
    have hz : z = true → zc = true ∧ bitsVal (vs_r ((a, b, q', r') :: ρ)) = 0 := by
      intro hz
      obtain ⟨j1, j2⟩ := i3 hz
      have hz' : zc = true ∧ r' = false := by simpa using j1
      simp only [vs_r, List.map_cons, bitsVal] at j2 ⊢
      simp [hz'.1, hz'.2, j2]
    have hsum : bitsVal (vs_q ((a, b, q', r') :: ρ)) = bitsVal (vs_r ((a, b, q', r') :: ρ)) +
        (if s then bitsVal (vs_num ((a, b, q', r') :: ρ)) else 0) + (if cy then 1 else 0) := by
      simp only [vs_q, vs_r, vs_num, List.map_cons, bitsVal] at i5 ⊢
      rw [i5, hq]
      cases s <;> cases r' <;> cases cy <;> cases a <;> cases b <;> simp <;> omega
    cases a with
    | true =>
      have hpd : pd = false := by simpa using h1
      subst hpd
      refine ⟨by simp, ?_, hsum, z, hz, i4⟩
      simp only [vs_num, vs_real, List.map_cons, bitsVal, Bool.true_and, ite_true] at i2 ⊢
      rw [i2]
    | false =>
      have hall : ∀ c ∈ ρ, c.1 = false := i1 (by simp)
      have hn := vs_num_pad ρ hall
      refine ⟨fun _ d hd => ?_, ?_, hsum, z, hz, i4⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · rfl
        · exact hall d hd
      · have hr := vs_real_pad ρ hall
        simp only [vs_num, List.map_cons, bitsVal] at hn ⊢
        simp [vs_real, hr, bitsVal, hn]

/-! #### The row structure of an accepted certificate -/

theorem vs_ok_tail (t : List Cell) (ht : vs_ns t) (hne : t ≠ []) (σ : V2S) : ¬ vs_ok σ t := by
  induction t generalizing σ with
  | nil => exact absurd rfl hne
  | cons c t ih =>
    obtain ⟨hc, ht'⟩ := vs_ns_cons ht
    intro h
    cases t with
    | nil =>
      obtain ⟨a, b, q, r⟩ := c
      obtain ⟨row0, s, cy, pd, zc, zl, st⟩ := σ
      have h2 := ((vs_ok_cons _ _ _).1 h).2
      rw [vs_ok_nil] at h2
      cases a <;> cases b <;> cases row0 <;> simp_all [v2δ, v2Fin]
    | cons d t => exact ih ht' (by simp) _ ((vs_ok_cons _ _ _).1 h).2

theorem vs_ok_append_tail (A t : List Cell) (ht : vs_ns t) (hne : t ≠ []) (σ : V2S) :
    ¬ vs_ok σ (A ++ t) := by
  induction A generalizing σ with
  | nil => exact vs_ok_tail t ht hne σ
  | cons c A ih => exact fun h => ih _ ((vs_ok_cons _ _ _).1 h).2

theorem vs_parse (K : List Cell) :
    ∃ L t, (∀ p ∈ L, vs_ns p.1) ∧ vs_ns t ∧ K = vs_flat L ++ t := by
  induction K with
  | nil => exact ⟨[], [], by simp, by simp [vs_ns], rfl⟩
  | cons c K ih =>
    obtain ⟨L, t, hL, ht, rfl⟩ := ih
    obtain ⟨a, b, q, r⟩ := c
    by_cases hc : (a || b) = true
    · cases L with
      | nil =>
        refine ⟨[], (a, b, q, r) :: t, by simp, ?_, by simp [vs_flat]⟩
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hc
        · exact ht d hd
      | cons p L =>
        refine ⟨((a, b, q, r) :: p.1, p.2) :: L, t, ?_, ht, by simp [vs_flat]⟩
        intro p' hp'
        rcases List.mem_cons.1 hp' with rfl | hp'
        · intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact hc
          · exact hL p (by simp) d hd
        · exact hL p' (by simp [hp'])
    · have hab : a = false ∧ b = false := by simpa using hc
      obtain ⟨rfl, rfl⟩ := hab
      exact ⟨([], q, r) :: L, t, by
        intro p' hp'
        rcases List.mem_cons.1 hp' with rfl | hp'
        · simp [vs_ns]
        · exact hL p' hp', ht, by simp [vs_flat]⟩

theorem vs_rows (K : List Cell) (σ : V2S) (h : vs_ok σ K) :
    ∃ L, (∀ p ∈ L, vs_ns p.1) ∧ K = vs_flat L := by
  obtain ⟨L, t, hL, ht, rfl⟩ := vs_parse K
  by_cases hne : t = []
  · exact ⟨L, hL, by simp [hne]⟩
  · exact absurd h (vs_ok_append_tail _ t ht hne σ)

/-! #### The rows of the instance -/

theorem vs_grp_row (bs cur : List Bool) (l : List (Option Bool)) :
    ssGrp cur (bs.map some ++ none :: l) = (cur ++ bs) :: ssGrp [] l := by
  induction bs generalizing cur with
  | nil => simp [ssGrp]
  | cons b bs ih => simp [ssGrp, ih]

theorem vs_grp_rest (l : List (Option Bool)) (h : ∀ u ∈ l, u ≠ none) (cur : List Bool) :
    ssGrp cur l = [] := by
  induction l generalizing cur with
  | nil => rfl
  | cons u l ih =>
    cases u with
    | none => exact absurd rfl (h none (by simp))
    | some b => exact ih (fun v hv => h v (by simp [hv])) _

theorem vs_grp_flat (L : List (List Cell × Bool × Bool)) (hL : ∀ p ∈ L, vs_ns p.1)
    (l : List (Option Bool)) (h : ∀ u ∈ l, u ≠ none) :
    ssGrp [] (st1 (vs_flat L) ++ l) = L.map fun p => vs_real p.1 := by
  induction L with
  | nil => simpa [vs_flat, st1] using vs_grp_rest l h []
  | cons p L ih =>
    have := ih fun p' hp' => hL p' (by simp [hp'])
    rw [vs_flat, vs_st1_row _ (hL p (by simp)), List.append_assoc, List.cons_append,
      vs_grp_row, this]
    simp

/-! #### The sum -/

theorem vs_chain (L : List (List Cell × Bool × Bool)) (hL : ∀ p ∈ L, vs_ns p.1)
    (s z : Bool) (P : List Bool) (hz : z = true → bitsVal P = 0)
    (h2 : vs_ok (false, s, false, false, true, z, true) (vs_flat L))
    (h3 : sR false (vs_flat L) <+: P.map some ++ none :: sL false (vs_flat L)) :
    HasSub (L.map fun p => bitsVal (vs_real p.1)) (bitsVal P) := by
  induction L generalizing s z P with
  | nil =>
    refine ⟨[], List.Sublist.slnil, ?_⟩
    have : z = true := by
      rw [vs_flat, vs_ok_nil] at h2
      simpa [v2Fin] using h2
    simp [hz this]
  | cons p L ih =>
    have hp := hL p (by simp)
    rw [vs_flat] at h2 h3
    obtain ⟨-, i2, i5, z', i3, i4⟩ := vs_v2_row _ hp _ _ _ _ _ _ _ _ _ h2
    rw [vs_sR_row _ hp, vs_sL_row _ hp] at h3
    obtain ⟨hQ, h3'⟩ := vs_prefix_key _ _ _ _ h3
    obtain ⟨ys, hys, hsum⟩ := ih (fun p' hp' => hL p' (by simp [hp'])) _ z' (vs_r p.1)
      (fun h => (i3 h).2) i4 h3'
    rw [hQ, i2] at i5
    cases s with
    | false =>
      refine ⟨ys, by simpa using hys.cons _, ?_⟩
      simp at i5
      omega
    | true =>
      refine ⟨bitsVal (vs_real p.1) :: ys, by simpa using hys, ?_⟩
      simp at i5 ⊢
      omega

theorem vOK_sound (T : List (Option Bool)) (K : List Cell) (h : vOK T K) :
    HasSub ((ssGrp [] T).map bitsVal).tail (((ssGrp [] T).map bitsVal).headD 0) := by
  obtain ⟨⟨h1, h1'⟩, h2, h3⟩ := h
  obtain ⟨L, hL, rfl⟩ := vs_rows K v2Init h2
  obtain ⟨l, rfl⟩ := h1
  rw [List.drop_left] at h1'
  rw [vs_grp_flat L hL l h1']
  cases L with
  | nil => exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons p L =>
    have hp := hL p (by simp)
    rw [vs_flat] at h2 h3
    obtain ⟨-, i2, z, i3, i4⟩ := vs_v2_row0 _ hp _ _ _ _ _ _ _ _ _ h2
    rw [vs_sR_row0 _ hp, vs_sL_row0 _ hp] at h3
    have := vs_chain L (fun p' hp' => hL p' (by simp [hp'])) _ z (vs_num p.1)
      (fun h => (i3 h).2) i4 h3
    rw [i2] at this
    simpa [Function.comp_def] using this

end SSum

end

/-! ## Part 6. The honest certificate passes the three tests -/

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### Completeness of the pure tests: the honest certificate -/

/-! #### Cells and bits -/

theorem ssCells_cellBits (K : List Cell) : ssCells (K.flatMap cellBits) = K := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    obtain ⟨a, b, q, r⟩ := c
    show ssCells (a :: b :: q :: r :: K.flatMap cellBits) = _
    simp [ssCells, ih]

theorem cellBits_length (K : List Cell) : (K.flatMap cellBits).length = 4 * K.length := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [cellBits, List.length_cons, List.length_nil]
    omega

/-! #### The body of a row, one position at a time -/

theorem vc_body_zero (x : List Bool) (q r : ℕ) : certBody 0 x q r = [] := rfl

theorem vc_body_nil (W : ℕ) (q r : ℕ) :
    certBody (W + 1) [] q r =
      (false, true, q.testBit 0, r.testBit 0) :: certBody W [] (q / 2) (r / 2) := by
  simp [certBody, List.range_succ_eq_map, Nat.testBit_succ]

theorem vc_body_cons (W : ℕ) (b : Bool) (x : List Bool) (q r : ℕ) :
    certBody (W + 1) (b :: x) q r =
      (true, b, q.testBit 0, r.testBit 0) :: certBody W x (q / 2) (r / 2) := by
  simp [certBody, List.range_succ_eq_map, Nat.testBit_succ]

theorem vc_body_length (W : ℕ) (x : List Bool) (q r : ℕ) : (certBody W x q r).length = W := by
  simp [certBody]

theorem vc_rows_length (W : ℕ) (l : List (List Bool × Bool)) :
    (certRows W l).length = l.length * (W + 1) := by
  induction l with
  | nil => simp [certRows]
  | cons p l ih =>
    simp only [certRows, List.length_append, List.length_cons, vc_body_length, ih]
    ring

theorem vc_cells_length (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool)) :
    (certCells W r0 l).length = (l.length + 1) * (W + 1) := by
  simp only [certCells, List.length_append, List.length_cons, vc_body_length, vc_rows_length]
  ring

/-! #### The first test -/

/-- The tokens spelled by a list of rows. -/
def vc_spell (R : List (List Bool)) : List (Option Bool) :=
  R.flatMap fun x => x.map some ++ [none]

theorem vc_st1_append (K K' : List Cell) : st1 (K ++ K') = st1 K ++ st1 K' := by
  simp [st1]

theorem vc_st1_body : ∀ (W : ℕ) (x : List Bool) (q r : ℕ), x.length ≤ W →
    st1 (certBody W x q r) = x.map some := by
  intro W
  induction W with
  | zero =>
    intro x q r h
    have : x = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rfl
  | succ W ih =>
    intro x q r h
    cases x with
    | nil =>
      rw [vc_body_nil]
      have := ih [] (q / 2) (r / 2) (by simp)
      simpa [st1] using this
    | cons b x =>
      rw [vc_body_cons]
      have := ih x (q / 2) (r / 2) (by simpa using h)
      simpa [st1] using this

theorem vc_st1_rows (W : ℕ) : ∀ l : List (List Bool × Bool), (∀ p ∈ l, p.1.length ≤ W) →
    st1 (certRows W l) = vc_spell (l.map Prod.fst) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p l ih =>
    intro h
    have h1 := vc_st1_body W p.1 ((if p.2 then bitsVal p.1 else 0) + selSum l) (selSum l)
      (h p (by simp))
    have h2 := ih (fun p' hp' => h p' (by simp [hp']))
    have h3 : st1 ((false, false, nextSel l, false) :: certRows W l) =
        none :: st1 (certRows W l) := rfl
    simp only [certRows, vc_st1_append, h1, h3, h2, vc_spell, List.map_cons, List.flatMap_cons,
      List.append_assoc, List.cons_append, List.nil_append]

theorem vc_st1_cells (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool))
    (h0 : r0.length ≤ W) (h : ∀ p ∈ l, p.1.length ≤ W) :
    st1 (certCells W r0 l) = vc_spell (r0 :: l.map Prod.fst) := by
  have h1 := vc_st1_body W r0 0 0 h0
  have h3 : st1 ((false, false, nextSel l, false) :: certRows W l) =
      none :: st1 (certRows W l) := rfl
  simp only [certCells, vc_st1_append, h1, h3, vc_st1_rows W l h, vc_spell, List.flatMap_cons,
    List.append_assoc, List.cons_append, List.nil_append]

/-- The tokens are the complete rows, each with its end, and then bits. -/
theorem vc_toks : ∀ (T : List (Option Bool)) (cur : List Bool),
    ∃ tl : List (Option Bool), (∀ u ∈ tl, u ≠ none) ∧
      cur.map some ++ T = vc_spell (ssGrp cur T) ++ tl := by
  intro T
  induction T with
  | nil =>
    intro cur
    refine ⟨cur.map some, ?_, by simp [ssGrp, vc_spell]⟩
    intro u hu
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hu
    simp
  | cons t T ih =>
    intro cur
    cases t with
    | none =>
      obtain ⟨tl, h1, h2⟩ := ih []
      refine ⟨tl, h1, ?_⟩
      simp only [List.map_nil, List.nil_append] at h2
      rw [ssGrp]
      show _ = (cur.map some ++ [none]) ++ vc_spell (ssGrp [] T) ++ tl
      rw [List.append_assoc, ← h2]
      simp
    | some b =>
      obtain ⟨tl, h1, h2⟩ := ih (cur ++ [b])
      refine ⟨tl, h1, ?_⟩
      rw [ssGrp, ← h2]
      simp

theorem vc_grp_len : ∀ (T : List (Option Bool)) (cur : List Bool),
    ∀ x ∈ ssGrp cur T, x.length ≤ cur.length + T.length := by
  intro T
  induction T with
  | nil => intro cur x hx; simp [ssGrp] at hx
  | cons t T ih =>
    intro cur x hx
    cases t with
    | none =>
      rw [ssGrp, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · have := ih [] x hx
        simp only [List.length_nil, List.length_cons] at this ⊢
        omega
    | some b =>
      rw [ssGrp] at hx
      have := ih (cur ++ [b]) x hx
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega

theorem vc_grp_count : ∀ (T : List (Option Bool)) (cur : List Bool),
    (ssGrp cur T).length ≤ T.length := by
  intro T
  induction T with
  | nil => intro cur; simp [ssGrp]
  | cons t T ih =>
    intro cur
    cases t with
    | none =>
      have := ih []
      simp only [ssGrp, List.length_cons]
      omega
    | some b =>
      have := ih (cur ++ [b])
      simp only [ssGrp, List.length_cons]
      omega

/-! #### The second test -/

theorem vc_step_sep (row0 s cy pd zc zl st q r : Bool) (K : List Cell) :
    Universal.trRun v2δ v2Fin (row0, s, cy, pd, zc, zl, st)
        (((false, false, q, r) :: K).map Sum.inr) =
      (if cy then [true] else []) ++
        Universal.trRun v2δ v2Fin (false, q, false, false, true, zc, true) (K.map Sum.inr) :=
  rfl

theorem vc_step0_pad (s cy pd zc zl st q r : Bool) (K : List Cell) :
    Universal.trRun v2δ v2Fin (true, s, cy, pd, zc, zl, st)
        (((false, true, q, r) :: K).map Sum.inr) =
      Universal.trRun v2δ v2Fin (true, s, false, true, zc, zl, false) (K.map Sum.inr) := by
  show (v2δ _ _).2 ++ Universal.trRun v2δ v2Fin (v2δ _ _).1 _ = _
  simp [v2δ]

theorem vc_step0_real (s cy zc zl st b q r : Bool) (K : List Cell) :
    Universal.trRun v2δ v2Fin (true, s, cy, false, zc, zl, st)
        (((true, b, q, r) :: K).map Sum.inr) =
      Universal.trRun v2δ v2Fin (true, s, false, false, zc && !b, zl, false)
        (K.map Sum.inr) := by
  show (v2δ _ _).2 ++ Universal.trRun v2δ v2Fin (v2δ _ _).1 _ = _
  simp [v2δ]

theorem vc_step_pad (s cy pd zc zl st q r : Bool) (K : List Cell)
    (h : q = xor r cy) :
    Universal.trRun v2δ v2Fin (false, s, cy, pd, zc, zl, st)
        (((false, true, q, r) :: K).map Sum.inr) =
      Universal.trRun v2δ v2Fin (false, s, r && cy, true, zc && !r, zl, false)
        (K.map Sum.inr) := by
  show (v2δ _ _).2 ++ Universal.trRun v2δ v2Fin (v2δ _ _).1 _ = _
  simp [v2δ, h]

theorem vc_step_real (s cy zc zl st b q r : Bool) (K : List Cell)
    (h : q = xor (xor r (s && b)) cy) :
    Universal.trRun v2δ v2Fin (false, s, cy, false, zc, zl, st)
        (((true, b, q, r) :: K).map Sum.inr) =
      Universal.trRun v2δ v2Fin
        (false, s, (r && (s && b)) || (r && cy) || ((s && b) && cy), false, zc && !r, zl, false)
        (K.map Sum.inr) := by
  show (v2δ _ _).2 ++ Universal.trRun v2δ v2Fin (v2δ _ _).1 _ = _
  simp [v2δ, h]

/-- The first row writes nothing; the zero flag survives a row of zeros. -/
theorem vc_row0 (s zl : Bool) : ∀ (W : ℕ) (x : List Bool) (q r : ℕ) (pd zc st : Bool)
    (rest : List Cell), (pd = true → x = []) →
    ∃ pd' zc' st', Universal.trRun v2δ v2Fin (true, s, false, pd, zc, zl, st)
        ((certBody W x q r ++ rest).map Sum.inr) =
      Universal.trRun v2δ v2Fin (true, s, false, pd', zc', zl, st') (rest.map Sum.inr) ∧
      ((∀ b ∈ x, b = false) → zc' = zc) := by
  intro W
  induction W with
  | zero =>
    intro x q r pd zc st rest _
    exact ⟨pd, zc, st, rfl, fun _ => rfl⟩
  | succ W ih =>
    intro x q r pd zc st rest hpd
    cases x with
    | nil =>
      obtain ⟨pd', zc', st', h1, h2⟩ :=
        ih [] (q / 2) (r / 2) true zc false rest (fun _ => rfl)
      refine ⟨pd', zc', st', ?_, h2⟩
      rw [vc_body_nil, List.cons_append, vc_step0_pad, h1]
    | cons b x =>
      have hp : pd = false := by
        cases pd
        · rfl
        · exact absurd (hpd rfl) (by simp)
      subst hp
      obtain ⟨pd', zc', st', h1, h2⟩ :=
        ih x (q / 2) (r / 2) false (zc && !b) false rest (by simp)
      refine ⟨pd', zc', st', ?_, ?_⟩
      · rw [vc_body_cons, List.cons_append, vc_step0_real, h1]
      · intro hb
        rw [h2 (fun b' hb' => hb b' (by simp [hb']))]
        simp [hb b (by simp)]

/-- One position of the addition. -/
theorem vc_add_bit (q r v : ℕ) (cy : Bool) (h : q = r + v + (if cy then 1 else 0)) :
    q.testBit 0 = xor (xor (r.testBit 0) (v.testBit 0)) cy ∧
      q / 2 = r / 2 + v / 2 +
        (if ((r.testBit 0 && v.testBit 0) || (r.testBit 0 && cy) || (v.testBit 0 && cy)) = true
          then 1 else 0) := by
  subst h
  simp only [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;>
    cases cy
  all_goals
    constructor
    · simp [Nat.add_mod, hr, hv]
    · simp [hr, hv]
      omega

/-- A row after the first: the addition writes nothing and leaves no carry. -/
theorem vc_adder (s zl : Bool) : ∀ (W : ℕ) (x : List Bool) (q r : ℕ) (cy pd zc st : Bool)
    (rest : List Cell), (pd = true → x = []) → x.length ≤ W →
    q = r + (if s then bitsVal x else 0) + (if cy then 1 else 0) →
    ∃ cy' pd' zc' st', Universal.trRun v2δ v2Fin (false, s, cy, pd, zc, zl, st)
        ((certBody W x q r ++ rest).map Sum.inr) =
      Universal.trRun v2δ v2Fin (false, s, cy', pd', zc', zl, st') (rest.map Sum.inr) ∧
      (q < 2 ^ W → cy' = false) ∧ (r = 0 → zc' = zc) := by
  intro W
  induction W with
  | zero =>
    intro x q r cy pd zc st rest _ hx hq
    refine ⟨cy, pd, zc, st, rfl, ?_, fun _ => rfl⟩
    intro h
    cases cy
    · rfl
    · simp at hq h
      omega
  | succ W ih =>
    intro x q r cy pd zc st rest hpd hx hq
    cases x with
    | nil =>
      have hq' : q = r + 0 + (if cy then 1 else 0) := by simpa [bitsVal] using hq
      obtain ⟨hb, hd⟩ := vc_add_bit q r 0 cy hq'
      obtain ⟨cy', pd', zc', st', h1, h2, h3⟩ :=
        ih [] (q / 2) (r / 2) (r.testBit 0 && cy) true (zc && !r.testBit 0) false rest
          (fun _ => rfl) (by simp) (by simpa [bitsVal] using hd)
      refine ⟨cy', pd', zc', st', ?_, ?_, ?_⟩
      · rw [vc_body_nil, List.cons_append, vc_step_pad _ _ _ _ _ _ _ _ _ (by simpa using hb), h1]
      · intro h
        exact h2 (by rw [pow_succ] at h; omega)
      · intro h
        rw [h3 (by omega)]
        simp [h]
    | cons b x =>
      have hp : pd = false := by
        cases pd
        · rfl
        · exact absurd (hpd rfl) (by simp)
      subst hp
      have hv0 : (if s then bitsVal (b :: x) else 0).testBit 0 = (s && b) := by
        cases s <;> cases b <;> simp [bitsVal, Nat.testBit_zero]
      have hv1 : (if s then bitsVal (b :: x) else 0) / 2 = if s then bitsVal x else 0 := by
        cases s <;> cases b <;> first | (simp [bitsVal]; done) | (simp [bitsVal]; omega)
      obtain ⟨hb, hd⟩ := vc_add_bit q r _ cy hq
      rw [hv0] at hb hd
      rw [hv1] at hd
      obtain ⟨cy', pd', zc', st', h1, h2, h3⟩ :=
        ih x (q / 2) (r / 2) ((r.testBit 0 && (s && b)) || (r.testBit 0 && cy) || ((s && b) && cy))
          false (zc && !r.testBit 0) false rest (by simp) (by simpa using hx) hd
      refine ⟨cy', pd', zc', st', ?_, ?_, ?_⟩
      · rw [vc_body_cons, List.cons_append, vc_step_real _ _ _ _ _ _ _ _ _ hb, h1]
      · intro h
        exact h2 (by rw [pow_succ] at h; omega)
      · intro h
        rw [h3 (by omega)]
        simp [h]

theorem vc_selSum_le (p : List Bool × Bool) (l : List (List Bool × Bool)) :
    selSum l ≤ selSum (p :: l) := by
  simp [selSum]

/-- The rows after the first pass the second test. -/
theorem vc_v2_rows (W : ℕ) : ∀ (l : List (List Bool × Bool)) (zc0 : Bool),
    selSum l < 2 ^ W → (∀ p ∈ l, p.1.length ≤ W) → (l = [] → zc0 = true) →
    Universal.trRun v2δ v2Fin (false, nextSel l, false, false, true, zc0, true)
      ((certRows W l).map Sum.inr) = [] := by
  intro l
  induction l with
  | nil =>
    intro zc0 _ _ h
    rw [h rfl]
    rfl
  | cons p l ih =>
    intro zc0 hs hl _
    obtain ⟨cy', pd', zc', st', h1, h2, h3⟩ :=
      vc_adder p.2 zc0 W p.1 ((if p.2 then bitsVal p.1 else 0) + selSum l) (selSum l) false false
        true true ((false, false, nextSel l, false) :: certRows W l) (by simp) (hl p (by simp))
        (by simp; omega)
    have hc : cy' = false := h2 hs
    subst hc
    have h4 := ih zc' (lt_of_le_of_lt (vc_selSum_le p l) hs) (fun p' hp' => hl p' (by simp [hp']))
      (fun e => h3 (by rw [e]; rfl))
    show Universal.trRun v2δ v2Fin (false, p.2, false, false, true, zc0, true)
      ((certBody W p.1 ((if p.2 then bitsVal p.1 else 0) + selSum l) (selSum l) ++
        (false, false, nextSel l, false) :: certRows W l).map Sum.inr) = []
    rw [h1, vc_step_sep, h4]
    rfl

theorem vc_bitsVal_zero : ∀ x : List Bool, bitsVal x = 0 → ∀ b ∈ x, b = false := by
  intro x
  induction x with
  | nil => intro _ b hb; simp at hb
  | cons a x ih =>
    intro h b hb
    simp only [bitsVal] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · cases b
      · rfl
      · simp at h
    · exact ih (by omega) b hb

theorem vc_bitsVal_lt : ∀ x : List Bool, bitsVal x < 2 ^ x.length := by
  intro x
  induction x with
  | nil => simp [bitsVal]
  | cons a x ih =>
    simp only [bitsVal, List.length_cons, pow_succ]
    split <;> omega

/-- The honest certificate passes the second test. -/
theorem vc_v2_cells (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool))
    (h0 : r0.length ≤ W) (hl : ∀ p ∈ l, p.1.length ≤ W) (hs : bitsVal r0 = selSum l) :
    Universal.trRun v2δ v2Fin v2Init ((certCells W r0 l).map Sum.inr) = [] := by
  obtain ⟨pd', zc', st', h1, h2⟩ :=
    vc_row0 false true W r0 0 0 false true true
      ((false, false, nextSel l, false) :: certRows W l) (by simp)
  have hlt : selSum l < 2 ^ W :=
    hs ▸ lt_of_lt_of_le (vc_bitsVal_lt r0) (Nat.pow_le_pow_right (by omega) h0)
  have h4 := vc_v2_rows W l zc' hlt hl
    (fun e => h2 (vc_bitsVal_zero r0 (by rw [hs, e]; rfl)))
  show Universal.trRun v2δ v2Fin (true, false, false, false, true, true, true)
    ((certBody W r0 0 0 ++ (false, false, nextSel l, false) :: certRows W l).map Sum.inr) = []
  rw [h1, vc_step_sep, h4]
  rfl

/-! #### The third test -/

/-- The `W` lowest bits of a number as symbols of the third test. -/
def vc_bits : ℕ → ℕ → List (Option Bool)
  | 0, _ => []
  | W + 1, n => some (n.testBit 0) :: vc_bits W (n / 2)

theorem vc_sL0_body : ∀ (W : ℕ) (x : List Bool) (q r : ℕ) (rest : List Cell),
    sL true (certBody W x q r ++ rest) = vc_bits W (bitsVal x) ++ sL true rest := by
  intro W
  induction W with
  | zero => intro x q r rest; rfl
  | succ W ih =>
    intro x q r rest
    cases x with
    | nil =>
      rw [vc_body_nil, List.cons_append]
      have := ih [] (q / 2) (r / 2) rest
      simp only [bitsVal] at this
      simp [sL, vc_bits, bitsVal, this]
    | cons b x =>
      rw [vc_body_cons, List.cons_append]
      have e1 : (bitsVal (b :: x)).testBit 0 = b := by
        cases b <;> simp [bitsVal, Nat.testBit_zero]
      have e2 : bitsVal (b :: x) / 2 = bitsVal x := by
        cases b <;> first | (simp [bitsVal]; done) | (simp [bitsVal]; omega)
      simp [sL, vc_bits, e1, e2, ih]

theorem vc_sR0_body : ∀ (W : ℕ) (x : List Bool) (q r : ℕ) (rest : List Cell),
    sR true (certBody W x q r ++ rest) = sR true rest := by
  intro W
  induction W with
  | zero => intro x q r rest; rfl
  | succ W ih =>
    intro x q r rest
    cases x with
    | nil =>
      rw [vc_body_nil, List.cons_append]
      simp [sR, ih]
    | cons b x =>
      rw [vc_body_cons, List.cons_append]
      simp [sR, ih]

theorem vc_sL_body : ∀ (W : ℕ) (x : List Bool) (q r : ℕ) (rest : List Cell),
    sL false (certBody W x q r ++ rest) = vc_bits W r ++ sL false rest := by
  intro W
  induction W with
  | zero => intro x q r rest; rfl
  | succ W ih =>
    intro x q r rest
    cases x with
    | nil =>
      rw [vc_body_nil, List.cons_append]
      simp [sL, vc_bits, ih]
    | cons b x =>
      rw [vc_body_cons, List.cons_append]
      simp [sL, vc_bits, ih]

theorem vc_sR_body : ∀ (W : ℕ) (x : List Bool) (q r : ℕ) (rest : List Cell),
    sR false (certBody W x q r ++ rest) = vc_bits W q ++ sR false rest := by
  intro W
  induction W with
  | zero => intro x q r rest; rfl
  | succ W ih =>
    intro x q r rest
    cases x with
    | nil =>
      rw [vc_body_nil, List.cons_append]
      simp [sR, vc_bits, ih]
    | cons b x =>
      rw [vc_body_cons, List.cons_append]
      simp [sR, vc_bits, ih]

theorem vc_v3_rows (W : ℕ) : ∀ l : List (List Bool × Bool),
    sR false (certRows W l) <+: vc_bits W (selSum l) ++ none :: sL false (certRows W l) := by
  intro l
  induction l with
  | nil => exact List.nil_prefix
  | cons p l ih =>
    have e1 : sR false ((false, false, nextSel l, false) :: certRows W l) =
        none :: sR false (certRows W l) := rfl
    have e2 : sL false ((false, false, nextSel l, false) :: certRows W l) =
        none :: sL false (certRows W l) := rfl
    simp only [certRows, vc_sR_body, vc_sL_body, e1, e2, selSum]
    rw [List.prefix_append_right_inj, List.prefix_cons_inj]
    exact ih

/-- The honest certificate passes the third test. -/
theorem vc_v3_cells (W : ℕ) (r0 : List Bool) (l : List (List Bool × Bool))
    (hs : bitsVal r0 = selSum l) :
    sR true (certCells W r0 l) <+: sL true (certCells W r0 l) := by
  have e1 : sR true ((false, false, nextSel l, false) :: certRows W l) =
      sR false (certRows W l) := rfl
  have e2 : sL true ((false, false, nextSel l, false) :: certRows W l) =
      none :: sL false (certRows W l) := rfl
  simp only [certCells, vc_sR0_body, vc_sL0_body, e1, e2, hs]
  exact vc_v3_rows W l

/-! #### The selection -/

theorem vc_sel : ∀ (R : List (List Bool)) (ys : List ℕ), ys.Sublist (R.map bitsVal) →
    ∃ l : List (List Bool × Bool), l.map Prod.fst = R ∧ selSum l = ys.sum := by
  intro R
  induction R with
  | nil =>
    intro ys h
    have : ys = [] := by simpa using h
    subst this
    exact ⟨[], rfl, rfl⟩
  | cons x R ih =>
    intro ys h
    rw [List.map_cons, List.sublist_cons_iff] at h
    rcases h with h | ⟨ys', rfl, h⟩
    · obtain ⟨l, h1, h2⟩ := ih ys h
      exact ⟨(x, false) :: l, by simp [h1], by simp [selSum, h2]⟩
    · obtain ⟨l, h1, h2⟩ := ih ys' h
      exact ⟨(x, true) :: l, by simp [h1], by simp [selSum, h2]⟩

/-- The honest certificate passes the three tests. -/
theorem vc_cells_ok (T : List (Option Bool)) (W : ℕ) (r0 : List Bool)
    (l : List (List Bool × Bool)) (hT : ssGrp [] T = r0 :: l.map Prod.fst)
    (h0 : r0.length ≤ W) (hl : ∀ p ∈ l, p.1.length ≤ W) (hs : bitsVal r0 = selSum l) :
    vOK T (certCells W r0 l) := by
  obtain ⟨tl, ht1, ht2⟩ := vc_toks T []
  rw [hT, ← vc_st1_cells W r0 l h0 hl] at ht2
  simp only [List.map_nil, List.nil_append] at ht2
  refine ⟨⟨⟨tl, ht2.symm⟩, ?_⟩, ?_, vc_v3_cells W r0 l hs⟩
  · rw [ht2, List.drop_left]
    exact ht1
  · rw [vc_v2_cells W r0 l h0 hl hs]
    rfl

/-- Completeness of the three tests: a yes-instance has a certificate of at
most quadratic length that passes them. -/
theorem vOK_complete (T : List (Option Bool))
    (h : HasSub ((ssGrp [] T).map bitsVal).tail (((ssGrp [] T).map bitsVal).headD 0)) :
    ∃ K : List Cell, K.length ≤ (T.length + 1) * (T.length + 1) ∧ vOK T K := by
  rcases hG : ssGrp [] T with _ | ⟨r0, R⟩
  · refine ⟨[], by simp, ?_⟩
    obtain ⟨tl, ht1, ht2⟩ := vc_toks T []
    rw [hG] at ht2
    simp only [List.map_nil, List.nil_append, vc_spell, List.flatMap_nil] at ht2
    subst ht2
    exact ⟨⟨List.nil_prefix, by simpa [st1] using ht1⟩, rfl, List.nil_prefix⟩
  · rw [hG] at h
    obtain ⟨ys, hy1, hy2⟩ := h
    simp only [List.map_cons, List.tail_cons, List.headD_cons] at hy1 hy2
    obtain ⟨l, hl1, hl2⟩ := vc_sel R ys hy1
    have hlen := vc_grp_len T []
    rw [hG] at hlen
    have hcount := vc_grp_count T []
    rw [hG] at hcount
    have hll : l.length = R.length := by rw [← hl1, List.length_map]
    refine ⟨certCells T.length r0 l, ?_, ?_⟩
    · rw [vc_cells_length]
      simp only [List.length_cons] at hcount
      exact Nat.mul_le_mul (by omega) le_rfl
    · refine vc_cells_ok T T.length r0 l (by rw [hG, hl1]) ?_ ?_ (by rw [hl2, hy2])
      · simpa using hlen r0 (by simp)
      · intro p hp
        have : p.1 ∈ R := by rw [← hl1]; exact List.mem_map_of_mem hp
        simpa using hlen p.1 (by simp [this])

/-! #### Sanity -/

example : vc_bits 3 5 = [some true, some false, some true] := by decide +kernel

example : (Universal.trRun v2δ v2Fin v2Init
    ((certCells 4 [false, false, true, true] [([true, true], false), ([true, false, true], true),
      ([true, true, true], true)]).map Sum.inr)) = [] := by decide +kernel

end SSum

end

/-! ## Part 7. The reader and the round -/

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### The reader of the reduction -/

/-- The state of the reader for a mode of the tokeniser. -/
def rmSt : Mode → RS
  | .tok => .tok
  | .sign => .sign
  | .run _ _ => .run

/-- The units of the current run already written. -/
def rmPre : Mode → ℕ
  | .run s k => litEl (s, k) + 2
  | _ => 0

/-- The lengths of the junk runs: the unfinished literal at the end. -/
def rmJ : Mode → List Bool → List ℕ
  | .run s k, [] => [litEl (s, k) + 2]
  | _, [] => []
  | .tok, false :: w => rmJ .tok w
  | .tok, true :: w => rmJ .sign w
  | .sign, s :: w => rmJ (.run s 0) w
  | .run s k, true :: w => rmJ (.run s (k + 1)) w
  | .run _ _, false :: w => rmJ .tok w

/-- The run of a token. -/
def rmTk : Tok → RT × ℕ
  | some l => (.lit, litEl l + 2)
  | none => (.cl, 0)

/-- The runs of the formula part: the tokens and the junk runs. -/
def rmRuns (md : Mode) (w : List Bool) : List (RT × ℕ) :=
  (toks md w).map rmTk ++ (rmJ md w).map fun n => (RT.junk, n)

/-- The reader. -/
abbrev rmRd (s : RS) (x : List (Option Bool)) : List (Option (Lt RT)) :=
  Universal.trRun rdδ rdFin s x

theorem rm_wd_one (g : RT) (n : ℕ) (Rs : List (RT × ℕ)) :
    wd ((g, n) :: Rs) = List.replicate n Lt.u ++ Lt.e g :: wd Rs := by
  simp [wd]

theorem rm_rd_toks (w : List Bool) : ∀ md : Mode,
    List.replicate (rmPre md) Lt.u ++ (rmRd (rmSt md) (w.map some)).filterMap id =
        wd (rmRuns md w) ∧
      (rmRd (rmSt md) (w.map some)).countP Option.isNone = 0 := by
  induction w with
  | nil =>
    intro md
    cases md with
    | tok => exact ⟨rfl, rfl⟩
    | sign => exact ⟨rfl, rfl⟩
    | run s k =>
      refine ⟨?_, rfl⟩
      show _ ++ [Lt.e RT.junk] = wd [(RT.junk, litEl (s, k) + 2)]
      rw [rm_wd_one]
      rfl
  | cons b w ih =>
    intro md
    cases md with
    | tok =>
      cases b with
      | false =>
        have h : rmRd .tok ((false :: w).map some) =
            some (Lt.e RT.cl) :: rmRd .tok (w.map some) := rfl
        have e : rmRuns .tok (false :: w) = (RT.cl, 0) :: rmRuns .tok w := rfl
        obtain ⟨i1, i2⟩ := ih .tok
        show _ ++ (rmRd .tok ((false :: w).map some)).filterMap id = _ ∧
          (rmRd .tok ((false :: w).map some)).countP Option.isNone = 0
        rw [h, e, rm_wd_one, ← i1]
        refine ⟨rfl, ?_⟩
        rw [List.countP_cons]
        exact i2
      | true =>
        have h : rmRd .tok ((true :: w).map some) = rmRd .sign (w.map some) := rfl
        have e : rmRuns .tok (true :: w) = rmRuns .sign w := rfl
        show _ ++ (rmRd .tok ((true :: w).map some)).filterMap id = _ ∧
          (rmRd .tok ((true :: w).map some)).countP Option.isNone = 0
        rw [h, e]
        exact ih .sign
    | sign =>
      have h : rmRd .sign ((b :: w).map some) =
          List.replicate (rmPre (.run b 0)) (some Lt.u) ++ rmRd .run (w.map some) := by
        cases b <;> rfl
      have e : rmRuns .sign (b :: w) = rmRuns (.run b 0) w := by
        cases b <;> rfl
      obtain ⟨i1, i2⟩ := ih (.run b 0)
      show _ ++ (rmRd .sign ((b :: w).map some)).filterMap id = _ ∧
        (rmRd .sign ((b :: w).map some)).countP Option.isNone = 0
      rw [h, e, ← i1]
      refine ⟨?_, ?_⟩
      · simp [rmPre, rmSt]
      · rw [List.countP_append]
        simp only [rmSt] at i2
        rw [i2]
        simp
    | run s k =>
      cases b with
      | false =>
        have h : rmRd .run ((false :: w).map some) =
            some (Lt.e RT.lit) :: rmRd .tok (w.map some) := rfl
        have e : rmRuns (.run s k) (false :: w) = (RT.lit, litEl (s, k) + 2) :: rmRuns .tok w :=
          rfl
        obtain ⟨i1, i2⟩ := ih .tok
        show _ ++ (rmRd .run ((false :: w).map some)).filterMap id = _ ∧
          (rmRd .run ((false :: w).map some)).countP Option.isNone = 0
        rw [h, e, rm_wd_one, ← i1]
        refine ⟨rfl, ?_⟩
        rw [List.countP_cons]
        exact i2
      | true =>
        have h : rmRd .run ((true :: w).map some) =
            some Lt.u :: some Lt.u :: rmRd .run (w.map some) := rfl
        have e : rmRuns (.run s k) (true :: w) = rmRuns (.run s (k + 1)) w := rfl
        obtain ⟨i1, i2⟩ := ih (.run s (k + 1))
        show _ ++ (rmRd .run ((true :: w).map some)).filterMap id = _ ∧
          (rmRd .run ((true :: w).map some)).countP Option.isNone = 0
        rw [h, e, ← i1]
        refine ⟨?_, ?_⟩
        · have hp : rmPre (.run s (k + 1)) = rmPre (.run s k) + 2 := by
            simp only [rmPre, litEl]
            omega
          rw [hp, List.replicate_add]
          simp [rmSt, List.replicate_succ]
        · simp only [rmSt] at i2
          simp [i2]

theorem rm_rd_pad (n : ℕ) (x : List (Option Bool)) :
    rmRd .pad (List.replicate n none ++ x) =
      (List.replicate n rdPad).flatten ++ rmRd .pad x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show rdPad ++ rmRd .pad (List.replicate n none ++ x) = _
    rw [ih, List.replicate_succ, List.flatten_cons, List.append_assoc]

theorem rm_rd_pad_tok (w : List Bool) :
    rmRd .pad (w.map some) = some (Lt.e RT.lam) :: rmRd .tok (w.map some) := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

theorem rm_pad_letters (n : ℕ) :
    ((List.replicate n rdPad).flatten.filterMap id = List.replicate (2 * n) Lt.u) ∧
      (List.replicate n rdPad).flatten.countP Option.isNone = 2 * n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    rw [List.replicate_succ, List.flatten_cons, List.filterMap_append, List.countP_append, i1,
      i2]
    refine ⟨?_, ?_⟩
    · rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      rfl
    · have : List.countP Option.isNone rdPad = 2 := rfl
      omega

/-- The reader on a padded bitstring `w`, with `L = |w| + 1`: the word of the
runs and `2 L + 3` marks. -/
theorem rm_reader (w : List Bool) :
    (rmRd .init (ssPad w)).filterMap id =
        wd ((RT.z, 0) :: (RT.lam, 2 * (w.length + 1) + 2) :: rmRuns .tok w) ∧
      (rmRd .init (ssPad w)).countP Option.isNone = 2 * (w.length + 1) + 3 := by
  have h : rmRd .init (ssPad w) = rdPre ++ (rdPad ++ ((List.replicate w.length rdPad).flatten ++
      some (Lt.e RT.lam) :: rmRd .tok (w.map some))) := by
    show rdPre ++ rdPad ++ rmRd .pad (List.replicate w.length none ++ w.map some) = _
    rw [rm_rd_pad, rm_rd_pad_tok, List.append_assoc]
  obtain ⟨i1, i2⟩ := rm_rd_toks w .tok
  obtain ⟨p1, p2⟩ := rm_pad_letters w.length
  have i1' : (rmRd .tok (w.map some)).filterMap id = wd (rmRuns .tok w) := i1
  have i2' : (rmRd .tok (w.map some)).countP Option.isNone = 0 := i2
  rw [h]
  refine ⟨?_, ?_⟩
  · rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, p1,
      List.filterMap_cons_some (f := id) rfl, i1', rm_wd_one, rm_wd_one,
      show 2 * (w.length + 1) + 2 = 2 * w.length + 1 + 1 + 1 + 1 by ring]
    rfl
  · rw [List.countP_append, List.countP_append, List.countP_append, p2, List.countP_cons, i2']
    have e1 : List.countP Option.isNone rdPre = 3 := rfl
    have e2 : List.countP Option.isNone rdPad = 2 := rfl
    rw [e1, e2]
    simp
    omega

/-! ### The round -/

/-- The run of a token in the copy `i`. -/
def rmTr (i : ℕ) : Tok → Option (RT × Fin 4) × ℕ
  | some l => (some (.lit, cls (i + 1 - (litEl l + 2))), litEl l + 2)
  | none => (some (.cl, cls (i + 1 - 0)), 0)

/-- A junk run in the copy `i`. -/
def rmJr (i : ℕ) (n : ℕ) : Option (RT × Fin 4) × ℕ := (some (.junk, cls (i + 1 - n)), n)

/-- The runs of the copy `i`. -/
def rmCp (L : ℕ) (T : List Tok) (J : List ℕ) (i : ℕ) : List (Option (RT × Fin 4) × ℕ) :=
  (some (RT.z, cls (i + 1 - 0)), 0) :: (some (RT.lam, cls (i + 1 - (2 * L + 2))), 2 * L + 2) ::
    (none, i) :: (T.map (rmTr i) ++ J.map (rmJr i))

theorem rm_fm_tok (i : ℕ) (T : List Tok) :
    ((T.map rmTk).flatMap fun r => (some (r.1, cls (i + 1 - r.2)), r.2) ::
      (if selR r.1 then [((none : Option (RT × Fin 4)), i)] else [])) = T.map (rmTr i) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    cases t <;> rfl

theorem rm_fm_junk (i : ℕ) (J : List ℕ) :
    ((J.map fun n => (RT.junk, n)).flatMap fun r => (some (r.1, cls (i + 1 - r.2)), r.2) ::
      (if selR r.1 then [((none : Option (RT × Fin 4)), i)] else [])) = J.map (rmJr i) := by
  induction J with
  | nil => rfl
  | cons t T ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

theorem rm_rnd (L m : ℕ) (T : List Tok) (J : List ℕ) :
    rnd m selR ((RT.z, 0) :: (RT.lam, 2 * L + 2) ::
      (T.map rmTk ++ J.map fun n => (RT.junk, n))) = (List.range m).flatMap (rmCp L T J) := by
  unfold rnd
  congr 1
  funext i
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, rm_fm_tok, rm_fm_junk]
  rfl

theorem rm_tk_false (md : Mode) (w : List Bool) : ∀ r ∈ (RT.lam, 2 * (w.length + 1) + 2) ::
    rmRuns md w, tkR r.1 = false := by
  intro r hr
  simp only [rmRuns, List.mem_cons, List.mem_append, List.mem_map] at hr
  rcases hr with rfl | ⟨t, -, rfl⟩ | ⟨n, -, rfl⟩
  · rfl
  · cases t <;> rfl
  · rfl

/-- The letters of the word given to the writer. -/
theorem rm_round (w : List Bool) :
    (roundF tkR selR (rmRd .init (ssPad w))).filterMap id =
      wd ((List.range (2 * (w.length + 1) + 3)).flatMap
        (rmCp (w.length + 1) (toks .tok w) (rmJ .tok w))) := by
  obtain ⟨h1, h2⟩ := rm_reader w
  obtain ⟨a1, -⟩ := round_spec tkR selR _ (2 * (w.length + 1) + 3) RT.z _ h1 h2 rfl
    (rm_tk_false .tok w)
  rw [a1]
  exact congrArg wd (rm_rnd _ _ _ _)

end SSum

end

/-! ## Part 8. The writer -/

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### The writer of the reduction -/

/-- The input letters of the writer. -/
abbrev rmA : Type := Option (Lt (Option (RT × Fin 4)))

/-- The run of the writer. -/
abbrev rmW (s : WS) (z : List rmA) : List AbsI := Universal.trRun wδ (fun _ => []) s z

theorem rm_none (s : WS) : wδ s none = (s, []) := by
  obtain ⟨m, a, mt, w⟩ := s
  cases m <;> rfl

theorem rm_filter (z : List rmA) (s : WS) : rmW s z = rmW s ((z.filterMap id).map some) := by
  induction z generalizing s with
  | nil => rfl
  | cons a z ih =>
    cases a with
    | none =>
      show (wδ s none).2 ++ rmW (wδ s none).1 z = _
      rw [rm_none]
      exact ih s
    | some a =>
      show (wδ s (some a)).2 ++ rmW (wδ s (some a)).1 z =
        (wδ s (some a)).2 ++ rmW (wδ s (some a)).1 ((z.filterMap id).map some)
      rw [ih]

theorem rm_unit (m : WM) (a mt : Fin 4) (w : Fin 5) (h : m ≠ .litB) (h' : m ≠ .tgtB)
    (rest : List rmA) : rmW (m, a, mt, w) (some Lt.u :: rest) = rmW (m, a, mt, w) rest := by
  cases m
  case litB => exact absurd rfl h
  case tgtB => exact absurd rfl h'
  all_goals rfl

theorem rm_units (m : WM) (a mt : Fin 4) (w : Fin 5) (h : m ≠ .litB) (h' : m ≠ .tgtB) (x : ℕ)
    (rest : List rmA) :
    rmW (m, a, mt, w) (List.replicate x (some Lt.u) ++ rest) = rmW (m, a, mt, w) rest := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [List.replicate_succ, List.cons_append, rm_unit m a mt w h h', ih]

theorem rm_ejunk (s : WS) (r : Fin 4) (rest : List rmA) :
    rmW s (some (Lt.e (some (RT.junk, r))) :: rest) = rmW s rest := by
  obtain ⟨m, a, mt, w⟩ := s
  cases m <;> rfl

theorem rm_junk (m : WM) (a mt : Fin 4) (w : Fin 5) (h : m ≠ .litB) (h' : m ≠ .tgtB) (i : ℕ)
    (rest : List rmA) : ∀ J : List ℕ,
    rmW (m, a, mt, w) ((wd (J.map (rmJr i))).map some ++ rest) = rmW (m, a, mt, w) rest := by
  intro J
  induction J with
  | nil => rfl
  | cons n J ih =>
    rw [List.map_cons]
    unfold rmJr
    rw [wr_wd_cons, rm_units m a mt w h h', rm_ejunk]
    exact ih

theorem rm_z (s : WS) (r : Fin 4) (rest : List rmA) :
    rmW s (some (Lt.e (some (RT.z, r))) :: rest) =
      rmW (if r.val = 1 then .cnt else if r.val = 2 then .slk else .two, 0, 0, 0) rest := by
  obtain ⟨m, a, mt, w⟩ := s
  cases m <;> rfl

/-! #### The modes without memory -/

/-- The instructions written at the end of a clause. -/
def rmB : WM → List AbsI
  | .cnt => [.tick, .tick, .tick]
  | .slk => [.down, .down, .down] ++ ((wSep ++ wLit (rdig 1) ++ [.emitC]) ++
      (wSep ++ wLit (rdig 2) ++ [.emitC]))
  | .tgtC => wLit (rdig 4)
  | _ => []

theorem rm_stab_toks (m : WM) (hm : m = .cnt ∨ m = .slk ∨ m = .tgtC) (a mt : Fin 4)
    (w : Fin 5) (i : ℕ) (rest : List rmA) : ∀ (T : List Tok) (cur : Clause),
    rmW (m, a, mt, w) ((wd (T.map (rmTr i))).map some ++ rest) =
      ((grp cur T).flatMap fun _ => rmB m) ++ rmW (m, a, mt, w) rest := by
  have h1 : m ≠ .litB := by rcases hm with rfl | rfl | rfl <;> decide
  have h2 : m ≠ .tgtB := by rcases hm with rfl | rfl | rfl <;> decide
  intro T
  induction T with
  | nil =>
    intro cur
    rfl
  | cons t T ih =>
    intro cur
    cases t with
    | none =>
      have e : ∀ (r : Fin 4) (X : List rmA),
          rmW (m, a, mt, w) (some (Lt.e (some (RT.cl, r))) :: X) =
            rmB m ++ rmW (m, a, mt, w) X := by
        intro r X
        rcases hm with rfl | rfl | rfl <;> rfl
      rw [List.map_cons]
      show rmW _ ((wd ((some (RT.cl, cls (i + 1 - 0)), 0) :: _)).map some ++ rest) =
        (List.flatMap (fun _ => rmB m) (cur :: grp [] T)) ++ _
      rw [wr_wd_cons, List.replicate_zero, List.nil_append, e, ih [], List.flatMap_cons,
        List.append_assoc]
    | some l =>
      have e : ∀ (r : Fin 4) (X : List rmA),
          rmW (m, a, mt, w) (some (Lt.e (some (RT.lit, r))) :: X) = rmW (m, a, mt, w) X := by
        intro r X
        rcases hm with rfl | rfl | rfl <;> rfl
      rw [List.map_cons]
      show rmW _ ((wd ((some (RT.lit, cls (i + 1 - (litEl l + 2))), litEl l + 2) :: _)).map some
        ++ rest) = (List.flatMap (fun _ => rmB m) (grp (cur ++ [l]) T)) ++ _
      rw [wr_wd_cons, rm_units m a mt w h1 h2, e, ih (cur ++ [l])]

theorem rm_stab_head (m : WM) (hm : m = .cnt ∨ m = .slk) (a mt : Fin 4) (w : Fin 5)
    (r : Fin 4) (x y : ℕ) (rest : List rmA) :
    rmW (m, a, mt, w) (List.replicate x (some Lt.u) ++ some (Lt.e (some (RT.lam, r))) ::
      (List.replicate y (some Lt.u) ++ some (Lt.e none) :: rest)) = rmW (m, a, mt, w) rest := by
  have h1 : m ≠ .litB := by rcases hm with rfl | rfl <;> decide
  have h2 : m ≠ .tgtB := by rcases hm with rfl | rfl <;> decide
  have e1 : ∀ X : List rmA,
      rmW (m, a, mt, w) (some (Lt.e (some (RT.lam, r))) :: X) = rmW (m, a, mt, w) X := by
    intro X
    rcases hm with rfl | rfl <;> rfl
  have e2 : ∀ X : List rmA,
      rmW (m, a, mt, w) (some (Lt.e none) :: X) = rmW (m, a, mt, w) X := by
    intro X
    rcases hm with rfl | rfl <;> rfl
  rw [rm_units m a mt w h1 h2, e1, rm_units m a mt w h1 h2, e2]

theorem rm_copy0 (L : ℕ) (T : List Tok) (J : List ℕ) (s : WS) (rest : List rmA) :
    rmW s ((wd (rmCp L T J 0)).map some ++ rest) =
      ((grp [] T).flatMap fun _ => rmB .cnt) ++ rmW (.cnt, 0, 0, 0) rest := by
  unfold rmCp
  rw [wr_wd_cons, List.replicate_zero, List.nil_append, wr_wd_cons, wr_wd_cons, wr_wd_append,
    rm_z]
  show rmW (.cnt, 0, 0, 0) _ = _
  rw [rm_stab_head .cnt (Or.inl rfl), rm_stab_toks .cnt (Or.inl rfl) 0 0 0 0 _ T [],
    rm_junk .cnt 0 0 0 (by decide) (by decide)]

theorem rm_copy1 (L : ℕ) (T : List Tok) (J : List ℕ) (s : WS) (rest : List rmA) :
    rmW s ((wd (rmCp L T J 1)).map some ++ rest) =
      ((grp [] T).flatMap fun _ => rmB .slk) ++ rmW (.slk, 0, 0, 0) rest := by
  unfold rmCp
  rw [wr_wd_cons, List.replicate_zero, List.nil_append, wr_wd_cons, wr_wd_cons, wr_wd_append,
    rm_z]
  show rmW (.slk, 0, 0, 0) _ = _
  rw [rm_stab_head .slk (Or.inr rfl), rm_stab_toks .slk (Or.inr (Or.inl rfl)) 0 0 0 1 _ T [],
    rm_junk .slk 0 0 0 (by decide) (by decide)]

/-! #### The later copies -/

/-- The instructions writing the reversed codes of a list of digits. -/
def rmDs (ds : List ℕ) : List AbsI := ds.flatMap fun d => wLit (rdig d)

theorem rm_Ds_cons (d : ℕ) (ds : List ℕ) : rmDs (d :: ds) = wLit (rdig d) ++ rmDs ds := rfl

theorem rm_Ds_append (ds ds' : List ℕ) : rmDs (ds ++ ds') = rmDs ds ++ rmDs ds' :=
  List.flatMap_append

theorem rm_B2 (m : WM) (p : Fin 4 × Fin 5) (d : ℕ)
    (hstep : ∀ X : List rmA,
      rmW (m, 2, p) (some Lt.u :: some Lt.u :: X) = wLit (rdig d) ++ rmW (m, 2, p) X)
    (q : ℕ) (rest : List rmA) :
    rmW (m, 2, p) (List.replicate (2 * q) (some Lt.u) ++ rest) =
      rmDs (List.replicate q d) ++ rmW (m, 2, p) rest := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, List.replicate_succ, List.replicate_succ,
      List.cons_append, List.cons_append, hstep, ih, List.replicate_succ, rm_Ds_cons,
      List.append_assoc]

theorem rm_litB_run (p : Fin 4 × Fin 5) (k : ℕ) (rest : List rmA) :
    rmW (.litB, 0, p) (List.replicate (k + 2) (some Lt.u) ++ some (Lt.e none) :: rest) =
      rmDs (List.replicate (k / 2) 0) ++ rmW (.litC, 0, 0, 0) rest := by
  have hk : k + 2 = 2 * (k / 2) + k % 2 + 1 + 1 := by omega
  rw [hk, List.replicate_succ, List.replicate_succ, List.replicate_add, List.cons_append,
    List.cons_append, List.append_assoc]
  show rmW (.litB, 2, p) _ = _
  rw [rm_B2 .litB p 0 (fun X => rfl)]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h]
    rfl
  · rw [h]
    rfl

theorem rm_tgtB_run (p : Fin 4 × Fin 5) (L : ℕ) (rest : List rmA) :
    rmW (.tgtB, 0, p) (List.replicate (2 * L + 2) (some Lt.u) ++ some (Lt.e none) :: rest) =
      rmDs (List.replicate L 1) ++ rmW (.tgtC, 0, 0, 0) rest := by
  rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
  show rmW (.tgtB, 2, p) _ = _
  rw [rm_B2 .tgtB p 1 (fun X => rfl)]
  rfl

theorem rm_finInc_val {N : ℕ} (j : Fin (N + 1)) : (finInc j).val = min (j.val + 1) N := by
  unfold finInc
  have := j.isLt
  split
  · show j.val + 1 = _
    omega
  · omega

theorem rm_litC_toks (k : ℕ) (rest : List rmA) : ∀ (T : List Tok) (cur : Clause)
    (a mt : Fin 4) (w : Fin 5), mt.val = min (cur.count (elLit k)) 3 →
    w.val = min cur.length 4 →
    ∃ s' : WS, s'.1 = .litC ∧
      rmW (.litC, a, mt, w) ((wd (T.map (rmTr (k + 2)))).map some ++ rest) =
        rmDs ((grp cur T).map (cdig k)) ++ rmW s' rest := by
  intro T
  induction T with
  | nil =>
    intro cur a mt w _ _
    exact ⟨_, rfl, rfl⟩
  | cons t T ih =>
    intro cur a mt w hmt hw
    cases t with
    | none =>
      obtain ⟨s', hs', e⟩ := ih [] a 0 0 rfl rfl
      refine ⟨s', hs', ?_⟩
      rw [List.map_cons]
      show rmW _ ((wd ((some (RT.cl, cls (k + 2 + 1 - 0)), 0) :: _)).map some ++ rest) =
        rmDs (List.map (cdig k) (cur :: grp [] T)) ++ _
      rw [wr_wd_cons, List.replicate_zero, List.nil_append]
      show wLit (rdig (if w.val ≤ 3 then mt.val else 0)) ++ rmW (.litC, a, 0, 0) _ = _
      rw [e, List.map_cons, rm_Ds_cons, List.append_assoc]
      have hd : (if w.val ≤ 3 then mt.val else 0) = cdig k cur := by
        unfold cdig
        have := List.count_le_length (a := elLit k) (l := cur)
        by_cases h : cur.length ≤ 3
        · rw [ite_eq_left h, ite_eq_left (by omega)]
          omega
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [hd]
    | some l =>
      have hr : (cls (k + 2 + 1 - (litEl l + 2))).val = 1 ↔ l = elLit k := by
        rw [DSet.dw_cls]
        constructor
        · intro h
          have h' : litEl l = k := by omega
          rw [← h', elLit_litEl]
        · rintro rfl
          rw [litEl_elLit]
      have hc : (cur ++ [l]).count (elLit k) =
          cur.count (elLit k) + if l = elLit k then 1 else 0 := by
        rw [List.count_append, List.count_singleton]
        simp
      obtain ⟨s', hs', e⟩ := ih (cur ++ [l]) a
        (if (cls (k + 2 + 1 - (litEl l + 2))).val = 1 then finInc mt else mt) (finInc w)
        (by
          rw [hc]
          by_cases h : l = elLit k
          · rw [ite_eq_left (hr.2 h), rm_finInc_val, ite_eq_left h]
            omega
          · rw [ite_eq_right (fun h' => h (hr.1 h')), ite_eq_right h]
            omega)
        (by
          rw [rm_finInc_val, List.length_append, List.length_singleton]
          omega)
      refine ⟨s', hs', ?_⟩
      rw [List.map_cons]
      show rmW _ ((wd ((some (RT.lit, cls (k + 2 + 1 - (litEl l + 2))), litEl l + 2) ::
        _)).map some ++ rest) = rmDs (List.map (cdig k) (grp (cur ++ [l]) T)) ++ _
      rw [wr_wd_cons, rm_units .litC a mt w (by decide) (by decide)]
      exact e

theorem rm_two_lam (a mt : Fin 4) (w : Fin 5) (r : Fin 4) (rest : List rmA) :
    rmW (.two, a, mt, w) (some (Lt.e (some (RT.lam, r))) :: rest) =
      if r.val = 1 then wSep ++ rmW (.tgtB, 0, 0, 0) rest
      else (wSep ++ wLit (rdig 1)) ++ rmW (.litB, 0, 0, 0) rest := by
  fin_cases r <;> rfl

theorem rm_cls3 (k : ℕ) : (cls (k + 2 + 1 - 0)).val = 3 := by
  show min (k + 2 + 1 - 0) 3 = 3
  omega

theorem rm_copy_pre (L : ℕ) (T : List Tok) (J : List ℕ) (k : ℕ) (s : WS) (rest : List rmA) :
    rmW s ((wd (rmCp L T J (k + 2))).map some ++ rest) =
      if k = 2 * L then wSep ++ rmW (.tgtB, 0, 0, 0) (List.replicate (k + 2) (some Lt.u) ++
        some (Lt.e none) :: ((wd (T.map (rmTr (k + 2)))).map some ++
          ((wd (J.map (rmJr (k + 2)))).map some ++ rest)))
      else (wSep ++ wLit (rdig 1)) ++ rmW (.litB, 0, 0, 0) (List.replicate (k + 2) (some Lt.u) ++
        some (Lt.e none) :: ((wd (T.map (rmTr (k + 2)))).map some ++
          ((wd (J.map (rmJr (k + 2)))).map some ++ rest))) := by
  unfold rmCp
  rw [wr_wd_cons, List.replicate_zero, List.nil_append, wr_wd_cons, wr_wd_cons, wr_wd_append,
    rm_z, ite_eq_right (by rw [rm_cls3]; decide), ite_eq_right (by rw [rm_cls3]; decide),
    rm_units .two 0 0 0 (by decide) (by decide), rm_two_lam]
  have hc : (cls (k + 2 + 1 - (2 * L + 2))).val = 1 ↔ k = 2 * L := by
    rw [DSet.dw_cls]
    omega
  simp only [hc]

theorem rm_copy_lit (L : ℕ) (T : List Tok) (J : List ℕ) (k : ℕ) (hk : k ≠ 2 * L) (s : WS)
    (rest : List rmA) :
    ∃ s' : WS, rmW s ((wd (rmCp L T J (k + 2))).map some ++ rest) =
      (wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ (grp [] T).map (cdig k)))) ++
        rmW s' rest := by
  obtain ⟨⟨m, a, mt, w⟩, hs', e⟩ := rm_litC_toks k
    ((wd (J.map (rmJr (k + 2)))).map some ++ rest)
    T [] 0 0 0 rfl rfl
  obtain rfl : m = .litC := hs'
  refine ⟨(.litC, a, mt, w), ?_⟩
  rw [rm_copy_pre, ite_eq_right hk, rm_litB_run, e, rm_junk .litC a mt w (by decide) (by decide),
    rm_Ds_cons, rm_Ds_append]
  simp only [List.append_assoc]

theorem rm_copy_tgt (L : ℕ) (T : List Tok) (J : List ℕ) (s : WS) (rest : List rmA) :
    rmW s ((wd (rmCp L T J (2 * L + 2))).map some ++ rest) =
      (wSep ++ rmDs (List.replicate L 1 ++ (grp [] T).map fun _ => 4)) ++
        rmW (.tgtC, 0, 0, 0) rest := by
  have e : rmDs ((grp [] T).map fun _ => 4) = (grp [] T).flatMap fun _ => rmB .tgtC := by
    unfold rmDs
    rw [List.flatMap_map]
    rfl
  rw [rm_copy_pre, ite_eq_left rfl, rm_tgtB_run,
    rm_stab_toks .tgtC (Or.inr (Or.inr rfl)) 0 0 0 (2 * L + 2) _ T [],
    rm_junk .tgtC 0 0 0 (by decide) (by decide), rm_Ds_append, e]
  simp only [List.append_assoc]

theorem rm_lits (L : ℕ) (T : List Tok) (J : List ℕ) (rest : List rmA) : ∀ I : List ℕ,
    (∀ k ∈ I, k ≠ 2 * L) → ∀ s : WS,
    ∃ s' : WS, rmW s ((wd (I.flatMap fun k => rmCp L T J (k + 2))).map some ++ rest) =
      (I.flatMap fun k =>
        wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ (grp [] T).map (cdig k)))) ++
        rmW s' rest := by
  intro I
  induction I with
  | nil =>
    intro _ s
    exact ⟨s, rfl⟩
  | cons k I ih =>
    intro hI s
    obtain ⟨s1, e1⟩ := rm_copy_lit L T J k (hI k (by simp)) s
      ((wd (I.flatMap fun k => rmCp L T J (k + 2))).map some ++ rest)
    obtain ⟨s2, e2⟩ := ih (fun k hk => hI k (by simp [hk])) s1
    refine ⟨s2, ?_⟩
    rw [List.flatMap_cons, wr_wd_append, e1, e2, List.flatMap_cons]
    simp only [List.append_assoc]

theorem rm_range3 {α : Type} (f : ℕ → List α) (n : ℕ) :
    (List.range (n + 3)).flatMap f =
      f 0 ++ (f 1 ++ ((List.range n).flatMap (fun k => f (k + 2)) ++ f (n + 2))) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.range_succ_eq_map,
    List.flatMap_cons, List.flatMap_map, List.range_succ, List.flatMap_append]
  simp

/-- The instructions written by the writer on the word of all copies. -/
theorem rm_writer (L : ℕ) (T : List Tok) (J : List ℕ) (s : WS) :
    rmW s ((wd ((List.range (2 * L + 3)).flatMap (rmCp L T J))).map some) =
      ((grp [] T).flatMap fun _ => rmB .cnt) ++ (((grp [] T).flatMap fun _ => rmB .slk) ++
        (((List.range (2 * L)).flatMap fun k =>
          wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ (grp [] T).map (cdig k)))) ++
          (wSep ++ rmDs (List.replicate L 1 ++ (grp [] T).map fun _ => 4)))) := by
  obtain ⟨s', e⟩ := rm_lits L T J ((wd (rmCp L T J (2 * L + 2))).map some ++ [])
    (List.range (2 * L)) (fun k hk => by
      have := List.mem_range.1 hk
      omega) (.slk, 0, 0, 0)
  rw [rm_range3, ← List.append_nil (List.map some _), wr_wd_append, wr_wd_append, wr_wd_append,
    rm_copy0, rm_copy1, e, rm_copy_tgt]
  show _ ++ (_ ++ (_ ++ (_ ++ [])))= _
  rw [List.append_nil]

end SSum

end

/-! ## Part 9. The counter machine, the reversal and the specification of the reduction -/

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### The counter machine on the instructions of the writer -/

theorem rm_abs_lit (bs : List Bool) (r : List AbsI) (c t : ℕ) :
    absF (wLit bs ++ r) c t = bs ++ absF r c t := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg (b :: ·) ih

theorem rm_abs_lit' (bs : List Bool) (c t : ℕ) : absF (wLit bs) c t = bs := by
  have h := rm_abs_lit bs [] c t
  rw [List.append_nil] at h
  rw [h]
  exact List.append_nil bs

theorem rm_abs_ticks {α : Type} (C : List α) (r : List AbsI) (t : ℕ) : ∀ c : ℕ,
    absF ((C.flatMap fun _ => rmB .cnt) ++ r) c t = absF r (c + 3 * C.length) t := by
  induction C with
  | nil =>
    intro c
    rfl
  | cons x C ih =>
    intro c
    rw [List.flatMap_cons, List.append_assoc]
    show absF ((List.flatMap (fun _ => rmB .cnt) C) ++ r) (c + 1 + 1 + 1) t = _
    rw [ih, List.length_cons]
    congr 1
    omega

/-- The bits written in the copy `1`: for each clause the reversed codes of
the two slack numbers. -/
def rmSlk : ℕ → List Bool
  | 0 => []
  | n + 1 => false :: false :: (rdig 1 ++ (List.replicate (3 * n) true ++
      (false :: false :: (rdig 2 ++ (List.replicate (3 * n) true ++ rmSlk n)))))

theorem rm_abs_blk (X : List AbsI) (c t : ℕ) :
    absF (rmB .slk ++ X) (c + 1 + 1 + 1) t =
      false :: false :: (rdig 1 ++ (List.replicate c true ++
        (false :: false :: (rdig 2 ++ (List.replicate c true ++ absF X c (t + 1 + 1 + 1)))))) := by
  show false :: false :: absF (wLit (rdig 1) ++ ([AbsI.emitC] ++ (wSep ++ wLit (rdig 2) ++
    [.emitC]) ++ X)) c (t + 1 + 1 + 1) = _
  rw [rm_abs_lit]
  show false :: false :: (rdig 1 ++ (List.replicate c true ++ (false :: false ::
    absF (wLit (rdig 2) ++ ([AbsI.emitC] ++ X)) c (t + 1 + 1 + 1)))) = _
  rw [rm_abs_lit]
  rfl

theorem rm_abs_slk {α : Type} (C : List α) (r : List AbsI) : ∀ t : ℕ,
    absF ((C.flatMap fun _ => rmB .slk) ++ r) (3 * C.length) t =
      rmSlk C.length ++ absF r 0 (t + 3 * C.length) := by
  induction C with
  | nil =>
    intro t
    rfl
  | cons x C ih =>
    intro t
    rw [List.flatMap_cons, List.append_assoc, List.length_cons]
    show absF _ (3 * C.length + 1 + 1 + 1) t = _
    rw [rm_abs_blk, ih]
    show _ = false :: false :: (rdig 1 ++ (List.replicate (3 * C.length) true ++
      (false :: false :: (rdig 2 ++ (List.replicate (3 * C.length) true ++ rmSlk C.length))))) ++ _
    have e : t + 1 + 1 + 1 + 3 * C.length = t + 3 * (C.length + 1) := by omega
    rw [e]
    simp only [List.cons_append, List.append_assoc]

/-! ### Reversed codes of numbers -/

theorem rm_rev_num (ds : List ℕ) :
    (encNum (ds.flatMap dig3)).reverse = false :: false :: ds.reverse.flatMap rdig := by
  rw [encNum, List.reverse_append, List.flatMap_assoc, List.reverse_flatMap]
  rfl

theorem rm_zeros (p : ℕ) : (List.replicate p 0).flatMap rdig = List.replicate (3 * p) true := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show 3 * (p + 1) = 3 * p + 1 + 1 + 1 by ring]
    rfl

theorem rm_num (X Y : List ℕ) (h : X.reverse = Y) :
    wSep ++ rmDs X = wLit (encNum (Y.flatMap dig3)).reverse := by
  subst h
  rw [rm_rev_num, List.reverse_reverse]
  simp [wSep, wLit, rmDs, List.map_flatMap]

theorem rm_slk_step (n : ℕ) :
    rmSlk (n + 1) = (encNum ((List.replicate n 0 ++ [1]).flatMap dig3)).reverse ++
      ((encNum ((List.replicate n 0 ++ [2]).flatMap dig3)).reverse ++ rmSlk n) := by
  rw [rm_rev_num, rm_rev_num, List.reverse_append, List.reverse_append, List.reverse_replicate]
  show _ = false :: false :: (rdig 1 ++ (List.replicate n 0).flatMap rdig) ++
    (false :: false :: (rdig 2 ++ (List.replicate n 0).flatMap rdig) ++ rmSlk n)
  rw [rm_zeros]
  simp only [rmSlk, List.cons_append, List.append_assoc]

theorem rm_slk_rev (n : ℕ) :
    (rmSlk n).reverse = (List.range n).flatMap fun p =>
      encNum ((List.replicate p 0 ++ [2]).flatMap dig3) ++
        encNum ((List.replicate p 0 ++ [1]).flatMap dig3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rm_slk_step, List.range_succ, List.reverse_append, List.reverse_append, ih]
    simp

/-! ### The specification -/

/-- The bits written by the counter machine, before the final reversal. -/
theorem rm_abs_all (L : ℕ) (C : Cnf) :
    absF ((C.flatMap fun _ => rmB .cnt) ++ ((C.flatMap fun _ => rmB .slk) ++
        (((List.range (2 * L)).flatMap fun k =>
          wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ C.map (cdig k)))) ++
          (wSep ++ rmDs (List.replicate L 1 ++ C.map fun _ => 4))))) 0 0 =
      rmSlk C.length ++ (((List.range (2 * L)).flatMap fun k =>
        (encNum ((C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])).flatMap
          dig3)).reverse) ++
        (encNum ((List.replicate C.length 4 ++ List.replicate L 1).flatMap dig3)).reverse) := by
  have e : (((List.range (2 * L)).flatMap fun k =>
      wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ C.map (cdig k)))) ++
      (wSep ++ rmDs (List.replicate L 1 ++ C.map fun _ => 4))) =
      wLit (((List.range (2 * L)).flatMap fun k =>
        (encNum ((C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])).flatMap
          dig3)).reverse) ++
        (encNum ((List.replicate C.length 4 ++ List.replicate L 1).flatMap dig3)).reverse) := by
    have e1 : ∀ k, wSep ++ rmDs (1 :: (List.replicate (k / 2) 0 ++ C.map (cdig k))) =
        wLit (encNum ((C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])).flatMap
          dig3)).reverse := fun k => rm_num _ _ (by simp)
    have e2 : wSep ++ rmDs (List.replicate L 1 ++ C.map fun _ => 4) =
        wLit (encNum ((List.replicate C.length 4 ++ List.replicate L 1).flatMap dig3)).reverse :=
      rm_num _ _ (by simp)
    simp only [e1, e2]
    simp [wLit, List.map_flatMap]
  rw [e, rm_abs_ticks, Nat.zero_add, rm_abs_slk, rm_abs_lit']

theorem rm_final (L : ℕ) (C : Cnf) :
    (rmSlk C.length ++ (((List.range (2 * L)).flatMap fun k =>
        (encNum ((C.reverse.map (cdig k) ++ (List.replicate (k / 2) 0 ++ [1])).flatMap
          dig3)).reverse) ++
        (encNum ((List.replicate C.length 4 ++ List.replicate L 1).flatMap dig3)).reverse)).reverse
      = encRows (redRows L C) := by
  rw [List.reverse_append, List.reverse_append, List.reverse_reverse, rm_slk_rev,
    List.reverse_flatMap]
  simp [-List.map_reverse, encRows, redRows, redDigs, List.flatMap_map, List.flatMap_append,
    List.flatMap_assoc, Function.comp_def]

/-- The reduction machine writes the code of the instance `redRows`, for every
bitstring. -/
theorem ssRed_spec (w : List Bool) :
    ssRed w = encRows (redRows (w.length + 1) (decodeCnf w)) := by
  unfold ssRed
  show (absF (rmW (.cnt, 0, 0, 0) (roundF tkR selR (rmRd .init (ssPad w)))) 0 0).reverse = _
  rw [rm_filter, rm_round, rm_writer]
  show (absF _ 0 0).reverse = encRows (redRows (w.length + 1) (grp [] (toks .tok w)))
  rw [rm_abs_all, rm_final]

/-- The reduction machine is computable in polynomial time. -/
theorem ssRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits ssRed) := by
  obtain ⟨h0⟩ := Universal.padPoly Bool (Polynomial.X + 1)
  have h1 := Universal.transducerComputable (id : List (Option Bool) → List (Option Bool))
    rdδ rdFin .init
  obtain ⟨h2⟩ := round_computable tkR selR
  have h3 := Universal.transducerComputable (id : List rmA → List rmA) wδ (fun _ => [])
    (.cnt, 0, 0, 0)
  obtain ⟨h4⟩ := absComputable
  obtain ⟨h5⟩ := CSat.revComputable Bool
  have h := compComputableInPolyTime (compComputableInPolyTime (compComputableInPolyTime
    (compComputableInPolyTime (compComputableInPolyTime h0 h1) h2) h3) h4) h5
  refine CSat.computable_congr h fun w => ?_
  simp [ssRed, ssPad]

/-! ### Sanity checks -/

end SSum

end

/-! ## Part 10. The assembly -/

section

open Turing Computability

namespace SSum

open CnfS Clq HSet

/-! ### The verifier -/

/-- The verifier is correct, with certificates of length at most
`4 (|x| + 1) ^ 2`. -/
theorem ssV_correct (x : List Bool) :
    x ∈ SubsetSum ↔
      ∃ c : List Bool, c.length ≤ 4 * ((x.length + 1) * (x.length + 1)) ∧ ssV (x, c) = true := by
  constructor
  · intro h
    obtain ⟨K, hK, hv⟩ := vOK_complete (ssToks false x) h
    refine ⟨K.flatMap cellBits, ?_, ?_⟩
    · have h1 := ssToks_length_le false x
      have h2 : (ssToks false x).length + 1 ≤ x.length + 1 := Nat.succ_le_succ h1
      rw [cellBits_length]
      exact Nat.mul_le_mul_left 4 (hK.trans (Nat.mul_le_mul h2 h2))
    · rw [ssV_iff, ssCells_cellBits]
      exact hv
  · rintro ⟨c, -, hc⟩
    exact vOK_sound _ _ ((ssV_iff x c).1 hc)

/-! ### The reduction from 3-SAT -/

/-- The output of the reduction decodes to the values of the rows of the
instance of the formula. -/
theorem ssRed_decode (w : List Bool) :
    decodeSS (ssRed w) =
      (((redRows (w.length + 1) (decodeCnf w)).map bitsVal).tail,
        ((redRows (w.length + 1) (decodeCnf w)).map bitsVal).headD 0) := by
  rw [ssRed_spec, decodeSS_encRows]

/-- The reduction is correct on every bitstring. -/
theorem ssRed_mem (w : List Bool) : w ∈ ThreeSat ↔ ssRed w ∈ SubsetSum := by
  have hv : ∀ c ∈ decodeCnf w, ∀ l ∈ c, l.2 < w.length + 1 := fun c hc l hl =>
    Nat.lt_succ_of_lt (decode_var_lt w c hc l hl)
  show _ ↔ HasSub (decodeSS (ssRed w)).1 (decodeSS (ssRed w)).2
  rw [ssRed_decode]
  exact (red_correct (w.length + 1) (decodeCnf w) hv).symm

end SSum

/-! ### The theorems -/

theorem threeSat_reducible_subsetSum : PolyTimeReducible ThreeSat SubsetSum :=
  ⟨SSum.ssRed, SSum.ssRed_computable, SSum.ssRed_mem⟩

/-- Subset Sum, with numbers in binary, is in NP. -/
theorem inNP_subsetSum : InNP SubsetSum :=
  ⟨SSum.ssV, Polynomial.C 4 * ((Polynomial.X + 1) * (Polynomial.X + 1)), SSum.ssV_computable,
    fun x => by
      have e : (Polynomial.C 4 * ((Polynomial.X + 1) * (Polynomial.X + 1)) :
          Polynomial ℕ).eval x.length = 4 * ((x.length + 1) * (x.length + 1)) := by simp
      rw [e]
      exact SSum.ssV_correct x⟩

theorem npHard_subsetSum : NPHard SubsetSum :=
  npHard_of_reducible npHard_threeSat threeSat_reducible_subsetSum

/-- Subset Sum, with numbers in binary, is NP-complete. -/
theorem subsetSum_npComplete : NPComplete SubsetSum :=
  ⟨inNP_subsetSum, npHard_subsetSum⟩

theorem pEqNP_iff_inP_subsetSum : PEqNP ↔ InP SubsetSum :=
  pEqNP_iff_npComplete_inP subsetSum_npComplete

theorem cnfSat_reducible_subsetSum : PolyTimeReducible CnfSat SubsetSum :=
  npHard_subsetSum CnfSat inNP_cnfSat

theorem subsetSum_reducible_threeSat : PolyTimeReducible SubsetSum ThreeSat :=
  npHard_threeSat SubsetSum inNP_subsetSum

end

#print axioms threeSat_reducible_subsetSum
#print axioms inNP_subsetSum
#print axioms npHard_subsetSum
#print axioms subsetSum_npComplete
#print axioms pEqNP_iff_inP_subsetSum
#print axioms cnfSat_reducible_subsetSum
#print axioms subsetSum_reducible_threeSat
#print axioms SSum.rtIdx_lt
#print axioms SSum.rtDec_idx
#print axioms SSum.bitsVal_bits
#print axioms SSum.bitsVal_append_false
#print axioms SSum.uf_bitsVal_nil
#print axioms SSum.uf_bitsVal_cons
#print axioms SSum.uf_bitsVal_lt
#print axioms SSum.bits_length_eq_size
#print axioms SSum.bits_length_lt
#print axioms SSum.ssToks_length_le
#print axioms SSum.uf_toks_tokBit
#print axioms SSum.uf_toks_bits
#print axioms SSum.uf_toks_encNum
#print axioms SSum.uf_grp_bits
#print axioms SSum.uf_grp_row
#print axioms SSum.uf_toks_encRows
#print axioms SSum.ssToks_encRows
#print axioms SSum.uf_rows_encNum
#print axioms SSum.ssRows_encRows_append_gen
#print axioms SSum.ssRows_encRows_append
#print axioms SSum.ssRows_encRows
#print axioms SSum.uf_grp_map_some
#print axioms SSum.ssRows_bits
#print axioms SSum.ssRows_bits_false
#print axioms SSum.uf_replicate_true
#print axioms SSum.ssRows_replicate_true
#print axioms SSum.ssRows_encRows_bits
#print axioms SSum.decodeSS_encRows
#print axioms SSum.decodeSS_encRows_append
#print axioms SSum.uf_map_bitsVal_bits
#print axioms SSum.decodeSS_encodeSS
#print axioms SSum.encodeSS_injective
#print axioms SSum.decodeSS_of_rows_nil
#print axioms SSum.uf_tokBit_length_le
#print axioms SSum.uf_flatMap_tokBit_length_le
#print axioms SSum.encNum_length_le
#print axioms SSum.encNum_bits_length_le
#print axioms SSum.hasSub_nil
#print axioms SSum.hasSub_cons
#print axioms SSum.hasSub_zero
#print axioms SSum.hasSub_sum
#print axioms SSum.uf_sublist_sum_le
#print axioms SSum.hasSub_le_sum
#print axioms SSum.not_hasSub_of_sum_lt
#print axioms SSum.hasSub_iff_multiset
#print axioms SSum.hasSub_perm
#print axioms SSum.hasSub_iff_finset
#print axioms SSum.hasSub_iff_mask
#print axioms SSum.encodeSS_mem_subsetSum
#print axioms SSum.encRows_mem_subsetSum
#print axioms SSum.mem_subsetSum_of_rows_nil
#print axioms SSum.nil_mem_subsetSum
#print axioms SSum.replicate_true_mem_subsetSum
#print axioms SSum.encodeSS_zero_mem_subsetSum
#print axioms SSum.encodeSS_nil_zero_mem_subsetSum
#print axioms SSum.encodeSS_nil_succ_notMem_subsetSum
#print axioms SSum.yes_mem_subsetSum
#print axioms SSum.no_notMem_subsetSum
#print axioms SSum.twice_mem_subsetSum
#print axioms SSum.once_notMem_subsetSum
#print axioms SSum.subsetSum_ne_zero
#print axioms SSum.subsetSum_ne_top
#print axioms SSum.un_ofDigits_addPad
#print axioms SSum.un_getD_addPad
#print axioms SSum.ofDigits_colSum
#print axioms SSum.un_getD_colSum
#print axioms SSum.noCarry_sum_eq_iff
#print axioms SSum.un_getD_ofDigits
#print axioms SSum.un_ofDigits_zero
#print axioms SSum.un_ofDigits_congr
#print axioms SSum.un_ofDigits_inj_getD
#print axioms SSum.un_noCarry_getD
#print axioms SSum.un_bitsVal_dig3_append
#print axioms SSum.bitsVal_dig3
#print axioms SSum.un_sum_apply
#print axioms SSum.un_sub_range_fwd
#print axioms SSum.un_sub_range_bwd
#print axioms SSum.un_sub_pair_fwd
#print axioms SSum.un_sub_pair_bwd
#print axioms SSum.un_sub_slack_fwd
#print axioms SSum.un_sub_slack_bwd
#print axioms SSum.un_redDigs
#print axioms SSum.un_getD_rep
#print axioms SSum.un_e_apply
#print axioms SSum.un_dg_two
#print axioms SSum.un_map_nums
#print axioms SSum.un_tgt_apply
#print axioms SSum.un_lit_lt
#print axioms SSum.un_lit_ge
#print axioms SSum.un_col_apply
#print axioms SSum.un_col_lt
#print axioms SSum.un_sum_pairs
#print axioms SSum.un_col_ge
#print axioms SSum.un_sub_col
#print axioms SSum.un_col_sub
#print axioms SSum.un_map_dg_sum
#print axioms SSum.un_litEl_lt
#print axioms SSum.un_count_sum
#print axioms SSum.un_clause_sum_eq
#print axioms SSum.un_clause_sum_zero
#print axioms SSum.un_clause_sum_le
#print axioms SSum.un_col_lt_eight
#print axioms SSum.un_core_fwd
#print axioms SSum.un_core_bwd
#print axioms SSum.un_tgt_lt
#print axioms SSum.un_red_digs
#print axioms SSum.un_cdig_le
#print axioms SSum.un_redDigs_lt
#print axioms SSum.un_rows_digs
#print axioms SSum.red_correct
#print axioms SSum.vm_pk_cert
#print axioms SSum.vm_pk_run
#print axioms SSum.vm_pack
#print axioms SSum.vm_filtL
#print axioms SSum.vm_filtR
#print axioms SSum.vm_s1_cert
#print axioms SSum.vm_s1_run
#print axioms SSum.vm_zip1
#print axioms SSum.vm_V1_iff
#print axioms SSum.vm_v2_skip
#print axioms SSum.vm_V2_eq
#print axioms SSum.vm_s3_skip
#print axioms SSum.vm_s3_step
#print axioms SSum.vm_s3_filtL
#print axioms SSum.vm_s3_filtR
#print axioms SSum.vm_zip3
#print axioms SSum.vm_V3_iff
#print axioms SSum.ssV_iff
#print axioms SSum.vm_V1_computable
#print axioms SSum.vm_V2_computable
#print axioms SSum.vm_V3_computable
#print axioms SSum.ssV_computable
#print axioms SSum.vs_ns_cons
#print axioms SSum.vs_ok_nil
#print axioms SSum.vs_ok_cons
#print axioms SSum.vs_ok_sep
#print axioms SSum.vs_ok_row0
#print axioms SSum.vs_ok_rowS
#print axioms SSum.vs_bitsVal_false
#print axioms SSum.vs_real_pad
#print axioms SSum.vs_num_pad
#print axioms SSum.vs_prefix_key
#print axioms SSum.vs_st1_row
#print axioms SSum.vs_sL_row0
#print axioms SSum.vs_sL_row
#print axioms SSum.vs_sR_row0
#print axioms SSum.vs_sR_row
#print axioms SSum.vs_v2_row0
#print axioms SSum.vs_v2_row
#print axioms SSum.vs_ok_tail
#print axioms SSum.vs_ok_append_tail
#print axioms SSum.vs_parse
#print axioms SSum.vs_rows
#print axioms SSum.vs_grp_row
#print axioms SSum.vs_grp_rest
#print axioms SSum.vs_grp_flat
#print axioms SSum.vs_chain
#print axioms SSum.vOK_sound
#print axioms SSum.ssCells_cellBits
#print axioms SSum.cellBits_length
#print axioms SSum.vc_body_zero
#print axioms SSum.vc_body_nil
#print axioms SSum.vc_body_cons
#print axioms SSum.vc_body_length
#print axioms SSum.vc_rows_length
#print axioms SSum.vc_cells_length
#print axioms SSum.vc_st1_append
#print axioms SSum.vc_st1_body
#print axioms SSum.vc_st1_rows
#print axioms SSum.vc_st1_cells
#print axioms SSum.vc_toks
#print axioms SSum.vc_grp_len
#print axioms SSum.vc_grp_count
#print axioms SSum.vc_step_sep
#print axioms SSum.vc_step0_pad
#print axioms SSum.vc_step0_real
#print axioms SSum.vc_step_pad
#print axioms SSum.vc_step_real
#print axioms SSum.vc_row0
#print axioms SSum.vc_add_bit
#print axioms SSum.vc_adder
#print axioms SSum.vc_selSum_le
#print axioms SSum.vc_v2_rows
#print axioms SSum.vc_bitsVal_zero
#print axioms SSum.vc_bitsVal_lt
#print axioms SSum.vc_v2_cells
#print axioms SSum.vc_sL0_body
#print axioms SSum.vc_sR0_body
#print axioms SSum.vc_sL_body
#print axioms SSum.vc_sR_body
#print axioms SSum.vc_v3_rows
#print axioms SSum.vc_v3_cells
#print axioms SSum.vc_sel
#print axioms SSum.vc_cells_ok
#print axioms SSum.vOK_complete
#print axioms SSum.rm_wd_one
#print axioms SSum.rm_rd_toks
#print axioms SSum.rm_rd_pad
#print axioms SSum.rm_rd_pad_tok
#print axioms SSum.rm_pad_letters
#print axioms SSum.rm_reader
#print axioms SSum.rm_fm_tok
#print axioms SSum.rm_fm_junk
#print axioms SSum.rm_rnd
#print axioms SSum.rm_tk_false
#print axioms SSum.rm_round
#print axioms SSum.rm_none
#print axioms SSum.rm_filter
#print axioms SSum.rm_unit
#print axioms SSum.rm_units
#print axioms SSum.rm_ejunk
#print axioms SSum.rm_junk
#print axioms SSum.rm_z
#print axioms SSum.rm_stab_toks
#print axioms SSum.rm_stab_head
#print axioms SSum.rm_copy0
#print axioms SSum.rm_copy1
#print axioms SSum.rm_Ds_cons
#print axioms SSum.rm_Ds_append
#print axioms SSum.rm_B2
#print axioms SSum.rm_litB_run
#print axioms SSum.rm_tgtB_run
#print axioms SSum.rm_finInc_val
#print axioms SSum.rm_litC_toks
#print axioms SSum.rm_two_lam
#print axioms SSum.rm_cls3
#print axioms SSum.rm_copy_pre
#print axioms SSum.rm_copy_lit
#print axioms SSum.rm_copy_tgt
#print axioms SSum.rm_lits
#print axioms SSum.rm_range3
#print axioms SSum.rm_writer
#print axioms SSum.rm_abs_lit
#print axioms SSum.rm_abs_lit'
#print axioms SSum.rm_abs_ticks
#print axioms SSum.rm_abs_blk
#print axioms SSum.rm_abs_slk
#print axioms SSum.rm_rev_num
#print axioms SSum.rm_zeros
#print axioms SSum.rm_num
#print axioms SSum.rm_slk_step
#print axioms SSum.rm_slk_rev
#print axioms SSum.rm_abs_all
#print axioms SSum.rm_final
#print axioms SSum.ssRed_spec
#print axioms SSum.ssRed_computable
#print axioms SSum.ssV_correct
#print axioms SSum.ssRed_decode
#print axioms SSum.ssRed_mem

end PvsNpCertificates
