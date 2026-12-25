module

public import PvsNpCertificates.SubsetSum
import Mathlib.Tactic

/-!
NP-completeness of CNF satisfiability with variable indices written in
BINARY, for the classes of `Statement.lean`:

    theorem cnfSat_reducible_cnfSatBin : PolyTimeReducible CnfSat CnfSatBin
    theorem inNP_cnfSatBin : InNP CnfSatBin
    theorem npHard_cnfSatBin : NPHard CnfSatBin
    theorem cnfSatBin_npComplete : NPComplete CnfSatBin
    theorem pEqNP_iff_inP_cnfSatBin : PEqNP ↔ InP CnfSatBin

and for formulas with at most three literals in every clause:

    theorem threeSat_reducible_threeSatBin : PolyTimeReducible ThreeSat ThreeSatBin
    theorem inP_width3Bin : InP Width3Bin
    theorem inNP_threeSatBin : InNP ThreeSatBin
    theorem npHard_threeSatBin : NPHard ThreeSatBin
    theorem threeSatBin_npComplete : NPComplete ThreeSatBin
    theorem pEqNP_iff_inP_threeSatBin : PEqNP ↔ InP ThreeSatBin

All are proved unconditionally in this file, on top of `npHard_cnfSat` and
`npHard_threeSat` (`CnfSat.lean`). Every stage is complete: (i) the binary
code, its total decoder and the soundness of the code; (ii) NP-hardness by a
finite-state transducer from the unary code; (iii) membership in NP by a
verifier, with a machine-free acceptance predicate, its soundness for every
certificate, its completeness with short certificates, and the proof that the
verifier is a polynomial-time machine computing that predicate; (iv) the
variant with at most three literals. Nothing is conditional and nothing is
left unproved. This is classical material (Cook 1971, Levin 1973). Nothing
here bears on whether P = NP.

One further statement, `cnfSatBin_reducible_cnfSat`, is a corollary of
membership in NP and of the NP-hardness of `CnfSat`; its reduction passes
through the generic chain of `Universal.lean` and `CircuitSat.lean` and is
not a direct translation of binary indices into unary ones.

## Why binary

Every earlier satisfiability result of the chain (`CnfSat.lean` and the
files that reduce from it) writes a variable index `v` as `v` marks. Here an
index is written in binary. What is formalized about size: the code of a
literal with the index `v` has at most `2 * Nat.size v + 4` symbols
(`CBin.encLitB_length_le`; `Nat.size v` is the number of binary digits of
`v`); an index is below two to the length of its row
(`CBin.var_lt_two_pow`), and every index of the formula decoded from a
string `w` is below `2 ^ |w|` (`CBin.bf_decode_var_lt`; for the unary code
`CnfS.decode_var_lt` gives `< |w|`); the gap is real: for the formula that
consists of one literal with the index `2 ^ k` the binary code has at most
`2 k + 8` symbols while the unary code has `2 ^ k + 4`
(`CBin.bf_unit_two_pow_length`). The decoded
formula is never larger than the string: the number of occurrences of
literals plus the number of clauses is at most `|w|`
(`CBin.bf_decode_size_le`).

## The languages

The semantic objects are those of `CnfSat.lean` (`namespace CnfS`): a literal
is a pair `(s, v)` of a sign (`true` = positive) and a variable index
`v : ℕ`, a clause is a list of literals, a formula (`Cnf`) a list of clauses,
and `Satisfiable f` means `∃ σ : ℕ → Bool, cnfEval σ f = true`.

The code format (`namespace CBin`). A formula is written as a list of ROWS of
bits, and rows are written with the token code of `SubsetSum.lean`
(`SSum.encRows`):

    bit 0       ↦  true
    bit 1       ↦  false, true
    end of row  ↦  false, false

* A literal `(s, v)` is the row `s :: Nat.bits v` (`CBin.litRow`): first the
  sign as a bit (bit `1` for a positive literal), then the binary digits of
  the index, LEAST SIGNIFICANT BIT FIRST, without leading zeros; the index
  `0` has no digits.
* A clause is the rows of its literals followed by the EMPTY row.
* A formula is the concatenation of its clauses (`CBin.cnfRows`,
  `CBin.encodeCnfB`). Spelled out (`CBin.encodeCnfB_eq`):

      encodeCnfB f = f.flatMap fun c =>
        (c.flatMap fun l => SSum.encNum (litRow l)) ++ [false, false]

The decoder is total:

    def rowsCnf : Clause → List (List Bool) → Cnf
      | _, [] => []
      | cur, [] :: R => cur :: rowsCnf [] R
      | cur, (s :: bs) :: R => rowsCnf (cur ++ [(s, SSum.bitsVal bs)]) R
    def decodeCnfB (w : List Bool) : Cnf := rowsCnf [] (SSum.ssRows w)

    def CnfSatBin : Language Bool := {w | CnfS.Satisfiable (CBin.decodeCnfB w)}
    def Width3Bin : Language Bool := {w | ∀ c ∈ CBin.decodeCnfB w, c.length ≤ 3}
    def ThreeSatBin : Language Bool :=
      {w | (∀ c ∈ CBin.decodeCnfB w, c.length ≤ 3) ∧
        CnfS.Satisfiable (CBin.decodeCnfB w)}

`SSum.ssRows` reads the tokens and cuts them into rows; `SSum.bitsVal` is the
value of a row of bits, least significant first.

Soundness with respect to the semantics: `decodeCnfB (encodeCnfB f) = f`
(`CBin.decodeCnfB_encodeCnfB`), the canonical code is injective
(`CBin.encodeCnfB_injective`), `encodeCnfB f ∈ CnfSatBin ↔ Satisfiable f`
(`CBin.encodeCnfB_mem_cnfSatBin`) and `encodeCnfB f ∈ ThreeSatBin ↔
(∀ c ∈ f, c.length ≤ 3) ∧ Satisfiable f`
(`CBin.encodeCnfB_mem_threeSatBin`). For arbitrary rows,
`SSum.encRows R ∈ CnfSatBin ↔ Satisfiable (rowsCnf [] R)`
(`CBin.encRows_mem_cnfSatBin`).

Conventions a reader must know.

* Leading zeros are ALLOWED: a row `s :: bs` is the literal with the index
  `SSum.bitsVal bs`, and zero bits at the end of `bs` do not change it
  (`CBin.rowsCnf_leading_zeros`). So an index has many numerals; the
  canonical one (`Nat.bits`) is the shortest. Two different numerals of one
  index name the same variable (`CBin.leadingZeros_notMem_cnfSatBin`).
* Every bitstring is the code of some formula; no string is rejected as
  ill-formed. Membership of an ill-formed string is membership of the formula
  that the decoder returns. Whatever follows the last complete row is
  dropped (bits of an unfinished row and a single pending `false`,
  `CBin.decodeCnfB_encRows_append`), and so are the literals of a last clause
  that is never closed by an empty row (`CBin.rowsCnf_unclosed`,
  `CBin.unclosed_mem_cnfSatBin`). A string without a complete row decodes
  to the empty formula (`CBin.decodeCnfB_of_rows_nil`) and is a member
  (`CBin.mem_cnfSatBin_of_rows_nil`), in particular the empty string
  (`CBin.nil_mem_cnfSatBin`, `CBin.nil_mem_threeSatBin`).
* An empty row is never dropped: it closes a clause. So `false, false` alone
  is the formula with one empty clause, not a member
  (`CBin.emptyClause_notMem_cnfSatBin`), and `false, false` appended to a
  canonical code adds an empty clause
  (`CBin.bf_decodeCnfB_encodeCnfB_append_gen`).
* The empty clause is false and the empty formula is true; repeated literals,
  a variable in both signs in one clause and repeated clauses are allowed, as
  in `CnfSat.lean`.
* `ThreeSatBin` means AT MOST three literals in every clause of the decoded
  formula, not exactly three (`CBin.wide_notMem_threeSatBin`).
* The format was chosen for the convenience of the proof: the token code,
  the little-endian order, the tokeniser and the packer of `SubsetSum.lean`
  are reused; the sign is the first bit of the row and the empty row ends a
  clause, so that every list of rows is a formula; leading zeros are allowed
  because the verifier pads names with zeros anyway. Other binary formats
  (big-endian, a separate token for the sign, decimal numerals as in the
  DIMACS format, a strict format that rejects leading zeros or trailing
  fragments) are not formalized, and no translation between formats is
  proved.

## The hardness reduction

`CBin.u2b` is ONE finite-state transducer (three states, `CBin.ubδ`), run by
the generic transducer machine (`Universal.transducerComputable`). It reads
the unary code of `CnfSat.lean` (a literal `(s, x)` is `true, s, true ^ x,
false`; a clause ends with `false`) and writes the sign bit, one bit `1` for
every mark of the index, the end of a row for the end of a literal and an
empty row for the end of a clause. A row of `x` one bits is the numeral of
`2 ^ x - 1`, so the output is the binary code of the same formula with every
variable `x` RENAMED to `2 ^ x - 1` (`CBin.renCnf`):

    theorem u2b_spec (w : List Bool) : decodeCnfB (u2b w) = renCnf (decodeCnf w)
    theorem u2b_encodeCnf (f : Cnf) : u2b (encodeCnf f) = encodeCnfB (renCnf f)
    theorem sat_rename (g : ℕ → ℕ) (hg : Function.Injective g) (f : Cnf) :
        Satisfiable (f.map (List.map fun l => (l.1, g l.2))) ↔ Satisfiable f

`u2b_spec` holds for EVERY bitstring: a literal cut short by the end of the
input becomes an unfinished row and a clause that is not closed stays not
closed, and both decoders drop them. On a canonical unary code the output is
the canonical binary code of the renamed formula (`Nat.bits (2 ^ x - 1)` is
`x` one bits, `CBin.bits_two_pow_sub_one`). Since `x ↦ 2 ^ x - 1` is
injective (`CBin.renVar_injective`), the renaming preserves satisfiability,
and it preserves the number of literals of every clause; hence
`w ∈ CnfSat ↔ u2b w ∈ CnfSatBin` and `w ∈ ThreeSat ↔ u2b w ∈ ThreeSatBin`
(`CBin.u2b_mem`, `CBin.u2b_mem_three`).

The honest reason why this easy reduction is polynomial: its outputs use
only numerals of the form `11…1`, with one digit for every mark of the unary
index. A name that had `x` marks has `x` digits and now denotes the large
index `2 ^ x - 1`; nothing is compressed and nothing is computed about the
names, and the output is at most twice as long as the input
(`CBin.u2b_length_le`). NP-hardness of the language needs no more: the
binary language contains a renamed copy of every unary instance. No padding
and no counter machine are used.

## Membership in NP

A verifier must check that the truth values which a certificate assigns to
the OCCURRENCES of literals are consistent: occurrences with the same name
get the same value. Names are unbounded strings at different places of the
instance, so this is not a finite-state test. The verifier `CBin.bV` composes
machines proved earlier and no new Turing machine is written.

The certificate. Its bits are read in cells of four bits (`SSum.ssCells`; an
incomplete last group is dropped), and a cell has one of six kinds
(`CBin.CK`, `CBin.kd`; `0` is `false`, `1` is `true`, `*` is any bit):

    0 0 0 0   unit     a unit of the identifier of a literal
    0 1 1 s   sgn s    the sign of a literal
    0 1 0 b   bit b    a bit of its name
    0 0 0 1   pad      a padding position of its name (a zero bit)
    0 0 1 v   endL v   the end of the literal, with the value v of its VARIABLE
    1 * * *   endC     the end of a clause

A well-formed certificate is a list of items (`CBin.Item`, `CBin.itCells`):
a literal `unit ^ id, sgn s, bit*, pad*, endL v`, or `endC`. In the honest
certificate (`CBin.certK σ W R`, for an assignment `σ` and the complete rows
`R` of the instance) there is one item for every complete row, in order: for
a row `s :: bs` the literal with the sign `s`, the bits `bs`, padding up to
the common width `W`, the value `σ (bitsVal bs)`, and the identifier
`CBin.rowId`, the number of nonempty rows of `R` whose name has a smaller
value; for an empty row `endC`.

The verifier packs the pair (transducer `SSum.pkδ` of `SubsetSum.lean`:
tokens of the instance, cells of the certificate) and runs three tests,
combined by `bothComputableInPolyTime`.

(A) `CBin.bVA`: the tokens spelled by the cells (`CBin.strip`: signs and
    name bits are bits, `endL` and `endC` are ends of rows, units and padding
    spell nothing) are a prefix of the tokens of the instance, and the rest
    of the instance contains no end of a row. So the certificate mirrors all
    complete rows of the instance. Machines: transducer `CBin.aδ`, the
    lockstep machine `LTSRone.zipComputable`, a scan.
(B) `CBin.bVB`: a finite-state test of the certificate alone (transducer
    `CBin.bδ`): the cells form items, the padding positions of a name come
    after its bits, the certificate does not end inside an item, and every
    clause that is closed contains a literal whose sign equals the value
    written at its end.
(C) `CBin.bVC`: equal names carry equal values. The reader `CBin.rdδ`
    writes the cells as a marked word of tagged unary runs, with one mark for
    every cell. ONE round of `Clique.lean` (`Clq.roundF`) repeats the word
    once per mark and compares, in the copy `i`, the length of every run with
    `i`. The selector `CBin.slδ` keeps in the copy `i` the literals whose
    identifier is `i`: the positions of the padded name and the end with the
    value. The result is the stream of ALL literals ordered by their
    identifiers (`CBin.selAll`). The shifter `CBin.shδ` sends it to two
    streams, the second without its first literal; the lockstep machine
    pairs them; after a reversal (`CSat.revComputable`) the comparator
    `CBin.cmδ` checks every literal against its successor in the stream:
    the same width, and the first name is SMALLER, or the names are EQUAL and
    so are the values (names are compared as little-endian numerals, the
    last differing position decides).

So the identifiers are not trusted and need not be ranks: they only fix an
ORDER of the occurrences, and test (C) checks that in this order the names
do not decrease and that neighbours with equal names have equal values.
Then all occurrences of one name are consecutive and carry one value. No
table of the distinct names is needed.

The mathematics is separated from the machines. The pure acceptance
predicate, for the tokens `T` of the instance and the kinds `K` of the cells
of a certificate:

    def certOK (T : List (Option Bool)) (K : List CK) : Prop :=
      (strip K <+: T ∧ ∀ u ∈ T.drop (strip K).length, u ≠ none) ∧
        (Universal.trRun bδ bFin bInit K).any id = false ∧
        cmpS none (selAll K) (dropBlk (selAll K)) = true

    theorem bV_iff (x c : List Bool) :
        bV (x, c) = true ↔ certOK (SSum.ssToks false x) ((SSum.ssCells c).map kd)
    theorem certOK_sound (T : List (Option Bool)) (K : List CK) (h : certOK T K) :
        Satisfiable (rowsCnf [] (SSum.ssGrp [] T))
    theorem certOK_complete (T : List (Option Bool))
        (h : Satisfiable (rowsCnf [] (SSum.ssGrp [] T))) :
        ∃ K : List CK, K.length ≤ 2 * ((T.length + 1) * (T.length + 1)) ∧ certOK T K
    theorem bV_correct (x : List Bool) :
        x ∈ CnfSatBin ↔ ∃ c : List Bool,
          c.length ≤ 8 * ((x.length + 1) * (x.length + 1)) ∧ bV (x, c) = true
    theorem bV_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool bV)

`certOK_sound` holds for EVERY list of kinds, with no side hypothesis on the
certificate; `rowsCnf [] (SSum.ssGrp [] (SSum.ssToks false x))` is
`decodeCnfB x` by definition. Its proof: an error-free run of (B) reads a
list of items (`CBin.bp_parse`); by (A) the rows of the instance are the rows
of the items (`CBin.bp_strip`, `CBin.bp_grp_spell`); every literal occurs in
the stream, because an identifier is smaller than the number of cells
(`CBin.bp_selC`, `CBin.bp_id_lt`); the comparison of the stream succeeds
exactly when its literals are related pairwise (`CBin.bq_chain`,
`CBin.blkLe`), so names of equal value carry equal values
(`CBin.bs_pw_val`); the assignment read from the stream (`CBin.bs_sig`)
satisfies every closed clause. `certOK_complete` uses the honest certificate
at the width `|T|` (`CBin.bc_ok`): its identifiers are strictly monotone in
the names (`CBin.bc_rowId_lt`), so the stream is sorted. The machine facts
are `CBin.bVA_iff`, `CBin.bVB_eq`, `CBin.sel_spec` (reader, round and
selector, for every list of cells, also ill-formed ones) and `CBin.cmp_spec`
(shifter, lockstep machine, reversal and comparator).
`CBin.bV_accepts_example`, `CBin.tampered_passes_two_tests` and
`CBin.bV_rejects_tampered` are sanity checks on concrete strings: a
certificate for `x₁ ∨ ¬x₁`, with the second name written with a leading
zero, is accepted; a certificate for `x₁ ∧ ¬x₁` that gives the two
occurrences of the name different identifiers and different values passes
(A) and (B) and is rejected by (C).

The interface theorems displayed above carry no hypotheses beyond those
shown. Helper theorems state theirs explicitly: for instance
`CBin.sat_rename` needs the renaming to be injective,
`CBin.decodeCnfB_encRows_append` and `CBin.mem_cnfSatBin_of_rows_nil` need
the trailing string to contain no complete row, `CBin.bp_grp_spell` needs
the remaining tokens to contain no end of a row, `CBin.bq_bits` needs two
names of equal length, `CBin.bw_fold` needs the counter of the automaton to
agree with the current clause. Of the lemmas about the honest certificate,
only those on the second test (`CBin.bc_testB`, `CBin.bc_ok`) assume that the
assignment satisfies the formula; the first and the third test are passed
for every assignment (`CBin.bc_testA`, `CBin.bc_testC`).

## At most three literals

`Width3Bin` is decided by a finite automaton (`CBin.wbStep`,
`CBin.wb_decide`, `CBin.wb_computable`), so `inP_width3Bin`;
`ThreeSatBin = Width3Bin ⊓ CnfSatBin` (`threeSatBin_eq`) is in NP by
`inNP_inf`, and the transducer above reduces `ThreeSat` to it.

## What is not proved

* Other binary formats and translations between formats (see above); a
  strict format in which only canonical codes are members.
* A direct polynomial-time translation from binary codes to unary codes
  (which would rename the variables to their ranks);
  `cnfSatBin_reducible_cnfSat` is only the generic corollary.
* A reduction from the unary code that writes the index `x` as the numeral
  of `x`, and NP-hardness of the sub-language of formulas whose variables
  are numbered consecutively: every index written by `u2b` has the form
  `2 ^ x - 1`.
* The variant with exactly three literals in every clause.
* Binary encodings of the other problems of the chain (the graph problems,
  Hitting Set, Set Cover): their numbers remain unary.
* Nothing is proved about whether any of these languages is in P.

Design alternatives that were rejected: a table of the distinct names in the
certificate, checked against the occurrences in a round and against itself
for strict increase (one more test and one more comparison; the order given
by the identifiers makes the table superfluous); witnesses for the strict
comparisons written into the certificate, so that the comparison would be a
scan without state (the honest certificate would have to contain the
predecessor of every name); a reduction to the unary language by a machine
that sorts and ranks the names (a new machine); a format with separate
tokens for the sign and for the end of a clause (the tokeniser and the packer
of `SubsetSum.lean` could not be reused).
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. The languages and the definitions of the machines -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### The binary code of a formula -/

/-- The row of a literal: its sign, then the bits of its variable index,
least significant bit first, without leading zeros (`Nat.bits`). -/
def litRow (l : Lit) : List Bool := l.1 :: Nat.bits l.2

/-- The rows of a formula: for each clause the rows of its literals, then the
empty row. -/
def cnfRows (f : Cnf) : List (List Bool) := f.flatMap fun c => c.map litRow ++ [[]]

/-- The canonical binary code of a formula: its rows, written with the token
code of `SubsetSum.lean` (bit `0` is `true`, bit `1` is `false, true`, the
end of a row is `false, false`). -/
def encodeCnfB (f : Cnf) : List Bool := SSum.encRows (cnfRows f)

/-- Group rows into clauses. The empty row closes the current clause; a row
`s :: bs` is the literal with sign `s` and the variable whose index has the
bits `bs` (least significant first, leading zeros allowed). Rows after the
last empty row are dropped. -/
def rowsCnf : Clause → List (List Bool) → Cnf
  | _, [] => []
  | cur, [] :: R => cur :: rowsCnf [] R
  | cur, (s :: bs) :: R => rowsCnf (cur ++ [(s, SSum.bitsVal bs)]) R

/-- The total decoder: the formula coded by a bitstring. -/
def decodeCnfB (w : List Bool) : Cnf := rowsCnf [] (SSum.ssRows w)

end CBin

/-- CNF satisfiability with variable indices in binary: the bitstrings whose
decoded formula is satisfiable. -/
def CnfSatBin : Language Bool := {w | CnfS.Satisfiable (CBin.decodeCnfB w)}

/-- The bitstrings whose decoded formula (binary code) has at most three
literals in every clause. -/
def Width3Bin : Language Bool := {w | ∀ c ∈ CBin.decodeCnfB w, c.length ≤ 3}

/-- 3-CNF satisfiability with variable indices in binary. -/
def ThreeSatBin : Language Bool :=
  {w | (∀ c ∈ CBin.decodeCnfB w, c.length ≤ 3) ∧ CnfS.Satisfiable (CBin.decodeCnfB w)}

namespace CBin

open CnfS Clq

/-! ### The hardness reduction: from unary codes to binary codes -/

/-- The renaming of the reduction: the variable `x` becomes `2 ^ x - 1`,
whose binary numeral consists of `x` one bits. -/
def renCnf (f : Cnf) : Cnf := f.map (List.map fun l => (l.1, 2 ^ l.2 - 1))

/-- The states of the transducer: at a token boundary, expecting a sign,
inside a unary index. -/
inductive US
  | tok
  | sign
  | run
  deriving DecidableEq

instance us_fintype : Fintype US :=
  ⟨{.tok, .sign, .run}, fun x => by cases x <;> simp⟩

/-- The transducer from unary codes to binary codes. -/
def ubδ : US → Bool → US × List Bool
  | .tok, false => (.tok, [false, false])
  | .tok, true => (.sign, [])
  | .sign, s => (.run, SSum.tokBit s)
  | .run, true => (.run, [false, true])
  | .run, false => (.tok, [false, false])

/-- The reduction from `CnfSat` to `CnfSatBin`. -/
def u2b (w : List Bool) : List Bool := Universal.trRun ubδ (fun _ => []) .tok w

/-! ### The width test -/

/-- One step of the width automaton on a binary code. The state holds the
number of literals of the current clause (capped at four), a pending `false`,
whether the current row is empty, and whether all completed clauses had at
most three literals. -/
def wbStep (s : Fin 5 × Bool × Bool × Bool) (a : Bool) : Fin 5 × Bool × Bool × Bool :=
  match s.2.1, a with
  | false, true => (s.1, false, false, s.2.2.2)
  | false, false => (s.1, true, s.2.2.1, s.2.2.2)
  | true, true => (s.1, false, false, s.2.2.2)
  | true, false =>
    if s.2.2.1 then (0, false, true, s.2.2.2 && decide (s.1.val < 4))
    else (wSucc s.1, false, true, s.2.2.2)

/-! ### The verifier: cells -/

/-- The kinds of the cells of a certificate: a unit of an identifier, the
sign of a literal, a bit of its name, a padding position of its name, the end
of the literal with the value of its variable, the end of a clause. -/
inductive CK
  | unit
  | sgn (s : Bool)
  | bit (b : Bool)
  | pad
  | endL (v : Bool)
  | endC
  deriving DecidableEq

instance ck_fintype : Fintype CK :=
  ⟨{.unit, .sgn false, .sgn true, .bit false, .bit true, .pad, .endL false, .endL true, .endC},
    fun x => by
      cases x with
      | sgn s => cases s <;> simp
      | bit b => cases b <;> simp
      | endL v => cases v <;> simp
      | _ => simp⟩

/-- The kind of a cell of four bits. -/
def kd : SSum.Cell → CK
  | (false, false, false, false) => .unit
  | (false, false, false, true) => .pad
  | (false, false, true, v) => .endL v
  | (false, true, false, b) => .bit b
  | (false, true, true, s) => .sgn s
  | (true, _, _, _) => .endC

/-- A cell of a given kind, as four bits. -/
def ckBits : CK → List Bool
  | .unit => [false, false, false, false]
  | .pad => [false, false, false, true]
  | .endL v => [false, false, true, v]
  | .bit b => [false, true, false, b]
  | .sgn s => [false, true, true, s]
  | .endC => [true, false, false, false]

/-- A transducer on kinds of cells, run on a packed pair: the tokens of the
instance are skipped. -/
def onCells {S B : Type} (δ : S → CK → S × List B) :
    S → Option Bool ⊕ SSum.Cell → S × List B
  | s, .inl _ => (s, [])
  | s, .inr c => δ s (kd c)

/-! ### The verifier: the first test (the certificate mirrors the instance) -/

/-- The tokens of the instance spelled by a cell: the sign and the bits of a
name are bits of a row, the end of a literal and the end of a clause are ends
of rows; units and padding positions spell nothing. -/
def stripC : CK → List (Option Bool)
  | .sgn s => [some s]
  | .bit b => [some b]
  | .endL _ => [none]
  | .endC => [none]
  | _ => []

/-- The tokens spelled by the cells of a certificate. -/
def strip (K : List CK) : List (Option Bool) := K.flatMap stripC

/-- First test, the streams: the tokens of the instance against the tokens
spelled by the certificate. -/
def aδ : Unit → Option Bool ⊕ SSum.Cell → Unit × List SSum.VG
  | _, .inl t => ((), [.inl t])
  | _, .inr c => ((), (stripC (kd c)).map Sum.inr)

/-! ### The verifier: the second test (format and clauses) -/

/-- The phases of the second test: between two rows, in the units of an
identifier, in the bits of a name, in the padding of a name; the last two
remember the sign of the literal. -/
inductive BP
  | item
  | units
  | name (s : Bool)
  | pads (s : Bool)
  deriving DecidableEq

instance bp_fintype : Fintype BP :=
  ⟨{.item, .units, .name false, .name true, .pads false, .pads true}, fun x => by
    cases x with
    | name s => cases s <;> simp
    | pads s => cases s <;> simp
    | _ => simp⟩

/-- Second test, on the certificate alone; an error is written as `true`.
The cells must spell rows of the forms `unit* sgn bit* pad* endL` and `endC`,
and every clause must contain a literal whose sign is the value written at
its end. The state is the phase and whether the current clause already
contains such a literal. -/
def bδ : BP × Bool → CK → (BP × Bool) × List Bool
  | (.item, sat), .unit => ((.units, sat), [])
  | (.item, sat), .sgn s => ((.name s, sat), [])
  | (.item, sat), .endC => ((.item, false), if sat then [] else [true])
  | (.units, sat), .unit => ((.units, sat), [])
  | (.units, sat), .sgn s => ((.name s, sat), [])
  | (.name s, sat), .bit _ => ((.name s, sat), [])
  | (.name s, sat), .pad => ((.pads s, sat), [])
  | (.name s, sat), .endL v => ((.item, sat || (s == v)), [])
  | (.pads s, sat), .pad => ((.pads s, sat), [])
  | (.pads s, sat), .endL v => ((.item, sat || (s == v)), [])
  | σ, _ => (σ, [true])

/-- At the end the certificate must be between two rows. -/
def bFin : BP × Bool → List Bool
  | (.item, _) => []
  | _ => [true]

def bInit : BP × Bool := (.item, false)

/-! ### The verifier: the third test (equal names have equal values) -/

/-- The tags of the runs given to the round: the empty first run, the run of
units before a sign (the identifier of a literal), a position of a name with
its bit (a padding position has the bit `0`), the end of a literal with its
value, anything else. -/
inductive BT
  | start
  | sg
  | bt (b : Bool)
  | el (v : Bool)
  | ot
  deriving DecidableEq

instance bt_fintype : Fintype BT :=
  ⟨{.start, .sg, .bt false, .bt true, .el false, .el true, .ot}, fun x => by
    cases x with
    | bt b => cases b <;> simp
    | el v => cases v <;> simp
    | _ => simp⟩

def btIdx : BT → ℕ
  | .start => 0
  | .sg => 1
  | .bt false => 2
  | .bt true => 3
  | .el false => 4
  | .el true => 5
  | .ot => 6

def btDec : ℕ → Option BT
  | 0 => some .start
  | 1 => some .sg
  | 2 => some (.bt false)
  | 3 => some (.bt true)
  | 4 => some (.el false)
  | 5 => some (.el true)
  | 6 => some .ot
  | _ => none

theorem btIdx_lt (g : BT) : btIdx g < 7 := by
  cases g with
  | bt b => cases b <;> decide
  | el v => cases v <;> decide
  | _ => decide

theorem btDec_idx (g : BT) : btDec (btIdx g) = some g := by
  cases g with
  | bt b => cases b <;> rfl
  | el v => cases v <;> rfl
  | _ => rfl

instance bt_tagCode : TagCode BT := ⟨btIdx, btDec, 7, btIdx_lt, btDec_idx⟩

/-- Only the first run raises the counter of the round. -/
def tkB : BT → Bool
  | .start => true
  | _ => false

/-- The round inserts nothing. -/
def selB : BT → Bool := fun _ => false

/-- The letter of a cell: a unit, or the end of a run with the tag of the
cell. -/
def ckLetter : CK → Lt BT
  | .unit => .u
  | .sgn _ => .e .sg
  | .bit b => .e (.bt b)
  | .pad => .e (.bt false)
  | .endL v => .e (.el v)
  | .endC => .e .ot

/-- The reader: the empty first run before the first cell; then for every
cell a mark and its letter. The state records whether a cell has been
read. -/
def rdδ : Bool → CK → Bool × List (Option (Lt BT))
  | false, c => (true, [some (.e .start), none, some (ckLetter c)])
  | true, c => (true, [none, some (ckLetter c)])

/-- At the end the reader closes the last run. -/
def rdFin : Bool → List (Option (Lt BT))
  | false => [some (.e .start), some (.e .ot)]
  | true => [some (.e .ot)]

/-- A symbol of the stream of selected literals: `(false, b)` is a position
of a name with the bit `b`, `(true, v)` is the end of a literal with the
value `v`. -/
abbrev Sy : Type := Bool × Bool

/-- The selector, on the output of the round. In the copy `i` it keeps the
literals whose identifier is `i` (comparison class `1`): the positions of
their names and their ends. The state records whether the current literal is
kept. -/
def slδ : Bool → Option (Lt (Option (BT × Fin 4))) → Bool × List Sy
  | _, some (.e (some (.sg, r))) => (decide (r.val = 1), [])
  | st, some (.e (some (.bt b, _))) => (st, if st then [(false, b)] else [])
  | st, some (.e (some (.el v, _))) => (false, if st then [(true, v)] else [])
  | _, some (.e (some (.start, _))) => (false, [])
  | _, some (.e (some (.ot, _))) => (false, [])
  | st, _ => (st, [])

/-- The shifter: every symbol goes to the first stream, and every symbol
after the first end of a literal also to the second stream. The state records
whether the first literal is still being read. -/
def shδ : Bool → Sy → Bool × List (Sy ⊕ Sy)
  | true, y => (!y.1, [.inl y])
  | false, y => (false, [.inl y, .inr y])

/-- The state of the comparison of two names read from the least significant
bit: `none` if they are equal so far, `some true` if the first is smaller,
`some false` if it is larger. The last differing position decides. -/
def cmUpd (st : Option Bool) (a b : Bool) : Option Bool := if a = b then st else some b

/-- The condition at the ends of two literals: the first name is smaller, or
the names are equal and so are the values. -/
def cmOk (st : Option Bool) (v v' : Bool) : Bool :=
  match st with
  | none => v == v'
  | some lt => lt

/-- The comparator, on the pairs of the two streams in lockstep; an error is
written as `true`. -/
def cmδ : Option Bool → Option (Sy ⊕ Sy) × Option (Sy ⊕ Sy) → Option Bool × List Bool
  | st, (some (.inl (false, a)), some (.inr (false, b))) => (cmUpd st a b, [])
  | st, (some (.inl (true, v)), some (.inr (true, v'))) =>
    (none, if cmOk st v v' then [] else [true])
  | st, (some (.inl _), none) => (st, [])
  | st, _ => (st, [true])

/-! ### The verifier -/

/-- First test: an error is found. -/
def bVA (p : List Bool × List Bool) : Bool :=
  (LTSRone.zipFun Sum.isLeft (Universal.trRun aδ (fun _ => []) () (SSum.ssPack p))).any SSum.bad1

/-- Second test: an error is found. -/
def bVB (p : List Bool × List Bool) : Bool :=
  (Universal.trRun (onCells bδ) bFin bInit (SSum.ssPack p)).any id

/-- Third test: an error is found. -/
def bVC (p : List Bool × List Bool) : Bool :=
  (Universal.trRun cmδ (fun _ => []) none
    (LTSRone.zipFun Sum.isLeft
      (Universal.trRun shδ (fun _ => []) true
        (Universal.trRun slδ (fun _ => []) false
          (roundF tkB selB
            (Universal.trRun (onCells rdδ) rdFin false (SSum.ssPack p)))))).reverse).any id

/-- The verifier: none of the three tests finds an error. -/
def bV (p : List Bool × List Bool) : Bool :=
  (fun a b : Bool => a && !b) ((fun a b : Bool => !a && !b) (bVA p) (bVB p)) (bVC p)

/-! ### The tests of the verifier on tokens and kinds of cells -/

/-- The literals with identifier `i`, as a stream of symbols. The arguments
are the number of units read since the last other cell and whether the
current literal is selected. -/
def selC (i : ℕ) : ℕ → Bool → List CK → List Sy
  | _, _, [] => []
  | n, st, .unit :: K => selC i (n + 1) st K
  | n, _, .sgn _ :: K => selC i 0 (decide (n = i)) K
  | _, st, .bit b :: K => (if st then [(false, b)] else []) ++ selC i 0 st K
  | _, st, .pad :: K => (if st then [(false, false)] else []) ++ selC i 0 st K
  | _, st, .endL v :: K => (if st then [(true, v)] else []) ++ selC i 0 false K
  | _, _, .endC :: K => selC i 0 false K

/-- The stream of all literals, ordered by their identifiers. -/
def selAll (K : List CK) : List Sy := (List.range K.length).flatMap fun i => selC i 0 false K

/-- A stream without its first literal. -/
def dropBlk : List Sy → List Sy
  | [] => []
  | y :: L => if y.1 then L else dropBlk L

/-- The lockstep comparison of two streams of literals: the second stream
must not be longer, positions must face positions and ends must face ends,
and at each pair of ends the first name must be smaller than the second, or
equal to it with equal values. -/
def cmpS : Option Bool → List Sy → List Sy → Bool
  | _, _, [] => true
  | _, [], _ :: _ => false
  | st, (false, a) :: L, (false, b) :: R => cmpS (cmUpd st a b) L R
  | st, (true, v) :: L, (true, v') :: R => cmOk st v v' && cmpS none L R
  | _, _ :: _, _ :: _ => false

/-- The three tests, for the tokens `T` of an instance and the kinds `K` of
the cells of a certificate. -/
def certOK (T : List (Option Bool)) (K : List CK) : Prop :=
  (strip K <+: T ∧ ∀ u ∈ T.drop (strip K).length, u ≠ none) ∧
    (Universal.trRun bδ bFin bInit K).any id = false ∧
    cmpS none (selAll K) (dropBlk (selAll K)) = true

/-! ### Well-formed certificates: items -/

/-- A row of a well-formed certificate: a literal with its identifier, its
sign, the bits of its name, the number of padding positions and its value;
or the end of a clause. -/
inductive Item
  | lit (id : ℕ) (s : Bool) (bs : List Bool) (np : ℕ) (v : Bool)
  | cend

/-- The cells of an item. -/
def itCells : Item → List CK
  | .lit id s bs np v => List.replicate id CK.unit ++ (CK.sgn s :: (bs.map CK.bit ++
      (List.replicate np CK.pad ++ [CK.endL v])))
  | .cend => [CK.endC]

/-- The row of the instance that an item mirrors. -/
def itRow : Item → List Bool
  | .lit _ s bs _ _ => s :: bs
  | .cend => []

/-- Every closed clause contains a literal whose sign is its value; the
argument says whether the current clause already contains one. -/
def itSat : Bool → List Item → Bool
  | _, [] => true
  | sat, .lit _ s _ _ v :: I => itSat (sat || (s == v)) I
  | sat, .cend :: I => sat && itSat false I

/-- The padded name and the value of an item, if it is a literal with
identifier `i`. -/
def itBlk (i : ℕ) : Item → List (List Bool × Bool)
  | .lit id _ bs np v => if id = i then [(bs ++ List.replicate np false, v)] else []
  | .cend => []

/-- The symbols of a literal in the stream: the positions of its padded name,
then its end with its value. -/
def blkS (p : List Bool × Bool) : List Sy := p.1.map (fun b => (false, b)) ++ [(true, p.2)]

/-- The relation between neighbours in the stream that the comparison
checks: the same width, and the first name is smaller, or the names are equal
and so are the values. -/
def blkLe (p q : List Bool × Bool) : Prop :=
  p.1.length = q.1.length ∧
    (SSum.bitsVal p.1 < SSum.bitsVal q.1 ∨ (SSum.bitsVal p.1 = SSum.bitsVal q.1 ∧ p.2 = q.2))

/-! ### The honest certificate -/

/-- The value of the name of a row. -/
def nmVal (r : List Bool) : ℕ := SSum.bitsVal r.tail

/-- The identifier of a row: the number of nonempty rows with a smaller
name. -/
def rowId (R : List (List Bool)) (r : List Bool) : ℕ :=
  R.countP fun r' => !r'.isEmpty && decide (nmVal r' < nmVal r)

/-- The item of a row, at width `W`, for the assignment `σ`. -/
def certIt (σ : ℕ → Bool) (W : ℕ) (R : List (List Bool)) : List Bool → Item
  | [] => Item.cend
  | s :: bs => Item.lit (rowId R (s :: bs)) s bs (W - bs.length) (σ (SSum.bitsVal bs))

/-- The cells of the honest certificate for the rows `R`. -/
def certK (σ : ℕ → Bool) (W : ℕ) (R : List (List Bool)) : List CK :=
  (R.map (certIt σ W R)).flatMap itCells

end CBin

end

/-! ## Part 2. Soundness of the code format and sanity checks -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### The binary code of formulas

No machines. The decoder inverts the encoder, the code is injective and
logarithmic in the indices, and the conventions of the total decoder (leading
zeros, a last clause that is not closed, trailing fragments) are stated. -/

/-! ### Grouping rows into clauses -/

theorem bf_rowsCnf_nil (cur : Clause) : rowsCnf cur [] = [] := rfl

theorem bf_rowsCnf_end (cur : Clause) (R : List (List Bool)) :
    rowsCnf cur ([] :: R) = cur :: rowsCnf [] R := rfl

theorem bf_rowsCnf_row (cur : Clause) (s : Bool) (bs : List Bool) (R : List (List Bool)) :
    rowsCnf cur ((s :: bs) :: R) = rowsCnf (cur ++ [(s, SSum.bitsVal bs)]) R := rfl

/-- The row of a literal is read back as the literal. -/
theorem bf_rowsCnf_lit (cur : Clause) (l : Lit) (R : List (List Bool)) :
    rowsCnf cur (litRow l :: R) = rowsCnf (cur ++ [l]) R := by
  show rowsCnf cur ((l.1 :: Nat.bits l.2) :: R) = _
  rw [bf_rowsCnf_row, SSum.bitsVal_bits]

theorem bf_rowsCnf_lits (cur c : Clause) (R : List (List Bool)) :
    rowsCnf cur (c.map litRow ++ R) = rowsCnf (cur ++ c) R := by
  induction c generalizing cur with
  | nil => rw [List.map_nil, List.nil_append, List.append_nil]
  | cons l c ih =>
    show rowsCnf cur (litRow l :: (c.map litRow ++ R)) = _
    rw [bf_rowsCnf_lit, ih, List.append_assoc]
    rfl

theorem bf_rowsCnf_clause (cur c : Clause) (R : List (List Bool)) :
    rowsCnf cur ((c.map litRow ++ [[]]) ++ R) = (cur ++ c) :: rowsCnf [] R := by
  rw [List.append_assoc, bf_rowsCnf_lits]
  exact bf_rowsCnf_end (cur ++ c) R

theorem bf_cnfRows_cons (c : Clause) (f : Cnf) :
    cnfRows (c :: f) = (c.map litRow ++ [[]]) ++ cnfRows f := rfl

/-- The rows of a formula followed by any rows: the clauses of the formula,
then the clauses of the remaining rows. -/
theorem bf_rowsCnf_cnfRows_append (f : Cnf) (R : List (List Bool)) :
    rowsCnf [] (cnfRows f ++ R) = f ++ rowsCnf [] R := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    rw [bf_cnfRows_cons, List.append_assoc, bf_rowsCnf_clause, ih]
    rfl

/-- Rows of literals without an empty row give no clause. -/
theorem bf_rowsCnf_map_litRow (cur c : Clause) : rowsCnf cur (c.map litRow) = [] := by
  have h := bf_rowsCnf_lits cur c []
  rw [List.append_nil] at h
  rw [h]
  exact bf_rowsCnf_nil (cur ++ c)

/-! ### Decoding inverts encoding -/

/-- The rows of the canonical code of a formula. -/
theorem ssRows_encodeCnfB (f : Cnf) : SSum.ssRows (encodeCnfB f) = cnfRows f :=
  SSum.ssRows_encRows (cnfRows f)

/-- Grouping the rows of a formula gives the formula back. -/
theorem rowsCnf_cnfRows (f : Cnf) : rowsCnf [] (cnfRows f) = f := by
  have h := bf_rowsCnf_cnfRows_append f []
  rw [List.append_nil, bf_rowsCnf_nil, List.append_nil] at h
  exact h

/-- Decoding inverts encoding. -/
theorem decodeCnfB_encodeCnfB (f : Cnf) : decodeCnfB (encodeCnfB f) = f := by
  unfold decodeCnfB
  rw [ssRows_encodeCnfB, rowsCnf_cnfRows]

/-- The binary code is injective. -/
theorem encodeCnfB_injective : Function.Injective encodeCnfB :=
  Function.LeftInverse.injective decodeCnfB_encodeCnfB

/-- The decoded formula of a code of rows. -/
theorem decodeCnfB_encRows (R : List (List Bool)) :
    decodeCnfB (SSum.encRows R) = rowsCnf [] R := by
  unfold decodeCnfB
  rw [SSum.ssRows_encRows]

/-- A trailing fragment without a complete row does not change the decoded
formula. -/
theorem decodeCnfB_encRows_append (R : List (List Bool)) (v : List Bool)
    (hv : SSum.ssRows v = []) :
    decodeCnfB (SSum.encRows R ++ v) = rowsCnf [] R := by
  unfold decodeCnfB
  rw [SSum.ssRows_encRows_append R v hv]

/-- A string without a complete row decodes to the empty formula. -/
theorem decodeCnfB_of_rows_nil {w : List Bool} (h : SSum.ssRows w = []) : decodeCnfB w = [] := by
  unfold decodeCnfB
  rw [h]
  rfl

/-! ### The code spelled out and its size -/

/-- The code of a formula: for each clause the codes of the rows of its
literals, then the code `false, false` of the empty row. -/
theorem encodeCnfB_eq (f : Cnf) :
    encodeCnfB f =
      f.flatMap fun c => (c.flatMap fun l => SSum.encNum (litRow l)) ++ [false, false] := by
  unfold encodeCnfB cnfRows SSum.encRows
  rw [List.flatMap_assoc]
  congr 1
  funext c
  rw [List.flatMap_append, List.flatMap_map]
  rfl

/-- The row of a literal has one bit for the sign and `Nat.size` bits for
the index. -/
theorem litRow_length (l : Lit) : (litRow l).length = Nat.size l.2 + 1 := by
  show (Nat.bits l.2).length + 1 = _
  rw [SSum.bits_length_eq_size]

/-- The code of a literal is logarithmic in the index. -/
theorem encLitB_length_le (l : Lit) :
    (SSum.encNum (litRow l)).length ≤ 2 * Nat.size l.2 + 4 := by
  have h := SSum.encNum_length_le (litRow l)
  rw [litRow_length] at h
  omega

/-- An index is below two to the length of the row of its literal. -/
theorem var_lt_two_pow (l : Lit) : l.2 < 2 ^ (litRow l).length := by
  show l.2 < 2 ^ ((Nat.bits l.2).length + 1)
  exact Nat.lt_of_lt_of_le (SSum.bits_length_lt l.2)
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

/-! ### Conventions of the decoder -/

/-- Leading zeros of an index do not change the decoded literal. -/
theorem rowsCnf_leading_zeros (cur : Clause) (s : Bool) (bs : List Bool) (k : ℕ)
    (R : List (List Bool)) :
    rowsCnf cur ((s :: (bs ++ List.replicate k false)) :: R) = rowsCnf cur ((s :: bs) :: R) := by
  rw [bf_rowsCnf_row, bf_rowsCnf_row, SSum.bitsVal_append_false]

/-- The literals of a last clause that is not closed are dropped. -/
theorem rowsCnf_unclosed (f : Cnf) (c : Clause) :
    rowsCnf [] (cnfRows f ++ c.map litRow) = f := by
  rw [bf_rowsCnf_cnfRows_append, bf_rowsCnf_map_litRow, List.append_nil]

/-! ### Membership -/

/-- Membership of a code of rows. -/
theorem encRows_mem_cnfSatBin (R : List (List Bool)) :
    SSum.encRows R ∈ CnfSatBin ↔ Satisfiable (rowsCnf [] R) := by
  show Satisfiable (decodeCnfB (SSum.encRows R)) ↔ _
  rw [decodeCnfB_encRows]

/-- The code of a formula is in `CnfSatBin` exactly when the formula is
satisfiable. -/
theorem encodeCnfB_mem_cnfSatBin (f : Cnf) : encodeCnfB f ∈ CnfSatBin ↔ Satisfiable f := by
  show Satisfiable (decodeCnfB (encodeCnfB f)) ↔ _
  rw [decodeCnfB_encodeCnfB]

/-- The code of a formula is in `ThreeSatBin` exactly when every clause has
at most three literals and the formula is satisfiable. -/
theorem encodeCnfB_mem_threeSatBin (f : Cnf) :
    encodeCnfB f ∈ ThreeSatBin ↔ (∀ c ∈ f, c.length ≤ 3) ∧ Satisfiable f := by
  show (∀ c ∈ decodeCnfB (encodeCnfB f), c.length ≤ 3) ∧
    Satisfiable (decodeCnfB (encodeCnfB f)) ↔ _
  rw [decodeCnfB_encodeCnfB]

/-- A string without a complete row is a member (the empty formula). -/
theorem mem_cnfSatBin_of_rows_nil {w : List Bool} (h : SSum.ssRows w = []) : w ∈ CnfSatBin := by
  show Satisfiable (decodeCnfB w)
  rw [decodeCnfB_of_rows_nil h]
  exact ⟨fun _ => false, rfl⟩

/-! ### Sanity checks -/

/-- Two unit clauses with opposite signs of one index are not satisfiable
together. -/
theorem bf_not_sat_pair (v : ℕ) : ¬ Satisfiable [[(true, v)], [(false, v)]] := by
  rintro ⟨σ, hσ⟩
  have h : (((σ v == true) || false) && (((σ v == false) || false) && true)) = true := hσ
  cases hv : σ v <;> rw [hv] at h <;> exact Bool.false_ne_true h

theorem nil_mem_cnfSatBin : ([] : List Bool) ∈ CnfSatBin := mem_cnfSatBin_of_rows_nil rfl

theorem emptyClause_notMem_cnfSatBin : encodeCnfB [[]] ∉ CnfSatBin := by
  rw [encodeCnfB_mem_cnfSatBin]
  rintro ⟨σ, hσ⟩
  exact Bool.false_ne_true hσ

theorem unit_mem_cnfSatBin : encodeCnfB [[(true, 0)]] ∈ CnfSatBin := by
  rw [encodeCnfB_mem_cnfSatBin]
  exact ⟨fun _ => true, rfl⟩

theorem contradiction_notMem_cnfSatBin :
    encodeCnfB [[(true, 5)], [(false, 5)]] ∉ CnfSatBin := by
  rw [encodeCnfB_mem_cnfSatBin]
  exact bf_not_sat_pair 5

/-- Leading zeros are allowed: the rows `true, 1` and `false, 1, 0` name the
same index `1`, so the two unit clauses contradict each other. -/
theorem leadingZeros_notMem_cnfSatBin :
    SSum.encRows [[true, true], [], [false, true, false], []] ∉ CnfSatBin := by
  rw [encRows_mem_cnfSatBin]
  have e : rowsCnf [] [[true, true], [], [false, true, false], []] =
      [[(true, 1)], [(false, 1)]] := rfl
  rw [e]
  exact bf_not_sat_pair 1

/-- A last clause that is not closed is dropped: here it would contradict
the first clause. -/
theorem unclosed_mem_cnfSatBin :
    SSum.encRows [[true, true], [], [false, true]] ∈ CnfSatBin := by
  rw [encRows_mem_cnfSatBin]
  have e : rowsCnf [] [[true, true], [], [false, true]] = [[(true, 1)]] := rfl
  rw [e]
  exact ⟨fun _ => true, rfl⟩

theorem cnfSatBin_ne_zero : CnfSatBin ≠ (0 : Language Bool) := by
  intro h
  have hm := nil_mem_cnfSatBin
  rw [h] at hm
  exact Language.notMem_zero _ hm

theorem cnfSatBin_ne_top : CnfSatBin ≠ (⊤ : Language Bool) := by
  intro h
  apply emptyClause_notMem_cnfSatBin
  rw [h]
  trivial

theorem threeSatBin_le_cnfSatBin : ThreeSatBin ≤ CnfSatBin := fun _ h => h.2

theorem nil_mem_threeSatBin : ([] : List Bool) ∈ ThreeSatBin :=
  ⟨fun _ hc => absurd hc List.not_mem_nil, fun _ => false, rfl⟩

/-- A clause of four literals: its code is not in `ThreeSatBin`. -/
theorem wide_notMem_threeSatBin :
    encodeCnfB [[(true, 0), (true, 1), (true, 2), (true, 3)]] ∉ ThreeSatBin := by
  rw [encodeCnfB_mem_threeSatBin]
  intro h
  have h4 := h.1 _ (List.mem_singleton_self _)
  exact absurd h4 (by decide)

theorem threeSatBin_ne_zero : ThreeSatBin ≠ (0 : Language Bool) := by
  intro h
  have hm := nil_mem_threeSatBin
  rw [h] at hm
  exact Language.notMem_zero _ hm

theorem threeSatBin_ne_top : ThreeSatBin ≠ (⊤ : Language Bool) := by
  intro h
  apply emptyClause_notMem_cnfSatBin
  apply threeSatBin_le_cnfSatBin
  rw [h]
  trivial

/-! ### Further sanity checks

Nothing above depends on the statements of this section. -/

/-- Every formula is decoded from some bitstring. -/
theorem bf_decodeCnfB_surjective : Function.Surjective decodeCnfB :=
  fun f => ⟨encodeCnfB f, decodeCnfB_encodeCnfB f⟩

/-- A canonical code followed by any string: the formula, then the clauses
decoded from the string. -/
theorem bf_decodeCnfB_encodeCnfB_append_gen (f : Cnf) (v : List Bool) :
    decodeCnfB (encodeCnfB f ++ v) = f ++ decodeCnfB v := by
  unfold decodeCnfB encodeCnfB
  rw [SSum.ssRows_encRows_append_gen, bf_rowsCnf_cnfRows_append]

/-- A trailing fragment without a complete row after a canonical code is
dropped. -/
theorem bf_decodeCnfB_encodeCnfB_append (f : Cnf) (v : List Bool) (hv : SSum.ssRows v = []) :
    decodeCnfB (encodeCnfB f ++ v) = f := by
  rw [bf_decodeCnfB_encodeCnfB_append_gen, decodeCnfB_of_rows_nil hv, List.append_nil]

theorem bf_clause_length_le (c : Clause) :
    (c.flatMap fun l => SSum.encNum (litRow l)).length ≤
      (c.map fun l => 2 * Nat.size l.2 + 4).sum := by
  induction c with
  | nil => exact Nat.le_refl 0
  | cons l c ih =>
    have h := encLitB_length_le l
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

/-- The size of the code of a formula: at most `2 * Nat.size v + 4` bits for
each literal with the index `v`, and two bits for each clause. -/
theorem bf_encodeCnfB_length_le (f : Cnf) :
    (encodeCnfB f).length ≤
      (f.map fun c => (c.map fun l => 2 * Nat.size l.2 + 4).sum + 2).sum := by
  rw [encodeCnfB_eq]
  induction f with
  | nil => exact Nat.le_refl 0
  | cons c f ih =>
    have h := bf_clause_length_le c
    have e : ([false, false] : List Bool).length = 2 := rfl
    rw [List.flatMap_cons, List.length_append, List.length_append, e, List.map_cons,
      List.sum_cons]
    omega

/-- One literal with the index `2 ^ k`: the binary code has at most
`2 * k + 8` bits, the unary code has `2 ^ k + 4` bits. -/
theorem bf_unit_two_pow_length (s : Bool) (k : ℕ) :
    (encodeCnfB [[(s, 2 ^ k)]]).length ≤ 2 * k + 8 ∧
      (encodeCnf [[(s, 2 ^ k)]]).length = 2 ^ k + 4 := by
  constructor
  · have h := bf_encodeCnfB_length_le [[(s, 2 ^ k)]]
    have e : ([[(s, 2 ^ k)]].map fun c : Clause =>
        (c.map fun l => 2 * Nat.size l.2 + 4).sum + 2).sum =
        2 * Nat.size (2 ^ k) + 4 + 0 + 2 + 0 := rfl
    rw [e, Nat.size_pow] at h
    omega
  · show (true :: s :: (List.replicate (2 ^ k) true ++ [false]) ++ [] ++ [false] ++ []).length = _
    simp

theorem bf_rowsCnf_size_le (R : List (List Bool)) (cur : Clause) :
    ((rowsCnf cur R).map List.length).sum + (rowsCnf cur R).length ≤ cur.length + R.length := by
  induction R generalizing cur with
  | nil => exact Nat.zero_le _
  | cons r R ih =>
    cases r with
    | nil =>
      have h := ih []
      simp only [bf_rowsCnf_end, List.map_cons, List.sum_cons, List.length_cons,
        List.length_nil] at h ⊢
      omega
    | cons s bs =>
      have h := ih (cur ++ [(s, SSum.bitsVal bs)])
      simp only [bf_rowsCnf_row, List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega

/-- The decoded formula is not larger than the string: the number of
occurrences of literals plus the number of clauses is at most the length. -/
theorem bf_decode_size_le (w : List Bool) :
    ((decodeCnfB w).map List.length).sum + (decodeCnfB w).length ≤ w.length := by
  have h1 := bf_rowsCnf_size_le (SSum.ssRows w) []
  have h2 : (SSum.ssRows w).length ≤ (SSum.ssToks false w).length := SSum.vc_grp_count _ []
  have h3 := SSum.ssToks_length_le false w
  have e : ([] : Clause).length = 0 := rfl
  rw [e] at h1
  unfold decodeCnfB
  omega

theorem bf_mem_rowsCnf (R : List (List Bool)) (cur c : Clause) (l : Lit)
    (hc : c ∈ rowsCnf cur R) (hl : l ∈ c) :
    l ∈ cur ∨ ∃ bs : List Bool, (l.1 :: bs) ∈ R ∧ l.2 = SSum.bitsVal bs := by
  induction R generalizing cur with
  | nil =>
    rw [bf_rowsCnf_nil] at hc
    exact absurd hc List.not_mem_nil
  | cons r R ih =>
    cases r with
    | nil =>
      rw [bf_rowsCnf_end, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact Or.inl hl
      · rcases ih [] hc with h | ⟨bs, hbs, e⟩
        · exact absurd h List.not_mem_nil
        · exact Or.inr ⟨bs, List.mem_cons_of_mem _ hbs, e⟩
    | cons s bs =>
      rw [bf_rowsCnf_row] at hc
      rcases ih _ hc with h | ⟨bs', hbs, e⟩
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · have e : l = (s, SSum.bitsVal bs) := List.mem_singleton.mp h
          rw [e]
          exact Or.inr ⟨bs, List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨bs', List.mem_cons_of_mem _ hbs, e⟩

/-- The indices of the decoded formula are below two to the length of the
string. -/
theorem bf_decode_var_lt (w : List Bool) (c : Clause) (hc : c ∈ decodeCnfB w) (l : Lit)
    (hl : l ∈ c) : l.2 < 2 ^ w.length := by
  rcases bf_mem_rowsCnf (SSum.ssRows w) [] c l hc hl with h | ⟨bs, hbs, e⟩
  · exact absurd h List.not_mem_nil
  · have h1 := SSum.vc_grp_len (SSum.ssToks false w) [] _ hbs
    have h2 := SSum.ssToks_length_le false w
    rw [e]
    refine Nat.lt_of_lt_of_le (SSum.uf_bitsVal_lt bs) (Nat.pow_le_pow_right (by decide) ?_)
    simp only [List.length_cons, List.length_nil] at h1
    omega

/-- The code of a formula is in `Width3Bin` exactly when every clause has at
most three literals. -/
theorem bf_encodeCnfB_mem_width3Bin (f : Cnf) :
    encodeCnfB f ∈ Width3Bin ↔ ∀ c ∈ f, c.length ≤ 3 := by
  show (∀ c ∈ decodeCnfB (encodeCnfB f), c.length ≤ 3) ↔ _
  rw [decodeCnfB_encodeCnfB]

/-- The binary and the unary language contain the codes of the same
formulas. -/
theorem bf_encodeCnfB_mem_iff (f : Cnf) : encodeCnfB f ∈ CnfSatBin ↔ encodeCnf f ∈ CnfSat := by
  rw [encodeCnfB_mem_cnfSatBin, encodeCnf_mem_cnfSat]

theorem bf_encodeCnfB_mem_three_iff (f : Cnf) :
    encodeCnfB f ∈ ThreeSatBin ↔ encodeCnf f ∈ ThreeSat := by
  rw [encodeCnfB_mem_threeSatBin, encodeCnf_mem_threeSat]

/-- The code of `wide_notMem_threeSatBin` is in `CnfSatBin`. -/
theorem bf_wide_mem_cnfSatBin :
    encodeCnfB [[(true, 0), (true, 1), (true, 2), (true, 3)]] ∈ CnfSatBin := by
  rw [encodeCnfB_mem_cnfSatBin]
  exact ⟨fun _ => true, rfl⟩

theorem bf_threeSatBin_ne_cnfSatBin : ThreeSatBin ≠ CnfSatBin := fun h =>
  wide_notMem_threeSatBin (h ▸ bf_wide_mem_cnfSatBin)

end CBin

end

/-! ## Part 3. The hardness reduction: from unary codes to binary codes -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### Satisfiability is invariant under an injective renaming of the variables -/

theorem bh_clause_rename (g : ℕ → ℕ) (σ : ℕ → Bool) (c : Clause) :
    clauseEval σ (c.map fun l => (l.1, g l.2)) = clauseEval (fun x => σ (g x)) c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    show (litEval σ (l.1, g l.2) || clauseEval σ (c.map fun l => (l.1, g l.2))) =
      (litEval (fun x => σ (g x)) l || clauseEval (fun x => σ (g x)) c)
    rw [ih]
    rfl

/-- The value of a renamed formula under `σ` is the value of the formula
under `σ ∘ g`. -/
theorem bh_eval_rename (g : ℕ → ℕ) (σ : ℕ → Bool) (f : Cnf) :
    cnfEval σ (f.map (List.map fun l => (l.1, g l.2))) = cnfEval (fun x => σ (g x)) f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    show (clauseEval σ (c.map fun l => (l.1, g l.2)) &&
        cnfEval σ (f.map (List.map fun l => (l.1, g l.2)))) =
      (clauseEval (fun x => σ (g x)) c && cnfEval (fun x => σ (g x)) f)
    rw [ih, bh_clause_rename]

/-- Satisfiability is invariant under an injective renaming of the
variables. -/
theorem sat_rename (g : ℕ → ℕ) (hg : Function.Injective g) (f : Cnf) :
    Satisfiable (f.map (List.map fun l => (l.1, g l.2))) ↔ Satisfiable f := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun x => σ (g x), ?_⟩
    rw [← bh_eval_rename]
    exact hσ
  · rintro ⟨σ, hσ⟩
    refine ⟨Function.extend g σ fun _ => false, ?_⟩
    rw [bh_eval_rename]
    have e : (fun x => Function.extend g σ (fun _ => false) (g x)) = σ := by
      funext x
      exact hg.extend_apply σ _ x
    rw [e]
    exact hσ

/-- The renaming of the reduction is injective. -/
theorem renVar_injective : Function.Injective (fun x : ℕ => 2 ^ x - 1) := by
  intro x y h
  have hx : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  have hy : 1 ≤ 2 ^ y := Nat.one_le_two_pow
  have h' : 2 ^ x - 1 = 2 ^ y - 1 := h
  have h2 : 2 ^ x = 2 ^ y := by omega
  exact Nat.pow_right_injective (le_refl 2) h2

/-- The renamed formula is satisfiable exactly when the formula is. -/
theorem sat_renCnf (f : Cnf) : Satisfiable (renCnf f) ↔ Satisfiable f :=
  sat_rename (fun x : ℕ => 2 ^ x - 1) renVar_injective f

/-- A row of `k` one bits has the value `2 ^ k - 1`. -/
theorem bitsVal_replicate_true (k : ℕ) : SSum.bitsVal (List.replicate k true) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    show 1 + 2 * SSum.bitsVal (List.replicate k true) = 2 ^ (k + 1) - 1
    rw [ih, pow_succ]
    omega

/-- The binary digits of `2 ^ k - 1` are `k` one bits. -/
theorem bits_two_pow_sub_one (k : ℕ) : Nat.bits (2 ^ k - 1) = List.replicate k true := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [e, Nat.bit1_bits, ih]
    rfl

/-! ### The transducer on arbitrary bitstrings -/

/-- The state of the transducer for a tokeniser mode. -/
def bh_st : Mode → US
  | .tok => .tok
  | .sign => .sign
  | .run _ _ => .run

/-- The row being written in a tokeniser mode: inside a unary index, the sign
and one bit `1` for every mark read so far. -/
def bh_row : Mode → List Bool
  | .run s k => s :: List.replicate k true
  | _ => []

/-- The invariant of the transducer: in every tokeniser mode, with the
current clause `cur`, the rows written from now on decode to the renamed
formula of the tokens read from now on. -/
theorem bh_run (w : List Bool) : ∀ (m : Mode) (cur : Clause),
    rowsCnf (cur.map fun l => (l.1, 2 ^ l.2 - 1))
        (SSum.ssGrp (bh_row m)
          (SSum.ssToks false (Universal.trRun ubδ (fun _ => []) (bh_st m) w))) =
      renCnf (grp cur (toks m w)) := by
  induction w with
  | nil =>
    intro m cur
    cases m <;> rfl
  | cons a w ih =>
    intro m cur
    cases m with
    | tok =>
      cases a with
      | false =>
        show (cur.map fun l => (l.1, 2 ^ l.2 - 1)) ::
            rowsCnf [] (SSum.ssGrp [] (SSum.ssToks false
              (Universal.trRun ubδ (fun _ => []) US.tok w))) =
          (cur.map fun l => (l.1, 2 ^ l.2 - 1)) :: renCnf (grp [] (toks .tok w))
        rw [← ih .tok []]
        rfl
      | true =>
        exact ih .sign cur
    | sign =>
      have h := ih (.run a 0) cur
      cases a <;> exact h
    | run s k =>
      cases a with
      | true =>
        have h := ih (.run s (k + 1)) cur
        have e : bh_row (.run s (k + 1)) = (s :: List.replicate k true) ++ [true] := by
          show s :: List.replicate (k + 1) true = _
          rw [List.replicate_succ']
          rfl
        rw [e] at h
        exact h
      | false =>
        have h := ih .tok (cur ++ [(s, k)])
        rw [List.map_append] at h
        show rowsCnf ((cur.map fun l => (l.1, 2 ^ l.2 - 1)) ++
            [(s, SSum.bitsVal (List.replicate k true))])
            (SSum.ssGrp [] (SSum.ssToks false (Universal.trRun ubδ (fun _ => []) US.tok w))) =
          renCnf (grp (cur ++ [(s, k)]) (toks .tok w))
        rw [bitsVal_replicate_true]
        exact h

/-- The transducer is correct on every bitstring: its output decodes to the
renamed formula of its input. -/
theorem u2b_spec (w : List Bool) : decodeCnfB (u2b w) = renCnf (decodeCnf w) :=
  bh_run w .tok []

/-! ### The transducer on canonical codes -/

theorem bh_run_ones (k : ℕ) (w : List Bool) :
    Universal.trRun ubδ (fun _ => []) US.run (List.replicate k true ++ false :: w) =
      (List.replicate k true).flatMap SSum.tokBit ++
        (false :: false :: Universal.trRun ubδ (fun _ => []) US.tok w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show [false, true] ++
      Universal.trRun ubδ (fun _ => []) US.run (List.replicate k true ++ false :: w) = _
    rw [ih]
    rfl

theorem bh_run_lit (l : Lit) (w : List Bool) :
    Universal.trRun ubδ (fun _ => []) US.tok (encLit l ++ w) =
      SSum.encNum (litRow (l.1, 2 ^ l.2 - 1)) ++
        Universal.trRun ubδ (fun _ => []) US.tok w := by
  obtain ⟨s, v⟩ := l
  have e : encLit (s, v) ++ w = true :: s :: (List.replicate v true ++ false :: w) := by
    simp [encLit]
  have e2 : Universal.trRun ubδ (fun _ => []) US.tok
      (true :: s :: (List.replicate v true ++ false :: w)) =
      SSum.tokBit s ++
        Universal.trRun ubδ (fun _ => []) US.run (List.replicate v true ++ false :: w) := by
    cases s <;> rfl
  rw [e, e2, bh_run_ones]
  show _ = SSum.encNum (s :: Nat.bits (2 ^ v - 1)) ++ _
  rw [bits_two_pow_sub_one]
  show _ = (SSum.tokBit s ++ (List.replicate v true).flatMap SSum.tokBit ++ [false, false]) ++ _
  rw [List.append_assoc, List.append_assoc]
  rfl

theorem bh_run_clause (c : Clause) (w : List Bool) :
    Universal.trRun ubδ (fun _ => []) US.tok (encClause c ++ w) =
      SSum.encRows ((c.map fun l => litRow (l.1, 2 ^ l.2 - 1)) ++ [[]]) ++
        Universal.trRun ubδ (fun _ => []) US.tok w := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have e : encClause (l :: c) ++ w = encLit l ++ (encClause c ++ w) := by
      simp [encClause]
    rw [e, bh_run_lit, ih, ← List.append_assoc]
    rfl

theorem bh_enc_cons (c : Clause) (f : Cnf) :
    encodeCnfB (renCnf (c :: f)) =
      SSum.encRows ((c.map fun l => litRow (l.1, 2 ^ l.2 - 1)) ++ [[]]) ++
        encodeCnfB (renCnf f) := by
  show SSum.encRows (((c.map fun l : Lit => (l.1, 2 ^ l.2 - 1)).map litRow ++ [[]]) ++
      cnfRows (renCnf f)) =
    SSum.encRows ((c.map fun l => litRow (l.1, 2 ^ l.2 - 1)) ++ [[]]) ++
      SSum.encRows (cnfRows (renCnf f))
  rw [List.map_map]
  exact List.flatMap_append

theorem bh_run_cnf (f : Cnf) (w : List Bool) :
    Universal.trRun ubδ (fun _ => []) US.tok (encodeCnf f ++ w) =
      encodeCnfB (renCnf f) ++ Universal.trRun ubδ (fun _ => []) US.tok w := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    have e : encodeCnf (c :: f) ++ w = encClause c ++ (encodeCnf f ++ w) :=
      List.append_assoc _ _ _
    rw [e, bh_run_clause, ih, bh_enc_cons, List.append_assoc]

/-- On the canonical unary code of a formula the transducer writes the
canonical binary code of the renamed formula. -/
theorem u2b_encodeCnf (f : Cnf) : u2b (encodeCnf f) = encodeCnfB (renCnf f) := by
  have h := bh_run_cnf f []
  rw [List.append_nil] at h
  show Universal.trRun ubδ (fun _ => []) US.tok (encodeCnf f) = _
  rw [h]
  exact List.append_nil _

/-! ### The size of the output and the machine -/

theorem bh_out_le (s : US) (a : Bool) : (ubδ s a).2.length ≤ 2 := by
  cases s <;> cases a <;> decide

theorem bh_length_le (w : List Bool) : ∀ s : US,
    (Universal.trRun ubδ (fun _ => []) s w).length ≤ 2 * w.length := by
  induction w with
  | nil =>
    intro s
    exact Nat.le_refl 0
  | cons a w ih =>
    intro s
    have h1 := bh_out_le s a
    have h2 := ih (ubδ s a).1
    show ((ubδ s a).2 ++ Universal.trRun ubδ (fun _ => []) (ubδ s a).1 w).length ≤
      2 * (w.length + 1)
    rw [List.length_append]
    omega

/-- The output of the transducer is at most twice as long as its input. -/
theorem u2b_length_le (w : List Bool) : (u2b w).length ≤ 2 * w.length :=
  bh_length_le w .tok

/-- The reduction is computable in polynomial (linear) time. -/
theorem u2b_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits u2b) :=
  ⟨Universal.transducerComputable (id : List Bool → List Bool) ubδ (fun _ => []) US.tok⟩

/-! ### The reduction is correct -/

/-- The transducer reduces `CnfSat` to `CnfSatBin`. -/
theorem u2b_mem (w : List Bool) : w ∈ CnfSat ↔ u2b w ∈ CnfSatBin := by
  show Satisfiable (decodeCnf w) ↔ Satisfiable (decodeCnfB (u2b w))
  rw [u2b_spec, sat_renCnf]

theorem bh_width_renCnf (f : Cnf) :
    (∀ c ∈ renCnf f, c.length ≤ 3) ↔ ∀ c ∈ f, c.length ≤ 3 := by
  simp [renCnf]

/-- The transducer reduces `ThreeSat` to `ThreeSatBin`. -/
theorem u2b_mem_three (w : List Bool) : w ∈ ThreeSat ↔ u2b w ∈ ThreeSatBin := by
  show (∀ c ∈ decodeCnf w, c.length ≤ 3) ∧ Satisfiable (decodeCnf w) ↔
    (∀ c ∈ decodeCnfB (u2b w), c.length ≤ 3) ∧ Satisfiable (decodeCnfB (u2b w))
  rw [u2b_spec, sat_renCnf, bh_width_renCnf]

end CBin

end

/-! ## Part 4. The width test -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### The width test is a finite automaton -/

/-- The invariant of the width automaton: with a pending `false` `p`, the
current row `row` and the current clause `cur`, the last component of the
state after reading `w` says whether all clauses closed so far and all
clauses closed while reading `w` have at most three literals. -/
theorem bw_fold (w : List Bool) : ∀ (p : Bool) (row : List Bool) (cur : Clause) (c : Fin 5)
    (ok : Bool), c.val = min cur.length 4 →
    (w.foldl wbStep (c, p, row.isEmpty, ok)).2.2.2 =
      (ok && (rowsCnf cur (SSum.ssGrp row (SSum.ssToks p w))).all fun cl =>
        decide (cl.length ≤ 3)) := by
  induction w with
  | nil =>
    intro p row cur c ok _
    cases p <;> simp [SSum.ssToks, SSum.ssGrp, rowsCnf]
  | cons a w ih =>
    intro p row cur c ok hc
    cases p with
    | false =>
      cases a with
      | false =>
        show (w.foldl wbStep (c, true, row.isEmpty, ok)).2.2.2 = _
        rw [ih true row cur c ok hc]
        rfl
      | true =>
        have h := ih false (row ++ [false]) cur c ok hc
        have e : (row ++ [false]).isEmpty = false := by simp
        rw [e] at h
        show (w.foldl wbStep (c, false, false, ok)).2.2.2 = _
        rw [h]
        rfl
    | true =>
      cases a with
      | true =>
        have h := ih false (row ++ [true]) cur c ok hc
        have e : (row ++ [true]).isEmpty = false := by simp
        rw [e] at h
        show (w.foldl wbStep (c, false, false, ok)).2.2.2 = _
        rw [h]
        rfl
      | false =>
        cases row with
        | nil =>
          have h := ih false [] [] 0 (ok && decide (c.val < 4)) (by simp)
          have e : decide (c.val < 4) = decide (cur.length ≤ 3) := by
            rw [hc]
            apply decide_eq_decide.mpr
            omega
          show (w.foldl wbStep (0, false, true, ok && decide (c.val < 4))).2.2.2 =
            (ok && (decide (cur.length ≤ 3) &&
              (rowsCnf [] (SSum.ssGrp [] (SSum.ssToks false w))).all fun cl =>
                decide (cl.length ≤ 3)))
          rw [← e, ← Bool.and_assoc]
          exact h
        | cons s bs =>
          have hs : (wSucc c).val = min (cur ++ [(s, SSum.bitsVal bs)]).length 4 := by
            show min (c.val + 1) 4 = _
            rw [List.length_append, List.length_singleton, hc]
            omega
          exact ih false [] (cur ++ [(s, SSum.bitsVal bs)]) (wSucc c) ok hs

theorem bw_trRun (w : List Bool) (s : Fin 5 × Bool × Bool × Bool) :
    Universal.trRun (fun s a => (wbStep s a, ([] : List Bool))) (fun s => [s.2.2.2]) s w =
      [(w.foldl wbStep s).2.2.2] := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (wbStep s a)

/-- The width automaton decides `Width3Bin`. -/
theorem wb_decide (w : List Bool) :
    w ∈ Width3Bin ↔ (w.foldl wbStep (0, false, true, true)).2.2.2 = true := by
  have h := bw_fold w false [] [] 0 true (by simp)
  have h' : (w.foldl wbStep (0, false, true, true)).2.2.2 =
      (rowsCnf [] (SSum.ssGrp [] (SSum.ssToks false w))).all fun cl =>
        decide (cl.length ≤ 3) := h
  rw [h']
  show (∀ c ∈ rowsCnf [] (SSum.ssGrp [] (SSum.ssToks false w)), c.length ≤ 3) ↔ _
  simp

/-- The width automaton is computable in polynomial (linear) time. -/
theorem wb_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool
      (fun w : List Bool => (w.foldl wbStep (0, false, true, true)).2.2.2)) := by
  have h := Universal.transducerComputable (id : List Bool → List Bool)
    (fun (s : Fin 5 × Bool × Bool × Bool) a => (wbStep s a, ([] : List Bool)))
    (fun s => [s.2.2.2]) (0, false, true, true)
  have e : (fun w : List Bool => Universal.trRun
      (fun (s : Fin 5 × Bool × Bool × Bool) a => (wbStep s a, ([] : List Bool)))
      (fun s => [s.2.2.2]) (0, false, true, true) (id w)) =
      fun w => encodeBool ((w.foldl wbStep (0, false, true, true)).2.2.2) := by
    funext w
    exact bw_trRun w _
  rw [e] at h
  exact ⟨{ tm := h.tm
           inputAlphabet := h.inputAlphabet
           outputAlphabet := h.outputAlphabet
           time := h.time
           outputsFun := h.outputsFun }⟩

end CBin

end

/-! ## Part 5. The verifier computes the tests: tests one and two, the comparison, computability -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### Transducers on the cells of a packed pair -/

theorem ma_onCells_cert {S B : Type} (δ : S → CK → S × List B) (fin : S → List B)
    (C : List SSum.Cell) : ∀ s : S,
    Universal.trRun (onCells δ) fin s (C.map Sum.inr) = Universal.trRun δ fin s (C.map kd) := by
  induction C with
  | nil => intro s; rfl
  | cons c C ih =>
    intro s
    show (δ s (kd c)).2 ++ Universal.trRun (onCells δ) fin (δ s (kd c)).1 (C.map Sum.inr) =
      (δ s (kd c)).2 ++ Universal.trRun δ fin (δ s (kd c)).1 (C.map kd)
    rw [ih]

/-- A transducer on kinds of cells, run on a packed pair, skips the tokens
and reads the kinds of the cells of the certificate. -/
theorem ma_onCells_run {S B : Type} (δ : S → CK → S × List B) (fin : S → List B)
    (T : List (Option Bool)) (C : List SSum.Cell) (s : S) :
    Universal.trRun (onCells δ) fin s (T.map Sum.inl ++ C.map Sum.inr) =
      Universal.trRun δ fin s (C.map kd) := by
  induction T with
  | nil => exact ma_onCells_cert δ fin C s
  | cons t T ih => exact ih

/-! ### The first test -/

theorem ma_a_cert (C : List SSum.Cell) :
    Universal.trRun aδ (fun _ => []) () (C.map Sum.inr) = (strip (C.map kd)).map Sum.inr := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    show (stripC (kd c)).map Sum.inr ++ Universal.trRun aδ (fun _ => []) () (C.map Sum.inr) =
      (stripC (kd c) ++ strip (C.map kd)).map Sum.inr
    rw [ih, List.map_append]

/-- The streams of the first test: the tokens, then the tokens spelled by
the cells of the certificate. -/
theorem ma_a_run (T : List (Option Bool)) (C : List SSum.Cell) :
    Universal.trRun aδ (fun _ => []) () (T.map Sum.inl ++ C.map Sum.inr) =
      T.map Sum.inl ++ (strip (C.map kd)).map Sum.inr := by
  induction T with
  | nil => exact ma_a_cert C
  | cons t T ih => exact congrArg (List.cons (Sum.inl t)) ih

/-- The first test finds no error iff the tokens spelled by the certificate
are a prefix of the tokens of `x` and the remaining tokens of `x` contain no
end of a row. -/
theorem bVA_iff (x c : List Bool) : bVA (x, c) = false ↔
    strip ((SSum.ssCells c).map kd) <+: SSum.ssToks false x ∧
      ∀ u ∈ (SSum.ssToks false x).drop (strip ((SSum.ssCells c).map kd)).length, u ≠ none := by
  unfold bVA
  rw [SSum.vm_pack, ma_a_run, LTSRone.zipFun, List.any_reverse, SSum.vm_filtL,
    SSum.vm_filtR]
  exact SSum.vm_zip1 _ _

/-! ### The second test -/

/-- The second test is the finite-state test `bδ` on the kinds of the cells
of the certificate. -/
theorem bVB_eq (x c : List Bool) :
    bVB (x, c) = (Universal.trRun bδ bFin bInit ((SSum.ssCells c).map kd)).any id := by
  unfold bVB
  rw [SSum.vm_pack, ma_onCells_run]

/-! ### The third test: the shifter -/

theorem ma_sh_filtL_false (L : List Sy) :
    (Universal.trRun shδ (fun _ => []) false L).filter Sum.isLeft = L.map Sum.inl := by
  induction L with
  | nil => rfl
  | cons y L ih => exact congrArg (List.cons (Sum.inl y)) ih

theorem ma_sh_filtR_false (L : List Sy) :
    (Universal.trRun shδ (fun _ => []) false L).filter (fun g => !Sum.isLeft g) =
      L.map Sum.inr := by
  induction L with
  | nil => rfl
  | cons y L ih => exact congrArg (List.cons (Sum.inr y)) ih

/-- The first stream of the shifter is the whole stream. -/
theorem ma_sh_filtL (L : List Sy) :
    (Universal.trRun shδ (fun _ => []) true L).filter Sum.isLeft = L.map Sum.inl := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨b, a⟩ := y
    cases b
    · exact congrArg (List.cons (Sum.inl (false, a))) ih
    · exact congrArg (List.cons (Sum.inl (true, a))) (ma_sh_filtL_false L)

/-- The second stream of the shifter is the stream without its first
literal. -/
theorem ma_sh_filtR (L : List Sy) :
    (Universal.trRun shδ (fun _ => []) true L).filter (fun g => !Sum.isLeft g) =
      (dropBlk L).map Sum.inr := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨b, a⟩ := y
    cases b
    · exact ih
    · exact ma_sh_filtR_false L

/-! ### The third test: the comparator -/

theorem ma_cm_step (st : Option Bool) (g : Option (Sy ⊕ Sy) × Option (Sy ⊕ Sy))
    (l : List (Option (Sy ⊕ Sy) × Option (Sy ⊕ Sy))) :
    (Universal.trRun cmδ (fun _ => []) st (g :: l)).any id =
      ((cmδ st g).2.any id || (Universal.trRun cmδ (fun _ => []) (cmδ st g).1 l).any id) :=
  List.any_append

theorem ma_cmpS_nil (st : Option Bool) : ∀ L : List Sy, cmpS st L [] = true
  | [] => rfl
  | (false, _) :: _ => rfl
  | (true, _) :: _ => rfl

/-- The comparator on two streams in lockstep finds an error iff the pure
comparison fails. -/
theorem ma_cm_zip : ∀ (L R : List Sy) (st : Option Bool),
    (Universal.trRun cmδ (fun _ => []) st
      (LTSRone.zipPad (L.map Sum.inl) (R.map Sum.inr))).any id = !cmpS st L R
  | [], [], st => by
    rw [List.map_nil, List.map_nil, LTSRone.zipPad]
    rfl
  | [], b :: R, st => by
    rw [List.map_nil, List.map_cons, LTSRone.zipPad, ma_cm_step]
    rfl
  | (false, a) :: L, [], st => by
    have ih := ma_cm_zip L [] st
    rw [List.map_nil, ma_cmpS_nil] at ih
    rw [List.map_nil, List.map_cons, LTSRone.zipPad, ma_cm_step]
    exact ih
  | (true, a) :: L, [], st => by
    have ih := ma_cm_zip L [] st
    rw [List.map_nil, ma_cmpS_nil] at ih
    rw [List.map_nil, List.map_cons, LTSRone.zipPad, ma_cm_step]
    exact ih
  | (false, a) :: L, (false, b) :: R, st => by
    rw [List.map_cons, List.map_cons, LTSRone.zipPad, ma_cm_step]
    exact ma_cm_zip L R (cmUpd st a b)
  | (true, v) :: L, (true, w) :: R, st => by
    rw [List.map_cons, List.map_cons, LTSRone.zipPad, ma_cm_step]
    show ((if cmOk st v w then [] else [true]).any id ||
      (Universal.trRun cmδ (fun _ => []) none
        (LTSRone.zipPad (L.map Sum.inl) (R.map Sum.inr))).any id) =
      !(cmOk st v w && cmpS none L R)
    rw [ma_cm_zip L R none]
    cases cmOk st v w <;> rfl
  | (false, a) :: L, (true, w) :: R, st => by
    rw [List.map_cons, List.map_cons, LTSRone.zipPad, ma_cm_step]
    rfl
  | (true, v) :: L, (false, b) :: R, st => by
    rw [List.map_cons, List.map_cons, LTSRone.zipPad, ma_cm_step]
    rfl

/-- The comparator, run on the two streams of the shifter in lockstep, finds
an error iff the lockstep comparison of the stream with itself without its
first literal fails. -/
theorem cmp_spec (L : List Sy) :
    (Universal.trRun cmδ (fun _ => []) none
      (LTSRone.zipFun Sum.isLeft (Universal.trRun shδ (fun _ => []) true L)).reverse).any id =
      !cmpS none L (dropBlk L) := by
  rw [LTSRone.zipFun, List.reverse_reverse, ma_sh_filtL, ma_sh_filtR]
  exact ma_cm_zip L (dropBlk L) none

/-! ### The verifier is computable in polynomial time -/

theorem ma_VA_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool bVA) :=
  LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp
    ⟨Universal.transducerComputable encodePair SSum.pkδ (fun _ => []) (false, none)⟩
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ SSum.Cell) → _) aδ
      (fun _ => []) ()⟩)
    (LTSRone.zipComputable (Sum.inl none : SSum.VG) Sum.isLeft))
    ⟨anyComputableInPolyTime (id : List (Option SSum.VG × Option SSum.VG) → _) SSum.bad1⟩

theorem ma_VB_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool bVB) :=
  LTSRone.ptComp (LTSRone.ptComp
    ⟨Universal.transducerComputable encodePair SSum.pkδ (fun _ => []) (false, none)⟩
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ SSum.Cell) → _) (onCells bδ)
      bFin bInit⟩)
    ⟨anyComputableInPolyTime (id : List Bool → _) id⟩

/-- The third test: the packer, the reader, one round, the selector, the
shifter, the lockstep machine, a reversal, the comparator, a scan. -/
theorem ma_VC_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool bVC) :=
  LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp
    (LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp
    ⟨Universal.transducerComputable encodePair SSum.pkδ (fun _ => []) (false, none)⟩
    ⟨Universal.transducerComputable (id : List (Option Bool ⊕ SSum.Cell) → _) (onCells rdδ)
      rdFin false⟩)
    (Clq.round_computable tkB selB))
    ⟨Universal.transducerComputable (id : List (Option (Lt (Option (BT × Fin 4)))) → _) slδ
      (fun _ => []) false⟩)
    ⟨Universal.transducerComputable (id : List Sy → _) shδ (fun _ => []) true⟩)
    (LTSRone.zipComputable (Sum.inl (false, false) : Sy ⊕ Sy) Sum.isLeft))
    (CSat.revComputable (Option (Sy ⊕ Sy) × Option (Sy ⊕ Sy))))
    ⟨Universal.transducerComputable
      (id : List (Option (Sy ⊕ Sy) × Option (Sy ⊕ Sy)) → _) cmδ (fun _ => []) none⟩)
    ⟨anyComputableInPolyTime (id : List Bool → _) id⟩

/-- The verifier is computable in polynomial time. -/
theorem bV_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool bV) := by
  obtain ⟨h1⟩ := ma_VA_computable
  obtain ⟨h2⟩ := ma_VB_computable
  obtain ⟨h3⟩ := ma_VC_computable
  exact ⟨bothComputableInPolyTime (fun a b : Bool => a && !b)
    (bothComputableInPolyTime (fun a b : Bool => !a && !b) h1 h2) h3⟩

end CBin

end

/-! ## Part 6. The verifier computes the tests: the reader, the round and the selector -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### The third test: the reader, the round and the selector -/

/-! #### The reader -/

/-- The runs of the cells of a certificate, after `n` units: every cell that
is not a unit ends a run with its tag, and the last run is closed with the
tag `BT.ot`. -/
def md_runs : ℕ → List CK → List (BT × ℕ)
  | n, [] => [(BT.ot, n)]
  | n, CK.unit :: K => md_runs (n + 1) K
  | n, CK.sgn _ :: K => (BT.sg, n) :: md_runs 0 K
  | n, CK.bit b :: K => (BT.bt b, n) :: md_runs 0 K
  | n, CK.pad :: K => (BT.bt false, n) :: md_runs 0 K
  | n, CK.endL v :: K => (BT.el v, n) :: md_runs 0 K
  | n, CK.endC :: K => (BT.ot, n) :: md_runs 0 K

theorem md_wd_cons {G : Type} (g : G) (n : ℕ) (L : List (G × ℕ)) :
    wd ((g, n) :: L) = List.replicate n Lt.u ++ Lt.e g :: wd L :=
  rd_wd_cons (g, n) L

theorem md_rd_cons (c : CK) (K : List CK) :
    Universal.trRun rdδ rdFin true (c :: K) =
      none :: some (ckLetter c) :: Universal.trRun rdδ rdFin true K := rfl

theorem md_rd_false (K : List CK) :
    Universal.trRun rdδ rdFin false K =
      some (Lt.e BT.start) :: Universal.trRun rdδ rdFin true K := by
  cases K <;> rfl

theorem md_rd_marks (K : List CK) :
    (Universal.trRun rdδ rdFin true K).countP Option.isNone = K.length := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    rw [md_rd_cons, List.countP_cons, List.countP_cons, ih]
    rfl

theorem md_rd_letters (K : List CK) : ∀ n : ℕ,
    List.replicate n Lt.u ++ (Universal.trRun rdδ rdFin true K).filterMap id =
      wd (md_runs n K) := by
  induction K with
  | nil =>
    intro n
    exact (md_wd_cons BT.ot n []).symm
  | cons c K ih =>
    intro n
    have h : (Universal.trRun rdδ rdFin true (c :: K)).filterMap id =
        ckLetter c :: (Universal.trRun rdδ rdFin true K).filterMap id := rfl
    rw [h]
    cases c with
    | unit =>
      show List.replicate n Lt.u ++ Lt.u :: _ = wd (md_runs (n + 1) K)
      rw [← ih (n + 1), List.replicate_succ', List.append_assoc]
      rfl
    | _ =>
      rw [show (Universal.trRun rdδ rdFin true K).filterMap id = wd (md_runs 0 K) from ih 0]
      exact (md_wd_cons _ n _).symm

/-- The reader on the kinds of the cells: the word of the runs, with the
empty first run, and one mark for every cell. -/
theorem md_reader (K : List CK) :
    (Universal.trRun rdδ rdFin false K).filterMap id = wd ((BT.start, 0) :: md_runs 0 K) ∧
      (Universal.trRun rdδ rdFin false K).countP Option.isNone = K.length := by
  rw [md_rd_false]
  refine ⟨?_, ?_⟩
  · rw [md_wd_cons, ← md_rd_letters K 0]
    rfl
  · rw [List.countP_cons, md_rd_marks]
    rfl

theorem md_tk_false (K : List CK) : ∀ n : ℕ, ∀ r ∈ md_runs n K, tkB r.1 = false := by
  induction K with
  | nil =>
    intro n r hr
    rw [List.mem_singleton.1 hr]
    rfl
  | cons c K ih =>
    intro n r hr
    cases c with
    | unit => exact ih (n + 1) r hr
    | _ =>
      rcases List.mem_cons.1 hr with rfl | h
      · rfl
      · exact ih 0 r h

/-! #### The round -/

/-- The runs of the copy `i` of the round. -/
def md_copy (i : ℕ) (L : List (BT × ℕ)) : List (Option (BT × Fin 4) × ℕ) :=
  L.map fun r => (some (r.1, cls (i + 1 - r.2)), r.2)

theorem md_copy_eq (i : ℕ) (L : List (BT × ℕ)) :
    (L.flatMap fun r => (some (r.1, cls (i + 1 - r.2)), r.2) ::
      (if selB r.1 then [((none : Option (BT × Fin 4)), i)] else [])) = md_copy i L := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.flatMap_cons, ih]
    rfl

theorem md_rnd (m : ℕ) (L : List (BT × ℕ)) :
    rnd m selB L = (List.range m).flatMap fun i => md_copy i L := by
  unfold rnd
  exact List.flatMap_congr fun i _ => md_copy_eq i L

/-! #### The selector -/

/-- The run of the selector. -/
abbrev md_sl (st : Bool) (z : List (Option (Lt (Option (BT × Fin 4))))) : List Sy :=
  Universal.trRun slδ (fun _ => []) st z

theorem md_sl_filter (z : List (Option (Lt (Option (BT × Fin 4))))) : ∀ st : Bool,
    md_sl st z = md_sl st ((z.filterMap id).map some) := by
  induction z with
  | nil =>
    intro st
    rfl
  | cons a z ih =>
    intro st
    cases a with
    | none => exact ih st
    | some a =>
      show (slδ st (some a)).2 ++ md_sl (slδ st (some a)).1 z =
        (slδ st (some a)).2 ++ md_sl (slδ st (some a)).1 ((z.filterMap id).map some)
      rw [ih]

theorem md_sl_units (st : Bool) (x : ℕ) (rest : List (Option (Lt (Option (BT × Fin 4))))) :
    md_sl st (List.replicate x (some Lt.u) ++ rest) = md_sl st rest := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

theorem md_dec_one (i n : ℕ) : decide ((cls (i + 1 - n)).val = 1) = decide (n = i) := by
  rw [decide_eq_decide, wr_cls_one]
  omega

/-- The selector on the runs of the cells in the copy `i`. -/
theorem md_sl_copy (i : ℕ) (K : List CK) : ∀ (n : ℕ) (st : Bool)
    (rest : List (Option (Lt (Option (BT × Fin 4))))),
    md_sl st ((wd (md_copy i (md_runs n K))).map some ++ rest) =
      selC i n st K ++ md_sl false rest := by
  induction K with
  | nil =>
    intro n st rest
    have h : md_copy i (md_runs n []) = [(some (BT.ot, cls (i + 1 - n)), n)] := rfl
    rw [h, wr_wd_cons, md_sl_units]
    rfl
  | cons c K ih =>
    intro n st rest
    cases c with
    | unit => exact ih (n + 1) st rest
    | sgn s =>
      have h : md_copy i (md_runs n (CK.sgn s :: K)) =
          (some (BT.sg, cls (i + 1 - n)), n) :: md_copy i (md_runs 0 K) := rfl
      rw [h, wr_wd_cons, md_sl_units]
      show md_sl (decide ((cls (i + 1 - n)).val = 1))
        ((wd (md_copy i (md_runs 0 K))).map some ++ rest) =
          selC i 0 (decide (n = i)) K ++ md_sl false rest
      rw [ih, md_dec_one]
    | bit b =>
      have h : md_copy i (md_runs n (CK.bit b :: K)) =
          (some (BT.bt b, cls (i + 1 - n)), n) :: md_copy i (md_runs 0 K) := rfl
      rw [h, wr_wd_cons, md_sl_units]
      show (if st then [(false, b)] else []) ++
        md_sl st ((wd (md_copy i (md_runs 0 K))).map some ++ rest) =
          ((if st then [(false, b)] else []) ++ selC i 0 st K) ++ md_sl false rest
      rw [ih, List.append_assoc]
    | pad =>
      have h : md_copy i (md_runs n (CK.pad :: K)) =
          (some (BT.bt false, cls (i + 1 - n)), n) :: md_copy i (md_runs 0 K) := rfl
      rw [h, wr_wd_cons, md_sl_units]
      show (if st then [(false, false)] else []) ++
        md_sl st ((wd (md_copy i (md_runs 0 K))).map some ++ rest) =
          ((if st then [(false, false)] else []) ++ selC i 0 st K) ++ md_sl false rest
      rw [ih, List.append_assoc]
    | endL v =>
      have h : md_copy i (md_runs n (CK.endL v :: K)) =
          (some (BT.el v, cls (i + 1 - n)), n) :: md_copy i (md_runs 0 K) := rfl
      rw [h, wr_wd_cons, md_sl_units]
      show (if st then [(true, v)] else []) ++
        md_sl false ((wd (md_copy i (md_runs 0 K))).map some ++ rest) =
          ((if st then [(true, v)] else []) ++ selC i 0 false K) ++ md_sl false rest
      rw [ih, List.append_assoc]
    | endC =>
      have h : md_copy i (md_runs n (CK.endC :: K)) =
          (some (BT.ot, cls (i + 1 - n)), n) :: md_copy i (md_runs 0 K) := rfl
      rw [h, wr_wd_cons, md_sl_units]
      exact ih 0 false rest

/-- The selector on all copies: the first run of a copy resets the state. -/
theorem md_sl_all (K : List CK) (I : List ℕ) :
    md_sl false ((wd (I.flatMap fun i => md_copy i ((BT.start, 0) :: md_runs 0 K))).map some) =
      I.flatMap fun i => selC i 0 false K := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have h : md_copy i ((BT.start, 0) :: md_runs 0 K) =
        (some (BT.start, cls (i + 1 - 0)), 0) :: md_copy i (md_runs 0 K) := rfl
    rw [List.flatMap_cons, List.flatMap_cons, rd_wd_append, List.map_append, h, wr_wd_cons,
      md_sl_units]
    show md_sl false ((wd (md_copy i (md_runs 0 K))).map some ++ _) = _
    rw [md_sl_copy, ih]

/-- The third test up to the selector: the reader, one round and the selector
compute the stream of all literals ordered by their identifiers, for every
list of cells. -/
theorem sel_spec (x c : List Bool) :
    Universal.trRun slδ (fun _ => []) false
      (roundF tkB selB (Universal.trRun (onCells rdδ) rdFin false (SSum.ssPack (x, c)))) =
      selAll ((SSum.ssCells c).map kd) := by
  rw [SSum.vm_pack, ma_onCells_run]
  obtain ⟨h1, h2⟩ := md_reader ((SSum.ssCells c).map kd)
  obtain ⟨a1, -⟩ := round_spec tkB selB _ _ BT.start _ h1 h2 rfl (md_tk_false _ 0)
  show md_sl false _ = _
  rw [md_sl_filter, a1, md_rnd, md_sl_all]
  rfl

end CBin

end

/-! ## Part 7. Well-formed certificates -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### The second test: the steps of the transducer

In the names `bp_s_xy` the letter `x` is the phase (`i` item, `u` units, `n` name, `p` pads)
and the letter `y` is the cell that is read (`u` unit, `s` sign, `b` bit, `p` padding, `e` end
of a literal, `c` end of a clause). All other steps write an error (`bp_err`). -/

theorem bp_run_cons (σ : BP × Bool) (a : CK) (K : List CK) :
    Universal.trRun bδ bFin σ (a :: K) =
      (bδ σ a).2 ++ Universal.trRun bδ bFin (bδ σ a).1 K := rfl

theorem bp_s_iu (sat : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.item, sat) (CK.unit :: K) =
      Universal.trRun bδ bFin (BP.units, sat) K := rfl

theorem bp_s_is (sat s : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.item, sat) (CK.sgn s :: K) =
      Universal.trRun bδ bFin (BP.name s, sat) K := rfl

theorem bp_s_ic (sat : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.item, sat) (CK.endC :: K) =
      (if sat then [] else [true]) ++ Universal.trRun bδ bFin (BP.item, false) K := rfl

theorem bp_s_uu (sat : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.units, sat) (CK.unit :: K) =
      Universal.trRun bδ bFin (BP.units, sat) K := rfl

theorem bp_s_us (sat s : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.units, sat) (CK.sgn s :: K) =
      Universal.trRun bδ bFin (BP.name s, sat) K := rfl

theorem bp_s_nb (sat s b : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.name s, sat) (CK.bit b :: K) =
      Universal.trRun bδ bFin (BP.name s, sat) K := rfl

theorem bp_s_np (sat s : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.name s, sat) (CK.pad :: K) =
      Universal.trRun bδ bFin (BP.pads s, sat) K := rfl

theorem bp_s_ne (sat s v : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.name s, sat) (CK.endL v :: K) =
      Universal.trRun bδ bFin (BP.item, sat || (s == v)) K := rfl

theorem bp_s_pp (sat s : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.pads s, sat) (CK.pad :: K) =
      Universal.trRun bδ bFin (BP.pads s, sat) K := rfl

theorem bp_s_pe (sat s v : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.pads s, sat) (CK.endL v :: K) =
      Universal.trRun bδ bFin (BP.item, sat || (s == v)) K := rfl

/-- A step that writes an error. -/
theorem bp_err {σ : BP × Bool} {a : CK} {K : List CK} (h : (bδ σ a).2 = [true]) :
    (Universal.trRun bδ bFin σ (a :: K)).any id ≠ false := by
  rw [bp_run_cons, h]
  simp only [List.cons_append, List.nil_append, List.any_cons, id_eq, Bool.true_or, ne_eq,
    Bool.true_eq_false, not_false_eq_true]

/-- The end of the cells outside the phase `item` is an error. -/
theorem bp_fin_err {σ : BP × Bool} (h : bFin σ = [true]) :
    (Universal.trRun bδ bFin σ []).any id ≠ false := by
  show (bFin σ).any id ≠ false
  rw [h]
  simp only [List.any_cons, id_eq, List.any_nil, Bool.or_false, ne_eq, Bool.true_eq_false,
    not_false_eq_true]

/-! ### The second test on a list of items -/

theorem bp_cells_lit (id : ℕ) (s : Bool) (bs : List Bool) (np : ℕ) (v : Bool) (K : List CK) :
    itCells (.lit id s bs np v) ++ K =
      List.replicate id CK.unit ++ CK.sgn s ::
        (bs.map CK.bit ++ (List.replicate np CK.pad ++ CK.endL v :: K)) := by
  simp only [itCells, List.append_assoc, List.cons_append, List.nil_append]

theorem bp_run_units (sat : Bool) (k : ℕ) (s : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.units, sat) (List.replicate k CK.unit ++ CK.sgn s :: K) =
      Universal.trRun bδ bFin (BP.name s, sat) K := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, bp_s_uu, ih]

theorem bp_run_iunits (sat : Bool) (k : ℕ) (s : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.item, sat) (List.replicate k CK.unit ++ CK.sgn s :: K) =
      Universal.trRun bδ bFin (BP.name s, sat) K := by
  cases k with
  | zero => rfl
  | succ k => rw [List.replicate_succ, List.cons_append, bp_s_iu, bp_run_units]

theorem bp_run_bits (sat s : Bool) (bs : List Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.name s, sat) (bs.map CK.bit ++ K) =
      Universal.trRun bδ bFin (BP.name s, sat) K := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons, List.cons_append, bp_s_nb, ih]

theorem bp_run_pads (sat s : Bool) (np : ℕ) (v : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.pads s, sat) (List.replicate np CK.pad ++ CK.endL v :: K) =
      Universal.trRun bδ bFin (BP.item, sat || (s == v)) K := by
  induction np with
  | zero => rfl
  | succ np ih => rw [List.replicate_succ, List.cons_append, bp_s_pp, ih]

theorem bp_run_npads (sat s : Bool) (np : ℕ) (v : Bool) (K : List CK) :
    Universal.trRun bδ bFin (BP.name s, sat) (List.replicate np CK.pad ++ CK.endL v :: K) =
      Universal.trRun bδ bFin (BP.item, sat || (s == v)) K := by
  cases np with
  | zero => rfl
  | succ np => rw [List.replicate_succ, List.cons_append, bp_s_np, bp_run_pads]

/-- The cells of a literal are read without an error; the clause is satisfied
if the sign of the literal is its value. -/
theorem bp_run_lit (sat : Bool) (id : ℕ) (s : Bool) (bs : List Bool) (np : ℕ) (v : Bool)
    (K : List CK) :
    Universal.trRun bδ bFin (BP.item, sat) (itCells (.lit id s bs np v) ++ K) =
      Universal.trRun bδ bFin (BP.item, sat || (s == v)) K := by
  rw [bp_cells_lit, bp_run_iunits, bp_run_bits, bp_run_npads]

/-- On the cells of a list of items the second test finds an error exactly if
some closed clause contains no literal whose sign is its value. -/
theorem bp_run_items (I : List Item) (sat : Bool) :
    (Universal.trRun bδ bFin (BP.item, sat) (I.flatMap itCells)).any id = !itSat sat I := by
  induction I generalizing sat with
  | nil => rfl
  | cons it I ih =>
    cases it with
    | lit id s bs np v =>
      have h := ih (sat || (s == v))
      rw [List.flatMap_cons, bp_run_lit]
      exact h
    | cend =>
      have h := ih false
      rw [List.flatMap_cons]
      show (Universal.trRun bδ bFin (BP.item, sat) (CK.endC :: I.flatMap itCells)).any id = _
      rw [bp_s_ic, List.any_append, h]
      cases sat <;> rfl

/-! ### The second test: an error-free run reads items -/

theorem bp_inv_pads (s : Bool) : ∀ (K : List CK) (sat : Bool),
    (Universal.trRun bδ bFin (BP.pads s, sat) K).any id = false →
      ∃ (np : ℕ) (v : Bool) (Kr : List CK), K = List.replicate np CK.pad ++ CK.endL v :: Kr ∧
        (Universal.trRun bδ bFin (BP.item, sat || (s == v)) Kr).any id = false := by
  intro K
  induction K with
  | nil =>
    intro sat h
    exact absurd h (bp_fin_err rfl)
  | cons a K ih =>
    intro sat h
    cases a with
    | pad =>
      rw [bp_s_pp] at h
      obtain ⟨np, v, Kr, rfl, hr⟩ := ih sat h
      exact ⟨np + 1, v, Kr, rfl, hr⟩
    | endL v =>
      rw [bp_s_pe] at h
      exact ⟨0, v, K, rfl, h⟩
    | _ => exact absurd h (bp_err rfl)

theorem bp_inv_name (s : Bool) : ∀ (K : List CK) (sat : Bool),
    (Universal.trRun bδ bFin (BP.name s, sat) K).any id = false →
      ∃ (bs : List Bool) (np : ℕ) (v : Bool) (Kr : List CK),
        K = bs.map CK.bit ++ (List.replicate np CK.pad ++ CK.endL v :: Kr) ∧
        (Universal.trRun bδ bFin (BP.item, sat || (s == v)) Kr).any id = false := by
  intro K
  induction K with
  | nil =>
    intro sat h
    exact absurd h (bp_fin_err rfl)
  | cons a K ih =>
    intro sat h
    cases a with
    | bit b =>
      rw [bp_s_nb] at h
      obtain ⟨bs, np, v, Kr, rfl, hr⟩ := ih sat h
      exact ⟨b :: bs, np, v, Kr, rfl, hr⟩
    | pad =>
      rw [bp_s_np] at h
      obtain ⟨np, v, Kr, rfl, hr⟩ := bp_inv_pads s K sat h
      exact ⟨[], np + 1, v, Kr, rfl, hr⟩
    | endL v =>
      rw [bp_s_ne] at h
      exact ⟨[], 0, v, K, rfl, h⟩
    | _ => exact absurd h (bp_err rfl)

theorem bp_inv_units : ∀ (K : List CK) (sat : Bool),
    (Universal.trRun bδ bFin (BP.units, sat) K).any id = false →
      ∃ (k : ℕ) (s : Bool) (Kr : List CK), K = List.replicate k CK.unit ++ CK.sgn s :: Kr ∧
        (Universal.trRun bδ bFin (BP.name s, sat) Kr).any id = false := by
  intro K
  induction K with
  | nil =>
    intro sat h
    exact absurd h (bp_fin_err rfl)
  | cons a K ih =>
    intro sat h
    cases a with
    | unit =>
      rw [bp_s_uu] at h
      obtain ⟨k, s, Kr, rfl, hr⟩ := ih sat h
      exact ⟨k + 1, s, Kr, rfl, hr⟩
    | sgn s =>
      rw [bp_s_us] at h
      exact ⟨0, s, K, rfl, h⟩
    | _ => exact absurd h (bp_err rfl)

/-- An error-free run from the phase `item` reads a list of items. -/
theorem bp_inv_items : ∀ (n : ℕ) (K : List CK), K.length ≤ n → ∀ sat : Bool,
    (Universal.trRun bδ bFin (BP.item, sat) K).any id = false →
      ∃ I : List Item, K = I.flatMap itCells := by
  intro n
  induction n with
  | zero =>
    intro K hK sat _
    have hnil : K = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], by rw [hnil]; rfl⟩
  | succ n ih =>
    intro K hK sat h
    cases K with
    | nil => exact ⟨[], rfl⟩
    | cons a K =>
      cases a with
      | unit =>
        rw [bp_s_iu] at h
        obtain ⟨k, s, K1, rfl, h1⟩ := bp_inv_units K sat h
        obtain ⟨bs, np, v, K2, rfl, h2⟩ := bp_inv_name s K1 sat h1
        have hl : K2.length ≤ n := by
          simp only [List.length_cons, List.length_append, List.length_replicate,
            List.length_map] at hK
          omega
        obtain ⟨I, rfl⟩ := ih K2 hl _ h2
        exact ⟨.lit (k + 1) s bs np v :: I, by
          simp only [List.flatMap_cons, itCells, List.replicate_succ, List.cons_append,
            List.append_assoc, List.nil_append]⟩
      | sgn s =>
        rw [bp_s_is] at h
        obtain ⟨bs, np, v, K2, rfl, h2⟩ := bp_inv_name s K sat h
        have hl : K2.length ≤ n := by
          simp only [List.length_cons, List.length_append, List.length_replicate,
            List.length_map] at hK
          omega
        obtain ⟨I, rfl⟩ := ih K2 hl _ h2
        exact ⟨.lit 0 s bs np v :: I, by
          simp only [List.flatMap_cons, itCells, List.replicate_zero, List.nil_append,
            List.cons_append, List.append_assoc]⟩
      | endC =>
        rw [bp_s_ic, List.any_append, Bool.or_eq_false_iff] at h
        have hl : K.length ≤ n := by
          simp only [List.length_cons] at hK
          omega
        obtain ⟨I, rfl⟩ := ih K hl _ h.2
        exact ⟨.cend :: I, rfl⟩
      | _ => exact absurd h (bp_err rfl)

/-- The second test, started between two rows with the flag `sat`, finds no
error exactly on the cells of a list of items in which every closed clause
contains a literal whose sign is its value (`itSat`). -/
theorem bp_parse (K : List CK) (sat : Bool) :
    (Universal.trRun bδ bFin (BP.item, sat) K).any id = false ↔
      ∃ I : List Item, K = I.flatMap itCells ∧ itSat sat I = true := by
  constructor
  · intro h
    obtain ⟨I, rfl⟩ := bp_inv_items K.length K le_rfl sat h
    rw [bp_run_items, Bool.not_eq_false'] at h
    exact ⟨I, rfl, h⟩
  · rintro ⟨I, rfl, h⟩
    exact (bp_run_items I sat).trans (congrArg Bool.not h)

/-! ### The tokens spelled by a list of items -/

theorem bp_strip_cons (a : CK) (K : List CK) : strip (a :: K) = stripC a ++ strip K := rfl

theorem bp_strip_append (K Kr : List CK) : strip (K ++ Kr) = strip K ++ strip Kr := by
  simp only [strip, List.flatMap_append]

theorem bp_strip_units (k : ℕ) : strip (List.replicate k CK.unit) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, bp_strip_cons, ih]; rfl

theorem bp_strip_pads (k : ℕ) : strip (List.replicate k CK.pad) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, bp_strip_cons, ih]; rfl

theorem bp_strip_bits (bs : List Bool) : strip (bs.map CK.bit) = bs.map some := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons, bp_strip_cons, ih]; rfl

theorem bp_strip_item (it : Item) : strip (itCells it) = (itRow it).map some ++ [none] := by
  cases it with
  | lit id s bs np v =>
    simp only [itCells, bp_strip_append, bp_strip_cons, bp_strip_units, bp_strip_bits,
      bp_strip_pads]
    rfl
  | cend => rfl

/-- The tokens spelled by the cells of a list of items are the rows of the
items, each with its end. -/
theorem bp_strip (I : List Item) : strip (I.flatMap itCells) = SSum.vc_spell (I.map itRow) := by
  induction I with
  | nil => rfl
  | cons it I ih =>
    rw [List.flatMap_cons, bp_strip_append, bp_strip_item, ih]
    rfl

/-! ### The stream of the literals with a given identifier -/

theorem bp_sel_units (i : ℕ) (st : Bool) (k : ℕ) (K : List CK) : ∀ n : ℕ,
    selC i n st (List.replicate k CK.unit ++ K) = selC i (n + k) st K := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    rw [List.replicate_succ, List.cons_append]
    show selC i (n + 1) st (List.replicate k CK.unit ++ K) = _
    rw [ih, Nat.add_assoc, Nat.add_comm 1 k]

theorem bp_sel_bits (i : ℕ) (st : Bool) (bs : List Bool) (K : List CK) :
    selC i 0 st (bs.map CK.bit ++ K) =
      (if st then bs.map (fun b => (false, b)) else []) ++ selC i 0 st K := by
  induction bs with
  | nil => cases st <;> rfl
  | cons b bs ih =>
    rw [List.map_cons, List.cons_append]
    show (if st then [(false, b)] else []) ++ selC i 0 st (bs.map CK.bit ++ K) = _
    rw [ih]
    cases st <;> rfl

theorem bp_sel_pads (i : ℕ) (st : Bool) (np : ℕ) (K : List CK) :
    selC i 0 st (List.replicate np CK.pad ++ K) =
      (if st then List.replicate np (false, false) else []) ++ selC i 0 st K := by
  induction np with
  | zero => cases st <;> rfl
  | succ np ih =>
    rw [List.replicate_succ, List.cons_append]
    show (if st then [(false, false)] else []) ++
      selC i 0 st (List.replicate np CK.pad ++ K) = _
    rw [ih]
    cases st <;> rfl

theorem bp_sel_lit (i id : ℕ) (s : Bool) (bs : List Bool) (np : ℕ) (v : Bool) (K : List CK) :
    selC i 0 false (itCells (.lit id s bs np v) ++ K) =
      (itBlk i (.lit id s bs np v)).flatMap blkS ++ selC i 0 false K := by
  have h1 : selC i 0 false (itCells (.lit id s bs np v) ++ K) =
      (if decide (id = i) then bs.map (fun b => (false, b)) else []) ++
        ((if decide (id = i) then List.replicate np (false, false) else []) ++
          ((if decide (id = i) then [(true, v)] else []) ++ selC i 0 false K)) := by
    rw [bp_cells_lit, bp_sel_units, Nat.zero_add]
    show selC i 0 (decide (id = i)) _ = _
    rw [bp_sel_bits, bp_sel_pads]
    rfl
  rw [h1]
  by_cases h : id = i
  · subst h
    simp only [decide_true, ↓reduceIte, List.cons_append, List.nil_append, itBlk,
      List.flatMap_cons, blkS, List.map_append, List.map_replicate, List.append_assoc,
      List.flatMap_nil, List.append_nil]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append, itBlk,
      List.flatMap_nil]

/-- The stream of the literals with identifier `i` in the cells of a list of
items: the padded names and the values of the items with identifier `i`. -/
theorem bp_selC (i : ℕ) (I : List Item) :
    selC i 0 false (I.flatMap itCells) = (I.flatMap (itBlk i)).flatMap blkS := by
  induction I with
  | nil => rfl
  | cons it I ih =>
    cases it with
    | lit id s bs np v =>
      rw [List.flatMap_cons, bp_sel_lit, ih, List.flatMap_cons, List.flatMap_append]
    | cend =>
      rw [List.flatMap_cons, List.flatMap_cons]
      exact ih

/-! ### Identifiers and rows -/

/-- The identifier of a literal is smaller than the number of cells. -/
theorem bp_id_lt {I : List Item} {id : ℕ} {s : Bool} {bs : List Bool} {np : ℕ} {v : Bool}
    (h : Item.lit id s bs np v ∈ I) : id < (I.flatMap itCells).length := by
  obtain ⟨I1, I2, rfl⟩ := List.append_of_mem h
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append, itCells,
    List.length_replicate, List.length_cons]
  omega

/-- The rows of the tokens spelled by a list of rows, followed by tokens
without an end of a row. -/
theorem bp_grp_spell (R : List (List Bool)) (l : List (Option Bool)) (h : ∀ u ∈ l, u ≠ none) :
    SSum.ssGrp [] (SSum.vc_spell R ++ l) = R := by
  induction R with
  | nil => exact SSum.vs_grp_rest l h []
  | cons r R ih =>
    have e : SSum.vc_spell (r :: R) ++ l = r.map some ++ none :: (SSum.vc_spell R ++ l) := by
      simp only [SSum.vc_spell, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append]
    rw [e, SSum.vs_grp_row, ih]
    rfl

end CBin

end

/-! ## Part 8. The comparison of the stream of literals -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### The comparison of a stream of literals with the same stream without its first literal -/

/-- The state of the comparison after two names of the same width with the
values `A` and `B`, when the state before them was `st`. -/
def bq_st (st : Option Bool) (A B : ℕ) : Option Bool :=
  if A < B then some true else if B < A then some false else st

theorem bq_st_lt (st : Option Bool) {A B : ℕ} (h : A < B) : bq_st st A B = some true :=
  ite_eq_left h

theorem bq_st_gt (st : Option Bool) {A B : ℕ} (h : B < A) : bq_st st A B = some false := by
  rw [bq_st, ite_eq_right (Nat.lt_asymm h), ite_eq_left h]

theorem bq_st_eq (st : Option Bool) (A : ℕ) : bq_st st A A = st := by
  rw [bq_st, ite_eq_right (Nat.lt_irrefl A), ite_eq_right (Nat.lt_irrefl A)]

/-- One more position in front of two names: names are read from the least
significant bit, so an earlier position counts less than all later ones. -/
theorem bq_st_upd (st : Option Bool) (x y : Bool) (A B : ℕ) :
    bq_st (cmUpd st x y) A B =
      bq_st st ((if x then 1 else 0) + 2 * A) ((if y then 1 else 0) + 2 * B) := by
  rcases lt_trichotomy A B with h | h | h
  · rw [bq_st_lt _ h, bq_st_lt _ (by split_ifs <;> omega)]
  · subst h
    cases x <;> cases y <;> simp [bq_st, cmUpd]
  · rw [bq_st_gt _ h, bq_st_gt _ (by split_ifs <;> omega)]

/-- The condition at the ends of two literals, in terms of the values of the
names. -/
theorem bq_ok (A B : ℕ) (v w : Bool) :
    cmOk (bq_st none A B) v w = true ↔ A < B ∨ (A = B ∧ v = w) := by
  rcases lt_trichotomy A B with h | h | h
  · rw [bq_st_lt _ h]
    exact ⟨fun _ => Or.inl h, fun _ => rfl⟩
  · subst h
    rw [bq_st_eq]
    simp [cmOk]
  · rw [bq_st_gt _ h]
    constructor
    · intro h'
      exact absurd h' Bool.false_ne_true
    · rintro (h' | ⟨h', _⟩) <;> omega

/-- The comparison succeeds when the second stream is empty. -/
theorem bq_cmp_nil (st : Option Bool) (L : List Sy) : cmpS st L [] = true := by
  cases L <;> rfl

/-- Two names of the same width in front of two streams: the comparison reads
them and continues in the state given by their values. -/
theorem bq_bits (a : List Bool) : ∀ (b : List Bool) (st : Option Bool) (L R : List Sy),
    a.length = b.length →
    cmpS st (a.map (fun z => (false, z)) ++ L) (b.map (fun z => (false, z)) ++ R) =
      cmpS (bq_st st (SSum.bitsVal a) (SSum.bitsVal b)) L R := by
  induction a with
  | nil =>
    intro b st L R h
    cases b with
    | nil =>
      show cmpS st L R = cmpS (bq_st st 0 0) L R
      rw [bq_st_eq]
    | cons y b => simp at h
  | cons x a ih =>
    intro b st L R h
    cases b with
    | nil => simp at h
    | cons y b =>
      have h' : a.length = b.length := by simpa using h
      show cmpS (cmUpd st x y) (a.map (fun z => (false, z)) ++ L)
        (b.map (fun z => (false, z)) ++ R) = _
      rw [ih b _ L R h', bq_st_upd]
      rfl

/-- Two literals of different widths: an end faces a position, and the
comparison fails. -/
theorem bq_len (a : List Bool) : ∀ (b : List Bool) (st : Option Bool) (v w : Bool)
    (L R : List Sy), a.length ≠ b.length →
    cmpS st (a.map (fun z => (false, z)) ++ (true, v) :: L)
      (b.map (fun z => (false, z)) ++ (true, w) :: R) = false := by
  induction a with
  | nil =>
    intro b st v w L R h
    cases b with
    | nil => exact absurd rfl h
    | cons y b => rfl
  | cons x a ih =>
    intro b st v w L R h
    cases b with
    | nil => rfl
    | cons y b =>
      have h' : a.length ≠ b.length := by simpa using h
      exact ih b (cmUpd st x y) v w L R h'

/-- The symbols of a literal in front of a stream. -/
theorem bq_blkS_append (p : List Bool × Bool) (L : List Sy) :
    blkS p ++ L = p.1.map (fun z => (false, z)) ++ (true, p.2) :: L :=
  List.append_assoc _ _ _

/-- One literal against one literal: the two are related, and the comparison
continues behind them from the initial state. -/
theorem bq_blk (p q : List Bool × Bool) (L R : List Sy) :
    cmpS none (blkS p ++ L) (blkS q ++ R) = true ↔ blkLe p q ∧ cmpS none L R = true := by
  rw [bq_blkS_append, bq_blkS_append]
  by_cases hlen : p.1.length = q.1.length
  · rw [bq_bits p.1 q.1 none _ _ hlen]
    show (cmOk (bq_st none (SSum.bitsVal p.1) (SSum.bitsVal q.1)) p.2 q.2 &&
      cmpS none L R) = true ↔ _
    rw [Bool.and_eq_true, bq_ok]
    exact ⟨fun h => ⟨⟨hlen, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  · rw [bq_len p.1 q.1 none p.2 q.2 L R hlen]
    constructor
    · intro h
      exact absurd h Bool.false_ne_true
    · rintro ⟨⟨h, _⟩, _⟩
      exact absurd h hlen

/-- `dropBlk` removes the positions of the first name and its end. -/
theorem bq_drop (a : List Bool) (v : Bool) (L : List Sy) :
    dropBlk (a.map (fun z => (false, z)) ++ (true, v) :: L) = L := by
  induction a with
  | nil => rfl
  | cons x a ih => exact ih

/-- `dropBlk` removes the first literal. -/
theorem bq_drop_blk (p : List Bool × Bool) (L : List Sy) : dropBlk (blkS p ++ L) = L := by
  rw [bq_blkS_append, bq_drop]

/-- The relation between neighbours is transitive. -/
theorem bq_trans {p q r : List Bool × Bool} (h1 : blkLe p q) (h2 : blkLe q r) : blkLe p r := by
  obtain ⟨l1, v1⟩ := h1
  obtain ⟨l2, v2⟩ := h2
  refine ⟨l1.trans l2, ?_⟩
  rcases v1 with v1 | ⟨e1, w1⟩
  · rcases v2 with v2 | ⟨e2, w2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rcases v2 with v2 | ⟨e2, w2⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨e1.trans e2, w1.trans w2⟩

/-- A literal in front of a stream of literals, against that stream: the
comparison succeeds iff the literal and the literals of the stream are
related pairwise. -/
theorem bq_cons (B : List (List Bool × Bool)) : ∀ p : List Bool × Bool,
    cmpS none (blkS p ++ B.flatMap blkS) (B.flatMap blkS) = true ↔
      (p :: B).Pairwise blkLe := by
  induction B with
  | nil =>
    intro p
    exact ⟨fun _ => List.pairwise_singleton _ _, fun _ => bq_cmp_nil _ _⟩
  | cons q B ih =>
    intro p
    rw [List.flatMap_cons, bq_blk, ih q, List.pairwise_cons (a := p)]
    constructor
    · rintro ⟨hpq, hq⟩
      refine ⟨?_, hq⟩
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hpq
      · exact bq_trans hpq (List.rel_of_pairwise_cons hq hr)
    · rintro ⟨hp, hq⟩
      exact ⟨hp q List.mem_cons_self, hq⟩

/-- The comparison of a stream of literals with the same stream without its
first literal succeeds iff the literals are related pairwise: all names have
the same width, the values of the names do not decrease, and literals with
names of equal value carry equal values. -/
theorem bq_chain (B : List (List Bool × Bool)) :
    cmpS none (B.flatMap blkS) (dropBlk (B.flatMap blkS)) = true ↔ B.Pairwise blkLe := by
  cases B with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => rfl⟩
  | cons p B =>
    rw [List.flatMap_cons, bq_drop_blk]
    exact bq_cons B p

end CBin

end

/-! ## Part 9. Soundness of the three tests -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### Soundness of the three tests -/

/-- In a list that is pairwise related by `blkLe`, equal names carry equal
values. -/
theorem bs_pw_val : ∀ S : List (List Bool × Bool), S.Pairwise blkLe →
    ∀ p ∈ S, ∀ q ∈ S, SSum.bitsVal p.1 = SSum.bitsVal q.1 → p.2 = q.2 := by
  intro S
  induction S with
  | nil =>
    intro _ p hp
    exact absurd hp List.not_mem_nil
  | cons a l ih =>
    intro hpw p hp q hq he
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hp with hpa | hp'
    · rcases List.mem_cons.mp hq with hqa | hq'
      · rw [hpa, hqa]
      · subst hpa
        rcases (hpw.1 q hq').2 with hlt | ⟨_, hv⟩
        · omega
        · exact hv
    · rcases List.mem_cons.mp hq with hqa | hq'
      · subst hqa
        rcases (hpw.1 p hp').2 with hlt | ⟨_, hv⟩
        · omega
        · exact hv.symm
      · exact ih hpw.2 p hp' q hq' he

/-- The padded names of the literals of a list of items with their values, in
the order of the stream of the third test. -/
def bs_blks (I : List Item) : List (List Bool × Bool) :=
  (List.range (I.flatMap itCells).length).flatMap fun i => I.flatMap (itBlk i)

/-- The stream of the third test consists of the symbols of these blocks. -/
theorem bs_selAll (I : List Item) :
    selAll (I.flatMap itCells) = (bs_blks I).flatMap blkS := by
  show ((List.range (I.flatMap itCells).length).flatMap fun i =>
    selC i 0 false (I.flatMap itCells)) = _
  rw [bs_blks, List.flatMap_assoc]
  simp only [bp_selC]

/-- Every literal of a list of items occurs among its blocks. -/
theorem bs_mem_blks {I : List Item} {id : ℕ} {s : Bool} {bs : List Bool} {np : ℕ} {v : Bool}
    (h : Item.lit id s bs np v ∈ I) : (bs ++ List.replicate np false, v) ∈ bs_blks I := by
  refine List.mem_flatMap.mpr ⟨id, List.mem_range.mpr (bp_id_lt h), ?_⟩
  refine List.mem_flatMap.mpr ⟨_, h, ?_⟩
  show (bs ++ List.replicate np false, v) ∈
    (if id = id then [(bs ++ List.replicate np false, v)] else [])
  rw [ite_eq_left rfl]
  exact List.mem_cons_self

/-- The assignment read off a list of names with values: the index `n` is
true if some name with the value `n` carries the value `true`. -/
def bs_sig (S : List (List Bool × Bool)) (n : ℕ) : Bool :=
  S.any fun p => decide (SSum.bitsVal p.1 = n) && p.2

/-- If equal names carry equal values, this assignment gives every name its
value. -/
theorem bs_sig_val (S : List (List Bool × Bool))
    (h : ∀ p ∈ S, ∀ q ∈ S, SSum.bitsVal p.1 = SSum.bitsVal q.1 → p.2 = q.2)
    (p : List Bool × Bool) (hp : p ∈ S) : bs_sig S (SSum.bitsVal p.1) = p.2 := by
  cases hv : p.2 with
  | false =>
    rw [bs_sig, List.any_eq_false]
    intro q hq hq2
    rw [Bool.and_eq_true, decide_eq_true_iff] at hq2
    have h1 := h q hq p hp hq2.1
    rw [hq2.2, hv] at h1
    exact Bool.noConfusion h1
  | true =>
    rw [bs_sig, List.any_eq_true]
    refine ⟨p, hp, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨rfl, hv⟩

/-- An assignment that gives every literal of a list of items its value
satisfies the formula of the rows of the items, if every closed clause
contains a literal whose sign is its value. -/
theorem bs_eval (σ : ℕ → Bool) : ∀ (I : List Item) (cur : Clause) (sat : Bool),
    (sat = true → clauseEval σ cur = true) → itSat sat I = true →
    (∀ id s bs np v, Item.lit id s bs np v ∈ I → σ (SSum.bitsVal bs) = v) →
    cnfEval σ (rowsCnf cur (I.map itRow)) = true := by
  intro I
  induction I with
  | nil =>
    intro cur sat _ _ _
    rfl
  | cons it I ih =>
    intro cur sat hc hs hv
    cases it with
    | lit id s bs np v =>
      show cnfEval σ (rowsCnf (cur ++ [(s, SSum.bitsVal bs)]) (I.map itRow)) = true
      refine ih _ (sat || (s == v)) ?_ hs fun id' s' bs' np' v' hm =>
        hv id' s' bs' np' v' (List.mem_cons_of_mem _ hm)
      intro hsv
      rw [Bool.or_eq_true] at hsv
      have hval : σ (SSum.bitsVal bs) = v := hv id s bs np v List.mem_cons_self
      show (cur ++ [(s, SSum.bitsVal bs)]).any (litEval σ) = true
      rw [List.any_append, Bool.or_eq_true]
      rcases hsv with h1 | h1
      · exact Or.inl (hc h1)
      · refine Or.inr ?_
        show (litEval σ (s, SSum.bitsVal bs) || false) = true
        rw [Bool.or_false]
        show (σ (SSum.bitsVal bs) == s) = true
        rw [hval, beq_iff_eq]
        exact (beq_iff_eq.mp h1).symm
    | cend =>
      have hs' : (sat && itSat false I) = true := hs
      rw [Bool.and_eq_true] at hs'
      show (clauseEval σ cur && cnfEval σ (rowsCnf [] (I.map itRow))) = true
      rw [Bool.and_eq_true]
      exact ⟨hc hs'.1, ih [] false (fun h => Bool.noConfusion h) hs'.2 fun id s bs np v hm =>
        hv id s bs np v (List.mem_cons_of_mem _ hm)⟩

/-- Soundness of the three tests: if they accept the tokens `T` together
with the kinds `K` of the cells of some certificate, then the formula coded
by the complete rows of `T` is satisfiable. -/
theorem certOK_sound (T : List (Option Bool)) (K : List CK) (h : certOK T K) :
    Satisfiable (rowsCnf [] (SSum.ssGrp [] T)) := by
  obtain ⟨⟨hpre, hrest⟩, hB, hD⟩ := h
  obtain ⟨I, rfl, hsat⟩ := (bp_parse K false).mp hB
  obtain ⟨t, rfl⟩ := hpre
  rw [List.drop_left] at hrest
  have hrows : SSum.ssGrp [] (strip (I.flatMap itCells) ++ t) = I.map itRow := by
    rw [bp_strip]
    exact bp_grp_spell _ _ hrest
  rw [hrows]
  rw [bs_selAll] at hD
  have hcons := bs_pw_val _ ((bq_chain (bs_blks I)).mp hD)
  refine ⟨bs_sig (bs_blks I), bs_eval _ I [] false (fun h => Bool.noConfusion h) hsat ?_⟩
  intro id s bs np v hm
  have h1 : bs_sig (bs_blks I) (SSum.bitsVal (bs ++ List.replicate np false)) = v :=
    bs_sig_val _ hcons _ (bs_mem_blks hm)
  rwa [SSum.bitsVal_append_false] at h1

end CBin

end

/-! ## Part 10. The honest certificate passes the three tests -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### Completeness of the pure tests: the honest certificate -/

/-! #### Cells and bits -/

theorem bc_cells_cons (c : CK) (l : List Bool) :
    (SSum.ssCells (ckBits c ++ l)).map kd = c :: (SSum.ssCells l).map kd := by
  cases c with
  | unit => rfl
  | sgn s => cases s <;> rfl
  | bit b => cases b <;> rfl
  | pad => rfl
  | endL v => cases v <;> rfl
  | endC => rfl

/-- The cells of the bits of a list of kinds have these kinds. -/
theorem kd_ckBits (K : List CK) : (SSum.ssCells (K.flatMap ckBits)).map kd = K := by
  induction K with
  | nil => rfl
  | cons c K ih => rw [List.flatMap_cons, bc_cells_cons, ih]

theorem bc_bits_len (c : CK) : (ckBits c).length = 4 := by
  cases c <;> rfl

/-- A list of kinds is written with four bits for each kind. -/
theorem ckBits_length (K : List CK) : (K.flatMap ckBits).length = 4 * K.length := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    rw [List.flatMap_cons, List.length_append, ih, bc_bits_len, List.length_cons]
    omega

/-! #### The rows of the honest certificate -/

theorem bc_itRow (σ : ℕ → Bool) (W : ℕ) (R : List (List Bool)) (r : List Bool) :
    itRow (certIt σ W R r) = r := by
  cases r <;> rfl

theorem bc_map_itRow (σ : ℕ → Bool) (W : ℕ) (R R' : List (List Bool)) :
    (R'.map (certIt σ W R)).map itRow = R' := by
  induction R' with
  | nil => rfl
  | cons r R' ih => rw [List.map_cons, List.map_cons, ih, bc_itRow]

/-! #### The first test -/

theorem bc_testA (σ : ℕ → Bool) (T : List (Option Bool)) :
    strip (certK σ T.length (SSum.ssGrp [] T)) <+: T ∧
      ∀ u ∈ T.drop (strip (certK σ T.length (SSum.ssGrp [] T))).length, u ≠ none := by
  have h1 : strip (certK σ T.length (SSum.ssGrp [] T)) = SSum.vc_spell (SSum.ssGrp [] T) := by
    show strip (((SSum.ssGrp [] T).map (certIt σ T.length (SSum.ssGrp [] T))).flatMap itCells) = _
    rw [bp_strip, bc_map_itRow]
  obtain ⟨tl, h2, h3⟩ := SSum.vc_toks T []
  rw [List.map_nil, List.nil_append] at h3
  rw [h1]
  generalize SSum.vc_spell (SSum.ssGrp [] T) = P at h3 ⊢
  subst h3
  refine ⟨List.prefix_append P tl, ?_⟩
  rw [List.drop_left]
  exact h2

/-! #### The second test -/

theorem bc_itSat (σ : ℕ → Bool) (W : ℕ) (R : List (List Bool)) :
    ∀ (R' : List (List Bool)) (cur : Clause), cnfEval σ (rowsCnf cur R') = true →
      itSat (cur.any (litEval σ)) (R'.map (certIt σ W R)) = true := by
  intro R'
  induction R' with
  | nil => intro cur _; rfl
  | cons r R' ih =>
    intro cur h
    cases r with
    | nil =>
      have h1 : cnfEval σ (rowsCnf cur ([] :: R')) =
          (cur.any (litEval σ) && cnfEval σ (rowsCnf [] R')) := rfl
      rw [h1, Bool.and_eq_true] at h
      have h2 := ih [] h.2
      show (cur.any (litEval σ) && itSat false (R'.map (certIt σ W R))) = true
      rw [h.1, Bool.true_and]
      exact h2
    | cons s bs =>
      have h1 : rowsCnf cur ((s :: bs) :: R') = rowsCnf (cur ++ [(s, SSum.bitsVal bs)]) R' := rfl
      rw [h1] at h
      have h2 := ih _ h
      have h3 : (cur ++ [(s, SSum.bitsVal bs)]).any (litEval σ) =
          (cur.any (litEval σ) || (s == σ (SSum.bitsVal bs))) := by
        rw [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        show (_ || (σ (SSum.bitsVal bs) == s)) = _
        rw [Bool.beq_comm]
      rw [h3] at h2
      exact h2

theorem bc_testB (σ : ℕ → Bool) (T : List (Option Bool))
    (h : cnfEval σ (rowsCnf [] (SSum.ssGrp [] T)) = true) :
    (Universal.trRun bδ bFin bInit (certK σ T.length (SSum.ssGrp [] T))).any id = false :=
  (bp_parse _ false).mpr ⟨_, rfl, bc_itSat σ T.length _ _ [] h⟩

/-! #### The identifiers -/

theorem bc_countP_lt {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) →
      ∀ a ∈ l, q a = true → p a = false → l.countP p < l.countP q := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons b l ih =>
    intro h a ha hq hp
    rw [List.countP_cons, List.countP_cons]
    have hl : ∀ x ∈ l, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp ha with rfl | ha'
    · have h1 : l.countP p ≤ l.countP q := List.countP_mono_left hl
      rw [ite_eq_left hq, ite_eq_right (by rw [hp]; simp)]
      omega
    · have h1 := ih hl a ha' hq hp
      have h2 : (if p b = true then 1 else 0) ≤ (if q b = true then 1 else 0) := by
        by_cases hb : p b = true
        · rw [ite_eq_left hb, ite_eq_left (h b List.mem_cons_self hb)]
        · rw [ite_eq_right hb]
          exact Nat.zero_le _
      omega

/-- The identifier is strictly monotone in the name on the nonempty rows. -/
theorem bc_rowId_lt (R : List (List Bool)) (r r' : List Bool) (hr : r ∈ R) (hne : r ≠ [])
    (h : nmVal r < nmVal r') : rowId R r < rowId R r' := by
  refine bc_countP_lt _ _ R ?_ r hr ?_ ?_
  · intro x _ hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 h⟩
  · cases r with
    | nil => exact absurd rfl hne
    | cons s bs => simpa using h
  · simp

/-! #### The third test -/

theorem bc_mem_blk (σ : ℕ → Bool) (W : ℕ) (R : List (List Bool)) (i : ℕ)
    (x : List Bool × Bool) (R' : List (List Bool))
    (hx : x ∈ (R'.map (certIt σ W R)).flatMap (itBlk i)) :
    ∃ s bs, (s :: bs) ∈ R' ∧ rowId R (s :: bs) = i ∧
      x = (bs ++ List.replicate (W - bs.length) false, σ (SSum.bitsVal bs)) := by
  rw [List.mem_flatMap] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  cases r with
  | nil => simp [certIt, itBlk] at hxa
  | cons s bs =>
    refine ⟨s, bs, hr, ?_⟩
    have h1 : itBlk i (certIt σ W R (s :: bs)) =
        if rowId R (s :: bs) = i then
          [(bs ++ List.replicate (W - bs.length) false, σ (SSum.bitsVal bs))] else [] := rfl
    rw [h1] at hxa
    by_cases hid : rowId R (s :: bs) = i
    · rw [ite_eq_left hid, List.mem_singleton] at hxa
      exact ⟨hid, hxa⟩
    · rw [ite_eq_right hid] at hxa
      simp at hxa

theorem bc_blkLe (σ : ℕ → Bool) (T : List (Option Bool)) (i j : ℕ) (hij : i ≤ j)
    (x y : List Bool × Bool)
    (hx : x ∈ ((SSum.ssGrp [] T).map (certIt σ T.length (SSum.ssGrp [] T))).flatMap (itBlk i))
    (hy : y ∈ ((SSum.ssGrp [] T).map (certIt σ T.length (SSum.ssGrp [] T))).flatMap (itBlk j)) :
    blkLe x y := by
  obtain ⟨s, bs, hr, hi, rfl⟩ := bc_mem_blk σ T.length _ i x _ hx
  obtain ⟨s', bs', hr', hj, rfl⟩ := bc_mem_blk σ T.length _ j y _ hy
  have hl := SSum.vc_grp_len T [] _ hr
  have hl' := SSum.vc_grp_len T [] _ hr'
  simp only [List.length_cons, List.length_nil] at hl hl'
  refine ⟨?_, ?_⟩
  · show (bs ++ List.replicate (T.length - bs.length) false).length =
        (bs' ++ List.replicate (T.length - bs'.length) false).length
    rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate]
    omega
  · show SSum.bitsVal (bs ++ List.replicate (T.length - bs.length) false) <
          SSum.bitsVal (bs' ++ List.replicate (T.length - bs'.length) false) ∨
        (SSum.bitsVal (bs ++ List.replicate (T.length - bs.length) false) =
          SSum.bitsVal (bs' ++ List.replicate (T.length - bs'.length) false) ∧
          σ (SSum.bitsVal bs) = σ (SSum.bitsVal bs'))
    rw [SSum.bitsVal_append_false, SSum.bitsVal_append_false]
    rcases Nat.lt_trichotomy (SSum.bitsVal bs) (SSum.bitsVal bs') with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [h]⟩
    · exfalso
      have h1 := bc_rowId_lt _ (s' :: bs') (s :: bs) hr' (by simp) h
      omega

theorem bc_pairwise (σ : ℕ → Bool) (T : List (Option Bool)) (n : ℕ) :
    ((List.range n).flatMap fun i =>
      ((SSum.ssGrp [] T).map (certIt σ T.length (SSum.ssGrp [] T))).flatMap (itBlk i)).Pairwise
        blkLe := by
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => List.pairwise_of_forall_mem_list fun x hx y hy =>
    bc_blkLe σ T i i (Nat.le_refl i) x y hx hy, ?_⟩
  exact List.pairwise_lt_range.imp fun hij x hx y hy =>
    bc_blkLe σ T _ _ (Nat.le_of_lt hij) x y hx hy

theorem bc_testC (σ : ℕ → Bool) (T : List (Option Bool)) :
    cmpS none (selAll (certK σ T.length (SSum.ssGrp [] T)))
      (dropBlk (selAll (certK σ T.length (SSum.ssGrp [] T)))) = true := by
  have h1 : selAll (certK σ T.length (SSum.ssGrp [] T)) =
      ((List.range (certK σ T.length (SSum.ssGrp [] T)).length).flatMap fun i =>
        ((SSum.ssGrp [] T).map (certIt σ T.length (SSum.ssGrp [] T))).flatMap
          (itBlk i)).flatMap blkS := by
    rw [List.flatMap_assoc]
    show ((List.range _).flatMap fun i => selC i 0 false
      (((SSum.ssGrp [] T).map (certIt σ T.length (SSum.ssGrp [] T))).flatMap itCells)) = _
    simp only [bp_selC]
  rw [h1]
  exact (bq_chain _).mpr (bc_pairwise σ T _)

/-! #### The size of the honest certificate -/

theorem bc_flatMap_len {α β : Type} (f : α → List β) (n : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (f a).length ≤ n) → (l.flatMap f).length ≤ l.length * n := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem bc_item_len (σ : ℕ → Bool) (W : ℕ) (R : List (List Bool)) (r : List Bool)
    (h : r.length ≤ W) : (itCells (certIt σ W R r)).length ≤ R.length + W + 2 := by
  cases r with
  | nil =>
    show 1 ≤ _
    omega
  | cons s bs =>
    show (List.replicate (rowId R (s :: bs)) CK.unit ++ (CK.sgn s :: (bs.map CK.bit ++
      (List.replicate (W - bs.length) CK.pad ++ [CK.endL (σ (SSum.bitsVal bs))])))).length ≤ _
    have h1 : rowId R (s :: bs) ≤ R.length := List.countP_le_length
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_map,
      List.length_nil] at h ⊢
    omega

theorem bc_len (σ : ℕ → Bool) (T : List (Option Bool)) :
    (certK σ T.length (SSum.ssGrp [] T)).length ≤ 2 * ((T.length + 1) * (T.length + 1)) := by
  have hc := SSum.vc_grp_count T []
  have h1 : (certK σ T.length (SSum.ssGrp [] T)).length ≤
      ((SSum.ssGrp [] T).map (certIt σ T.length (SSum.ssGrp [] T))).length *
        ((SSum.ssGrp [] T).length + T.length + 2) := by
    refine bc_flatMap_len itCells _ _ ?_
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    refine bc_item_len σ _ _ r ?_
    have h0 := SSum.vc_grp_len T [] r hr
    simpa using h0
  rw [List.length_map] at h1
  have h2 : (SSum.ssGrp [] T).length * ((SSum.ssGrp [] T).length + T.length + 2) ≤
      T.length * (T.length + T.length + 2) := Nat.mul_le_mul hc (by omega)
  have h3 : T.length * (T.length + T.length + 2) ≤ 2 * ((T.length + 1) * (T.length + 1)) := by
    nlinarith
  omega

/-! #### Completeness -/

theorem bc_ok (σ : ℕ → Bool) (T : List (Option Bool))
    (h : cnfEval σ (rowsCnf [] (SSum.ssGrp [] T)) = true) :
    certOK T (certK σ T.length (SSum.ssGrp [] T)) :=
  And.intro (bc_testA σ T) (And.intro (bc_testB σ T h) (bc_testC σ T))

/-- Completeness of the three tests: if the formula of the rows of the tokens
`T` is satisfiable, then some certificate of at most `2 (|T| + 1) ^ 2` cells
passes them (the honest certificate for a satisfying assignment). -/
theorem certOK_complete (T : List (Option Bool))
    (h : Satisfiable (rowsCnf [] (SSum.ssGrp [] T))) :
    ∃ K : List CK, K.length ≤ 2 * ((T.length + 1) * (T.length + 1)) ∧ certOK T K := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨certK σ T.length (SSum.ssGrp [] T), bc_len σ T, bc_ok σ T hσ⟩

end CBin

end

/-! ## Part 11. The assembly -/

section

open Turing Computability

namespace CBin

open CnfS Clq

/-! ### The verifier -/

/-- The third test of the verifier is the lockstep comparison of the stream
of selected literals with itself without its first literal. -/
theorem bVC_eq (x c : List Bool) :
    bVC (x, c) = !cmpS none (selAll ((SSum.ssCells c).map kd))
      (dropBlk (selAll ((SSum.ssCells c).map kd))) := by
  unfold bVC
  rw [sel_spec, cmp_spec]

/-- The verifier computes the three pure tests on the tokens of the instance
and the kinds of the cells of the certificate. -/
theorem bV_iff (x c : List Bool) :
    bV (x, c) = true ↔ certOK (SSum.ssToks false x) ((SSum.ssCells c).map kd) := by
  show ((!bVA (x, c) && !bVB (x, c)) && !bVC (x, c)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    Bool.not_eq_true', bVA_iff, bVB_eq, bVC_eq, Bool.not_eq_false']
  exact and_assoc

/-- The verifier is correct, with certificates of length at most
`8 (|x| + 1) ^ 2`. -/
theorem bV_correct (x : List Bool) :
    x ∈ CnfSatBin ↔
      ∃ c : List Bool, c.length ≤ 8 * ((x.length + 1) * (x.length + 1)) ∧ bV (x, c) = true := by
  constructor
  · intro h
    obtain ⟨K, hK, hv⟩ := certOK_complete (SSum.ssToks false x) h
    refine ⟨K.flatMap ckBits, ?_, ?_⟩
    · have h1 := SSum.ssToks_length_le false x
      have h2 : (SSum.ssToks false x).length + 1 ≤ x.length + 1 := Nat.succ_le_succ h1
      have h3 := hK.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h2))
      rw [ckBits_length]
      omega
    · rw [bV_iff, kd_ckBits]
      exact hv
  · rintro ⟨c, -, hc⟩
    exact certOK_sound _ _ ((bV_iff x c).1 hc)

/-! ### Sanity checks of the verifier -/

/-- The verifier accepts a certificate for `x₁ ∨ ¬x₁`, where the second
occurrence of the name is written with a leading zero: both literals carry
the identifier `0`, the first name is padded to the width `2`, and both carry
the value `true`. -/
theorem bV_accepts_example :
    bV (SSum.encRows [[true, true], [false, true, false], []],
      [CK.sgn true, CK.bit true, CK.pad, CK.endL true,
        CK.sgn false, CK.bit true, CK.bit false, CK.endL true, CK.endC].flatMap ckBits) = true := by
  rw [bV_iff, kd_ckBits]
  exact ⟨⟨⟨[], by decide +kernel⟩, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- A tampered certificate for the unsatisfiable formula `x₁ ∧ ¬x₁`: the two
occurrences of the name `1` are given the identifiers `0` and `1` and the
values `true` and `false`, so each clause contains a literal whose sign is
its value. It passes the first two tests. -/
theorem tampered_passes_two_tests :
    (strip [CK.sgn true, CK.bit true, CK.endL true, CK.endC,
        CK.unit, CK.sgn false, CK.bit true, CK.endL false, CK.endC] <+:
        SSum.ssToks false (SSum.encRows [[true, true], [], [false, true], []]) ∧
      ∀ u ∈ (SSum.ssToks false (SSum.encRows [[true, true], [], [false, true], []])).drop
        (strip [CK.sgn true, CK.bit true, CK.endL true, CK.endC,
          CK.unit, CK.sgn false, CK.bit true, CK.endL false, CK.endC]).length, u ≠ none) ∧
      (Universal.trRun bδ bFin bInit [CK.sgn true, CK.bit true, CK.endL true, CK.endC,
        CK.unit, CK.sgn false, CK.bit true, CK.endL false, CK.endC]).any id = false :=
  ⟨⟨⟨[], by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩

/-- The verifier rejects that certificate: the third test compares the two
occurrences, finds equal names and different values. -/
theorem bV_rejects_tampered :
    bV (SSum.encRows [[true, true], [], [false, true], []],
      [CK.sgn true, CK.bit true, CK.endL true, CK.endC,
        CK.unit, CK.sgn false, CK.bit true, CK.endL false, CK.endC].flatMap ckBits) = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [bV_iff, kd_ckBits] at h
  exact absurd h.2.2 (by decide +kernel)

end CBin

/-! ### The theorems -/

/-- The hardness reduction: one finite-state transducer, which renames the
variable `x` to `2 ^ x - 1`. -/
theorem cnfSat_reducible_cnfSatBin : PolyTimeReducible CnfSat CnfSatBin :=
  ⟨CBin.u2b, CBin.u2b_computable, CBin.u2b_mem⟩

/-- CNF satisfiability with variable indices in binary is in NP. -/
theorem inNP_cnfSatBin : InNP CnfSatBin :=
  ⟨CBin.bV, Polynomial.C 8 * ((Polynomial.X + 1) * (Polynomial.X + 1)), CBin.bV_computable,
    fun x => by
      have e : (Polynomial.C 8 * ((Polynomial.X + 1) * (Polynomial.X + 1)) :
          Polynomial ℕ).eval x.length = 8 * ((x.length + 1) * (x.length + 1)) := by simp
      rw [e]
      exact CBin.bV_correct x⟩

theorem npHard_cnfSatBin : NPHard CnfSatBin :=
  npHard_of_reducible npHard_cnfSat cnfSat_reducible_cnfSatBin

/-- CNF satisfiability with variable indices in binary is NP-complete. -/
theorem cnfSatBin_npComplete : NPComplete CnfSatBin :=
  ⟨inNP_cnfSatBin, npHard_cnfSatBin⟩

theorem pEqNP_iff_inP_cnfSatBin : PEqNP ↔ InP CnfSatBin :=
  pEqNP_iff_npComplete_inP cnfSatBin_npComplete

/-- A corollary of membership in NP and of the NP-hardness of `CnfSat`; the
reduction passes through the generic chain and is not a direct translation
from binary to unary indices. -/
theorem cnfSatBin_reducible_cnfSat : PolyTimeReducible CnfSatBin CnfSat :=
  npHard_cnfSat CnfSatBin inNP_cnfSatBin

theorem inP_width3Bin : InP Width3Bin :=
  ⟨_, CBin.wb_decide, CBin.wb_computable⟩

theorem threeSatBin_eq : ThreeSatBin = Width3Bin ⊓ CnfSatBin := rfl

theorem threeSat_reducible_threeSatBin : PolyTimeReducible ThreeSat ThreeSatBin :=
  ⟨CBin.u2b, CBin.u2b_computable, CBin.u2b_mem_three⟩

theorem inNP_threeSatBin : InNP ThreeSatBin :=
  inNP_inf (inP_imp_inNP _ inP_width3Bin) inNP_cnfSatBin

theorem npHard_threeSatBin : NPHard ThreeSatBin :=
  npHard_of_reducible npHard_threeSat threeSat_reducible_threeSatBin

/-- 3-CNF satisfiability with variable indices in binary is NP-complete. -/
theorem threeSatBin_npComplete : NPComplete ThreeSatBin :=
  ⟨inNP_threeSatBin, npHard_threeSatBin⟩

theorem pEqNP_iff_inP_threeSatBin : PEqNP ↔ InP ThreeSatBin :=
  pEqNP_iff_npComplete_inP threeSatBin_npComplete

end

#print axioms cnfSat_reducible_cnfSatBin
#print axioms inNP_cnfSatBin
#print axioms npHard_cnfSatBin
#print axioms cnfSatBin_npComplete
#print axioms pEqNP_iff_inP_cnfSatBin
#print axioms cnfSatBin_reducible_cnfSat
#print axioms inP_width3Bin
#print axioms threeSatBin_eq
#print axioms threeSat_reducible_threeSatBin
#print axioms inNP_threeSatBin
#print axioms npHard_threeSatBin
#print axioms threeSatBin_npComplete
#print axioms pEqNP_iff_inP_threeSatBin
#print axioms CBin.btIdx_lt
#print axioms CBin.btDec_idx
#print axioms CBin.bf_rowsCnf_nil
#print axioms CBin.bf_rowsCnf_end
#print axioms CBin.bf_rowsCnf_row
#print axioms CBin.bf_rowsCnf_lit
#print axioms CBin.bf_rowsCnf_lits
#print axioms CBin.bf_rowsCnf_clause
#print axioms CBin.bf_cnfRows_cons
#print axioms CBin.bf_rowsCnf_cnfRows_append
#print axioms CBin.bf_rowsCnf_map_litRow
#print axioms CBin.ssRows_encodeCnfB
#print axioms CBin.rowsCnf_cnfRows
#print axioms CBin.decodeCnfB_encodeCnfB
#print axioms CBin.encodeCnfB_injective
#print axioms CBin.decodeCnfB_encRows
#print axioms CBin.decodeCnfB_encRows_append
#print axioms CBin.decodeCnfB_of_rows_nil
#print axioms CBin.encodeCnfB_eq
#print axioms CBin.litRow_length
#print axioms CBin.encLitB_length_le
#print axioms CBin.var_lt_two_pow
#print axioms CBin.rowsCnf_leading_zeros
#print axioms CBin.rowsCnf_unclosed
#print axioms CBin.encRows_mem_cnfSatBin
#print axioms CBin.encodeCnfB_mem_cnfSatBin
#print axioms CBin.encodeCnfB_mem_threeSatBin
#print axioms CBin.mem_cnfSatBin_of_rows_nil
#print axioms CBin.bf_not_sat_pair
#print axioms CBin.nil_mem_cnfSatBin
#print axioms CBin.emptyClause_notMem_cnfSatBin
#print axioms CBin.unit_mem_cnfSatBin
#print axioms CBin.contradiction_notMem_cnfSatBin
#print axioms CBin.leadingZeros_notMem_cnfSatBin
#print axioms CBin.unclosed_mem_cnfSatBin
#print axioms CBin.cnfSatBin_ne_zero
#print axioms CBin.cnfSatBin_ne_top
#print axioms CBin.threeSatBin_le_cnfSatBin
#print axioms CBin.nil_mem_threeSatBin
#print axioms CBin.wide_notMem_threeSatBin
#print axioms CBin.threeSatBin_ne_zero
#print axioms CBin.threeSatBin_ne_top
#print axioms CBin.bf_decodeCnfB_surjective
#print axioms CBin.bf_decodeCnfB_encodeCnfB_append_gen
#print axioms CBin.bf_decodeCnfB_encodeCnfB_append
#print axioms CBin.bf_clause_length_le
#print axioms CBin.bf_encodeCnfB_length_le
#print axioms CBin.bf_unit_two_pow_length
#print axioms CBin.bf_rowsCnf_size_le
#print axioms CBin.bf_decode_size_le
#print axioms CBin.bf_mem_rowsCnf
#print axioms CBin.bf_decode_var_lt
#print axioms CBin.bf_encodeCnfB_mem_width3Bin
#print axioms CBin.bf_encodeCnfB_mem_iff
#print axioms CBin.bf_encodeCnfB_mem_three_iff
#print axioms CBin.bf_wide_mem_cnfSatBin
#print axioms CBin.bf_threeSatBin_ne_cnfSatBin
#print axioms CBin.bh_clause_rename
#print axioms CBin.bh_eval_rename
#print axioms CBin.sat_rename
#print axioms CBin.renVar_injective
#print axioms CBin.sat_renCnf
#print axioms CBin.bitsVal_replicate_true
#print axioms CBin.bits_two_pow_sub_one
#print axioms CBin.bh_run
#print axioms CBin.u2b_spec
#print axioms CBin.bh_run_ones
#print axioms CBin.bh_run_lit
#print axioms CBin.bh_run_clause
#print axioms CBin.bh_enc_cons
#print axioms CBin.bh_run_cnf
#print axioms CBin.u2b_encodeCnf
#print axioms CBin.bh_out_le
#print axioms CBin.bh_length_le
#print axioms CBin.u2b_length_le
#print axioms CBin.u2b_computable
#print axioms CBin.u2b_mem
#print axioms CBin.bh_width_renCnf
#print axioms CBin.u2b_mem_three
#print axioms CBin.bw_fold
#print axioms CBin.bw_trRun
#print axioms CBin.wb_decide
#print axioms CBin.wb_computable
#print axioms CBin.ma_onCells_cert
#print axioms CBin.ma_onCells_run
#print axioms CBin.ma_a_cert
#print axioms CBin.ma_a_run
#print axioms CBin.bVA_iff
#print axioms CBin.bVB_eq
#print axioms CBin.ma_sh_filtL_false
#print axioms CBin.ma_sh_filtR_false
#print axioms CBin.ma_sh_filtL
#print axioms CBin.ma_sh_filtR
#print axioms CBin.ma_cm_step
#print axioms CBin.ma_cmpS_nil
#print axioms CBin.ma_cm_zip
#print axioms CBin.cmp_spec
#print axioms CBin.ma_VA_computable
#print axioms CBin.ma_VB_computable
#print axioms CBin.ma_VC_computable
#print axioms CBin.bV_computable
#print axioms CBin.md_wd_cons
#print axioms CBin.md_rd_cons
#print axioms CBin.md_rd_false
#print axioms CBin.md_rd_marks
#print axioms CBin.md_rd_letters
#print axioms CBin.md_reader
#print axioms CBin.md_tk_false
#print axioms CBin.md_copy_eq
#print axioms CBin.md_rnd
#print axioms CBin.md_sl_filter
#print axioms CBin.md_sl_units
#print axioms CBin.md_dec_one
#print axioms CBin.md_sl_copy
#print axioms CBin.md_sl_all
#print axioms CBin.sel_spec
#print axioms CBin.bp_run_cons
#print axioms CBin.bp_s_iu
#print axioms CBin.bp_s_is
#print axioms CBin.bp_s_ic
#print axioms CBin.bp_s_uu
#print axioms CBin.bp_s_us
#print axioms CBin.bp_s_nb
#print axioms CBin.bp_s_np
#print axioms CBin.bp_s_ne
#print axioms CBin.bp_s_pp
#print axioms CBin.bp_s_pe
#print axioms CBin.bp_err
#print axioms CBin.bp_fin_err
#print axioms CBin.bp_cells_lit
#print axioms CBin.bp_run_units
#print axioms CBin.bp_run_iunits
#print axioms CBin.bp_run_bits
#print axioms CBin.bp_run_pads
#print axioms CBin.bp_run_npads
#print axioms CBin.bp_run_lit
#print axioms CBin.bp_run_items
#print axioms CBin.bp_inv_pads
#print axioms CBin.bp_inv_name
#print axioms CBin.bp_inv_units
#print axioms CBin.bp_inv_items
#print axioms CBin.bp_parse
#print axioms CBin.bp_strip_cons
#print axioms CBin.bp_strip_append
#print axioms CBin.bp_strip_units
#print axioms CBin.bp_strip_pads
#print axioms CBin.bp_strip_bits
#print axioms CBin.bp_strip_item
#print axioms CBin.bp_strip
#print axioms CBin.bp_sel_units
#print axioms CBin.bp_sel_bits
#print axioms CBin.bp_sel_pads
#print axioms CBin.bp_sel_lit
#print axioms CBin.bp_selC
#print axioms CBin.bp_id_lt
#print axioms CBin.bp_grp_spell
#print axioms CBin.bq_st_lt
#print axioms CBin.bq_st_gt
#print axioms CBin.bq_st_eq
#print axioms CBin.bq_st_upd
#print axioms CBin.bq_ok
#print axioms CBin.bq_cmp_nil
#print axioms CBin.bq_bits
#print axioms CBin.bq_len
#print axioms CBin.bq_blkS_append
#print axioms CBin.bq_blk
#print axioms CBin.bq_drop
#print axioms CBin.bq_drop_blk
#print axioms CBin.bq_trans
#print axioms CBin.bq_cons
#print axioms CBin.bq_chain
#print axioms CBin.bs_pw_val
#print axioms CBin.bs_selAll
#print axioms CBin.bs_mem_blks
#print axioms CBin.bs_sig_val
#print axioms CBin.bs_eval
#print axioms CBin.certOK_sound
#print axioms CBin.bc_cells_cons
#print axioms CBin.kd_ckBits
#print axioms CBin.bc_bits_len
#print axioms CBin.ckBits_length
#print axioms CBin.bc_itRow
#print axioms CBin.bc_map_itRow
#print axioms CBin.bc_testA
#print axioms CBin.bc_itSat
#print axioms CBin.bc_testB
#print axioms CBin.bc_countP_lt
#print axioms CBin.bc_rowId_lt
#print axioms CBin.bc_mem_blk
#print axioms CBin.bc_blkLe
#print axioms CBin.bc_pairwise
#print axioms CBin.bc_testC
#print axioms CBin.bc_flatMap_len
#print axioms CBin.bc_item_len
#print axioms CBin.bc_len
#print axioms CBin.bc_ok
#print axioms CBin.certOK_complete
#print axioms CBin.bVC_eq
#print axioms CBin.bV_iff
#print axioms CBin.bV_correct
#print axioms CBin.bV_accepts_example
#print axioms CBin.tampered_passes_two_tests
#print axioms CBin.bV_rejects_tampered

end PvsNpCertificates
