# Synthesis of the five results added in the night of 24–25 December 2026

Date: 2026-12-25. This report continues
[the day-two synthesis](2026-12-24-day-two-synthesis.md) and
[the graph-problems synthesis](2026-12-24-graph-problems-synthesis.md). It
collects what five Lean files and their five independent audits establish,
and records three facts about how the work was done. It contains no new
mathematical claim.

## Plain-language summary

The repository already had Lean proofs that a chain of classical problems is
NP-complete, each for one specific way of writing instances as strings of
bits. Five files were added in the night of 24–25 December:

- **Subset Sum in a strict format**
  ([`SubsetSumStrict.lean`](../../formalization/PvsNpCertificates/SubsetSumStrict.lean)).
  The earlier result read every bitstring as some instance and allowed
  numbers with leading zeros. The new file shows that the problem stays
  NP-complete when only properly written inputs are members.
- **SAT with binary variable indices**
  ([`CnfSatBin.lean`](../../formalization/PvsNpCertificates/CnfSatBin.lean)).
  Until now variable number 5 was written as five marks. The new file shows
  that SAT and 3-SAT stay NP-complete when the numbers of the variables are
  written in binary.
- **The polynomial hierarchy**
  ([`PolyHierarchy.lean`](../../formalization/PvsNpCertificates/PolyHierarchy.lean)).
  A tower of classes above NP is defined, and the classical implication is
  proved: if P = NP, then every level of the tower is contained in P.
- **Partition**
  ([`Partition.lean`](../../formalization/PvsNpCertificates/Partition.lean)).
  Can a list of numbers be split into two parts with the same sum? With
  numbers in binary this is NP-complete, also when only properly written
  inputs are members.
- **3-SAT with exactly three literals per clause**
  ([`ExactThreeSat.lean`](../../formalization/PvsNpCertificates/ExactThreeSat.lean)).
  The earlier 3-SAT allowed clauses with fewer than three literals. The new
  file proves the version with exactly three, in which a literal written
  twice counts twice.

Each file was audited by an independent reviewing agent. All five audits
found the theorems to be as claimed: no defect in any Lean statement, and no
defect of high or medium severity. They found low-severity points in the
documents and in the header comments of the Lean files. These were corrected.

**These are classical results; the progress report gives the sources. None of
them says whether any NP-complete problem is in P, and none bears on whether
P = NP. The result on the hierarchy is an implication from the hypothesis
P = NP. It proves no collapse and no separation.**

## What the five results establish

Lean sources are in `formalization/PvsNpCertificates/`. Full statements,
conventions and limits are in [the progress report](../../docs/PROGRESS.md).
The names `InP`, `InNP`, `PEqNP`, `PNeNP` (from `Statement.lean`),
`PolyTimeReducible`, `NPHard`, `NPComplete` (from `Composition.lean`),
`InCoNP`, `NPEqCoNP` (from `Closure.lean` and `CoNP.lean`), `CnfSat`,
`ThreeSat` (from `CnfSat.lean`) and `SubsetSum` (from `SubsetSum.lean`) are
the previously audited definitions.

| File (commit) | Defines | Headline theorems | Theorems in the file |
| --- | --- | --- | --- |
| `SubsetSumStrict.lean` (`97f17a0`) | `SubsetSumCanon`, `SubsetSumStrict`, the normaliser `SSt.normF` | `subsetSumStrict_npComplete`; `inP_subsetSumCanon`; `subsetSum_reducible_subsetSumStrict`; `threeSat_reducible_subsetSumStrict`; `pEqNP_iff_inP_subsetSumStrict`; `SSt.normF_spec`; `SSt.mem_subsetSumStrict`; `SSt.normF_not_transducer` | 122 |
| `CnfSatBin.lean` (`6e2db2c`) | `CnfSatBin`, `ThreeSatBin`, `Width3Bin` | `cnfSatBin_npComplete`; `threeSatBin_npComplete`; `cnfSat_reducible_cnfSatBin`; `threeSat_reducible_threeSatBin`; `inNP_cnfSatBin`; `inP_width3Bin`; `pEqNP_iff_inP_cnfSatBin`; `CBin.u2b_spec`; `CBin.certOK_sound`; `CBin.bV_correct` | 216 |
| `PolyHierarchy.lean` (`b736cf7`) | `SigmaP`, `PiP`, `InPH` | `sigmaP_one_iff`; `piP_one_iff`; `sigmaP_subset_inP_of_pEqNP`; `pEqNP_iff_inPH_subset_inP`; `pNeNP_of_sigmaP_not_inP`; `sigmaP_iff_alt`; `sigmaP_of_reducible`; `inPH_iff_sigmaP_of_piP_subset`; `npEqCoNP_iff_inPH_subset_inNP` | 157 |
| `Partition.lean` (`cfd8ddd`) | `Partition`, `PartitionCanon`, `PartitionStrict` | `partition_npComplete`; `threeSat_reducible_partition`; `inNP_partition`; `pEqNP_iff_inP_partition`; `partitionStrict_npComplete`; `inP_partitionCanon`; `partition_reducible_partitionStrict`; `Part.ptRed_correct`; `Part.pOK_sound`; `Part.ptV_correct` | 177 |
| `ExactThreeSat.lean` (`c145ed8`) | `ExactThreeSat`, `ExactWidth3` | `exactThreeSat_npComplete`; `threeSat_reducible_exactThreeSat`; `inNP_exactThreeSat`; `pEqNP_iff_inP_exactThreeSat`; `E3S.pad3_spec`; `E3S.e3Red_spec` | 42 |

The main statements, as Lean printed them for this report from a scratch file
that imports the whole project (binder types are omitted and `c.length`,
`l.map f`, `q.eval n` are written in method notation):

```lean
-- SubsetSumStrict.lean
def SubsetSumCanon  : Language Bool := {w | ∃ xs t, w = SSum.encodeSS xs t}
def SubsetSumStrict : Language Bool := SubsetSumCanon ⊓ SubsetSum
inP_subsetSumCanon                  : InP SubsetSumCanon
subsetSum_reducible_subsetSumStrict : PolyTimeReducible SubsetSum SubsetSumStrict
threeSat_reducible_subsetSumStrict  : PolyTimeReducible ThreeSat SubsetSumStrict
subsetSumStrict_npComplete          : NPComplete SubsetSumStrict
pEqNP_iff_inP_subsetSumStrict       : PEqNP ↔ InP SubsetSumStrict
SSt.normF_spec : ∀ w, SSt.normF w = SSum.encodeSS (SSum.decodeSS w).1 (SSum.decodeSS w).2
SSt.normF_mem_subsetSumStrict : ∀ w, w ∈ SubsetSum ↔ SSt.normF w ∈ SubsetSumStrict
SSt.mem_subsetSumStrict : ∀ w, w ∈ SubsetSumStrict ↔ ∃ xs t, w = SSum.encodeSS xs t ∧ SSum.HasSub xs t
SSt.normF_not_transducer : ∀ {S : Type} [Fintype S] (δ : S → Bool → S × List Bool)
  (fin : S → List Bool) (s₀ : S), ¬ ∀ w, Universal.trRun δ fin s₀ w = SSt.normF w

-- CnfSatBin.lean
def CnfSatBin   : Language Bool := {w | CnfS.Satisfiable (CBin.decodeCnfB w)}
def ThreeSatBin : Language Bool :=
  {w | (∀ c ∈ CBin.decodeCnfB w, c.length ≤ 3) ∧ CnfS.Satisfiable (CBin.decodeCnfB w)}
cnfSat_reducible_cnfSatBin     : PolyTimeReducible CnfSat CnfSatBin
threeSat_reducible_threeSatBin : PolyTimeReducible ThreeSat ThreeSatBin
cnfSatBin_npComplete           : NPComplete CnfSatBin
threeSatBin_npComplete         : NPComplete ThreeSatBin
CBin.u2b_spec     : ∀ w, CBin.decodeCnfB (CBin.u2b w) = CBin.renCnf (CnfS.decodeCnf w)
CBin.certOK_sound : ∀ T K, CBin.certOK T K → CnfS.Satisfiable (CBin.rowsCnf [] (SSum.ssGrp [] T))
CBin.bV_correct   : ∀ x, x ∈ CnfSatBin ↔
  ∃ c, c.length ≤ 8 * ((x.length + 1) * (x.length + 1)) ∧ CBin.bV (x, c) = true

-- PolyHierarchy.lean
sigmaP_zero    : ∀ L, SigmaP 0 L ↔ InP L
sigmaP_one_iff : ∀ L, SigmaP 1 L ↔ InNP L
piP_one_iff    : ∀ L, PiP 1 L ↔ InCoNP L
sigmaP_subset_inP_of_pEqNP : PEqNP → ∀ k L, SigmaP k L → InP L
pEqNP_iff_inPH_subset_inP  : PEqNP ↔ ∀ L, InPH L → InP L
pNeNP_of_sigmaP_not_inP    : (∃ k L, SigmaP k L ∧ ¬ InP L) → PNeNP
sigmaP_iff_alt : ∀ k L, SigmaP k L ↔
  ∃ R q, InP R ∧ ∀ x, x ∈ L ↔ PH.Alt R (q.eval x.length) k true x
sigmaP_of_reducible : ∀ k {A B}, PolyTimeReducible A B → SigmaP k B → SigmaP k A
inPH_iff_sigmaP_of_piP_subset : (∀ L, PiP (k + 1) L → SigmaP (k + 1) L) → ∀ L, InPH L ↔ SigmaP (k + 1) L
npEqCoNP_iff_inPH_subset_inNP : NPEqCoNP ↔ ∀ L, InPH L → InNP L

-- Partition.lean
def Partition       : Language Bool := {w | Part.HasPart ((SSum.ssRows w).map SSum.bitsVal)}
def PartitionCanon  : Language Bool := {w | ∃ xs, w = Part.encodeP xs}
def PartitionStrict : Language Bool := PartitionCanon ⊓ Partition
threeSat_reducible_partition        : PolyTimeReducible ThreeSat Partition
partition_npComplete                : NPComplete Partition
inP_partitionCanon                  : InP PartitionCanon
partition_reducible_partitionStrict : PolyTimeReducible Partition PartitionStrict
partitionStrict_npComplete          : NPComplete PartitionStrict
Part.ptRed_mem   : ∀ w, w ∈ ThreeSat ↔ Part.ptRed w ∈ Partition
Part.pOK_sound   : ∀ T K, Part.pOK T K → Part.HasPart ((SSum.ssGrp [] T).map SSum.bitsVal)
Part.ptV_correct : ∀ x, x ∈ Partition ↔
  ∃ c, c.length ≤ 6 * ((x.length + 1) * (x.length + 1)) ∧ Part.ptV (x, c) = true
Part.normF_mem_partitionStrict : ∀ w, w ∈ Partition ↔ SSt.normF w ∈ PartitionStrict

-- ExactThreeSat.lean
def ExactThreeSat : Language Bool :=
  {w | (∀ c ∈ CnfS.decodeCnf w, c.length = 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}
threeSat_reducible_exactThreeSat : PolyTimeReducible ThreeSat ExactThreeSat
exactThreeSat_npComplete         : NPComplete ExactThreeSat
E3S.pad3_spec  : ∀ f, (∀ c ∈ E3S.pad3 f, c.length = 3) ∧ CnfS.Satisfiable (E3S.pad3 f) ↔
                      (∀ c ∈ f, c.length ≤ 3) ∧ CnfS.Satisfiable f
E3S.e3Red_spec : ∀ w, CnfS.decodeCnf (E3S.e3Red w) = E3S.pad3 (CnfS.decodeCnf w)
```

The hierarchy is defined by recursion on the level (equations as printed in
its audit): `SigmaP 0` is `InP`; `SigmaP (k + 1) L` holds when there are a
language `B` with `PiP k B` and a polynomial `p` such that `x ∈ L` exactly
when some `y` with `y.length ≤ p.eval x.length` has `PH.pairCode x y ∈ B`;
`PiP k L` is `SigmaP k (complement L)`; `InPH L` is `∃ k, SigmaP k L`.

The statements `pEqNP_iff_inP_…` are instances of the general fact
`pEqNP_iff_npComplete_inP`. They do not say which side holds.

How hardness and membership in NP are obtained:

| Language | NP-hard because | In NP because |
| --- | --- | --- |
| `SubsetSumStrict` | `npHard_threeSat` and the composite `w ↦ SSt.normF (SSum.ssRed w)` (`SSt.normF_ssRed_mem`) | `inNP_inf` applied to `inP_subsetSumCanon` and `inNP_subsetSum`; no new verifier |
| `CnfSatBin` | `npHard_cnfSat` and the transducer `CBin.u2b` (`CBin.u2b_mem`) | its own verifier `CBin.bV` (`CBin.bV_correct`, certificate of at most `8(|x| + 1)²` bits) |
| `ThreeSatBin` | `ThreeSat` is NP-hard and reduces to it by the same transducer (`threeSat_reducible_threeSatBin`, `CBin.u2b_mem_three`) | `inNP_inf` applied to `inP_width3Bin` and `inNP_cnfSatBin` |
| `Partition` | `npHard_threeSat` and the map `Part.ptRed` (`Part.ptRed_mem`) | its own verifier `Part.ptV` (`Part.ptV_correct`, certificate of at most `6(|x| + 1)²` bits) |
| `PartitionStrict` | `npHard_partition` and the normaliser `SSt.normF` (`Part.normF_mem_partitionStrict`) | `inNP_inf` applied to `inP_partitionCanon` and `inNP_partition` |
| `ExactThreeSat` | `npHard_threeSat` and the transducer `E3S.e3Red` (`E3S.e3Red_mem`) | `inNP_inf` applied to `inP_exactWidth3` and `inNP_cnfSat`; no new verifier |

Every reduction is one fixed map that is proved correct for every bitstring,
with no well-formedness hypothesis. The audits checked that hardness and
membership do not depend on each other in any of the four NP-completeness
files. No new Turing machine is defined in any of the five files: the
machines are compositions of machines proved earlier, run on new finite
transition tables.

Four statements in these files are corollaries of NP-hardness through the
generic chain and not explicit maps: `subsetSumStrict_reducible_subsetSum`,
`cnfSatBin_reducible_cnfSat`, `subsetSum_reducible_partition` and
`partition_reducible_subsetSum`.

## Conventions a reader must know

**The row code shared by three of the files.** `SubsetSumStrict.lean`,
`CnfSatBin.lean` and `Partition.lean` use the token code of `SubsetSum.lean`:
bit 0 is `true`, bit 1 is `false, true`, the end of a row is `false, false`,
and a number is written least significant bit first.

**`SubsetSumStrict.lean`.**

- A canonical code is `SSum.encodeSS xs t` for some list and target: the
  target first, every number written by `Nat.bits` without leading zeros,
  zero as the empty row, at least the target row, nothing after the last
  number. The list is not constrained.
- The empty string is not canonical. `false, false` is the canonical code of
  the empty list with target `0`.
- `SubsetSumStrict` is defined as an intersection, so that membership in NP
  is closure under intersection.
- The normaliser sends every string with no complete number, the empty
  string included, to `false, false`.
- `SSt.normF_not_transducer` is about one deterministic transducer with
  finitely many states that reads the bits from left to right. It does not
  cover one-pass devices with unbounded memory, and it does not say that no
  finite-state transducer is a reduction from the lenient language to the
  strict one.

**`CnfSatBin.lean`.**

- A literal is a row: its sign bit, then the binary digits of its index. A
  clause is closed by an empty row.
- The decoder is total. Leading zeros of an index are allowed and
  irrelevant. Whatever follows the last complete row is dropped, and so are
  the literals of a last clause that is not closed. A string with no complete
  row is the empty formula and a member.
- An empty row is never dropped. So `false, false` alone is the formula with
  one empty clause, a non-member, and `false, false` appended to a canonical
  code adds an empty clause.
- `ThreeSatBin` means at most three literals per clause.
- The hardness reduction writes one bit 1 for every mark of a unary index.
  It renames the variable `x` to `2^x − 1`. Nothing is compressed, and every
  index it writes has that form. The new content of the file is membership
  in NP for binary instances.

**`PolyHierarchy.lean`.**

- The hierarchy is defined by polynomially bounded quantifiers, not by
  oracle machines.
- The bound "length at most `p(|x|)`" is in the quantifier only, as in
  `InNP`.
- A pair is one string, `PH.pairCode x y`: every bit `b` of `x` as `true, b`,
  then `false`, then `y` unchanged. Only this encoder occurs in the
  definitions of the classes. The total decoder occurs only in auxiliary
  languages inside proofs.
- In `sigmaP_iff_alt` a tuple is a left-nested pair code with `x` innermost,
  so `x` takes `2^k · |x|` bits, and all `k` quantifiers share one bound
  `q(|x|)`.
- Every collapse theorem has its hypothesis in its statement. The collapse
  from `Σ_k = Π_k` is proved for `k ≥ 1` only.

**`Partition.lean`.**

- `Part.HasPart xs`: some sublist of `xs` has half the total. The numbers
  are natural numbers, zero included; the list is a list, not a set; either
  part may be empty, so the empty list and `[0]` are yes-instances.
- The code is the row code of `SubsetSum.lean` without a target. In the
  lenient language the decoder is total, leading zeros are allowed and are
  used by the reduction, and a string with no complete number is the empty
  list, a member.
- Hardness is a reduction from 3-SAT, not from Subset Sum: the instance is
  the list of numbers that `SubsetSum.lean` writes for a formula, without
  the target, and one balancing number.
- In the strict language the empty string is canonical (the code of the
  empty list) and a member. The reused normaliser sends a string with no
  complete number to `false, false`, the code of `[0]`, and not to the empty
  string. Both lists are yes-instances.

**`ExactThreeSat.lean`.**

- A clause is a list of literals and its width is the length of the list.
  Repeated literals are allowed and counted: `x₀ ∨ x₀ ∨ x₀` has exactly
  three literals.
- The reduction uses this. With `z` the variable `0`, it renames `x` to
  `x + 1`, pads short clauses with copies of `z`, and puts the clause
  `¬z ∨ ¬z ∨ ¬z` in front. Every output contains that clause.
- Variable indices are unary and the decoder is the total decoder of
  `CnfSat.lean`. The empty string is a member. The literals of a last clause
  that is never closed are dropped, so the width condition does not apply to
  them.
- No verifier is written for this language. Membership in NP is closure
  under intersection.

**Common to all.** "3-SAT" is the repository's `ThreeSat`: at most three
literals per clause, unary variable indices, total decoder.

## What the audits checked and found

Reports:
[Subset Sum, strict format](2026-12-25-subset-sum-strict-independent-audit.md),
[SAT with binary indices](2026-12-25-cnf-sat-binary-independent-audit.md),
[polynomial hierarchy](2026-12-25-polynomial-hierarchy-independent-audit.md),
[Partition](2026-12-25-partition-independent-audit.md),
[exactly-three 3-SAT](2026-12-25-exact-three-sat-independent-audit.md).

Each audit:

- printed the exact statements and definitions and confirmed that the
  headline theorems have no hypotheses beyond those shown and use the
  previously audited constants, with nothing shadowed;
- judged whether each definition deserves its name, with hand-built examples
  that were kernel-checked in scratch files (not in the repository);
- derived the main arguments again by hand;
- compared the file's functions with the auditor's own implementations by
  `#eval`;
- searched the file for holes and for non-standard commands;
- recompiled the file and found the output byte-identical to the stored
  evidence, with one `#print axioms` line for every theorem;
- compared every sentence about the file in `docs/PROGRESS.md`,
  `docs/GUIDE.md`, `docs/LEAN_VERIFICATION.md`, `README.md` and the header
  comment with the statements.

The comparisons by `#eval` are numerical exploration, **not** proof. Their
scale:

| File | Comparisons, with no mismatch found |
| --- | --- |
| `SubsetSumStrict.lean` | recogniser and normaliser on all 2 097 151 bitstrings of length at most 20, on 20 000 pseudo-random and 20 000 structured strings; the image of the encoder enumerated up to length 20 (31 501 canonical codes); the composite reduction on all 16 383 bitstrings of length at most 13 and 16 formulas; the verifier conjunction on 572 591 855 pairs, none accepted for a string outside the strict language |
| `CnfSatBin.lean` | the reduction on all 1 048 575 bitstrings of length at most 19, 24 hand-built and 20 000 pseudo-random formulas; decoder, encoder and width automaton on all 524 287 bitstrings of length at most 18; the verifier against the auditor's own acceptance predicate on about 10.7 million pairs; no certificate accepted for an unsatisfiable formula in about 10.8 million pairs |
| `PolyHierarchy.lean` | decoder, recogniser, auxiliary maps and five transducer tables on all 131 071 bitstrings of length at most 16 and all 65 025 pairs with components of length at most 7; a Boolean evaluator of the alternating form against brute force in 288 cases |
| `Partition.lean` | the reduction and the two deciders on 36 246 inputs, among them all 32 767 bitstrings of length at most 14; the verifier against the auditor's own predicate on 6 207 418 pairs; no certificate accepted for a no-instance in 4 452 512 enumerated pairs, 709 888 mutated certificates and 26 named attacks; the strict-format functions on all 524 287 bitstrings of length at most 18 |
| `ExactThreeSat.lean` | the reduction, bit for bit, the decoder, the width automaton and the membership equivalence on all 262 143 bitstrings of length at most 17, on 49 hand-built and 75 000 pseudo-random inputs |

For the two new verifiers the audits point out that soundness does not rest
on these experiments: `CBin.certOK_sound` and `Part.pOK_sound` hold for every
certificate with no side hypothesis, and `CBin.bV_iff` and `Part.ptV_iff`
identify each machine's function with the corresponding predicate for every
pair of bitstrings.

The audit of `PolyHierarchy.lean` listed all 14 theorems whose statements
mention `PEqNP`, `PNeNP` or `NPEqCoNP`. It found no unconditional collapse,
no separation between levels, and no theorem with `NPEqCoNP` as hypothesis
and `PEqNP` as conclusion.

**Outcome in all five: no defect in any Lean statement; no defect of high or
medium severity.** The documentation corrections, one line each:

`SubsetSumStrict.lean`:

- D1, PROGRESS: "one pass from left to right does not suffice" was stronger
  than the theorem; the text now says what the theorem quantifies over.
- D2, Lean header: add "deterministic"; say that the theorem is about one
  transducer on bits and that the step to a table on tokens is not
  formalized.
- D3, D4, PROGRESS and GUIDE on `SubsetSum`: "a strict format is not
  formalized" replaced by a pointer to the new file.
- D5, GUIDE limits list, last item of PROGRESS, RESEARCH_DIRECTION: updated
  for the strict formats and binary encodings that now exist.
- D6, README: the row now names the strict-format result.
- D7, PROGRESS on the strict graph formats: "no general reduction from a
  lenient language to its strict version" restricted to the graph languages.
- D8, information: the install script's count of 129 theorems included
  seven indented lines of the header comment; the file has 122.
- Also: the status line, and the line count quoted in GUIDE.

`CnfSatBin.lean`:

- D1, PROGRESS and Lean header: the size example is about a formula with one
  literal, not about "the single literal".
- D2, PROGRESS and Lean header: the convention that an empty row is never
  dropped was missing.
- D3, PROGRESS and Lean header: the list "Not proved" now names a reduction
  that writes the index `x` as the numeral of `x` and hardness for
  consecutively numbered variables; one inaccurate phrase about "the other
  problems" was replaced.
- D4, RESEARCH_DIRECTION, README, the day-two synthesis, PROGRESS and GUIDE
  on `CnfSat`: stale sentences updated and pointers added.
- D5: the status line.

`PolyHierarchy.lean`:

- D1, README: the row now says what the module proves and what it does not.
- D2: the status line.
- D3, PROGRESS and Lean header: say that the equivalence with the
  oracle-machine definition is taken from the literature.
- D4, PROGRESS: say how tuples are nested and that `x` takes `2^k · |x|`
  bits.
- D5, PROGRESS on coNP and two places of GUIDE: cross-references to the
  hierarchy added.
- D6 and D7 concern the Lean source and are listed under "Unresolved".

`Partition.lean`:

- D1, PROGRESS: the balancing number has no digit in the variable columns.
- D2, D3, PROGRESS: the list of limits and the remark on strict graph
  formats now include Partition.
- D4, GUIDE row: the Subset Sum instance is written without its target.
- D5, GUIDE limits list; D6, README; D7, RESEARCH_DIRECTION: Partition added
  or, in the last, no longer named as a reduction still to be done.
- D8, Lean header: a certificate with only its first row must have `h = 0`.
- D9: the status line.

`ExactThreeSat.lean`:

- D1, PROGRESS and Lean header: the reasons why the stricter variants do not
  follow were ambiguous and incomplete; the text now names both reasons and
  the fact that every output contains `¬z ∨ ¬z ∨ ¬z`.
- D2, PROGRESS and Lean header: the text no longer suggests that the
  stricter variants cannot be reached by a finite-state transduction, which
  is not proved.
- D3, PROGRESS: say that no verifier is written.
- D4, PROGRESS (three places), RESEARCH_DIRECTION and the day-two synthesis:
  "exactly three is not formalized" updated.
- D5, README and the `CnfSat` row of GUIDE: the result named, a pointer
  added.
- D6, information: the attributions were confirmed at second hand only.

For this report the corrected wording was looked up in `docs/PROGRESS.md`,
`README.md`, `docs/RESEARCH_DIRECTION.md` and the day-two synthesis at commit
`bef4439`, and was found in place for every document item above. D8 of the
first audit concerns a script outside the repository's documents and was not
checked.

What the audits did **not** do: they did not check tactic proofs step by step
(these rest on the kernel); they did not re-audit definitions, machines and
files covered by earlier reports; they did not run the full build or the
replay script, which was not permitted in these reviews. Where the reports
mention it, functions were evaluated and no Turing machine was run. The
scratch files are session-local and were not kept. The report on
`SubsetSumStrict.lean` adds that it is itself an AI agent's written judgement
and has not been checked by a person; the same holds for all five.

## Three process facts

1. **Who wrote the documentation.** The sections of `docs/PROGRESS.md`, the
   rows of `docs/GUIDE.md`, the entries of `docs/LEAN_VERIFICATION.md`, the
   README text and the header comments for these five files were drafted by
   the agents that wrote the proofs. The auditors then checked them sentence
   by sentence against the Lean statements, and the auditors' corrections
   were applied (commits `4d6c003`, `20e91a8`, `a45f634`, `4e2b4ad` and
   `eba8329` for the documents). This is stated by the coordinator of the
   session. The reports on `SubsetSumStrict.lean` and `Partition.lean` say
   of their texts that they "were drafted by the proof agent and had not
   been reviewed", and all five reports say that every sentence about the
   file was compared with the statements.
2. **Header comments of the Lean files.** The corrections that the audits
   requested for header comments (D2 of the first audit; D1, D2 and the
   omission of D3 of the second; D3 of the third; D8 of the fourth; D1 and
   D2 of the fifth) were applied in a separate commit, `bef4439`, "Apply the
   audits' header-comment corrections to five Lean files". `git log` shows
   it as the latest commit at the time of writing. It changes five files,
   with 43 lines added and 18 removed. Checked for this report with
   `git show -U0 bef4439`: every changed line lies inside the header comment
   at the top of its file. The commit message states that the rebuild and
   the single-module replays of the five files gave byte-identical
   evidence; that was not repeated for this report. The audits were made on
   the files before this commit, so the line counts and hashes in the audit
   reports refer to the earlier versions (1646, 3464, 2101, 2654 and 787
   lines then; 1652, 3474, 2104, 2655 and 792 now).
3. **Interruption.** Work was interrupted once by a usage limit and was
   resumed from saved scratch state. No Lean file was installed in the
   repository before the agent that wrote it had reported and the
   coordinator had rebuilt the project and replayed the file. This is stated
   by the coordinator of the session and cannot be checked from the
   repository.

## Verification level

- **Kernel-checked (pinned Lean v4.35.0, per the five audits):** every
  theorem named in this report. Each audit recompiled its file with

  ```sh
  cd formalization && ./lakew env lean PvsNpCertificates/<File>.lean
  ```

  and found the output byte-identical to the stored evidence
  ([`replay-SubsetSumStrict.txt`](../../formalization/evidence/replay-SubsetSumStrict.txt),
  [`replay-CnfSatBin.txt`](../../formalization/evidence/replay-CnfSatBin.txt),
  [`replay-PolyHierarchy.txt`](../../formalization/evidence/replay-PolyHierarchy.txt),
  [`replay-Partition.txt`](../../formalization/evidence/replay-Partition.txt),
  [`replay-ExactThreeSat.txt`](../../formalization/evidence/replay-ExactThreeSat.txt)),
  with one axiom line per theorem and no axiom other than `propext`,
  `Classical.choice` and `Quot.sound`.
- **Kernel-checked as implications:** the collapse theorems of
  `PolyHierarchy.lean`. Their hypotheses (`PEqNP`, `NPEqCoNP`, an inclusion
  between two levels, or that an NP-complete language is in P or in coNP)
  are not established. In the terms of
  [the verification guide](../../docs/LEAN_VERIFICATION.md) the implications
  are kernel-checked and the collapses themselves are conditional.
- **Checked for this report, at commit `bef4439`:** a scratch file that
  imports the whole project printed the statements quoted above and the
  axioms of `subsetSumStrict_npComplete`, `cnfSatBin_npComplete`,
  `threeSatBin_npComplete`, `sigmaP_subset_inP_of_pEqNP`, `sigmaP_iff_alt`,
  `partition_npComplete`, `partitionStrict_npComplete` and
  `exactThreeSat_npComplete`: the three standard axioms for each. The five
  stored evidence files have 122, 216, 157, 177 and 42 lines, as the audits
  say. This is a count of stored lines, not a replay.
- **Not done for this report:** `./formalization/lakew build` and the replay
  script `scripts/verify_lean_certificates.py` (not permitted for this
  report). The replay figures supplied by the coordinator are 1613
  declarations in a full run made before `ExactThreeSat.lean` was added, and
  the 42 declarations of that file. Coordinator's addition after this report
  was written: a full run over all 47 registered files at commit `bef4439`
  passed with 1655 declarations and left the evidence files unchanged. A single module is replayed with
  `python3 scripts/verify_lean_certificates.py --no-build --only <File>`.
- **Independently reviewed written judgement (not kernel-checked):** that
  the five languages are fairly named; that `SigmaP`, `PiP` and `InPH` are
  the polynomial hierarchy in its form with bounded quantifiers; that the
  conventions are as described above.
- **Kernel-checked in audit scratch files only, not in the repository:** the
  hand-built instances and decoder tables; for `SubsetSumStrict.lean`, that
  a one-pass transducer with unbounded state computes the normaliser, and
  the closure of transducers under composition with the resulting statement
  about a table on tokens; for `CnfSatBin.lean`, one-line soundness of the
  verifier and that every index written by the reduction has the form
  `2^x − 1`; for `PolyHierarchy.lean`, that the levels do not depend on the
  pair code for codes with polynomial-time translations; for
  `Partition.lean`, the equivalence of `Part.HasPart` with a two-sided
  decider; for `ExactThreeSat.lean`, that some clause of every output of the
  reduction repeats a literal.
- **Numerical exploration only:** the comparisons tabulated above.
- **Taken from the literature, not formalized:** that the definition of the
  hierarchy by bounded quantifiers agrees with the definition by oracle
  machines. The attributions were checked against bibliographic records or
  secondary sources only, not against the original publications.
- **Informal remark, not formalized:** that Subset Sum and Partition with
  unary numbers are solvable in polynomial time.
- **Not reviewed by anyone:** the bodies of the tactic proofs; this
  synthesis; the revision of `docs/GUIDE.md` made together with it.

## What is not established

- **Nothing about P versus NP.** No statement here bears on `PEqNP` or
  `PNeNP`, and none says whether any of the languages is in P.
- **No collapse and no separation.** Every collapse theorem of
  `PolyHierarchy.lean` is an implication. Whether the hierarchy is proper is
  open.
- **The oracle definition of the hierarchy.** Oracle machines are not
  formalized, so neither is the equivalence of the oracle definition with
  the one used here. Also not formalized: the inclusion of the hierarchy in
  PSPACE, complete problems for the levels from 2 on, the classes `Δ_k`,
  alternating machines, and a hierarchy that uses another pair code at
  every level.
- **Other binary formats.** Each binary result is about one format: the
  little-endian three-token row code. Big-endian numerals, a width field,
  zero written as `0`, a separate token for the sign, decimal numerals as in
  the DIMACS format, and translations between formats are not formalized.
  Binary encodings of circuit satisfiability and of the graph and set
  problems are not formalized either.
- **Hardness of binary SAT for consecutively numbered variables.** The
  reduction writes only indices of the form `2^x − 1`. A reduction that
  writes the index `x` as the numeral of `x`, and NP-hardness of the
  sub-language of formulas whose variables are numbered consecutively, are
  not formalized.
- **A strict format for binary SAT.** No satisfiability language has a
  strict version in which only canonical codes are members.
- **3-SAT with three different literals or variables.** The variants in
  which the three literals of a clause are pairwise different, or are on
  three different variables, are not formalized and do not follow: every
  output of the reduction contains `¬z ∨ ¬z ∨ ¬z`. The exact-width variant
  with binary indices is not formalized either.
- **An explicit map from Subset Sum to Partition.** The textbook reduction
  needs the total of the numbers, hence a machine that adds binary numbers,
  which the repository does not have. `subsetSum_reducible_partition` and
  `partition_reducible_subsetSum` are corollaries of NP-completeness.
- **Explicit maps from the strict languages to the lenient ones**, for
  Subset Sum and for Partition.
- **Two impossibility statements that the prose might suggest.** It is not
  proved that no finite-state transducer is a reduction from lenient to
  strict Subset Sum, only that none computes this normaliser; and it is not
  proved that no finite-state transduction reaches the stricter variants of
  3-SAT.

## Unresolved

- Source points from the audits that would change Lean code and were
  therefore not part of the comment-only commit: the helper `PH.lenLang`
  has the same short name as an older constant of `PPolySanity.lean`
  (D6 of the hierarchy audit; no statement is affected, but the file's
  compilation depends on an import being private), and the short lemmas
  that exist only in audit scratch files (listed under "Verification
  level").
- The total of replayed declarations supplied for this report is a sum of a
  full run and one later file. The replay tool's help text asks that totals
  quoted in documents come from a full run. Whether a full run over all 47
  registered files has been made since `ExactThreeSat.lean` and commit
  `bef4439` is not recorded in any document read for this report.
  (Coordinator's addition: it has; see the note under "Verification level".)
- The first line of `docs/PROGRESS.md` still reads "Status as of
  2026-12-24" and describes the repository as it was at its start.
- No synthesis report covers `DominatingSet.lean`, `CoNP.lean`,
  `HittingSet.lean`, `SetCover.lean`, `StrictGraphs.lean` and
  `SubsetSum.lean`, which were added between the graph-problems synthesis
  and the files of this report. Their audits are linked from the progress
  report.
- As before, no document outside `research/reports/` links to a synthesis
  report.
- The attributions (Karp 1972; Garey and Johnson 1979; Meyer and Stockmeyer
  1972; Stockmeyer 1976; Wrathall 1976) have not been checked against the
  original publications.

## Next concrete obligations

1. Run `./formalization/lakew build` and the full replay once, and quote the
   total from that run.
2. Rename `PH.lenLang` or write it with its namespace at its uses outside
   `namespace PH`; rebuild and replay `PolyHierarchy.lean`.
3. Move the short scratch lemmas into the files, each with an axiom line:
   closure of transducers under composition and the statement about a table
   on tokens (`SubsetSumStrict.lean`); soundness of `CBin.bV` in one line
   and the form of the indices written by `CBin.u2b` (`CnfSatBin.lean`);
   independence of the levels from the pair code (`PolyHierarchy.lean`);
   that every output of `E3S.e3Red` contains a clause with a repeated
   literal (`ExactThreeSat.lean`).
4. For the satisfiability languages, a recogniser of canonical codes and a
   strict language, as in `SubsetSumStrict.lean`.
5. A reduction from the unary to the binary formula code that writes the
   index `x` as the numeral of `x`, or a renumbering of the variables by
   rank in the other direction.
6. 3-SAT with pairwise different literals: remove repeated literals from
   input clauses and pad without repetition. The audit of
   `ExactThreeSat.lean` sketches a padding with three variables forced false
   by a fixed prefix; that sketch was not checked in Lean.
7. A machine that adds binary numbers, and with it the textbook reduction
   from Subset Sum to Partition as an explicit map.
8. Subset Sum and Partition with unary numbers in P, which would turn the
   remark "binary matters" into a theorem.
9. Correct the first line of `docs/PROGRESS.md`.

## Independent review

The five files were each reviewed by an independent adversarial agent that
had no part in writing them; scope and outcome are summarised above and
given in full in the five linked reports. This synthesis has not been
independently reviewed. It was written from the five audit reports, the
progress report and the checks listed under "Verification level".
