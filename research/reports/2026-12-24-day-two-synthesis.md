# Synthesis of the work added on 2026-12-24 after the session synthesis

Date: 2026-12-24. This report continues
[the session synthesis](2026-12-24-session-synthesis.md) and covers only what
was added after it.

## Plain-language summary

The earlier synthesis ended with a Lean statement of P versus NP, sanity
checks, an artificial NP-complete language, and one language shown to be
decidable in exponential but not polynomial time. Since then the repository
gained: the class EXP and the class PSPACE with the chain
P ⊆ NP ⊆ PSPACE ⊆ EXP; the NP-completeness of circuit satisfiability, CNF-SAT
and 3-SAT (the Cook–Levin theorem, in specific encodings); proofs that two
other projects' Lean statements of P ≠ NP are equivalent to this one, for
local copies of their definitions; and six contributions prepared for the
public project Left to Solve, of which four were merged upstream.

**Neither P = NP nor P ≠ NP is proved, and nothing here is progress on the
question.** Every theorem is classical. The Left to Solve steps are facts
about building machines; the hard steps of those reductions are untouched.

A [reader's guide](../../docs/GUIDE.md) was also added. It contains no new
claims.

## What was added, with exact statements

Lean sources are in `formalization/PvsNpCertificates/`. Full statements,
conventions and limits are in [the progress report](../../docs/PROGRESS.md).

| File | Main statements | What it does not show |
| --- | --- | --- |
| [`ExpTime.lean`](../../formalization/PvsNpCertificates/ExpTime.lean) | `InEXP L := ∃ p, DecidableInTime L (fun n => 2 ^ p.eval n)`; `inEXP_of_inP`, `inEXP_of_inNP`, `inEXP_of_inCoNP`; `exists_inEXP_not_inP`; `pNeNP_or_np_ne_exp : PNeNP ∨ ∃ L, InEXP L ∧ ¬ InNP L` | Which disjunct holds. The disjunction is a corollary of P ≠ EXP and carries no information about `PNeNP`. |
| [`PSpace.lean`](../../formalization/PvsNpCertificates/PSpace.lean) | `InPSPACE`; `inPSPACE_of_inP`, `inPSPACE_of_inNP`, `inEXP_of_inPSPACE`, `p_np_pspace_exp_chain`; `pNeNP_or_np_ne_pspace_or_pspace_ne_exp` | That this class equals single-tape polynomial space (not formalized). The disjunction is again pure logic on P ≠ EXP. |
| [`CircuitSat.lean`](../../formalization/PvsNpCertificates/CircuitSat.lean) | `circuitSat_npComplete : NPComplete CircuitSat`; `pEqNP_iff_inP_circuitSat : PEqNP ↔ InP CircuitSat`; `CSat.encCircuit_mem` | Whether `CircuitSat` is in P. Total encoding with unary references; the link to the `Circuit` type is one-directional; the binary variant is not formalized. |
| [`CnfSat.lean`](../../formalization/PvsNpCertificates/CnfSat.lean) | `cnfSat_npComplete`, `threeSat_npComplete`, `pEqNP_iff_inP_cnfSat`, `pEqNP_iff_inP_threeSat`; `decodeCnf (encodeCnf f) = f` | Whether SAT is in P. Unary indices, total decoder; `ThreeSat` is at most three literals per clause; exactly-three is not formalized (update 2026-12-25: formalized in `ExactThreeSat.lean`, with repeated literals allowed and counted). |
| [`FormalConjecturesBridge.lean`](../../formalization/PvsNpCertificates/FormalConjecturesBridge.lean) | `fc_P_iff`, `fc_NP_iff`, `fc_P_ne_NP_iff : FC.P ≠ FC.NP ↔ PNeNP` | Anything about the upstream declarations themselves: the theorems are about a local copy compiled with this repository's Lean and Mathlib. |
| [`LeftToSolve.lean`](../../formalization/PvsNpCertificates/LeftToSolve.lean) | `lts_PClass_iff`, `lts_NPClass_iff`, `lts_main_iff : LTS.PClass ≠ LTS.NPClass ↔ PNeNP`; `LTS.R3_H3` | The same caveat for the equivalences. `R3_H3` is a padding bound, a machine-construction fact. |
| [`LeftToSolveR1.lean`](../../formalization/PvsNpCertificates/LeftToSolveR1.lean) | `LTS.R1_H2_R1_H2` | Progress on that reduction's hard hypothesis `H1`, which given the other steps implies P ≠ NP. |

## Left to Solve work

The upstream repository is `lefttosolve2/open-math-agents`, which checks
proofs with Lean v4.33.1. Details and links are in
[`research/upstream/README.md`](../upstream/README.md).

| Item | Step | Status on 2026-12-24 |
| --- | --- | --- |
| Pull request 354800 | `opg-p-vs-np.R3.H3` (padding bound: if `D` is in P then `x ↦ D(enc(x) 1^(2^p(|x|)))` is in EXP) | Passed upstream's CI check; merged. |
| Pull request 354941 | `opg-p-vs-np.R1.H2.R1.H2` (a parse-and-compare verifier built from a polynomial-time function is polynomial-time) | Passed upstream's CI check; merged. |
| Pull request 355832 | `opg-p-vs-np.R6.H3` (a linear-time map followed by a decider of time `a(n^k+1)`) | Submitted without a desk lease; passed upstream's CI check; merged. |
| Pull request 355836 | `opg-p-vs-np.R8.H2` (exponential padding with a linear exponent) | Likewise; merged. |
| Issue 355745 | Review report: disproof of `ComplexityTheory.P_ne_NP.R7.H3` (the table-lookup function has circuits with at most `3n` gates in that reduction's gate-list model) | Filed. Upstream's lint does not accept step disproofs. Not confirmed by upstream contributors. |
| `mse-122690` | Certificates for the symmetric difference of two languages | Prepared, passes a local reproduction of the check, **not submitted**: the upstream desk answered that the statement is under review as possibly mis-stated, vacuous or trivial, and that proofs of it are not merged or credited meanwhile. |

All four merged steps are machine-construction facts: machines built from
given ones by composition, padding or parsing run within stated time bounds.
Where this repository has examined the rest of a reduction, the difficulty
lies in another step: `R3.H1` reads
informally as NEXP ⊄ EXP, and `R1.H2.R1.H1` implies P ≠ NP given the other
steps. The remaining hypotheses of reductions `R6` and `R8` were not examined
in any report here.

The disproof of `R7.H3` is a claim about another contributor's work. It rests
on a file that compiles under the upstream toolchain with the three standard
axioms and on a written argument. It has had no independent audit in this
repository and no upstream confirmation.

## Verification level

- **Kernel-checked, pinned Lean v4.35.0:** the seven files in the first table.
  Replayed for this report with

  ```bash
  python3 scripts/verify_lean_certificates.py --no-build 2>&1 | tail -1
  ```

  which printed `PASS: 285 declarations rebuilt and audited with pinned
  dependencies`. That is 285 explicit `#print axioms` checks over the 32
  registered sources; each reports `propext`, `Classical.choice`,
  `Quot.sound` or a subset. `lakew build` was not re-run for this report, so
  the replay used the existing build. Evidence files are
  `formalization/evidence/replay-*.txt`.
- **Checked by the upstream project (Lean v4.33.1):** the four merged steps.
  Two of them (`R3.H3`, `R1.H2.R1.H2`) also have versions in this repository's
  Lean project. The other two (`R6.H3`, `R8.H2`), the `R7.H3` disproof and
  `mse-122690` exist only as files in `research/upstream/`. They are **not**
  built by this repository and **not** covered by the replay; for them the
  evidence is upstream's check (merged steps) or a local reproduction of it.
- **Independently audited (statements against prose, definitions against
  textbook notions, hole searches):** see the next section.
- **Reviewed written judgement only:** that `InEXP` and `InPSPACE` are the
  textbook classes; that `CircuitSat`, `CnfSat` and `ThreeSat` are fairly
  named; that the copied `FC` and `LTS` definitions match upstream (compared
  by `diff` in the audit, not by the kernel).
- **Kernel-checked in audit scratch files only, not in the repository:** the
  bound on stack growth inside one step used to justify the space measure of
  `PSpace.lean`; several non-vacuity lemmas in the audits' appendices.
- **Not reviewed by anyone:** the bodies of the tactic proofs in these files.
  They rest on the kernel.
- **Not exercised:** `./formalization/bootstrap.sh` on a fresh clone.

## Which audit covers what

Audits of the day-two material:

| Audit report | Covers |
| --- | --- |
| [`2026-12-24-exptime-bridges-independent-audit.md`](2026-12-24-exptime-bridges-independent-audit.md) | `ExpTime.lean`, `FormalConjecturesBridge.lean`, `LeftToSolve.lean` (including `LTS.R3_H3`) |
| [`2026-12-24-circuit-sat-independent-audit.md`](2026-12-24-circuit-sat-independent-audit.md) | `CircuitSat.lean` |
| [`2026-12-24-sat-and-step-r1-independent-audit.md`](2026-12-24-sat-and-step-r1-independent-audit.md) | `CnfSat.lean`, `LeftToSolveR1.lean` |
| [`2026-12-24-pspace-independent-audit.md`](2026-12-24-pspace-independent-audit.md) | `PSpace.lean` |

Earlier audits, listed for completeness (their scope is described in the
session synthesis and the progress report):
`2026-12-23-statement-independent-audit.md`,
`2026-12-23-sanity-checks-independent-audit.md`,
`2026-12-23-composition-counting-independent-audit.md`,
`2026-12-23-single-tape-independent-audit.md`,
`2026-12-23-equivalence-independent-audit.md`,
`2026-12-24-closure-circuits-independent-audit.md`,
`2026-12-24-np-complete-independent-audit.md`,
`2026-12-24-ppoly-independent-audit.md`,
`2026-12-24-khrapchenko-ppolysanity-independent-audit.md`,
`2026-12-24-diagonal-independent-audit.md`,
`2026-12-24-diagonal-upper-independent-audit.md`.

Each of the four day-two audits reported no defect in the Lean statements.
Each trusted the kernel for proof bodies and did not re-audit definitions
covered by earlier reports.

No audit report covers: `ReductionSanity.lean`, `CircuitsComplete.lean`, the
Python formula-size check (all as before), and the four files in
`research/upstream/`. (Update 2026-12-25: the two Lean files were audited in
[a later report](2026-12-25-reduction-sanity-circuits-complete-independent-audit.md).)

## Corrections and clarifications from the audits

- **The disjunction `pNeNP_or_np_ne_exp`.** The progress report had called it
  "a genuine theorem about the statement". The audit pointed out that it is a
  two-line corollary of P ≠ EXP, holds whichever way P versus NP is resolved,
  and carries no information about `PNeNP`. The progress report now says so,
  and says the same of the three-way PSPACE version.
- **"An open step".** `R3_H3` had been called open; it was only listed as
  unsolved on the upstream site. It is a textbook padding bound.
- **`CnfSat` decoder.** The prose said everything after the last clause
  terminator is ignored. A stray `false` after a well-formed code is not
  ignored: it adds an empty clause and makes the formula unsatisfiable.
- **`CircuitSat` and the `Circuit` type.** `CircuitSat` is not literally the
  satisfiability problem for the `Circuit` type of `Circuits.lean`. The link
  `CSat.encCircuit_mem` goes one way and needs at least one gate.
- **`R1.H2.R1.H2`.** The description of the surrounding reduction was
  sharpened: its hypothesis `H1` carries the whole difficulty of the problem.
- **Space measure.** The claim that growth inside a step adds at most a
  machine constant is now marked as not proved in the repository.
- **Withdrawn earlier, recorded again here:** the single-tape equivalence
  shows independence of the machine model. It does not show that "the question
  is written down correctly"; that wording was withdrawn in the session
  synthesis.

## Unresolved

- `PEqNP` and `PNeNP`. Nothing in this report bears on them.
- The review report on `R7.H3` awaits upstream confirmation; the disproof has
  no independent audit here.
- `mse-122690` is held until upstream settles its statement.
- The remaining hypotheses of upstream reductions `R6` and `R8` have not been
  examined. According to the site's published instructions (`join.txt`, section on reductions, read on 2026-12-24), a step earns points only if its whole
  reduction closes, which is not expected for reductions to P ≠ NP.
- That Mathlib's machine definitions are the same in the upstream projects'
  pinned versions has not been checked, so the bridge theorems remain
  statements about local copies. For the four merged steps the upstream
  checker has settled this.
- Some lemmas named in docstrings have no `#print axioms` line and so are not
  among the 285 replayed checks: `CSat.ca_rep`, `CSat.tab_eval`,
  `CSat.reduction_exists` in `CircuitSat.lean` and `threeSat_eq` in
  `CnfSat.lean`. The audits printed their axioms in scratch files (the three
  standard ones).
- The intra-step stack bound for `PSpace.lean` is proved only in an audit
  scratch file.
- Not formalized: binary-index encodings of circuits and formulas (update
  2026-12-25: one binary format for CNF formulas is now formalized, in
  `CnfSatBin.lean`); exactly-three-literal 3-SAT (update 2026-12-25: formalized in
  `ExactThreeSat.lean` with repeated literals allowed and counted; the variants with three
  pairwise different literals or three different variables per clause are not); polynomial
  space on single-tape machines; the
  general time-hierarchy theorem; any circuit lower bound for a language in
  NP; any barrier result.
- `docs/PROGRESS.md` does not yet mention pull requests 355832 and 355836,
  issue 355745 or `mse-122690`; they are recorded only in
  `research/upstream/README.md` and here.
- A fresh-clone bootstrap has still not been exercised.

## Next concrete obligations

1. Add `#print axioms` lines for the four lemmas above and replay.
2. Move the audit's intra-step bound (`peak_le`) into `PSpace.lean`.
3. Record the upstream pull requests and the review report in
   `docs/PROGRESS.md`.
4. Obtain an independent audit of the files in `research/upstream/`, the
   `R7.H3` disproof first.
