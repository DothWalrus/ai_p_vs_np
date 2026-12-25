# Synthesis of the 2026-12-23/24 session

## Plain-language summary

Starting from an empty repository, this session produced a Lean statement of
the P versus NP question and a body of machine-checked classical results
around it. **Neither P = NP nor P ≠ NP is proved, and nothing here is progress
on the question itself.** Every theorem is textbook material, in some cases
decades old; what is new is only that it is kernel-checked for one coherent
set of definitions, with independent audits of what those definitions and
statements say.

## What is established, by file

All in `formalization/PvsNpCertificates/`; all kernel-checked with at most the
axioms `propext`, `Classical.choice`, `Quot.sound`.

| File | Content |
| --- | --- |
| `Statement` | `InP`, `InNP`, `PEqNP`, `PNeNP` on Mathlib's multi-stack machines |
| `ConstantMachine`, `FirstBit`, `Determinism`, `FunctionUnique`, `Complement` | sanity: trivial and non-trivial languages in P and NP; determinism; complement |
| `PSubsetNP` | P ⊆ NP; `PEqNP` is equality of the classes |
| `NotAllInP` | only countably many languages are in P or NP |
| `Composition`, `ReductionSanity`, `Closure` | composition; reductions; NP-hard, NP-complete, coNP; closure under union, intersection, reductions; P = NP implies NP = coNP |
| `SingleTape`, `SingleTapeToStack`, `StackToSingleTape`, `Equivalence` | the classes and both statements coincide with their single-tape forms |
| `Universal` | an NP-complete language exists (a universal bounded-halting language) |
| `Counting`, `Circuits`, `CircuitsComplete` | Shannon's circuit lower bound; every function has a circuit |
| `PPoly`, `PPolySanity` | P ⊆ P/poly, strictly; an NP language outside P/poly would give `PNeNP`; some language is outside P/poly |
| `Khrapchenko`, `LowerBoundSanity` | parity needs `n²` formula leaves; limits of the method |
| `Diagonal`, `DiagonalUpper` | an explicit language decidable in exponential time but not polynomial time |

Details, exact statements and limitations are in
[the progress report](../../docs/PROGRESS.md).

## Verification level

- **Kernel-checked:** the registered sources, replayed by
  `python3 scripts/verify_lean_certificates.py --no-build` after a full build.
  The count of explicit axiom checks at the last replay is recorded in the
  commit that adds this report. The tool rejects the tokens `sorry`, `admit`,
  `set_option`, `native_decide`, fails on compiler warnings, and fails on
  unregistered sources.
- **Independently audited (statements against prose, definitions against
  textbook notions, hole searches):** ten audit reports in this directory
  (eleven with the later `DiagonalUpper` audit) cover every source except `ReductionSanity`, `CircuitsComplete` (both
  ported from audit appendices; update 2026-12-25: both audited in
  [a later report](2026-12-25-reduction-sanity-circuits-complete-independent-audit.md)). `DiagonalUpper` was audited the following
  session ([report](2026-12-24-diagonal-upper-independent-audit.md)).
- **Reviewed written judgement only:** that `SingleTape.lean`'s definitions
  are the textbook P and NP, that `Circuit` is an acceptable circuit model,
  and that `InPPoly` is textbook P/poly.
- **Not reviewed by anyone:** the bodies of the long machine-simulation
  proofs (several thousand lines). They rest on the kernel.
- **Not exercised:** `./formalization/bootstrap.sh` on a fresh clone. The
  local packages directory links to an existing installation of the pinned
  Lean and Mathlib revisions.

## How the work was done

A coordinating agent wrote the definitions and small lemmas, delegated each
larger proof to a separate agent with a written brief, and after each result
checked the source for holes, rebuilt, replayed the axiom checks and, for the
headline results, confirmed the elaborated statement in a separate file.
Independent audit agents then reviewed definitions and statements without
access to the coordinator's conclusions.

## Errors caught, for the record

The audits and the proof agents corrected the coordinator several times. Each
correction is in the relevant audit report; the main ones:

- A claim that a machine determines the function it computes was false; the
  machine with its alphabet labelling does (`FunctionUnique`).
- The brief's proof sketch for "NP is closed under reductions" was wrong: a
  verifier may accept over-long certificates outside the language. Fixed by
  `inNP_strict`.
- Shannon's bound could have been vacuous without a proof that every function
  has a circuit (`CircuitsComplete`).
- "There is a `B` with `PEqNP ↔ InP B`" is trivial as a bare existential; the
  content is that `B` is NP-complete and explicit
  (`Universal.pEqNP_iff_inP_U`).
- The single-tape equivalence shows independence of the machine model, not
  that "the question is written down correctly".
- An edit to `docs/PROGRESS.md` silently deleted two sections; restored from
  Git history.

## Unresolved

- `PEqNP` and `PNeNP`.
- The Cook–Levin theorem for SAT or circuit satisfiability.
- Any circuit lower bound for a language in NP; any formalized barrier.
- The general time-hierarchy theorem.
- A fresh-clone bootstrap.
