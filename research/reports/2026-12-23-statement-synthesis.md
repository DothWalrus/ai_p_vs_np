# A Lean statement of P versus NP, with sanity checks

Date: 2026-12-23.

## Plain-language summary

The repository now contains a precise Lean statement of the P versus NP
question and several checked facts showing that the definitions behave as
they should. **Neither P = NP nor P ≠ NP is proved; this is only the
question, written so that Lean can check proofs about it.** Everything here is
standard, elementary material.

## Exact statements

Definitions, in [`Statement.lean`](../../formalization/PvsNpCertificates/Statement.lean):

```lean
def InP (L : Language Bool) : Prop :=
  ∃ decide : List Bool → Bool,
    (∀ x, x ∈ L ↔ decide x = true) ∧
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool decide)

def InNP (L : Language Bool) : Prop :=
  ∃ (verify : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify) ∧
    ∀ x, x ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval x.length ∧ verify (x, c) = true

def PEqNP : Prop := ∀ L : Language Bool, InNP L → InP L
def PNeNP : Prop := ∃ L : Language Bool, InNP L ∧ ¬ InP L
```

Theorems (all in namespace `PvsNpCertificates`):

| Theorem | Statement | File |
| --- | --- | --- |
| `pNeNP_iff_not_pEqNP` | `PNeNP ↔ ¬ PEqNP` | `Statement.lean` |
| `inP_imp_inNP` | `InP L → InNP L` | `PSubsetNP.lean` |
| `pEqNP_iff_classes_eq` | `PEqNP ↔ ∀ L, InP L ↔ InNP L` | `PSubsetNP.lean` |
| `inP_complement` | `InP L → InP (complement L)` | `Complement.lean` |
| `inP_empty`, `inP_univ`, `inNP_empty`, `inNP_univ` | the empty and full languages are in both classes | `ConstantMachine.lean` |
| `inP_firstBit`, `inNP_firstBit`, `firstBit_ne_empty`, `firstBit_ne_univ` | "first bit is 1" is in both classes and is non-trivial | `FirstBit.lean` |
| `halting_unique`, `output_unique`, `steps_pos` | a machine has at most one output and at most one halting time per input; a run with an output takes at least one step | `Determinism.lean` |

## Verification level

- All theorems above: **kernel-checked** with the pinned Lean and Mathlib.
  `python3 scripts/verify_lean_certificates.py --no-build` recompiled every
  registered source and passed 21 explicit axiom checks; reports are in
  `formalization/evidence/replay-*.txt`. Every report lists only `propext`,
  `Classical.choice`, `Quot.sound` (some list fewer). No `sorry`, `admit` or
  added axiom.
- That `InP` and `InNP` equal textbook P and NP: **not yet formalized.** It
  rests on [the independent audit](2026-12-23-statement-independent-audit.md),
  a written review that found no defect. The model is Mathlib's multi-stack
  machine; no timed simulation to a single-tape machine exists in Mathlib or
  here.

## How the work was done

Separate agents wrote `ConstantMachine.lean`, `PSubsetNP.lean` and
`FirstBit.lean`, and a further agent audited `Statement.lean` without seeing
the others' work. `Determinism.lean` ports the auditor's supporting lemmas.
`Complement.lean` and the corollary `pEqNP_iff_classes_eq` were added during
synthesis. The synthesizing agent read the sources for holes, rebuilt the
project and ran the replay; it did not line-by-line review the 446-line
P ⊆ NP proof (452 lines after a later corollary was added) beyond its statements, which is what the kernel check is for.

## Replay

```sh
./formalization/lakew build
python3 scripts/verify_lean_certificates.py --no-build
```

The replay tool was changed to accept additional undotted namespace names
after the first (used for the helper namespace in `PSubsetNP.lean`); it does
not check actual nesting.

## Later the same day

A second audit, of the sanity-check files, is in
[its own report](2026-12-23-sanity-checks-independent-audit.md). It found the
theorem statements sound and one false documentation claim ("the machine
determines the function it computes"), now corrected and replaced by
`fun_unique` and `same_tm_two_functions` in `FunctionUnique.lean`. It also
listed blind spots in the replay tool; the tool now fails on warnings and on
unregistered sources. `Composition.lean` adds composition of polynomial-time
machines, reductions and the definition of NP-completeness; see
[the progress report](../../docs/PROGRESS.md). `NotAllInP.lean` proves that only countably
many languages are in P or NP, so some language is in neither. The replay now
passes 37 explicit axiom checks.

## Unresolved

- Equivalence of the multi-stack classes with the single-tape textbook ones.
- No explicit language is proved to lie outside `InP` (existence only).
- No language is proved NP-complete.
- `Composition.lean`, `NotAllInP.lean` and `FunctionUnique.lean` were audited
  afterwards ([report](2026-12-23-composition-counting-independent-audit.md)).
  The two NP-completeness theorems are conditional: no language is proved
  NP-complete.
- `./formalization/bootstrap.sh` has not been run on a fresh clone; the local
  packages directory links to an existing installation of the pinned revisions.
