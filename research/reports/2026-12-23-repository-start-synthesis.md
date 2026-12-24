# Repository start: scaffold and two starter checks

Date: 2026-12-23.

## Plain-language summary

This repository was created with the same layout and verification rules as the
companion Riemann-hypothesis project. It holds two small checks that exercise
the tooling. Neither is new mathematics, and neither bears on whether P = NP.

## Exact statements

1. `PvsNpCertificates.card_boolean_functions`: for every natural `n`,
   `Fintype.card ((Fin n → Bool) → Bool) = 2 ^ 2 ^ n`.
2. `PvsNpCertificates.exists_undescribed_function`: for natural `n`, `m`, any
   `describe : Fin m → ((Fin n → Bool) → Bool)` and `m < 2 ^ 2 ^ n`, there is
   a function `f` with `describe d ≠ f` for every `d`.
3. Among the 254 nonconstant Boolean functions of three variables, the
   minimum De Morgan formula size (leaves; AND, OR, literals) takes the values
   in [the result file](../formula_size_result.txt), with maximum 10 attained
   exactly by parity and its negation.

## Verification level

- Statements 1 and 2: **kernel-checked.** Source:
  [`Counting.lean`](../../formalization/PvsNpCertificates/Counting.lean).
  Evidence: [`counting-axioms.txt`](../../formalization/evidence/counting-axioms.txt),
  listing only `propext`, `Classical.choice`, `Quot.sound`. Compiled against
  the pinned revisions in an existing local installation of the same
  toolchain; this repository's `bootstrap.sh` and
  `scripts/verify_lean_certificates.py` were not run.
- Statement 3: **computer-assisted finite verification**, not formalized.
  Replay: `python3 research/formula_size.py` and
  `python3 -m unittest discover -s research -p 'test_*.py' -v` (6 tests pass).

## Failed checks during preparation

The first version of the search asserted that every size level is nonempty.
That is false: no two-variable function has minimum size 3. The assertion was
replaced by the DNF upper bound `n * 2^(n-1)` on the search depth.

## Unresolved

- No circuit model, machine model, or complexity class is defined.
- No research route is selected; see
  [the research direction](../../docs/RESEARCH_DIRECTION.md).

## Independent review

None performed.
