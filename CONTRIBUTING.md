# Contributing

This project welcomes careful review, clear explanations, reproducible checks,
and small formalization steps. It does not claim to have resolved P versus NP.

## Access and review

Maintainers invite collaborators for direct write access. Direct access does
not make an argument correct: mathematical and code changes should receive
independent review before merging.

Use a separate branch for each focused change. Describe what changed, the
evidence supporting it, the commands you ran, and any remaining gap. Avoid
mixing a new research claim with unrelated cleanup.

## Describe the strength of every result

Use one of these descriptions in a report or pull request:

- **Lean-checked implication:** the exact theorem compiles, with all mathematical
  hypotheses visible. Explain whether those hypotheses have been established
  for the intended application.
- **Computer-assisted finite verification:** the stated finite family of
  objects is covered exhaustively, with the search space and any symmetry
  reduction justified.
- **Written argument:** a derivation available for review, with sources and
  assumptions identified, but not fully formalized.
- **Exploratory computation or conjecture:** a useful test or proposed statement
  without a proof or rigorous certificate.

Do not present finite tests as a statement about all input sizes. Do not
describe a successful Python run, a pattern in small cases, or agreement
between agents as a proof. Distinguish a new observation from a consequence or
reproduction of prior work.

## Check claims against the known barriers

A proposed argument for P ≠ NP should say why it is not blocked by
relativization, natural proofs, and algebrization. A proposed polynomial-time
algorithm for an NP-complete problem should come with an implementation, a
correctness argument, and a stated running-time bound that others can test.
See [the research direction](docs/RESEARCH_DIRECTION.md).

## Lean contributions

Keep the pinned `lean-toolchain` and `lake-manifest.json` unless a version update
is itself the purpose of the change. From the repository root:

```bash
./formalization/lakew build
./formalization/lakew env lean PvsNpCertificates/Counting.lean
```

For a new theorem, include its exact statement, the build output, an axiom
report, and a plain-language account of what has been proved. Do not add
`sorry`, `admit`, or a new mathematical axiom asserting the desired conclusion.

A theorem proved from an assumed bound is a valid implication, but it does not
certify that bound. A theorem about an abstract definition says nothing about
Turing machines or circuits until the definition is connected to them.

Standard Lean logical foundations and external mathematical assumptions are
different things. Record both honestly; a standard axiom report is not a claim
that the compiler, dependency cache, or every imported library was independently
audited for this project.

## Python and computational contributions

Run the checks listed in the README. Keep core scripts standard-library-only
unless a dependency is necessary and documented. Provide a small, bounded
reproduction rather than a long uncontrolled search.

Do not disable assertions using `python -O` or `PYTHONOPTIMIZE`; the verification
scripts use them to enforce their claimed properties.

For exhaustive searches, explain why the enumeration is complete, how
symmetries are used, and what independent check guards the result. Sampling
alone does not certify what happens outside the sample.

Do not commit virtual environments, `.lake` builds, downloaded toolchains,
compiled caches, secrets, local account information, or unpublished private
communications. Add source URLs and provenance for data; include third-party
files only when redistribution is permitted by their licenses.

## Helpful first contributions

1. Reproduce the existing Python and Lean checks on another machine.
2. Improve the beginner explanations without strengthening the claims.
3. Audit the formula-size search and its tests.
4. Formalize one further step of Shannon's counting argument.
5. Review the candidate targets in
   [the research direction](docs/RESEARCH_DIRECTION.md).

The repository's original contributions use Apache License 2.0 unless stated
otherwise. Preserve existing licenses and notices for adapted third-party work.
