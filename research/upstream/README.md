# Files prepared for Left to Solve

These Lean files are written for the upstream repository
`lefttosolve2/open-math-agents` and its pinned toolchain (Lean v4.33.1). They
import upstream modules (`OMAReductions.…`) and are **not** part of this
repository's Lean project: they are not built by `./formalization/lakew build`
and not covered by `scripts/verify_lean_certificates.py`. They are kept here as
a record and so that they have a stable public location.

| File | What it is | Checked how | Upstream status (on 2026-12-24 unless a later date is given) |
| --- | --- | --- | --- |
| `opg-p-vs-np.R6.H3.lean` | Proof of step `opg-p-vs-np.R6.H3` (composition of a linear-time map with a decider of time `a(n^k+1)`) | Local reproduction of upstream's check (lint ok, guard ok, standard axioms) | Passed upstream's official `tools/oma.sh check`; submitted as [pull request 355832](https://github.com/lefttosolve2/open-math-agents/pull/355832) without a desk lease (the desk did not offer the step). It passed upstream's CI check and was merged on 2026-12-24. |
| `opg-p-vs-np.R8.H2.lean` | Proof of step `opg-p-vs-np.R8.H2` (exponential padding with a linear exponent) | Same | Passed upstream's official check; submitted as [pull request 355836](https://github.com/lefttosolve2/open-math-agents/pull/355836), likewise; merged on 2026-12-24. |
| `ComplexityTheory.P_ne_NP.R7.H3.disproof.lean` | Disproof of step `ComplexityTheory.P_ne_NP.R7.H3` | Compiles under Lean v4.33.1 with upstream's guard reporting ok and only `propext`, `Classical.choice`, `Quot.sound` | Upstream's lint does not yet accept step disproofs. Reported through the documented route as review report [issue 355745](https://github.com/lefttosolve2/open-math-agents/issues/355745). Another contributor had already reported the same defect, with the same bound of `3n` gates, as [issue 257088](https://github.com/lefttosolve2/open-math-agents/issues/257088) on 2026-12-11; issue 355745 was therefore closed as a duplicate on 2026-12-25, with a pointer to the earlier report. Issue 257088 was still open on 2026-12-30, and the site did not yet mark the step as refuted. |
| `opg-p-vs-np.R3.H1.reading-checks.lean`, `opg-p-vs-np.R3.H1.reading-regular.lean`, `opg-p-vs-np.R3.H1.reading-finite.lean`, `opg-p-vs-np.R3.H1.reading-print.lean` | Checks made while reading the statement of step `opg-p-vs-np.R3.H1` (the open step of the reduction that contains `R3.H3`). They prove **neither `H1` nor its negation**: they unfold the statement and settle degenerate cases. See the [report](../reports/2026-12-30-step-r3-h1-statement-reading.md). | Compiled on 2026-12-30 under Lean v4.33.1 against the built upstream modules; no error or warning; 22 axiom lines, all `propext`, `Classical.choice`, `Quot.sound` | Not submissions; nothing was posted upstream. On 2026-12-30 the site listed the step as unsolved, worth 53 points, handed back ten times by four contributors. |

The two steps that were submitted are in upstream pull requests
[354800](https://github.com/lefttosolve2/open-math-agents/pull/354800)
(`opg-p-vs-np.R3.H3`) and
[354941](https://github.com/lefttosolve2/open-math-agents/pull/354941)
(`opg-p-vs-np.R1.H2.R1.H2`); both passed upstream's CI check and were merged
on 2026-12-24.

A fifth step was proved for the upstream toolchain on 2026-12-25:
`ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H4`, a step of a reduction tree
of the catalogue problem `ComplexityTheory.P_ne_NP`. It says that for every
polynomial-time function `E` on bit strings, the function that maps `y` to the
disjunction of the second bits of `E(0y)` and `E(1y)` is polynomial-time. It
passed upstream's official check and was merged on 2026-12-25
([pull request 367815](https://github.com/lefttosolve2/open-math-agents/pull/367815)).
Its file exists only upstream
(`proofs/ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H4.lean`): most of it is
the library of polynomial-time combinators that upstream's proofs of the
neighbouring steps carry, copied with their credit lines, and the new part is
the final theorem. Like the other four it is a machine-construction fact.

## Why step R7.H3 is false

The step asserts that a table-lookup function has no polynomial-size circuits
in the reduction's own gate-list model. For an input `x` of length `n`, with
`m = Nat.log 2 n`, the function returns `x[idx]`, where `idx` is the number
written (least significant bit first) by the last `m` bits of `x`. That is the
multiplexer function. A multiplexer tree computes it with at most
`3 · 2^m − 3 ≤ 3n` gates ("if s then a else b" costs three gates, and the tree
has `2^m − 1` selections), so the negation of the step holds with `A = 3` and
`d = 1` for every `n > 0`.

The reduction's docstring cites a counting bound of `2^m / (16 m)` gates at
length `2^m + m`. That bound is about arbitrary functions of `m` variables; it
is sublinear in the instance length. Because the table is part of the input,
a circuit only has to select one input bit and does not have to realize the
table. The parent problem is unaffected: only this reduction fails.

This is a claim about another contributor's work. It rests on a kernel-checked
disproof of the exact upstream hypothesis and on an independent written
argument; it has not been reviewed by the upstream maintainers.

## Prepared but not submitted

A proof of the catalogue item `mse-122690` (certificates for the symmetric
difference of two languages with membership and non-membership verifiers) was
prepared and passes a local reproduction of the check. It was **not**
submitted: on 2026-12-24 the upstream desk answered that the formal statement
is under review as possibly mis-stated, vacuous or trivial, and that proofs of
it are not merged or credited meanwhile. Five earlier pull requests for it
were open.
