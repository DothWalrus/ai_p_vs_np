# Progress and verification status

Status as of 2026-12-23: **no proof that P ≠ NP or that P = NP; no new lower
bound or algorithm; no claim of a novel theorem.** The repository was started
on this date and contains two starter checks.

## The research target

P is the class of decision problems solvable in polynomial time by a
deterministic Turing machine. NP is the class whose yes-instances have
certificates checkable in polynomial time. The question is whether P = NP.

In less technical language, we are asking whether every problem whose answers
are quick to check is also quick to solve. Our finite checks test tools on tiny
objects; a proof must cover every input size and every possible algorithm.

## What has been checked?

### Counting Boolean functions (Lean)

Status: **kernel-checked.**

[`Counting.lean`](../formalization/PvsNpCertificates/Counting.lean) proves:

- `card_boolean_functions`: there are exactly `2 ^ 2 ^ n` functions
  `(Fin n → Bool) → Bool`.
- `exists_undescribed_function`: for any map from `Fin m` to those functions
  with `m < 2 ^ 2 ^ n`, some function is outside its range.

This is the pigeonhole step of Shannon's 1949 argument that most Boolean
functions need large circuits. It is prior art and elementary. The file does
not define circuits or count them, so it does not yet prove Shannon's bound.
Shannon's argument is nonconstructive and gives no explicit hard function, so
even completed it would say nothing about NP.

The recorded axiom report is in
[`formalization/evidence/counting-axioms.txt`](../formalization/evidence/counting-axioms.txt):
`propext`, `Classical.choice`, and `Quot.sound` only. It was produced on
2026-12-23 by compiling this exact source with the same pinned Lean and Mathlib
revisions in an existing local installation. The project's own
`./formalization/bootstrap.sh` and `scripts/verify_lean_certificates.py` have
**not yet been run in this repository**; do that before relying on the replay
tooling.

### De Morgan formula sizes for at most three variables (Python)

Status: **computer-assisted finite verification; reproduction of known
values.**

`research/formula_size.py` computes, for every nonconstant Boolean function of
three variables, the least number of leaves in a formula over AND, OR and
literals. The search builds all functions of each size from all splits into
two smaller sizes, so a function first appears at its minimum size.

The recorded run ([result](../research/formula_size_result.txt)) covers 254
functions. The largest minimum size is 10, attained only by three-variable
parity and its negation. Each function's witness formula is re-evaluated
independently; sizes are checked to be invariant under negation; and
Khrapchenko's bound is checked exactly over all pairs of subsets. The tests
compare against a separate unpruned enumeration for small sizes.

The minimality claim rests on the completeness of the search, which is
reviewed by the tests but not formalized. These values are prior art. Formula
size is a weaker model than circuit size, and three variables say nothing
about growth rates.

## What has not been done?

- No definition of Turing machines, P, NP, or circuits has been formalized
  here.
- No lower bound for any explicit function family has been proved or
  reproduced beyond three variables.
- No research route has been selected. See
  [the research direction](RESEARCH_DIRECTION.md).
- No independent review of the starter checks has been performed.
