# Current research direction

This document records the known obstacles and candidate first targets, not a
proposed proof. It supplements the beginner overview in the
[README](../README.md) and the [verification-status report](PROGRESS.md).

> **No route has been selected.** The maintainer has not yet chosen a starting
> paper or approach. The candidates below are options to decide between, not a
> plan in progress.

## Start with the correct global question

P ≠ NP would follow from a superpolynomial lower bound on the Boolean circuit
size of any single problem in NP. P = NP would follow from a polynomial-time
algorithm for any single NP-complete problem, such as SAT.

Deriving another statement equivalent to P ≠ NP does not establish it. Neither
does verifying a lower bound for small input sizes.

## Barriers every proposal must address

Three published results rule out broad classes of techniques. A proposed
argument that does not say how it avoids them should be presumed blocked.

1. **Relativization** (Baker, Gill and Solovay, 1975). There are oracles
   relative to which P = NP and oracles relative to which P ≠ NP. An argument
   that remains valid when every machine is given the same oracle cannot settle
   the question. Plain diagonalization and simulation arguments relativize.
2. **Natural proofs** (Razborov and Rudich, 1997). A circuit lower-bound proof
   that uses a property of functions which is efficiently recognizable and
   holds for a large fraction of all functions would break pseudorandom
   function generators believed to exist. Most known combinatorial lower-bound
   arguments have this form.
3. **Algebrization** (Aaronson and Wigderson, 2009). Arithmetization
   techniques, which avoid relativization, are still insufficient in a precise
   extended sense.

## Where the known results stop

These are prior results as the maintainers understand them; check the cited
sources before relying on any constant.

- For general Boolean circuits, the best known lower bounds for explicit
  functions are linear in the number of inputs, with a small constant.
- For De Morgan formulas, the best known lower bounds for explicit functions
  are roughly cubic (Håstad, with later refinements).
- Strong lower bounds are known for restricted models: bounded-depth circuits
  (parity is not in AC0), monotone circuits (Razborov's bound for clique), and
  bounded-depth circuits with modular gates of prime modulus.

The gap between a linear bound and a superpolynomial one is the problem.

## State of the formal statement

As of 2026-12-23 the question is stated in Lean (`PEqNP`, `PNeNP`) with P ⊆ NP
and basic sanity checks proved; see [the progress report](PROGRESS.md). Open
obligations on the statement itself, from the independent audit:

- a kernel-checked polynomial-time simulation of Mathlib's multi-stack
  machines by a single-tape machine. The other direction is proved in
  `SingleTapeToStack.lean`;
- an explicit language outside `InP` (the existing proof in `NotAllInP.lean`
  is by counting), for example via a time-hierarchy argument;
- the Cook–Levin theorem, or any proof that some language satisfies
  `NPComplete`. Composition of machines and reductions are now available in
  `Composition.lean`; until some language is proved NP-complete,
  `pEqNP_iff_npComplete_inP` has no instance.

## Candidate first targets

Each is a small, checkable step. None is expected to resolve P versus NP.

1. **Finish Shannon's counting bound in Lean.** Define circuits over a fixed
   basis, bound the number of circuits of size `s`, and combine with
   `exists_undescribed_function`. This exercises the formalization tooling on
   a classical theorem and produces reusable circuit definitions.
2. **Exact small-case complexity with certificates.** Extend the formula-size
   computation to circuit size, or to four variables, with independently
   checkable lower-bound certificates rather than trust in search
   completeness. This reproduces known tables and tests whether certificates
   can be made Lean-checkable.
3. **Formalize a classical restricted lower bound.** For example Khrapchenko's
   quadratic formula bound for parity, which the Python check already uses as
   a cross-check.
4. **Formalize one barrier.** A Lean statement of the Baker–Gill–Solovay
   theorem would require machine and oracle definitions and is substantially
   larger than the items above.
5. **Meta-complexity.** Study the Minimum Circuit Size Problem and related
   questions, where recent published work connects lower bounds, learning and
   cryptography. This needs a literature review before any target is named.

Recommendation for the maintainer's decision: begin with item 1, because its
definitions are prerequisites for items 2 to 4.

## What would not count as progress

- A lower bound verified only for small input sizes.
- An argument that relativizes, or a combinatorial property that is natural in
  the Razborov–Rudich sense, presented without addressing the barrier.
- A heuristic SAT algorithm that is fast on tested instances, without a
  worst-case running-time proof.
- A new statement equivalent to P ≠ NP with no proof of either side.
