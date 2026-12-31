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

- the general time-hierarchy theorem; `DiagonalUpper.lean` proves only that
  one language is decidable in exponential but not polynomial time;
- binary-index encodings of circuits (for CNF formulas one binary format is
  done, in `CnfSatBin.lean`), 3-SAT with three pairwise different literals
  or three different variables per clause (exactly three literals with
  repeated literals allowed is done, in `ExactThreeSat.lean`),
  and further Karp reductions beyond those formalized (Independent Set,
  Vertex Cover, Clique, 3-Colourability, Dominating Set, Hitting Set, Set
  Cover, Directed Hamiltonian Cycle, and Subset Sum and Partition in
  binary), for example the undirected Hamiltonian cycle problem, Hamiltonian
  path, the travelling salesman problem or 3-dimensional matching; the
  textbook reduction from Subset Sum to Partition as an explicit map; binary
  encodings of the graph and set
  problems; binary formats for Subset Sum and Partition other than the one
  formalized (their strict canonical versions are done, in
  `SubsetSumStrict.lean` and `Partition.lean`).

## Candidate first targets

Each is a small, checkable step. None is expected to resolve P versus NP.

1. **Finish Shannon's counting bound in Lean.** Done on 2026-12-24 in
   `Circuits.lean`, which also supplies reusable circuit definitions.
2. **Exact small-case complexity with certificates.** Extend the formula-size
   computation to circuit size, or to four variables, with independently
   checkable lower-bound certificates rather than trust in search
   completeness. This reproduces known tables and tests whether certificates
   can be made Lean-checkable.
3. **Formalize a classical restricted lower bound.** Done on 2026-12-24 for
   Khrapchenko's quadratic formula bound for parity (`Khrapchenko.lean`).
4. **Formalize one barrier.** A Lean statement of the Baker–Gill–Solovay
   theorem would require machine and oracle definitions and is substantially
   larger than the items above.
5. **Meta-complexity.** Study the Minimum Circuit Size Problem and related
   questions, where recent published work connects lower bounds, learning and
   cryptography. This needs a literature review before any target is named.

Items 1 and 3 are complete (`Circuits.lean`, `Khrapchenko.lean`), and circuits
are connected to the machine classes: `pNeNP_of_not_inPPoly` in `PPoly.lean`
says an NP language without polynomial-size circuits would give `PNeNP`. The
basic formal link for the circuit route (general circuits, P ⊆ P/poly, and the
implication to `PNeNP`) is therefore in place. Restricted circuit classes,
depth, circuit satisfiability and any explicit NP language presented as a
family of Boolean functions are not formalized; and what is missing above all
is any lower-bound idea that gets past the barriers above.

Options for the maintainer's decision: reduce `Universal.U` to circuit
satisfiability (the tableau in `PPoly.lean` is the core of such a reduction);
formalize a restricted-model lower bound stronger than Khrapchenko's (for
example parity not in AC0); or formalize one of the barriers.

## What would not count as progress

- A lower bound verified only for small input sizes.
- An argument that relativizes, or a combinatorial property that is natural in
  the Razborov–Rudich sense, presented without addressing the barrier.
- A heuristic SAT algorithm that is fast on tested instances, without a
  worst-case running-time proof.
- A new statement equivalent to P ≠ NP with no proof of either side.
