# Progress and verification status

Status as of 2026-12-23: **no proof that P ≠ NP or that P = NP; no new lower
bound or algorithm; no claim of a novel theorem.** The repository was started
on this date. It contains a Lean statement of the question with sanity
checks, and two starter checks.

## The research target

P is the class of decision problems solvable in polynomial time by a
deterministic Turing machine. NP is the class whose yes-instances have
certificates checkable in polynomial time. The question is whether P = NP.

In less technical language, we are asking whether every problem whose answers
are quick to check is also quick to solve. Our finite checks test tools on tiny
objects; a proof must cover every input size and every possible algorithm.

## What has been checked?

### Statement of P versus NP (Lean)

Status: **definitions kernel-checked as Lean terms; faithfulness to the
textbook definitions independently reviewed in writing, not formalized.**

[`Statement.lean`](../formalization/PvsNpCertificates/Statement.lean) defines,
for languages of bitstrings (`Language Bool`):

- `InP L`: a Boolean function decides `L` and is computed in polynomial time
  by a machine in Mathlib's `Turing.TM2ComputableInPolyTime` sense.
- `InNP L`: there are a polynomial-time verifier and a polynomial `p` with
  `x ∈ L` exactly when some certificate of length at most `p(|x|)` is accepted
  together with `x`.
- `PEqNP`: every language in NP is in P. `PNeNP`: some language in NP is not
  in P. The file proves `PNeNP ↔ ¬ PEqNP`.

**Neither `PEqNP` nor `PNeNP` is proved.** The file states the question only.

The machine model is a multi-stack machine, not the textbook single-tape
Turing machine, and Mathlib contains no timed simulation between them. An
[independent adversarial audit](../research/reports/2026-12-23-statement-independent-audit.md)
examined the definitions down to Mathlib's primitives (alphabet finiteness,
what one step is, the halting convention, encodings, quantifier structure) and
found no defect. Its conclusion that these classes equal textbook P and NP is
a reviewed written argument. Until a simulation is formalized, describe
`PEqNP` as "P = NP for Mathlib's multi-stack model, believed equivalent to the
textbook statement by a reviewed but unformalized argument".

### Sanity checks on the statement (Lean)

Status: **kernel-checked.** Each file's axiom report lists only `propext`,
`Classical.choice` and `Quot.sound`.

- [`ConstantMachine.lean`](../formalization/PvsNpCertificates/ConstantMachine.lean):
  every constant Boolean function is polynomial-time computable (an explicit
  two-stack machine, `n + 1` steps), so the empty language and the language of
  all bitstrings are in `InP` and in `InNP`. The definitions are not vacuous.
- [`Determinism.lean`](../formalization/PvsNpCertificates/Determinism.lean):
  a machine has at most one output and a unique halting time on each input,
  and never halts in zero steps. So the machine determines the function it is
  said to compute. These lemmas come from the audit.
- [`Complement.lean`](../formalization/PvsNpCertificates/Complement.lean):
  if `L` is in `InP` then so is its complement.
- [`PSubsetNP.lean`](../formalization/PvsNpCertificates/PSubsetNP.lean):
  `inP_imp_inNP`, the standard fact P ⊆ NP, and
  `pEqNP_iff_classes_eq : PEqNP ↔ ∀ L, InP L ↔ InNP L`. From a decider the
  proof builds a verifier that strips the certificate, restores the instance
  on the decider's input stack through a scratch stack, and then runs the
  decider's program as an embedded sub-machine. Mathlib has no composition
  theorem for these machines, so the file proves its own embedding-simulation
  lemmas.
- [`FirstBit.lean`](../formalization/PvsNpCertificates/FirstBit.lean): the
  language of bitstrings whose first bit is 1 is in `InP` and `InNP`, and is
  neither empty nor everything.

These are elementary facts about the definitions. They say nothing about any
hard language.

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
revisions. The repository's Lean packages directory is a local link to an
existing installation of the same pinned revisions; `./formalization/bootstrap.sh`
has not been run on a fresh clone.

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

- No Lean proof that the multi-stack definitions of P and NP agree with the
  textbook single-tape ones.
- No circuit model has been formalized.
- No language has been proved to lie outside `InP`, even by a counting
  argument.
- No lower bound for any explicit function family has been proved or
  reproduced beyond three variables.
- No research route has been selected. See
  [the research direction](RESEARCH_DIRECTION.md).
- No independent review of the two starter checks or of the sanity-check
  files has been performed beyond the Lean kernel; only `Statement.lean` was
  audited by a reviewer.
