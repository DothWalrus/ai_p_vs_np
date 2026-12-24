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
  on each input a machine has at most one output and at most one halting
  time, and a run that produces an output takes at least one step. These
  lemmas come from the first audit.
- [`FunctionUnique.lean`](../formalization/PvsNpCertificates/FunctionUnique.lean):
  a machine *together with its alphabet identifications* computes at most one
  Boolean function (`fun_unique`). The bare machine does not determine the
  function: `same_tm_two_functions` exhibits one machine computing both
  constant functions under different output labellings. An earlier version of
  this report claimed the stronger, false statement; the second audit caught
  it.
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
- [`NotAllInP.lean`](../formalization/PvsNpCertificates/NotAllInP.lean):
  `countable_inP`, `countable_inNP`, `exists_not_inP`, `exists_not_inNP`.
  Only countably many languages are in each class, so some language is in
  neither; the definitions are not trivially everything. The proof shows that
  every machine computing a Boolean function, including one with infinite
  work-stack alphabets, has a counterpart in a countable family of codes that
  accepts exactly the inputs on which the function is true, then applies
  Cantor's argument. The language is not explicit, and the result says nothing about a
  language in NP that is not in P. `exists_not_tm2Decidable` gives a language
  not decided by any machine of the model in any time.
- [`Composition.lean`](../formalization/PvsNpCertificates/Composition.lean):
  `compComputableInPolyTime`, sequential composition of polynomial-time
  machines with no extra hypotheses. It rests on `output_length`: a machine's
  output is at most its input length plus a machine constant times its number
  of steps. The file then defines `PolyTimeReducible`, `NPHard` and
  `NPComplete` and proves reducibility is reflexive and transitive,
  `inP_of_reducible`, and `pEqNP_iff_npComplete_inP`: for an NP-complete `B`,
  `PEqNP ↔ InP B`. **No language is proved NP-complete**; the Cook–Levin
  theorem is not formalized, so `NPComplete` is not yet known to be
  satisfiable in this development. `pEqNP_of_npComplete_inP` and
  `pEqNP_iff_npComplete_inP` are therefore **conditional kernel-checked**:
  their hypothesis is established for no language. The only reductions
  exhibited so far are the identity and its compositions, so
  `PolyTimeReducible A B` has no checked instance with `A ≠ B`.
- [`ReductionSanity.lean`](../formalization/PvsNpCertificates/ReductionSanity.lean):
  only the empty language reduces to the empty language and only the full
  language to the full language, so neither is NP-hard (as with textbook
  many-one reductions); NP-hardness passes up along reductions; and
  `exists_not_inP_not_inNP`. These come from the third audit.

These are elementary facts about the definitions. They say nothing about any
hard language.

### Comparison with single-tape machines (Lean)

Status: **one direction kernel-checked; the converse is open.**

[`SingleTape.lean`](../formalization/PvsNpCertificates/SingleTape.lean) defines
`SingleTapePolyTime`, `SingleTapeInP` and `SingleTapeInNP` on Mathlib's `TM0`:
one two-way infinite tape, finite alphabet with a blank, finitely many states,
one move or one write per step, answer given by the halting state.

[`SingleTapeToStack.lean`](../formalization/PvsNpCertificates/SingleTapeToStack.lean)
proves `tm2_of_singleTape`, and hence `inP_of_singleTapeInP : SingleTapeInP L →
InP L` and `inNP_of_singleTapeInNP : SingleTapeInNP L → InNP L`. The tape is
held on two stacks and each single-tape step costs one multi-stack step; the
time bound is `3n + 3p(n) + 5`.

So each class of `Statement.lean` contains the corresponding single-tape
class: `SingleTapeInP L → InP L` and `SingleTapeInNP L → InNP L`. **This alone
gives no implication in either direction between `PEqNP` and the single-tape
statement of P = NP.** That needs the converse inclusions, that a multi-stack
machine can be simulated on one tape with polynomial overhead, which are not
proved here. Until they are, the equality of the classes rests on written
argument.

The single-tape definitions were independently reviewed
([report](../research/reports/2026-12-23-single-tape-independent-audit.md)) and
judged to be the textbook definitions up to conventions that change running
time by at most a polynomial; that judgement is a written argument, not a Lean
proof. The review found no feature of the definitions that would make the
converse false.

## What has not been done?

- No Lean proof that every language in the multi-stack `InP` or `InNP` is in
  the single-tape class (the other inclusion is proved).
- No circuit model has been formalized.
- No explicit language has been proved to lie outside `InP`; the existence
  proof is by counting.
- No lower bound for any explicit function family has been proved or
  reproduced beyond three variables.
- No research route has been selected. See
  [the research direction](RESEARCH_DIRECTION.md).
- `ConstantMachine`, `Determinism`, `Complement`, `PSubsetNP` and `FirstBit`
  were independently audited for statement-versus-prose agreement
  ([report](../research/reports/2026-12-23-sanity-checks-independent-audit.md)).
  `Composition.lean`, `NotAllInP.lean`, `FunctionUnique.lean` and the
  definitions of reducibility and NP-completeness were audited likewise
  ([report](../research/reports/2026-12-23-composition-counting-independent-audit.md)).
  `SingleTape.lean` and `SingleTapeToStack.lean` were audited too. `Counting.lean`,
  `ReductionSanity.lean` and the Python formula-size check have had no
  independent review.
- No language is proved NP-complete.
