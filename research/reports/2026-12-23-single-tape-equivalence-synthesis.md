# The Lean statement of P versus NP is equivalent to its single-tape form

Date: 2026-12-23.

## Plain-language summary

The repository's statement of P versus NP was written using Mathlib's
multi-stack machines, which are not the machines textbooks use. It is now
proved in Lean that this makes no difference: the same languages are in P,
the same languages are in NP, and the question has the same answer, whether
one uses multi-stack machines or the single-tape Turing machines of
`SingleTape.lean` (Mathlib's `TM0`).

**This is not progress on P versus NP itself.** It is a proof that the way the
question is written down does not depend on which of two machine models is
used. That the single-tape form is the textbook question is a reviewed
written judgement. Simulating one machine model by
another with polynomial overhead is classical; the contribution here is that
it is machine-checked for these definitions.

## Exact statements

In [`Equivalence.lean`](../../formalization/PvsNpCertificates/Equivalence.lean):

```lean
theorem inP_iff_singleTapeInP (L : Language Bool) : InP L ↔ SingleTapeInP L
theorem inNP_iff_singleTapeInNP (L : Language Bool) : InNP L ↔ SingleTapeInNP L
theorem pEqNP_iff_singleTapePEqNP : PEqNP ↔ SingleTapePEqNP
theorem pNeNP_iff_singleTapePNeNP : PNeNP ↔ SingleTapePNeNP
```

They rest on, for every finite input alphabet `αΓ`, encoding `ea : α → List αΓ`
and `g : α → Bool`:

```lean
theorem tm2_of_singleTape : SingleTapePolyTime ea g → Nonempty (TM2ComputableInPolyTime ea encodeBool g)
theorem singleTape_of_tm2 : Nonempty (TM2ComputableInPolyTime ea encodeBool g) → SingleTapePolyTime ea g
```

in [`SingleTapeToStack.lean`](../../formalization/PvsNpCertificates/SingleTapeToStack.lean)
and [`StackToSingleTape.lean`](../../formalization/PvsNpCertificates/StackToSingleTape.lean).
The single-tape notions are defined in
[`SingleTape.lean`](../../formalization/PvsNpCertificates/SingleTape.lean) on
Mathlib's `Turing.TM0`.

## Verification level

- All statements above: **kernel-checked.** The replay
  (`python3 scripts/verify_lean_certificates.py --no-build`, run after a full
  `./formalization/lakew build`) passed 59 explicit axiom checks across 15
  registered sources on 2026-12-23. Every report lists at most `propext`,
  `Classical.choice`, `Quot.sound`. The sources contain no `sorry`, `admit`,
  `set_option`, `native_decide` or added axiom; the replay tool now rejects
  those tokens.
- That `SingleTape.lean` gives the textbook definitions: **independently
  reviewed written judgement**
  ([audit](2026-12-23-single-tape-independent-audit.md)). Other formal
  comparisons are possible but none has been made. Residual conventions: a step is one move or one write; the tape is
  two-way infinite; the machine answers by halting state; the verifier's input
  uses tagged symbols rather than a separator.

## How the proofs go

- Single tape to stacks (531 lines): the tape is two stacks; one tape step is
  one stack-machine step; then both stacks are emptied and the answer pushed.
  Time `3n + 3p(n) + 5`.
- Stacks to single tape (1004 lines): Mathlib's existing untimed translations
  `TM2to1` and `TM1to0` are reused, with new step-count lemmas. One stack step
  costs a number of tape steps linear in the stack heights, which are bounded
  by input length plus a constant times the number of steps
  (`Composition.stepAux_stk_length`). Infinite work alphabets are removed by
  the normalisation from `NotAllInP.lean`, which preserves step counts. States
  are restricted to a finite supporting set. The raw input tape is put into
  the expected layout by running the mirror image of the emulator, which
  avoids reversing the input. The answer is read from the output track into a
  halting state.

## Independent review

- `SingleTape.lean` and `SingleTapeToStack.lean`: audited; no defect. The
  audit also found no feature of the definitions that would make the converse
  false.
- `StackToSingleTape.lean` and `Equivalence.lean`: audited afterwards
  ([report](2026-12-23-equivalence-independent-audit.md)); statements match
  the prose, one visibility defect fixed. At the time of writing: The synthesizing agent checked the main statements, searched
  for holes, rebuilt and replayed. The kernel guarantees the proofs; an
  independent check that the stated theorems are the documented ones is still
  owed, though `Equivalence.lean` is short and its four statements are quoted
  above.

## Unresolved

- No proof of `PEqNP` or `PNeNP`.
- No language proved NP-complete.
- No explicit language proved outside `InP`.
- `./formalization/bootstrap.sh` has not been run on a fresh clone.
