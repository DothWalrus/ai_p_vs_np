# Independent audit of the stack-to-single-tape simulation and the equivalence theorems

Date: 2026-12-23. Reviewer: independent adversarial agent. Scope:
[`StackToSingleTape.lean`](../../formalization/PvsNpCertificates/StackToSingleTape.lean),
[`Equivalence.lean`](../../formalization/PvsNpCertificates/Equivalence.lean),
and their descriptions in [`docs/PROGRESS.md`](../../docs/PROGRESS.md)
(section "Equivalence with single-tape machines"),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md),
[`README.md`](../../README.md), the docstring of
[`Statement.lean`](../../formalization/PvsNpCertificates/Statement.lean) and the
[synthesis report](2026-12-23-single-tape-equivalence-synthesis.md).
`SingleTape.lean` and `SingleTapeToStack.lean` were audited
[earlier](2026-12-23-single-tape-independent-audit.md) and were not re-audited.

## Plain-language summary

The repository states P versus NP on Mathlib's multi-stack machines and claims
a Lean proof that this statement is equivalent to the same statement on
one-tape Turing machines. The Lean kernel has accepted the proofs. This audit
checked what the kernel cannot: that the theorems say what the documents say,
that nothing in the files quietly changes their meaning, that they are not
true for an empty reason, and that the prose does not claim more than is
proved.

Outcome:

- **The theorems are what the documents say.** The seven statements were
  printed with all implicit arguments. Every name in them resolves to the
  definition in `Statement.lean` or `SingleTape.lean`. No hidden hypothesis,
  shadowed name, hole, extra axiom or custom notation was found.
- **The theorems are not vacuous.** Both sides of each equivalence hold for
  some languages and fail for others.
- **The proof architecture matches its description**, including the stated
  time bound.
- **One Lean defect, low severity.** `SingleTapePEqNP` and `SingleTapePNeNP`
  are defined in a section that does not expose their bodies. A downstream
  file written with Lean's module system cannot unfold them, so it cannot see
  what the right-hand side of `pEqNP_iff_singleTapePEqNP` says. The kernel
  statement is correct; the fix is one attribute.
- **Five documentation sentences are stronger than what is proved**, and two
  are stale now that this review exists. Replacement text is given in
  section 7. The most important point: the equivalence removes dependence on
  the *machine model* only. The encodings, the certificate convention, the
  time measure and the restriction to bitstring languages are written
  identically on both sides, so the theorem says nothing about whether those
  shared parts are right.

Nothing here bears on whether P equals NP.

## Verification level

| Item | Level |
| --- | --- |
| `singleTape_of_tm2`, `singleTapeInP_of_inP`, `singleTapeInNP_of_inNP`, `inP_iff_singleTapeInP`, `inNP_iff_singleTapeInNP`, `pEqNP_iff_singleTapePEqNP`, `pNeNP_iff_singleTapePNeNP` | kernel-checked (both files recompiled for this audit, exit 0, no warnings, output identical to the recorded evidence) |
| "The statements are the documented ones; no shadowing or hidden hypothesis" | checked by elaboration in a scratch file (output quoted below) and by reading |
| Scratch lemmas in the appendix | compiled against the pinned project in a scratch directory; **not** in the repository, not registered, not replay evidence |
| "`SingleTape.lean` is textbook P and NP" | reviewed written argument (earlier audit), not formalized |
| Judgements on the documentation | written review |

I did not re-verify proofs line by line, did not run `lakew build` or the
replay script, and did not re-audit Mathlib.

Replay commands, from the repository root (read-only):

```sh
./formalization/lakew env lean PvsNpCertificates/StackToSingleTape.lean
./formalization/lakew env lean PvsNpCertificates/Equivalence.lean
```

## 1. Exact statements

Output of `#check` with `pp.explicit` and `pp.fullNames`:

```lean
@PvsNpCertificates.singleTape_of_tm2 : ∀ {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) (g : α → Bool),
  Nonempty (@Turing.TM2ComputableInPolyTime α Bool αΓ Bool ea Computability.encodeBool g) →
    @PvsNpCertificates.SingleTapePolyTime α αΓ ea g
@PvsNpCertificates.singleTapeInP_of_inP : ∀ {L : Language Bool},
  PvsNpCertificates.InP L → PvsNpCertificates.SingleTapeInP L
@PvsNpCertificates.singleTapeInNP_of_inNP : ∀ {L : Language Bool},
  PvsNpCertificates.InNP L → PvsNpCertificates.SingleTapeInNP L
PvsNpCertificates.inP_iff_singleTapeInP : ∀ (L : Language Bool),
  Iff (PvsNpCertificates.InP L) (PvsNpCertificates.SingleTapeInP L)
PvsNpCertificates.inNP_iff_singleTapeInNP : ∀ (L : Language Bool),
  Iff (PvsNpCertificates.InNP L) (PvsNpCertificates.SingleTapeInNP L)
PvsNpCertificates.pEqNP_iff_singleTapePEqNP : PvsNpCertificates.PEqNP ↔ PvsNpCertificates.SingleTapePEqNP
PvsNpCertificates.pNeNP_iff_singleTapePNeNP : PvsNpCertificates.PNeNP ↔ PvsNpCertificates.SingleTapePNeNP
```

Checks made:

- **Hidden hypotheses.** The only instance argument anywhere is
  `[Fintype αΓ]` on `singleTape_of_tm2`, which is written in its signature.
  The file's seven `variable` lines all sit inside sections that are closed
  before `singleTape_of_tm2` (the last, `section Core`, ends at line 929), so
  none leaks. No theorem has universe parameters. There is no auto-bound
  implicit.
- **Constants in the statement types.** A metaprogram listed the constants
  each type mentions. `singleTape_of_tm2`: `Bool`, `Computability.encodeBool`,
  `Fintype`, `List`, `Nonempty`, `PvsNpCertificates.SingleTapePolyTime`,
  `Turing.TM2ComputableInPolyTime`. The four theorems of `Equivalence.lean`:
  only `Iff`, `Language`, `Bool` and the `PvsNpCertificates` names shown
  above.
- **Shadowing.** A scan of the whole environment for constants whose last
  name component is `InP`, `InNP`, `PEqNP`, `PNeNP`, `SingleTapePolyTime`,
  `SingleTapeInP`, `SingleTapeInNP`, `SingleTapePEqNP`, `SingleTapePNeNP`,
  `encodeBits`, `encodePair`, `Language`, `encodeBool` or
  `TM2ComputableInPolyTime` found exactly one of each: the
  `PvsNpCertificates` ones from `Statement.lean`, `SingleTape.lean` and
  `Equivalence.lean`, and Mathlib's `Language`, `Computability.encodeBool`,
  `Turing.TM2ComputableInPolyTime`. The namespaces opened in the file
  (`Turing`, `Computability`, `StateTransition`, `Function`,
  `StackToSingleTape`, `NotAllInP`, `TM2to1`, `Classical`) therefore cannot
  capture any of these names.
- **Same objects on both sides.** `#print` of `InP`, `InNP`, `SingleTapeInP`,
  `SingleTapeInNP` shows that the hypothesis of `singleTape_of_tm2`
  instantiated at `encodeBits` and `encodePair` is literally the machine
  clause of `InP` and `InNP`, and its conclusion is literally the machine
  clause of `SingleTapeInP` and `SingleTapeInNP`. The corollaries change
  nothing else: `decide`, the verifier, the certificate polynomial and the
  membership clause are passed through untouched.

One small observation: `[Fintype αΓ]` is logically redundant, because a
`FinTM2` already carries a finite input-stack alphabet equivalent to `αΓ`. It
is harmless; instances exist for `Bool` and `Bool ⊕ Bool`.

## 2. The single-tape statements

```lean
def SingleTapePEqNP : Prop := ∀ L : Language Bool, SingleTapeInNP L → SingleTapeInP L
def SingleTapePNeNP : Prop := ∃ L : Language Bool, SingleTapeInNP L ∧ ¬ SingleTapeInP L
```

These are `PEqNP` and `PNeNP` with each class replaced by its single-tape
counterpart, which is the right pair. "P = NP" is written as NP ⊆ P, as in
`Statement.lean`. Scratch lemmas confirm that `SingleTapePNeNP ↔ ¬
SingleTapePEqNP`, that `SingleTapeInP L → SingleTapeInNP L`, and hence that
`SingleTapePEqNP` gives equality of the two single-tape classes. None of
these three facts is in the repository; they would be cheap to add.

### Defect E1 (low): the two definitions are not exposed

`Equivalence.lean` opens with `public section`, whereas `Statement.lean`,
`SingleTape.lean` and `StackToSingleTape.lean` use `@[expose] public section`.
Under Lean's module system a `def` in a non-exposed public section exports
its name and type but not its body. A scratch file beginning with `module`
and importing `PvsNpCertificates.Equivalence` fails as follows:

```text
error: Tactic `unfold` failed to unfold `SingleTapePEqNP` in
  SingleTapePEqNP ↔ ∀ (L : Language Bool), SingleTapeInNP L → SingleTapeInP L
```

and `Iff.rfl` fails with "The following definitions were not unfolded because
their definition is not exposed: SingleTapePEqNP". The same file can unfold
`PEqNP` and `SingleTapeInP`. A non-module file (plain `import`) sees the
bodies, which is why the scratch `#print` above works.

Consequence: this is not a soundness problem, and the kernel statement of
`pEqNP_iff_singleTapePEqNP` is the intended one. But a later module in this
project cannot use the theorem to obtain the unfolded single-tape statement,
and a reader working from a module sees an opaque proposition on the
right-hand side. Fix: change line 16 of `Equivalence.lean` to `@[expose]
public section`, and consider adding

```lean
theorem singleTapePNeNP_iff_not : SingleTapePNeNP ↔ ¬ SingleTapePEqNP
```

The replay tool does not detect this.

## 3. Search for holes

Search of both files for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `ofReduceBool`,
`trustCompiler`, `macro`, `elab`, `syntax`, `notation`, `run_cmd`, `#eval`,
`instance`, `attribute`, `@[`, `local`, `scoped`, `deriving`,
`noncomputable`, `classical`:

- `axiom` appears once, in the header prose ("No new axioms").
- `@[expose] public section` (`StackToSingleTape.lean`); `public section`
  (`Equivalence.lean`, see E1).
- `@[instance_reducible] def subInhabited` and `@[instance_reducible] def
  wInhabited`. These are ordinary definitions, not global instances. They are
  passed explicitly.
- `deriving Fintype` on `WState`. This is the only declared instance in
  either file.
- `open Classical in noncomputable def restrict`, and `classical` inside
  `core`.
- `omit [...] in` four times.
- No other hit. No custom notation, macro, option, attribute or `#eval`.

Could an instance change the meaning of a main theorem? The existential of
`SingleTapePolyTime` takes `Fintype Γ`, `Inhabited Γ`, `Fintype Λ`,
`Inhabited Λ` as witnesses. In `package` and `core` they are:

| Slot | Supplied | Effect |
| --- | --- | --- |
| `Fintype Γ` | product and function instances for `Bool × ∀ k, Option (Fin a)` | The body never uses the data, so this says only that the alphabet is finite, which it is |
| `Inhabited Γ` (the blank) | Mathlib's instance for `TM2to1.Γ'`: unmarked cell, every track empty | Any element is a legitimate blank; `cell_ne_default` proves input symbols differ from it |
| `Fintype Λ` | `deriving Fintype` for `WState` over a `Finset` coerced to a type | Kernel-checked; data unused in the body |
| `Inhabited Λ` (the start state) | `wInhabited`, the state `scan` | Any state is a legitimate start state; this is the intended one |
| `DecidableEq Γ` | classical | Used only for the test `a = default` in `wrap`; any decision procedure defines the same function |

The earlier audit's argument stands: no choice of these instances gives the
machine information beyond the tape built from the input, so a bogus instance
cannot make the existential true cheaply. `restrict` is noncomputable only
because membership in the supporting set is decided classically; the result
is still a finite transition table.

## 4. Triviality and consistency

- **Hypothesis satisfiable.** `inP_empty`, `inNP_univ`, `inP_firstBit` give
  machines. Scratch lemmas `st_empty : SingleTapeInP 0` and `st_univ_np :
  SingleTapeInNP ⊤` apply the audited theorems to them.
- **Conclusion not true of everything.** Scratch lemma `not_everything : ∃ L,
  ¬ SingleTapeInP L ∧ ¬ SingleTapeInNP L` follows from
  `exists_not_inP_not_inNP` and the *other* direction (`inP_of_singleTapeInP`,
  `inNP_of_singleTapeInNP`), so it does not depend on the file under audit.
  From it, `polytime_not_trivial : ∃ g, ¬ SingleTapePolyTime encodeBits g`.
  The direct reason is a counting argument, not formalized: a witness is, up
  to renaming, two natural numbers and finitely many finite tables, so only
  countably many functions `g` have one, while there are uncountably many
  languages.
- **Both sides of each equivalence are non-constant.** `InP` holds for the
  empty language and fails for some language, so `inP_iff_singleTapeInP` is
  an equivalence between two predicates that each take both truth values.
  The same holds for NP.
- **Mutual consistency.** I looked for a clash with `exists_not_inP`,
  `fun_unique` and `same_tm_two_functions`. There is none. In particular
  `same_tm_two_functions` (one bare machine computes both constant functions
  under different output labellings) is respected: `singleTape_of_tm2` builds
  the acceptance map from the labelling `oa` (`acc y := decide (y = enc ⟨k₁,
  oa.invFun true⟩)`), so two labellings give two different single-tape
  deciders, as they must.

What this cannot show: that the two definitions are *right*, only that they
agree and are not degenerate.

## 5. Proof architecture against the descriptions

Read from docstrings and lemma statements.

| Described | In the file |
| --- | --- |
| Reuse of Mathlib `TM2to1` and `TM1to0` | Yes. The emulators are `TM2to1.tr` and `TM1to0.tr`; `TM2to1.tr_respects_aux₂`, `TM2to1.trCfg_init`, `TM1to0.tr_supports`, `TM2to1.tr_supports` are used unchanged |
| Timed lemma `tm1to0_run` | A `TM1` run of `t` steps costs at most `t * (D + 1)` `TM0` steps, `D` bounding the move/write depth; `wdepth_tr` gives `D = 2` for the `TM2to1` emulator |
| Timed lemma `tm2to1_run` | A `TM2` run of `t` steps from stacks of height at most `N` costs at most `t * (1 + A * (2 * (N + P * t + A) + 2))` `TM1` steps |
| Height growth | `stk_length_run`, from `Composition.stepAux_stk_length` and `Composition.maxPush` |
| Normalisation via `NotAllInP.run_sim` | Yes, in `singleTape_of_tm2`: stacks, labels and states become `Fin` types and every stack alphabet `Fin a`; `run_sim` returns a run with the same step count `t` |
| `restrict` to a finite supporting set | `restrict`, `restrict_run`, `restrict_step_none`; the set is `TM1to0.trStmts … (TM2to1.trSupp M Finset.univ)` |
| The `mirror` trick | `mirror`, `mirror_run`, `pre_tape` (the tape after preprocessing equals the mirror image of `TM2to1.trInit`, by `rfl`) |
| `wrap` pre- and post-processing | `wrap_pre` (`length + 2` steps), `wrap_halt_step` (one step into `done b`), `head_readOut` |
| Time bound `n + 3 + 3·p(n)·(1 + A·(2·(n + P·p(n) + A) + 2))` | The witness polynomial in `core` is `X + C 3 + C 3 * (p * (C 1 + C A * (C 2 * (X + C P * p + C A) + C 2)))`, which is this expression. Step count: `n + 2` preprocessing, at most `3 · n₁` simulation, 1 final step |

Every item is supported. The PROGRESS paragraph, the synthesis section "How
the proofs go" and the file header describe the same construction. "Quadratic
in `p(n)`" is correct (the term `p · P · p`).

No description was found that the file does not support.

## 6. Recompilation and axiom lines

Both files recompiled with exit 0 and no warning. The outputs are
byte-identical to
[`replay-StackToSingleTape.txt`](../../formalization/evidence/replay-StackToSingleTape.txt)
and
[`replay-Equivalence.txt`](../../formalization/evidence/replay-Equivalence.txt).

| Theorem named in the documents | `#print axioms` line | Axioms |
| --- | --- | --- |
| `singleTape_of_tm2` | yes | `propext`, `Classical.choice`, `Quot.sound` |
| `singleTapeInP_of_inP` | yes | same |
| `singleTapeInNP_of_inNP` | yes | same |
| `inP_iff_singleTapeInP` | yes | same |
| `inNP_iff_singleTapeInNP` | yes | same |
| `pEqNP_iff_singleTapePEqNP` | yes | same |
| `pNeNP_iff_singleTapePNeNP` | yes | same |
| `steps_sim`, `tm1to0_run`, `tm2to1_run`, `package`, `core` (file header) | yes | `steps_sim`: `propext`, `Quot.sound`; others as above |

Lemmas named in the header without their own line (`tm1to0_stmt`,
`tm1to0_step`, `go_steps`, `ret_steps`, `tm2to1_stmt`, `tm2to1_step`,
`stk_length_run`, `restrict_run`, `mirror_run`, `wrap_pre`, `pre_tape`,
`head_readOut`) are all dependencies of `core`, whose report covers them.

The synthesis's count "59 explicit axiom checks across 15 registered sources"
matches the sources: 59 `#print axioms` lines in 15 files, all 15 imported by
the root file.

## 7. Documentation sentences

### Stronger than what is proved

**D1.** `docs/PROGRESS.md`: "The statement no longer depends on the choice of
Mathlib's multi-stack model." The same claim is in the header of
`Equivalence.lean`: "This removes the dependence of the statement on
Mathlib's multi-stack model".

Half accurate. What is proved is that the multi-stack statement is equivalent
to one on another Mathlib model, `TM0`. Two machine models now have to agree
for the statement to be wrong about machines, which is real reassurance. But
everything else is shared verbatim by both sides and is untested by the
theorem: languages over `Bool`, `encodeBits`, `encodePair`, the certificate
bound `|c| ≤ p(|x|)`, time measured in the length of the encoded input,
`Polynomial ℕ` bounds, and NP defined by verifiers. Replacement:

> The statement no longer depends on which of Mathlib's two machine models
> (multi-stack `TM2` or single-tape `TM0`) is used. It still depends on what
> the two forms share: the encodings `encodeBits` and `encodePair`, the
> certificate-length convention, the time measure, and Mathlib's definitions
> of `TM0` and `Tape`.

**D2.** `docs/PROGRESS.md`: "There is no further formal object to compare
against: at this point the definitions simply have to be read." Likewise the
synthesis: "not formalizable further", and
`research/lean-verification-policy.txt`: "which cannot be formalized
further".

Too strong. Further formal comparisons are possible, for example NP through
nondeterministic machines, a verifier input with a separator over a binary
alphabet, a one-way tape with write-and-move steps, or a proof that a
concrete language is NP-complete. What is true is that some definition must
eventually be accepted by reading. Replacement:

> No further formal comparison has been made. Others are possible (NP by
> nondeterministic machines, a separator encoding of the verifier's input, a
> one-way tape), but in the end some definition has to be accepted by reading
> it; `SingleTape.lean` is the one offered for that.

**D3.** `README.md`, first table row: "…proved equivalent in Lean to
single-tape Turing-machine definitions; independently reviewed, no defect
found".

The equivalence claim is accurate. "Independently reviewed, no defect found"
was written before `StackToSingleTape.lean` and `Equivalence.lean` had been
reviewed (PROGRESS says so). After this audit it is accurate up to defect E1.
Suggested text:

> Lean definitions of P, NP, "P = NP" and "P ≠ NP" on Mathlib's multi-stack
> Turing machines, proved equivalent in Lean to the same definitions on
> Mathlib's single-tape machines (same encodings and certificate convention
> on both sides); definitions and theorem statements independently reviewed

**D4.** Synthesis: "It is a proof that the question has been written down
correctly."

Too strong. It is a proof that two formal versions of the question, differing
only in the machine model, agree. That either is the textbook question rests
on the written review of `SingleTape.lean`. The sentence before it, "**This
is not progress on P versus NP itself**", is accurate and should stay.
Replacement:

> It is a proof that the way the question is written down does not depend on
> which of two machine models is used. That the single-tape form is the
> textbook question is a reviewed written judgement.

**D5.** Synthesis: "the same languages are in P, the same languages are in
NP, and the question has the same answer, whether one uses multi-stack
machines or ordinary single-tape Turing machines."

Accurate for the definitions in `SingleTape.lean`. "Ordinary" should be tied
to that file: "…or the single-tape Turing machines of `SingleTape.lean`
(Mathlib's `TM0`)".

### Stale

**D6.** `docs/PROGRESS.md`: "`StackToSingleTape.lean` (1004 lines) and
`Equivalence.lean` have been checked by the Lean kernel and searched for
holes, but their statements have not been reviewed by an independent agent."
Replacement:

> `StackToSingleTape.lean` and `Equivalence.lean` were independently audited
> for statement-versus-prose agreement
> ([report](../research/reports/2026-12-23-equivalence-independent-audit.md)).
> The proofs themselves rest on the kernel check.

The matching bullets in the synthesis ("**not independently reviewed** … is
still owed") and in `docs/RESEARCH_DIRECTION.md` ("independent review of
`StackToSingleTape.lean` and `Equivalence.lean`" listed as an open
obligation) should be updated the same way.

### Accurate as written

- `Statement.lean` docstring: "`Equivalence.lean` proves that these classes
  equal the classes defined with single-tape Turing machines in
  `SingleTape.lean`, and that `PEqNP` and `PNeNP` are equivalent to their
  single-tape forms."
- `docs/LEAN_VERIFICATION.md`, the paragraph on `Equivalence.lean` and the
  two list entries.
- PROGRESS: "So `PEqNP` holds exactly when every language with a
  polynomial-time single-tape verifier has a polynomial-time single-tape
  decider", and the status line "kernel-checked in both directions".
- `StackToSingleTape.lean` header, including "The converse direction is not
  in this file" and the time bound.

## Residual trust

1. **`SingleTape.lean` is the textbook definition.** Reviewed written
   argument only. The equivalence theorem transfers trust to this file; it
   does not create it.
2. **What both sides share.** `Language Bool`, `encodeBits`, `encodePair`,
   the certificate bound, the time measure, the verifier formulation of NP. A
   mistake here would be reproduced on both sides and the equivalence would
   still hold.
3. **Mathlib's definitions** of `TM0.Machine`, `TM0.step`, `TM0.init`,
   `Tape`, `ListBlank`, `FinTM2`, `TM2.step`, `TM2ComputableInPolyTime`,
   `Polynomial`, `Language`. Read by the earlier audits, not re-read here.
4. **The Lean kernel, the pinned toolchain and precompiled Mathlib
   artifacts.** Not rebuilt or re-audited.
5. **Scratch results in this report** are not replay evidence.

## Unresolved, and next concrete steps

- Fix E1: expose the two definitions in `Equivalence.lean`; rebuild; replay.
- Add `SingleTapePNeNP ↔ ¬ SingleTapePEqNP` to `Equivalence.lean` (proved in
  the scratch file).
- Apply the text changes D1 to D6.
- Still open and unaffected by this audit: no proof of `PEqNP` or `PNeNP`; no
  NP-complete language; no explicit language outside `InP`.

## Scope and outcome of this review

Performed: elaboration of the seven statements with all arguments shown;
environment scan for shadowed names; token search of both files; reading of
every definition and lemma statement in `StackToSingleTape.lean` and of the
whole of `Equivalence.lean`; recompilation and comparison with evidence;
scratch non-triviality and consistency lemmas; a module-system visibility
test; sentence-by-sentence comparison of the five documents.

Not performed: line-by-line proof checking (left to the kernel); a re-audit
of `SingleTape.lean`, `SingleTapeToStack.lean`, `NotAllInP.lean` or Mathlib;
a full build or replay; any edit to an existing file.

Outcome: one low-severity Lean defect (E1), five overstated sentences (D1 to
D5), stale review notes (D6). No defect in the mathematical content of the
theorems.

## Appendix: scratch sources

Compiled with `./formalization/lakew env lean <file>`; first file exit 0.

```lean
import PvsNpCertificates.Equivalence
import PvsNpCertificates.ReductionSanity
import PvsNpCertificates.FirstBit
import PvsNpCertificates.ConstantMachine
import PvsNpCertificates.PSubsetNP
namespace Audit
open PvsNpCertificates

example : SingleTapePEqNP = (∀ L : Language Bool, SingleTapeInNP L → SingleTapeInP L) := rfl
example : SingleTapePNeNP = (∃ L : Language Bool, SingleTapeInNP L ∧ ¬ SingleTapeInP L) := rfl
theorem st_neg : SingleTapePNeNP ↔ ¬ SingleTapePEqNP := by
  unfold SingleTapePNeNP SingleTapePEqNP; push Not; rfl
/-- Not using StackToSingleTape: only the previously audited direction. -/
theorem not_everything : ∃ L : Language Bool, ¬ SingleTapeInP L ∧ ¬ SingleTapeInNP L := by
  obtain ⟨L, h1, h2⟩ := exists_not_inP_not_inNP
  exact ⟨L, fun h => h1 (inP_of_singleTapeInP L h), fun h => h2 (inNP_of_singleTapeInNP L h)⟩
theorem polytime_not_trivial : ∃ g : List Bool → Bool, ¬ SingleTapePolyTime encodeBits g := by
  obtain ⟨L, h1, _⟩ := not_everything
  classical
  exact ⟨fun x => decide (x ∈ L), fun h => h1 ⟨_, fun x => by simp, h⟩⟩
theorem st_empty : SingleTapeInP (0 : Language Bool) := singleTapeInP_of_inP inP_empty
theorem st_univ_np : SingleTapeInNP (⊤ : Language Bool) := singleTapeInNP_of_inNP inNP_univ
theorem st_p_sub_np (L : Language Bool) (h : SingleTapeInP L) : SingleTapeInNP L :=
  (inNP_iff_singleTapeInNP L).mp (inP_imp_inNP L ((inP_iff_singleTapeInP L).mpr h))
theorem st_classes (h : SingleTapePEqNP) (L : Language Bool) : SingleTapeInP L ↔ SingleTapeInNP L :=
  ⟨st_p_sub_np L, h L⟩
end Audit
```

All six named lemmas report `propext`, `Classical.choice`, `Quot.sound`.

Visibility test (fails at the `unfold`, as quoted in section 2; the two
`example`s before it succeed):

```lean
module
import PvsNpCertificates.Equivalence
open PvsNpCertificates
example : PEqNP ↔ (∀ L : Language Bool, InNP L → InP L) := Iff.rfl
example (L : Language Bool) : SingleTapeInP L ↔ ∃ decide : List Bool → Bool,
    (∀ x, x ∈ L ↔ decide x = true) ∧ SingleTapePolyTime encodeBits decide := Iff.rfl
theorem t : SingleTapePEqNP ↔ (∀ L : Language Bool, SingleTapeInNP L → SingleTapeInP L) := by
  unfold SingleTapePEqNP
  rfl
```
