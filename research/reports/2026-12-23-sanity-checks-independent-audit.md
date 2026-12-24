# Independent audit of the sanity-check files

Date: 2026-12-23. Reviewer: independent adversarial agent. Scope:
`ConstantMachine.lean`, `Determinism.lean`, `Complement.lean`,
`PSubsetNP.lean`, `FirstBit.lean` in
[`formalization/PvsNpCertificates/`](../../formalization/PvsNpCertificates/),
their description in [`docs/PROGRESS.md`](../../docs/PROGRESS.md),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md),
[`README.md`](../../README.md) and
[the statement synthesis](2026-12-23-statement-synthesis.md), and the replay
tooling in [`scripts/`](../../scripts/). `Statement.lean` was audited
[separately](2026-12-23-statement-independent-audit.md) and is not redone
here. `Composition.lean` and `NotAllInP.lean` (in progress elsewhere) are out
of scope.

## Plain-language summary

The Lean kernel has already accepted these files. This audit asked the
questions the kernel cannot: does each theorem say what the prose says, is
anything true only for a silly reason, are there hidden holes, and does the
replay tool really check what the documents imply.

Outcome:

- **All fifteen documented theorems say what their one-line descriptions say.**
  No hole, added axiom, weakened option, redefined notation or shadowed
  definition was found. Nothing here bears on P versus NP itself.
- **One documented sentence is false as written.** `docs/PROGRESS.md` says the
  determinism lemmas show that "the machine determines the function it is
  said to compute". No Lean theorem in the repository states this, and for the
  bare machine it is not true: `Complement.lean` itself exhibits one machine
  that "computes" both a function and its negation, by relabelling the output
  symbols. The correct statement (machine *plus its alphabet identifications*
  determines the function) is true; I checked it in a scratch file, but it is
  not in the repository. This does not damage the definitions of P and NP.
- **A few phrases say "one output" where the theorem says "at most one".**
- **The replay tool is sound for honest sources but has blind spots**: it does
  not detect a `sorry` in a theorem that has no `#print axioms` line, does not
  cross-check the theorems named in the documents, silently skips files not
  imported from the root, and works by text matching that a hostile source
  could spoof. None of these blind spots is exploited by the present files.

## Method and what was run

Read-only. No repository file other than this report was created or changed.

- Read every line of the five sources, the Mathlib definitions they use
  (`FinTM2`, `initList`, `haltList`, `TM2Outputs`, `TM2OutputsInTime`,
  `TM2ComputableInPolyTime`, `encodeBool`), both scripts, the unit tests, the
  CI workflow and the four documents.
- Recompiled each of the five sources with
  `./formalization/lakew env lean PvsNpCertificates/<File>.lean`. Each exited
  0, printed no warning, and its output is byte-identical to the corresponding
  `formalization/evidence/replay-<File>.txt`.
- Searched the five sources for `sorry`, `admit`, `axiom`, `native_decide`,
  `unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`,
  `ofReduceBool`, `trustCompiler`, `instance`, `attribute`, `macro`, `elab`,
  `syntax`, `notation`, `infix`, `run_cmd`, `#eval`, `initialize`, `partial`.
- Compiled scratch files (outside the repository) that `#check` every
  documented theorem, `#print` the local definitions, print axioms for
  declarations that have no `#print axioms` line in the sources, and prove the
  extra facts quoted below.
- Tested, with a throw-away two-module example, whether Lean v4.35.0's
  `#print axioms` sees a `sorry` in an *imported* `module` file. It does
  (`sorryAx` is reported through a `public import`).

I did not run `lakew build` or the replay script (not permitted for this
audit), and did not re-verify proofs line by line (the kernel's job).

## Findings per file

Elaborated statements below are copied from `#check` output.

### `ConstantMachine.lean` — statement matches prose

```
inP_empty  : InP 0        inP_univ  : InP ⊤
inNP_empty : InNP 0       inNP_univ : InNP ⊤
constComputableInPolyTime : {α αΓ : Type} → [Fintype αΓ] → (ea : α → List αΓ) → (b : Bool) →
  TM2ComputableInPolyTime ea encodeBool fun x => b
```

- `InP`, `InNP`, `encodeBits`, `encodePair` are the ones from
  `Statement.lean`; nothing is redefined or shadowed.
- `0` and `⊤` at type `Language Bool` are the empty set and the set of all
  bitstrings: the file proves both identifications by `rfl`
  (`language_zero_eq_empty`, `language_top_eq_univ`), and I re-checked them.
- The deciders are literally `fun _ => false` and `fun _ => true`; the
  verifiers are the same constants on pairs; the certificate bound is the zero
  polynomial and the witness certificate for `⊤` is `[]`. These are the
  intended reasons.
- The machine is a genuine two-stack program (pop input until empty, push
  `b`, reset state, halt) with time polynomial `X + 1`; the time bound is
  evaluated at the length of the *encoded* input, as Mathlib requires.
- "Every constant Boolean function is polynomial-time computable" is correct
  with the qualifier the docstring gives: for every finite input alphabet and
  every input encoding, with output encoding `encodeBool`.
- Not covered by an explicit axiom check: `language_zero_eq_empty` (no
  axioms) and `language_top_eq_univ` (standard three). Neither is named in the
  documents.

### `Determinism.lean` — theorems match their one-line descriptions; the stated *consequence* is not proved and is wrong as phrased

```
halting_unique : ∀ {σ : Type} (f : σ → Option σ) (a b b' : σ), f b = none → f b' = none →
  ∀ (n n' : ℕ), (flip bind f)^[n] (some a) = some b → (flip bind f)^[n'] (some a) = some b' →
  n = n' ∧ b = b'
output_unique : ∀ (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (o o' : List (tm.Γ tm.k₁))
  (h : TM2Outputs tm l (some o)) (h' : TM2Outputs tm l (some o')), h.steps = h'.steps ∧ o = o'
steps_pos : ∀ (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (o : List (tm.Γ tm.k₁))
  (h : TM2Outputs tm l (some o)), 0 < h.steps
```

- Hypotheses are satisfiable (the other files construct such runs) and the
  conclusions are not vacuous. `TM2Outputs` is Mathlib's own; a
  `TM2OutputsInTime` converts by `.toTM2Outputs` with the same `steps`.
- These say: for a fixed `FinTM2` and input, **at most one** output list and
  **at most one** halting step count; and a successful run has at least one
  step. They do not say a machine *has* an output.
- **Defect D1 (medium, documentation; low mathematical impact).** The file
  does not import `Statement.lean` and contains no theorem about `InP`,
  `InNP`, `decide`, `verify` or `TM2ComputableInPolyTime`. Its module
  docstring ("Consequently the Boolean functions `decide` and `verify`
  quantified in `InP` and `InNP` are determined by the machine") and
  `docs/PROGRESS.md` ("So the machine determines the function it is said to
  compute") assert a consequence that is (a) not formalized in the repository
  and (b) false if "the machine" means the `FinTM2`. A
  `TM2ComputableInPolyTime` witness consists of a `FinTM2` **and** two
  alphabet equivalences, and the output equivalence can be changed without
  touching the machine. `Complement.lean` does exactly that. Kernel-checked in
  scratch:

  ```lean
  theorem same_tm_two_functions :
      ∃ (A : TM2ComputableInPolyTime encodeBits encodeBool (fun _ => true))
        (B : TM2ComputableInPolyTime encodeBits encodeBool (fun _ => false)), A.tm = B.tm :=
    ⟨constComputableInPolyTime encodeBits true,
     notComputableInPolyTime (constComputableInPolyTime encodeBits true), rfl⟩
  ```

  The true statement is that the machine together with its alphabet
  identifications determines the function. Also kernel-checked in scratch
  (axioms: `propext`, `Classical.choice`, `Quot.sound`):

  ```lean
  theorem fun_unique {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
      (A : TM2ComputableInPolyTime ea encodeBool f) (B : TM2ComputableInPolyTime ea encodeBool g)
      (h : A.toTM2ComputableAux = B.toTM2ComputableAux) : f = g := by
    obtain ⟨auxA, tA, oA⟩ := A
    obtain ⟨auxB, tB, oB⟩ := B
    simp only at h
    subst h
    funext a
    have := (output_unique _ _ _ _ (oA a).toTM2Outputs (oB a).toTM2Outputs).2
    have inj : Function.Injective auxA.outputAlphabet.invFun := auxA.outputAlphabet.symm.injective
    have := List.map_injective_iff.mpr inj this
    simpa [encodeBool] using this
  ```

  Impact on the P/NP statement: none found. The existential over `decide` in
  `InP` is still tied to a machine; the only freedom is which output symbol
  is read as "yes", which is a harmless finite relabelling (and is what makes
  closure under complement a one-liner). The same imprecise sentence appears
  in the earlier `Statement.lean` audit (its item 6 and the paragraph on
  `InP`); it should be read with this correction.
- The docstring's further remark that "a non-halting or wrong-output machine
  cannot satisfy `TM2OutputsInTime`" is a prose consequence, not a theorem in
  the file. It is correct for a fixed output relabelling.

### `Complement.lean` — statement matches prose; note how it is proved

```
inP_complement : ∀ (L : Language Bool), InP L → InP (complement L)
def complement : Language Bool → Language Bool := fun L => {x | x ∉ L}
notComputableInPolyTime : … TM2ComputableInPolyTime ea encodeBool f →
  TM2ComputableInPolyTime ea encodeBool fun a => !f a
```

- `complement` is a local definition, not Mathlib's `ᶜ`. It is the real set
  complement: `complement L = (Lᶜ : Set (List Bool))` and
  `x ∈ complement L ↔ x ∉ L` both hold by `rfl` (checked). Hypothesis and
  conclusion use the `InP` of `Statement.lean`.
- The proof changes no machine. It keeps `tm`, `inputAlphabet` and `time`,
  and replaces `outputAlphabet` by `outputAlphabet.trans Equiv.boolNot`. This
  is a legitimate use of Mathlib's definition and the theorem is the right
  one, but a reader should not take it as "a machine that flips its answer was
  built". The file's own docstring says this accurately ("reuses the decider's
  machine unchanged and relabels its output alphabet"). The documents do not
  overclaim here.
- `noncomputable` on `notComputableInPolyTime` is forced by `Polynomial` and
  does not change meaning; the result is only used under `Nonempty`.

### `PSubsetNP.lean` — statement matches prose

```
inP_imp_inNP : ∀ (L : Language Bool), InP L → InNP L
pEqNP_iff_classes_eq : PEqNP ↔ ∀ (L : Language Bool), InP L ↔ InNP L
verifierOfDecider : {decide : List Bool → Bool} →
  TM2ComputableInPolyTime encodeBits encodeBool decide →
  TM2ComputableInPolyTime encodePair encodeBool fun xc => decide xc.1
```

- The verifier function is exactly `fun (x, c) => decide x`, the certificate
  polynomial is `0`, and membership uses the empty certificate. This is the
  textbook argument, not a degenerate one.
- The machine really is built: a new input stack over `Bool ⊕ Bool`, a
  scratch stack, the decider's stacks, a two-phase copy loop and the decider's
  program relabelled by `tr`. The output stack is the decider's, with its
  `outputAlphabet` reused unchanged. The time polynomial is
  `C.time + (2·X + 2)`, justified by monotonicity of ℕ-coefficient polynomials
  (`eval_mono`) since the pair is at least as long as the instance.
- Finiteness obligations of `FinTM2` are discharged from the decider's own
  instances (`kFin`, `ΛFin`, `σFin`, `Γk₀Fin`); no instance is assumed.
- The `variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)` line and the nested
  namespace `PSubsetNP` do not leak hypotheses into the three main results:
  their `#check` output above shows no extra argument.
- The helper theorems in `PvsNpCertificates.PSubsetNP` (`verifier_run`,
  `verifier_time`, `eval_mono`, …) have no `#print axioms` lines of their own.
  They are covered transitively through `verifierOfDecider`; I also printed
  three of them directly: standard three axioms only.
- `docs/PROGRESS.md`'s description of the construction (strip certificate,
  restore instance through a scratch stack, run the decider embedded) is
  accurate. "Mathlib has no composition theorem for these machines" is
  consistent with the pinned Mathlib: `TM2ComputableInPolyTime` occurs in one
  file only, which has no composition result.

### `FirstBit.lean` — statement matches prose

```
inP_firstBit : InP firstBitLanguage        inNP_firstBit : InNP firstBitLanguage
firstBit_ne_empty : firstBitLanguage ≠ 0   firstBit_ne_univ : firstBitLanguage ≠ ⊤
def firstBitLanguage : Language Bool := {x | x.head? = some true}
```

- `firstBitLanguage` is the set of bitstrings that are nonempty and start
  with `true`: `[] ∉` it and `b :: t ∈` it iff `b = true` (checked). "Whose
  first bit is 1" is a fair description; the empty string is excluded.
- The decider is `firstSymFun id`. The verifier is
  `firstSymFun fsPairClass ∘ encodePair`, which reads a certificate symbol
  (`Sum.inr _`) as `false`, so for the empty instance a certificate beginning
  with `true` is still rejected (`fsPair_eq`). The NP membership proof is
  direct, not via `inP_imp_inNP`.
- Non-triviality is witnessed by `[true]` and `[false]`.
- `mem_firstBitLanguage_iff` and `fsPair_eq` have no explicit axiom line; they
  are dependencies of checked theorems (`mem_firstBitLanguage_iff`: `propext`
  only).

## "No holes" check

In the five audited files:

- No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`,
  `@[extern]`, `opaque`, `set_option`, `ofReduceBool`/`trustCompiler`,
  `run_cmd`, `#eval`, `initialize` or `partial`.
- No `instance`, `attribute`, `macro`, `elab`, `syntax`, `notation` or other
  notation-changing command. The only attributes are `@[expose]` on the public
  sections and three `@[simp]` projection lemmas (`mkStk_inp`, `mkStk_scr`,
  `mkStk_main`) in `PSubsetNP.lean`.
- `decide` appears as a tactic once (`Complement.lean`, a closed Boolean
  goal) and otherwise as a bound variable name. It is kernel-evaluated, not
  `native_decide`.
- `noncomputable` appears on four definitions that contain a `Polynomial`;
  each is used only inside `Nonempty`. No `Classical.choice`-based definition
  of a *function being claimed computable* occurs: the functions are
  `fun _ => b`, `firstSymFun f ∘ ea`, `fun a => !f a`, `fun xc => decide xc.1`.
- All five compiles are warning-free, so no `declaration uses 'sorry'` exists
  anywhere in them, including in declarations without an axiom line.

## Tooling findings

What `python3 scripts/verify_lean_certificates.py` does: starting from
`formalization/PvsNpCertificates.lean` it follows lines of the exact form
`import PvsNpCertificates.X` or `public import PvsNpCertificates.X`; for each
file found it requires at least one line of the exact form
`#print axioms <name>`, recompiles the file with `lean`, saves the output,
fails on a non-zero exit code, and for each such name requires Lean's output
to contain an axiom line for `PvsNpCertificates.<name>` (or the name as
written if it contains a dot) listing nothing outside `propext`,
`Classical.choice`, `Quot.sound`.

A PASS therefore guarantees, for honest sources: every registered file
compiles against the current build products, and each explicitly printed
declaration, with everything it depends on (including across project modules;
tested), uses only the three standard axioms.

A PASS does **not** guarantee:

- **T1 (medium). Unprinted declarations are unchecked.** A theorem with no
  `#print axioms` line may contain `sorry`: Lean exits 0 with only a warning,
  and the tool neither rejects warnings nor searches for `sorry`. The
  documents' sentence "No `sorry` or `admit` holes ... occur" is true today
  (checked above) but is not enforced by the tool.
- **T2 (medium). No link to the documents.** Nothing checks that a theorem
  named in `docs/` or a report has an axiom line. A newly documented theorem
  could be added without one and the tool would still pass as long as the
  file has some other printed declaration.
- **T3 (low). Unregistered files are skipped silently.** A `.lean` file in
  `PvsNpCertificates/` that the root does not import is ignored (this is
  documented). The import pattern also ignores `import all …`,
  `meta import …`, `private import …`, and import lines with a trailing
  comment or space, so a module pulled in that way is built by Lake but never
  axiom-checked. Not the case for any current file.
- **T4 (low, adversarial only). Text matching can be spoofed.** The
  `#print axioms` pattern matches a line inside a block comment, and the
  checker accepts any output line of the right shape, which a `run_cmd` or
  `#eval` could print. An honest author cannot trigger this by accident.
- **T5 (low). Namespace rule is looser than described.** The synthesis says
  the tool "was changed to accept a helper namespace nested under the project
  namespace". The code accepts any undotted `namespace` name anywhere in the
  file, without checking nesting. This cannot produce a false PASS (a
  declaration printed from the wrong namespace is reported by Lean under a
  different full name and the check fails) but the description is inexact.
- **T6 (low). `--no-build` trusts existing build products.** Each file is
  recompiled against whatever `.olean` files exist for its imports. If an
  imported source changed after the last build, the replay would not notice.
  At audit time every `.olean` was newer than its source.
- It says nothing about whether statements mean what the prose says (the tool
  and the guide both state this).

Explicit axiom checks for every theorem named in the documents or the
synthesis report:

| Theorem | File | Explicit `#print axioms` | Reported axioms |
| --- | --- | --- | --- |
| `inP_empty`, `inP_univ`, `inNP_empty`, `inNP_univ` | `ConstantMachine.lean` | yes (4) | standard three |
| `halting_unique` | `Determinism.lean` | yes | `propext` |
| `output_unique`, `steps_pos` | `Determinism.lean` | yes (2) | standard three |
| `inP_complement` | `Complement.lean` | yes | standard three |
| `inP_imp_inNP`, `pEqNP_iff_classes_eq`, `verifierOfDecider` | `PSubsetNP.lean` | yes (3) | standard three |
| `inP_firstBit`, `inNP_firstBit`, `firstBit_ne_univ` | `FirstBit.lean` | yes (3) | standard three |
| `firstBit_ne_empty` | `FirstBit.lean` | yes | `propext` |
| `pNeNP_iff_not_pEqNP` | `Statement.lean` | yes | standard three |
| `card_boolean_functions`, `exists_undescribed_function` | `Counting.lean` | yes (2) | standard three |

Every documented theorem has an explicit check. Also printed but not named in
the documents: `constComputableInPolyTime`, `fsComputableInPolyTime`,
`firstBit_nontrivial`. Total 21, matching the synthesis report. All five
audited files are imported from the root.

## Overclaims and suggested replacements

1. `docs/PROGRESS.md`, Determinism bullet:

   > "a machine has at most one output and a unique halting time on each
   > input, and never halts in zero steps. So the machine determines the
   > function it is said to compute."

   The second sentence is not proved in the repository and is false for the
   bare machine (D1). Suggested:

   > "a machine has at most one output and at most one halting time on each
   > input, and a run that produces an output takes at least one step. It
   > follows, by an argument not yet in the repository, that a machine
   > together with its input and output alphabet identifications determines
   > the function it computes; the machine alone does not, since relabelling
   > the output symbols turns a decider for `L` into one for its complement
   > (this is how `Complement.lean` works)."

2. `Determinism.lean` module docstring (source comment, same issue):

   > "Consequently the Boolean functions `decide` and `verify` quantified in
   > `InP` and `InNP` are determined by the machine"

   Suggested: "… are determined by the machine together with its alphabet
   equivalences (not proved in this file)". Better: add `fun_unique` above and
   cite it.

3. `README.md`, sanity-check row:

   > "each machine has a unique output and halting time"

   Suggested: "each machine has at most one output and at most one halting
   time per input".

4. `research/reports/2026-12-23-statement-synthesis.md`, theorem table:

   > "a machine has one output and one halting time per input, never zero
   > steps"

   Suggested: "a machine has at most one output and at most one halting time
   per input; a run with an output takes at least one step".

5. Same report, Replay section:

   > "The replay tool was changed to accept a helper namespace nested under
   > the project namespace"

   Suggested: "… to accept additional undotted namespace names in a file
   (nesting is not checked; printed names are still required under the
   project namespace)". Also "446-line" should be 452 (trivial).

6. `docs/LEAN_VERIFICATION.md`:

   > "No `sorry` or `admit` holes or additional mathematical axioms occur."

   True, and now independently confirmed for the five files, but not enforced
   by the tool (T1). Suggested addition: "This was checked by search and by
   warning-free compilation; the replay tool checks only explicitly printed
   declarations."

7. Stale after this audit: `docs/PROGRESS.md` ("No independent review of ...
   the sanity-check files has been performed beyond the Lean kernel") and the
   synthesis ("The sanity-check files were not reviewed by an independent
   agent"). Replace with a link to this report and its findings.

Everything else said about these five files in the four documents is
supported: the `n + 1` step count, both languages in both classes, closure of
`InP` under complement, P ⊆ NP and its description, the equivalence with
class equality, the first-bit language and its non-triviality, the axiom lists
("each reporting only" the standard three is correct; two theorems use
fewer), the count of 21 checks, and "These are elementary facts about the
definitions. They say nothing about any hard language."

## Quality notes for future use

- `iterate_map`, `eval_mono`, `initList_eq`, `stepAux_tr`/`step_embCfg` in
  `PSubsetNP.lean` and `iter_none`/`halting_unique` in `Determinism.lean` are
  general machine lemmas that a composition theorem will need. Move them to a
  shared module instead of re-proving them.
- Generic names directly in `PvsNpCertificates`: `iter_none`,
  `halting_unique`, `output_unique`, `steps_pos`, `complement`. Short names
  inside `PSubsetNP` (`tr`, `prog`, `verifier`, `cls`, `reg`, `Γ'`, `Λ'`,
  `σ'`) are fine there but will clash if another file opens that namespace.
- `complement` duplicates set complement. Either use `Lᶜ` or add
  `complement_eq_compl` and `mem_complement` so later files need not unfold.
- `constΓ`/`fsΓ` and `constStk`/`fsStk` are identical pairs.
- The three `@[simp]` lemmas in `PSubsetNP.lean` are global; make them
  `local` or leave them as is knowingly.
- `Determinism.lean` imports all of `Mathlib.Tactic` for three short proofs.

## Overall verdict

**The five files are sound as formal statements: every documented theorem
matches its description, with no holes.** One documentation defect of medium
severity (D1: "the machine determines the function") and several minor
wording issues should be fixed. The replay tool is adequate for the present
honest sources but should be hardened (T1 to T3 first).

Verification level of this audit:

- The fifteen theorems themselves: **kernel-checked** (re-compiled here,
  output identical to recorded evidence).
- That their statements match the prose: **independently reviewed written
  argument**, supported by `#check`/`#print` output and by `rfl`-level scratch
  checks of the local definitions.
- `same_tm_two_functions` and `fun_unique` above: **kernel-checked in a
  scratch file only**; not part of the repository until someone adds them.
- Tooling findings: by reading the code and running its regular expressions
  on sample strings; the cross-module `sorryAx` behaviour was tested with a
  throw-away example.

## Recommended changes

1. Fix the sentences listed under "Overclaims" (items 1 to 4 matter most).
2. Add `fun_unique` (text above) to `Determinism.lean` or a new file that
   imports `Statement.lean`, with a `#print axioms` line, and cite it where
   the documents talk about the function being determined.
3. Harden `scripts/verify_lean_certificates.py`:
   - fail if the compile output contains `declaration uses` + `sorry` or any
     `warning:`/`error:` line;
   - fail if any `.lean` file under `PvsNpCertificates/` is not registered,
     unless it is on an explicit drafts list;
   - reject any project import line the pattern does not understand
     (`import all`, `meta import`, trailing text) instead of skipping it;
   - keep a checked-in list of documented main theorems and require an axiom
     line for each (closes T2);
   - optionally strip comments before matching `#print axioms` lines.
4. Correct the description of the namespace rule, or make the code check
   real nesting.
5. Update the "not independently reviewed" sentences to point here.

## Replay of this audit's checks

```sh
./formalization/lakew env lean PvsNpCertificates/ConstantMachine.lean
./formalization/lakew env lean PvsNpCertificates/Determinism.lean
./formalization/lakew env lean PvsNpCertificates/Complement.lean
./formalization/lakew env lean PvsNpCertificates/PSubsetNP.lean
./formalization/lakew env lean PvsNpCertificates/FirstBit.lean
```

Compare each output with `formalization/evidence/replay-<File>.txt`. To
reproduce D1, put the two Lean snippets above in a file that imports
`PvsNpCertificates.ConstantMachine`, `.Determinism`, `.Complement` and
`Mathlib.Tactic`, opens `PvsNpCertificates Turing Computability`, and compile
it with `./formalization/lakew env lean <path>`.

## Unresolved

- `fun_unique` is not in the repository.
- The tool hardening above is not done.
- A full `lakew build` and replay were not run as part of this audit.
