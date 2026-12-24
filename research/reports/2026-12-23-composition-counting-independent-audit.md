# Independent audit of `Composition.lean`, `NotAllInP.lean` and `FunctionUnique.lean`

Date: 2026-12-23. Reviewer: independent adversarial agent. Scope: the three
files named above in
[`formalization/PvsNpCertificates/`](../../formalization/PvsNpCertificates/),
their description in [`docs/PROGRESS.md`](../../docs/PROGRESS.md),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md),
[`README.md`](../../README.md),
[`docs/RESEARCH_DIRECTION.md`](../../docs/RESEARCH_DIRECTION.md) and
[the statement synthesis](2026-12-23-statement-synthesis.md), and the hardened
replay tool [`scripts/verify_lean_certificates.py`](../../scripts/verify_lean_certificates.py).
`Statement.lean` and the other sanity-check files were audited earlier
([statement audit](2026-12-23-statement-independent-audit.md),
[sanity-check audit](2026-12-23-sanity-checks-independent-audit.md)) and are
not redone. `SingleTape*.lean` files appeared in the directory while this
audit ran; they are out of scope and were not read.

## Plain-language summary

The Lean kernel has accepted these files. This audit asked what the kernel
cannot: does each theorem say what the documents say, is anything true only
for a trivial reason, are there hidden holes, and does the replay tool check
what the documents imply.

Outcome:

- **Every documented theorem in the three files says what its description
  says.** No hole, added axiom, weakened option, redefined notation or local
  variant of `InP`/`InNP` was found. Nothing here bears on whether P = NP.
- **The reduction and NP-completeness definitions are the textbook ones**
  (polynomial-time many-one reductions on bitstrings). They are not
  degenerate: the empty language and the full language are provably *not*
  NP-hard under them (checked in a scratch file), exactly as in textbooks.
- **Two things are untested rather than wrong.** (a) The only reductions
  actually exhibited in Lean are the identity and compositions of it, so no
  kernel-checked example of `PolyTimeReducible A B` with `A ≠ B` exists.
  (b) No language is proved NP-complete, so `pEqNP_iff_npComplete_inP` is a
  checked implication with an unestablished hypothesis. The documents say (b)
  but file the theorem under the heading "kernel-checked" rather than the
  repository's own category "conditional kernel-checked".
- **A few sentences are slightly loose** (listed below with replacements).
  None is false in substance.
- **The replay tool now closes the main gaps of the previous audit**, with one
  residual bypass that I demonstrated (`set_option warn.sorry false` hides a
  hole in a declaration that has no axiom line) and some ways it can fail on
  innocent text. No current source triggers either.

## Method and what was run

Read-only. No repository file other than this report was created or changed.

- Read all of the three sources, the Mathlib structures they use
  (`TM2ComputableAux`, `TM2Computable`, `TM2ComputableInTime`,
  `TM2ComputableInPolyTime`, `idComputableInPolyTime`), `Statement.lean`, the
  root import file, both scripts, the unit tests and the five documents.
- Recompiled each file with
  `./formalization/lakew env lean PvsNpCertificates/<File>.lean`. Each exited
  0 with no warning, and its output is byte-identical to
  `formalization/evidence/replay-<File>.txt`.
- Searched the three files for `sorry`, `admit`, `axiom`, `native_decide`,
  `unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`,
  `ofReduceBool`, `trustCompiler`, `instance`, `attribute`, `macro`, `elab`,
  `syntax`, `notation`, `infix`, `run_cmd`, `#eval`, `initialize`, `partial`,
  `deriving`, `local`, `scoped`.
- Compiled a scratch file outside the repository that `#check`s every
  documented declaration, `#print`s the three definitions, prints axioms for
  declarations without an axiom line, and proves the extra facts quoted below.
- Ran the tool's regular expressions on sample strings, and compiled a
  two-line example to test whether a `sorry` warning can be suppressed.

Not done: `lakew build`, the replay script itself, line-by-line proof review.

## Findings per file

Statements below are copied from `#check`/`#print` output.

### `Composition.lean`: statements match the prose

```
compComputableInPolyTime : {α β γ αΓ βΓ γΓ : Type} → {ea : α → List αΓ} → {eb : β → List βΓ} →
  {ec : γ → List γΓ} → {f : α → β} → {g : β → γ} →
  TM2ComputableInPolyTime ea eb f → TM2ComputableInPolyTime eb ec g →
  TM2ComputableInPolyTime ea ec (g ∘ f)
Composition.output_length : ∀ (M : FinTM2) (inp : List (M.Γ M.k₀)) (out : List (M.Γ M.k₁)) (n : ℕ),
  (flip bind M.step)^[n] (some (initList M inp)) = some (haltList M out) →
  out.length ≤ inp.length + Composition.pushBound M * n
def PolyTimeReducible : Language Bool → Language Bool → Prop := fun A B =>
  ∃ r, Nonempty (TM2ComputableInPolyTime encodeBits encodeBits r) ∧ ∀ x, x ∈ A ↔ r x ∈ B
def NPHard : Language Bool → Prop := fun B => ∀ A, InNP A → PolyTimeReducible A B
def NPComplete : Language Bool → Prop := fun B => InNP B ∧ NPHard B
polyTimeReducible_refl : ∀ (A : Language Bool), PolyTimeReducible A A
polyTimeReducible_trans : PolyTimeReducible A B → PolyTimeReducible B C → PolyTimeReducible A C
inP_of_reducible : PolyTimeReducible A B → InP B → InP A
pEqNP_of_npComplete_inP : NPComplete B → InP B → PEqNP
pEqNP_iff_npComplete_inP : NPComplete B → (PEqNP ↔ InP B)
```

**`compComputableInPolyTime`.**

- The type is full composition `g ∘ f` for arbitrary types and arbitrary
  encodings `ea`, `eb`, `ec`, with the middle encoding `eb` shared. There is
  no hidden argument: the `variable (M₁ M₂ : FinTM2) (t : …)` line lives in
  the inner namespace `Composition`, which is closed before this definition,
  and the printed type shows only the two machine witnesses. No `Fintype`,
  injectivity or length hypothesis is assumed. All types are in `Type`
  (universe 0); that is Mathlib's own restriction on
  `TM2ComputableInPolyTime`, not an added one. "With no extra hypotheses" is
  accurate.
- It is a definition (it constructs a witness), not a theorem. Its axiom line
  therefore covers the proofs inside it, which is what matters.
- Time bound. The step count is `n₂ + 1 + |mid| + 1 + |mid| + n₁` (run `M₁`,
  one pop per output symbol plus one exit step, the same again for the
  scratch stack, run `M₂`). The polynomial is
  `p₂ ∘ (X + c·p₁) + 2·(X + c·p₁) + 2 + p₁` with `c = pushBound M₁`. This is
  the expected shape: the intermediate string has length at most
  `N + c·p₁(N)` by `output_length`, and `p₂` is monotone because its
  coefficients are natural numbers. The bound is evaluated at the length of
  the encoded input, as Mathlib requires. Plausible and kernel-checked.
- `output_length` is correct for the stated reason and is not vacuous: it
  bounds the output stack at a clean halt by the initial content of that
  stack (at most the input, and only when the output stack is the input
  stack) plus the maximum number of pushes per step times the steps.
- `noncomputable` and the classical `pushOpt`. `pushOpt` pushes the symbol
  held in a register and uses `Classical.choice` only to name a default symbol
  for the case "register empty", which the program never reaches (the
  preceding branch tests it); if the alphabet is empty the push is omitted.
  This makes the composite machine a term that Lean cannot execute, but a
  `FinTM2` is a mathematical object and the model allows any function on
  finite state sets inside a statement. Every use is under `Nonempty`. The
  meaning of `InP`, `PolyTimeReducible` and the theorems is unaffected. The
  functions being claimed computable are `g ∘ f`, `s ∘ r`, `decide ∘ r` and
  `id`; none is defined by choice.
- The composite's finiteness obligations come from the two machines' own
  instances; the extra register `Option (M₂.Γ M₂.k₀)` is finite because the
  input alphabet of `M₂` is.

**`PolyTimeReducible`, `NPHard`, `NPComplete`.**

- These are Karp (many-one) reductions computed in polynomial time, between
  languages of bitstrings, with the identity encoding on both input and
  output. `InNP` and `InP` are the ones from `Statement.lean`. `NPHard`
  quantifies over all languages in `InNP`; `NPComplete` is "in NP and
  NP-hard". Textbook.
- Output convention. A reduction machine must halt with `r x` on the output
  stack (first symbol on top), every other stack empty and the internal state
  reset, and the output stack's alphabet must be in bijection with `Bool`. I
  found no structural obstruction: work stacks may use any alphabet, a string
  can be built reversed on a work stack and moved, and stacks can be emptied.
  Mathlib's identity machine satisfies the convention, and
  `compComputableInPolyTime` preserves it.
- Degenerate targets behave as in textbooks. Kernel-checked in scratch
  (standard three axioms):

  ```lean
  theorem red_empty {A : Language Bool} (h : PolyTimeReducible A 0) : A = 0
  theorem red_univ  {A : Language Bool} (h : PolyTimeReducible A ⊤) : A = ⊤
  theorem not_npHard_empty : ¬ NPHard 0   -- via inNP_firstBit, firstBit_ne_empty
  theorem not_npHard_univ  : ¬ NPHard ⊤   -- via inNP_firstBit, firstBit_ne_univ
  ```

  So `NPHard` is not true of everything, and the empty and full languages are
  never NP-complete, the standard caveat for many-one reductions.
- **Observation C1 (low-medium, coverage gap, not an error).** The only
  machines of type `TM2ComputableInPolyTime encodeBits encodeBits r` built
  anywhere in the repository are the identity and compositions of it.
  Consequently every kernel-checked instance of `PolyTimeReducible A B` has
  `A = B`. The definition has had no positive sanity check comparable to
  `inP_firstBit` for `InP`. The textbook fact "every language in P reduces to
  every language other than ∅ and Σ*" is not available, nor is any
  constant-output or one-symbol-rewriting reduction. I believe such machines
  exist (argument above), but that is a written judgement.
- **Observation C2 (low-medium, verification level).** Is `NPComplete`
  satisfiable? Not in Lean. In principle yes, by the Cook–Levin theorem or a
  bounded-halting language, given that the model simulates and is simulated
  by ordinary Turing machines with polynomial overhead; none of this is
  formalized. `pEqNP_of_npComplete_inP` and `pEqNP_iff_npComplete_inP` are
  therefore implications whose hypothesis is established for no object. They
  are not vacuous in any further hidden way: the proofs are the textbook
  two-liners, the forward direction uses only `InNP B`, the backward one only
  `NPHard B`. By the repository's own taxonomy in `LEAN_VERIFICATION.md` they
  are level 2, "conditional kernel-checked", but `PROGRESS.md` lists them
  under a section whose status line is "kernel-checked". The surrounding text
  does state the limitation in bold.
- Not present and not claimed: closure of `InNP` under reductions. NP-hardness
  is upward closed by `polyTimeReducible_trans` (checked in scratch).

### `NotAllInP.lean`: statements match the prose

```
countable_inP  : {L | InP L}.Countable
countable_inNP : {L | InNP L}.Countable
exists_not_inP  : ∃ L, ¬InP L
exists_not_inNP : ∃ L, ¬InNP L
exists_not_tm2Decidable : ∃ L, ¬∃ decide, (∀ x, x ∈ L ↔ decide x = true) ∧
  Nonempty (TM2Computable encodeBits encodeBool decide)
NotAllInP.exists_code : ∀ {I α : Type} [Finite I] (ea : α → List I) (f : α → Bool)
  (C : TM2Computable ea encodeBool f), ∃ c : Code I, ∀ x, c.Accepts (ea x) ↔ f x = true
```

- The counted sets are `{L : Language Bool | InP L}` and
  `{L : Language Bool | InNP L}` with `InP`/`InNP` from `Statement.lean`. The
  file imports `Statement` and defines no `InP`, `InNP`, `PEqNP` or encoding
  of its own. `Set.Countable` is Mathlib's.
- `exists_not_tm2Decidable` is as documented: the body is the definition of
  `InP` with `TM2ComputableInPolyTime` replaced by `TM2Computable` (no time
  bound). It is the strongest of the three existence statements;
  `exists_not_inP` could be derived from it.
- The mirrored inductive `NStmt` does not appear in any documented statement.
  `Code` is defined with Mathlib's real `TM2.Stmt (NΓ k a) (Fin n) (Fin m)`;
  `NStmt` is used only to prove that this type is countable, through
  `NStmt.toStmt_surjective` (no axioms). A mismatch between `NStmt` and
  `TM2.Stmt` could only have made that proof fail, not make a statement
  wrong. The final theorems mention neither `Code` nor `NStmt`.
- `deriving Countable` is Mathlib's derive handler. It generates an ordinary
  declaration, `NotAllInP.instCountableNStmt : ∀ {k a n m}, Countable (NStmt k a n m)`,
  which `#print` shows as a theorem and `#print axioms` reports with the
  standard three axioms. It is kernel-checked like any other term; the
  handler is not trusted.
- The reason the theorems hold is the intended one: an injective encoding of
  the finitely many symbols that can occur, a step-for-step simulation
  (`run_sim`), determinism (`halting_unique`) for the converse direction, and
  Cantor's theorem. `decOf` uses classical choice for a partial inverse; it
  only appears inside the existence proof.
- "Some language is in neither [class]" is true but is not one theorem. It
  follows from `exists_not_inNP` and `inP_imp_inNP` (`PSubsetNP.lean`, which
  this file does not import). Checked in scratch:
  `∃ L : Language Bool, ¬ InP L ∧ ¬ InNP L`, standard three axioms.
- `exists_code` covers machines that compute a total Boolean function on a
  finite input alphabet, and the code "simulates" in the sense that it
  reaches its accepting configuration exactly on the inputs where the
  function is `true`. `PROGRESS.md` says "every machine … is simulated",
  which is looser than this.

### `FunctionUnique.lean`: statements match the prose

```
fun_unique : ∀ {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
  (A : TM2ComputableInPolyTime ea encodeBool f) (B : TM2ComputableInPolyTime ea encodeBool g),
  A.toTM2ComputableAux = B.toTM2ComputableAux → f = g
same_tm_two_functions : ∃ (A : TM2ComputableInPolyTime encodeBits encodeBool fun _ => true)
  (B : TM2ComputableInPolyTime encodeBits encodeBool fun _ => false), A.tm = B.tm
```

- `toTM2ComputableAux` is exactly the machine plus its input and output
  alphabet equivalences, so `fun_unique` is "a machine together with its
  alphabet identifications computes at most one Boolean function", for a
  fixed input encoding. Matches.
- `same_tm_two_functions` asserts that the two witnesses have the same `tm`.
  It does not itself assert that the output labellings differ; that follows
  from `fun_unique`. The prose "under different output labellings" is a
  correct description of the proof and a valid consequence.
- Both are the texts proposed by the previous audit, unchanged.

## "No holes" check

In the three files:

- No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`,
  `@[extern]`, `opaque`, `set_option`, `ofReduceBool`, `trustCompiler`,
  `run_cmd`, `#eval`, `initialize` or `partial`.
- No `instance` command, `attribute` command, `macro`, `elab`, `syntax`,
  `notation` or other notation-changing command. Attributes used: `@[expose]`
  on two public sections and three global `@[simp]` projection lemmas in
  `Composition.lean` (`mkStk_scr`, `mkStk_one`, `mkStk_two`). The only
  instance created is the derived `instCountableNStmt` discussed above.
- `noncomputable` on `pushOpt`, `prog`, `compTM`, `compComputableInPolyTime`
  and `decOf`; `open Classical in` twice. Discussed above; harmless.
- `decide` occurs only as a bound variable name.
- All three compile without warnings, so no `declaration uses 'sorry'` exists
  in any declaration, printed or not, and no `set_option` is present that
  could have suppressed one.

## Explicit axiom checks for documented declarations

| Declaration | File | Explicit `#print axioms` | In `replay-*.txt` | Axioms |
| --- | --- | --- | --- | --- |
| `compComputableInPolyTime` | `Composition.lean` | yes | yes | standard three |
| `output_length` (as `Composition.output_length`) | `Composition.lean` | yes | yes | standard three |
| `polyTimeReducible_refl`, `polyTimeReducible_trans` | `Composition.lean` | yes (2) | yes | standard three |
| `inP_of_reducible` | `Composition.lean` | yes | yes | standard three |
| `pEqNP_of_npComplete_inP`, `pEqNP_iff_npComplete_inP` | `Composition.lean` | yes (2) | yes | standard three |
| `countable_inP`, `countable_inNP` | `NotAllInP.lean` | yes (2) | yes | standard three |
| `exists_not_inP`, `exists_not_inNP`, `exists_not_tm2Decidable` | `NotAllInP.lean` | yes (3) | yes | standard three |
| `fun_unique`, `same_tm_two_functions` | `FunctionUnique.lean` | yes (2) | yes | standard three |

Every documented declaration has an explicit line. Also printed but not named
in the documents: `Composition.comp_run`, `NotAllInP.exists_code`.
`PolyTimeReducible`, `NPHard` and `NPComplete` are definitions with no proof
content. Printed in scratch, all standard three or fewer: `comp_time`,
`comp_steps_le`, `pushOpt`, `compTM`, `countable_stmt`, `countable_code`,
`inP_subset_range`, `inNP_subset_range`, `instCountableNStmt`,
`NStmt.toStmt_surjective` (none). The count "37 explicit axiom checks" in the
synthesis agrees with the `#print axioms` lines in the ten files that the
root imported when this audit started (1+8+5+2+3+6+2+6+3+1).

## Tooling findings

Status of the previous audit's items in the current
`scripts/verify_lean_certificates.py`:

| Item | Status | Detail |
| --- | --- | --- |
| T1, holes in unprinted declarations | **Addressed for default options; one bypass remains** | The tool now fails if the compile output matches `\bwarning\b` or `\bsorry\b`. But the warning is controlled by a Lean option. Tested with the pinned Lean: a file containing `set_option warn.sorry false`, `theorem bad : 1 = 2 := by sorry` and a printed good theorem compiles with exit 0 and prints only the good theorem's axiom line. The tool does not inspect the source for `sorry` or `set_option`. No current source contains `set_option`. |
| T2, no link from documents to axiom lines | Not addressed; disclosed in `LEAN_VERIFICATION.md` | |
| T3, unregistered files and odd import forms | **Addressed** | Unregistered `.lean` files under `PvsNpCertificates/` raise an error; any line containing `import` followed by `PvsNpCertificates` that is not an exact plain or `public` import raises an error. |
| T4, text matching can be spoofed | Not addressed (adversarial only) | `#print axioms` lines inside comments still count as declarations to check, and any output of the right shape is accepted. |
| T5, namespace rule looser than described | Addressed in prose | The synthesis now says nesting is not checked. Code unchanged. |
| T6, `--no-build` trusts existing build products | Not addressed | The default run builds first. The synthesis records its figures from a `--no-build` run after a build. |

New issues introduced by the hardening. All are loud failures, none can
produce a false PASS:

- **N1 (low). Prose can trip the import check.** The catch-all pattern matches
  any line with the word `import` before `PvsNpCertificates`, including
  comments and docstrings. A comment such as "these lemmas import ideas from
  PvsNpCertificates.PSubsetNP", a commented-out import, an import with a
  trailing comment, trailing space or double space all abort the run with
  "Unrecognized project import". Separately, an import line inside a block
  comment that happens to be well-formed is still followed, and the run
  crashes with a file-not-found error if the module does not exist.
- **N2 (low). The warning check matches identifiers.** `\bwarning\b` and
  `\bsorry\b` match a name component after a dot or quote, so an axiom line
  for a declaration named `Foo.warning` or `Bar.sorry` fails the run. They do
  not match `no_warning_lemma` or `sorry_free`. Every linter warning
  (unused variable, deprecation) is now fatal; that is a policy choice and
  should be stated.
- **N3 (low, operational). Drafts break the replay for everyone.** Any
  unregistered `.lean` file in the directory aborts the whole run before
  anything is compiled, and the message gives base names only. With several
  agents adding files concurrently (observed during this audit), the replay
  will fail until each new file is registered or moved. A drafts directory
  outside `PvsNpCertificates/` or an explicit allow-list would avoid this.
- **N4 (low). Evidence files are written before the verdict.** A failing run
  overwrites `replay-<File>.txt` with the failing output. The documents
  already say not to treat a saved log as a certificate.

## Overclaims and suggested replacements

None of these is false in substance. In order of importance:

1. `docs/PROGRESS.md`, heading of the section containing `Composition.lean`:

   > "Status: **kernel-checked.**"

   `pEqNP_of_npComplete_inP` and `pEqNP_iff_npComplete_inP` are level 2 in the
   repository's own taxonomy. Suggested addition to the Composition bullet:

   > "`pEqNP_of_npComplete_inP` and `pEqNP_iff_npComplete_inP` are
   > **conditional kernel-checked**: their hypothesis `NPComplete B` is
   > established for no language. The only reductions exhibited so far are the
   > identity and its compositions, so `PolyTimeReducible A B` has no checked
   > instance with `A ≠ B`. The empty and full languages are not NP-hard under
   > this definition, as with textbook many-one reductions."

2. `docs/PROGRESS.md`, NotAllInP bullet:

   > "The proof shows every machine, including one with infinite work-stack
   > alphabets, is simulated by a machine drawn from a countable family of
   > codes"

   Suggested:

   > "The proof shows that every machine computing a Boolean function,
   > including one with infinite work-stack alphabets, has a counterpart in a
   > countable family of codes that accepts exactly the inputs on which the
   > function is true"

3. `docs/PROGRESS.md`, `README.md` and the synthesis:

   > "so some language is in neither"

   True, but no single theorem states it; it combines `exists_not_inNP` with
   `inP_imp_inNP` from another file. Either add
   `theorem exists_not_inP_not_inNP : ∃ L : Language Bool, ¬ InP L ∧ ¬ InNP L`
   with an axiom line, or write "so some language is not in NP, hence (by
   `inP_imp_inNP`) not in P either".

4. `docs/LEAN_VERIFICATION.md`:

   > "The replay tool checks only declarations with a `#print axioms` line,
   > fails on any compiler warning, and fails if a source under
   > `PvsNpCertificates/` is not registered from the root import file."

   Suggested:

   > "… fails on any compiler warning that Lean prints (a source could
   > suppress the `sorry` warning with `set_option`; no source does, and the
   > tool does not yet check for this), and fails if …"

5. `docs/PROGRESS.md`, Composition bullet:

   > "`compComputableInPolyTime`, sequential composition of polynomial-time
   > machines with no extra hypotheses."

   Accurate. Optional precision: "a construction (definition), for arbitrary
   encodings sharing the middle one; the composite machine is specified with
   classical choice and is not executable code, which does not affect the
   existence claims".

6. `research/reports/2026-12-23-statement-synthesis.md`:

   > "The replay now passes 37 explicit axiom checks."

   Correct for the ten files then registered; I confirmed the count by
   reading, not by running the replay. Add the date and file list, since the
   number changes with each new file.

7. Stale after this audit: `docs/PROGRESS.md` ("`Composition.lean`,
   `NotAllInP.lean`, `FunctionUnique.lean`, the definitions of reducibility
   and NP-completeness … have had no independent review beyond the Lean
   kernel") and the synthesis ("… have no independent review"). Replace with a
   link to this report. The two starter checks (`Counting.lean` and the
   Python formula-size check) remain unreviewed.

Supported as written: the `FunctionUnique.lean` bullet; the description of
`output_length`; "reducibility is reflexive and transitive"; "for an
NP-complete `B`, `PEqNP ↔ InP B`"; "**No language is proved NP-complete** …
`NPComplete` is not yet known to be satisfiable in this development"; the
`exists_not_tm2Decidable` sentence; "The language is not explicit, and the
result says nothing about a language in NP that is not in P"; the README rows;
`RESEARCH_DIRECTION.md` ("until some language is proved NP-complete,
`pEqNP_iff_npComplete_inP` has no instance"); the axiom lists.

## Overall verdict

**The three files are sound as formal statements and match their
descriptions. No defect was found in any theorem or definition.** The
definitions of reduction and NP-completeness are the standard ones, but they
are untested by any non-identity example, and the NP-completeness theorems are
conditional on a hypothesis nobody has established.

Verification levels:

- The fourteen documented declarations: **kernel-checked** (recompiled here,
  output identical to recorded evidence).
- `pEqNP_of_npComplete_inP`, `pEqNP_iff_npComplete_inP` as statements about
  P versus NP: **conditional kernel-checked**.
- That `PolyTimeReducible`, `NPHard`, `NPComplete` are the textbook notions
  and that `NPComplete` is satisfiable in principle: **independently reviewed
  written argument; not formalized.** It inherits the unformalized
  equivalence of the multi-stack model with textbook machines.
- `red_empty`, `red_univ`, `not_npHard_empty`, `not_npHard_univ` and the
  "in neither class" statement: **kernel-checked in a scratch file only**; not
  in the repository.
- Tooling findings: by reading the code, running its patterns on sample
  strings, and one compiled test of `set_option warn.sorry false`.

Defects by severity:

| Id | Severity | Kind | Summary |
| --- | --- | --- | --- |
| C2 | low-medium | documentation | NP-completeness theorems labelled "kernel-checked" rather than "conditional kernel-checked" |
| C1 | low-medium | coverage | no checked non-identity reduction; `PolyTimeReducible` lacks a positive sanity check |
| T1′ | low-medium | tooling | `set_option warn.sorry false` hides a hole in an unprinted declaration |
| O2, O3 | low | documentation | "every machine is simulated"; "in neither" not a single theorem |
| N1–N4 | low | tooling | false failures on prose or identifiers; drafts block replay; evidence overwritten on failure |
| T2, T4, T6 | low | tooling | carried over from the previous audit, unaddressed |

## Recommended changes

1. Apply replacements 1 to 4 and 7 above.
2. Add to the repository, with axiom lines: `red_empty`, `red_univ`,
   `not_npHard_empty`, `not_npHard_univ` (a file importing `Composition` and
   `FirstBit`), and `exists_not_inP_not_inNP`.
3. Close C1 with one real reduction: a polynomial-time machine for a constant
   output `fun _ => w`, or better "run a decider, then write one of two fixed
   strings", giving `InP A → B ≠ 0 → B ≠ ⊤ → PolyTimeReducible A B`. This
   tests the output convention of reductions and yields the textbook
   corollary that under `PEqNP` every non-trivial language in P is
   NP-complete.
4. Harden the tool further:
   - reject `set_option`, `sorry` and `admit` tokens in registered sources
     (outside comments), or replace text matching by a Lean-side check that
     collects axioms for every declaration of each module;
   - strip comments before matching import and `#print axioms` lines;
   - anchor the warning check to Lean's message format (`: warning:` and
     `declaration uses`) instead of bare words;
   - keep drafts outside `PvsNpCertificates/` or on an explicit allow-list;
   - keep a checked-in list of documented theorems and require an axiom line
     for each (T2).
5. Longer term, unchanged from the direction document: a proof that some
   language satisfies `NPComplete`, without which `pEqNP_iff_npComplete_inP`
   has no instance.

## Replay of this audit's checks

```sh
./formalization/lakew env lean PvsNpCertificates/Composition.lean
./formalization/lakew env lean PvsNpCertificates/NotAllInP.lean
./formalization/lakew env lean PvsNpCertificates/FunctionUnique.lean
```

Compare each output with `formalization/evidence/replay-<File>.txt`. The
scratch facts can be reproduced in a file that imports
`PvsNpCertificates.Composition`, `.NotAllInP`, `.FirstBit` and
`Mathlib.Tactic` and opens `PvsNpCertificates`:

```lean
theorem red_empty {A : Language Bool} (h : PolyTimeReducible A 0) : A = 0 := by
  obtain ⟨r, _, hr⟩ := h
  ext x
  exact ⟨fun hx => (hr x).mp hx, fun hx => False.elim hx⟩
theorem red_univ {A : Language Bool} (h : PolyTimeReducible A ⊤) : A = ⊤ := by
  obtain ⟨r, _, hr⟩ := h
  ext x
  exact ⟨fun _ => trivial, fun _ => (hr x).mpr trivial⟩
theorem not_npHard_empty : ¬ NPHard 0 :=
  fun h => firstBit_ne_empty (red_empty (h _ inNP_firstBit))
theorem not_npHard_univ : ¬ NPHard ⊤ :=
  fun h => firstBit_ne_univ (red_univ (h _ inNP_firstBit))
theorem neither : ∃ L : Language Bool, ¬ InP L ∧ ¬ InNP L := by
  obtain ⟨L, hL⟩ := exists_not_inNP
  exact ⟨L, fun h => hL (inP_imp_inNP L h), hL⟩
```

This snippet was compiled as shown (exit 0, standard three axioms). The
suppression test is a three-line file: `set_option warn.sorry false`,
`theorem bad : 1 = 2 := by sorry`, `theorem good : 1 = 1 := rfl` followed by
`#print axioms good`.

## Unresolved

- No language is proved NP-complete; no non-identity reduction is exhibited.
- The scratch lemmas above are not in the repository.
- The tool changes in recommendation 4 are not done.
- A full `lakew build` and the replay script were not run in this audit.
- `Counting.lean`, the Python formula-size check and any `SingleTape*.lean`
  file remain without independent review.
