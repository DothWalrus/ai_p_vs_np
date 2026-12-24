# Independent audit of `Universal.lean` (existence of an NP-complete language)

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:
[`Universal.lean`](../../formalization/PvsNpCertificates/Universal.lean) and its
descriptions in [`docs/PROGRESS.md`](../../docs/PROGRESS.md) (section "An
NP-complete language exists"),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md),
[`README.md`](../../README.md),
[`docs/RESEARCH_DIRECTION.md`](../../docs/RESEARCH_DIRECTION.md) and the
[synthesis report](2026-12-24-np-complete-synthesis.md). The definitions of
`InP`, `InNP`, `PolyTimeReducible`, `NPHard`, `NPComplete` and the single-tape
equivalence were audited earlier and were not re-audited.

## Plain-language summary

The repository claims a Lean proof that some language is NP-complete for its
own definitions of P, NP and polynomial-time reduction, and therefore that
"P = NP" is the same as "this one language is in P". The Lean kernel accepted
the file. This audit checked what the kernel cannot: that the theorems say
what the documents say, that the result is not true for a cheap reason, that
no machine in the proof is allowed to "know the answer", and that the prose
does not claim more than is proved.

Outcome:

- **The two theorems are what the documents say, and I found no flaw in
  them.** Every name resolves to the audited definitions. There are no hidden
  hypotheses, shadowed names, holes, extra axioms or custom syntax.
- **The result is not cheap.** The witness language is neither empty nor
  full (proved two ways). The reduction is a fixed string transformation
  whose definition mentions no language and no membership test. Its
  polynomial-time computability is proved for *all* values of its finitely
  many parameters, so nothing undecidable can hide in the choice of
  parameters. Some language provably does not reduce to the witness.
- **The interpreter behaves as described** on some twenty small hand-built instances
  evaluated in the kernel (accept, reject, clock too small, budget too small,
  write, move left, move right, certificates).
- **No Lean defect affects the theorems.** Two low-severity points about how
  the result is packaged: the second theorem hides its witness behind an
  existential, and nothing in the file states what membership in `U` means on
  well-formed instances (the documents describe it; I proved it in a scratch
  file).
- **Six documentation sentences are stronger or looser than what is proved**,
  and three are stale now that this review exists. Replacements are in
  section 6. The most important: the sentence "there is a language `B` such
  that P = NP holds exactly when `B` is in P" is, read alone, true for a
  trivial reason; the content is that `B` is NP-complete and is the explicit
  language `U`.

Nothing here bears on whether P equals NP.

## Verification level

| Item | Level |
| --- | --- |
| `exists_npComplete`, `exists_npComplete_pEqNP_iff`, `Universal.inNP_U`, `Universal.npHard_U`, `Universal.simF_correct`, `Universal.simComputable`, `Universal.padPoly`, `Universal.transducerComputable`, `Universal.mulNComputable`, `Universal.macroStep_size`, `Universal.ld_size` | kernel-checked (file recompiled for this audit, exit 0, no warnings, output identical to [`replay-Universal.txt`](../../formalization/evidence/replay-Universal.txt)) |
| `Universal.npComplete_U`, `Universal.redFun_computable`, `Universal.verifyU_red` | kernel-checked, but with **no `#print axioms` line in the source**; I printed their axioms in a scratch file (`propext`, `Classical.choice`, `Quot.sound`) |
| "Statements are the documented ones; no shadowing or hidden hypothesis" | checked by elaboration and an environment scan in a scratch file (output quoted below) |
| Scratch lemmas in the appendix (`U_ne_empty`, `U_ne_univ`, `mem_U`, `nil_not_mem_U`, `U_wellformed`, `pEqNP_iff_inP_U`, `exists_not_reducible_U`, `weak_exists`, interpreter tests) | compiled against the pinned project in a scratch directory; **not** in the repository, not registered, not replay evidence |
| "`InP`/`InNP`/reductions are the textbook notions" | earlier reviewed written arguments, not re-examined here |
| Judgements on the documentation | written review |

I did not read tactic bodies line by line, did not run `lakew build`, the
replay script or the bootstrap, and edited no existing file.

## 1. Exact statements

Printed with `pp.fullNames` (and `pp.explicit` for the four main ones):

```text
PvsNpCertificates.exists_npComplete : ∃ B, PvsNpCertificates.NPComplete B
PvsNpCertificates.exists_npComplete_pEqNP_iff : ∃ B,
  PvsNpCertificates.NPComplete B ∧ (PvsNpCertificates.PEqNP ↔ PvsNpCertificates.InP B)
PvsNpCertificates.Universal.inNP_U : PvsNpCertificates.InNP PvsNpCertificates.Universal.U
PvsNpCertificates.Universal.npHard_U : PvsNpCertificates.NPHard PvsNpCertificates.Universal.U
PvsNpCertificates.Universal.npComplete_U : PvsNpCertificates.NPComplete PvsNpCertificates.Universal.U
PvsNpCertificates.Universal.U : Language Bool
  := {w | ∃ c, c.length ≤ w.length ∧ PvsNpCertificates.Universal.verifyU (w, c) = true}
PvsNpCertificates.Universal.verifyU : List Bool × List Bool → Bool
  := fun wc => simF (trRun preδ preFin W.mark (PvsNpCertificates.encodePair wc))
PvsNpCertificates.Universal.simComputable :
  Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool simF)
PvsNpCertificates.Universal.padPoly : ∀ (A : Type) [Fintype A] (P : Polynomial ℕ),
  Nonempty (Turing.TM2ComputableInPolyTime id id fun x =>
    List.replicate (Polynomial.eval x.length P) none ++ List.map some x)
PvsNpCertificates.Universal.transducerComputable : {α A B S : Type} → [Fintype A] → [Fintype S] →
  (ea : α → List A) → (δ : S → A → S × List B) → (fin : S → List B) → (s₀ : S) →
  Turing.TM2ComputableInPolyTime ea id fun a => trRun δ fin s₀ (ea a)
PvsNpCertificates.Universal.redFun_computable : ∀ (tbl : List W) (c₀ c₁ : ℕ) (p q : Polynomial ℕ),
  Nonempty (Turing.TM2ComputableInPolyTime PvsNpCertificates.encodeBits
    PvsNpCertificates.encodeBits (redFun tbl c₀ c₁ p q))
```

`simF_correct` is quoted in section 4.

- The four main theorems take **no arguments at all**, explicit, implicit or
  instance. The `variable` lines of the file (`δ fin s₀ c`, `{A}`,
  `s o i r`, `clk … o`) sit in sections closed before Part 7 and leak nothing.
- `NPComplete`, `NPHard`, `PolyTimeReducible` print as the definitions of
  `Composition.lean`; `InNP`, `InP`, `PEqNP`, `encodeBits`, `encodePair` as
  those of `Statement.lean`.
- Environment scan for any constant whose last name component is
  `NPComplete`, `NPHard`, `InNP`, `InP`, `PEqNP`, `PNeNP`,
  `PolyTimeReducible`, `encodeBits`, `encodePair`, `encodeBool`,
  `TM2ComputableInPolyTime`, `TM2OutputsInTime`, `FinTM2` or `Language`:
  exactly one of each, in `PvsNpCertificates`, `Turing`, `Computability` or
  the root. Nothing named `Universal.InNP` or similar exists.

## 2. Is the theorem suspiciously easy?

I looked for a degenerate way to satisfy `NPComplete`. I found none.

**The witness is non-trivial.** `ReductionSanity.lean` proves that the empty
and the full language are not NP-hard, so `npHard_U` forces `U ≠ 0` and
`U ≠ ⊤`; both follow in one line each (appendix). Independently of
`npHard_U`, kernel evaluation gives a concrete member and a concrete
non-member:

```lean
theorem mem_U : encW (header 1 0 [.kY, .esep, .rsep]) ∈ U        -- axioms: propext only
theorem nil_not_mem_U : ([] : List Bool) ∉ U                      -- axioms: propext only
```

So the hardness theorem and the sanity lemmas are consistent on this point.

**The reduction does not smuggle in the answer.** Its definition is

```lean
def redFun (tbl : List W) (c₀ c₁ : ℕ) (p q : Polynomial ℕ) (x : List Bool) : List Bool :=
  trRun (redδ tbl c₀ c₁) (redPend tbl) none
    ((fun y => List.replicate (q.eval y.length) none ++ y.map some)
      ((fun x => List.replicate (p.eval x.length) none ++ x.map some) x))
```

A transitive scan of the constants it uses inside the project gives only
`trRun`, `redδ`, `redPend`, `encW`, `codeW`, `wIdx`, `encCell`, `marks`, `W`
and auxiliary matchers. It mentions no `Language`, no `decide` on membership,
no `InNP`, no machine and no choice principle on anything depending on `x`.
(`#print axioms redFun` lists `Classical.choice` only because Mathlib's
`Polynomial.eval` is noncomputable.) It depends on the language `A` only
through five constants: a table, two cell codes and two polynomials.

More to the point, `redFun_computable` is proved for **every** `tbl`, `c₀`,
`c₁`, `p`, `q`. So even though `npHard_U` obtains the verifier of `A`
nonconstructively from the hypothesis `InNP A` (as every NP-hardness proof
must), no choice of those constants could make the reduction more powerful
than a polynomial-time machine.

**The correctness argument is the standard one.** `npHard_U` uses
`inNP_iff_singleTapeInNP` in the forward direction only, to get a single-tape
verifier `M` with time polynomial `q` and certificate bound `p`. It then
applies `verifyU_red` (decoder plus `simF_correct`) with budget
`p(|x|) + |x|` and clock `q(p(|x|) + 2|x|) + 1`. Forward: an accepted
certificate `c` with `|c| ≤ p(|x|)` fits the budget; the run takes
`n ≤ q(|x| + |c|) < clock` steps by monotonicity of `q`; and
`|c| ≤ |redFun x|` by `redFun_length`. Backward: the budget gives
`|c| ≤ p(|x|)`, and `halting_unique` identifies the simulated halting
configuration with the one promised by `SingleTapePolyTime`, so
`verify (x, c) = true`. I checked the arithmetic by hand; it is right.

**Consistency with counting.** `countable_inNP` and `exists_not_inNP` are not
in tension with one language being NP-hard. Combining `exists_not_inNP` with
`inNP_of_reducible` and `inNP_U` gives (appendix)

```lean
theorem exists_not_reducible_U : ∃ L : Language Bool, ¬ PolyTimeReducible L U
```

so reductions to `U` are not available for arbitrary languages.

## 3. Holes and tricks

Text search of the source for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `ofReduceBool`,
`trustCompiler`, `macro`, `elab`, `syntax`, `notation`, `infix`, `run_cmd`,
`#eval`, `partial`, `decreasing_by`, `termination_by`, `irreducible`,
`unseal`, `csimp`: **no occurrence.** An environment scan of the
`PvsNpCertificates.Universal` namespace finds no axiom and no opaque
constant; the only unsafe constants are the compiler's automatic
`_unsafe_rec` companions of structurally recursive functions.

Complete inventory of the items asked for:

| Item | Where | Assessment |
| --- | --- | --- |
| `instance : Fintype` for `W`, `TrK`, `TrL`, `MulNStk`, `MulNLbl`, `SimK`, `SimL` | lines 98, 411, 419, 781, 789, 1336, 1345 | explicit enumerations of constructors; plus derived `DecidableEq`. Harmless |
| `@[simp]` on eight `simStk_upd_*` lemmas | lines 1530–1558 | true rewrite lemmas about `simStk`; exported globally, harmless (cosmetic: could be `local`) |
| `open Classical in` | line 229, for `entOf` only | see below |
| `classical` tactic | `exists_code3`, `exists_code1` | decidable equality on a finite type, to build injective numberings |
| `noncomputable def trProg`, `trTM`, `trC`, `transducerComputable` | Part 3 | see below |
| `noncomputable def mulNMachine` | Part 4 | program `mulNProg` is an ordinary computable `def`; only the `Fintype` packaging is noncomputable |
| `noncomputable def simPoly` | Part 5 | a polynomial |
| `def simTM` | Part 5 | **computable**; the universal simulator is a fully explicit term |

**Why noncomputability cannot smuggle power here.** A `FinTM2` has finitely
many stacks, labels and internal states, and its statements are terms of
Mathlib's inductive type `TM2.Stmt`, whose branch, load, push and pop
functions have domain `σ` or `σ × Option (Γ k)`. They see the finite internal
state and at most one stack symbol, never a whole stack. Any function on a
finite type is a finite table, whether or not Lean can compute it. I read all
three programs:

- `simProg` (16 labels, state `Option W × Bool × Bool × Bool`): every branch
  is `decide (v.1 = some <letter>)` or `isNone`.
- `mulNProg` (7 labels, state `Option (Option A)`): every branch is
  `mulNIsMark` or `isNone`.
- `trProg` (3 labels, state `S × Option A × Fin (c+1) × Option (…)`): the
  branch `decide (i < (trEm δ fin s o).length)` consults the transducer's own
  finite transition function `δ : S → A → S × List B`. `trC` is the maximum
  emission length over the finite set `S × Option A`.

`transducerComputable` accepts an arbitrary `δ`, but `δ` is a function on a
finite type and so is a legitimate finite-state transducer. The two
transducers used in the main proof (`preδ`, `redδ`) are explicit pattern
matches.

`entOf` uses classical choice to pick, for row `i` and column `j`, a state
and symbol with those numbers. The result is one finite string constant
determined by `(M, accept, code, sc)`; it is an input to `redFun`, not a
machine, and (as noted) `redFun_computable` holds for every table.

## 4. Architecture versus prose

The module docstring is accurate against the statements. Specific checks:

- **Witness.** `U` and `verifyU` are as documented. The decoder `preδ` is a
  ten-state transducer reading letters in the unary code `true^i false`; each
  certificate bit becomes a cell with one or two marks.
- **"One explicit eight-stack machine … cubic time."** `SimK` has eight
  constructors (seven work stacks and the output). `simTime N` has leading
  term `10 N³`, where `N` is the length of the decoded `W`-string. Note that
  the NP verifier of `U` is the *composition* of the three-stack decoder with
  this machine (`compComputableInPolyTime`), not the eight-stack machine
  alone; the documents' wording is compatible with this but does not say it.
- **`simF_correct`.**

  ```text
  ∀ {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    (accept : Λ → Bool) (code : Γ → ℕ) (sc : Λ → ℕ),
    Function.Injective code → code default = 0 →
    Function.Injective sc → sc default = 0 →
    ∀ (ns ng : ℕ), (∀ q, sc q < ns) → (∀ a, code a < ng) →
    ∀ (t m : ℕ) (R : List Γ),
      simF (header t m (tableOf ns ng (entOf M accept code sc)) ++ encCells code R) = true ↔
        R.length ≤ m ∧ ∃ n < t, ∃ c,
          (flip bind (Turing.TM0.step M))^[n] (some (Turing.TM0.init R)) = some c ∧
          Turing.TM0.step M c = none ∧ accept c.q = true
  ```

  The right-hand side is Mathlib's `TM0` semantics with the same iteration
  idiom as `SingleTape.lean`. `Γ` and `Λ` need not be finite here; finiteness
  enters through the bounds `ns`, `ng`. The clock is strict (`n < t`: the
  final table lookup consumes one tick), which the module docstring and the
  theorem's docstring state ("fewer than `t` steps"). The documents say
  "correctness theorem against Mathlib's `TM0` semantics" and (synthesis) "on
  well-formed input"; that is fair. They do not mention the numbering
  hypotheses; that is acceptable at their level of detail.
- **The cell budget bounds the initial tape, not the space used.** `simF`
  compares `m` once with the number of `sep` letters of the tape part at
  load time; `R.length ≤ m` is about the initial tape (input cells plus
  certificate cells). The simulated machine may then use any number of
  cells. "Tape-cell budget … halt and accept within the budgets" in
  `PROGRESS.md` and the synthesis can be read as a space bound, which it is
  not (section 6, item 3).
- **Reduction.** As documented: `padPoly` twice (proved by
  `Polynomial.recOnHorner`, using `mulNComputable` and transducers), then one
  transducer `redδ` writing the header, the table and the cells.
- **"The cell budget is needed because `InNP` does not constrain over-long
  certificates."** The reason given is correct: `U` allows certificates up to
  `|w|`, which exceeds `p(|x|)` on the image of the reduction, and a verifier
  from `InNP A` may accept an over-long certificate for `x ∉ A`. "Needed" is
  slightly too strong: it is needed *for this construction*. An alternative
  would have been to normalise the verifier first with `inNP_strict`
  (`Closure.lean`).
- **"On ill-formed strings, membership in `U` is whatever the interpreter
  returns. That does not weaken `exists_npComplete`."** Correct. The
  statement of `exists_npComplete` mentions only `NPComplete`; both halves
  are proved for the language `U` as defined, total interpreter included.
  The price is only descriptive: `U` is strictly larger than "well-formed
  accepting instances". Kernel-evaluated examples: a string with an
  unfinished trailing letter (`… ++ [true, true, true]`) is treated as if the
  tail were absent, and `mark sep sep kY esep rsep` with no `tend` letter is
  accepted by `simF`.
- **Missing statement.** The file never states what membership in `U` means
  on a well-formed instance; `verifyU_red` covers only the image of
  `redFun`. The documents' description ("it is in `U` when some certificate
  makes the encoded machine halt and accept within the budgets") is therefore
  not a theorem of the repository. It is true: `U_wellformed` in the appendix
  proves it from `pre_enc` and `simF_correct`, with the precise side
  conditions (certificate bits are the symbols numbered 1 and 2; certificate
  length at most the bit length of the instance; input plus certificate at
  most `m` cells; fewer than `t` steps).

### Interpreter tests (kernel `decide`, all pass)

| Instance | Result |
| --- | --- |
| one-state table "halt, accept", clock 1 / clock 0 | `true` / `false` |
| one-state table "move right forever", clock 50 | `false` |
| scanner (blank: reject, 1: accept, 2: move right) on `[2,2,1]`, clock 3 / clock 2 / budget 2 | `true` / `false` / `false` |
| scanner on `[2,2]`, on `[]`, on `[1]`, on `[2,2,2,2,2,1,2]` | `false`, `false`, `true`, `true` |
| write 2, move left, accept on blank: clock 3 / clock 2 | `true` / `false` |
| write 2, move right, accept on blank: tape `[1]` / tape `[1,1]` | `true` / `false` |
| write, left, right, accept on the written symbol: clock 4 / clock 3 | `true` / `false` |
| `verifyU` on the scanner with certificate `[true,true,false]` / `[true,true,true]` / budget 2 | `true` / `false` / `false` |

These agree with `simF_correct`, including the strict clock.

## 5. Recompilation and axiom lines

`./formalization/lakew env lean PvsNpCertificates/Universal.lean` from
`formalization/`: exit 0, no warnings, about 10 s, output byte-identical to
`formalization/evidence/replay-Universal.txt` (11 lines, each
`propext, Classical.choice, Quot.sound`, except `ld_size` without
`Classical.choice`). The repository has 117 `#print axioms` lines over 19
sources, matching the synthesis report.

| Theorem named in a document | Named in | `#print axioms` line in source |
| --- | --- | --- |
| `exists_npComplete` | all | yes |
| `exists_npComplete_pEqNP_iff` | PROGRESS, LEAN_VERIFICATION, synthesis | yes |
| `Universal.inNP_U`, `Universal.npHard_U` | LEAN_VERIFICATION | yes |
| `Universal.simF_correct` | PROGRESS, LEAN_VERIFICATION, synthesis | yes |
| `Universal.simComputable`, `Universal.padPoly` | PROGRESS, synthesis | yes |
| `Universal.transducerComputable`, `mulNComputable`, `macroStep_size`, `ld_size` | module docstring | yes |
| `Universal.npComplete_U` | module docstring | **no** (scratch: standard three axioms) |
| `Universal.redFun_computable`, `Universal.verifyU_red` | not named in docs | no (scratch: standard three axioms) |

## 6. Documentation sentences to change

1. `docs/PROGRESS.md`: "So the theorems about NP-complete languages elsewhere
   in this report are no longer conditional on an unestablished hypothesis:
   there is a language `B` such that P = NP holds exactly when `B` is in P."

   Two problems. `pEqNP_iff_npComplete_inP` and its relatives are still
   implications with hypothesis `NPComplete B`; what changed is that the
   hypothesis is now known to be satisfiable. And the clause after the colon,
   read alone, is true for a trivial reason: `∃ B, (PEqNP ↔ InP B)` follows
   by cases from `inP_empty` and `exists_not_inP` (`weak_exists`, appendix).
   Replace with:

   > So the hypothesis "`B` is NP-complete" of those theorems is now known to
   > be satisfied by a language, namely the explicit language `Universal.U`
   > defined below. For it, `pEqNP_iff_npComplete_inP` gives
   > `PEqNP ↔ InP Universal.U`. (The mere existence of some `B` with
   > `PEqNP ↔ InP B` would be trivial; the content is that `B` is NP-complete
   > and explicitly defined.)

2. `docs/PROGRESS.md` (Composition bullet): "these two theorems were
   conditional; `Universal.lean` now supplies one". Replace "were
   conditional" with "had a hypothesis not known to be satisfiable".

3. `docs/PROGRESS.md`: "an instance holds a step budget, a tape-cell budget
   and a transition table, all in unary, followed by an input; it is in `U`
   when some certificate makes the encoded machine halt and accept within the
   budgets." Replace with:

   > a well-formed instance holds a step budget `t`, a bound `m` on the number
   > of initial tape cells (input plus certificate; not a space bound) and a
   > transition table with states and symbols numbered in unary, followed by
   > an input. It is in `U` when some certificate, no longer than the
   > instance in bits and fitting the bound `m`, makes the encoded machine
   > halt in an accepting state after fewer than `t` steps. This description
   > of membership is not a named theorem of the file; it follows from
   > `pre_enc` and `simF_correct` (checked in the independent audit).

   The same change applies to the synthesis report's "It is in `U` when some
   certificate of length at most the instance length makes the encoded
   machine halt and accept within the budgets."

4. `docs/PROGRESS.md`: "Membership in NP comes from one explicit eight-stack
   machine that interprets transition tables (`simComputable`, cubic time)".
   Replace with: "Membership in NP comes from an explicit eight-stack machine
   that interprets transition tables (`simComputable`, cubic in the length of
   its input), composed with a linear-time decoder".

5. Module docstring of `Universal.lean` and the synthesis: "The cell budget
   is needed because …". Replace "is needed" with "is used" and add "(an
   alternative would be to normalise the verifier with `inNP_strict`)".

6. `README.md`: "an NP-complete language exists (a universal bounded-halting
   language), and P = NP holds exactly when it is in P". This is proved in
   substance (`npComplete_U` with `pEqNP_iff_npComplete_inP`), so no
   correction of content is required. Two small fixes: the row is labelled
   `PvsNpCertificates.Composition`, `Closure` and should also name
   `Universal`; and "universal bounded-halting language" should read "an
   artificial universal bounded-halting language" to match the limitation
   stated elsewhere.

Stale after this audit:

7. `docs/PROGRESS.md`: "Status: **kernel-checked; statement independently
   confirmed by the synthesizing agent; file not yet independently
   audited.**" Replace with: "Status: **kernel-checked.** Statements,
   definitions of the witness and of the reduction, and the proof
   architecture independently audited
   ([report](../research/reports/2026-12-24-np-complete-independent-audit.md));
   the machine simulation proofs rest on the kernel check."
8. `docs/PROGRESS.md` (limitations list): remove `Universal.lean` from the
   sentence listing files that "have had no independent review".
9. Synthesis report: "`Universal.lean`: **not yet independently audited.**"
   and "`Universal.lean` awaits independent audit." Add a pointer to this
   report.

`docs/LEAN_VERIFICATION.md` and `docs/RESEARCH_DIRECTION.md`: no sentence
about this file is stronger than what is proved.

## 7. Defects

| # | Severity | Defect | Suggested fix |
| --- | --- | --- | --- |
| 1 | low (packaging) | `exists_npComplete_pEqNP_iff` is an existential; its second conjunct is trivial on its own and the witness is hidden. The informative statement `PEqNP ↔ InP Universal.U` is not stated. | Add `theorem Universal.pEqNP_iff_inP_U : PEqNP ↔ InP U` (one line, appendix) with a `#print axioms` line |
| 2 | low (evidence) | `Universal.npComplete_U` has no `#print axioms` line, although the module docstring names it and both final theorems are built from it. | Add the line |
| 3 | low (missing statement) | No theorem says what `U` is on well-formed instances; the prose description is unverified in the repository. | Add `U_wellformed` (appendix) or soften the prose as in section 6, item 3 |
| 4 | low (documentation) | Section 6, items 1–6 | replacements given |
| 5 | cosmetic | Eight global `@[simp]` attributes on `simStk_upd_*` are exported to importers | make them `local` |

No defect of medium or high severity was found. No defect affects the truth
or the meaning of `exists_npComplete`.

## 8. Residual trust assumptions

- The Lean 4.35.0 kernel and the pinned Mathlib (precompiled artifacts), as
  for the rest of the repository.
- That `InP`, `InNP` and `PolyTimeReducible` are the textbook notions. This
  rests on the earlier audits, not on this one. `exists_npComplete` is a
  theorem about these definitions; it is evidence for their adequacy only in
  the weak sense that a standard classical theorem holds for them.
- I did not read the roughly 3000 lines of tactic proofs. The claims
  "`simTM` computes `simF`" and "`simF` agrees with `TM0`" rest on the kernel
  check of statements I did read; the evaluated instances are a sanity
  check of `simF`, not of `simTM`.
- The scratch lemmas were compiled once in a scratch directory and are not
  part of the registered sources.
- The replay script and a full build were not run in this audit; only this
  file was recompiled.

## Unresolved step and next obligation

Nothing in this file is unresolved. The natural next obligations are those
already listed in the research direction: a reduction from `U` to a natural
problem (circuit satisfiability or SAT), and applying the small fixes of
section 7.

## Appendix: scratch checks

Compiled with `./formalization/lakew env lean <file>` from `formalization/`,
importing `PvsNpCertificates.Universal`, `ReductionSanity`, `NotAllInP`,
`Closure`; `open PvsNpCertificates PvsNpCertificates.Universal Turing`. All
compile without error; axioms are `propext`, `Classical.choice`, `Quot.sound`
unless noted.

```lean
theorem U_ne_empty : U ≠ 0 := fun h => not_npHard_empty (h ▸ npHard_U)
theorem U_ne_univ : U ≠ ⊤ := fun h => not_npHard_univ (h ▸ npHard_U)

def tAcc : List W := [.kY, .esep, .rsep]
theorem mem_U : encW (header 1 0 tAcc) ∈ U := ⟨[], by simp, by decide⟩   -- propext only
theorem nil_not_mem_U : ([] : List Bool) ∉ U := by                        -- propext only
  rintro ⟨c, hc, hv⟩
  have : c = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hc)
  subst this
  revert hv; decide

theorem weak_exists : ∃ B : Language Bool, (PEqNP ↔ InP B) := by
  classical
  by_cases h : PEqNP
  · exact ⟨0, fun _ => inP_empty, fun _ => h⟩
  · obtain ⟨L, hL⟩ := exists_not_inP
    exact ⟨L, fun h' => absurd h' h, fun h' => absurd h' hL⟩

theorem pEqNP_iff_inP_U : PEqNP ↔ InP U := pEqNP_iff_npComplete_inP npComplete_U
theorem pNeNP_iff_not_inP_U : PNeNP ↔ ¬ InP U :=
  pNeNP_iff_not_pEqNP.trans (not_congr pEqNP_iff_inP_U)

theorem exists_not_reducible_U : ∃ L : Language Bool, ¬ PolyTimeReducible L U := by
  obtain ⟨L, hL⟩ := exists_not_inNP
  exact ⟨L, fun h => hL (inNP_of_reducible h inNP_U)⟩

theorem U_wellformed {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool) (code : Γ → ℕ) (sc : Λ → ℕ)
    (hcode : Function.Injective code) (hc0 : code default = 0)
    (hsc : Function.Injective sc) (hs0 : sc default = 0)
    (ns ng : ℕ) (hns : ∀ q, sc q < ns) (hng : ∀ a, code a < ng) (t m : ℕ) (R : List Γ)
    (g : Bool → Γ) (hg0 : code (g false) = 1) (hg1 : code (g true) = 2) :
    encW (header t m (tableOf ns ng (entOf M accept code sc)) ++ encCells code R) ∈ U ↔
      ∃ c : List Bool,
        c.length ≤ (encW (header t m (tableOf ns ng (entOf M accept code sc)) ++
          encCells code R)).length ∧
        R.length + c.length ≤ m ∧ ∃ n < t, ∃ cfg : TM0.Cfg Γ Λ,
        (flip bind (TM0.step M))^[n] (some (TM0.init (R ++ c.map g))) = some cfg ∧
        TM0.step M cfg = none ∧ accept cfg.q = true := by
  have key : ∀ c : List Bool, verifyU (encW (header t m (tableOf ns ng (entOf M accept code sc)) ++
      encCells code R), c) = true ↔ R.length + c.length ≤ m ∧ ∃ n < t, ∃ cfg : TM0.Cfg Γ Λ,
        (flip bind (TM0.step M))^[n] (some (TM0.init (R ++ c.map g))) = some cfg ∧
        TM0.step M cfg = none ∧ accept cfg.q = true := by
    intro c
    have e : c.flatMap certCell = encCells code (c.map g) := by
      unfold encCells certCell
      rw [List.flatMap_map]
      apply List.flatMap_congr
      intro b _
      cases b <;> simp [hg0, hg1]
    have e2 : encCells code R ++ encCells code (c.map g) = encCells code (R ++ c.map g) := by
      simp [encCells]
    unfold verifyU encodePair
    simp only
    rw [pre_enc, e, List.append_assoc, e2,
      simF_correct M accept code sc hcode hc0 hsc hs0 ns ng hns hng]
    simp
  exact ⟨fun ⟨c, hc, hv⟩ => ⟨c, hc, (key c).mp hv⟩, fun ⟨c, hc, hv⟩ => ⟨c, hc, (key c).mpr hv⟩⟩
```

Interpreter tests, with `def tape (l : List ℕ) : List W := l.flatMap encCell`:

```lean
def tLoop : List W := [.kR, .esep, .rsep]
def tScan : List W := [.kN, .esep, .kY, .esep, .kR, .esep, .rsep]
def tWL : List W :=
  [.kN, .esep,  .mark, .kW, .mark, .mark, .esep,  .kN, .esep, .rsep,
   .kN, .esep,  .kN, .esep,  .mark, .mark, .kL, .esep, .rsep,
   .kY, .esep,  .kN, .esep,  .kN, .esep, .rsep]
-- tWR: as tWL with kR in row 1.  tLR: row 1 moves left to state 2, row 2 on blank
-- moves right to state 3, row 3 accepts on symbol 2.
example : simF (header 1 0 tAcc) = true := by decide
example : simF (header 0 0 tAcc) = false := by decide
example : simF (header 50 0 tLoop) = false := by decide
example : simF (header 3 3 tScan ++ tape [2,2,1]) = true := by decide
example : simF (header 2 3 tScan ++ tape [2,2,1]) = false := by decide
example : simF (header 9 2 tScan ++ tape [2,2,1]) = false := by decide
example : simF (header 9 9 tScan ++ tape [2,2]) = false := by decide
example : simF (header 3 1 tWL ++ tape [1]) = true := by decide
example : simF (header 2 1 tWL ++ tape [1]) = false := by decide
example : verifyU (encW (header 5 3 tScan), [true, true, false]) = true := by decide
example : verifyU (encW (header 5 3 tScan), [true, true, true]) = false := by decide
example : verifyU (encW (header 5 2 tScan), [true, true, false]) = false := by decide
example : verifyU (encW (header 1 0 tAcc) ++ [true, true, true], []) = true := by decide
example : simF (W.mark :: W.sep :: W.sep :: tAcc) = true := by decide
```
