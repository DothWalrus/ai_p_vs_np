# Independent audit of `DiagonalUpper.lean`

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:
[`DiagonalUpper.lean`](../../formalization/PvsNpCertificates/DiagonalUpper.lean)
(995 lines) and its description in [`docs/PROGRESS.md`](../../docs/PROGRESS.md)
(section "An explicit language outside P"),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md),
[`docs/RESEARCH_DIRECTION.md`](../../docs/RESEARCH_DIRECTION.md),
[`README.md`](../../README.md) and the
[session synthesis](2026-12-24-session-synthesis.md). `InP`, `diagLanguage`,
`diagFun`, `Universal.simF`, `simTM`, the transducer machine and
`Composition.comp_run` were audited earlier
([diagonal audit](2026-12-24-diagonal-independent-audit.md),
[NP-complete audit](2026-12-24-np-complete-independent-audit.md),
[composition audit](2026-12-23-composition-counting-independent-audit.md)) and
were not re-audited.

## Plain-language summary

The repository already had a Lean proof that one written-down set of
bitstrings (`diagLanguage`) cannot be decided in polynomial time. The new file
claims the matching upper bound: a Turing machine of the repository's model
decides that set within `C · 2^(3n)` steps on inputs of length `n`. Together:
something can be done in exponential time that cannot be done in polynomial
time. The Lean kernel accepted the file. This audit checked what the kernel
cannot: that the new definition "decidable within time T" means what it
should, that the theorem is not true for a silly reason, that nothing is
hidden, and that the documents do not say more than is proved.

Outcome:

- **No Lean defect.** The six claimed statements are exactly as documented,
  with no hypotheses. The file recompiles with exit 0 and no warnings, and
  the output is byte-identical to the recorded replay evidence.
- **`DecidableInTime L T` is a sound definition of DTIME(T)** for this model.
  Although it is worded "time function exactly `T`", it is equivalent to
  "some machine decides `L` and halts within `T(|x|)` steps on every input
  `x`", and it is monotone in `T` (both proved in scratch). So
  `inP_iff_decidableInTime` and `exists_expTime_not_polyTime` say the right
  thing.
- **Not trivial.** Some language is `DecidableInTime` for no bound at all
  (scratch proof from `exists_not_tm2Decidable`), so the upper bound is a
  real property of `diagLanguage`.
- **Four low-severity documentation points and one evidence gap**
  (section 6). The main one: "exponential time strictly contains polynomial
  time" is a fair reading but is not a theorem of the repository, because no
  class EXP is defined and the inclusion P ⊆ EXP is not stated. The appendix
  gives a 100-line file that defines `InEXP` and proves `P ⊊ EXP` in that
  form; it compiles against the pinned project in module form with the
  standard three axioms.

Nothing here bears on whether P equals NP.

## Verification level

| Item | Level |
| --- | --- |
| `inP_iff_decidableInTime`, `diagLanguage_decidableInTime`, `exists_expTime_not_polyTime`, `diagLanguage_tm2Decidable`, `exists_tm2Decidable_not_inP`, `compComputable`, `DiagonalUpper.ComputesWithin.comp`, `DiagonalUpper.exp_run`, `DiagonalUpper.expComputes`, `DiagonalUpper.lay_eq`, `DiagonalUpper.not_diagFun_computes` | kernel-checked (recompiled for this audit, exit 0, no warnings, output identical to [`replay-DiagonalUpper.txt`](../../formalization/evidence/replay-DiagonalUpper.txt)) |
| `DecidableInTime`, `DiagonalUpper.ComputesWithin`, `DiagonalUpper.expMachine`, `expProg`, `expFun`, `layδ`, `gFun`, and the theorems `simComputes`, `gFun_computes`, `ComputesWithin.exact`, `ComputesWithin.not` | kernel-checked as part of the file; **no `#print axioms` line in the source**; printed in a scratch file (section 4) |
| Appendix (`DecidableInTime.mono`, `decidableInTime_iff_steps`, `exists_not_decidableInTime`, `not_inP_iff_forall_not_decidableInTime`, `InEXP`, `inEXP_of_inP`, `diagLanguage_inEXP`, `exists_inEXP_not_inP`, `inP_ssubset_inEXP`, `exists_not_inEXP`) | compiled against the pinned project in a scratch directory, in module form, exit 0, no warnings, axioms `propext`, `Classical.choice`, `Quot.sound`; **not** in the repository, not registered, not replay evidence |
| "`DecidableInTime` is DTIME(T)", "the machine does not depend on the input", fairness of the prose | written review, supported by the scratch lemmas where stated |
| "The argument relativizes" | informal remark; not formalized (no oracle machines in the repository) |

I read the file's header, Part 1, the statements of Parts 2 and 3, and all of
Part 4 and the final section. I did not re-verify the step lemmas of the
padding machine line by line (the kernel did). I did not run `lakew build`,
the replay script or the bootstrap, and edited no existing file.

Replay commands (from the repository root):

```sh
./formalization/lakew env lean PvsNpCertificates/DiagonalUpper.lean
diff <output> formalization/evidence/replay-DiagonalUpper.txt
```

## 1. Exact statements

Printed with `pp.fullNames` in a scratch file:

```text
def PvsNpCertificates.DecidableInTime : Language Bool → (ℕ → ℕ) → Prop :=
fun L T => ∃ decide, (∀ (x : List Bool), x ∈ L ↔ decide x = Bool.true) ∧ ∃ M, M.time = T
   -- M : Turing.TM2ComputableInTime PvsNpCertificates.encodeBits Computability.encodeBool decide
PvsNpCertificates.inP_iff_decidableInTime : ∀ (L : Language Bool),
  PvsNpCertificates.InP L ↔ ∃ p, PvsNpCertificates.DecidableInTime L fun n => Polynomial.eval n p
PvsNpCertificates.diagLanguage_decidableInTime : ∃ C,
  PvsNpCertificates.DecidableInTime PvsNpCertificates.diagLanguage fun n => C * 2 ^ (3 * n)
PvsNpCertificates.exists_expTime_not_polyTime : ∃ L C,
  (PvsNpCertificates.DecidableInTime L fun n => C * 2 ^ (3 * n)) ∧
    ∀ (p : Polynomial ℕ), ¬PvsNpCertificates.DecidableInTime L fun n => Polynomial.eval n p
PvsNpCertificates.diagLanguage_tm2Decidable : ∃ decide,
  (∀ (w : List Bool), w ∈ PvsNpCertificates.diagLanguage ↔ decide w = Bool.true) ∧
    Nonempty (Turing.TM2Computable PvsNpCertificates.encodeBits Computability.encodeBool decide)
PvsNpCertificates.exists_tm2Decidable_not_inP : ∃ L,
  (∃ decide, (∀ (w : List Bool), w ∈ L ↔ decide w = Bool.true) ∧
      Nonempty (Turing.TM2Computable PvsNpCertificates.encodeBits Computability.encodeBool decide)) ∧
    ¬PvsNpCertificates.InP L
@PvsNpCertificates.compComputable : {α β γ αΓ βΓ γΓ : Type} → {ea : α → List αΓ} → {eb : β → List βΓ} →
  {ec : γ → List γΓ} → {f : α → β} → {g : β → γ} →
  Turing.TM2Computable ea eb f → Turing.TM2Computable eb ec g → Turing.TM2Computable ea ec (g ∘ f)
def PvsNpCertificates.DiagonalUpper.ComputesWithin : ... :=
fun ea eb f T => ∃ M, ∀ (n : ℕ), M.time n ≤ T n      -- M : Turing.TM2ComputableInTime ea eb f
@PvsNpCertificates.DiagonalUpper.ComputesWithin.comp : ∀ {α β γ αΓ βΓ γΓ : Type} {ea} {eb} {ec} {f : α → β}
  {g : β → γ} {T₁ T₂ : ℕ → ℕ},
  ComputesWithin ea eb f T₁ → ComputesWithin eb ec g T₂ → Monotone T₂ →
    ∀ (ℓ : ℕ → ℕ), (∀ (a : α), (eb (f a)).length ≤ ℓ (ea a).length) →
      ComputesWithin ea ec (g ∘ f) fun n => T₂ (ℓ n) + (1 + (ℓ n + (1 + (ℓ n + T₁ n))))
PvsNpCertificates.DiagonalUpper.not_diagFun_computes : ∃ C,
  ComputesWithin PvsNpCertificates.encodeBits Computability.encodeBool
    (fun w => !PvsNpCertificates.Diagonal.diagFun w) fun n => C * 2 ^ (3 * n)
```

`InP`, `encodeBits` (`fun x => x`), `diagLanguage`
(`{w | Diagonal.diagFun w = false}`) are the repository's audited
definitions; `encodeBool` (`pure`), `TM2ComputableInTime` and `TM2Computable`
are Mathlib's. The file declares nothing named `InP`, `diagLanguage`,
`encodeBits`, `encodeBool` or `TM2Computable*`, so nothing is shadowed. The
theorems have no hypotheses, no implicit arguments and no type-class
arguments. `compComputable` is a definition (data), not a theorem; the
documents call it a "composition lemma", which is harmless.

## 2. Is `DecidableInTime` sound?

Mathlib's `TM2ComputableInTime ea eb f` is a machine `tm : FinTM2`, two
alphabet bijections, a function `time : ℕ → ℕ`, and for every input `a` a
`TM2OutputsInTime` witness: a number of steps `≤ time (ea a).length` after
which the machine, started on the encoded input, is in the halting
configuration holding the encoded `f a`. Since `encodeBits` is the identity,
the length is the length of the bitstring.

"Time function exactly `T`" sounds like it pins the running time. It does
not, and should not: `time` is a declared upper bound, so a faster machine
can be repackaged with any larger `time`. Proved in scratch (appendix):

```lean
theorem DecidableInTime.mono (h : DecidableInTime L T) (hT : ∀ n, T n ≤ T' n) : DecidableInTime L T'
theorem decidableInTime_iff_steps (L : Language Bool) (T : ℕ → ℕ) :
    DecidableInTime L T ↔ ∃ (d : List Bool → Bool) (tm : FinTM2) (ia : tm.Γ tm.k₀ ≃ Bool)
      (oa : tm.Γ tm.k₁ ≃ Bool), (∀ x, x ∈ L ↔ d x = true) ∧
      ∀ x : List Bool, ∃ m ≤ T x.length,
        (flip bind tm.step)^[m] (some (initList tm (x.map ia.invFun))) =
          some (haltList tm ((encodeBool (d x)).map oa.invFun))
```

The second is the textbook DTIME(T) for this model with no structure in the
way: one machine, and on every input a halting run of at most `T(|x|)` steps
ending with the right answer. So the definition is sound. Remarks:

- It is the non-asymptotic class "within `T`", not `O(T)`. The theorems
  quantify the constant explicitly (`∃ C`, `∃ p`), which is the honest form.
- A step is one labelled statement of Mathlib's `TM2`, which may contain
  several pushes and pops; alphabets, number of stacks and states are
  arbitrary finite. This is the same convention as `InP`.
- `T` need not be computable or monotone. That is the usual definition.

`inP_iff_decidableInTime` is then exactly "P = ⋃_p DTIME(p)". Its proof is
six lines and just repackages the structure in both directions.

`exists_expTime_not_polyTime` is a faithful statement of "some language is in
DTIME(C·2^{3n}) for some C and in DTIME(p) for no polynomial p". Its second
conjunct is `¬ InP L`: proved in scratch as
`not_inP_iff_forall_not_decidableInTime` (one `rw`). The witness is
`diagLanguage`; unlike `exists_explicit_not_inP` (defect D5 of the earlier
audit) the existential form is still a non-trivial statement, and the
explicit form `diagLanguage_decidableInTime` + `diagLanguage_not_inP` is
also available.

## 3. Triviality and what the machine computes

**Not every language qualifies.** Scratch, from `exists_not_tm2Decidable`:

```lean
theorem exists_not_decidableInTime : ∃ L : Language Bool, ∀ T, ¬ DecidableInTime L T
```

So `DecidableInTime L (fun n => C * 2 ^ (3 * n))` fails for some `L`, for
every `C`. (It also fails for `diagLanguage` with every polynomial bound, by
the file's own theorem.)

**The decider.** `diagLanguage_decidableInTime` supplies
`decide := fun w => !diagFun w`, proves `w ∈ diagLanguage ↔ (!diagFun w) =
true` by cases on `diagFun w` (correct: membership is `diagFun w = false`),
and takes the machine from `not_diagFun_computes` via `ComputesWithin.exact`.

**The chain.** `diagFun w = simF (gFun w)` holds by `rfl` (`diagFun_eq`),
with `gFun w = marks (2^|w|) ++ sep :: (marks |w| ++ sep :: (dec w ++ cells
w))`, literally the argument in the definition of `diagFun`. Then:

| Step | Statement | Bound |
| --- | --- | --- |
| tag bits | `trComputes` applied to a one-state transducer, `tr_map` | linear, constant `trC` |
| pad | `expComputes : ComputesWithin id id (expFun t f) (fun n => 4 * 2 ^ n + 10 * n + 7)`, from `exp_run` (a run of `expMachine` of at most that many steps from `initList` to `haltList (expFun t f y)`) | exponential |
| lay out | `trComputes` for `layδ`, and `lay_eq : trRun layδ layFin (none, W.mark) (expFun none relabel (embBits w)) = gFun w` | linear in `2^n + 3n` |
| interpret | `simComputes : ComputesWithin id encodeBool simF simTime`, from `sim_outputs` of `Universal.lean` | cubic |
| negate | `ComputesWithin.not` (same machine, output alphabet composed with `Equiv.boolNot`) | unchanged |

**Hypotheses of `ComputesWithin.comp`.** It is used three times; each time
both side conditions are discharged by a proved lemma, not assumed:

| Use | Monotone `T₂` | Length bound `ℓ` |
| --- | --- | --- |
| tag ∘ pad | `exp_time_mono` | `ℓ n = n`; `simp [embBits, encodeBits]` (a `map` keeps the length) |
| (…) ∘ layout | `lin_time_mono` | `ℓ n = 2^n + 3n`; `simp [expFun, …]; omega` (the true length of `expFun`) |
| (…) ∘ interpreter | `simTime_mono` (via `simPoly`) | `ℓ n = trC layδ layFin * (2^n + 3n + 1)`; `gFun_length`, from `lay_eq` and `tr_out_length` |

The monotonicity hypothesis is needed (the second machine's time is evaluated
at the real intermediate length, which is only bounded by `ℓ n`) and is the
right one. The final arithmetic (`sim_bound`: a cubic of an `O(2^n)` quantity
plus `O(2^n)` is at most `C · 2^(3n)`) uses `simTime_le : simTime m ≤ 36 *
(m + 1) ^ 3` and is unconditional. The constant `C` depends on
`trC` (a finite supremum over the transducer's states and letters, hence
`noncomputable`); it is a fixed number, as the documents say.

## 4. Holes

Text search of the file: no `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `#eval`, `private`, `attribute`, `local`. The only attribute is
`@[expose] public section` (module system). Three instances, all `Fintype`
for the file's own finite enumerations (`ExpK`, `Cp`, `ExpL`), given by
explicit lists. One `abbrev` (`LG`). `Classical` is not mentioned by name.

`noncomputable` appears twice: `compComputable` and `expMachine`.

**Does any machine depend on the input through choice?** No, and it cannot:
a value of `TM2ComputableInTime ea eb f` has a single field `tm : FinTM2`,
fixed before any input is given; the input `a` appears only in the proof
field `outputsFun a`. In `ComputesWithin.comp` the machine is `compTM M₁.tm
M₂.tm (…)`, and in `expComputes` it is `expMachine t f`, whose program
`expProg` is a plain pattern-matching definition. Scratch axiom reports:

```text
'PvsNpCertificates.DiagonalUpper.expProg' does not depend on any axioms
'PvsNpCertificates.DiagonalUpper.expFun' depends on axioms: [propext]
'PvsNpCertificates.DiagonalUpper.layδ' depends on axioms: [propext]
'PvsNpCertificates.DiagonalUpper.gFun' depends on axioms: [propext]
'PvsNpCertificates.DiagonalUpper.expMachine' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.DecidableInTime' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.DiagonalUpper.ComputesWithin' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`expMachine` is `noncomputable` and reports the classical axioms through
the packaging of Mathlib's `FinTM2` structure and its instance fields (I did
not trace which field); its program, the field `m := expProg t f`, is
axiom-free. The uses of choice in
proofs are of two kinds, both legitimate: `Nonempty.some` to turn an
existence proof of a run (`exp_run`, `sim_outputs`, `tr_outputs'`) into the
data field `outputsFun` (Mathlib made it data; the number of steps is unique
anyway by `Determinism.lean`), and Mathlib's general classical background.
None selects a machine by cases on an undecidable property of the input or of
the language.

The standard caveat applies to `∃ C`: the proof is classical and gives no
numeral for `C`, but `C` is a definite expression in `trC` of two fixed
finite transducers, not a choice.

## 5. Recompilation and axiom lines

`./formalization/lakew env lean PvsNpCertificates/DiagonalUpper.lean`: exit
0, no warnings, eleven lines, **identical** (`diff`) to
[`replay-DiagonalUpper.txt`](../../formalization/evidence/replay-DiagonalUpper.txt).
Ten report `[propext, Classical.choice, Quot.sound]`; `lay_eq` reports
`[propext]`.

| Declaration named in the documents | Where | `#print axioms` line |
| --- | --- | --- |
| `DecidableInTime` (definition) | PROGRESS, LEAN_VERIFICATION | **no** (scratch: standard three) |
| `inP_iff_decidableInTime` | PROGRESS, LEAN_VERIFICATION | yes |
| `diagLanguage_decidableInTime` | PROGRESS, LEAN_VERIFICATION | yes |
| `exists_expTime_not_polyTime` | PROGRESS, LEAN_VERIFICATION | yes |
| `compComputable` | PROGRESS, LEAN_VERIFICATION | yes |
| `ComputesWithin.comp` | PROGRESS | yes |
| `diagLanguage_tm2Decidable`, `exists_tm2Decidable_not_inP` | file header only; **named in no document** | yes |
| `DiagonalUpper.exp_run`, `expComputes`, `lay_eq`, `not_diagFun_computes` | file header only | yes |

## 6. Defects and documentation

No Lean defect. Severity is for the documentation unless stated.

**D1 (low–medium). "Exponential time strictly contains polynomial time" is
not a theorem of the repository.**
`docs/PROGRESS.md`: "So some language is decidable in time `C · 2^(3n)` but
in no polynomial time: exponential time strictly contains polynomial time for
this machine model." The first half is exactly the theorem. The second half
needs (a) a class "exponential time" and (b) the inclusion P ⊆ EXP; neither
is in the repository. Both are true and easy (appendix: `InEXP`,
`inEXP_of_inP`, `inP_ssubset_inEXP`, compiled), so the sentence is not false,
only ahead of the Lean. Either add the appendix file, after which the
sentence can cite `inP_ssubset_inEXP`, or replace by:

> So some language is decidable in time `C · 2^(3n)` but in no polynomial
> time. The repository does not define a class EXP; with EXP read as "time
> `2^(p(n))` for a polynomial `p`", this gives P ≠ EXP, and P ⊆ EXP is
> immediate but not stated in Lean.

The same applies to `docs/PROGRESS.md` ("only the single separation of
exponential from polynomial time") and `docs/RESEARCH_DIRECTION.md` ("one
language is decidable in exponential but not polynomial time"): both are
accurate as worded, because they speak of one language and one bound.

**D2 (low). "Time function exactly `T`" invites a misreading.**
`docs/PROGRESS.md`: "`DecidableInTime L T` (some machine of the model decides
`L` with time function exactly `T`)", and the docstring of `DecidableInTime`.
A reader may take this as "runs for exactly `T(n)` steps" or as a class that
is not upward closed. Replace by:

> `DecidableInTime L T` (some machine of the model decides `L` and halts
> within `T(n)` steps on every input of length `n`; the bound is an upper
> bound, so the property is monotone in `T`)

and add `DecidableInTime.mono` (appendix) so that "monotone" is a theorem.

**D3 (low). The source header repeats "it relativizes" as a fact and
overstates the name.** Header of `DiagonalUpper.lean`: "The argument is a
diagonalization, it relativizes, and by Baker, Gill and Solovay it cannot by
itself separate P from NP", and "this is a time hierarchy statement for the
machine model" / docstring "A time hierarchy statement". The earlier audit
had the same sentence in `PROGRESS.md` changed to an explicitly informal
remark; the header was written afterwards and has the unqualified form.
`PROGRESS.md` itself is now correctly worded ("Informal remark, not
formalized"). Suggested header text (comment-only change):

> This is one instance of the deterministic time-hierarchy phenomenon, not
> the general theorem. … Informally (the repository has no oracle machines)
> the argument is a diagonalization of the kind that relativizes, …

**D4 (low, evidence). Definitions have no `#print axioms` line.**
`docs/LEAN_VERIFICATION.md` lists `DecidableInTime` for this file; the replay
tool only checks declarations with a line. Add
`#print axioms DecidableInTime`, `#print axioms DiagonalUpper.ComputesWithin`
and `#print axioms DiagonalUpper.expMachine` (scratch result: standard three
for each). Same gap class as the earlier audit's finding for `diagLanguage`.

**D5 (low, omission). Two proved theorems are documented nowhere.**
`diagLanguage_tm2Decidable` and `exists_tm2Decidable_not_inP` complement
`exists_not_tm2Decidable` ("not everything is decidable") with "not
everything decidable is in P". Suggested addition to the `NotAllInP` bullet
or the DiagonalUpper paragraph of `PROGRESS.md`, and to the
`LEAN_VERIFICATION.md` list:

> `exists_tm2Decidable_not_inP`: some language decided by a machine of the
> model (no time bound) is not in P; so P, the machine-decidable languages
> and all languages are three different collections.

**Status lines to update** (not defects): `PROGRESS.md` "(995 lines;
kernel-checked, **not yet independently audited**)" and the list ending
"`DiagonalUpper.lean` and the Python formula-size check have had no
independent review"; `RESEARCH_DIRECTION.md` "independent review of
`DiagonalUpper.lean`"; the synthesis's "Unresolved" entry and "every source
except … `DiagonalUpper`". The synthesis is a dated report; a pointer to this
audit is enough.

**Sentences checked and found fair:**

- "this is one separation, not the full time-hierarchy theorem (which
  compares arbitrary time bounds)" — accurate.
- "The constant `C` is existential and not computed; the exponent 3 is not
  claimed optimal." — accurate.
- "The decider pads the input with `2^n` clock marks using a hand-written
  doubling machine and then runs the universal interpreter's machine" —
  accurate (it omits the layout transducer between the two, which the file
  header describes).
- README row: "an explicit diagonal language is decidable in exponential time
  but not in polynomial time", with "The general time-hierarchy theorem; any
  natural hard language; any language in NP but not in P" under what is not
  established — accurate; "exponential time" here means the stated bound
  `C · 2^(3n)`.
- Synthesis table row "`Diagonal`, `DiagonalUpper` | an explicit language
  decidable in exponential time but not polynomial time" — accurate.
- Header claims "`4 * 2^n + 10 n + 7` steps (`exp_run`)" and "Everything in
  this file is proved; nothing is conditional" — match the statements.

## Unresolved, and next obligations

- The general deterministic time-hierarchy theorem (for time-constructible
  bounds) is not formalized; nothing in this file generalizes directly,
  because the clock `2^n` and the cubic simulation overhead are hard-wired.
- No lower bound for `diagLanguage` better than "not polynomial"; whether
  `diagLanguage` is in NP is not addressed (and is not expected).
- Concrete next step: add the appendix file (or its content at the end of
  `DiagonalUpper.lean`), register it, record its replay output, and reword
  D1–D3. Until then "P ⊊ EXP" should be described as a consequence, not a
  Lean theorem.
- The bodies of the 20-odd step lemmas of `expMachine` were not read
  line by line; the kernel checked them and their conclusion (`exp_run`) was
  read and is the right statement.

## Appendix: recommended addition (compiled in scratch)

Compiled with
`./formalization/lakew env lean <scratch>/Recommended.lean` against the
pinned project: exit 0, no warnings, every `#print axioms` line reports
`[propext, Classical.choice, Quot.sound]`. It is in module form and could be
saved as a new source (for example `TimeClasses.lean`) or appended to
`DiagonalUpper.lean` without the header. It is **not** in the repository.
Another agent may be writing an `Exp*.lean` file concurrently; if that file
already defines an EXP class, only the lemmas missing there are needed.

```lean
module

public import PvsNpCertificates.DiagonalUpper
public import PvsNpCertificates.NotAllInP
import Mathlib.Tactic

/-!
Recommended addition (independent audit of `DiagonalUpper.lean`): the time
bound of `DecidableInTime` is an upper bound, and a class EXP for the machine
model of `Statement.lean`, with `P ⊊ EXP`.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-- Monotonicity in the time bound: `DecidableInTime L T` means "within `T`". -/
theorem DecidableInTime.mono {L : Language Bool} {T T' : ℕ → ℕ}
    (h : DecidableInTime L T) (hT : ∀ n, T n ≤ T' n) : DecidableInTime L T' := by
  obtain ⟨d, hd, M, hM⟩ := h
  refine ⟨d, hd, { toTM2ComputableAux := M.toTM2ComputableAux
                   time := T'
                   outputsFun := fun a => ⟨(M.outputsFun a).toEvalsTo, ?_⟩ }, rfl⟩
  exact le_trans (M.outputsFun a).steps_le_m (hM ▸ hT _)

/-- `DecidableInTime` unfolded to step counts of a machine: some machine
halts on every input `x` with the encoded answer after at most `T |x|` steps. -/
theorem decidableInTime_iff_steps (L : Language Bool) (T : ℕ → ℕ) :
    DecidableInTime L T ↔ ∃ (d : List Bool → Bool) (tm : FinTM2) (ia : tm.Γ tm.k₀ ≃ Bool)
      (oa : tm.Γ tm.k₁ ≃ Bool), (∀ x, x ∈ L ↔ d x = true) ∧
      ∀ x : List Bool, ∃ m ≤ T x.length,
        (flip bind tm.step)^[m] (some (initList tm (x.map ia.invFun))) =
          some (haltList tm ((encodeBool (d x)).map oa.invFun)) := by
  constructor
  · rintro ⟨d, hd, M, hM⟩
    refine ⟨d, M.tm, M.inputAlphabet, M.outputAlphabet, hd, fun x => ?_⟩
    have h := M.outputsFun x
    exact ⟨h.steps, hM ▸ h.steps_le_m, h.evals_in_steps⟩
  · rintro ⟨d, tm, ia, oa, hd, h⟩
    refine ⟨d, hd, { tm := tm, inputAlphabet := ia, outputAlphabet := oa, time := T
                     outputsFun := fun x => ?_ }, rfl⟩
    have hx := h x
    exact ⟨⟨hx.choose, hx.choose_spec.2⟩, hx.choose_spec.1⟩

/-- A language decided within some time bound is decided by a machine. -/
theorem DecidableInTime.tm2Decidable {L : Language Bool} {T : ℕ → ℕ} (h : DecidableInTime L T) :
    ∃ d : List Bool → Bool, (∀ x, x ∈ L ↔ d x = true) ∧
      Nonempty (TM2Computable encodeBits encodeBool d) := by
  obtain ⟨d, hd, M, -⟩ := h
  exact ⟨d, hd, ⟨M.toTM2Computable⟩⟩

/-- Some language is `DecidableInTime` for no time bound at all. -/
theorem exists_not_decidableInTime : ∃ L : Language Bool, ∀ T, ¬ DecidableInTime L T := by
  obtain ⟨L, hL⟩ := exists_not_tm2Decidable
  exact ⟨L, fun T h => hL (DecidableInTime.tm2Decidable h)⟩

/-- Not being in P, in terms of `DecidableInTime`. -/
theorem not_inP_iff_forall_not_decidableInTime (L : Language Bool) :
    ¬ InP L ↔ ∀ p : Polynomial ℕ, ¬ DecidableInTime L (fun n => p.eval n) := by
  rw [inP_iff_decidableInTime, not_exists]

/-- EXP for this machine model: decidable within `2 ^ p(n)` steps for some
polynomial `p`. -/
def InEXP (L : Language Bool) : Prop :=
  ∃ p : Polynomial ℕ, DecidableInTime L (fun n => 2 ^ p.eval n)

/-- P ⊆ EXP. -/
theorem inEXP_of_inP {L : Language Bool} (h : InP L) : InEXP L := by
  obtain ⟨p, hp⟩ := (inP_iff_decidableInTime L).mp h
  exact ⟨p, DecidableInTime.mono hp fun n => le_of_lt Nat.lt_two_pow_self⟩

/-- The diagonal language is in EXP. -/
theorem diagLanguage_inEXP : InEXP diagLanguage := by
  obtain ⟨C, hC⟩ := diagLanguage_decidableInTime
  refine ⟨Polynomial.C 3 * Polynomial.X + Polynomial.C C, DecidableInTime.mono hC fun n => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [pow_add, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (le_of_lt Nat.lt_two_pow_self)

/-- Some language is in EXP and not in P. -/
theorem exists_inEXP_not_inP : ∃ L, InEXP L ∧ ¬ InP L :=
  ⟨diagLanguage, diagLanguage_inEXP, diagLanguage_not_inP⟩

/-- P is strictly contained in EXP, for the machine model of `Statement.lean`. -/
theorem inP_ssubset_inEXP : {L | InP L} ⊂ {L | InEXP L} :=
  ⟨fun _ h => inEXP_of_inP h,
    fun h => diagLanguage_not_inP (h (show diagLanguage ∈ {L | InEXP L} from diagLanguage_inEXP))⟩

/-- EXP is not every language. -/
theorem exists_not_inEXP : ∃ L : Language Bool, ¬ InEXP L := by
  obtain ⟨L, hL⟩ := exists_not_decidableInTime
  exact ⟨L, fun ⟨_, h⟩ => hL _ h⟩

#print axioms DecidableInTime.mono
#print axioms decidableInTime_iff_steps
#print axioms exists_not_decidableInTime
#print axioms not_inP_iff_forall_not_decidableInTime
#print axioms inEXP_of_inP
#print axioms diagLanguage_inEXP
#print axioms exists_inEXP_not_inP
#print axioms inP_ssubset_inEXP
#print axioms exists_not_inEXP

end PvsNpCertificates
```
