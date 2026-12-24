# Independent audit of `Diagonal.lean` and `LowerBoundSanity.lean`

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:
[`Diagonal.lean`](../../formalization/PvsNpCertificates/Diagonal.lean),
[`LowerBoundSanity.lean`](../../formalization/PvsNpCertificates/LowerBoundSanity.lean)
and their descriptions in [`docs/PROGRESS.md`](../../docs/PROGRESS.md)
(sections "An explicit language outside P" and "Khrapchenko's formula lower
bound", and the P/poly bullets),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md),
[`docs/RESEARCH_DIRECTION.md`](../../docs/RESEARCH_DIRECTION.md) and
[`README.md`](../../README.md). The definitions of `InP`, `SingleTapeInP`,
`InPPoly`, the single-tape equivalence, `Universal.simF` and
`Universal.simF_correct`, and `Khrapchenko.lean` were audited earlier
([NP-complete audit](2026-12-24-np-complete-independent-audit.md),
[Khrapchenko/PPolySanity audit](2026-12-24-khrapchenko-ppolysanity-independent-audit.md))
and were not re-audited.

## Plain-language summary

The repository claims a Lean proof that one specific, written-down set of
bitstrings (`diagLanguage`) cannot be decided in polynomial time, for the
repository's own definition of P. Earlier the repository only knew that *some*
such set exists, by counting. It also contains a small file of sanity lemmas
around Khrapchenko's formula bound and P/poly. The Lean kernel accepted both
files. This audit checked what the kernel cannot: that the theorem says what
the documents say, that the language really is given by a computable rule
with nothing "chosen" behind the scenes, that the proof is the standard
diagonal argument and not a trick, and that the prose does not overstate.

Outcome:

- **`diagLanguage_not_inP : ¬ InP diagLanguage` is exactly what the documents
  say, with no hypotheses, and I found no flaw.** `InP` is the repository's.
- **The language is explicit in a checkable sense.** The definition of
  `diagFun` and everything it depends on (654 constants, proofs included)
  contains no `Classical.*` constant, no `InP`, no Turing-machine constant
  and no axiom other than `propext`. Lean compiles and runs it; the kernel
  evaluates it on small inputs.
- **The proof is the genuine diagonal argument**: a supposed polynomial-time
  decider is run, through the interpreter, on a padded copy of its own table.
  Nothing in it is cheap; the language is neither empty nor full, and its
  complement is also outside P (scratch proofs).
- **`LowerBoundSanity.lean` is a verbatim port** of the earlier audit's
  appendix (only the module header and a docstring were added), and the
  documents describe its theorems accurately.
- **No Lean defect.** Both files recompile with exit 0 and no warnings; the
  output is identical to the recorded replay evidence.
- **Six documentation points need rewording** (section 6). The most
  important: the README row that now lists "an explicit diagonal language is
  not in P" still says the row does not establish "anything about a specific
  hard language"; the relativization sentence reads as a result but is an
  informal remark (the repository has no oracle machines); and "time-hierarchy
  theorem" should be "P ≠ EXP, one instance of it".

Nothing here bears on whether P equals NP.

## Verification level

| Item | Level |
| --- | --- |
| `diagLanguage_not_inP`, `exists_explicit_not_inP`, `mem_diagLanguage_iff`, `Diagonal.pre_enc_append`, `Diagonal.dec_encW_pad`, `Diagonal.cells_eq`, `Diagonal.diagFun_pad`, `Diagonal.exists_eval_lt_two_pow` | kernel-checked (recompiled for this audit, exit 0, no warnings, output identical to [`replay-Diagonal.txt`](../../formalization/evidence/replay-Diagonal.txt)) |
| `parity_three_formula`, `parity_one_formula`, `Formula.size_pos`, `edges_card_sq_le_sq_mul`, `FormulaC.simplify`, `parity_formulaC_size`, `exists_formulaC`, `eq_lenLang_of_length_determined`, `inP_ssubset_inPPoly` | kernel-checked (recompiled, exit 0, no warnings, output identical to [`replay-LowerBoundSanity.txt`](../../formalization/evidence/replay-LowerBoundSanity.txt)) |
| `diagLanguage`, `Diagonal.diagFun`, `Diagonal.dec`, `Diagonal.cells`, `decidableMemDiagLanguage` | definitions, kernel-checked; **no `#print axioms` line in the source**; printed in a scratch file (`propext`, `propext`, none, none, `propext`) |
| "`diagFun` uses no choice and mentions no machine" | environment scan of its transitive dependencies in a scratch file (output in section 2) |
| Scratch lemmas in the appendix (`diag_ne_empty`, `diag_ne_univ`, `diag_compl_not_inP`, `kY_acc`, small evaluations, `FormulaC` examples) | compiled against the pinned project in a scratch directory; **not** in the repository, not registered, not replay evidence |
| Counts of accepted strings per length (section 2) | `#eval` of compiled code; **numerical evidence, not a kernel proof** |
| "The argument relativizes" | informal remark; not formalized and not formalizable in the repository as it stands (no oracle machines) |
| Judgements on the documentation | written review |

I read `Diagonal.lean` and `LowerBoundSanity.lean` in full, including the
tactic proof of `diagLanguage_not_inP`. I did not run `lakew build`, the
replay script or the bootstrap, and edited no existing file.

## 1. Exact statements (`Diagonal.lean`)

Printed with `pp.fullNames`:

```text
PvsNpCertificates.diagLanguage_not_inP : ¬PvsNpCertificates.InP PvsNpCertificates.diagLanguage
PvsNpCertificates.exists_explicit_not_inP : ∃ f, ¬PvsNpCertificates.InP {w | f w = Bool.false}
PvsNpCertificates.mem_diagLanguage_iff : ∀ (w : List Bool),
  w ∈ PvsNpCertificates.diagLanguage ↔ PvsNpCertificates.Diagonal.diagFun w = Bool.false
def PvsNpCertificates.diagLanguage : Language Bool := {w | PvsNpCertificates.Diagonal.diagFun w = Bool.false}
def PvsNpCertificates.Diagonal.diagFun : List Bool → Bool := fun w =>
  Universal.simF (Universal.marks (2 ^ w.length) ++ Universal.W.sep ::
    (Universal.marks w.length ++ Universal.W.sep :: (Diagonal.dec w ++ Diagonal.cells w)))
def PvsNpCertificates.Diagonal.dec : List Bool → List Universal.W := fun w =>
  Universal.trRun Universal.preδ Universal.preFin Universal.W.mark (List.map Sum.inl w)
def PvsNpCertificates.Diagonal.cells : List Bool → List Universal.W := fun w =>
  List.flatMap Universal.certCell w
def PvsNpCertificates.InP : Language Bool → Prop := fun L =>
  ∃ decide, (∀ (x : List Bool), x ∈ L ↔ decide x = Bool.true) ∧
    Nonempty (Turing.TM2ComputableInPolyTime PvsNpCertificates.encodeBits Computability.encodeBool decide)
Diagonal.exists_eval_lt_two_pow : ∀ (p : Polynomial ℕ) (N : ℕ), ∃ k, Polynomial.eval (N + k) p < 2 ^ (N + k)
Diagonal.dec_encW_pad : ∀ (l : List Universal.W) (k : ℕ),
  Diagonal.dec (Universal.encW l ++ List.replicate k Bool.true) = l
```

`InP` is the audited definition of `Statement.lean`. The theorem has no
hypotheses, no implicit arguments and no type-class arguments. The file opens
no namespace that could shadow `InP`.

`exists_explicit_not_inP` is, as a *statement*, no stronger than
`exists_not_inP`: an existential over `f : List Bool → Bool` forgets that the
witness is explicit (classically every language is `{w | f w = false}` for
some `f`). Its docstring ("an explicitly defined language is outside P") is
true of its proof, not of its statement. No document cites it; see defect D5.

## 2. Explicitness of `diagFun`

**Dependency scan.** A scratch metaprogram collected every constant reachable
from `Diagonal.diagFun` through types and values (so proofs used by
definitions, such as termination or equation lemmas, are included):

```text
PvsNpCertificates.Diagonal.diagFun: 654 constants (140 theorems)
Classical/InP/Turing/Computability: []
axioms: [propext]
opaque: []
```

and the same for `diagLanguage` (658) and `decidableMemDiagLanguage` (674).
The project constants reached are only: `Diagonal.{diagFun, dec, cells}` and
`Universal.{simF, runSim, macroStep, rowSel, readSel, copyQ, copyW, backMv,
skipTo, ldMarks, ldTab, MRes, W, instDecidableEqW, wNext, preδ, preFin,
trRun, certCell, encCell, marks}` with their constructors and recursors.
None of `Universal.entOf` (the one `noncomputable`, classical definition of
that file), `tableOf`, `header`, `encW`, `InP`, or any `Turing.*` constant is
reached. `Universal.W` has derived (not classical) decidable equality.

**Axioms.** Confirmed:

```text
'PvsNpCertificates.Diagonal.diagFun' depends on axioms: [propext]
'PvsNpCertificates.Diagonal.dec' does not depend on any axioms
'PvsNpCertificates.Diagonal.cells' does not depend on any axioms
'PvsNpCertificates.diagLanguage' depends on axioms: [propext]
'PvsNpCertificates.decidableMemDiagLanguage' depends on axioms: [propext]
'PvsNpCertificates.Universal.simF' depends on axioms: [propext]
'PvsNpCertificates.Universal.entOf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The `propext` enters at `Universal.macroStep` (hence `runSim`, `simF`);
`skipTo`, `rowSel`, `readSel`, `ldMarks`, `trRun`, `marks` are axiom-free.
It comes from the elaboration of definitions (match/`if` auxiliaries), not
from anything stated.

What this shows: `Classical.choice` occurs nowhere in the definition or in
any proof it depends on. Since `Classical.choose`, `Classical.propDecidable`
and every classically obtained `Decidable` instance are defined from
`Classical.choice`, none of them is used either. `propext` is an axiom about
propositions; it carries no data and does not make a `Bool`-valued function
non-effective.

What this does **not** show: absence of `Classical.choice` is not by itself
"computable" (a term may be stuck on an axiom or use a non-compiled
recursor), and it says nothing about running time or about any Turing
machine. Computability in Lean's sense is shown separately: the definitions
are not marked `noncomputable` and the file compiles, so Lean generated code
for them, and `#eval` runs them (below). Neither fact produces a machine in
the repository's model; the documents correctly say no upper bound is proved.

**Evaluation.** In the kernel:

```lean
example : Diagonal.diagFun [] = false := by decide
example : Diagonal.diagFun [true] = false := by decide
example : Diagonal.diagFun [false, true] = false := by decide
example : ([] : List Bool) ∈ diagLanguage := by decide          -- uses the instance
theorem kY_acc : Diagonal.diagFun [true, true, true, true, true, true, true, false] = true := by
  decide +kernel                                                -- axioms: [propext]
```

(Plain `decide` hits the default recursion depth on the 8-bit input because
of the 256-mark clock; `decide +kernel` succeeds.) By `#eval` of compiled
code (numerical evidence only), the number of `w` of length `n` with
`diagFun w = true` is `0` for `n ≤ 7` and `1, 3, 7, 15` for `n = 8, 9, 10,
11`. The unique accepted string of length 8 is `true^7 false`, which decodes
to the single letter `kY`.

This last example is worth recording because it shows how ill-formed inputs
behave. `[kY]` contains no `tend`, so `ldTab` takes the *whole* remainder,
including the cells of `w`, as the table and leaves the tape empty; the
interpreter then reads `kY` and accepts. So on ill-formed `w` the sentence
"runs the interpreter on that table with input `w` itself" is not literally
what happens. This does not affect the theorem (the proof only evaluates
`diagFun` at a well-formed padded table, and the language is whatever the
total function says elsewhere), and the module docstring says "Ill-formed `w`
need no treatment: `simF` is total". `PROGRESS.md` does not say it; see D4.

**Verdict on the phrase.** "It is a plain total function with no choice and
no quantifier over machines" is accurate. "Explicit" and "names one" are
justified in this sense: a closed, choice-free, executable definition. It
should not be read as "natural": the language depends on the particular
letter code, numbering conventions and interpreter of `Universal.lean`.

## 3. The diagonal argument

The proof of `diagLanguage_not_inP` (lines 161–198), step by step:

1. `(inP_iff_singleTapeInP _).mp h` gives `decide`, `hdec : ∀ x, x ∈
   diagLanguage ↔ decide x = true`, finite inhabited `Γ`, `Λ`, a `TM0`
   machine `M`, `embed : Bool → Γ` injective with `embed s ≠ default`,
   `accept`, a polynomial `p`, and `hrun : ∀ a, ∃ n ≤ p.eval a.length, ∃ c,`
   "after `n` steps from `init (a.map embed)` the machine is in `c`, `c` has
   no successor, `accept c.q = decide a`" (`encodeBits` is the identity, so
   lengths agree by definitional unfolding).
2. `exists_code3 default (embed false) (embed true)` numbers `Γ` injectively
   with blank `0`, `embed false` `1`, `embed true` `2`, bounded by `ng`. The
   three distinctness side conditions are discharged from `hne` and `hinj`.
   `exists_code1 default` numbers `Λ` with the start state `0`.
3. `exists_eval_lt_two_pow p N`, with `N` the bit length of the encoded table
   plus `tend`, gives `k` with `p(N + k) < 2^(N + k)`. `w` is the encoded
   table followed by `k` letters `true`, so `|w| = N + k`.
4. `diagFun_pad` (from `dec_encW_pad` and `cells_eq`) rewrites `diagFun w`
   as `simF (header (2^|w|) |w| table ++ encCells code (w.map embed))`.
5. `simF_correct` turns `diagFun w = true` into: `(w.map embed).length ≤ |w|`
   and `M` halts accepting on `w` after `n' < 2^|w|` steps.
6. `key : diagFun w = true ↔ decide w = true`. Forward: `halting_unique`
   identifies the accepting halting configuration with the one from `hrun`.
   Backward: `n ≤ p(|w|) < 2^|w|`.
7. `hdec w` is `diagFun w = false ↔ decide w = true`. With `key`, both values
   of `diagFun w` are contradictory.

This is the standard argument, with nothing suspicious. Specific points
checked:

- The decider's correctness is used at one input only (`hdec w`, `hrun w`),
  and the input is built from the machine. That is the diagonal step.
- The clock in `simF_correct` is strict (`n < t`), and the padding lemma
  gives a strict inequality, so they match.
- The cell budget condition is `(w.map embed).length ≤ w.length`, an
  equality; the budget constrains only the initial tape (see the earlier
  audit), so it does not restrict the simulated machine's space.
- The table `tableOf ns ng (entOf M accept code sc)` is classical and
  noncomputable, but it appears only in the proof, as it must (the proof
  ranges over arbitrary machines). The *definition* of the language does not
  mention it.
- The local name `decide` shadows the `decide` function inside this proof; no
  later tactic depends on the global one. Harmless; a different name would
  read better.
- Axioms `propext`, `Classical.choice`, `Quot.sound`, as expected for a proof
  using Mathlib polynomials and `inP_iff_singleTapeInP`.

**Consistency and cheapness.** `diagLanguage` is a definite set (membership
is the value of a total function), so the theorem cannot hold for a
well-definedness reason. It is consistent with `countable_inP` and
`exists_not_inP` (it provides a witness for the latter). In a scratch file:

```lean
theorem diag_ne_empty : diagLanguage ≠ 0 := fun h => diagLanguage_not_inP (h ▸ inP_empty)
theorem diag_ne_univ : diagLanguage ≠ ⊤ := fun h => diagLanguage_not_inP (h ▸ inP_univ)
theorem diag_compl_not_inP : ¬ InP (complement diagLanguage) := ...   -- via inP_complement
```

and both a member (`[]`) and a non-member (`true^7 false`) are exhibited by
kernel evaluation. So the result is not an artefact of a degenerate language.

## 4. `LowerBoundSanity.lean`

**Port fidelity.** I extracted the Lean block of Appendix A of the
[earlier audit](2026-12-24-khrapchenko-ppolysanity-independent-audit.md) and
diffed it against the module. The only differences are the header (`module`,
`public import`, the module docstring, `@[expose] public section`). All
definitions, statements and proofs are byte-identical, and the axiom output
is identical to the one recorded in that appendix.

**Exact statements.**

```text
parity_three_formula : (∃ φ, φ.size = 10 ∧ ∀ (x : Fin 3 → Bool), φ.eval x = parity x) ∧
  ∀ (φ : Formula 3), (∀ (x : Fin 3 → Bool), φ.eval x = parity x) → 9 ≤ φ.size
parity_one_formula : ∃ φ, φ.size = 1 ∧ ∀ (x : Fin 1 → Bool), φ.eval x = parity x
Formula.size_pos : ∀ {n : ℕ} (φ : Formula n), 0 < φ.size
edges_card_sq_le_sq_mul : ∀ {n : ℕ} (A B : Finset (Fin n → Bool)),
  (edges A B).card ^ 2 ≤ n ^ 2 * A.card * B.card
inductive FormulaC (n) : const (b : Bool) | var (i : Fin n) | nvar (i : Fin n) | and a b | or a b
FormulaC.size : const ↦ 0, var/nvar ↦ 1, and/or ↦ sum
FormulaC.simplify : ∀ {n : ℕ} (φ : FormulaC n),
  (∃ b, ∀ x, φ.eval x = b) ∨ ∃ ψ : Formula n, ψ.size ≤ φ.size ∧ ∀ x, ψ.eval x = φ.eval x
parity_formulaC_size : ∀ (n : ℕ) (φ : FormulaC n), (∀ x, φ.eval x = parity x) → n ^ 2 ≤ φ.size
exists_formulaC : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool), ∃ φ : FormulaC n, ∀ x, φ.eval x = f x
eq_lenLang_of_length_determined : ∀ (L : Language Bool),
  (∀ (v w : List Bool), v.length = w.length → (v ∈ L ↔ w ∈ L)) → ∃ S, L = lenLang S
inP_ssubset_inPPoly : {L | InP L} ⊂ {L | InPPoly L}
```

(all in namespace `PvsNpCertificates`; `Formula`, `parity`, `edges` are those
of `Khrapchenko.lean`; `lenLang`, `InPPoly` those of `PPolySanity.lean`,
`PPoly.lean`).

**Documents against statements.**

- "9 ≤ L ≤ 10 in Lean; excluding 9 still rests on the Python search" —
  accurate. `parityThreeWitness` is, term for term, the witness on line 14 of
  [`formula_size_result.txt`](../formula_size_result.txt)
  (`((x0 & ((x1 & x2) | (~x1 & ~x2))) | (~x0 & ((x1 | x2) & (~x1 | ~x2))))`);
  its size is by `rfl` and its correctness by `decide` over 8 inputs.
- "the quantity `|E|² / (|A|·|B|)` is at most `n²`, so this method cannot give
  more than a quadratic bound" — accurate; the theorem is the multiplied-out
  form, which also covers empty `A` or `B`.
- "allowing constant leaves at no cost does not change the bound" — accurate:
  `parity_formulaC_size` is the same `n²` bound with constants costing `0`,
  for every `n` including `0`. A scratch check confirms the model is not
  degenerate (a 4-leaf `FormulaC 2` for parity; `const false` of size 0 at
  `n = 0`).
- "`inP_ssubset_inPPoly` states the strict inclusion as one theorem" —
  accurate; `⊂` on sets unfolds to `⊆` and not `⊇`. The proof combines
  `inPPoly_of_inP` and `exists_inPPoly_not_inP`. The accompanying remark that
  "no explicit language in P/poly outside P is exhibited" remains true:
  `diagLanguage` is not shown to be in P/poly.
- `eq_lenLang_of_length_determined`, `exists_formulaC`, `parity_one_formula`,
  `Formula.size_pos` are not cited in the documents; their docstrings are
  accurate.

No defect in this file.

## 5. Hole search, instances, recompilation, axiom lines

Text search of both files for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `#eval`, `noncomputable`, `local`, `partial`,
`deriving`, `attribute`: **no occurrence** (the word "axioms" occurs only in
`#print axioms`). Attributes: only `@[expose] public section` in each file,
the module-system visibility marker used throughout the project.

Instances: one, `decidableMemDiagLanguage (w) : Decidable (w ∈ diagLanguage)
:= decidable_of_iff _ (mem_diagLanguage_iff w).symm`. It is specific to
membership in this one language, is built from `Bool` equality (no classical
content; axioms `[propext]`), and cannot change the meaning of any statement.
Harmless. `LowerBoundSanity.lean` declares none.

Recompilation, from the repository root:

```sh
./formalization/lakew env lean PvsNpCertificates/Diagonal.lean
./formalization/lakew env lean PvsNpCertificates/LowerBoundSanity.lean
```

Both: exit 0, no warnings; outputs identical (by `diff`) to
`replay-Diagonal.txt` and `replay-LowerBoundSanity.txt`.

| Doc-named declaration | Named in | `#print axioms` line in source |
| --- | --- | --- |
| `diagLanguage_not_inP` | PROGRESS, LEAN_VERIFICATION, RESEARCH_DIRECTION | yes (`propext`, `Classical.choice`, `Quot.sound`) |
| `diagLanguage` (definition) | PROGRESS, LEAN_VERIFICATION, RESEARCH_DIRECTION | **no** (scratch: `propext`) |
| `diagFun` (definition) | PROGRESS | **no** (scratch: `propext`) |
| `mem_diagLanguage_iff`, `exists_explicit_not_inP` | module docstring only | yes |
| `decidableMemDiagLanguage` | module docstring only | **no** (scratch: `propext`) |
| `parity_three_formula`, `edges_card_sq_le_sq_mul`, `parity_formulaC_size`, `inP_ssubset_inPPoly` | PROGRESS, LEAN_VERIFICATION | yes (the three standard axioms) |
| `FormulaC.simplify`, `exists_formulaC`, `eq_lenLang_of_length_determined`, `parity_one_formula`, `Formula.size_pos` | not in the documents | yes |

The missing lines matter here more than usual, because the claim "no choice"
is precisely an axiom claim about the *definition* (defect D6).

## 6. Defects and documentation changes

No defect affects a theorem. All are low severity unless marked.

**D1 (medium-low, README).** In the "Sanity checks on those definitions" row
the status now ends "an explicit diagonal language is not in P", while the
third column still reads:

> Anything about a specific hard language; any language in NP but not in P

The first clause is now contradicted by the same row. Replace with:

> Any upper bound for the diagonal language (so no P ≠ EXP and no
> time-hierarchy theorem); any natural hard language; any language in NP but
> not in P

**D2 (medium-low, PROGRESS and module docstring).** 

> The argument relativizes, so by Baker–Gill–Solovay it cannot by itself bear
> on `PEqNP` or `PNeNP`.

Relativization is not a proved statement and cannot even be stated in the
repository, which has no oracle machines. Also the reason the theorem does
not bear on `PEqNP` is simpler: it says nothing about NP. Replace with:

> Informal remark, not formalized (the repository has no oracle machines):
> this is a diagonalization-by-simulation argument of the kind that
> relativizes, and by Baker–Gill–Solovay no relativizing argument can settle
> P versus NP. Independently of that, the theorem makes no statement about
> NP, so it does not bear on `PEqNP` or `PNeNP`.

The same wording should replace the last bullet of the module docstring of
`Diagonal.lean` ("It relativizes, so by Baker, Gill and Solovay …").

**D3 (low, PROGRESS twice, RESEARCH_DIRECTION once).** "this is not yet a
time-hierarchy theorem"; "hence no time-hierarchy theorem"; "which would turn
`diagLanguage_not_inP` into a time-hierarchy theorem". An exponential-time
upper bound for this one language would give P ≠ EXP, a single consequence
of the time-hierarchy theorem, not the theorem (which concerns all
time-constructible bounds). The repository also has no definition of EXP or
of `DTIME`. Replacements:

> … no machine deciding it in exponential time is constructed, and no
> exponential-time class is defined, so this is not yet P ≠ EXP, let alone a
> time-hierarchy theorem

> No machine-checked upper bound for the explicit language outside `InP`
> (`diagLanguage`), hence no proof of P ≠ EXP and no time-hierarchy theorem.

> an upper bound for the explicit language `diagLanguage` (`Diagonal.lean`),
> which with a definition of exponential time would turn
> `diagLanguage_not_inP` into P ≠ EXP;

**D4 (low, PROGRESS).**

> `diagFun w` reads `w` as the code of a single-tape transition table (padding
> ignored) and runs the universal interpreter `simF` of `Universal.lean` on that
> table with input `w` itself, step budget `2^|w|` and cell budget `|w|`.

This describes well-formed `w` only, "step budget" hides that the clock is
strict, and "cell budget" can be read as a space bound, which it is not (as
noted in the earlier audit). Replace with:

> `diagFun w` decodes `w` in a unary letter code (trailing `true`s ignored)
> and gives the total interpreter `simF` of `Universal.lean` the clock
> `2^|w|`, the initial-tape budget `|w|`, the decoded letters, and the bits of
> `w` as tape cells. When the decoded letters are a well-formed table closed
> by `tend`, this simulates the described single-tape machine on input `w`
> for fewer than `2^|w|` steps. On other `w` the value is whatever the
> interpreter returns (for example `true^7 false` decodes to the lone letter
> `kY` and is accepted); the theorem does not depend on those values.

and, in the next sentence, "would contradict `simF_correct`" is better as
"contradicts itself, by `simF_correct` and uniqueness of the halting
configuration".

**D5 (low, source docstrings; I did not edit the source).**

- Module docstring of `Diagonal.lean`: "`Universal.exists_poly_le_shannon`"
  does not exist. The lemma is `PvsNpCertificates.exists_poly_le_shannon` in
  `PPolySanity.lean`, used through `Diagonal.exists_eval_lt_two_pow`.
- Docstring of `diagLanguage`: "does not accept `w` within `2 ^ w.length`
  steps" should be "in fewer than `2 ^ w.length` steps" and is accurate only
  for well-formed `w`.
- Docstring of `exists_explicit_not_inP`: "Restatement: an explicitly defined
  language is outside P." The statement `∃ f, ¬ InP {w | f w = false}` does
  not express explicitness and follows from `exists_not_inP` alone. Suggested:
  "Existential form (weaker: the statement no longer records that the witness
  is the explicit `diagFun`)."
- In the proof, the bound variable `decide` shadows the global `decide`.

**D6 (low, evidence).** `diagLanguage`, `Diagonal.diagFun` and
`decidableMemDiagLanguage` have no `#print axioms` line, so the replay
evidence does not record the fact that backs "no choice". Add

```lean
#print axioms Diagonal.diagFun
#print axioms diagLanguage
#print axioms decidableMemDiagLanguage
```

(expected: `[propext]` each) and, in `PROGRESS.md`, after "no quantifier over
machines", add: "(`#print axioms Diagonal.diagFun` reports only `propext`;
the independent audit also scanned its dependencies for `Classical.*`,
`InP` and `Turing.*` and found none)".

**Stale after this audit (PROGRESS).**

> Status: **kernel-checked; not yet independently audited.**

→ "Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-diagonal-independent-audit.md))."

> `ReductionSanity.lean`, `CircuitsComplete.lean` (both ported from audits),
> `LowerBoundSanity.lean` (likewise), `Diagonal.lean` and the Python
> formula-size check have had no independent review.

→ "`Diagonal.lean` and `LowerBoundSanity.lean` were audited
([report](../research/reports/2026-12-24-diagonal-independent-audit.md)); the
latter is a verbatim port of an audit appendix. `ReductionSanity.lean`,
`CircuitsComplete.lean` (both ported from audits) and the Python formula-size
check have had no independent review."

**Sentences checked and found accurate:** "names one"; "It is a plain total
function with no choice and no quantifier over machines"; "it is decidable in
Lean's sense, but no machine deciding it in exponential time is constructed";
"nothing is claimed about NP or P/poly"; README "an explicit diagonal language
is not in P"; LEAN_VERIFICATION's lists for both files; all sentences about
`LowerBoundSanity.lean`.

## 7. Unresolved steps and next obligations

- Nothing in the two files is unresolved.
- Not examined here: the tactic bodies of `simF_correct`,
  `inP_iff_singleTapeInP`, `exists_code3` and the Khrapchenko proofs (kernel
  check only; statements audited earlier).
- The natural next obligation is the one already listed in the research
  direction: an upper bound for `diagLanguage`. It needs (a) a definition of
  an exponential-time class in the repository's machine model and (b) a
  machine computing `diagFun` within it; `Universal.simComputable` gives a
  polynomial-time machine for `simF` in the length of its `W`-input, so the
  remaining work is a machine writing `2^|w|` marks and the decoder, and the
  composition bound. Until then the correct description is "an explicit
  language outside P with no proved upper bound".
- A concurrent file `DiagonalUpper.lean` was being written during this audit
  and is outside its scope.

## Appendix: scratch checks

Compiled with `./formalization/lakew env lean <file>` with `import
PvsNpCertificates` and `open PvsNpCertificates PvsNpCertificates.Universal
PvsNpCertificates.Diagonal`. All compile without error except where noted.

```lean
-- dependency scan (Lean metaprogram): closure over type and value constants
partial def clos (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut seen := seen.insert n
  match env.find? n with
  | none => return seen
  | some ci =>
    let mut used : Array Name := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    match ci with
    | .inductInfo i => for c in i.ctors do used := used.push c
    | _ => pure ()
    for m in used do seen := clos env m seen
    return seen
-- then: filter the closure of ``Diagonal.diagFun for names under `Classical, `Turing,
-- `Computability, the name ``InP, axioms, and opaque constants.

example : Diagonal.diagFun [] = false := by decide
example : Diagonal.diagFun [true] = false := by decide
example : Diagonal.diagFun [false, true] = false := by decide
example : ([] : List Bool) ∈ diagLanguage := by decide
theorem kY_acc : Diagonal.diagFun [true, true, true, true, true, true, true, false] = true := by
  decide +kernel
theorem kY_notmem : [true, true, true, true, true, true, true, false] ∉ diagLanguage := by
  rw [mem_diagLanguage_iff, kY_acc]; simp
-- plain `decide` on the 8-bit input fails with "maximum recursion depth" (256-mark clock)

def bitsOf (n k : Nat) : List Bool := (List.range n).map fun i => k.testBit i
#eval (List.range 12).map fun n =>
  ((List.range (2^n)).map fun k => Diagonal.diagFun (bitsOf n k)).count true
-- [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 7, 15]

theorem diag_ne_empty : diagLanguage ≠ 0 := fun h => diagLanguage_not_inP (h ▸ inP_empty)
theorem diag_ne_univ : diagLanguage ≠ ⊤ := fun h => diagLanguage_not_inP (h ▸ inP_univ)
theorem diag_compl_not_inP : ¬ InP (complement diagLanguage) := fun h => by
  have := inP_complement _ h
  have e : complement (complement diagLanguage) = diagLanguage := by
    ext w; simp [complement]; exact not_not
  exact diagLanguage_not_inP (e ▸ this)

example : ∃ φ : FormulaC 2, φ.size = 4 ∧ ∀ x, φ.eval x = parity x :=
  ⟨.or (.and (.var 0) (.nvar 1)) (.and (.nvar 0) (.var 1)), rfl, by decide⟩
example : ∃ φ : FormulaC 0, φ.size = 0 ∧ ∀ x, φ.eval x = parity x :=
  ⟨.const false, rfl, by decide⟩
example : ∀ A B : Finset (Fin 0 → Bool), (edges A B).card = 0 := by
  intro A B; have := edges_card_sq_le_sq_mul A B; simpa using this
```

One scan I attempted was uninformative and is not relied on: Lean's
`isNoncomputable` flag, queried over the same closure, lists only a few core
library names (`Bool.not`, `List.flatMap`, `WellFounded.fix`, …) and no
project constant; the evidence for executability is the successful
compilation and `#eval` above.
