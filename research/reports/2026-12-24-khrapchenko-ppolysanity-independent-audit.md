# Independent audit of `Khrapchenko.lean` and `PPolySanity.lean`

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:
[`Khrapchenko.lean`](../../formalization/PvsNpCertificates/Khrapchenko.lean)
(470 lines) and
[`PPolySanity.lean`](../../formalization/PvsNpCertificates/PPolySanity.lean)
(192 lines), and their descriptions in
[`docs/PROGRESS.md`](../../docs/PROGRESS.md),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md),
[`docs/RESEARCH_DIRECTION.md`](../../docs/RESEARCH_DIRECTION.md) and
[`README.md`](../../README.md). `Statement.lean`, `Circuits.lean`,
`NotAllInP.lean` and `PPoly.lean` were audited earlier and are used as given.
`Diagonal.lean`, being written concurrently, was not read.

## Plain-language summary

The Lean kernel has accepted both files. This audit asked what the kernel
cannot: are the definitions the standard ones, does each theorem say what the
documents say, is anything true for a trivial reason, and are there holes.

Outcome: **both files are sound and say what they claim. No defect was found
in the Lean source.** The findings are about wording in the documents, plus
four additions that I proved in a scratch file (Appendix A, compiled).

- **No hole.** Neither file contains `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`,
  `set_option`, a macro, notation, `#eval`, an instance or an attribute other
  than the `@[expose] public section` wrapper that every file here uses. Both
  recompile with exit code 0 and no warning, and the output is byte-identical
  to the recorded evidence.
- **Khrapchenko's theorem is stated correctly.** `Formula` is the usual De
  Morgan formula model (binary AND/OR, negation at the leaves), `size` is the
  leaf count, `diffCount` is definitionally Mathlib's `hammingDist`, and
  `parity` is XOR of the bits (checked by `decide` for 0 to 4 variables).
  `khrapchenko` is the textbook inequality, and `parity_formula_size` is its
  standard corollary.
- **One stale sentence in `PROGRESS.md` is now false (low-medium).** "No lower
  bound for any explicit function family has been proved or reproduced beyond
  three variables" contradicts `parity_formula_size`, which holds for every
  `n`.
- **"The method cannot give more than a quadratic bound" is asserted, not
  proved, in the repository (low).** It is true and easy: I kernel-checked
  `|E(A,B)|² ≤ n²·|A|·|B|` for all `A`, `B` (Appendix A, part B). Until that
  is added, the sentence should be marked as a known fact that is not
  formalized here.
- **The model has no constant leaves (low; no effect on the result).**
  Constants do not help: I kernel-checked that a formula with constants is
  either constant or equivalent to a constant-free one with no more literal
  leaves, and that the `n²` bound for parity therefore holds with constants
  and for every `n` including 0 (Appendix A, part C).
- **The Lean file and the Python check agree.** Same model, same inequality.
  The Python witness for three-variable parity (10 leaves) is a `Formula 3`
  that `decide` proves correct (Appendix A, part A). So Lean now gives
  `9 ≤ L(parity₃) ≤ 10`; that the value is 10 and not 9 still rests on the
  Python search alone.
- **`PPolySanity.lean` states what the documents say.** `InPPoly` and `InP`
  are the repository's definitions; the nine theorems have the expected
  statements. One helper (`ofFn_injective_bits`) has no `#print axioms` line;
  it is not named in the four documents.

Nothing here bears on whether P = NP.

## Method and what was run

Read-only on the repository; this report is the only file created in it.
Scratch files were compiled outside the repository with the pinned Lean
(v4.35.0) through `./formalization/lakew env lean <file>`. No build, replay
script, bootstrap, install or Git command was run.

- Read both files in full, line by line, and the relevant parts of
  `PPoly.lean`, `research/formula_size.py`, `research/test_formula_size.py`.
- Recompiled both files:

  ```bash
  cd formalization
  ./lakew env lean PvsNpCertificates/Khrapchenko.lean
  ./lakew env lean PvsNpCertificates/PPolySanity.lean
  ```

  Each exits 0 with no warning; output is byte-identical (`diff`) to
  [`replay-Khrapchenko.txt`](../../formalization/evidence/replay-Khrapchenko.txt)
  and
  [`replay-PPolySanity.txt`](../../formalization/evidence/replay-PPolySanity.txt).
  This recompiles the audited file against the existing compiled imports; the
  imports themselves were not rebuilt.
- Text search of both files for the hole tokens listed above: no match other
  than `@[expose] public section` and the `#print axioms` lines.
- A scratch file of `#check`/`#print` and `decide` tests (section "Exact
  statements" and "Sanity tests"), and a scratch file of additions
  (Appendix A). Both compiled with exit 0 and no warning on the first run.
- Re-ran `python3 research/formula_size.py`; output identical to
  [`formula_size_result.txt`](../../research/formula_size_result.txt). Also
  ran it with `--variables 2` (PASS; parity size 4).

Not done: no line-by-line comparison of `PPolySanity.lean` against the
appendix of the earlier P/poly audit it was ported from (the file was audited
as it stands); Mathlib internals were not reviewed.

## Verification level

| Item | Level |
| --- | --- |
| `khrapchenko`, `parity_formula_size`, `parity_eq_true_iff`, `exists_formula`, `formula_zero_isEmpty`, `parity_two_formula` | Kernel-checked; recompiled in this audit; axioms `propext`, `Classical.choice`, `Quot.sound` (none for `formula_zero_isEmpty`) |
| `exists_not_inPPoly`, `inPPoly_lenLang`, `lenLang_injective`, `not_countable_inPPoly`, `exists_inPPoly_not_inP`, `inPPoly_iff_lists`, `ofFn_surjective_length`, `exists_poly_le_shannon`, `eval_le_mul_pow`, `ofFn_mem_sliceLang` | Kernel-checked; recompiled; standard axioms only |
| `ofFn_injective_bits` | Kernel-checked, but no `#print axioms` line in the file; in scratch it reports `[propext, Quot.sound]` |
| That `Formula`/`size`/`parity`/`edges` are the standard notions | Reviewed written judgement (this report), supported by scratch tests |
| Appendix A additions | Kernel-checked in a scratch file outside the repository; not part of the repository until ported |
| Minimum size 10 for three-variable parity | Computer-assisted finite check (Python); lower bound 9 and upper bound 10 are kernel-checked, the exclusion of 9 is not |
| "Khrapchenko's method gives at most `n²`" | Not formalized in the repository; kernel-checked in Appendix A |

## A. `Khrapchenko.lean`

### Exact statements (from `#check` in scratch)

```lean
khrapchenko : ∀ {n : ℕ} (φ : Formula n) (A B : Finset (Fin n → Bool)),
  (∀ a ∈ A, φ.eval a = false) → (∀ b ∈ B, φ.eval b = true) →
  (edges A B).card ^ 2 ≤ φ.size * A.card * B.card
parity_formula_size : ∀ (n : ℕ) (φ : Formula n),
  (∀ (x : Fin n → Bool), φ.eval x = parity x) → n ^ 2 ≤ φ.size
exists_formula : ∀ {n : ℕ}, 0 < n → ∀ (f : (Fin n → Bool) → Bool),
  ∃ φ, ∀ (x : Fin n → Bool), φ.eval x = f x
formula_zero_isEmpty : IsEmpty (Formula 0)
parity_two_formula : ∃ φ, φ.size = 4 ∧ ∀ (x : Fin 2 → Bool), φ.eval x = parity x
parity_eq_true_iff : ∀ {n : ℕ} (x : Fin n → Bool), parity x = true ↔ Odd (weight x)
```

These match the task description and the prose in `PROGRESS.md` and the
README.

### Definitions

- **`Formula n`** has constructors `var i`, `nvar i`, `and a b`, `or a b`.
  This is the standard De Morgan formula model with negations pushed to the
  leaves. Two differences from some textbook presentations, neither of which
  weakens the result:
  - *No constant leaves.* A formula with constants that computes a
    nonconstant function simplifies to a constant-free formula with no more
    literal leaves, so the minimum size of a nonconstant function is the same
    in both models. The repository does not prove this; Appendix A part C
    does (`FormulaC.simplify`, `parity_formulaC_size`). The theorem as stated
    is a fair statement of Khrapchenko's theorem for constant-free formulas,
    which is how it is usually stated.
  - *Negation only at leaves.* Khrapchenko's original setting allows NOT
    gates anywhere; pushing them to the leaves by De Morgan's laws preserves
    the leaf count. Not formalized, and not claimed.
- **`size`** is the number of leaves (1 per literal, additive at gates).
  `Formula.size_pos` (Appendix A) confirms it is never 0.
- **`diffCount a b`** is `#{i | a i ≠ b i}`. Scratch:
  `example (a b : Fin n → Bool) : diffCount a b = hammingDist a b := rfl`
  compiles, so it is definitionally Mathlib's Hamming distance, and
  `edges A B` is the set of pairs of `A × B` at Hamming distance exactly 1.
- **`parity`** is `Nat.bodd` of the number of `true` coordinates. Scratch,
  all by `decide`: it is `false` on the empty input, `x 0` for one variable,
  and the XOR of the bits for 2, 3 and 4 variables. `parity_eq_true_iff`
  ties it to `Odd (weight x)` in general.

### The case `n = 0`

`Formula 0` is empty (`formula_zero_isEmpty`), so `parity_formula_size 0` has
no instances. It would hold anyway, since the claim is `0 ≤ φ.size`. In the
model with constants, parity of zero variables is the constant `false`, with
no literal leaves, and the bound `0² = 0` is again correct
(`parity_formulaC_size` in Appendix A covers `n = 0`). Nothing is hidden by
the empty case. `exists_formula` correctly requires `0 < n`; for `n ≥ 1` the
parity hypothesis is satisfiable, so the bound is not vacuous.

### Sanity tests (scratch, all compiled)

- `(Formula.or (.and (.var 0) (.nvar 1)) (.and (.nvar 0) (.var 1))).size = 4`
  by `rfl`, and it evaluates to `xor (x 0) (x 1)` on all inputs by `decide`.
- `.var 0 : Formula 1` has size 1 and computes parity, so the bound is also
  attained at `n = 1`.
- `parity_formula_size 3` gives `9 ≤ φ.size`; `parity_formula_size 2` gives
  `4 ≤ φ.size`. Both are consistent with the Python table (minimum 10 and 4).
- The witness printed by the Python run,
  `((x0 & ((x1 & x2) | (~x1 & ~x2))) | (~x0 & ((x1 | x2) & (~x1 | ~x2))))`,
  written as a `Formula 3`, has `size = 10` by `rfl` and computes `parity` by
  `decide` (`parity_three_formula`, Appendix A).

### Proof review

The proof is the standard induction on the formula. Leaf case: every `a ∈ A`
differs from every `b ∈ B` at coordinate `i`, so each point has at most one
neighbour across, giving `|E| ≤ |A|` and `|E| ≤ |B|`. Gate case: split `A`
(for AND) or `B` (for OR) by the value of the left subformula, use
subadditivity of the edge count, and combine with `sq_add_le`
(`(e₁+e₂)² ≤ (x₁+x₂)(y₁+y₂)` from `eᵢ² ≤ xᵢyᵢ`). For parity, `A` and `B` are
the even and odd inputs and each point has `n` neighbours across. I found no
gap; the kernel check covers the details.

### Comparison with the Python check

`khrapchenko_holds(table, n, size)` checks `size·|A|·|B| ≥ |E(A,B)|²` for
every nonempty `A ⊆ f⁻¹(0)` and nonempty `B ⊆ f⁻¹(1)`, with `E` the pairs at
Hamming distance 1 (`bin(a ^ b).count("1") == 1`) and `size` the minimum
found by the search.

- *Same inequality.* The Lean statement with `φ` a formula for `f` of that
  size is exactly this, plus the trivial cases with `A` or `B` empty.
- *Same model.* The Python formulas are binary AND/OR trees over `("var", i)`
  and `("not", i)` leaves, with no constants, and size is the leaf count.
  (The Python table omits the two constant functions; `Formula n` for
  `n ≥ 1` can express them with 2 leaves. This does not affect any
  comparison.)
- *Logical relation.* The Lean theorem is for all `n` and all formulas. It
  implies that every instance the Python check tests must pass, provided the
  Python witness really is a formula of the stated size for the function
  (which the script re-evaluates). The Python check is therefore a test of
  the search output against a proved theorem, not independent evidence for
  the inequality. No Lean theorem imports or depends on Python output.

### Document sentences

1. **`PROGRESS.md`, "What has not been done" (low-medium; now false).**
   > No lower bound for any explicit function family has been proved or
   > reproduced beyond three variables.

   `parity_formula_size` is a lower bound for an explicit family for every
   `n`. Replace with:
   > No lower bound for an explicit function family has been proved other
   > than Khrapchenko's `n²` formula bound for parity; exact minimum formula
   > sizes are computed only up to three variables.

2. **`PROGRESS.md` and the Lean header: "The method cannot give more than a
   quadratic bound" / "The argument cannot give more than a quadratic bound
   in the number of variables for any function" (low; asserted, not
   proved).** The fact is true and standard: `|E| ≤ n·|A|` and
   `|E| ≤ n·|B|`, so `|E|²/(|A||B|) ≤ n²`. The repository does not prove it.
   Either port `edges_card_sq_le_sq_mul` from Appendix A and cite it, or
   reword:
   > The quantity `|E|² / (|A|·|B|)` is at most `n²` for every choice of `A`
   > and `B` (each input has at most `n` neighbours), so this method cannot
   > give more than a quadratic bound; this limit is a known fact that is not
   > formalized here.

   If the appendix is ported, replace the last clause with "(`edges_card_sq_le_sq_mul`)".
   Note that this limits Khrapchenko's measure only; it says nothing about
   other formula lower-bound methods (the research direction already records
   the roughly cubic bounds).

3. **`PROGRESS.md`: "This is the repository's first lower bound for an
   explicit function." (low; true, but the model should be named).** Shannon's
   bound is for a non-explicit function, so the sentence is correct. Since
   "lower bound" elsewhere in the document means circuits, write:
   > This is the repository's first lower bound for an explicit function, and
   > it is for formula size, not circuit size.

4. **`PROGRESS.md`: "This is the formal counterpart of the inequality that the
   Python check below verifies numerically." (low; accurate, imprecise).**
   Suggested:
   > The Python check below tests this same inequality, in the same formula
   > model, on every nonconstant function of three variables; the Lean
   > theorem proves it for all formulas and all `n`.

5. **`PROGRESS.md`: "`exists_formula` … and `parity_two_formula` (the bound is
   attained at `n = 2`)" (accurate).** Optionally add that Lean gives only
   `9 ≤ size ≤ 10` for three variables if `parity_three_formula` is ported;
   the sentence "the Python search finds minimum size 10 … against the bound
   9" is correctly attributed to Python.

6. **`PROGRESS.md` (two places): "not yet independently audited" and
   "`PPolySanity.lean` (likewise), `Khrapchenko.lean` and the Python
   formula-size check have had no independent review" (stale after this
   report).** This audit covers the two Lean files. The Python script was
   read and re-run and its model compared with the Lean one, but its search
   completeness was not audited.

7. **README row (accurate).** "any De Morgan formula for the parity of `n`
   variables has at least `n²` leaves" is what is proved. "Beyond a quadratic
   bound" in the last column is fine.

8. **Lean header: "which checks the inequality below numerically for at most
   three variables" (accurate).** The script supports 1 to 3 variables; the
   recorded run is for 3.

## B. `PPolySanity.lean`

### Exact statements (from `#check` in scratch)

```lean
exists_not_inPPoly : ∃ L, ¬InPPoly L
inPPoly_lenLang : ∀ (S : Set ℕ), InPPoly (lenLang S)
lenLang_injective : Function.Injective lenLang
not_countable_inPPoly : ¬{L | InPPoly L}.Countable
exists_inPPoly_not_inP : ∃ L, InPPoly L ∧ ¬InP L
inPPoly_iff_lists : ∀ {L : Language Bool}, InPPoly L ↔
  ∃ q, ∀ (n : ℕ), ∃ s ≤ Polynomial.eval n q, ∃ c,
    ∀ (w : List Bool) (h : w.length = n),
      (c.eval fun i => w.get (Fin.cast ⋯ i)) = true ↔ w ∈ L
ofFn_surjective_length : ∀ (n : ℕ) (w : List Bool), w.length = n ↔ ∃ x, List.ofFn x = w
ofFn_injective_bits : ∀ (n : ℕ), Function.Injective List.ofFn
exists_poly_le_shannon : ∀ (q : Polynomial ℕ), ∃ n, 1 ≤ n ∧ 4 * n * Polynomial.eval n q ≤ 2 ^ n
```

`#print InPPoly` and `#print InP` confirm these are the definitions of
`PPoly.lean` and `Statement.lean` (the file defines no class of its own; its
only definitions are `sliceLang` and `lenLang`, both plain set
comprehensions: `lenLang S = {w | w.length ∈ S}`).

### Review

- `exists_not_inPPoly`: for each `n ≥ 1` choose (by `Classical.choice`) a
  function needing more than `2^n/(4n)` gates (`exists_function_requiring_size`
  from `Circuits.lean`), glue the slices, and for a given polynomial `q` pick
  `n ≥ 1` with `4·n·q(n) ≤ 2^n`. The slice at `n = 0` is irrelevant because
  the `n` used is at least 1. Correct. The language is not explicit, and the
  docstring says so.
- `inPPoly_lenLang`: uses the constant circuit of size 1 for each length,
  with `q = 1`. Correct for arbitrary (including undecidable) `S`.
- `not_countable_inPPoly`: `lenLang` is injective and lands in P/poly, and
  `Set ℕ` is uncountable (Cantor). Correct.
- `exists_inPPoly_not_inP`: from `countable_inP` (`NotAllInP.lean`). Correct;
  again not explicit.
- `inPPoly_iff_lists`, `ofFn_surjective_length`, `ofFn_injective_bits`:
  restatements confirming that `InPPoly` quantifies over every bitstring of
  each length exactly once. `ofFn_surjective_length` is an `iff`
  characterising lists of length `n`; the name undersells it, which is
  cosmetic.

### Document sentences

1. **`PROGRESS.md`: "`not_countable_inPPoly` and `exists_inPPoly_not_inP` (the
   inclusion P ⊆ P/poly is strict: every language determined by input length
   alone is in P/poly, and there are uncountably many)" (accurate, two small
   gaps in what is literally stated).** Strictness is the conjunction of
   `inPPoly_of_inP` (`PPoly.lean`) and `exists_inPPoly_not_inP`; no single
   theorem states it. "Every language determined by input length alone" is
   proved for languages of the form `lenLang S`; that every length-determined
   language has that form is immediate but not stated. Both are closed in
   Appendix A part D (`inP_ssubset_inPPoly`,
   `eq_lenLang_of_length_determined`). Suggested wording, valid with or
   without the port:
   > `inPPoly_lenLang`, `not_countable_inPPoly` and `exists_inPPoly_not_inP`
   > (the inclusion P ⊆ P/poly is strict: every language `{w | |w| ∈ S}` is
   > in P/poly, there are uncountably many of them, and only countably many
   > languages are in P; no explicit language in P/poly outside P is
   > exhibited).

2. **`PROGRESS.md`: "`exists_not_inPPoly` (some language has no
   polynomial-size circuits, so the class is not everything)" (accurate).**

3. **README row "Circuits meet machines (`PvsNpCertificates.PPoly`) … P/poly
   is strictly larger than P and is not all languages" (accurate; module
   attribution incomplete, informational).** Those two facts are in
   `PPolySanity`, not `PPoly`. Suggested first cell:
   "Circuits meet machines (`PvsNpCertificates.PPoly`, `PPolySanity`)".

4. **`LEAN_VERIFICATION.md` (accurate).** It lists `exists_not_inPPoly`,
   `not_countable_inPPoly`, `exists_inPPoly_not_inP` and `khrapchenko`,
   `parity_formula_size`, `exists_formula`; all exist with those names.

5. **`RESEARCH_DIRECTION.md` (accurate).** "Done on 2026-12-24 for
   Khrapchenko's quadratic formula bound for parity" and "Items 1 and 3 are
   complete" are supported.

## C. Theorems named in the documents and their axiom lines

| Theorem | Named in | `#print axioms` line in file | Axioms |
| --- | --- | --- | --- |
| `khrapchenko` | PROGRESS, LEAN_VERIFICATION | yes | standard three |
| `parity_formula_size` | PROGRESS, LEAN_VERIFICATION | yes | standard three |
| `exists_formula` | PROGRESS, LEAN_VERIFICATION | yes | standard three |
| `parity_two_formula` | PROGRESS | yes | standard three |
| `formula_zero_isEmpty` | Lean header only | yes | none |
| `parity_eq_true_iff` | Lean docstring only | yes | standard three |
| `exists_not_inPPoly` | PROGRESS, LEAN_VERIFICATION | yes | standard three |
| `not_countable_inPPoly` | PROGRESS, LEAN_VERIFICATION | yes | standard three |
| `exists_inPPoly_not_inP` | PROGRESS, LEAN_VERIFICATION | yes | standard three |
| `inPPoly_lenLang` | Lean header only | yes | standard three |
| `lenLang_injective` | not named in the four documents | yes | `propext`, `Quot.sound` |
| `inPPoly_iff_lists`, `ofFn_surjective_length` | Lean header only | yes | standard three; `propext`, `Quot.sound` |
| `exists_poly_le_shannon`, `eval_le_mul_pow`, `ofFn_mem_sliceLang` | not named in the four documents | yes | as recorded |
| `ofFn_injective_bits` | not named in the four documents (named in the earlier P/poly audit report) | **no** | `[propext, Quot.sound]` (scratch) |

"Standard three" is `propext`, `Classical.choice`, `Quot.sound`. Every
theorem named in the four documents has an explicit line. The one missing
line is for a one-line wrapper of `List.ofFn_injective`; add
`#print axioms ofFn_injective_bits` for completeness.

## Defects, by severity

| # | Severity | Where | Defect |
| --- | --- | --- | --- |
| 1 | Low-medium | `PROGRESS.md`, "What has not been done" | "No lower bound for any explicit function family has been proved or reproduced beyond three variables" is false since `parity_formula_size` |
| 2 | Low | `PROGRESS.md`, `Khrapchenko.lean` header | "cannot give more than a quadratic bound" is asserted without proof or a "not formalized" marker |
| 3 | Low | `Khrapchenko.lean` | Model has no constant leaves and the repository has no statement that this is harmless (it is; Appendix A) |
| 4 | Low | `PROGRESS.md` | "first lower bound for an explicit function" should name the model; "formal counterpart" is vague |
| 5 | Low | `PROGRESS.md` | Strictness of P ⊆ P/poly is described as proved by two theorems of `PPolySanity`; it also needs `inPPoly_of_inP`, and no single theorem states it |
| 6 | Informational | `PPolySanity.lean` | `ofFn_injective_bits` has no `#print axioms` line |
| 7 | Informational | README | P/poly row names only the `PPoly` module |
| 8 | Informational | `PROGRESS.md` | "not yet independently audited" lines become stale with this report |

No defect of medium or higher severity. No theorem is vacuous, misnamed or
weaker than its description.

## Unresolved step and next obligation

- Lean proves `9 ≤ L(parity₃) ≤ 10` (with Appendix A). Excluding 9 rests on
  the completeness of the Python search. The next concrete obligation, if the
  exact value is wanted in Lean, is a checkable certificate that no
  `Formula 3` with 9 leaves computes parity. A direct `decide` over all
  9-leaf formulas is not feasible as written; a level-by-level table of
  reachable truth tables (as in the script) with a proved closure lemma is
  the natural route. This matches candidate target 2 in the research
  direction.
- Port Appendix A (in the repository's `module` format; the scratch file uses
  plain `import` and was not tested under `module`/`@[expose] public
  section`), add its replay evidence, and update the sentences above.
- The Python script's search completeness remains unaudited.

## Appendix A: recommended additions (full source)

Compiled as one scratch file outside the repository with
`./formalization/lakew env lean <file>`: exit 0, no warnings, first attempt.
Recorded axiom output:

```
'PvsNpCertificates.parity_three_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.parity_one_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.Formula.size_pos' does not depend on any axioms
'PvsNpCertificates.edges_card_sq_le_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.FormulaC.simplify' depends on axioms: [propext, Quot.sound]
'PvsNpCertificates.parity_formulaC_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.exists_formulaC' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.eq_lenLang_of_length_determined' depends on axioms: [propext, Quot.sound]
'PvsNpCertificates.inP_ssubset_inPPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
```

What each part gives:

- **A.** `parity_three_formula`: the Python witness is a 10-leaf formula for
  three-variable parity, and every formula for it has at least 9 leaves.
  `parity_one_formula`, `Formula.size_pos`: small sanity facts.
- **B.** `edges_card_sq_le_sq_mul : (edges A B).card ^ 2 ≤ n ^ 2 * A.card * B.card`:
  the method's limit.
- **C.** `FormulaC` (constants allowed, constants cost 0),
  `FormulaC.simplify`, `parity_formulaC_size` (the `n²` bound with constants,
  all `n`), `exists_formulaC` (every function, including at `n = 0`).
- **D.** `eq_lenLang_of_length_determined`, `inP_ssubset_inPPoly`.

```lean
import PvsNpCertificates.Khrapchenko
import PvsNpCertificates.PPolySanity
import PvsNpCertificates.PPoly
import Mathlib.Tactic

namespace PvsNpCertificates

open Khrapchenko

/-! ### A. The Python witness for three-variable parity -/

/-- The witness printed in `research/formula_size_result.txt`:
`(x0 ∧ ((x1 ∧ x2) ∨ (¬x1 ∧ ¬x2))) ∨ (¬x0 ∧ ((x1 ∨ x2) ∧ (¬x1 ∨ ¬x2)))`. -/
def parityThreeWitness : Formula 3 :=
  .or (.and (.var 0) (.or (.and (.var 1) (.var 2)) (.and (.nvar 1) (.nvar 2))))
      (.and (.nvar 0) (.and (.or (.var 1) (.var 2)) (.or (.nvar 1) (.nvar 2))))

/-- Parity of three variables has a formula with 10 leaves, and every formula
for it has at least 9. Whether 9 is possible is not decided here. -/
theorem parity_three_formula :
    (∃ φ : Formula 3, φ.size = 10 ∧ ∀ x, φ.eval x = parity x) ∧
    ∀ φ : Formula 3, (∀ x, φ.eval x = parity x) → 9 ≤ φ.size :=
  ⟨⟨parityThreeWitness, rfl, by decide⟩, fun φ h => parity_formula_size 3 φ h⟩

/-- The bound is attained at `n = 1` too. -/
theorem parity_one_formula :
    ∃ φ : Formula 1, φ.size = 1 ∧ ∀ x, φ.eval x = parity x :=
  ⟨.var 0, rfl, by decide⟩

theorem Formula.size_pos {n : ℕ} (φ : Formula n) : 0 < φ.size := by
  induction φ with
  | var i => exact Nat.one_pos
  | nvar i => exact Nat.one_pos
  | and a b iha ihb => exact Nat.add_pos_left iha _
  | or a b iha ihb => exact Nat.add_pos_left iha _

/-! ### B. The method gives at most `n ^ 2` -/

theorem eq_flipAt_of_diffCount_one {n : ℕ} {a b : Fin n → Bool}
    (h : diffCount a b = 1) : ∃ i, b = flipAt a i := by
  have h' := h
  unfold diffCount at h'
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h'
  have hne : a i ≠ b i := by
    have : i ∈ Finset.univ.filter (fun i => a i ≠ b i) := by rw [hi]; simp
    simpa using this
  refine ⟨i, ?_⟩
  funext j
  by_cases hj : j = i
  · subst hj
    unfold flipAt
    rw [Function.update_self]
    revert hne
    cases a j <;> cases b j <;> simp
  · unfold flipAt
    rw [Function.update_of_ne hj]
    exact (eq_of_diffCount_one hne h j hj).symm

theorem edges_card_le_mul_left {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (edges A B).card ≤ A.card * n := by
  have hc : (A ×ˢ (Finset.univ : Finset (Fin n))).card = A.card * n := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (f := fun p : (Fin n → Bool) × Fin n => (p.1, flipAt p.1 p.2)))
  intro p hp
  obtain ⟨h1, _, h3⟩ := mem_edges.mp hp
  obtain ⟨i, hi⟩ := eq_flipAt_of_diffCount_one h3
  refine Finset.mem_image.mpr ⟨(p.1, i), Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩, ?_⟩
  exact Prod.ext rfl hi.symm

theorem edges_card_le_mul_right {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (edges A B).card ≤ B.card * n := by
  have hc : (B ×ˢ (Finset.univ : Finset (Fin n))).card = B.card * n := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (f := fun p : (Fin n → Bool) × Fin n => (flipAt p.1 p.2, p.1)))
  intro p hp
  obtain ⟨_, h2, h3⟩ := mem_edges.mp hp
  rw [diffCount_comm] at h3
  obtain ⟨i, hi⟩ := eq_flipAt_of_diffCount_one h3
  refine Finset.mem_image.mpr ⟨(p.2, i), Finset.mem_product.mpr ⟨h2, Finset.mem_univ _⟩, ?_⟩
  exact Prod.ext hi.symm rfl

/-- **The limit of Khrapchenko's measure.** For any sets `A`, `B` of inputs on
`n` variables, `|E(A,B)|² ≤ n² · |A| · |B|`. So the lower bound that
`khrapchenko` yields for a formula, `|E|² / (|A| · |B|)`, never exceeds `n²`,
whatever function and whatever sets are chosen. -/
theorem edges_card_sq_le_sq_mul {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (edges A B).card ^ 2 ≤ n ^ 2 * A.card * B.card := by
  calc (edges A B).card ^ 2 = (edges A B).card * (edges A B).card := sq _
    _ ≤ (A.card * n) * (B.card * n) :=
        Nat.mul_le_mul (edges_card_le_mul_left A B) (edges_card_le_mul_right A B)
    _ = n ^ 2 * A.card * B.card := by ring

/-! ### C. Constant leaves do not help -/

/-- De Morgan formulas with constant leaves allowed. -/
inductive FormulaC (n : ℕ) : Type
  | const (b : Bool) : FormulaC n
  | var (i : Fin n) : FormulaC n
  | nvar (i : Fin n) : FormulaC n
  | and (a b : FormulaC n) : FormulaC n
  | or (a b : FormulaC n) : FormulaC n

def FormulaC.eval {n : ℕ} : FormulaC n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .nvar i, x => !x i
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x

/-- Number of literal leaves; constant leaves are free (the measure most
favourable to an upper bound, hence the strongest lower-bound statement). -/
def FormulaC.size {n : ℕ} : FormulaC n → ℕ
  | .const _ => 0
  | .var _ => 1
  | .nvar _ => 1
  | .and a b => a.size + b.size
  | .or a b => a.size + b.size

/-- Constants can be simplified away: a formula with constants either computes
a constant function or is equivalent to a constant-free formula with no more
literal leaves. -/
theorem FormulaC.simplify {n : ℕ} (φ : FormulaC n) :
    (∃ b, ∀ x, φ.eval x = b) ∨
    ∃ ψ : Formula n, ψ.size ≤ φ.size ∧ ∀ x, ψ.eval x = φ.eval x := by
  induction φ with
  | const b => exact Or.inl ⟨b, fun _ => rfl⟩
  | var i => exact Or.inr ⟨.var i, le_rfl, fun _ => rfl⟩
  | nvar i => exact Or.inr ⟨.nvar i, le_rfl, fun _ => rfl⟩
  | and a b iha ihb =>
    rcases iha with ⟨ba, ha⟩ | ⟨ψa, hsa, ha⟩
    · cases ba
      · exact Or.inl ⟨false, fun x => by simp [FormulaC.eval, ha x]⟩
      · rcases ihb with ⟨bb, hb⟩ | ⟨ψb, hsb, hb⟩
        · exact Or.inl ⟨bb, fun x => by simp [FormulaC.eval, ha x, hb x]⟩
        · exact Or.inr ⟨ψb, by simp only [FormulaC.size]; omega,
            fun x => by simp [FormulaC.eval, ha x, hb x]⟩
    · rcases ihb with ⟨bb, hb⟩ | ⟨ψb, hsb, hb⟩
      · cases bb
        · exact Or.inl ⟨false, fun x => by simp [FormulaC.eval, hb x]⟩
        · exact Or.inr ⟨ψa, by simp only [FormulaC.size]; omega,
            fun x => by simp [FormulaC.eval, ha x, hb x]⟩
      · exact Or.inr ⟨.and ψa ψb, by simp only [FormulaC.size, Formula.size]; omega,
          fun x => by simp [FormulaC.eval, Formula.eval, ha x, hb x]⟩
  | or a b iha ihb =>
    rcases iha with ⟨ba, ha⟩ | ⟨ψa, hsa, ha⟩
    · cases ba
      · rcases ihb with ⟨bb, hb⟩ | ⟨ψb, hsb, hb⟩
        · exact Or.inl ⟨bb, fun x => by simp [FormulaC.eval, ha x, hb x]⟩
        · exact Or.inr ⟨ψb, by simp only [FormulaC.size]; omega,
            fun x => by simp [FormulaC.eval, ha x, hb x]⟩
      · exact Or.inl ⟨true, fun x => by simp [FormulaC.eval, ha x]⟩
    · rcases ihb with ⟨bb, hb⟩ | ⟨ψb, hsb, hb⟩
      · cases bb
        · exact Or.inr ⟨ψa, by simp only [FormulaC.size]; omega,
            fun x => by simp [FormulaC.eval, ha x, hb x]⟩
        · exact Or.inl ⟨true, fun x => by simp [FormulaC.eval, hb x]⟩
      · exact Or.inr ⟨.or ψa ψb, by simp only [FormulaC.size, Formula.size]; omega,
          fun x => by simp [FormulaC.eval, Formula.eval, ha x, hb x]⟩

/-- Khrapchenko's bound for parity, for formulas that may use constants, for
every `n` including `0`. -/
theorem parity_formulaC_size (n : ℕ) (φ : FormulaC n)
    (h : ∀ x, φ.eval x = parity x) : n ^ 2 ≤ φ.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases φ.simplify with ⟨b, hb⟩ | ⟨ψ, hs, hψ⟩
  · exfalso
    have h0 := (h (fun _ => false)).symm.trans (hb _)
    have h1 := (h (flipAt (fun _ => false) ⟨0, hn⟩)).symm.trans (hb _)
    rw [parity_flipAt, h0] at h1
    cases b <;> simp at h1
  · exact le_trans (parity_formula_size n ψ fun x => (hψ x).trans (h x)) hs

/-- With constants every function has a formula, including at `n = 0`. -/
theorem exists_formulaC {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ φ : FormulaC n, ∀ x, φ.eval x = f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨.const (f Fin.elim0), fun x => ?_⟩
    have : x = Fin.elim0 := Subsingleton.elim _ _
    rw [this]; rfl
  · obtain ⟨ψ, hψ⟩ := exists_formula hn f
    have emb : ∀ χ : Formula n, ∃ φ : FormulaC n, ∀ x, φ.eval x = χ.eval x := by
      intro χ
      induction χ with
      | var i => exact ⟨.var i, fun _ => rfl⟩
      | nvar i => exact ⟨.nvar i, fun _ => rfl⟩
      | and a b iha ihb =>
        obtain ⟨a', ha⟩ := iha; obtain ⟨b', hb⟩ := ihb
        exact ⟨.and a' b', fun x => by simp [FormulaC.eval, Formula.eval, ha x, hb x]⟩
      | or a b iha ihb =>
        obtain ⟨a', ha⟩ := iha; obtain ⟨b', hb⟩ := ihb
        exact ⟨.or a' b', fun x => by simp [FormulaC.eval, Formula.eval, ha x, hb x]⟩
    obtain ⟨φ, hφ⟩ := emb ψ
    exact ⟨φ, fun x => (hφ x).trans (hψ x)⟩

/-! ### D. P/poly: strict inclusion stated in one theorem -/

/-- Every language determined by input length is some `lenLang S`. -/
theorem eq_lenLang_of_length_determined (L : Language Bool)
    (h : ∀ v w : List Bool, v.length = w.length → (v ∈ L ↔ w ∈ L)) :
    ∃ S : Set ℕ, L = lenLang S := by
  refine ⟨{n | List.replicate n false ∈ L}, ?_⟩
  ext w
  exact h w (List.replicate w.length false) (by simp)

/-- P is strictly contained in P/poly, as one statement. -/
theorem inP_ssubset_inPPoly :
    {L : Language Bool | InP L} ⊂ {L : Language Bool | InPPoly L} := by
  refine ⟨fun L hL => inPPoly_of_inP hL, fun hsub => ?_⟩
  obtain ⟨L, hL, hnot⟩ := exists_inPPoly_not_inP
  exact hnot (hsub hL)

#print axioms parity_three_formula
#print axioms parity_one_formula
#print axioms Formula.size_pos
#print axioms edges_card_sq_le_sq_mul
#print axioms FormulaC.simplify
#print axioms parity_formulaC_size
#print axioms exists_formulaC
#print axioms eq_lenLang_of_length_determined
#print axioms inP_ssubset_inPPoly

end PvsNpCertificates
```

## Appendix B: scratch checks (full source)

Compiled the same way: exit 0, no warnings. Its `#check`/`#print` output is
quoted in the sections above.

```lean
import PvsNpCertificates.Khrapchenko
import PvsNpCertificates.PPolySanity
import Mathlib.Tactic
import Mathlib.InformationTheory.Hamming

open PvsNpCertificates

#check @khrapchenko
#check @parity_formula_size
#check @exists_formula
#check @formula_zero_isEmpty
#check @parity_two_formula
#check @parity_eq_true_iff
#print Formula
#print Formula.eval
#print Formula.size
#print diffCount
#print edges
#print weight
#print parity
#print flipAt

#check @exists_not_inPPoly
#check @inPPoly_lenLang
#check @lenLang_injective
#check @not_countable_inPPoly
#check @exists_inPPoly_not_inP
#check @inPPoly_iff_lists
#check @ofFn_surjective_length
#check @ofFn_injective_bits
#check @exists_poly_le_shannon
#print InPPoly
#print InP
#print lenLang
#print sliceLang
#print axioms ofFn_injective_bits
#print axioms inPPoly_of_inP
#print axioms countable_inP
#print axioms exists_function_requiring_size

-- parity is XOR of the bits
example : ∀ x : Fin 0 → Bool, parity x = false := by decide
example : ∀ x : Fin 1 → Bool, parity x = x 0 := by decide
example : ∀ x : Fin 2 → Bool, parity x = xor (x 0) (x 1) := by decide
example : ∀ x : Fin 3 → Bool, parity x = xor (xor (x 0) (x 1)) (x 2) := by decide
example : ∀ x : Fin 4 → Bool, parity x = xor (xor (xor (x 0) (x 1)) (x 2)) (x 3) := by decide

-- diffCount is Mathlib's Hamming distance
example {n : ℕ} (a b : Fin n → Bool) : diffCount a b = hammingDist a b := rfl

-- the 2-variable witness
example : (Formula.or (.and (.var 0) (.nvar 1)) (.and (.nvar 0) (.var 1)) : Formula 2).size = 4 := rfl
example : ∀ x : Fin 2 → Bool,
    (Formula.or (.and (.var 0) (.nvar 1)) (.and (.nvar 0) (.var 1)) : Formula 2).eval x
      = xor (x 0) (x 1) := by decide
-- size 1 at n = 1
example : ∃ φ : Formula 1, φ.size = 1 ∧ ∀ x, φ.eval x = parity x := ⟨.var 0, rfl, by decide⟩
-- instances of the bound
example (φ : Formula 3) (h : ∀ x, φ.eval x = parity x) : 9 ≤ φ.size := parity_formula_size 3 φ h
example (φ : Formula 2) (h : ∀ x, φ.eval x = parity x) : 4 ≤ φ.size := parity_formula_size 2 φ h
```
