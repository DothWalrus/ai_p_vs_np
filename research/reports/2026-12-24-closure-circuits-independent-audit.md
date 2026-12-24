# Independent audit of `Circuits.lean` (with `Counting.lean`) and `Closure.lean`

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:
[`Circuits.lean`](../../formalization/PvsNpCertificates/Circuits.lean),
[`Counting.lean`](../../formalization/PvsNpCertificates/Counting.lean) and
[`Closure.lean`](../../formalization/PvsNpCertificates/Closure.lean), and their
descriptions in [`docs/PROGRESS.md`](../../docs/PROGRESS.md),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md),
[`docs/RESEARCH_DIRECTION.md`](../../docs/RESEARCH_DIRECTION.md) and
[`README.md`](../../README.md). `Statement.lean`, `Composition.lean` and
`Complement.lean` were audited earlier and are used here only as given.
`Universal*.lean` files being written concurrently were not read.

## Plain-language summary

The Lean kernel has accepted these files. This audit asked what the kernel
cannot: do the definitions mean what a complexity theorist would expect, does
each theorem say what the documents say, is anything true for a trivial
reason, and are there hidden holes.

Outcome:

- **No hole, added axiom, weakened option or redefined notation in either
  file.** Both recompile without warnings and reproduce the recorded evidence
  byte for byte. Every theorem named in the documents has an explicit axiom
  line reporting only `propext`, `Classical.choice`, `Quot.sound` (or fewer).
- **The circuit definition is an acceptable one** (fan-in at most 2 over
  {AND, OR, NOT}, unbounded fan-out, size = all gates including input and
  constant gates). Evaluation was tested on examples and behaves correctly.
- **One real gap in `Circuits.lean` (medium-low).** The repository contains no
  theorem that every Boolean function has a circuit. Without it, "some
  function needs more than k gates" (formally: every circuit for it has more
  than k gates) would also be true of a function with no circuit at all. The
  model is in fact complete: I proved this in a scratch file, kernel-checked,
  and the source is in Appendix A for adding to the repository. So the
  intended reading is correct, but today it rests on a lemma the repository
  does not contain.
- **The 6-input instance is weaker than a trivial bound (low).** Because
  input gates count, any function that depends on all `n` inputs needs at
  least `2n − 1` gates (11 for `n = 6`), by a three-line written argument.
  "Some 6-input function needs at least 9 gates" is true but says nothing.
  The closed form `2^n / (4n)` passes `2n − 1` only from `n = 10`.
- **`Closure.lean` states what the documents say.** `InCoNP` is textbook
  coNP. The lattice symbols `⊓`/`⊔` are intersection and union. The five
  machine combinators have the types their names suggest. The author's
  diagnosis about over-long certificates is correct, and it is not a weakness
  of the definition of `InNP`: `inNP_strict` shows the definition is robust.
  I kernel-checked an example of the failure and an equivalent form of `InNP`
  (Appendix B).
- **A few sentences are loose** (listed below with replacements). The only
  factual slip is that `PROGRESS.md` credits "P ⊆ NP ∩ coNP" to
  `inCoNP_of_inP`; that theorem gives P ⊆ coNP, and the intersection is
  `inNP_and_inCoNP_of_inP`.

Nothing here bears on whether P = NP.

## Method and what was run

Read-only on the repository; this report is the only file created in it.
Scratch files were compiled outside the repository with the pinned Lean
(v4.35.0) through `./formalization/lakew env lean <file>`.

- Read `Circuits.lean`, `Counting.lean`, `Statement.lean`, `Complement.lean`
  in full; in `Closure.lean` every definition and statement, the machine
  programs, and the final section (from `horner` on) line by line; the machine
  simulation proofs (about 2000 lines) were not reviewed line by line and rest
  on the kernel check. Read Mathlib's `FinTM2`, `initList`, `haltList`,
  `idComputer`.
- Recompiled `Circuits.lean`, `Closure.lean`, `Counting.lean`. Each exits 0
  with no warning; output is byte-identical to
  [`replay-Circuits.txt`](../../formalization/evidence/replay-Circuits.txt),
  [`replay-Closure.txt`](../../formalization/evidence/replay-Closure.txt),
  [`replay-Counting.txt`](../../formalization/evidence/replay-Counting.txt).
- Searched the three files for `sorry`, `admit`, `axiom`, `native_decide`,
  `unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`,
  `ofReduceBool`, `trustCompiler`, `macro`, `elab`, `syntax`, `notation`,
  `infix`/`prefix`/`postfix`, `run_cmd`, `#eval`, `initialize`, `partial`,
  `deriving`, `local`, `scoped`, `instance`, `attribute`, `private`.
- Three scratch files: `#check`/`#print` of every documented declaration,
  evaluation tests, the completeness proof, robustness lemmas, numeric checks.
  All compile with no error or warning; every scratch theorem reports only the
  three standard axioms.

Not done: `lakew build`, the replay script, line-by-line review of the
simulation proofs.

## A. `Circuits.lean` and `Counting.lean`

Statements, copied from `#check`/`#print` output:

```
inductive Gate (n i : ℕ) : Type
  input : Fin n → Gate n i | const : Bool → Gate n i | not : Fin i → Gate n i
  and : Fin i → Fin i → Gate n i | or : Fin i → Fin i → Gate n i
@[reducible] def Circuit : ℕ → ℕ → Type := fun n s => (i : Fin s) → Gate n ↑i
Circuit.wire : Circuit n s → (Fin n → Bool) → (i : ℕ) → i < s → Bool
Circuit.eval : Circuit n s → (Fin n → Bool) → Bool
def ComputedBySize   n s f : Prop := ∃ c : Circuit n s, c.eval = f
def ComputedBySizeLE n s f : Prop := ∃ t ≤ s, ComputedBySize n t f
def circuitCountBound n s : ℕ := (n + 2 + s + 2 * s ^ 2) ^ s
card_boolean_functions : ∀ n, Fintype.card ((Fin n → Bool) → Bool) = 2 ^ 2 ^ n
exists_undescribed_function : ∀ n m (describe : Fin m → (Fin n → Bool) → Bool),
  m < 2 ^ 2 ^ n → ∃ f, ∀ d, describe d ≠ f
card_gate : ∀ n i, Fintype.card (Gate n i) = n + 2 + i + 2 * i ^ 2
card_circuit : ∀ n s, Fintype.card (Circuit n s) = ∏ i : Fin s, (n + 2 + ↑i + 2 * ↑i ^ 2)
card_circuit_le : ∀ n s, Fintype.card (Circuit n s) ≤ circuitCountBound n s
computedBySizeLE_iff : ComputedBySizeLE n s f ↔ ComputedBySize n s f
shannon_lower_bound : ∀ n s, circuitCountBound n s < 2 ^ 2 ^ n → ∃ f, ¬ComputedBySizeLE n s f
shannon_lower_bound_closed : ∀ n s, 1 ≤ n → 4 * n * s ≤ 2 ^ n → ∃ f, ¬ComputedBySizeLE n s f
exists_function_requiring_size : ∀ n, 1 ≤ n → ∃ f, ∀ s, ComputedBySizeLE n s f → 2 ^ n / (4 * n) < s
exists_six_input_function_requiring_nine_gates : ∃ f, ¬ComputedBySizeLE 6 8 f
exists_ten_input_function_requiring_76_gates : ∃ f, ¬ComputedBySizeLE 10 75 f
```

These match the documents. `2 ^ n / (4 * n)` is natural-number division, as
`PROGRESS.md` says.

### Is `Circuit n s` an acceptable definition? Yes

- A circuit is a function assigning to each position `i < s` a gate whose
  wire arguments have type `Fin i`, so gate `i` can only read wires `< i`.
  This is the standard straight-line-program presentation of a Boolean
  circuit (a DAG in topological order). Fan-in is 1 for NOT and 2 for AND/OR;
  the two arguments may coincide. Fan-out is unbounded: nothing limits how
  many later gates read a wire (tested below). There is one output, the last
  gate. Gates that the output does not depend on are allowed and counted.
- Differences from other textbook conventions, all harmless for a lower
  bound of this shape but worth stating: (i) **input and constant gates count
  towards size**; many texts count only AND/OR/NOT gates, or only binary
  gates. A circuit with `S` non-input gates in the usual measure becomes one
  of size at most `S + n + 2` here, so in the usual measure the theorem gives
  "more than `2^n/(4n) − n − 2`". (ii) NOT gates count. (iii) The basis is
  {AND, OR, NOT}, not all 16 binary functions. (iv) The empty circuit
  (`s = 0`) outputs `false`; this is a convention, used only so that
  `ComputedBySize.mono` holds from size 0.
- `Circuit.wire` is by well-founded recursion on the wire index and
  `Circuit.eval` reads wire `s − 1`. Tests in scratch (kernel-checked): the
  empty circuit evaluates to `false`; a 6-gate circuit
  `in0, in1, OR(0,1), AND(0,1), NOT 3, AND(2,4)` evaluates to `xor (x 0) (x 1)`
  on every input; `in0, NOT 0, AND(0,1)` (wire 0 read twice) computes the
  constant `false`. The file's own checks cover a projection, a constant and
  a 3-gate AND. `Circuit.wire` and `Circuit.eval` depend on no axioms.
- `card_gate`/`card_circuit` count the right type: `Circuit n s` itself, that
  is, syntactically distinct programs, which is what the pigeonhole argument
  needs (it over-counts functions, which is the safe direction). The count
  `n + 2 + i + 2i²` is `n` inputs, 2 constants, `i` NOTs, `i²` ANDs, `i²`
  ORs. The anonymous `instance : Fintype (Gate n i)` (through an explicit
  equivalence with a sum type) is the only instance declared; since `Fintype`
  is a subsingleton it cannot change the value of `Fintype.card`, and
  `shannon_lower_bound` and everything after it do not mention it.

### Defect C1 (medium-low): no theorem that every function has a circuit

`exists_function_requiring_size` says: there is `f` such that every size `s`
with `ComputedBySizeLE n s f` satisfies `2^n/(4n) < s`. The documents read
this as "`f` needs more than `2^n/(4n)` gates". That reading presupposes `f`
has a circuit of some size. Searching the repository, no theorem states this:
the only positive results are a projection, a constant, a two-input AND and
monotonicity in `s`. As written, the theorem would be satisfied vacuously by
any function with no circuit in the model. `PROGRESS.md` says "There is no
matching upper bound", which is honest about quantitative bounds but does not
tell the reader that even existence is unproved.

The model is complete. Kernel-checked in scratch (Appendix A, standard three
axioms):

```lean
theorem exists_computedBySize (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ s, ComputedBySize n s f
theorem exists_function_with_large_min_size (n : ℕ) (hn : 1 ≤ n) :
    ∃ (f : (Fin n → Bool) → Bool) (s : ℕ), 2 ^ n / (4 * n) < s ∧
      ComputedBySize n s f ∧ ∀ t, t < s → ¬ ComputedBySize n t f
```

The proof builds the disjunctive normal form by appending gates to an
existing circuit (no circuit concatenation is needed). It gives no size
bound; the DNF it builds has roughly `n · 2^n` gates, far from the
`(1 + o(1)) 2^n / n` of Lupanov's theorem. **Recommendation: add both lemmas
with axiom lines.** The second is the non-vacuous form the prose describes: a
function whose minimum circuit size exists and exceeds `2^n/(4n)`.

### Observation C2 (low): the 6-input instance is below a trivial bound

Because input gates count, a function that depends on all `n` variables needs
at least `2n − 1` gates: the gates the output depends on include an input
gate for each variable; every such gate except the output feeds another, so
there are at least `N − 1` wires among `N` gates, and at most `2(N − n)`
since input gates have no incoming wire and others at most two; hence
`N ≥ 2n − 1`. (Written argument, not formalized.) For `n = 6` this is 11, so
`exists_six_input_function_requiring_nine_gates` (at least 9) is weaker than
what AND of six inputs trivially needs. The docstring's qualifier "8 is the
largest size certified by `circuitCountBound` at `n = 6`" is accurate
(checked: the hypothesis fails at `s = 9`), but the exact count
`card_circuit` already certifies more. Kernel-checked in scratch:

```lean
theorem six_eleven : ∃ f : (Fin 6 → Bool) → Bool, ¬ ComputedBySizeLE 6 11 f
```

(the exact product is below `2^64` at `s = 11` and not at `s = 12`), which is
still only one above the trivial 11. The 10-input instance is informative:
76 against a trivial 19. The closed form `2^n/(4n)` equals 0 for `n ≤ 3`, 1
for `n = 4`, 2 for `n = 6`, 14 for `n = 9`, 25 for `n = 10`; it exceeds
`2n − 1` exactly from `n = 10` on. "For every `n ≥ 1`" is true but has
content only for `n ≥ 10`.

### Observation C3 (low): comparison with the true Shannon bound

Shannon's theorem (with Lupanov's matching upper bound) says almost every
function of `n` variables has circuit size `(1 + o(1)) · 2^n / n` over the
full binary basis. The repository proves: existence of one hard function (not
"almost all"), constant `1/4` instead of `1`, in a size measure that also
counts input, constant and NOT gates. In this model a careful version of the
same count gives about `2^n / (2n)`, and about `2^n / n` after dividing out
reorderings of gates; the 4 comes from bounding the base by `(2^n)^2`.
`PROGRESS.md`'s "The constant 4 is convenient, not optimal" is fair. Calling
the result "Shannon's counting lower bound" is fair provided "existence
only" is said; the documents say "nonconstructive" and "exhibits no hard
function", which is not quite the same point.

Other checks, no defect:

- The hypothesis `1 ≤ n` in `shannon_lower_bound_closed` is needed: at
  `n = 0` the hypothesis `4·n·s ≤ 2^n` holds for every `s`, yet both
  functions of zero inputs have size-1 circuits (kernel-checked in scratch).
- `computedBySizeLE_iff` is correct and its padding step (`AND` of the last
  wire with itself, or `const false` from the empty circuit) is why the
  empty-circuit convention matters.
- `Counting.lean` is two short theorems whose statements are exactly as
  documented; `describe` is an arbitrary function, so the pigeonhole step
  cannot hide an assumption about circuits.

## B. `Closure.lean`

Statements, copied from `#check`/`#print` output:

```
def InCoNP : Language Bool → Prop := fun L => InNP (complement L)
def complement : Language Bool → Language Bool := fun L => {x | x ∉ L}   -- Complement.lean
complement_complement : ∀ L, complement (complement L) = L
inCoNP_of_inP : InP L → InCoNP L
inNP_and_inCoNP_of_inP : InP L → InNP L ∧ InCoNP L
inCoNP_complement_iff : ∀ L, InCoNP (complement L) ↔ InNP L
inNP_iff_inCoNP_of_pEqNP : PEqNP → ∀ L, InNP L ↔ InCoNP L
inCoNP_iff_inP_of_pEqNP : PEqNP → ∀ L, InCoNP L ↔ InP L
pNeNP_of_inNP_ne_inCoNP : ¬(InNP L ↔ InCoNP L) → PNeNP
mem_inf_iff : ∀ A B x, x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B
mem_sup_iff : ∀ A B x, x ∈ A ⊔ B ↔ x ∈ A ∨ x ∈ B
inP_inf : InP A → InP B → InP (A ⊓ B)        inP_sup : InP A → InP B → InP (A ⊔ B)
inNP_inf : InNP A → InNP B → InNP (A ⊓ B)    inNP_sup : InNP A → InNP B → InNP (A ⊔ B)
inNP_strict : InNP L → ∃ verify p,
  Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify) ∧
  (∀ x, x ∈ L ↔ ∃ c, c.length ≤ Polynomial.eval x.length p ∧ verify (x, c) = true) ∧
  ∀ x c, verify (x, c) = true → c.length ≤ Polynomial.eval x.length p
inNP_of_reducible : PolyTimeReducible A B → InNP B → InNP A
npComplete_of_reducible : NPComplete B → PolyTimeReducible B C → InNP C → NPComplete C
npComplete_reducible : NPComplete B → NPComplete C → PolyTimeReducible B C ∧ PolyTimeReducible C B
inCoNP_of_reducible : PolyTimeReducible A B → InCoNP B → InCoNP A
lenLe_computable : ∀ p : Polynomial ℕ, Nonempty (TM2ComputableInPolyTime encodePair encodeBool
  fun yc => decide (yc.2.length ≤ Polynomial.eval yc.1.length p))
reduction_length : ∀ (R : TM2ComputableInPolyTime encodeBits encodeBits r) x,
  (r x).length ≤ x.length + Composition.pushBound R.tm * Polynomial.eval x.length R.time
anyComputableInPolyTime : [Fintype αΓ] → (ea : α → List αΓ) → (pred : αΓ → Bool) →
  TM2ComputableInPolyTime ea encodeBool fun a => (ea a).any pred
bothComputableInPolyTime : (op : Bool → Bool → Bool) → TM2ComputableInPolyTime ea encodeBool f →
  TM2ComputableInPolyTime ea encodeBool g → TM2ComputableInPolyTime ea encodeBool fun a => op (f a) (g a)
pairMapComputableInPolyTime : TM2ComputableInPolyTime encodeBits encodeBits r →
  TM2ComputableInPolyTime encodePair encodePair fun xc => (r xc.1, xc.2)
ceilDivComputableInPolyTime : (a : ℕ) → TM2ComputableInPolyTime encodePair encodePair fun yc =>
  (yc.1, List.replicate (Closure.cdiv yc.1.length (yc.2.length - a)) false)
selComputableInPolyTime : (b : Bool) → TM2ComputableInPolyTime encodePair encodePair fun xc =>
  (xc.1, Closure.selCert b xc.2)
```

`InNP`, `InP`, `PEqNP`, `PNeNP`, `PolyTimeReducible`, `NPHard`, `NPComplete`
are the audited ones from `Statement.lean` and `Composition.lean`; the file
defines no variant of them.

### coNP

- **`InCoNP` is textbook coNP**: the complement is in NP, with the complement
  taken in the set of all bitstrings. There are no ill-formed instances to
  worry about, since every `List Bool` is an instance. `complement L = Lᶜ`
  holds by `rfl`. The usual "for all certificates" form is equivalent;
  kernel-checked in scratch as `inCoNP_iff_forall` (Appendix B): `InCoNP L`
  iff there are a polynomial-time `verify` and `p` with
  `x ∈ L ↔ ∀ c, |c| ≤ p(|x|) → verify (x, c) = false`.
- `inNP_iff_inCoNP_of_pEqNP` is "P = NP ⇒ NP = coNP" stated languagewise.
  **`pNeNP_of_inNP_ne_inCoNP` is correctly its contrapositive**: a single
  language on which NP and coNP membership differ yields `PNeNP`, and "NP ≠
  coNP" as classes means exactly that such a language exists. The class-level
  forms follow in one line each (scratch, Appendix B):
  `PEqNP → {L | InNP L} = {L | InCoNP L}` and
  `{L | InNP L} ≠ {L | InCoNP L} → PNeNP`. The proofs use only `inP_complement`
  and `inP_imp_inNP`, as in textbooks. `inCoNP_iff_inP_of_pEqNP` (P = NP ⇒
  coNP = P) is as named.
- All of these are implications from `PEqNP` or to `PNeNP`; none asserts
  either.

### `⊓` and `⊔` on `Language Bool`

`Language Bool` is `Set (List Bool)` with Mathlib's lattice structure
transferred from sets. Confirmed independently in scratch, all by `rfl`:
`A ⊓ B = {x | x ∈ A ∧ x ∈ B}`, `A ⊔ B = {x | x ∈ A ∨ x ∈ B}`, the meet and
join equal set intersection and union, and `A ⊔ B = A + B` (Mathlib's
language union). The file's `mem_inf_iff`/`mem_sup_iff` are `Iff.rfl`. No
notation is redefined. So `inP_inf`, `inP_sup`, `inNP_inf`, `inNP_sup` are
closure under intersection and union, as documented.

### The machine combinators

Each is a `noncomputable def` whose type states the function computed; the
`outputsFun` field is a proof that the machine produces exactly that function
on every input within the stated polynomial, so the kernel check covers
"computes the function its type states". Points checked by reading:

- `anyComputableInPolyTime`: `(ea a).any pred` for an arbitrary encoding with
  finite alphabet; time `X + 1`.
- `bothComputableInPolyTime`: `op (f a) (g a)` for an arbitrary Boolean `op`
  and two deciders with the same input encoding; no extra hypotheses. Time
  `p_f + p_g + 2X + 4`.
- `pairMapComputableInPolyTime`: `(x, c) ↦ (r x, c)` on tagged pairs.
- `ceilDivComputableInPolyTime a`: `(y, c) ↦ (y, 0^k)` with
  `k = cdiv |y| (|c| − a)`, where `cdiv n m = ⌈m / max n 1⌉` and the
  subtraction is truncated. For `|y| ≥ 1` this is the ceiling of
  `(|c| − a)/|y|` (checked in scratch: `cdiv n m = (m + n − 1)/n` for
  `n > 0`; `cdiv 3 7 = 3`, `cdiv 0 5 = 5`). The docstring on the definition
  ("ceiling-divide it by the instance length") omits the `max n 1` and
  truncation conventions; the docstring of `cdiv` has them.
- `selComputableInPolyTime b`: `(x, c) ↦ (x, selCert b c)`; `selCert` reads
  (flag, value) pairs and keeps values with flag `b`, dropping a trailing odd
  bit (checked on examples by `decide`).
- `lenLe_computable p`: the Boolean test `|c| ≤ p(|y|)` for any
  `p : Polynomial ℕ`, polynomial time in the length of the encoded pair,
  that is in `|y| + |c|`. It is obtained by Horner's scheme from the
  combinators above; `lenChk_cons` and `horner_step` are the (kernel-checked)
  arithmetic behind it.

The user-facing documents describe none of the five combinators beyond naming
`lenLe_computable`, and what they say about it is accurate. The file header's
one-line descriptions are accurate up to the `max n 1` convention.

### One stack as both input and output (`k₀ = k₁`)

`pmTM`, `cdTM` and `selTM` use a single "io" stack for input and output.
Mathlib's `initList tm s` puts `s` on stack `k₀` and `[]` on every other
stack; `haltList tm s` requires `s` on stack `k₁`, `[]` on every other stack,
label `none`, state reset. Both are defined by a case split `k = k₀`
(resp. `k = k₁`) and nothing requires `k₀ ≠ k₁`. With `k₀ = k₁` the machine
simply starts with the input on the stack where the output must end up.
Mathlib's own `idComputer` has one stack serving as both. This is legitimate:

- It does not weaken any stated result. The most a shared stack saves is
  copying the input to the output, which a machine with separate stacks does
  in linear time through a scratch stack. A decider must still leave exactly
  `[b]`, so it has to pop the whole input.
- `InP`/`InNP` quantify over all `FinTM2` machines, shared stack or not, and
  `Equivalence.lean` proves those classes equal the single-tape ones for all
  such machines; `compComputableInPolyTime` and `output_length` are proved
  for arbitrary `k₀`, `k₁` (the latter accounts for the input already being
  on the output stack: `|out| ≤ |inp| + pushBound · steps`).

### `inNP_strict` and the "naive argument": the diagnosis is right

`InNP L` says: there are a polynomial-time `V` and a polynomial `p` with
`x ∈ L ↔ ∃ c, |c| ≤ p(|x|) ∧ V (x, c) = true`. The bound sits in the
quantifier, not in `V`. So for `x ∉ L` the definition forces `V` to reject
every certificate of length at most `p(|x|)` and says nothing about longer
ones.

The naive proof of `inNP_of_reducible` takes `V'(x, c) = V(r x, c)` and a new
bound `p'(n) = p(n + k·t(n))`, where `n + k·t(n)` bounds `|r x|`. Forward
direction: `x ∈ A ⇒ r x ∈ B ⇒` some `c` with `|c| ≤ p(|r x|) ≤ p'(|x|)` is
accepted. Fine. **Backward direction breaks**: from `|c| ≤ p'(|x|)` and
`V(r x, c) = true` one needs `r x ∈ B`, which the definition gives only if
`|c| ≤ p(|r x|)`. But `p'(|x|)` is a bound in terms of `|x|` and can exceed
`p(|r x|)` whenever `r x` is shorter than its worst-case length (reductions
may shrink their input). In that window `V` is unconstrained and may accept
for `r x ∉ B`.

This is a real failure of that witness, not an artefact. Kernel-checked in
scratch (Appendix B):

- `lax_witness`: there is a pair `(V, p)`, with `V` polynomial-time (built
  from `lenLe_computable` and `notComputableInPolyTime`) and `p = X`, that
  satisfies the `InNP` condition for the empty language while
  `V (x, c) = true ↔ |c| > p(|x|)`. So legitimate witnesses can accept
  exactly the over-long certificates.
- `naive_fails`: for such a `V`, the map `r = fun _ => []` (which reduces the
  empty language to itself) and any new bound `p'` with `p'(|x₀|) ≥ 1` for
  some `x₀`, the pair `(V ∘ (r × id), p')` does *not* satisfy the `InNP`
  condition for the empty language.

The same issue arises, and is handled the same way, in `inNP_sup` (the bound
`p_A + p_B` exceeds `p_A`) and `inNP_inf` (an unpacked certificate may be
longer than `p_A`). `PROGRESS.md` mentions only the reduction.

**Does this reveal a weakness in the definition of `InNP`? No.** The bounded
quantifier is the standard definition (certificate of length at most
`p(|x|)`, verifier polynomial in its whole input). Textbook proofs of these
closure properties silently assume the verifier checks the certificate
length, or measure the verifier's time in `|x|` alone so that it cannot read
an over-long certificate. `inNP_strict` proves that assumption is free: any
witness can be replaced by one with the same `p` whose verifier rejects every
certificate longer than `p(|x|)`. Consequently the definition is equivalent
to the unbounded form with a self-limiting verifier, kernel-checked in
scratch:

```lean
theorem inNP_iff_unbounded (L : Language Bool) :
    InNP L ↔ ∃ (verify : List Bool × List Bool → Bool) (p : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify) ∧
      (∀ x c, verify (x, c) = true → c.length ≤ p.eval x.length) ∧
      ∀ x, x ∈ L ↔ ∃ c : List Bool, verify (x, c) = true
```

So where the bound is enforced does not change the class. The work was in
`lenLe_computable`, which is why the file is long.

### Verification level of the NP-completeness lemmas

`npComplete_of_reducible` and `npComplete_reducible` have the hypothesis
`NPComplete B`, established for no language; they are level 2 ("conditional
kernel-checked"). `PROGRESS.md` says so in the bullet. `inNP_of_reducible` and
`inCoNP_of_reducible` are unconditional, but as the earlier audit noted, the
only reductions exhibited in Lean are the identity and its compositions, so
they have no checked instance with a non-trivial reduction.
`inCoNP_of_reducible` is correct for the reason one expects: a many-one
reduction of `A` to `B` is one of the complements.

## "No holes" check

- None of: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, `@[extern]`, `opaque`, `set_option`, `ofReduceBool`,
  `trustCompiler`, `macro`, `elab`, `syntax`, `notation`, `infix` and
  relatives, `run_cmd`, `#eval`, `initialize`, `partial`, `local`, `scoped`,
  in any of the three files.
- `instance` declarations. `Circuits.lean`: one anonymous
  `Fintype (Gate n i)`, discussed above. `Closure.lean`: `cdKFintype`,
  `cdΛFintype`, `selKFintype`, `selΛFintype`, each an explicit list of the
  constructors of a local enumeration, plus four `deriving DecidableEq` on
  those enumerations. They supply the finiteness and decidability fields of
  `cdTM` and `selTM` and occur in no main statement. They are ordinary
  kernel-checked declarations covered by the axiom lines of
  `ceilDivComputableInPolyTime` and `selComputableInPolyTime`.
- `attribute` commands: none. Attributes used: `@[expose]` on the public
  sections, and 20 `@[simp]` projection lemmas in `Closure.lean` (`bothMkStk_*`,
  `pmMkStk_*`, `cdStk_*`, `cd_upd_*`, `selStk_*`, `sel_upd_*`, `selCert_nil`,
  `selCert_single`). These are global simp lemmas about helper definitions;
  they are true statements and cannot change the meaning of any theorem.
- `private`: one, `Closure.exists_horner_aux`, an induction helper for
  `exists_horner`. It occurs in no statement.
- `noncomputable def` on the five combinators, `bothProg` and `bothTM`. As in
  `Composition.lean`, the machines are mathematical objects used under
  `Nonempty`; the functions claimed computable (`any`, `op (f a) (g a)`,
  `(r x, c)`, the unary quotient, `selCert`) are not defined by choice.
- `decide` occurs as the Boolean `decide` of a decidable proposition
  (`decide (|c| ≤ p(|y|))`), which is the intended function; it is not used
  as a tactic in either file.
- `open ... Function` brings `Function` names into scope; the only visible
  effect is the `∘` lemmas used in proofs.

## Axiom lines for declarations named in the documents

| Declaration | File | Explicit `#print axioms` | In `replay-*.txt` | Axioms |
| --- | --- | --- | --- | --- |
| `card_boolean_functions`, `exists_undescribed_function` | `Counting.lean` | yes (2) | yes | standard three |
| `card_circuit` | `Circuits.lean` | yes | yes | standard three |
| `shannon_lower_bound` | `Circuits.lean` | yes | yes | standard three |
| `exists_function_requiring_size` | `Circuits.lean` | yes | yes | standard three |
| the two explicit instances | `Circuits.lean` | yes (2) | yes | standard three |
| "size at most = size exactly" (`computedBySizeLE_iff`) | `Circuits.lean` | yes | yes | `propext`, `Quot.sound` |
| `inP_inf`, `inP_sup`, `inNP_inf`, `inNP_sup` | `Closure.lean` | yes (4) | yes | standard three |
| `inNP_of_reducible`, `inNP_strict`, `lenLe_computable` | `Closure.lean` | yes (3) | yes | standard three |
| `npComplete_of_reducible`, `npComplete_reducible` | `Closure.lean` | yes (2) | yes | standard three |
| `inCoNP_of_inP`, `inNP_iff_inCoNP_of_pEqNP`, `pNeNP_of_inNP_ne_inCoNP` | `Closure.lean` | yes (3) | yes | standard three |

`Circuit`, `InCoNP` are definitions. Every documented theorem has an explicit
line. Printed but not named in the documents: `card_gate`, `card_circuit_le`,
the three sanity checks, `ComputedBySize.succ`/`.mono`,
`exists_not_computedBySize_of_card_lt`, `circuitCountBound_lt`,
`shannon_lower_bound_closed`; `complement_complement`,
`inNP_and_inCoNP_of_inP`, `inCoNP_complement_iff`, `inCoNP_iff_inP_of_pEqNP`,
`inCoNP_of_reducible`, the five combinators. Public theorems with **no**
axiom line: `mem_inf_iff`, `mem_sup_iff`, `reduction_length`,
`Closure.lenChk_computable`, `Closure.exists_horner` and the helper lemmas in
namespace `Closure`. I printed the five named ones in scratch: standard
three. The file compiles without warnings and contains no `set_option`, so no
declaration in it uses `sorry`.

## Sentences to change, with replacements

1. `docs/PROGRESS.md`, Closure section:

   > "`inCoNP_of_inP` gives P ⊆ NP ∩ coNP"

   `inCoNP_of_inP` is `InP L → InCoNP L`. Replace with:

   > "`inCoNP_of_inP` gives P ⊆ coNP, and `inNP_and_inCoNP_of_inP` gives
   > P ⊆ NP ∩ coNP"

2. `docs/PROGRESS.md`, Shannon section:

   > "`exists_function_requiring_size`: for every `n ≥ 1` some function of `n`
   > inputs needs more than `2^n / (4n)` gates (natural-number division)."

   Until the completeness lemma is added, replace with:

   > "`exists_function_requiring_size`: for every `n ≥ 1` there is a function
   > of `n` inputs such that every circuit computing it has more than
   > `2^n / (4n)` gates (natural-number division). The file does not prove
   > that every function has a circuit; an independent audit proved it in a
   > scratch file, so the statement is not vacuous, but the lemma is not yet
   > in the repository."

   After adding Appendix A, the original sentence is fine; add "(see
   `exists_computedBySize`, `exists_function_with_large_min_size`)".

3. `docs/PROGRESS.md`, Shannon section:

   > "Explicit instances: some 6-input function needs at least 9 gates and
   > some 10-input function at least 76."

   Replace with:

   > "Explicit instances: some 6-input function has no circuit with at most 8
   > gates and some 10-input function none with at most 75. Since input gates
   > are counted, a function depending on all `n` inputs trivially needs
   > `2n − 1` gates (11 and 19 here), so only the 10-input instance is
   > informative; the closed form `2^n/(4n)` exceeds `2n − 1` from `n = 10`."

4. `docs/PROGRESS.md`, Shannon section:

   > "The argument is nonconstructive: it exhibits no hard function."

   Add:

   > "It proves existence of one hard function per `n`, not Shannon's
   > 'almost all functions', and the size measure counts input, constant and
   > NOT gates; in the usual measure (non-input gates only) the bound reads
   > `2^n/(4n) − n − 2`."

5. `docs/PROGRESS.md`, Closure section:

   > "This was needed for `inNP_of_reducible`: the naive argument 'run the
   > reduction, then the verifier' is wrong, because a verifier may accept
   > over-long certificates on instances outside the language."

   Accurate. More precise replacement:

   > "This is needed for `inNP_of_reducible`, `inNP_sup` and `inNP_inf`. The
   > definition of `InNP` bounds the certificate in the quantifier, so a
   > verifier is unconstrained on certificates longer than `p(|x|)`. In 'run
   > the reduction, then the verifier' the new bound is in terms of `|x|` and
   > can exceed `p(|r x|)`, where the old verifier may accept for a
   > non-member. `inNP_strict` shows the bound can always be enforced by the
   > verifier, so the definition is robust."

6. `docs/PROGRESS.md`, Closure section status line and the "What has not been
   done?" list:

   > "Status: **kernel-checked; not yet independently reviewed.**"

   Replace with:

   > "Status: **kernel-checked; `npComplete_of_reducible` and
   > `npComplete_reducible` conditional kernel-checked. Statements
   > independently audited
   > ([report](../research/reports/2026-12-24-closure-circuits-independent-audit.md));
   > the machine simulation proofs rest on the kernel check.**"

   and in the last section change "`Counting.lean`, `ReductionSanity.lean` and
   the Python formula-size check have had no independent review" to
   "`ReductionSanity.lean` and the Python formula-size check have had no
   independent review; `Counting.lean`, `Circuits.lean` and `Closure.lean`
   were audited in the report linked above".

7. `README.md`, Shannon row:

   > "for every `n ≥ 1` some function of `n` inputs needs more than
   > `2^n / (4n)` gates"

   Replace with:

   > "for every `n ≥ 1` some function of `n` inputs has no circuit with
   > `2^n / (4n)` or fewer gates (integer division; input and constant gates
   > counted)"

8. `formalization/PvsNpCertificates/Closure.lean`, docstring of
   `ceilDivComputableInPolyTime` (source comment, optional):

   > "Subtract `a` from the certificate length, then ceiling-divide it by the
   > instance length, in unary."

   Replace with: "Subtract `a` from the certificate length (truncated at 0),
   then ceiling-divide by `max 1 (instance length)`, in unary."

`docs/LEAN_VERIFICATION.md` and `docs/RESEARCH_DIRECTION.md`: no sentence
about these files is stronger than what is proved. `README.md`'s Composition
row ("pull P and NP back; P and NP are closed under union and intersection;
P = NP implies NP = coNP") is accurate.

## Verification level

- `Circuits.lean`, `Counting.lean`: **kernel-checked**. That `Circuit` is an
  acceptable definition of Boolean circuits is this audit's written
  judgement. Completeness of the model and the non-vacuous form of the bound
  are kernel-checked **only in scratch** (Appendix A), not in the repository.
- `Closure.lean`: **kernel-checked**; `npComplete_of_reducible` and
  `npComplete_reducible` **conditional kernel-checked**. That `InCoNP` is
  textbook coNP and that `⊓`/`⊔` are intersection and union are written
  judgements supported by `rfl` checks in scratch.
- The `2n − 1` trivial bound and the comparison with Shannon–Lupanov are
  written arguments, not formalized.

## Replay

```sh
./formalization/lakew env lean PvsNpCertificates/Circuits.lean
./formalization/lakew env lean PvsNpCertificates/Closure.lean
./formalization/lakew env lean PvsNpCertificates/Counting.lean
```

Compare with `formalization/evidence/replay-{Circuits,Closure,Counting}.txt`.
The appendices compile as ordinary (non-module) files beginning with the
imports shown, outside the repository, with the same command and an absolute
path. No check failed.

## Unresolved steps and next obligations

1. Add `exists_computedBySize` and `exists_function_with_large_min_size`
   (Appendix A) to `Circuits.lean` with axiom lines. When pasting into the
   module file, recompile: the proofs use `List.finRange` and
   `Finset.toList`, available through the file's existing imports in my
   scratch build, but the module's `public`/private import split has not been
   tested with them.
2. Optionally add `inNP_iff_unbounded`, `inCoNP_iff_forall` and the two
   class-level coNP lemmas (Appendix B) to `Closure.lean`.
3. Optionally replace or supplement the 6-input instance by a statement that
   beats `2n − 1`, or drop it.
4. Add axiom lines for `reduction_length`, `mem_inf_iff`, `mem_sup_iff`.
5. Still open from earlier audits: a kernel-checked reduction other than the
   identity; any NP-complete language.
6. Not attempted: a size upper bound (even `O(n · 2^n)`) for the circuit
   model; "almost all functions" form of Shannon's bound.

## Appendix A: completeness of the circuit model (scratch, kernel-checked)

Header used: `import PvsNpCertificates.Circuits`, `import Mathlib.Tactic`,
`namespace PvsNpCertificates`. Standard three axioms or fewer for every
declaration.

```lean
namespace Circuit
variable {n s : ℕ}

/-- The last wire of `c.snoc g` carries the value of `g`. -/
theorem wire_snoc_last (c : Circuit n s) (g : Gate n s) (x : Fin n → Bool)
    (h : s < s + 1) :
    (c.snoc g).wire x s h = g.eval x (fun a => c.wire x a a.isLt) := by
  have hgate : c.snoc g ⟨s, h⟩ = g :=
    Fin.snoc_last (α := fun i : Fin (s + 1) => Gate n i) g c
  rw [wire, hgate]
  congr 1
  funext a
  exact wire_snoc c g x a a.isLt

theorem wire_snoc' (c : Circuit n s) (g : Gate n s) (x : Fin n → Bool) (i : ℕ)
    (h : i < s + 1) (hi : i < s) : (c.snoc g).wire x i h = c.wire x i hi :=
  wire_snoc c g x i hi

theorem eval_eq_wire (c : Circuit n (s + 1)) (x : Fin n → Bool) :
    c.eval x = c.wire x s (Nat.lt_succ_self s) := by
  rw [eval, dite_eq_left (Nat.succ_pos s)]
  simp only [Nat.add_sub_cancel]

end Circuit

/-! ### Evaluation tests -/

def c0 (n : ℕ) : Circuit n 0 := fun i => i.elim0

/-- The empty circuit outputs false. -/
example (n : ℕ) (x : Fin n → Bool) : (c0 n).eval x = false := by
  simp [Circuit.eval]

/-- XOR of two inputs with 6 gates: in0, in1, or(0,1), and(0,1), not 3, and(2,4). -/
def xorC : Circuit 2 6 :=
  (((((((c0 2).snoc (.input 0)).snoc (.input 1)).snoc (.or ⟨0, by omega⟩ ⟨1, by omega⟩)).snoc
    (.and ⟨0, by omega⟩ ⟨1, by omega⟩)).snoc (.not ⟨3, by omega⟩)).snoc
    (.and ⟨2, by omega⟩ ⟨4, by omega⟩))

theorem xorC_eval (x : Fin 2 → Bool) : xorC.eval x = xor (x 0) (x 1) := by
  simp [xorC, Circuit.eval_snoc, Circuit.wire_snoc_last, Circuit.wire_snoc', Gate.eval]
  cases x 0 <;> cases x 1 <;> rfl

/-- Fan-out: wire 0 is read twice. `x0 ∧ ¬x0` is constantly false. -/
example : ComputedBySize 1 3 (fun _ => false) := by
  refine ⟨(((c0 1).snoc (.input 0)).snoc (.not ⟨0, by omega⟩)).snoc
    (.and ⟨0, by omega⟩ ⟨1, by omega⟩), ?_⟩
  funext x
  simp [Circuit.eval_snoc, Circuit.wire_snoc_last, Circuit.wire_snoc', Gate.eval]

/-! ### Completeness: every Boolean function has a circuit -/

/-- Some wire of `c` carries `f`. -/
def Circuit.Has {n s : ℕ} (c : Circuit n s) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (i : ℕ) (hi : i < s), ∀ x, c.wire x i hi = f x

theorem Circuit.Has.snoc {n s : ℕ} {c : Circuit n s} {f : (Fin n → Bool) → Bool}
    (h : c.Has f) (g : Gate n s) : (c.snoc g).Has f := by
  obtain ⟨i, hi, hf⟩ := h
  exact ⟨i, Nat.lt_succ_of_lt hi, fun x => (Circuit.wire_snoc c g x i hi).trans (hf x)⟩

theorem Circuit.has_snoc {n s : ℕ} (c : Circuit n s) (g : Gate n s) :
    (c.snoc g).Has (fun x => g.eval x (fun a => c.wire x a a.isLt)) :=
  ⟨s, Nat.lt_succ_self s, fun x => Circuit.wire_snoc_last c g x _⟩

/-- `f` can be added to any circuit: every circuit extends to one that still
carries all the functions it carried and also carries `f`. -/
def Addable (n : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (s : ℕ) (c : Circuit n s), ∃ (t : ℕ) (c' : Circuit n t),
    (∀ g, c.Has g → c'.Has g) ∧ c'.Has f

theorem addable_const (n : ℕ) (b : Bool) : Addable n (fun _ => b) := fun _ c =>
  ⟨_, c.snoc (.const b), fun _ h => h.snoc _, Circuit.has_snoc c (.const b)⟩

theorem addable_input (n : ℕ) (j : Fin n) : Addable n (fun x => x j) := fun _ c =>
  ⟨_, c.snoc (.input j), fun _ h => h.snoc _, Circuit.has_snoc c (.input j)⟩

theorem Addable.not {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Addable n f) :
    Addable n (fun x => !f x) := by
  intro s c
  obtain ⟨t, c', hmono, i, hi, hfi⟩ := hf s c
  refine ⟨_, c'.snoc (.not ⟨i, hi⟩), fun g h => (hmono g h).snoc _, ?_⟩
  have h := Circuit.has_snoc c' (.not ⟨i, hi⟩)
  simpa only [Gate.eval, hfi] using h

theorem Addable.and {n : ℕ} {f g : (Fin n → Bool) → Bool} (hf : Addable n f)
    (hg : Addable n g) : Addable n (fun x => f x && g x) := by
  intro s c
  obtain ⟨t, c', hmono, hcf⟩ := hf s c
  obtain ⟨u, c'', hmono', j, hj, hgj⟩ := hg t c'
  obtain ⟨i, hi, hfi⟩ := hmono' f hcf
  refine ⟨_, c''.snoc (.and ⟨i, hi⟩ ⟨j, hj⟩),
    fun k h => (hmono' k (hmono k h)).snoc _, ?_⟩
  have h := Circuit.has_snoc c'' (.and ⟨i, hi⟩ ⟨j, hj⟩)
  simpa only [Gate.eval, hfi, hgj] using h

theorem Addable.or {n : ℕ} {f g : (Fin n → Bool) → Bool} (hf : Addable n f)
    (hg : Addable n g) : Addable n (fun x => f x || g x) := by
  intro s c
  obtain ⟨t, c', hmono, hcf⟩ := hf s c
  obtain ⟨u, c'', hmono', j, hj, hgj⟩ := hg t c'
  obtain ⟨i, hi, hfi⟩ := hmono' f hcf
  refine ⟨_, c''.snoc (.or ⟨i, hi⟩ ⟨j, hj⟩),
    fun k h => (hmono' k (hmono k h)).snoc _, ?_⟩
  have h := Circuit.has_snoc c'' (.or ⟨i, hi⟩ ⟨j, hj⟩)
  simpa only [Gate.eval, hfi, hgj] using h

/-- A literal: `x j` or its negation, according to `b`. -/
theorem addable_literal (n : ℕ) (j : Fin n) (b : Bool) : Addable n (fun x => x j == b) := by
  cases b
  · have h := (addable_input n j).not
    have e : (fun x : Fin n → Bool => x j == false) = fun x => !x j := by
      funext x; cases x j <;> rfl
    rw [e]; exact h
  · have e : (fun x : Fin n → Bool => x j == true) = fun x => x j := by
      funext x; cases x j <;> rfl
    rw [e]; exact addable_input n j

/-- A conjunction of literals over a list of variables. -/
theorem addable_minterm (n : ℕ) (a : Fin n → Bool) (l : List (Fin n)) :
    Addable n (fun x => l.all fun j => x j == a j) := by
  induction l with
  | nil => simpa using addable_const n true
  | cons j l ih => simpa only [List.all_cons] using (addable_literal n j (a j)).and ih

/-- A disjunction of selected minterms. -/
theorem addable_dnf (n : ℕ) (f : (Fin n → Bool) → Bool) (L : List (Fin n → Bool)) :
    Addable n (fun x => L.any fun a => f a && (List.finRange n).all fun j => x j == a j) := by
  induction L with
  | nil => simpa using addable_const n false
  | cons a L ih =>
    simp only [List.any_cons]
    cases hfa : f a
    · simpa only [Bool.false_and, Bool.false_or] using ih
    · simpa only [Bool.true_and] using (addable_minterm n a (List.finRange n)).or ih

theorem addable_all (n : ℕ) (f : (Fin n → Bool) → Bool) : Addable n f := by
  have h := addable_dnf n f (Finset.univ : Finset (Fin n → Bool)).toList
  have e : (fun x : Fin n → Bool => (Finset.univ : Finset (Fin n → Bool)).toList.any fun a =>
      f a && (List.finRange n).all fun j => x j == a j) = f := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
      Bool.and_eq_true, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const]
    constructor
    · rintro ⟨a, hfa, hxa⟩
      have : x = a := funext hxa
      rw [this]; exact hfa
    · intro hfx
      exact ⟨x, hfx, fun _ => rfl⟩
  rw [e] at h
  exact h

/-- **Completeness of the circuit model.** Every Boolean function of `n` inputs
is computed by a circuit of some size. -/
theorem exists_computedBySize (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ s, ComputedBySize n s f := by
  obtain ⟨t, c, -, i, hi, hfi⟩ := addable_all n f 0 (fun i => i.elim0)
  refine ⟨t + 1, c.snoc (.and ⟨i, hi⟩ ⟨i, hi⟩), ?_⟩
  funext x
  rw [Circuit.eval_snoc]
  simp only [Gate.eval, hfi, Bool.and_self]

theorem exists_computedBySizeLE (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ s, ComputedBySizeLE n s f :=
  (exists_computedBySize n f).imp fun _ h => computedBySizeLE_iff.mpr h

/-- Non-vacuous form of Shannon's bound: some function has a well-defined
minimum circuit size, and that minimum exceeds `2 ^ n / (4 * n)`. -/
theorem exists_function_with_large_min_size (n : ℕ) (hn : 1 ≤ n) :
    ∃ (f : (Fin n → Bool) → Bool) (s : ℕ), 2 ^ n / (4 * n) < s ∧
      ComputedBySize n s f ∧ ∀ t, t < s → ¬ ComputedBySize n t f := by
  classical
  obtain ⟨f, hf⟩ := exists_function_requiring_size n hn
  have hex := exists_computedBySize n f
  refine ⟨f, Nat.find hex, hf _ (computedBySizeLE_iff.mpr (Nat.find_spec hex)),
    Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩

/-- The exact count certifies more than `circuitCountBound` at `n = 6`. -/
theorem six_eleven : ∃ f : (Fin 6 → Bool) → Bool, ¬ ComputedBySizeLE 6 11 f := by
  obtain ⟨f, hf⟩ := exists_not_computedBySize_of_card_lt 6 11 (by
    rw [card_circuit]; decide)
  exact ⟨f, fun h => hf (computedBySizeLE_iff.mp h)⟩
```

## Appendix B: robustness lemmas for `Closure.lean` (scratch, kernel-checked)

Header used: `import PvsNpCertificates.Closure`, `import Mathlib.Tactic`,
`namespace PvsNpCertificates`, `open Turing Computability`. Standard three
axioms for every declaration.

```lean
/-! ### Class-level forms of the coNP results -/

theorem np_eq_coNP_of_pEqNP (h : PEqNP) : {L : Language Bool | InNP L} = {L | InCoNP L} :=
  Set.ext fun L => inNP_iff_inCoNP_of_pEqNP h L

theorem pNeNP_of_np_ne_coNP (h : {L : Language Bool | InNP L} ≠ {L | InCoNP L}) : PNeNP := by
  by_contra hne
  exact h (np_eq_coNP_of_pEqNP (not_not.mp (mt pNeNP_iff_not_pEqNP.mpr hne)))

/-- coNP in the "for all certificates" form. -/
theorem inCoNP_iff_forall (L : Language Bool) :
    InCoNP L ↔ ∃ (verify : List Bool × List Bool → Bool) (p : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify) ∧
      ∀ x, x ∈ L ↔ ∀ c : List Bool, c.length ≤ p.eval x.length → verify (x, c) = false := by
  unfold InCoNP InNP
  refine exists_congr fun V => exists_congr fun p => and_congr_right fun _ =>
    forall_congr' fun x => ?_
  change (¬ x ∈ L ↔ _) ↔ _
  constructor
  · intro h
    rw [← not_iff_not, h]
    push Not
    simp
  · intro h
    rw [h]
    push Not
    simp

/-! ### Robustness of `InNP`: the certificate bound can be moved into the verifier -/

/-- `InNP` is equivalent to the unbounded-quantifier form with a verifier that
accepts only polynomially short certificates. -/
theorem inNP_iff_unbounded (L : Language Bool) :
    InNP L ↔ ∃ (verify : List Bool × List Bool → Bool) (p : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify) ∧
      (∀ x c, verify (x, c) = true → c.length ≤ p.eval x.length) ∧
      ∀ x, x ∈ L ↔ ∃ c : List Bool, verify (x, c) = true := by
  constructor
  · intro h
    obtain ⟨V, p, hV, hL, hs⟩ := inNP_strict h
    refine ⟨V, p, hV, hs, fun x => ?_⟩
    rw [hL x]
    exact ⟨fun ⟨c, _, hv⟩ => ⟨c, hv⟩, fun ⟨c, hv⟩ => ⟨c, hs x c hv, hv⟩⟩
  · rintro ⟨V, p, hV, hs, hL⟩
    refine ⟨V, p, hV, fun x => ?_⟩
    rw [hL x]
    exact ⟨fun ⟨c, hv⟩ => ⟨c, hs x c hv, hv⟩, fun ⟨c, _, hv⟩ => ⟨c, hv⟩⟩

/-! ### The diagnosis behind `inNP_strict` -/

/-- A legitimate `InNP` witness for the empty language whose verifier accepts
exactly the over-long certificates. -/
theorem lax_witness :
    ∃ (verify : List Bool × List Bool → Bool) (p : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify) ∧
      (∀ x, x ∈ (0 : Language Bool) ↔
        ∃ c : List Bool, c.length ≤ p.eval x.length ∧ verify (x, c) = true) ∧
      (∀ x c, verify (x, c) = true ↔ p.eval x.length < c.length) := by
  obtain ⟨C⟩ := lenLe_computable Polynomial.X
  refine ⟨fun yc => !decide (yc.2.length ≤ (Polynomial.X : Polynomial ℕ).eval yc.1.length),
    Polynomial.X, ⟨notComputableInPolyTime C⟩, fun x => ?_, fun x c => ?_⟩
  · constructor
    · intro h
      exact absurd h (Language.notMem_zero x)
    · rintro ⟨c, hc, hv⟩
      simp at hv
      simp at hc
      omega
  · simp

/-- With such a verifier the naive construction fails: composing with the
(constant, hence length-decreasing) map `r = fun _ => []`, which reduces the
empty language to itself, and enlarging the bound from `p(|r x|) = 0` to any
bound that is at least `1` somewhere, gives a pair that accepts non-members. -/
theorem naive_fails (V : List Bool × List Bool → Bool)
    (hV : ∀ x c, V (x, c) = true ↔ (Polynomial.X : Polynomial ℕ).eval x.length < c.length)
    (p' : Polynomial ℕ) (x₀ : List Bool) (hp' : 1 ≤ p'.eval x₀.length) :
    ¬ ∀ x, x ∈ (0 : Language Bool) ↔
      ∃ c : List Bool, c.length ≤ p'.eval x.length ∧ V ((fun _ => []) x, c) = true := by
  intro h
  refine Language.notMem_zero x₀ ((h x₀).mpr ⟨[true], by simpa using hp', ?_⟩)
  rw [hV]
  simp
```
