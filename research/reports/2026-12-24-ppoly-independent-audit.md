# Independent audit of `PPoly.lean` (P ⊆ P/poly)

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:
[`PPoly.lean`](../../formalization/PvsNpCertificates/PPoly.lean) and its
descriptions in [`docs/PROGRESS.md`](../../docs/PROGRESS.md) (section
"Circuits meet machines: P ⊆ P/poly"),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md),
[`docs/RESEARCH_DIRECTION.md`](../../docs/RESEARCH_DIRECTION.md),
[`README.md`](../../README.md) and the section "Added later the same day" of
[the NP-complete synthesis](2026-12-24-np-complete-synthesis.md).
`Statement.lean`, `SingleTape.lean`, `Equivalence.lean`, `Circuits.lean`,
`CircuitsComplete.lean`, `Complement.lean` and `NotAllInP.lean` were audited
earlier (see [the circuit audit](2026-12-24-closure-circuits-independent-audit.md))
and are used here as given.

## Plain-language summary

`PPoly.lean` claims that every problem solvable in polynomial time by a
Turing machine can also be solved by a family of small Boolean circuits, one
circuit per input length ("P ⊆ P/poly"), and draws the consequence that an NP
problem with no small circuits would give P ≠ NP. The Lean kernel accepted the
file. This audit asked what the kernel cannot: is the class `InPPoly` the
textbook one, could the theorem be true for a silly reason, are there holes,
and do the documents say more than is proved.

Outcome:

- **No defect found in the Lean source.** No hole, added axiom, option,
  notation, macro or instance. The file recompiles without warnings and
  reproduces the recorded evidence byte for byte.
- **`InPPoly` is the textbook class P/poly** in its circuit form, for the
  circuit model already audited. Quantifier order, the treatment of input
  lengths, length 0 and the empty circuit are all correct.
- **The theorem is not trivial.** I proved in scratch files, kernel-checked,
  that (a) some language is *not* in `InPPoly`, by gluing Shannon's hard
  functions into one language, and (b) `InPPoly` contains uncountably many
  languages, hence some language in `InPPoly` is not in `InP`. So `InPPoly`
  sits strictly between `InP` and "all languages", as P/poly should. Neither
  fact is in the repository today; the source is in Appendix A and is
  recommended as an addition.
- **The proof is the genuine tableau construction** and the documented
  description matches it, with one imprecision: each wire of the next layer
  costs a number of gates linear in the running time `T`, not a constant, so
  the circuit has about `T³` gates rather than the textbook `T²`. This does
  not affect the theorem.
- **Three document sentences are stronger or looser than what is proved**
  (low severity), and three are now stale. Replacements are given below.

Nothing here bears on whether P = NP. No circuit lower bound for any language
in NP is proved, here or in the appendix.

## Verification level

| Item | Level |
| --- | --- |
| `inPPoly_of_inP`, `inPPoly_of_singleTapeInP`, `pNeNP_of_not_inPPoly`, `inPPoly_iff`, `inPPoly_zero`, `inPPoly_top`, `inPPoly_complement` | Kernel-checked (repository file; recompiled in this audit) |
| "`InPPoly` is textbook P/poly" | Independently reviewed written judgement (this report), supported by the kernel-checked sanity theorems of Appendix A |
| Appendix A (`exists_not_inPPoly`, `not_countable_inPPoly`, `exists_inPPoly_not_inP`, `inPPoly_iff_lists`, …) | Kernel-checked in a scratch file outside the repository against the repository's compiled modules; **not part of the repository** until added and replayed |
| "the tableau has about `T³` gates", "a function depending on all inputs…" and other remarks in prose | Written argument, not formalized |

## Method and what was run

Read-only on the repository; this report is the only file created in it.
Scratch files were compiled outside the repository with the pinned toolchain
(Lean v4.35.0, the repository's Mathlib), importing the repository's compiled
modules:

```sh
cd formalization
./lakew env lean PvsNpCertificates/PPoly.lean      # recompile, compare with evidence
./lakew env lean <scratch>/Check.lean              # #check / #print / environment scans
./lakew env lean <scratch>/PPolySanity.lean        # Appendix A
```

`lakew build`, the replay script and the bootstrap were not run, as
instructed; the comparison below is against the recorded
[`replay-PPoly.txt`](../../formalization/evidence/replay-PPoly.txt).

## 1. Exact statements

Elaborated with `pp.fullNames`:

```lean
def PvsNpCertificates.InPPoly : Language Bool → Prop :=
fun L => ∃ q, ∀ (n : ℕ), ∃ s ≤ Polynomial.eval n q, ∃ c,
  ∀ (x : Fin n → Bool), c.eval x = Bool.true ↔ List.ofFn x ∈ L
  -- q : Polynomial ℕ, c : PvsNpCertificates.Circuit n s

PvsNpCertificates.inPPoly_of_inP :
  ∀ {L : Language Bool}, PvsNpCertificates.InP L → PvsNpCertificates.InPPoly L
PvsNpCertificates.inPPoly_of_singleTapeInP :
  ∀ {L : Language Bool}, PvsNpCertificates.SingleTapeInP L → PvsNpCertificates.InPPoly L
PvsNpCertificates.pNeNP_of_not_inPPoly :
  ∀ {L : Language Bool}, PvsNpCertificates.InNP L → ¬PvsNpCertificates.InPPoly L →
    PvsNpCertificates.PNeNP
PvsNpCertificates.inPPoly_zero : PvsNpCertificates.InPPoly 0
PvsNpCertificates.inPPoly_top : PvsNpCertificates.InPPoly ⊤
PvsNpCertificates.inPPoly_complement :
  ∀ {L : Language Bool}, PvsNpCertificates.InPPoly L →
    PvsNpCertificates.InPPoly (PvsNpCertificates.complement L)
PvsNpCertificates.inPPoly_iff :
  ∀ {L : Language Bool}, PvsNpCertificates.InPPoly L ↔
    ∃ q, ∀ (n : ℕ), ∃ f, PvsNpCertificates.ComputedBySizeLE n (Polynomial.eval n q) f ∧
      ∀ (x : Fin n → Bool), f x = Bool.true ↔ List.ofFn x ∈ L
```

- **No hidden hypotheses.** The seven main statements have at most `L` as their only
  argument. The `variable` lines of the file (`{n} {P}`, `{Γ Λ}`,
  `[Inhabited Γ] [Inhabited Λ]`, `[DecidableEq Γ] [DecidableEq Λ]`,
  `(M) (embed) (T)`) affect only lemmas inside `namespace PPoly`; their
  elaborated signatures were printed and carry exactly the instances their
  statements use. In `inPPoly_of_singleTapeInP` the decidable-equality
  instances are supplied by `classical`; the two side conditions of
  `SingleTapePolyTime` (`embed` injective and never blank) are discarded, so
  the theorem does not even need them.
- **No shadowing.** An environment scan for every constant whose final name
  component is `InP`, `InNP`, `PNeNP`, `PEqNP`, `Circuit`, `ComputedBySize`,
  `ComputedBySizeLE`, `SingleTapeInP`, `InPPoly`, `Gate`, `encodeBits`,
  `Language` or `Polynomial` found exactly one of each (the
  `PvsNpCertificates.*` one, or Mathlib's `Language`/`Polynomial`).
  `complement` also exists as `Complement.complement` and the fixed-width
  integer `*.complement`s from core; the constant used by
  `inPPoly_complement` was confirmed, by listing the constants of its type, to
  be `PvsNpCertificates.complement` (`fun L => {x | x ∉ L}`). `0` and `⊤` in
  `inPPoly_zero`/`inPPoly_top` are Mathlib's `Language.instZero` and the
  Boolean-algebra top of `Language Bool`, i.e. the empty language and all
  strings.
- `InPPoly`'s own constants are only logic, `Fin`, `List.ofFn`, `Polynomial`,
  `Polynomial.eval`, `Language` membership, `PvsNpCertificates.Circuit` and
  `PvsNpCertificates.Circuit.eval`.

## 2. Is `InPPoly` the right class?

Yes. Point by point:

- **Quantifier order.** `∃ q, ∀ n, ∃ s ≤ q(n), ∃ c : Circuit n s, …`: one
  polynomial for all lengths; the circuit is chosen after `n` with no
  computability requirement. This is the non-uniform class.
- **Inputs of length `n`.** `List.ofFn : (Fin n → Bool) → List Bool` is
  injective with image exactly the lists of length `n`
  (`ofFn_surjective_length`, `ofFn_injective_bits` in Appendix A, both one-line
  consequences of Mathlib's `List.ofFn_get`, `List.length_ofFn`,
  `List.ofFn_injective`). Input `i` of the circuit is the `i`-th symbol of the
  string. Appendix A proves the equivalent list form `inPPoly_iff_lists`:
  the circuit for length `n` decides `w ∈ L` for every `w` with
  `w.length = n`, reading `w.get i` on input `i`.
- **Size measure.** `Circuit n s` has exactly `s` gates over {AND, OR, NOT},
  fan-in at most 2, unbounded fan-out, with input and constant gates counted.
  Textbook measures (count only non-input gates; or count wires) differ from
  this by at most an additive `n + 2`, respectively a factor 2, so the class
  "polynomial size" is the same. `Polynomial ℕ` is adequate: every integer or
  real polynomial bound is dominated by one with natural coefficients.
- **Length 0 and the empty circuit.** For `n = 0` there is one input
  `x : Fin 0 → Bool`, `List.ofFn x = []`, and a circuit of constant gates
  decides whether `[] ∈ L`. A circuit with `s = 0` gates outputs `false`; it
  is permitted only where `q(n)` allows and then decides "no string of length
  `n` is in `L`". Neither convention enlarges or shrinks the class
  (a single `const` gate does the same job).
- **Not too small.** Every Boolean function has some circuit
  (`exists_computedBySize`, added after the previous audit), so each
  individual length is always decidable by some circuit; only the growth of
  the size is constrained. Every length-determined language
  `{w | w.length ∈ S}`, for an *arbitrary* set `S ⊆ ℕ` (decidable or not), is
  in `InPPoly` with one-gate circuits (`inPPoly_lenLang`, Appendix A). This is
  the standard fact that P/poly contains undecidable languages.
- **Not too big.** `exists_not_inPPoly` (Appendix A, kernel-checked):
  `∃ L : Language Bool, ¬ InPPoly L`. Proof: choose for each `n ≥ 1` a function
  `f n` with no circuit of at most `2^n/(4n)` gates
  (`exists_function_requiring_size`), let `L` be the language whose slice at
  length `n` is `f n`, and for a given polynomial `q` find one `n ≥ 1` with
  `4·n·q(n) ≤ 2^n` (`exists_poly_le_shannon`: bound `q(n) ≤ q(1)·n^deg q` and
  take `n = 2^(2m)` with `m = 2·deg q + q(1) + 4`). At that `n` a circuit of
  size at most `q(n)` for the slice would contradict Shannon's bound. The
  language is obtained by choice and is not explicit.
- **Strictly larger than P.** `lenLang` is injective, so `{L | InPPoly L}` is
  uncountable (`not_countable_inPPoly`), while `countable_inP` says
  `{L | InP L}` is countable; hence `exists_inPPoly_not_inP :
  ∃ L, InPPoly L ∧ ¬ InP L`. This is consistent with, and a strong check on,
  both `InPPoly` and `countable_inP`: the inclusion `InP ⊆ InPPoly` proved in
  the file is strict, as it is for the real classes.

A reading note, not a defect: `¬ InPPoly L` says that for *every* polynomial
`q` *some* length has no circuit of size `q(n)`. That is the standard meaning
of "`L ∉ P/poly`" (a lower bound at infinitely many lengths, not at all large
lengths).

## 3. Triviality and the construction

`inPPoly_of_inP` cannot hold for the reason "everything is in `InPPoly`":
`exists_not_inPPoly` refutes that. It also cannot hold for the reason "`InP` is
tiny": the earlier audits established `inP_firstBit`, closure properties and
an NP-complete language.

The proof is one line through `inP_iff_singleTapeInP` and
`inPPoly_of_singleTapeInP`, and the latter is a genuine tableau construction.
I read the definitions and the statements of the main lemmas (not the tactic
proofs):

- `Carries c f`: some wire of the concrete circuit `c` equals `f` on every
  input. `Cost n P g k`: every circuit carrying all of `P` extends by at most
  `k` gates to one carrying its old wires and `g`. The only rules that
  introduce gates are `cost_const` (a `const b` gate for a fixed `b`),
  `cost_input`, `Cost.not`, `Cost.and`, `Cost.or`, each proved by `snoc`-ing
  exactly that gate; `cost_mem` reuses a wire already present. Sizes are
  tracked additively and explicitly.
- `ACfg`/`aStep`: state, head position in `ℤ`, tape as `ℤ → Γ`; a halted
  configuration is fixed by `aStep`. `rel_step` and `rel_halt` relate `aStep`
  to Mathlib's `TM0.step` under `Rel` (same state; cell `i` is
  `Tape.nth (i − h)`); `final_state` says that if the real machine halts in
  `c` after `k ≤ T` steps then the state after `T` padded steps is `c.q`;
  `head_bounds` says the head moves at most one cell per step.
- Layer `t` has the wires `W … t : Idx Γ Λ (2T+1) → BFn n` with
  `Idx = Λ ⊕ (Fin (2T+1) ⊕ Fin (2T+1) × Γ)`: one wire per state, one per
  window position, one per (position, symbol). The head starts at `T`, so by
  `head_bounds` it stays in `0, …, 2T` (`cfg_h`). Input cells beyond the
  window are never reached and need no wires.
- `cost_init`: each layer-0 wire costs at most 8 gates from nothing.
  `cost_step`: each layer-`t+1` wire costs at most
  `stepCost |Λ| |Γ| T = |Λ|·|Γ|·(4(2T+1)+14) + 1` gates from layer `t`.
  `layers` stacks them; `tableau_circuit` adds the accept gate and gives size
  at most `sizeBound |Λ| |Γ| T`; `sizePoly_eval` identifies that with the
  value at `n` of a polynomial fixed before `n` (it depends only on `p`,
  `|Λ|`, `|Γ|`).
- The final theorem takes `T = p.eval n`, where `p` is the machine's time
  bound, and concludes with `final_state` and the acceptance condition of
  `SingleTapeInP`.

This matches the documented description (one layer per time step; state, head
and cell bits in a window of width `2T + 1`). **One imprecision:**
`docs/PROGRESS.md` says each next-layer wire is "a small function of the
previous layer". In this construction a next-layer wire costs up to
`stepCost`, which is linear in `T`, because the scanned symbol is recomputed
as a disjunction over the whole window for every wire and every
(state, symbol) pair. The total is therefore about
`T · (2T+1)(1+|Γ|) · |Λ||Γ|·8T`, cubic in `T`, where the textbook tableau
(each cell depends on three neighbours) is quadratic. This is irrelevant for
membership in P/poly; the wording should not suggest constant locality.

### Why `decide` in the wire definitions is legitimate

`QB`, `HB`, `CB`, `SB` are defined as `fun x => decide (… the real
configuration after t steps on input x …)`. These are *specifications*:
mathematical Boolean functions of the input, of type `BFn n`. They are not
gates and are never placed in a circuit. A `Circuit n s` is a function
`(i : Fin s) → Gate n i` whose values are the five constructors `input`,
`const`, `not`, `and`, `or`; there is no constructor that could embed an
arbitrary function. The proof obligation `Carries c (QB …)` is that some wire
of such a syntactic circuit agrees with the specification on every input, and
`Cost` forces that wire to be built with a counted number of gates.

The places where a `decide` becomes a gate are `cost_const (decide …)` in
`cost_step`, `cost_init` and `tableau_circuit`. In each the decided
proposition does not mention the input `x`: `nextQ (M p.1 p.2) p.1 = q'`,
`wSel (M p.1 p.2) = some a'`, `default = q`, `(T : ℤ) = j`, `default = a`,
`accept q`. `cost_const` takes a fixed `b : Bool` and yields the function
`fun _ => b`, so Lean's type checker would reject a use at an
input-dependent value. `cost_of_input` takes a fixed `g : Bool → Bool` and
uses the constants `g true`, `g false`. I found no place where an
input-dependent value is used as a constant. Since every function has *some*
circuit anyway, the entire content of the file is the size count, and that is
tracked in the `k` argument of `Cost` and the explicit bounds of `layers` and
`tableau_circuit`.

Classical logic enters only through `classical` (decidable equality on the
abstract alphabet and state set) and Mathlib; the circuits themselves are
existentially quantified, as non-uniformity allows.

## 4. Holes and unusual declarations

Whole-word text search of `PPoly.lean` for `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`,
`ofReduceBool`, `trustCompiler`, `macro`, `elab`, `syntax`, `notation`,
`run_cmd`, `#eval`, `partial`, `instance`, `attribute`, `private`, `local`,
`scoped`: **no occurrence** (the only hits for `open` in prose are "open
problem").

An environment scan of the 152 constants declared in the compiled module
found no axiom, opaque, unsafe or partial declaration. The only instance is
the automatically generated `PPoly.ACfg._sizeOf_inst`, which no theorem uses.

Other non-proof commands: `@[expose] public section` (visibility only),
`open Turing Computability`, seven `variable` lines and five `omit … in` lines
(which *remove* unused instance hypotheses), one `noncomputable def`
(`sizePoly`, as `Polynomial` arithmetic is noncomputable in Mathlib), one
`classical` tactic. None weakens a statement. `aStep` carries an unused
`[Inhabited Λ]` argument; harmless.

## 5. Recompilation and evidence

`./lakew env lean PvsNpCertificates/PPoly.lean` exited 0 with no warnings and
19 output lines, **identical (`diff`) to
[`replay-PPoly.txt`](../../formalization/evidence/replay-PPoly.txt)**. Every
line reports a subset of `propext`, `Classical.choice`, `Quot.sound`.

| Name used in documents or task | `#print axioms` line in file |
| --- | --- |
| `inPPoly_of_inP` | yes |
| `inPPoly_of_singleTapeInP` | yes |
| `pNeNP_of_not_inPPoly` | yes |
| `inPPoly_iff` | yes |
| `inPPoly_zero`, `inPPoly_top` | yes, yes |
| `inPPoly_complement`, `computedBySize_not` | yes, yes |
| `PPoly.tableau_circuit`, `PPoly.sizePoly_eval`, `PPoly.layers`, `PPoly.cost_step`, `PPoly.cost_init`, `PPoly.cost_any`, `PPoly.extend_list` | yes (all) |
| `PPoly.rel_step`, `PPoly.rel_halt`, `PPoly.final_state`, `PPoly.head_bounds` | yes (all) |
| `PPoly.aStep_q_bit`, `PPoly.aStep_h_bit`, `PPoly.aStep_f_bit` (named in the file's docstring) | **no explicit line**; printed in scratch: `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`, `[propext, Quot.sound]`. They are dependencies of `cost_step`, whose line covers them. |
| `InPPoly`, `PPoly.Cost`, `PPoly.Carries` | definitions; no line applicable |

The synthesis's "140 explicit axiom checks across 20 sources" agrees with the
recorded evidence (140 lines over the 20 `replay-*.txt` files).

## 6. Defects

No defect of high or medium severity.

| # | Severity | Where | Defect |
| --- | --- | --- | --- |
| D1 | low | repository (missing theorems) | Nothing in the repository shows `InPPoly` is not all languages, or that it differs from `InP`. Until Appendix A is added, non-triviality of `inPPoly_of_inP` and of the hypothesis `¬ InPPoly L` rests on this report. |
| D2 | low | `docs/PROGRESS.md` | "each next-layer wire a small function of the previous layer" understates the cost (linear in `T` per wire; cubic total). |
| D3 | low | `docs/RESEARCH_DIRECTION.md` | "The formal scaffolding for the circuit route is therefore in place" overstates: only the general-circuit size class and one implication exist. |
| D4 | low | `docs/PROGRESS.md`, `PPoly.lean` docstring | "Shannon's hard functions … are not known to come from a language in NP" is loosely worded and misses that the two results *do* combine into `∃ L, ¬ InPPoly L`. |
| D5 | cosmetic | `docs/RESEARCH_DIRECTION.md`, `docs/PROGRESS.md` | Stale sentences (listed below). |
| D6 | cosmetic | `PPoly.lean` | `Carries`/`Cost` duplicate the unsized `Circuit.Has`/`Addable` of `CircuitsComplete.lean`; the three `aStep_*_bit` lemmas named in the docstring have no axiom line. |

## 7. Document sentences to change

1. `docs/PROGRESS.md`: "each next-layer wire a small function of the previous
   layer."
   Replace with: "each next-layer wire computed from the previous layer with a
   number of gates linear in `T` (the scanned symbol is recomputed for each
   wire), about `T³` gates in total; the textbook construction achieves `T²`,
   which is not needed here."

2. `docs/PROGRESS.md`: "**This is the statement that makes circuit lower
   bounds relevant to the question:** a language in NP without
   polynomial-size circuits would give P ≠ NP."
   Assessment: acceptable in substance. The theorem is the one-line
   contrapositive of `inPPoly_of_inP`, and only a superpolynomial bound for
   general circuits and a language in NP is relevant. Suggested: "**This is
   the formal link from circuit lower bounds to the question:** a language in
   NP that, for every polynomial `q`, has some input length with no circuit of
   at most `q(n)` gates would give P ≠ NP. It is the contrapositive of the
   previous item; bounds for restricted circuit classes or for functions not
   tied to an NP language do not enter."

3. `docs/PROGRESS.md`: "Shannon's hard functions from `Circuits.lean` are not
   known to come from a language in NP, so the two results do not combine into
   anything about `PNeNP`."
   Assessment: the conclusion is right; the premise is loosely put, since
   Shannon's argument yields no particular function. Replace with: "Shannon's
   bound in `Circuits.lean` shows only that a hard function exists for each
   input length, without describing one. Gluing such functions gives a
   language outside `InPPoly` (kernel-checked in the audit's appendix), but
   nothing places such a language in NP, so the two results say nothing about
   `PNeNP`."
   The same wording should replace "are not known to be in NP" in the
   docstring of `PPoly.lean` (a function is not "in NP").

4. `docs/RESEARCH_DIRECTION.md`: "The formal scaffolding for the circuit route
   is therefore in place; what is missing is any lower-bound idea that gets
   past the barriers above."
   Replace with: "The basic formal link for the circuit route (general
   circuits, P ⊆ P/poly, and the implication to `PNeNP`) is therefore in
   place. Restricted circuit classes, depth, formulas, circuit satisfiability
   and any explicit NP language presented as a family of Boolean functions are
   not formalized; and what is missing above all is any lower-bound idea that
   gets past the barriers above."

5. `docs/RESEARCH_DIRECTION.md` (stale): "reducing it to SAT, or to circuit
   satisfiability using `Circuits.lean`, is the natural next step and would
   connect the circuit model to the machine classes."
   Replace the ending with: "…is the natural next step. (The circuit model is
   already connected to the machine classes by `PPoly.lean`; the tableau built
   there is the core of such a reduction.)"

6. `docs/PROGRESS.md` (stale after this audit): "Status: **kernel-checked;
   statements confirmed by the synthesizing agent; not yet independently
   audited.**" and, in "What has not been done?", "`PPoly.lean` and the Python
   formula-size check have had no independent review."
   Replace the first with: "Status: **kernel-checked; definition and
   statements independently audited**
   ([report](../research/reports/2026-12-24-ppoly-independent-audit.md)); that
   `InPPoly` is textbook P/poly is a reviewed written judgement." Remove
   `PPoly.lean` from the second.

7. `docs/PROGRESS.md`, Shannon section (stale if Appendix A is added): "It
   concerns circuits only and is not connected to Turing machines, P, or NP
   anywhere in this repository."
   Replace with: "It concerns circuits only. Its only connection to the
   machine classes is `exists_not_inPPoly` (some language has no
   polynomial-size circuits); it says nothing about any language in NP."

8. `README.md` row "Circuits meet machines": accurate as written. Optional
   addition to the third column once Appendix A is in: "…; P/poly is strictly
   larger than P and is not all languages (both proved), which is why the
   converse direction gives nothing."

9. `docs/LEAN_VERIFICATION.md`: the `PPoly.lean` entry is accurate (all three
   named theorems have axiom lines with the three standard axioms). Optional:
   also list `inPPoly_of_singleTapeInP`, `inPPoly_iff`, `inPPoly_zero`,
   `inPPoly_top`, which `PROGRESS.md` names.

10. Synthesis, "Added later the same day": accurate ("Not yet independently
    audited when written" is correctly dated). No change needed beyond a
    pointer to this report.

## 8. Unresolved steps and next obligations

- Add Appendix A to the repository as
  `formalization/PvsNpCertificates/PPolySanity.lean`, register it in
  `formalization/PvsNpCertificates.lean`, build, replay, and record evidence.
  It was compiled here only as a scratch file; the repository replay has not
  seen it.
- Not attempted here: closure of `InPPoly` under union, intersection and
  polynomial-time reductions; `NP ⊆ P/poly → …` (Karp–Lipton); an explicit
  language outside `InPPoly` (none is known in NP). None is claimed by the
  documents.
- The language of `exists_not_inPPoly` is produced by the axiom of choice.
  Nothing is proved about its relation to `InNP`.

## 9. Residual trust assumptions

- Lean's kernel, the pinned toolchain and Mathlib's precompiled artifacts,
  including Mathlib's `Turing.TM0`, `Polynomial`, `Language`.
- That `SingleTapeInP`/`InP` are textbook P (earlier audits; a written
  judgement plus the kernel-checked equivalence of the two machine models).
- That `Circuit` is an acceptable circuit model (earlier circuit audit).
- That `InPPoly` is textbook P/poly: this report's written judgement,
  supported by the kernel-checked statements of Appendix A.
- The tactic proofs in `PPoly.lean` were not read line by line; the kernel
  check is relied on for them. Only definitions and statements were reviewed.

## Scope and outcome of this review

Adversarial, independent of the authoring agent; statements, definitions,
holes, evidence and prose were examined, proofs were not re-derived. Outcome:
**the Lean claims stand as stated; `InPPoly` is judged correct; five low or
cosmetic documentation defects; one recommended addition (Appendix A,
compiled).**

## Appendix A. Recommended addition: `PPolySanity.lean`

Status: **compiled without errors or warnings** with
`./formalization/lakew env lean` as a scratch file outside the repository,
against the repository's compiled `PvsNpCertificates.PPoly` and
`PvsNpCertificates.NotAllInP` (which bring in `Circuits`, `CircuitsComplete`,
`Statement`) and Mathlib at the pinned revision. Written in the repository's
module style so it can be added unchanged. It contains none of the tokens the
replay tool rejects. Axiom report as printed:

```text
'PvsNpCertificates.ofFn_surjective_length' depends on axioms: [propext, Quot.sound]
'PvsNpCertificates.inPPoly_iff_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.eval_le_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.exists_poly_le_shannon' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.ofFn_mem_sliceLang' depends on axioms: [propext, Quot.sound]
'PvsNpCertificates.exists_not_inPPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.inPPoly_lenLang' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.lenLang_injective' depends on axioms: [propext, Quot.sound]
'PvsNpCertificates.not_countable_inPPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNpCertificates.exists_inPPoly_not_inP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Main statements:

```lean
theorem exists_not_inPPoly : ∃ L : Language Bool, ¬ InPPoly L
theorem inPPoly_lenLang (S : Set ℕ) : InPPoly (lenLang S)   -- lenLang S = {w | w.length ∈ S}
theorem not_countable_inPPoly : ¬ Set.Countable {L : Language Bool | InPPoly L}
theorem exists_inPPoly_not_inP : ∃ L : Language Bool, InPPoly L ∧ ¬ InP L
theorem exists_poly_le_shannon (q : Polynomial ℕ) : ∃ n : ℕ, 1 ≤ n ∧ 4 * n * q.eval n ≤ 2 ^ n
```

Full source:

```lean
module

public import PvsNpCertificates.PPoly
public import PvsNpCertificates.NotAllInP
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic

/-!
Sanity checks on `InPPoly` (from the independent audit of 2026-12-24).

* `ofFn_surjective_length`, `inPPoly_iff_lists`: `InPPoly` quantifies over
  exactly the bitstrings of each length.
* `exists_not_inPPoly`: some language has no polynomial-size circuits, so
  `InPPoly` is not the class of all languages. Nonconstructive (Shannon's
  counting bound, one hard function per length, glued by choice).
* `inPPoly_lenLang`: every language determined by the input length alone is in
  `InPPoly`; hence `not_countable_inPPoly` and `exists_inPPoly_not_inP`:
  the inclusion P ⊆ P/poly is strict.

Nothing here is a lower bound for a language in NP.
-/

@[expose] public section

namespace PvsNpCertificates

/-! ### `List.ofFn` enumerates the strings of length `n` exactly once -/

theorem ofFn_surjective_length (n : ℕ) (w : List Bool) :
    w.length = n ↔ ∃ x : Fin n → Bool, List.ofFn x = w := by
  constructor
  · rintro rfl
    exact ⟨w.get, List.ofFn_get w⟩
  · rintro ⟨x, rfl⟩
    exact List.length_ofFn

theorem ofFn_injective_bits (n : ℕ) :
    Function.Injective (List.ofFn : (Fin n → Bool) → List Bool) :=
  List.ofFn_injective

/-- `InPPoly` stated over lists: the circuit for length `n` decides membership
of every bitstring of length `n`. -/
theorem inPPoly_iff_lists {L : Language Bool} :
    InPPoly L ↔ ∃ q : Polynomial ℕ, ∀ n : ℕ, ∃ s ≤ q.eval n, ∃ c : Circuit n s,
      ∀ w : List Bool, ∀ h : w.length = n,
        (c.eval (fun i => w.get (i.cast h.symm)) = true ↔ w ∈ L) := by
  constructor
  · rintro ⟨q, h⟩
    refine ⟨q, fun n => ?_⟩
    obtain ⟨s, hs, c, hc⟩ := h n
    refine ⟨s, hs, c, ?_⟩
    rintro w rfl
    have := hc w.get
    rwa [List.ofFn_get] at this
  · rintro ⟨q, h⟩
    refine ⟨q, fun n => ?_⟩
    obtain ⟨s, hs, c, hc⟩ := h n
    refine ⟨s, hs, c, fun x => ?_⟩
    have := hc (List.ofFn x) List.length_ofFn
    rw [← this]
    have e : (fun i : Fin n => (List.ofFn x).get (i.cast (List.length_ofFn (f := x)).symm)) = x := by
      funext i
      simp
    rw [e]

/-! ### Some language is outside `InPPoly` -/

/-- A polynomial with natural coefficients is bounded by `p(1) * n ^ deg p`
for `n ≥ 1`. -/
theorem eval_le_mul_pow (p : Polynomial ℕ) {n : ℕ} (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- Every polynomial is eventually beaten by Shannon's bound: for some
`n ≥ 1`, `4 * n * q(n) ≤ 2 ^ n`. -/
theorem exists_poly_le_shannon (q : Polynomial ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ 4 * n * q.eval n ≤ 2 ^ n := by
  set C := q.eval 1 with hC
  set d := q.natDegree with hd
  set m := 2 * d + C + 4 with hm
  refine ⟨2 ^ (2 * m), Nat.one_le_two_pow, ?_⟩
  have h1 := eval_le_mul_pow q (n := 2 ^ (2 * m)) Nat.one_le_two_pow
  have hC2 : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  have hm2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hexp : 2 + 2 * m + C + 2 * m * d ≤ 2 ^ (2 * m) := by
    have : (m + 1) * (m + 1) ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hm2 hm2
    rw [two_mul, pow_add]
    nlinarith
  calc 4 * 2 ^ (2 * m) * q.eval (2 ^ (2 * m))
      ≤ 4 * 2 ^ (2 * m) * (C * (2 ^ (2 * m)) ^ d) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ 2 * 2 ^ (2 * m) * (2 ^ C * 2 ^ (2 * m * d)) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC2)
    _ = 2 ^ (2 + 2 * m + C + 2 * m * d) := by ring
    _ ≤ 2 ^ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) hexp

/-- The language whose length-`n` slice is `f n`. -/
def sliceLang (f : ∀ n : ℕ, (Fin n → Bool) → Bool) : Language Bool :=
  {w | ∃ (n : ℕ) (x : Fin n → Bool), w = List.ofFn x ∧ f n x = true}

theorem ofFn_mem_sliceLang (f : ∀ n : ℕ, (Fin n → Bool) → Bool) {n : ℕ} (x : Fin n → Bool) :
    List.ofFn x ∈ sliceLang f ↔ f n x = true := by
  constructor
  · rintro ⟨m, y, hxy, hy⟩
    obtain rfl : n = m := by simpa using congrArg List.length hxy
    rwa [List.ofFn_injective hxy]
  · intro h
    exact ⟨n, x, rfl, h⟩

/-- **P/poly is not everything.** Some language has no polynomial-size
circuits. The language is not explicit: its slices are Shannon's hard
functions, chosen nonconstructively. -/
theorem exists_not_inPPoly : ∃ L : Language Bool, ¬ InPPoly L := by
  classical
  have hex : ∀ n : ℕ, ∃ f : (Fin n → Bool) → Bool,
      1 ≤ n → ∀ s, ComputedBySizeLE n s f → 2 ^ n / (4 * n) < s := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨f, hf⟩ := exists_function_requiring_size n hn
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => false, fun h => absurd h hn⟩
  choose f hf using hex
  refine ⟨sliceLang f, ?_⟩
  rintro ⟨q, h⟩
  obtain ⟨n, hn, hq⟩ := exists_poly_le_shannon q
  obtain ⟨s, hs, c, hc⟩ := h n
  have hcf : c.eval = f n := by
    funext x
    have := (hc x).trans (ofFn_mem_sliceLang f x)
    cases h1 : c.eval x <;> cases h2 : f n x <;> simp_all
  have hlt := hf n hn s ⟨s, le_rfl, c, hcf⟩
  have hle : q.eval n ≤ 2 ^ n / (4 * n) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hq)
  omega

/-! ### P/poly is strictly larger than P -/

/-- The language of all strings whose length lies in `S`. -/
def lenLang (S : Set ℕ) : Language Bool := {w | w.length ∈ S}

/-- Every language determined by the input length has constant-size circuits,
whatever `S` is (decidable or not). -/
theorem inPPoly_lenLang (S : Set ℕ) : InPPoly (lenLang S) := by
  classical
  refine ⟨Polynomial.C 1, fun n => ?_⟩
  obtain ⟨c, hc⟩ := computedBySize_const n (decide (n ∈ S))
  refine ⟨1, by simp, c, fun x => ?_⟩
  rw [hc]
  change decide (n ∈ S) = true ↔ (List.ofFn x).length ∈ S
  rw [List.length_ofFn, decide_eq_true_eq]

theorem lenLang_injective : Function.Injective lenLang := by
  intro S T h
  ext n
  have h' : List.replicate n false ∈ lenLang S ↔ List.replicate n false ∈ lenLang T := by rw [h]
  change (List.replicate n false).length ∈ S ↔ (List.replicate n false).length ∈ T at h'
  simpa using h'

/-- Uncountably many languages have polynomial-size circuits. -/
theorem not_countable_inPPoly : ¬ Set.Countable {L : Language Bool | InPPoly L} := by
  intro hcount
  have h1 : (lenLang ⁻¹' {L : Language Bool | InPPoly L}).Countable :=
    hcount.preimage_of_injOn lenLang_injective.injOn
  have h2 : lenLang ⁻¹' {L : Language Bool | InPPoly L} = Set.univ :=
    Set.eq_univ_of_forall fun S => inPPoly_lenLang S
  rw [h2, Set.countable_univ_iff] at h1
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective g hg

/-- **P ≠ P/poly as classes:** some language has polynomial-size circuits and
is not in P. -/
theorem exists_inPPoly_not_inP : ∃ L : Language Bool, InPPoly L ∧ ¬ InP L := by
  by_contra hcon
  push Not at hcon
  exact not_countable_inPPoly (countable_inP.mono fun L hL => hcon L hL)

#print axioms ofFn_surjective_length
#print axioms inPPoly_iff_lists
#print axioms eval_le_mul_pow
#print axioms exists_poly_le_shannon
#print axioms ofFn_mem_sliceLang
#print axioms exists_not_inPPoly
#print axioms inPPoly_lenLang
#print axioms lenLang_injective
#print axioms not_countable_inPPoly
#print axioms exists_inPPoly_not_inP

end PvsNpCertificates
```
