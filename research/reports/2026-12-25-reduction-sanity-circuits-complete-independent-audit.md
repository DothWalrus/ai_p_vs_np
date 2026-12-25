# Independent audit of `ReductionSanity.lean` and `CircuitsComplete.lean`

Date: 2026-12-25. Reviewer: independent adversarial agent. Scope:

- [`ReductionSanity.lean`](../../formalization/PvsNpCertificates/ReductionSanity.lean)
  (57 lines, 6 theorems, no definition; SHA-256 `bd005638…83dfba2d`; added in
  commit `b4a580b` and unchanged since);
- [`CircuitsComplete.lean`](../../formalization/PvsNpCertificates/CircuitsComplete.lean)
  (193 lines, 18 theorems, 4 definitions; SHA-256 `98518bf0…adf0159f`; added
  in commit `6759299`, changed once, in `c2a6819`, from `public section` to
  `@[expose] public section`);
- their descriptions in `docs/PROGRESS.md` (sections "Sanity checks on the
  statement" and "Shannon's circuit lower bound", and the list "What has not
  been done?"), `docs/GUIDE.md`, `docs/LEAN_VERIFICATION.md`, `README.md`,
  the three synthesis reports that mention them, and the two header
  comments. The documents were read at commit `1c61fd4`.

Both files were written by the coordinator from the appendices of earlier
audit reports (the [third audit](2026-12-23-composition-counting-independent-audit.md)
and the [closure and circuits audit](2026-12-24-closure-circuits-independent-audit.md))
and had no audit of their own. They were the last two registered Lean files
in that position.

The definitions they use were audited earlier and I did not re-audit them:
`InP`, `InNP` ([statement audit](2026-12-23-statement-independent-audit.md)),
`PolyTimeReducible`, `NPHard`, `NPComplete` (third audit), and the circuit
model of `Circuits.lean` (closure and circuits audit). I confirmed that the
two files use those same constants, and I tested the circuit evaluator again
against my own.

## Plain-language summary

These are two small files of supporting facts.

The first is about reductions, the tool by which one problem is shown to be
at least as hard as another. It says three things. A problem with no
yes-instances, and a problem with only yes-instances, can never be "NP-hard"
(as hard as everything in NP). If `B` is NP-hard and `B` reduces to `C`, then
`C` is NP-hard; this is the step that almost every later hardness proof in
the repository uses. And some problem is in neither P nor NP.

The second is about Boolean circuits. The repository proves Shannon's
theorem in the form "some function has no circuit with `2^n/(4n)` or fewer
gates". Read as "that function *needs* more than `2^n/(4n)` gates", this
presupposes that the function has a circuit at all. The file proves that
every Boolean function has one.

Outcome: **both files say what the documents say they say. I found no defect
in a Lean statement and no hole.**

- **Not NP-hard, with no hypothesis.** `¬ NPHard 0` and `¬ NPHard ⊤` assume
  nothing about P versus NP. What prevents a reduction to the empty language
  is the membership clause alone: a map `r` with `x ∈ A ↔ r x ∈ ∅` exists
  only for `A = ∅`, whatever `r` costs to compute, and NP contains a
  non-empty language. This is the standard textbook fact for many-one
  reductions.
- **These two are the only languages for which that is possible.** I proved
  in scratch (not in the repository) that every language in P reduces to
  every language that is neither empty nor full. So under P = NP every other
  language is NP-hard, and `NPHard firstBitLanguage ↔ PEqNP`: for the very
  language the file uses as its witness, non-hardness is equivalent to
  P ≠ NP.
- **`npHard_of_reducible` has the right direction**: from `NPHard B` and
  `B ≤ C` to `NPHard C`. The opposite direction is refutable in the
  repository (scratch, three lines).
- **Every function has a circuit, of unstated size.** The theorem is
  `∃ s, ComputedBySize n s f` for every `n` (0 included) and every
  `f : (Fin n → Bool) → Bool`. There is no size bound in the statement. The
  documents' "with no useful size bound" should say so.
- **The vacuity gap is closed.** For the function `f` given by
  `exists_function_requiring_size`, the least size of a circuit for `f`
  exists and exceeds `2^n/(4n)`. More generally, for every function the
  sizes of its circuits form an interval `[m, ∞)` (scratch).
- **Tests.** My own DNF builder gives a correct circuit, under the
  repository's `Circuit.eval`, for all 65 814 functions of at most four
  inputs and for 4 302 sampled functions of five and six inputs. My own
  evaluator agrees with `Circuit.eval` on 20 000 pseudo-random circuits. No
  mismatch.
- **Documents.** No sentence is stronger than what is proved in a way that
  matters. Five low-severity points (section 8) and ten places that still
  call the files unaudited.

## Verification level

| Item | Level |
| --- | --- |
| The 6 theorems of `ReductionSanity.lean` and the 18 of `CircuitsComplete.lean` | kernel-checked (recompiled by me, 30 s and 37 s; output byte-identical to the stored evidence) |
| That the statements match the prose, and that they are the standard facts | independently reviewed written judgement (this report) |
| Every language in P reduces to every language that is neither empty nor full; under `PEqNP`, `NPHard B ↔ B ≠ 0 ∧ B ≠ ⊤`; `NPHard firstBitLanguage ↔ PEqNP` | kernel-checked in scratch (Appendix A; `propext`, `Classical.choice`, `Quot.sound`); **not in the repository** |
| The opposite direction of `npHard_of_reducible` is false; `red_empty` and `red_univ` are equivalences; the two non-hardness facts without the first-bit language | kernel-checked in scratch (Appendix A) |
| Every function has a least circuit size; the sizes form `[m, ∞)`; "requires more than `k`" is equivalent to "the least size exists and exceeds `k`"; size 0 computes only the constant `false`; size 1 computes exactly the projections and constants; NOT of one input has least size 2 | kernel-checked in scratch (Appendix B) |
| My DNF builder and my evaluator against `Circuit.eval`; least sizes for at most two inputs by exhaustive search | numerical exploration by `#eval`, not proof |
| A size bound for the circuit of `exists_computedBySize` | not stated in Lean; my hand count of the construction is in section 3 |
| That `PolyTimeReducible`, `NPHard` and `Circuit` are the textbook notions | reviewed written judgement of the earlier audits; not re-examined |

I read both files completely, proofs included (they are short). Scratch
files (outside the repository, session-local, not kept): `S1.lean`
(statements and axioms of all 28 declarations), `S2.lean` (every constant
the two modules add, and what the printed theorems depend on), `S3.lean` (37
kernel-checked facts), `S4.lean`, `S4b.lean` (exploration), `S5.lean`,
`S6.lean` (which theorems depend on these files). The essential contents are
in the appendices. No sub-agent was used.

Replay:

```bash
cd formalization
./lakew env lean PvsNpCertificates/ReductionSanity.lean
./lakew env lean PvsNpCertificates/CircuitsComplete.lean
```

Compare with [`replay-ReductionSanity.txt`](../../formalization/evidence/replay-ReductionSanity.txt)
and [`replay-CircuitsComplete.txt`](../../formalization/evidence/replay-CircuitsComplete.txt).

## 1. Exact statements

Printed by `#check` and `#print` with `pp.fullNames` in a scratch file that
imports `PvsNpCertificates` and opens nothing. The prefix
`PvsNpCertificates.` is omitted below, and so are the binders
`{n s : ℕ} (c : Circuit n s) (g : Gate n s) (x : Fin n → Bool)` of the
helper lemmas of the second file.

### `ReductionSanity.lean` (6 theorems)

```lean
red_empty  : ∀ {A : Language Bool}, PolyTimeReducible A 0 → A = 0
red_univ   : ∀ {A : Language Bool}, PolyTimeReducible A ⊤ → A = ⊤
not_npHard_empty : ¬NPHard 0
not_npHard_univ  : ¬NPHard ⊤
npHard_of_reducible :
  ∀ {B C : Language Bool}, NPHard B → PolyTimeReducible B C → NPHard C
exists_not_inP_not_inNP : ∃ L, ¬InP L ∧ ¬InNP L
```

| Theorem | Meaning |
| --- | --- |
| `red_empty` | Only the empty language reduces to the empty language. |
| `red_univ` | Only the language of all bitstrings reduces to it. |
| `not_npHard_empty` | The empty language is not NP-hard. No hypothesis. |
| `not_npHard_univ` | The language of all bitstrings is not NP-hard. No hypothesis. |
| `npHard_of_reducible` | If `B` is NP-hard and `B` reduces to `C`, then `C` is NP-hard. |
| `exists_not_inP_not_inNP` | Some language is in neither P nor NP (not explicit). |

`0` and `⊤` are the empty language and the language of all bitstrings:
`(0 : Language Bool) = (∅ : Set (List Bool))` and
`(⊤ : Language Bool) = Set.univ` both hold by `rfl` (scratch).

### `CircuitsComplete.lean` (4 definitions, 18 theorems)

```lean
def emptyCircuit (n : ℕ) : Circuit n 0 := fun i => i.elim0
def xorCircuit : Circuit 2 6        -- in0, in1, or(0,1), and(0,1), not 3, and(2,4)
def Circuit.Has (c : Circuit n s) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ i, ∃ (hi : i < s), ∀ x, c.wire x i hi = f x
def Addable (n : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (s : ℕ) (c : Circuit n s), ∃ t c', (∀ g, c.Has g → c'.Has g) ∧ c'.Has f

Circuit.wire_snoc_last : (c.snoc g).wire x s h = g.eval x fun a => c.wire x ↑a ⋯
Circuit.wire_snoc'     : i < s → (c.snoc g).wire x i h = c.wire x i hi
Circuit.eval_eq_wire   : ∀ (c : Circuit n (s + 1)) x, c.eval x = c.wire x s ⋯
xorCircuit_eval        : ∀ (x : Fin 2 → Bool), xorCircuit.eval x = (x 0 ^^ x 1)
Circuit.Has.snoc       : c.Has f → ∀ (g : Gate n s), (c.snoc g).Has f
Circuit.has_snoc       : (c.snoc g).Has fun x => g.eval x fun a => c.wire x ↑a ⋯
addable_const   : ∀ n (b : Bool), Addable n fun x => b
addable_input   : ∀ n (j : Fin n), Addable n fun x => x j
Addable.not     : Addable n f → Addable n fun x => !f x
Addable.and     : Addable n f → Addable n g → Addable n fun x => f x && g x
Addable.or      : Addable n f → Addable n g → Addable n fun x => f x || g x
addable_literal : ∀ n (j : Fin n) (b : Bool), Addable n fun x => x j == b
addable_minterm : ∀ n (a : Fin n → Bool) (l : List (Fin n)),
  Addable n fun x => l.all fun j => x j == a j
addable_dnf     : ∀ n (f : (Fin n → Bool) → Bool) (L : List (Fin n → Bool)),
  Addable n fun x => L.any fun a => f a && (List.finRange n).all fun j => x j == a j
addable_all     : ∀ n (f : (Fin n → Bool) → Bool), Addable n f

exists_computedBySize   : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), ∃ s, ComputedBySize n s f
exists_computedBySizeLE : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), ∃ s, ComputedBySizeLE n s f
exists_function_with_large_min_size : ∀ (n : ℕ), 1 ≤ n →
  ∃ f s, 2 ^ n / (4 * n) < s ∧ ComputedBySize n s f ∧ ∀ t < s, ¬ComputedBySize n t f
```

| Declaration | Meaning |
| --- | --- |
| `emptyCircuit n` | The circuit with no gates (it outputs `false`). |
| `xorCircuit` | A 6-gate circuit for XOR of two inputs. |
| `c.Has f` | Some wire of `c` carries `f` on every input. |
| `Addable n f` | From any circuit one gets a circuit that carries everything the first carried, and `f`. |
| `Circuit.wire_snoc_last`, `wire_snoc'`, `eval_eq_wire` | Appending a gate: the new last wire has the gate's value, earlier wires keep theirs; the output of a non-empty circuit is its last wire. |
| `xorCircuit_eval` | `xorCircuit` computes XOR. |
| `Circuit.Has.snoc`, `Circuit.has_snoc` | Carrying survives appending a gate; the appended gate's function is carried. |
| `addable_const` … `addable_dnf` | Constants, inputs, negations, conjunctions, disjunctions, literals, minterms and disjunctions of minterms can be added. |
| `addable_all` | Every function can be added. |
| `exists_computedBySize` | **Every Boolean function of `n` inputs is the output of a circuit of some size.** No bound on the size. |
| `exists_computedBySizeLE` | The same with "size at most". |
| `exists_function_with_large_min_size` | For `n ≥ 1` some function has a least circuit size `s`, and `s > 2^n / (4n)` (natural-number division). |

### What the names resolve to

`PolyTimeReducible`, `NPHard`, `NPComplete` print as the definitions of
`Composition.lean`; `InP`, `InNP` as those of `Statement.lean`; `Gate`,
`Gate.eval`, `Circuit`, `Circuit.wire`, `Circuit.eval`, `Circuit.snoc`,
`ComputedBySize`, `ComputedBySizeLE` as those of `Circuits.lean`. I listed
every constant the two modules add to the environment: `ReductionSanity`
adds exactly its 6 theorems; `CircuitsComplete` adds 45 constants, namely
the 4 definitions, the 18 theorems and 23 compiler-generated ones (15 index
proofs of `xorCircuit`, one equation lemma, 7 auxiliary `simp` lemmas). No
axiom, no `opaque`, no instance, no `simp` attribute, and no declaration
with the name of an existing one. Nothing is shadowed.

## 2. `ReductionSanity.lean`: are these the standard facts?

**What prevents a reduction to the empty language.**
`PolyTimeReducible A B` is `∃ r, Nonempty (machine for r) ∧ ∀ x, x ∈ A ↔ r x ∈ B`.
With `B = ∅` the last clause reads `x ∈ A ↔ False`, so `A = ∅`; with
`B = Σ*` it reads `x ∈ A ↔ True`. The proofs of `red_empty` and `red_univ`
discard the machine (`obtain ⟨r, _, hr⟩`), and the same two lines prove the
statements for an arbitrary map `r` (scratch, `red_empty_any`,
`red_univ_any`). So the obstruction has nothing to do with running time. It
is the many-one form of the reduction: the answer to `x ∈ A` must be the
answer to one question `r x ∈ B`, and the empty language answers every
question the same way. The lemmas are exact: `PolyTimeReducible A 0 ↔ A = 0`
and `PolyTimeReducible A ⊤ ↔ A = ⊤` (scratch), so their hypotheses are
satisfiable.

**Nothing is assumed about P versus NP.** `not_npHard_empty` and
`not_npHard_univ` have no hypothesis and their proofs use neither `PEqNP`
nor `PNeNP` (checked on the dependency graph). The file's proof takes the
first-bit language, which is in NP (`inNP_firstBit`), has a member and has a
non-member. Less is needed: the full language is in NP and is not empty, the
empty language is in NP and is not full (scratch, `not_npHard_empty'`,
`not_npHard_univ'`, without `FirstBit.lean`).

**These are the standard facts, and the only ones of their kind.** The
textbook remark is: under many-one reductions `∅` and `Σ*` are never NP-hard,
and if P = NP every other language is NP-hard. The first half is the file.
The second half is not in the repository; the third audit asked for it
(its observation C1). I proved it in scratch from the repository's generic
transducer and composition theorem (Appendix A):

```lean
theorem reducible_of_inP {A B : Language Bool} (hA : InP A) (h0 : B ≠ 0) (h1 : B ≠ ⊤) :
    PolyTimeReducible A B
theorem npHard_iff_nontrivial_of_pEqNP (h : PEqNP) (B : Language Bool) :
    NPHard B ↔ B ≠ 0 ∧ B ≠ ⊤
theorem npComplete_iff_of_pEqNP (h : PEqNP) (B : Language Bool) :
    NPComplete B ↔ InP B ∧ B ≠ 0 ∧ B ≠ ⊤
theorem npHard_firstBit_iff : NPHard firstBitLanguage ↔ PEqNP
```

So the two statements of the file are the whole list: for any language `B`
other than these two, a proof of `¬ NPHard B` would prove `PNeNP`. For the
witness that the file itself uses, `¬ NPHard firstBitLanguage` is equivalent
to `PNeNP`. This also shows that reductions with a constant output exist in
the model, so the two non-hardness facts do not come from a shortage of
reductions.

The statements concern many-one reductions only. Under Turing reductions the
empty language would be NP-hard exactly when P = NP; the repository has no
such notion, and `docs/PROGRESS.md` says "as with textbook many-one
reductions".

**The direction of `npHard_of_reducible`.** Hypotheses `NPHard B` and
`PolyTimeReducible B C`, conclusion `NPHard C`: to show `C` hard, reduce a
known hard `B` *to* `C`. That is the right direction. The proof is
`polyTimeReducible_trans`; I re-proved it from `compComputableInPolyTime`.
The opposite direction is false in the repository: from
`∀ B C, NPHard C → PolyTimeReducible B C → NPHard B` one gets `NPHard 0`,
because the empty language is in NP and so reduces to the NP-complete
language of `exists_npComplete` (scratch, `wrong_direction_false`). The
hypotheses are satisfied by distinct languages (`Universal.U` and
`CircuitSat`, scratch).

**How much rests on it.** 16 direct uses in 13 files. On the dependency
graph, 88 of the 3 822 named theorems of the project, in 17 files, depend on
`npHard_of_reducible`. Two hardness proofs (`npHard_independentSet`,
`npHard_threeColorable`) write the same step out with
`polyTimeReducible_trans`; `Universal.npHard_U` and `npHard_circuitSat` are
direct and do not use it. `not_npHard_empty` and `not_npHard_univ` are used
once each, for `not_coNPHard_univ` and `not_coNPHard_empty` in `CoNP.lean`.
Nothing depends on `exists_not_inP_not_inNP`.

**`exists_not_inP_not_inNP`.** It is `exists_not_inNP` (a counting argument
of `NotAllInP.lean`) together with `inP_imp_inNP`; given P ⊆ NP it is
equivalent to `exists_not_inNP` (scratch). The language is not explicit, as
the documents say of `NotAllInP.lean`.

## 3. `CircuitsComplete.lean`: what is proved, and in which model

**The model** is the one of `Circuits.lean`, unchanged:

- a gate at position `i` is `input j` (`j : Fin n`), `const b`, `not a`,
  `and a b` or `or a b` with `a b : Fin i`, so it reads strictly earlier
  wires. The basis is {AND, OR, NOT} with constants; fan-in is at most two
  (the two arguments of a binary gate may coincide); fan-out is unbounded;
- `Circuit n s` is a list of exactly `s` such gates. Inputs enter through
  `input` gates, each of which counts as a gate; so do constant gates;
- there is one output, the value of the last gate; the circuit with no gates
  outputs `false`;
- `ComputedBySize n s f` is `∃ c : Circuit n s, c.eval = f`, an equality of
  functions `(Fin n → Bool) → Bool`. `ComputedBySizeLE` is "at most `s`", and
  `computedBySizeLE_iff` (in `Circuits.lean`) shows the two agree by padding.

**The statement.** `exists_computedBySize` is about functions of `n`-tuples
of bits, `(Fin n → Bool) → Bool`, not about bit lists or languages; the link
to languages is `InPPoly` in `PPoly.lean`. It holds for every `n`, including
`n = 0`. It gives **no size bound**: the conclusion is `∃ s`.

**The proof** builds a disjunctive normal form by appending gates to the
empty circuit, and adds one gate `and i i` so that the wire carrying `f` is
the last one. The list of assignments comes from `Finset.univ.toList`, hence
the axiom `Classical.choice`. By my count of the construction (not a Lean
statement) it uses `2 + Σ (2n + 2 + z(a))` gates, the sum over the
assignments `a` with `f a = true`, where `z(a)` is the number of zeros of
`a`; that is at most `2 + 2^n (3n + 2)`. For XOR of two inputs it gives 16
gates where 6 suffice. Lupanov's bound `(1 + o(1)) 2^n / n` is not
formalized, and the documents say that there is no matching upper bound.

**How the two statements combine.** `Circuits.lean` has

```lean
exists_function_requiring_size : ∀ (n : ℕ), 1 ≤ n →
  ∃ f, ∀ (s : ℕ), ComputedBySizeLE n s f → 2 ^ n / (4 * n) < s
```

For a fixed `f` and bound `k`, the inner statement
`∀ s, ComputedBySizeLE n s f → k < s` is equivalent to
`¬ ComputedBySizeLE n k f` (scratch, `requiring_iff_not`; no completeness
needed). It says "no circuit with at most `k` gates". A function with no
circuit at all would satisfy it for every `k` (scratch,
`vacuous_if_no_circuit`), and then "needs more than `k` gates" would be an
empty phrase. `exists_computedBySize` excludes that for every function:
`¬ ∀ k, ∀ s, ComputedBySizeLE n s f → k < s` (scratch, `not_forall_bound`).

`exists_function_with_large_min_size` does the combination for the function
of Shannon's bound: take the `f` of `exists_function_requiring_size`; by
`exists_computedBySize` the set of sizes of its circuits is not empty; take
its least element `s` (`Nat.find`); then `f` has a circuit with exactly `s`
gates and none with fewer, and the first theorem applied at `s` gives
`2^n/(4n) < s`. I re-derived it in six lines from the two statements alone.
In general (scratch):

```lean
theorem exists_min_size (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ s, ComputedBySize n s f ∧ ∀ t, t < s → ¬ ComputedBySize n t f
theorem sizes_eq_Ici (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ m, ∀ s, ComputedBySize n s f ↔ m ≤ s
theorem requiring_iff_min (n : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ) :
    (∀ s, ComputedBySizeLE n s f → k < s) ↔
      ∃ s, k < s ∧ ComputedBySize n s f ∧ ∀ t, t < s → ¬ ComputedBySize n t f
```

So the gap named by the closure and circuits audit (its defect C1) is
closed, for Shannon's function and for every other. The same reading
applies to the explicit instances of `Circuits.lean`: some function of 10
inputs has a least circuit size, and it is at least 76 (scratch,
`ten_inputs_min`).

**The size bound** in `exists_function_with_large_min_size` is
`2 ^ n / (4 * n) < s` with natural-number division, which is what the
documents quote. It is 0 for `n ≤ 3`, where the theorem says only that some
function is not the constant `false`. Because input gates count, a function
that depends on all its inputs needs `2n − 1` gates anyway (a written
argument, as the progress report says), so the bound is informative from
`n = 10` on (`25 ≥ 19`; at `n = 9` it is `14 < 17`).

**Hand-built instances and exploration.**

- Kernel-checked in scratch: a circuit of size 0 computes only the constant
  `false`; a circuit of size 1 computes exactly the projections and the two
  constants; NOT of one input has least size exactly 2;
  `xorCircuit.eval x = ((x 0 || x 1) && !(x 0 && x 1))`.
- Exploration: I wrote a circuit representation with untyped indices, my
  own evaluator (wire values computed in order), a converter to the
  repository's `Circuit`, and a DNF builder that shares the literal wires
  (not the construction of the file). For each function I checked that my
  circuit is well formed and that `Circuit.eval` and my evaluator both give
  the truth table on every input.

  | Inputs | Functions | Input evaluations | Failures | Sizes of my circuits |
  | --- | --- | --- | --- | --- |
  | 0 | all 2 | 2 | 0 | 1 to 2 |
  | 1 | all 4 | 8 | 0 | 3 to 4 |
  | 2 | all 16 | 64 | 0 | 5 to 12 |
  | 3 | all 256 | 2 048 | 0 | 7 to 30 |
  | 4 | all 65 536 | 1 048 576 | 0 | 9 to 72 |
  | 5 | 4 002 sampled | 128 064 | 0 | 11 to 135 |
  | 6 | 300 sampled | 19 200 | 0 | 150 to 270 |

- 20 000 pseudo-random well-formed circuits (0 to 5 inputs, 0 to 12 gates,
  with shared wires): `Circuit.eval` against my evaluator on all 209 982
  inputs, no mismatch.
- Exhaustive search with truth tables as wire values: all 2 893 circuits of
  size at most 4 on no input, all 224 896 of size at most 5 on one input,
  all 402 225 of size at most 5 on two inputs. The number of circuits of
  each size equals the product formula of `card_circuit`. Least sizes found:
  constant `false` 0; constant `true` and projections 1; negated input 2;
  AND, OR 3; NAND, NOR and the four functions of the form `x ∧ ¬y`, `x ∨ ¬y`
  4; XOR and XNOR are computed by no circuit of size at most 5. With
  `xorCircuit_eval` this makes 6 the least size of XOR in this model, so
  `xorCircuit` is optimal (exploration; the file does not claim it).

## 4. Circularity

None. `ReductionSanity.lean` imports `Composition`, `NotAllInP`, `FirstBit`;
`CircuitsComplete.lean` imports `Circuits` and, privately, `Mathlib.Tactic`.
Neither can see a hardness result. On the dependency graph the six theorems
of the first file use constants of `Statement`, `Composition`, `FirstBit`,
`NotAllInP`, `PSubsetNP`, `Determinism` only; `exists_computedBySize` uses
`Circuits` only, and `exists_function_with_large_min_size` adds `Counting`.
`exists_function_requiring_size` does not use `exists_computedBySize`, nor
the converse.

In the other direction: `npHard_circuitSat`, and through it every later
hardness theorem, depends on the helper `addable_all` of
`CircuitsComplete.lean` (97 named theorems in 18 files; the use is
`CSat.exists_circuit_has`, which `CSat.exists_lg` calls). No theorem outside
the file depends on its headline theorems `exists_computedBySize` and
`exists_function_with_large_min_size`: they matter for how Shannon's bound
is read, not as a step of another proof.

## 5. Hole search

No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`,
`extern`, `opaque`, `set_option`, macro, notation, `#eval`, `partial`,
`termination_by`, `decreasing_by`, `import all`, `private`, class, instance
or `decide` in either file, and no character outside the usual mathematical
symbols. The only attribute is `@[expose]` on the `public section` of
`CircuitsComplete.lean`, the module-system form of the other files; the
[circuit-satisfiability audit](2026-12-24-circuit-sat-independent-audit.md)
reviewed that change. `ReductionSanity.lean` has a plain `public section`
and no definition. One `classical` (for `Nat.find`) and six `by omega` index
proofs in `xorCircuit`.

Provenance, compared by program (`diff`, and a comparison of the text
without comments and blank lines). `CircuitsComplete.lean` is Appendix A of
the closure and circuits audit with three renamings (`c0`, `xorC`,
`xorC_eval` to `emptyCircuit`, `xorCircuit`, `xorCircuit_eval`), without two
`example`s and the unrelated `six_eleven`. Five of the six theorems of
`ReductionSanity.lean` are the third audit's replay snippet word for word
(`neither` renamed); `npHard_of_reducible` is the coordinator's one-line
form of a remark in that audit.

## 6. Recompilation and axiom lines

Both files: exit code 0, no warning, output byte-identical to the stored
evidence (6 and 4 lines). Every line lists `propext`, `Classical.choice`,
`Quot.sound`.

`ReductionSanity.lean` has 6 theorems and 6 `#print axioms` lines.

`CircuitsComplete.lean` has 18 theorems and 4 lines (`xorCircuit_eval`,
`exists_computedBySize`, `exists_computedBySizeLE`,
`exists_function_with_large_min_size`). Of the other 14, 13 are used in the
proofs of those four and so are covered by their lines.
`Circuit.eval_eq_wire` is not used by any of them; it is used by
`CSat.encCircuit_mem` in `CircuitSat.lean`, which has a line there. I
printed the axioms of all 18 theorems and 4 definitions in scratch: each is
a subset of the three standard axioms (`Circuit.eval_eq_wire`: `propext`
only; the three definitions other than `xorCircuit`: none).

## 7. Documents, sentence by sentence

| Where | Sentence (abridged) | Verdict |
| --- | --- | --- |
| PROGRESS, sanity section, status | "kernel-checked. Each file's axiom report lists only …" | True of `ReductionSanity.lean`. Update (R1). |
| PROGRESS, `ReductionSanity` bullet | "only the empty language reduces to the empty language and only the full language to the full language" | `red_empty`, `red_univ`. Accurate, and exact (they are equivalences). |
| same | "so neither is NP-hard (as with textbook many-one reductions)" | Accurate. The "so" also needs a language of NP that is neither; the sentence does not say that nothing is assumed about P versus NP (D5, R2). |
| same | "NP-hardness passes up along reductions" | `npHard_of_reducible`, right direction. Accurate. |
| same | "and `exists_not_inP_not_inNP`" | Exists as stated. |
| same | "These come from the third audit." | True; `npHard_of_reducible` is there as a remark. |
| PROGRESS, after the list | "elementary facts about the definitions. They say nothing about any hard language." | Accurate. |
| PROGRESS, `NotAllInP` bullet; README; statement synthesis | "so some language is in neither" | This is `exists_not_inP_not_inNP`. Accurate. |
| PROGRESS, Shannon section, status | "kernel-checked; classical prior art (Shannon 1949)" | Accurate. Update (R3). |
| PROGRESS, `Circuit n s` bullet | "the output is the last gate" | Accurate; the convention for no gates is in the Lean header only (D4, R4). |
| PROGRESS, `exists_function_requiring_size` bullet | "every circuit computing it has more than `2^n / (4n)` gates" | Accurate. |
| PROGRESS, `CircuitsComplete` bullet | "every Boolean function has a circuit, by a disjunctive normal form with no useful size bound" | The statement has no size bound at all (D1, R5). |
| same | "so the bound is not vacuous: `exists_function_with_large_min_size` gives a function whose minimum circuit size exists and exceeds `2^n / (4n)`" | Accurate (for `n ≥ 1`); see section 3. |
| PROGRESS, Shannon section | "There is no matching upper bound." | Accurate. |
| PROGRESS, "What has not been done?" | "`ReductionSanity.lean`, `CircuitsComplete.lean` … have had no independent review" | Out of date with this report (R6). |
| GUIDE, opening | "Two small files were not audited; the progress report names them." | Out of date (R7). |
| GUIDE, "What the audits add" | "Two files, `ReductionSanity` and `CircuitsComplete`, … have had no independent review." | Out of date (R8). |
| GUIDE, table of group 2 | "`ReductionSanity` — The empty and the full language are not NP-hard. — `not_npHard_empty` — Not independently reviewed." | Accurate but names one result of three, and not the one the later files use (D2, R9). |
| GUIDE, table of group 5 | "For every `n ≥ 1` some function of `n` bits has no circuit with `2^n / (4n)` or fewer gates … `CircuitsComplete` is not independently reviewed." | First part accurate; the row does not say what `CircuitsComplete` adds (R10). |
| GUIDE, "About the checking", "Open obligations" | "`ReductionSanity`, `CircuitsComplete` and the Python computation have had no independent review"; "An independent review of …" | Out of date for the two Lean files (R11, R12). |
| LEAN_VERIFICATION | the two list entries (four and two theorem names) | All six names exist, each with the three axioms. Accurate. |
| README, Shannon row | "every function has a circuit" | Accurate; the module list of the row omits `CircuitsComplete` (D3, R13). |
| session synthesis | table rows; "Shannon's bound could have been vacuous without a proof that every function has a circuit" | Accurate. "cover every source except …" out of date (R14). |
| NP-complete synthesis | the two statements quoted in Lean | Identical to the Lean statements. "ported from that audit, not separately reviewed": out of date, and "that audit" reads as the wrong one (D6, R15). |
| day-two synthesis | "No audit report covers: `ReductionSanity.lean`, `CircuitsComplete.lean`, …" | Out of date (R16). |

## 8. Defects

No defect in a Lean statement. No high or medium defect. No vacuous
hypothesis: the hypotheses of `red_empty`, `red_univ` and
`npHard_of_reducible` are satisfiable, the others have none besides
`1 ≤ n`.

**D1 (low; PROGRESS and the header of `CircuitsComplete.lean`; reads as
slightly more than proved).** "with no useful size bound" suggests a bound
that is merely weak. `exists_computedBySize` is `∃ s`, with no bound. The
header also omits `n ≥ 1` for the minimum-size statement. Replacements R5
and R17.

**D2 (low; GUIDE; incomplete).** The row for `ReductionSanity` gives one of
its three results. `npHard_of_reducible`, on which 88 theorems in 17 files
depend, is not mentioned anywhere in the guide, and the row for `NotAllInP`
says "in neither" while citing two theorems that give it only together with
`inP_imp_inNP`; the single statement is in `ReductionSanity`. Replacement
R9.

**D3 (low; README; incomplete).** The Shannon row says "every function has a
circuit" and lists the modules `Circuits`, `Counting`; the theorem is in
`CircuitsComplete`. Replacement R13.

**D4 (low; PROGRESS; a convention not stated).** The circuit with no gates
outputs `false`, so the constant `false` has minimum size 0. This is in the
header of `Circuits.lean` and not in the documents. Since the documents now
speak of a minimum circuit size, it belongs there. Replacement R4.

**D5 (information; PROGRESS).** The bullet does not say that the two
non-hardness statements are unconditional, nor what they rest on. Folded
into R2, together with the remark that the converse is not in the
repository.

**D6 (information; earlier reports).** The
[P/poly audit](2026-12-24-ppoly-independent-audit.md) lists
`CircuitsComplete.lean` among files "audited earlier (see the circuit
audit)". That audit is the source of the file, not a review of it; the file
did not exist when it was written. In the NP-complete synthesis "ported from
that audit" follows a sentence about the audit of `Universal.lean`, but the
source is Appendix A of the closure and circuits audit (R15). I give no
replacement for the audit report.

**D7 (low; coverage of axiom lines).** `CircuitsComplete.lean` prints the
axioms of 4 of its 18 theorems (section 6). Nothing is hidden. Suggested, as
a Lean change for the coordinator and not in `replacements.json`: add
`#print axioms Circuit.eval_eq_wire` (the one theorem that no line of the
file covers) and `#print axioms addable_all` (the lemma that the proof of
`npHard_circuitSat` uses).

**D8 (cosmetic; `CircuitsComplete.lean`).** `Circuit.Has.snoc` and
`Circuit.has_snoc` are two different lemmas with nearly the same name. The
docstring of `Addable` says that every circuit "extends" to one carrying
`f`; the definition asks only that the new circuit carry what the old one
carried (every use does build an extension). No statement is affected.

**Ten places are out of date after this report** (R6 to R8, the caveat
cells of R9 and R10, R11, R12, R14 to R16).

Replacements (17, in `replacements.json` of the session; 16 for documents
and one for the header of `CircuitsComplete.lean`, which the coordinator
defers):

| No. | File | Change |
| --- | --- | --- |
| R1 | PROGRESS | sanity section status: "independently audited", with the three reports that cover its nine files |
| R2 | PROGRESS | `ReductionSanity` bullet: no hypothesis; what the proof uses; the direction and use of `npHard_of_reducible`; link; the converse is not in the repository |
| R3 | PROGRESS | Shannon section status: "independently audited", two reports |
| R4 | PROGRESS | the circuit with no gates outputs `false` |
| R5 | PROGRESS | `CircuitsComplete` bullet: every `n`, some size, no bound stated; `n ≥ 1` for the minimum |
| R6 | PROGRESS | "What has not been done?": the two files were audited; the Python check was not |
| R7 | GUIDE | "Two small files were not audited" becomes "Each of the 47 files is in the scope of at least one report" |
| R8 | GUIDE | the two files were copied from audit appendices and audited later; link |
| R9 | GUIDE | row `ReductionSanity`: three results, two theorem names, new caveat |
| R10 | GUIDE | row `Counting`, `Circuits`, `CircuitsComplete`: second theorem name; what `CircuitsComplete` adds |
| R11, R12 | GUIDE | "About the checking" and "Open obligations": only the Python computation remains |
| R13 | README | add `CircuitsComplete` to the modules of the Shannon row |
| R14 to R16 | three synthesis reports | dated update notes |
| R17 | `CircuitsComplete.lean` | header: "no bound on the size", `n ≥ 1` |

R7 rests on a check I made at commit `1c61fd4`: each of the 47 registered
files is named in the scope paragraph of at least one audit report (45 by
earlier reports, 2 by this one). It must be re-checked if a file has been
added since.

## Conventions and my judgement

| Convention | For convenience? | Documented? | Judgement |
| --- | --- | --- | --- |
| Reductions are many-one (one question to the target) | inherited from `Composition.lean` | yes ("textbook many-one reductions") | The textbook notion. It is what makes the two trivial languages not NP-hard. |
| The witness for non-hardness is the first-bit language | yes | not in the documents (R2) | Any language of NP with a member, or with a non-member, would do. |
| Functions are on `Fin n → Bool`, one circuit per `n`, `n = 0` allowed | inherited | partly ("of `n` inputs") | Standard. The two functions of no input have least sizes 0 and 1. |
| Size counts every gate, input and constant gates included | inherited | yes | Acceptable; the documents give the translation to the usual measure. |
| The circuit with no gates outputs `false` | inherited | only in the Lean header (D4) | Harmless; it makes the least size of the constant `false` 0. |
| "Size exactly `s`" for `ComputedBySize` | inherited | yes ("by padding") | Harmless: the sizes of the circuits of a function form `[m, ∞)`. |
| Completeness by a DNF, no size bound | yes | yes, loosely (D1) | Enough for its purpose. An upper bound would be a separate theorem. |
| `Addable` asks for "carries the same functions", not "extends" | yes | docstring says "extends" (D8) | Internal; no statement depends on the difference. |

## What the tests did not cover

- The exploration stops at 6 inputs, exhaustively at 4. The exhaustive
  search for least sizes stops at 2 inputs and size 5. The general
  statements rest on the kernel.
- My evaluator and the converter share my reading of the model with
  `Circuits.lean`. An error common to both would not show, except that the
  kernel-checked scratch facts (sizes 0 and 1, NOT, XOR) and the count of
  circuits agree with it.
- The hand count of the size of the DNF of the proof (section 3) is not
  checked by Lean.
- No Turing machine was run. `reducible_of_inP` rests on the kernel, on
  `Universal.transducerComputable` and on `compComputableInPolyTime`, both
  audited earlier.
- `Composition.lean`, `FirstBit.lean`, `NotAllInP.lean`, `Circuits.lean`,
  `Counting.lean` and the definitions of P and NP were not re-audited.
- The dependency counts are over named theorems of project modules, read
  from the compiled environment; they are a description, not a proof
  obligation.
- `lakew build` and the replay script were not run (not permitted here).
- The Python formula-size computation, which the documents list beside these
  two files, is outside this audit and remains without an independent
  review.

## Unresolved steps and next obligations

1. The converse of the two non-hardness facts is not in the repository:
   `reducible_of_inP` and its corollaries (Appendix A, about 60 lines,
   compiled as shown in a non-module file; not tried inside a module). It
   needs `Universal.transducerComputable`, which `ReductionSanity.lean` does
   not import. A later file such as `CoNP.lean`, which already has
   `not_coNPHard_empty` and sees both `Universal.lean` and `FirstBit.lean`,
   is a possible place. Adding it would close what is left of observation C1
   of the third audit.
2. No upper bound on circuit size is stated: neither the `O(n · 2^n)` of the
   DNF nor Lupanov's `(1 + o(1)) 2^n / n`. Without one, the repository knows
   that minimum sizes exist and that some exceed `2^n/(4n)`, and nothing
   about how large they can be.
3. Optional lemmas (Appendix B, a few lines each): `exists_min_size`,
   `sizes_eq_Ici`, `size_zero_iff`, `size_one_iff`.
4. Axiom lines for `Circuit.eval_eq_wire` and `addable_all` (D7).
5. That 6 is the least size of XOR on two inputs was found by search, not
   proved.

## Scope and outcome of this review

Performed: exact statements and definitions by `#check` and `#print`; a
listing of every constant the two modules add; reading of both files in
full; whether the facts are the textbook ones, with the converse proved in
scratch; the direction of `npHard_of_reducible` and a refutation of the
opposite one; how `exists_computedBySize` and
`exists_function_requiring_size` combine, re-derived and generalized in
scratch; `#eval` comparison of `Circuit.eval` with my own evaluator and DNF
builder on 70 116 functions and 20 000 random circuits; exhaustive search
for least sizes on at most two inputs; hole search; circularity and
dependents on the dependency graph; a comparison of each file with the audit
appendix it came from; recompilation and comparison with the evidence; every
sentence about the two files in the four documents, the three synthesis
reports and the headers.

Not performed: a re-audit of imported files; `lakew build` and the replay
script.

Three of my first scratch proofs failed to compile (a looping `simp` on
`Circuit.wire`, a rewrite in the wrong direction, a goal that was not
beta-reduced) and were repaired; a first, unmemoised version of the
dependency count was too slow and was stopped. These were faults of my
scratch files. No check of the repository failed.

Verdict: **accepted. No high or medium defect; no defect in a Lean
statement.** `ReductionSanity.lean` states the standard facts about
many-one reductions, unconditionally, and `npHard_of_reducible` has the
right direction. `CircuitsComplete.lean` proves that every Boolean function
has a circuit of some size in the model of `Circuits.lean`, with no size
bound, and this does make Shannon's bound a statement about a minimum that
exists. With this report every registered Lean file has been in the scope of
at least one independent audit. The documents need the small corrections
listed above.

## Appendix A: reductions (scratch, kernel-checked)

Header used: `import PvsNpCertificates`, `import Mathlib.Tactic`,
`open PvsNpCertificates Turing Computability`, in a non-module file outside
the repository. Standard three axioms or fewer for every declaration.

```lean
/-- Only the correctness clause of a reduction is used: no machine. -/
theorem red_empty_any {A : Language Bool} (r : List Bool → List Bool)
    (hr : ∀ x, x ∈ A ↔ r x ∈ (0 : Language Bool)) : A = 0 := by
  ext x
  exact ⟨fun hx => (hr x).mp hx, fun hx => (Language.notMem_zero x hx).elim⟩

theorem red_univ_any {A : Language Bool} (r : List Bool → List Bool)
    (hr : ∀ x, x ∈ A ↔ r x ∈ (⊤ : Language Bool)) : A = ⊤ := by
  ext x
  exact ⟨fun _ => trivial, fun _ => (hr x).mpr trivial⟩

theorem red_empty_iff {A : Language Bool} : PolyTimeReducible A 0 ↔ A = 0 :=
  ⟨red_empty, fun h => by subst h; exact polyTimeReducible_refl _⟩

theorem red_univ_iff {A : Language Bool} : PolyTimeReducible A ⊤ ↔ A = ⊤ :=
  ⟨red_univ, fun h => by subst h; exact polyTimeReducible_refl _⟩

/-- Without the first-bit language: the full language is in NP and is not
empty; the empty language is in NP and is not full. -/
theorem not_npHard_empty' : ¬ NPHard (0 : Language Bool) := fun h => by
  obtain ⟨r, -, hr⟩ := h ⊤ inNP_univ
  exact Language.notMem_zero (r []) ((hr []).mp trivial)

theorem not_npHard_univ' : ¬ NPHard (⊤ : Language Bool) := fun h => by
  obtain ⟨r, -, hr⟩ := h 0 inNP_empty
  exact Language.notMem_zero [] ((hr []).mpr trivial)

theorem npHard_ne_empty {B : Language Bool} (h : NPHard B) : B ≠ 0 :=
  fun e => not_npHard_empty (e ▸ h)

theorem npHard_ne_univ {B : Language Bool} (h : NPHard B) : B ≠ ⊤ :=
  fun e => not_npHard_univ (e ▸ h)

/-- The opposite direction of `npHard_of_reducible` is refutable. -/
theorem wrong_direction_false :
    ¬ ∀ B C : Language Bool, NPHard C → PolyTimeReducible B C → NPHard B := by
  intro h
  obtain ⟨U, hU⟩ := exists_npComplete
  exact not_npHard_empty (h 0 U hU.2 (hU.2 0 inNP_empty))

/-- Every language in P reduces to every language that is neither empty nor
full: decide, then write a fixed member or a fixed non-member. -/
theorem reducible_of_inP {A B : Language Bool} (hA : InP A) (h0 : B ≠ 0) (h1 : B ≠ ⊤) :
    PolyTimeReducible A B := by
  obtain ⟨dec, hdec, ⟨C⟩⟩ := hA
  obtain ⟨y, hy⟩ : ∃ y, y ∈ B := by
    by_contra h
    push Not at h
    exact h0 (by
      ext x
      exact ⟨fun hx => (h x hx).elim, fun hx => (Language.notMem_zero x hx).elim⟩)
  obtain ⟨n, hn⟩ : ∃ n, n ∉ B := by
    by_contra h
    push Not at h
    exact h1 (by
      ext x
      exact ⟨fun _ => trivial, fun _ => h x⟩)
  let δ : Unit → Bool → Unit × List Bool := fun _ b => ((), if b then y else n)
  let fin : Unit → List Bool := fun _ => []
  have T := Universal.transducerComputable encodeBool δ fin ()
  refine ⟨fun x => Universal.trRun δ fin () (encodeBool (dec x)),
    ⟨compComputableInPolyTime C T⟩, fun x => ?_⟩
  rw [hdec x]
  have e : ∀ b : Bool, Universal.trRun δ fin () (encodeBool b) = if b then y else n := by
    intro b
    show Universal.trRun δ fin () [b] = _
    simp [Universal.trRun, δ, fin]
  show dec x = true ↔ Universal.trRun δ fin () (encodeBool (dec x)) ∈ B
  rw [e]
  cases dec x <;> simp [hy, hn]

/-- Under P = NP a language is NP-hard exactly when it is neither empty nor
full. -/
theorem npHard_iff_nontrivial_of_pEqNP (h : PEqNP) (B : Language Bool) :
    NPHard B ↔ B ≠ 0 ∧ B ≠ ⊤ :=
  ⟨fun hB => ⟨npHard_ne_empty hB, npHard_ne_univ hB⟩,
   fun ⟨h0, h1⟩ A hA => reducible_of_inP (h A hA) h0 h1⟩

/-- Refuting NP-hardness of any other language would prove P ≠ NP. -/
theorem pNeNP_of_nontrivial_not_npHard {B : Language Bool} (h0 : B ≠ 0) (h1 : B ≠ ⊤)
    (hB : ¬ NPHard B) : PNeNP :=
  pNeNP_iff_not_pEqNP.mpr fun h => hB ((npHard_iff_nontrivial_of_pEqNP h B).mpr ⟨h0, h1⟩)

/-- Under P = NP the NP-complete languages are the languages of P other than
the two trivial ones. -/
theorem npComplete_iff_of_pEqNP (h : PEqNP) (B : Language Bool) :
    NPComplete B ↔ InP B ∧ B ≠ 0 ∧ B ≠ ⊤ :=
  ⟨fun hB => ⟨h B hB.1, npHard_ne_empty hB.2, npHard_ne_univ hB.2⟩,
   fun ⟨hP, h0, h1⟩ => ⟨inP_imp_inNP B hP, (npHard_iff_nontrivial_of_pEqNP h B).mpr ⟨h0, h1⟩⟩⟩

/-- For a language of P that is neither empty nor full, NP-hardness is
equivalent to P = NP. -/
theorem npHard_iff_pEqNP_of_inP {B : Language Bool} (hP : InP B) (h0 : B ≠ 0) (h1 : B ≠ ⊤) :
    NPHard B ↔ PEqNP :=
  ⟨fun hB A hA => inP_of_reducible (hB A hA) hP,
   fun h => (npHard_iff_nontrivial_of_pEqNP h B).mpr ⟨h0, h1⟩⟩

theorem npHard_firstBit_iff : NPHard firstBitLanguage ↔ PEqNP :=
  npHard_iff_pEqNP_of_inP inP_firstBit firstBit_ne_empty firstBit_ne_univ
```

## Appendix B: circuits (scratch, kernel-checked)

Same header. Standard three axioms or fewer for every declaration.

```lean
/-- Every function has a least circuit size. -/
theorem exists_min_size (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ s, ComputedBySize n s f ∧ ∀ t, t < s → ¬ ComputedBySize n t f := by
  classical
  have hex := exists_computedBySize n f
  exact ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩

/-- The sizes at which `f` is computed form an interval `[m, ∞)`. -/
theorem sizes_eq_Ici (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ m, ∀ s, ComputedBySize n s f ↔ m ≤ s := by
  obtain ⟨m, hm, hmin⟩ := exists_min_size n f
  refine ⟨m, fun s => ⟨fun h => ?_, fun h => hm.mono h⟩⟩
  by_contra hlt
  exact hmin s (not_le.mp hlt) h

/-- Without completeness: the statement of `exists_function_requiring_size`
for a bound `k` says exactly "no circuit with at most `k` gates". -/
theorem requiring_iff_not (n : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ) :
    (∀ s, ComputedBySizeLE n s f → k < s) ↔ ¬ ComputedBySizeLE n k f := by
  constructor
  · intro h hk
    exact lt_irrefl k (h k hk)
  · intro h s hs
    by_contra hle
    obtain ⟨t, hts, ht⟩ := hs
    exact h ⟨t, hts.trans (not_lt.mp hle), ht⟩

/-- With completeness: it says "the minimum size exists and exceeds `k`". -/
theorem requiring_iff_min (n : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ) :
    (∀ s, ComputedBySizeLE n s f → k < s) ↔
      ∃ s, k < s ∧ ComputedBySize n s f ∧ ∀ t, t < s → ¬ ComputedBySize n t f := by
  constructor
  · intro h
    obtain ⟨s, hs, hmin⟩ := exists_min_size n f
    exact ⟨s, h s ⟨s, le_rfl, hs⟩, hs, hmin⟩
  · rintro ⟨s, hks, hs, hmin⟩ u ⟨t, htu, ht⟩
    by_contra hle
    have hts : t < s := by omega
    exact hmin t hts ht

/-- The vacuous reading: a function with no circuit would satisfy the
statement for every bound. -/
theorem vacuous_if_no_circuit (n : ℕ) (f : (Fin n → Bool) → Bool)
    (h : ∀ s, ¬ ComputedBySize n s f) (k : ℕ) : ∀ s, ComputedBySizeLE n s f → k < s :=
  fun _ ⟨t, _, ht⟩ => (h t ht).elim

/-- Completeness excludes it. -/
theorem not_forall_bound (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ¬ ∀ k, ∀ s, ComputedBySizeLE n s f → k < s := by
  intro h
  obtain ⟨s, hs⟩ := exists_computedBySize n f
  exact lt_irrefl s (h s s ⟨s, le_rfl, hs⟩)

/-- Size 0: only the constant `false`. -/
theorem size_zero_iff (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ComputedBySize n 0 f ↔ f = fun _ => false := by
  constructor
  · rintro ⟨c, rfl⟩
    funext x
    simp [Circuit.eval]
  · rintro rfl
    exact ⟨emptyCircuit n, by funext x; simp [Circuit.eval]⟩

/-- Size 1: exactly the projections and the constants. -/
theorem size_one_iff (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ComputedBySize n 1 f ↔ (∃ j, f = fun x => x j) ∨ ∃ b, f = fun _ => b := by
  constructor
  · rintro ⟨c, rfl⟩
    rcases hc : c ⟨0, by omega⟩ with j | b | a | ⟨a, b⟩ | ⟨a, b⟩
    · left
      refine ⟨j, ?_⟩
      funext x
      rw [Circuit.eval_eq_wire, Circuit.wire, hc]
      rfl
    · right
      refine ⟨b, ?_⟩
      funext x
      rw [Circuit.eval_eq_wire, Circuit.wire, hc]
      rfl
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · exact Fin.elim0 a
  · rintro (⟨j, rfl⟩ | ⟨b, rfl⟩)
    · exact computedBySize_projection n j
    · exact computedBySize_const n b

/-- NOT of one input needs exactly two gates. -/
theorem not_min_size :
    ComputedBySize 1 2 (fun x => !x 0) ∧
      ∀ t, t < 2 → ¬ ComputedBySize 1 t (fun x => !x 0) := by
  refine ⟨⟨((emptyCircuit 1).snoc (.input 0)).snoc (.not ⟨0, by omega⟩), ?_⟩, ?_⟩
  · funext x
    simp [Circuit.eval_snoc, Circuit.wire_snoc_last, Gate.eval]
  · intro t ht h
    have h1 : ComputedBySize 1 1 (fun x : Fin 1 → Bool => !x 0) := h.mono (by omega)
    rcases (size_one_iff 1 _).mp h1 with ⟨j, hj⟩ | ⟨b, hb⟩
    · have hj' := congrFun hj (fun _ => true)
      simp at hj'
    · have h1 := congrFun hb (fun _ => true)
      have h2 := congrFun hb (fun _ => false)
      simp at h1 h2
      exact absurd (h1.symm.trans h2) (by decide)

/-- With completeness the explicit instance of `Circuits.lean` reads as a
minimum size. -/
theorem ten_inputs_min :
    ∃ (f : (Fin 10 → Bool) → Bool) (s : ℕ), 75 < s ∧ ComputedBySize 10 s f ∧
      ∀ t, t < s → ¬ ComputedBySize 10 t f := by
  obtain ⟨f, hf⟩ := exists_ten_input_function_requiring_76_gates
  obtain ⟨s, hs, hmin⟩ := exists_min_size 10 f
  refine ⟨f, s, ?_, hs, hmin⟩
  by_contra hle
  exact hf ⟨s, not_lt.mp hle, hs⟩
```

## Appendix C: the exploration (scratch, `#eval`, not proof)

The representation, the evaluator and the converter used for the tables of
section 3. `dnf n tt` (not shown) writes `n` input gates, `n` NOT gates, an
AND chain per true row of the truth table `tt`, an OR chain over the rows
and a final copy gate; the search for least sizes enumerates gate lists with
truth tables as wire values.

```lean
inductive RGate
  | input (j : Nat) | const (b : Bool) | not (a : Nat) | and (a b : Nat) | or (a b : Nat)

def evalRaw (gs : Array RGate) (x : Nat → Bool) : Bool := Id.run do
  let mut w : Array Bool := #[]
  for g in gs do
    let v := match g with
      | .input j => x j
      | .const b => b
      | .not a => !(w[a]!)
      | .and a b => w[a]! && w[b]!
      | .or a b => w[a]! || w[b]!
    w := w.push v
  return if w.size = 0 then false else w[w.size - 1]!

def toGate (n i : Nat) : RGate → Gate n i
  | .input j => if h : j < n then .input ⟨j, h⟩ else .const false
  | .const b => .const b
  | .not a => if h : a < i then .not ⟨a, h⟩ else .const false
  | .and a b => if h : a < i ∧ b < i then .and ⟨a, h.1⟩ ⟨b, h.2⟩ else .const false
  | .or a b => if h : a < i ∧ b < i then .or ⟨a, h.1⟩ ⟨b, h.2⟩ else .const false

def toCircuit (n : Nat) (gs : Array RGate) : Circuit n gs.size := fun i => toGate n i gs[i]

-- for the truth table `tt` and every input mask `m < 2 ^ n`:
--   (toCircuit n (dnf n tt)).eval (fun j => m.testBit j) == tt.testBit m
--   evalRaw (dnf n tt) (fun j => m.testBit j)            == tt.testBit m
```
