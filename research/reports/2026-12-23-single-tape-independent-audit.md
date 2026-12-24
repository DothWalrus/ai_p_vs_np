# Independent audit of the single-tape definitions and the single-tape-to-stack simulation

Date: 2026-12-23. Reviewer: independent adversarial agent. Scope:
[`SingleTape.lean`](../../formalization/PvsNpCertificates/SingleTape.lean),
[`SingleTapeToStack.lean`](../../formalization/PvsNpCertificates/SingleTapeToStack.lean),
and the section "Comparison with single-tape machines" of
[`docs/PROGRESS.md`](../../docs/PROGRESS.md). `Statement.lean` was audited
[separately](2026-12-23-statement-independent-audit.md).
`StackToSingleTape.lean` (in progress elsewhere) is out of scope and was not
read.

## Plain-language summary

The repository states P versus NP on Mathlib's multi-stack machines. To tie
that to the textbook, it now also defines P and NP on a one-tape Turing
machine and proves that everything the one-tape machine can do in polynomial
time, the multi-stack machine can too. This audit asked: is the one-tape
definition really the textbook one, does the proved theorem say what the
documents say, and is there anything in the definition that would make the
missing opposite direction impossible for a silly reason?

Outcome:

- **No defect found in the definitions.** `SingleTapePolyTime`,
  `SingleTapeInP` and `SingleTapeInNP` define the textbook classes P and NP
  up to the usual model conventions. Every difference from Sipser's and
  Arora–Barak's definitions is listed below; each changes running time by at
  most a constant or linear factor and none changes the class. This
  conclusion is a written argument, not a Lean proof.
- **No defect found in the theorems.** The three statements are exactly what
  the documents say, with no hole, extra axiom, shadowed definition or
  weakened option.
- **The unused hypotheses on `embed` are harmless.** The proof discards
  "injective" and "never blank". I proved in a scratch file that dropping
  both hypotheses from the definition gives the same predicate (for a finite
  input alphabet), so they are a normal form of the witness and not a
  restriction of the class.
- **No obstruction to the converse found.** I could not construct any `α`,
  `αΓ`, `ea`, `g` for which the multi-stack side holds and the single-tape
  side fails. The converse's real proof obligations are listed in the
  section on the converse.
- **One documentation point of substance.** The two proved inclusions do
  *not* give any implication, in either direction, between `PEqNP` and the
  single-tape form of "P = NP". The PROGRESS section does not claim one, but
  "at least as large" invites that reading; replacement text is given. Two
  sentences become stale once this report is linked.

Nothing here bears on whether P equals NP.

## Verification level

| Item | Level |
| --- | --- |
| `tm2_of_singleTape`, `inP_of_singleTapeInP`, `inNP_of_singleTapeInNP` | kernel-checked (recompiled for this audit, exit 0, no warnings) |
| `singleTape_classes_of_equiv` | conditional kernel-checked; one half of each hypothesis is still unproved |
| "`SingleTapeInP`/`SingleTapeInNP` are textbook P/NP" | reviewed written argument, not formalized |
| Scratch lemmas A–E below | compiled against the pinned project in a scratch directory; **not** in the repository, not registered, not replay evidence. The source is reproduced in the appendix |
| "The converse is true and has no definitional obstruction" | written argument only |

Replay commands, from the repository root (read-only):

```sh
./formalization/lakew env lean PvsNpCertificates/SingleTape.lean
./formalization/lakew env lean PvsNpCertificates/SingleTapeToStack.lean
```

Both printed only axiom reports listing `propext`, `Classical.choice`,
`Quot.sound`, matching
[`replay-SingleTape.txt`](../../formalization/evidence/replay-SingleTape.txt)
and
[`replay-SingleTapeToStack.txt`](../../formalization/evidence/replay-SingleTapeToStack.txt).
I did not run `lakew build` or the replay script.

## 1. The definitions

### Exact statement

```lean
def SingleTapePolyTime {α αΓ : Type} (ea : α → List αΓ) (g : α → Bool) : Prop :=
  ∃ (Γ Λ : Type) (_ : Fintype Γ) (_ : Inhabited Γ) (_ : Fintype Λ) (_ : Inhabited Λ)
    (M : TM0.Machine Γ Λ) (embed : αΓ → Γ) (accept : Λ → Bool) (p : Polynomial ℕ),
    Function.Injective embed ∧ (∀ s, embed s ≠ default) ∧
    ∀ a, ∃ n ≤ p.eval (ea a).length, ∃ c : TM0.Cfg Γ Λ,
      (flip bind (TM0.step M))^[n] (some (TM0.init ((ea a).map embed))) = some c ∧
      TM0.step M c = none ∧ accept c.q = g a
```

`SingleTapeInP L` is `∃ decide, (∀ x, x ∈ L ↔ decide x = true) ∧
SingleTapePolyTime encodeBits decide`. `SingleTapeInNP L` is `∃ verify p,
SingleTapePolyTime encodePair verify ∧ ∀ x, x ∈ L ↔ ∃ c, c.length ≤ p.eval
x.length ∧ verify (x, c) = true`.

Mathlib primitives read (pinned revision, `PostTuringMachine.lean` and
`Tape.lean`): `TM0.Stmt Γ` is `move d | write a`; `TM0.Machine Γ Λ` is
`Λ → Γ → Option (Λ × Stmt Γ)`; `TM0.Cfg` is a state and a `Tape Γ`;
`TM0.step M ⟨q, T⟩ = (M q T.head).map …`, which changes the state and either
moves the head one cell or overwrites the head cell; `TM0.init l = ⟨default,
Tape.mk₁ l⟩`; `Tape.mk₁ l = Tape.mk₂ [] l` has head `l.headI`, all blanks to
the left, `l.tail` followed by blanks to the right. A `Tape` is a head symbol
and two `ListBlank`s, lists modulo trailing blanks.

### Attempts to break it

**Existential types and instances.** `Γ`, `Λ` and their `Fintype` and
`Inhabited` instances are chosen by the witness. The body never uses the
`Fintype` data, so `∃ _ : Fintype Γ` means exactly "Γ is finite". The
`Inhabited` instances fix the blank and the start state; any choice is a
legitimate machine, and `Tape.mk₁` and `TM0.init` use the chosen ones
consistently. There is no way to pick an instance that gives the machine
extra information: all it ever sees is the tape built from `ea a`. `Γ Λ :
Type` (universe 0) loses nothing, since every finite type is equivalent to
some `Fin k`.

**Arbitrary transition function.** `M` is any function, with no
computability requirement. Its domain `Λ × Γ` and codomain are finite, so it
is a finite table; every such function is computable. One `M` serves all
input lengths, so there is no non-uniformity. The same holds for `accept` and
`embed`. The only infinite object in a witness is `g` itself, which is the
thing being classified.

**Step granularity.** A `TM0` step moves or writes, never both. A textbook
step (write, move, change state) is two `TM0` steps through an intermediate
state. Conversely a `TM0` write is a textbook write-and-move-right followed
by a rewrite-and-move-left, and a `TM0` move is a textbook step that rewrites
the symbol read. The factor is at most 2 each way.

**Tape and head.** The tape is two-way infinite; Sipser's is one-way. A
two-way tape is simulated on a one-way tape by folding, with constant
overhead and a larger alphabet; the other direction is immediate up to
Sipser's "stay put at the left end" rule, which a marker handles. The head
starts on the first input symbol, as in the textbook. On empty input the tape
is entirely blank and the head reads the blank; because `embed` never
produces the blank, the machine can tell. Scratch lemma C confirms this by
exhibiting a machine deciding "is the input empty" (one step on `[]`, zero
otherwise).

**`embed`: injective and never blank.** This is the textbook requirement
Σ ⊆ Γ ∖ {⊔} with `αΓ` playing Σ. `Γ` may contain further work symbols.
Behaviour is required only on tapes that encode inputs, which is the textbook
convention. A machine cannot "exploit" non-input symbols: the initial tape
contains only embedded symbols and blanks, and nothing but the machine
writes. Injectivity ensures distinct input symbols remain distinct;
non-blankness ensures that the input length is recoverable (otherwise
`[s]` and `[s, s']` with `embed s' = default` give the *same* `Tape`).

Are the conditions too strong or too weak? Neither. Removing them can only
make the predicate easier to satisfy, and scratch lemma E (`neutral`) proves
that it does not: from any witness without the two conditions one gets a
witness with them, same states, same polynomial, same step count, over the
alphabet `Γ ⊕ αΓ` with `embed := Sum.inr`, the new machine treating
`Sum.inr s` as the old machine treated `embed s`. So the two conditions are
provably class-neutral whenever `αΓ` is finite. When `αΓ` is infinite the
injectivity condition makes `SingleTapePolyTime` false for every `g`
(scratch lemma B′); the multi-stack side is also uninhabited there, because
`FinTM2` requires a finite input-stack alphabet equivalent to `αΓ`. The two
notions agree on that degenerate case.

**The halting and time condition.** `(flip bind (TM0.step M))^[n] (some c₀) =
some c` says the run from `c₀` survives `n` steps and is then at `c`;
`TM0.step M c = none` says `c` has no successor. Together: the machine halts
after exactly `n` steps in configuration `c`. The step function is
deterministic, so `n` and `c` are unique: scratch lemma A (`halt_unique`)
proves this for an arbitrary `f : α → Option α`. Hence `n` cannot be chosen
to cheat, the answer `accept c.q` is well defined, and `n ≤ p.eval |ea a|`
is the statement "halts within the bound". `n = 0` is allowed (a machine
that halts at once), which is the textbook count.

Halting is "no transition for this state and symbol" and the answer is a
Boolean function of the halting state. The textbook has two distinguished
halting states. Given a textbook machine, make `q_accept` and `q_reject`
transition-free and set `accept q_accept = true`. Given a machine here, send
each transition-free pair `(q, s)` to `q_accept` or `q_reject` according to
`accept q`: one extra step. The requirement holds for every `a`, so the
machine is a decider on all inputs, not a recogniser.

**Time measured in `(ea a).length`.** For `encodeBits` this is `|x|`. For
`encodePair` it is `|x| + |c|`, the length of the verifier's whole input,
which is Arora–Barak's convention. The verifier must be total and polynomial
on *all* pairs, including over-long certificates; so must Arora–Barak's.
Sipser measures the verifier's time in `|x|` alone; the two conventions give
the same class because a verifier may ignore all but the first `p(|x|)`
certificate symbols, and under the bound `|c| ≤ p(|x|)` a polynomial in
`|x| + |c|` is a polynomial in `|x|`. Arora–Barak ask for certificates of
length exactly `p(|x|)`; "at most" is equivalent by padding. `Polynomial ℕ`
bounds are the same as `O(n^k)` bounds; the constant term covers `n = 0`.

**Tagged pair encoding.** `encodePair (x, c)` is `x` with each bit tagged
`inl`, then `c` tagged `inr`, over the four-letter alphabet `Bool ⊕ Bool`.
It is injective and length-preserving. A textbook encoding `x#c` over
`{0,1,#}` and this one are interconvertible on one tape in linear time (the
tagged form needs no shifting: the boundary is the first `inr` symbol or the
first blank). Binary-only textbook encodings (bit doubling and a delimiter)
cost another linear factor and one linear-time pass. Strings in
`List (Bool ⊕ Bool)` that are not encodings (an `inr` before an `inl`)
carry no requirement, as usual.

**`SingleTapeInP` through an existential `decide`.** `decide` is forced to
be the characteristic function of `L`, so this is "the characteristic
function of `L` is single-tape polynomial time". No slack.

**Vacuity.** Scratch lemma B: every constant function is
`SingleTapePolyTime` for any finite `αΓ`. Scratch lemma D: some language is
in neither `SingleTapeInP` nor `SingleTapeInNP` (from
`exists_not_inP_not_inNP` and the two inclusions). The definitions are
neither empty nor everything.

**`singleTape_classes_of_equiv`.** Pure bookkeeping: it rewrites one
conjunct under two existentials. It has mathematical content only through
its hypotheses, whose forward halves are now `tm2_of_singleTape` and whose
backward halves are the open converse. It should be described as conditional
kernel-checked wherever it is cited. It is correct that the hypotheses
quantify over all `decide` and all `verify`.

### Verdict and residual differences

**Verdict: faithful.** I found no way to enlarge or shrink the classes.
Residual differences from Sipser, *Introduction to the Theory of
Computation* (Turing machine, Definition 3.3; P, Definition 7.12; verifier
and NP, Definitions 7.18–7.19) and Arora–Barak, *Computational Complexity*
(Turing machine, Section 1.2; P, Section 1.6; NP, Definition 2.1). The
definition numbers are from memory and were not rechecked against the books.

| # | Here | Textbook | Changes the class? |
| --- | --- | --- | --- |
| 1 | Two-way infinite tape | Sipser: one-way; A–B: several one-way tapes with a read-only input tape | No. Folding is linear; A–B Claim 1.6 gives quadratic for several tapes |
| 2 | A step moves or writes | A step writes and moves | No. Factor at most 2 each way |
| 3 | Halts when `M q s = none` | Distinguished accept and reject states | No. At most one extra step |
| 4 | Answer is `accept` of the halting state | Accept state or reject state (A–B: output on a tape) | No |
| 5 | Input alphabet is a separate type with an injective non-blank `embed` | Σ ⊆ Γ ∖ {⊔} | No; identical up to renaming (see lemma E) |
| 6 | Bound `n ≤ p(|input|)`, `p ∈ ℕ[X]` | `O(n^k)` | No |
| 7 | Verifier time polynomial in `|x| + |c|` | Sipser: in `|x|`; A–B: in total input length | No |
| 8 | Certificate length at most `p(|x|)` | A–B: exactly `p(|x|)`; Sipser: implicit | No (padding) |
| 9 | Pair encoded by tagging over a 4-letter alphabet | A string encoding of the pair | No. Linear-time conversion |
| 10 | Languages over `Bool` only | Sipser: any finite Σ; A–B: `{0,1}` | No for the P versus NP question |
| 11 | Machine alphabets and states are arbitrary finite types | Finite sets | No |
| 12 | Nothing required on non-input tapes | Same | No |

None of the "No" entries is formalized. They are standard and I have no
doubt about any of them, but the claim "these are textbook P and NP" remains
at the level *reviewed written argument*.

Minor wording, not a defect: the docstring says `embed` "is injective and
never produces the blank, so the end of the input is detectable". Only the
non-blank half is about the end of the input.

## 2. The simulation theorem

### Statements

As elaborated (`#check` in the scratch file):

```lean
tm2_of_singleTape : ∀ {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) (g : α → Bool),
  SingleTapePolyTime ea g → Nonempty (TM2ComputableInPolyTime ea Computability.encodeBool g)
inP_of_singleTapeInP : ∀ (L : Language Bool), SingleTapeInP L → InP L
inNP_of_singleTapeInNP : ∀ (L : Language Bool), SingleTapeInNP L → InNP L
```

These are what `docs/PROGRESS.md`, `docs/LEAN_VERIFICATION.md` and the file
header say. `InP`, `InNP` are defined only in `Statement.lean`;
`SingleTapePolyTime`, `SingleTapeInP`, `SingleTapeInNP` only in
`SingleTape.lean`. No other file in `PvsNpCertificates/` defines those names,
and the opened namespaces (`PSubsetNP`, `Composition`, `SingleTapeToStack`)
contain no declaration that could capture them; `#print
PvsNpCertificates.SingleTapePolyTime` in the scratch file shows the body
quoted above.

The time bound: `init1` takes `N + 1` steps, `init2` takes `N + 1`, the
simulation `n`, detection of the halt 1, `cleanL` at most `n + 1`, `cleanR`
at most `N + n + 1`; total at most `3N + 3n + 5`, as stated, and the witness
polynomial is `3X + 3p + 5`. "One step per step" is `sim_step`.

### Text search

Search of both files for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `instance`,
`attribute`, `macro`, `notation`, `syntax`, `elab`, `local`, `scoped`, `@[`:

- `@[expose] public section` in both files (module-system visibility; needed
  so that importers see the definitions' bodies).
- `instance : Fintype Stk` and `instance : Fintype Lbl` in
  `SingleTapeToStack.lean`, for two new enumeration types local to the file.
  They are honest (the kernel checked the completeness proofs) and cannot
  affect `InP`, `InNP` or `TM0`.
- `deriving DecidableEq` on the same two types; `noncomputable def machine`;
  `omit [Inhabited Γ] in`. All benign.
- No other hit. No custom notation, macro, attribute or option.

### The discarded hypotheses

`tm2_of_singleTape` destructures the witness with `-, -` for the two
`embed` conditions. This is a sign that the hypotheses are unneeded in this
direction, not that the definition is off. The stack machine translates each
input symbol through `embed` and then mimics `M` step for step; whether two
input symbols collide or look blank is irrelevant to that mimicry, because
the single-tape hypothesis already says that `M` gives the right answer on
the translated tape. The worry would be that the conditions exclude
machines that ought to count, making the single-tape class too small and the
converse harder. Scratch lemma E rules that out: with or without the
conditions the predicate is the same. Conversely, had the definition omitted
them, the theorem would be the same theorem about the same class.

One small observation: the `[Fintype αΓ]` argument of `tm2_of_singleTape` is
logically redundant, since finiteness of `αΓ` follows from the hypothesis
(an injection into a finite type). It is used as data for the `FinTM2`
structure, and requiring it is harmless.

## 3. The PROGRESS section

I compared each sentence with the Lean statements.

- "one two-way infinite tape, finite alphabet with a blank, finitely many
  states, one move or one write per step, answer given by the halting state":
  accurate.
- "proves `tm2_of_singleTape`, and hence `inP_of_singleTapeInP : SingleTapeInP
  L → InP L` and `inNP_of_singleTapeInNP : SingleTapeInNP L → InNP L`":
  accurate.
- "each single-tape step costs one multi-stack step; the time bound is
  `3n + 3p(n) + 5`": accurate, with `n` the input length. (The Lean file's
  header uses `n` for the step count and `N` for the input length; harmless.)
- "The converse … is not proved here. Until it is, the equality of the
  classes still rests on the written audit.": accurate.

**"So the classes of `Statement.lean` are *at least as large* as the
single-tape ones."** As a statement about the two pairs of Lean predicates
this is exactly what is proved (`SingleTapeInP ⊆ InP`, `SingleTapeInNP ⊆
InNP`), so it is not false. It is stronger than what is proved in two
readings a reader may take:

1. "the single-tape ones" read as "the textbook classes". That the Lean
   single-tape predicates are the textbook classes is a written argument
   (this report), not a theorem.
2. As progress on the *question*. Containment of both classes gives no
   implication either way between `PEqNP` (`InNP ⊆ InP`) and its single-tape
   form (`SingleTapeInNP ⊆ SingleTapeInP`): from `InNP ⊆ InP` one gets
   `SingleTapeInNP ⊆ InP`, not `⊆ SingleTapeInP`; from `SingleTapeInNP ⊆
   SingleTapeInP` one learns nothing about languages in `InNP` not known to
   be in `SingleTapeInNP`. Only both inclusions for both classes transfer
   the statement.

Suggested replacement for that sentence and the two after it:

> So each class of `Statement.lean` contains the corresponding single-tape
> class: `SingleTapeInP L → InP L` and `SingleTapeInNP L → InNP L`. This
> alone gives no implication in either direction between `PEqNP` and the
> single-tape statement of P = NP; that needs the converse inclusions, that
> a multi-stack machine can be simulated on one tape with polynomial
> overhead, which are not proved here. Until they are, the equality of the
> classes rests on written argument.

**"The single-tape definitions themselves have not been independently
reviewed."** True when written; stale once this report is linked. Suggested
replacement:

> The single-tape definitions were independently reviewed
> ([report](../research/reports/2026-12-23-single-tape-independent-audit.md))
> and judged to be the textbook definitions up to conventions that change
> running time by at most a polynomial; that judgement is a written
> argument, not a Lean proof.

Likewise, under "What has not been done?", "`Counting.lean`,
`SingleTape.lean`, `ReductionSanity.lean` and the Python formula-size check
have had no independent review" should drop `SingleTape.lean` and mention
that `SingleTape.lean` and `SingleTapeToStack.lean` were audited here.

No sentence in the section claims more than the Lean statements.
`docs/LEAN_VERIFICATION.md` does not list `singleTape_classes_of_equiv`; if
it is ever cited it must be labelled conditional.

## 4. The missing converse

### Exact obligation

```lean
theorem singleTape_of_tm2 {α αΓ : Type} (ea : α → List αΓ) (g : α → Bool) :
    Nonempty (TM2ComputableInPolyTime ea encodeBool g) → SingleTapePolyTime ea g
```

For `singleTape_classes_of_equiv` it is needed only at `ea = encodeBits`
and `ea = encodePair`. Given a `FinTM2` `tm`, equivalences `tm.Γ tm.k₀ ≃ αΓ`
and `tm.Γ tm.k₁ ≃ Bool`, a polynomial `t`, and for every `a` a run of at
most `t(|ea a|)` steps from `initList` to `haltList [g a]` (up to the
equivalences), one must produce a finite `Γ`, `Λ`, a `TM0` machine, an
injective non-blank `embed`, `accept`, and a polynomial `p` with the halting
property. What that needs:

1. **A finite tape alphabet although work-stack alphabets may be infinite.**
   `FinTM2` makes only `tm.Γ tm.k₀` finite. A symbol can reach a stack only
   from the input or from a `push k f`, whose value `f v` ranges over the
   image of the finite `σ`, and the program has finitely many `push` nodes.
   So the reachable symbols form a finite set, and the simulation works over
   that set (or over codes for "symbol pushed by node `i` in state `v`").
   `NotAllInP.lean` already carries out this kind of argument for counting.
   This is a proof obligation, not an obstruction. The types `tm.Γ k` carry
   no decidable equality; classical logic suffices.
2. **Several stacks on one tape**, for example one track per stack over a
   product alphabet, or consecutive blocks with shifting. Stack heights are
   at most the input length plus a machine constant times the number of
   steps (`Composition.output_length` is the analogous lemma), so each
   simulated step costs `O(height)` and the total is `O((N + t(N))²)`.
3. **One multi-stack step is a whole statement tree** (`TM2.stepAux`):
   several pushes, pops, peeks, loads and branches before a `goto` or
   `halt`. The simulator needs states for each node of each tree and for the
   internal state `σ`; all finite.
4. **Pops and peeks on an empty stack return `none`**, so the simulator must
   mark stack bottoms. A non-blank bottom marker does it.
5. **The answer.** The stack machine ends with `[b]` on the output stack,
   where `b` corresponds to `g a` under `outputAlphabet`. The single-tape
   machine, on reaching label `none`, reads the top of the output track and
   enters one of two transition-free states; `accept` distinguishes them.
   The stack machine's other end-of-run obligations (other stacks empty,
   state reset) are simply not needed.
6. **`embed`.** Take `Γ := Option (…)` or a sum with the blank on the
   non-input side and `embed` an injection into the non-blank part. By
   lemma E one may equally prove the version without the two `embed`
   conditions and transfer.
7. **A polynomial in `ℕ[X]`** bounding the quadratic cost, including at
   input length 0 where the stack machine still takes at least one step.
8. **Corner cases that are fine.** `k₀ = k₁` is allowed by `FinTM2` (then
   `αΓ ≃ Bool`). `αΓ` empty forces `ea a = []` for all `a`, hence `g`
   constant on both sides. A non-injective `ea` forces `g` to be constant on
   its fibres on both sides. `α` is arbitrary on both sides and plays no
   role beyond `ea` and `g`.

### Features that could have made the converse false, checked

| Feature | Outcome |
| --- | --- |
| Tape alphabet must be finite, work stacks may be infinite | Not an obstruction (item 1) |
| Answer by state versus by output stack | Not an obstruction (item 5) |
| `embed` injective and non-blank | Not an obstruction. `αΓ` is finite on the stack side, so an injection into a finite type exists; lemma E shows the conditions are free |
| Empty `αΓ` | Both sides reduce to "`g` is constant"; lemma B gives the single-tape side |
| Infinite `αΓ` | Both sides false: `FinTM2` needs `Fintype (tm.Γ tm.k₀)` with `tm.Γ tm.k₀ ≃ αΓ`; lemma B′ on the single-tape side |
| `ea` with irrelevant or non-injective structure | Both sides see only `ea a` |
| Time counted from 0 on one side, at least 1 step on the other | Single-tape allows `n = 0`; no conflict |
| Time measured in `(ea a).length` on both sides | Same measure |
| Arbitrary (non-computable) transition data | Finite tables on both sides |
| Universe restrictions (`Γ Λ : Type`) | `FinTM2` is also in `Type` |

**I found no counterexample and no feature of `SingleTapePolyTime` that
makes the converse false or unprovable for a reason unrelated to the real
simulation.** I believe the converse holds for all `α`, `αΓ`, `ea`, `g`.
That belief is a written argument; the converse is not formalized.

## Unresolved step and next obligation

- The converse `singleTape_of_tm2`, as stated above. Until it is
  kernel-checked, `PEqNP` is "P = NP for the multi-stack model".
- Optional, cheap: move scratch lemmas A, B, D and E into the repository as
  sanity checks on the single-tape definitions (non-vacuity, uniqueness of
  the halting time, neutrality of the `embed` conditions), so that these
  facts are replay evidence and not only part of this report.

## Scope of this review

Read in full: both Lean files; `Statement.lean`; the `TM0` section of
Mathlib's `PostTuringMachine.lean`; the definitions in `Computable.lean`
and `TM2.step`/`stepAux`; the relevant documents. Recompiled both files.
Wrote and compiled six scratch lemmas. Not done: no check of Mathlib's own
proofs or of the Lean toolchain; no formalization of the textbook
comparison; `StackToSingleTape.lean` not read; no repository file edited
other than adding this report.

## Appendix: scratch source

Compiled with `./formalization/lakew env lean <path>` against the pinned
project; output was the three `#check` lines, the `#print`, and six axiom
reports (`halt_unique`: `propext`, `Quot.sound`; the rest: `propext`,
`Classical.choice`, `Quot.sound`), with no error and no warning.

```lean
import PvsNpCertificates.SingleTapeToStack
import PvsNpCertificates.NotAllInP
import PvsNpCertificates.ReductionSanity
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

open Turing PvsNpCertificates Function

namespace Audit4

#check @PvsNpCertificates.tm2_of_singleTape
#check @PvsNpCertificates.inP_of_singleTapeInP
#check @PvsNpCertificates.inNP_of_singleTapeInNP
#print PvsNpCertificates.SingleTapePolyTime

theorem iter_none {α : Type} (f : α → Option α) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih

/-- (A) The halting time and halting configuration are unique. -/
theorem halt_unique {α : Type} (f : α → Option α) (a : α) (n m : ℕ) (c c' : α)
    (h1 : (flip bind f)^[n] (some a) = some c) (h2 : f c = none)
    (h3 : (flip bind f)^[m] (some a) = some c') (h4 : f c' = none) : n = m ∧ c = c' := by
  have key : ∀ (n k : ℕ) (c c' : α), (flip bind f)^[n] (some a) = some c → f c = none →
      (flip bind f)^[n + k] (some a) = some c' → k = 0 ∧ c = c' := by
    intro n k c c' h1 h2 h3
    rw [Nat.add_comm, iterate_add_apply, h1] at h3
    cases k with
    | zero => exact ⟨rfl, by simpa using h3⟩
    | succ k =>
      rw [iterate_succ_apply] at h3
      have : flip bind f (some c) = none := h2
      rw [this, iter_none] at h3
      cases h3
  rcases Nat.le_total n m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨hk, hc⟩ := key n k c c' h1 h2 h3
    exact ⟨by omega, hc⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨hk, hc⟩ := key m k c' c h3 h4 h1
    exact ⟨by omega, hc.symm⟩

/-- (B) Constants are single-tape polynomial time (0 steps). -/
theorem const_singleTape {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) (b : Bool) :
    SingleTapePolyTime ea (fun _ => b) :=
  ⟨Option αΓ, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ => none, some, fun _ => b, 0,
    Option.some_injective _, fun s h => Option.some_ne_none s h,
    fun _ => ⟨0, Nat.zero_le _, _, rfl, rfl, rfl⟩⟩

/-- (B') With an infinite input alphabet nothing is single-tape polynomial time. -/
theorem not_singleTape_of_infinite {α αΓ : Type} [Infinite αΓ] (ea : α → List αΓ) (g : α → Bool) :
    ¬ SingleTapePolyTime ea g := by
  rintro ⟨Γ, Λ, _, _, _, _, M, embed, accept, p, hinj, -, -⟩
  exact not_injective_infinite_finite embed hinj

/-- (C) Emptiness of the input is decided: the blank under the head is seen. -/
def emptyM : TM0.Machine (Option Bool) Bool
  | false, none => some (true, TM0.Stmt.write none)
  | _, _ => none

theorem isEmpty_singleTape : SingleTapePolyTime encodeBits (fun x => x.isEmpty) := by
  refine ⟨Option Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    emptyM, some, id, 1, Option.some_injective _, fun s h => Option.some_ne_none s h, ?_⟩
  intro x
  cases x with
  | nil => exact ⟨1, by simp, ⟨true, Tape.mk₁ []⟩, rfl, rfl, rfl⟩
  | cons b x => exact ⟨0, by simp, _, rfl, rfl, rfl⟩

/-- (D) Not every language is in the single-tape classes. -/
theorem exists_not_singleTape : ∃ L : Language Bool, ¬ SingleTapeInP L ∧ ¬ SingleTapeInNP L := by
  obtain ⟨L, h1, h2⟩ := exists_not_inP_not_inNP
  exact ⟨L, fun h => h1 (inP_of_singleTapeInP L h), fun h => h2 (inNP_of_singleTapeInNP L h)⟩

/-! (E) The two hypotheses on `embed` do not change the class. -/
section Neutral
variable {Γ Λ αΓ : Type} [Inhabited Γ] [Inhabited Λ]

instance sumInh : Inhabited (Γ ⊕ αΓ) := ⟨Sum.inl default⟩

def proj (embed : αΓ → Γ) : PointedMap (Γ ⊕ αΓ) Γ := ⟨Sum.elim id embed, rfl⟩
def inj : PointedMap Γ (Γ ⊕ αΓ) := ⟨Sum.inl, rfl⟩

def M' (M : TM0.Machine Γ Λ) (embed : αΓ → Γ) : TM0.Machine (Γ ⊕ αΓ) Λ :=
  fun q a => (M q (proj embed a)).map (Prod.map id (TM0.Stmt.map inj))

theorem step_comm (M : TM0.Machine Γ Λ) (embed : αΓ → Γ) (c' : TM0.Cfg (Γ ⊕ αΓ) Λ) :
    (TM0.step (M' M embed) c').map (TM0.Cfg.map (proj embed) id) =
      TM0.step M (TM0.Cfg.map (proj embed) id c') := by
  obtain ⟨q, T⟩ := c'
  have hf : (T.map (proj embed)).1 = proj embed T.1 := Tape.map_fst _ _
  simp only [TM0.step, M', TM0.Cfg.map, hf, id]
  rcases hm : M q ((proj embed).f T.head) with (_ | ⟨q', d | a⟩)
  · simp
  · simp only [Option.map_some, Prod.map, TM0.Stmt.map, id]
    show some (TM0.Cfg.mk q' ((Tape.move d T).map (proj embed))) = _
    rw [Tape.map_move]
  · simp only [Option.map_some, Prod.map, TM0.Stmt.map, id]
    show some (TM0.Cfg.mk q' ((Tape.write (Sum.inl a) T).map (proj embed))) = _
    rw [Tape.map_write]; rfl

theorem iter_comm (M : TM0.Machine Γ Λ) (embed : αΓ → Γ) (n : ℕ) :
    ∀ x : Option (TM0.Cfg (Γ ⊕ αΓ) Λ),
      ((flip bind (TM0.step (M' M embed)))^[n] x).map (TM0.Cfg.map (proj embed) id) =
        (flip bind (TM0.step M))^[n] (x.map (TM0.Cfg.map (proj embed) id)) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [iterate_succ_apply, iterate_succ_apply, ih]
    congr 1
    cases x with
    | none => rfl
    | some c => exact step_comm M embed c

end Neutral

theorem neutral {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) (g : α → Bool)
    (h : ∃ (Γ Λ : Type) (_ : Fintype Γ) (_ : Inhabited Γ) (_ : Fintype Λ) (_ : Inhabited Λ)
      (M : TM0.Machine Γ Λ) (embed : αΓ → Γ) (accept : Λ → Bool) (p : Polynomial ℕ),
      ∀ a, ∃ n ≤ p.eval (ea a).length, ∃ c : TM0.Cfg Γ Λ,
        (flip bind (TM0.step M))^[n] (some (TM0.init ((ea a).map embed))) = some c ∧
        TM0.step M c = none ∧ accept c.q = g a) :
    SingleTapePolyTime ea g := by
  obtain ⟨Γ, Λ, _, _, _, _, M, embed, accept, p, hrun⟩ := h
  refine ⟨Γ ⊕ αΓ, Λ, inferInstance, sumInh, inferInstance, inferInstance,
    M' M embed, Sum.inr, accept, p, Sum.inr_injective, fun s h => Sum.inr_ne_inl h, ?_⟩
  intro a
  obtain ⟨n, hn, c, hc, hhalt, hacc⟩ := hrun a
  have hinit' : TM0.Cfg.map (proj embed) id (TM0.init ((ea a).map Sum.inr) : TM0.Cfg (Γ ⊕ αΓ) Λ) =
      TM0.init ((ea a).map embed) := by
    have := TM0.map_init (Λ := Λ) (proj embed) (PointedMap.mk id rfl) ((ea a).map Sum.inr)
    simpa [proj] using this
  have h1 := iter_comm M embed n (some (TM0.init ((ea a).map Sum.inr)))
  rw [Option.map_some, hinit', hc] at h1
  obtain ⟨c', hc', hcc⟩ := Option.map_eq_some_iff.1 h1
  refine ⟨n, hn, c', hc', ?_, ?_⟩
  · have h2 := step_comm M embed c'
    rw [hcc, hhalt] at h2
    simpa using h2
  · rw [← hacc, ← hcc]; cases c'; rfl

end Audit4

#print axioms Audit4.halt_unique
#print axioms Audit4.const_singleTape
#print axioms Audit4.not_singleTape_of_infinite
#print axioms Audit4.isEmpty_singleTape
#print axioms Audit4.exists_not_singleTape
#print axioms Audit4.neutral
```
