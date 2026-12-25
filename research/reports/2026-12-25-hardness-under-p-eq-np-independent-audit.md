# Independent audit of `HardnessUnderPEqNP.lean`

Date: 2026-12-25. Reviewer: independent adversarial agent. Scope:

- [`HardnessUnderPEqNP.lean`](../../formalization/PvsNpCertificates/HardnessUnderPEqNP.lean)
  (572 lines, of which 184 are the header comment; 40 theorems, 3
  definitions; SHA-256 `cf68b8f9…8c11a974`), added in commit `38d0567` and
  unchanged since;
- its description in `docs/PROGRESS.md` (section "Hardness under the
  hypothesis P = NP (Lean)"), `docs/GUIDE.md`, `docs/LEAN_VERIFICATION.md`,
  `README.md`, and the header comment of the Lean file. These texts were
  drafted by the agent that wrote the proofs and had not been reviewed;
- sentences elsewhere that the file makes out of date.

The documents were read at commit `38d0567`. While the audit ran, commit
`fa50a8e` added another file, `HamCycle.lean`, with passages of its own in
the four documents. That file is outside this audit. The commit only adds
text (in the README, the name `HamCycle` in a list of modules), so the
passages about `HardnessUnderPEqNP.lean` did not change, and the
replacements at the end were checked against `fa50a8e`.

The main statements of the file were first compiled in a scratch file by the
[audit of `ReductionSanity.lean`](2026-12-25-reduction-sanity-circuits-complete-independent-audit.md)
(its Appendix A). I wrote neither that report nor this file.

The definitions `InP`, `InNP`, `PEqNP`, `PNeNP`
([statement audit](2026-12-23-statement-independent-audit.md)),
`PolyTimeReducible`, `NPHard`, `NPComplete` and the composition theorem
([third audit](2026-12-23-composition-counting-independent-audit.md)),
`InCoNP` ([closure audit](2026-12-24-closure-circuits-independent-audit.md)),
`CoNPHard`, `CoNPComplete`
([coNP audit](2026-12-24-hitting-set-conp-independent-audit.md)), the
first-bit language
([sanity-checks audit](2026-12-23-sanity-checks-independent-audit.md)) and
the generic transducer machine `Universal.transducerComputable`
([audit of `Universal.lean`](2026-12-24-np-complete-independent-audit.md))
were audited earlier. I did not re-audit them; I confirmed that this file
uses those same constants.

## Plain-language summary

A *reduction* translates one yes/no problem into another, quickly, so that
the answer stays the same. A problem is called *NP-hard* if every problem in
NP can be translated into it. This is usually read as "at least as hard as
everything in NP".

The file proves a classical remark that shows how much this reading depends
on P ≠ NP. An easy problem (one in P) can be translated into *any* problem
that has at least one yes-instance and at least one no-instance: solve the
easy problem directly, then write down the fixed yes-instance or the fixed
no-instance. So if P = NP, when every problem in NP is easy, every problem
with a yes-instance and a no-instance is NP-hard, however easy or however
hard it is. The two problems left over, "always no" and "always yes", are
never NP-hard; that was already in the repository.

It follows that for an easy problem with a yes-instance and a no-instance
the sentence "this problem is NP-hard" is neither known to be true nor known
to be false: it is the statement P = NP in other words. For example, to show
that "does this string begin with 1?" is NP-hard one would have to translate
3-SAT into it quickly, and such a translation is a quick method for 3-SAT.
The file records several such rewordings.

Outcome: **the theorems are as claimed, the documents describe them
correctly, and nothing in the file decides P versus NP. I found no defect in
a Lean statement and no hole.**

- **The reduction is genuine and the statement is the textbook one.**
  `polyTimeReducible_of_inP : InP A → B ≠ 0 → B ≠ ⊤ → PolyTimeReducible A B`.
  For given words `y ∈ B` and `n ∉ B` the map is one fixed function,
  `x ↦ if dec x then y else n`, correct on every bitstring, and it is
  polynomial-time for *every* pair of words: `HPNP.pickRed_computable`
  assumes only that the decider `dec` is polynomial-time.
- **`B` may be undecidable.** Nothing is asked of `B` except a member and a
  non-member. The two words come from `B ≠ 0` and `B ≠ ⊤` by classical
  reasoning, so the theorem says that a reduction exists and gives no way to
  find it. That is all `PolyTimeReducible` asks. In scratch: some language
  decided by no machine at all receives a reduction from every language of
  P, and is NP-hard if P = NP.
- **Nothing is decided.** 18 theorems do not mention P versus NP, even in
  their proofs. 6 have the hypothesis `PEqNP`. 12 are equivalences between
  `PEqNP` or `PNeNP` and a statement that is therefore just as open. 4
  conclude `PEqNP` or `PNeNP` from hypotheses that some language satisfies
  exactly when the conclusion holds (section 3).
- **The file has one argument.** One theorem carries the machine step,
  through two existing theorems; the other 39 are short logic, and the
  sixteen theorems about the question are one fact in several forms. The
  header comment says which theorems restate older ones; the progress report
  says less (section 4, D5).
- **Tests.** My own versions of the map and of the one-state table agree
  with the file's on 3.3 million comparisons, and the reduction property
  holds for 36 pairs of test languages on all 8 191 bitstrings of length at
  most 12. No mismatch.
- **Documents.** No sentence about the file is stronger than what is proved.
  Five low-severity points: two places made out of date by the file, and
  three where the documents are incomplete.

## Verification level

| Item | Level |
| --- | --- |
| The 40 theorems of `HardnessUnderPEqNP.lean` | kernel-checked (recompiled by me twice, 6 s each; output byte-identical to the stored evidence) |
| That every language with a member and a non-member is NP-hard, and that the NP-complete languages are the languages of P other than `0` and `⊤` | conditional: kernel-checked implications from the hypothesis `PEqNP`, which is not established |
| `PEqNP`, `PNeNP`, and NP-hardness or non-hardness of any language other than `0` and `⊤` | not proved here; not claimed |
| That the statements match the prose, that they are the standard facts, and the sorting into four kinds | independently reviewed written judgement (this report) |
| The reduction derived again with a different transducer; sharpness of the main theorem; that the hypothesis `PEqNP` is exactly what the second group needs; targets outside NP and undecidable targets; which theorems restate which; that the open sides of the third and fourth groups are as hard as the question; hand-built instances; the time polynomial of the machine | kernel-checked in scratch (58 declarations, Appendix A; `propext`, `Classical.choice`, `Quot.sound` or fewer); **not in the repository** |
| `HPNP.pickRed` and the one-state table against my own implementations | numerical exploration by `#eval`, not proof |
| That `InP`, `InNP`, `PolyTimeReducible`, `NPHard`, `CoNPHard` are the textbook notions; that `compComputableInPolyTime` and `Universal.transducerComputable` are right | reviewed written judgement of the earlier audits; not re-examined |

I read the file completely, proofs included (no proof is longer than a dozen
lines). Scratch files (outside the repository, session-local, not kept):
`S1.lean` (statements and definitions), `S2.lean`, `S2b.lean` (every constant
the module adds; which theorems reach `PEqNP` or `PNeNP`), `S3.lean` (51
kernel-checked declarations), `S4.lean` (exploration), `S5.lean` (the time
polynomial), `S6.lean` (what the module depends on), `S7.lean` (hardness and
membership facts of the whole project), `S8.lean` (the link with 3-SAT). The
essential contents are in the appendices. No sub-agent was used.

Replay:

```bash
cd formalization
./lakew env lean PvsNpCertificates/HardnessUnderPEqNP.lean
```

Compare with
[`replay-HardnessUnderPEqNP.txt`](../../formalization/evidence/replay-HardnessUnderPEqNP.txt).

## 1. Exact statements

Printed by `#check` and `#print` with `pp.fullNames` in a scratch file that
opens nothing. The prefix `PvsNpCertificates.` and some binder types are
omitted below; `A B : Language Bool`, `dec : List Bool → Bool`, and
`x y n l : List Bool`. The four groups are those of the header comment and
of the progress report.

**Group 1: no mention of P versus NP (18 theorems, and the 3 definitions).**

```lean
def HPNP.pickδ (y n) : Unit → Bool → Unit × List Bool := fun _ b => ((), bif b then y else n)
def HPNP.pickFin : Unit → List Bool := fun _ => []
def HPNP.pickRed (dec) (y n) : List Bool → List Bool := fun x => bif dec x then y else n

HPNP.ne_empty_iff : ∀ B, B ≠ 0 ↔ ∃ y, y ∈ B
HPNP.ne_univ_iff  : ∀ B, B ≠ ⊤ ↔ ∃ n, n ∉ B
HPNP.pick_trRun   : ∀ y n l, Universal.trRun (HPNP.pickδ y n) HPNP.pickFin () l =
                      List.flatMap (fun b => bif b then y else n) l
HPNP.pick_trRun_encodeBool : ∀ y n (b : Bool),
    Universal.trRun (HPNP.pickδ y n) HPNP.pickFin () (encodeBool b) = bif b then y else n
HPNP.pickRed_computable : ∀ {dec},
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool dec) →
    ∀ y n, Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (HPNP.pickRed dec y n))
HPNP.pickRed_of_mem    : (∀ x, x ∈ A ↔ dec x = true) → ∀ y n {x}, x ∈ A → HPNP.pickRed dec y n x = y
HPNP.pickRed_of_notMem : (∀ x, x ∈ A ↔ dec x = true) → ∀ y n {x}, x ∉ A → HPNP.pickRed dec y n x = n
HPNP.pickRed_mem : (∀ x, x ∈ A ↔ dec x = true) → ∀ {y n}, y ∈ B → n ∉ B →
    ∀ x, x ∈ A ↔ HPNP.pickRed dec y n x ∈ B
HPNP.two_valued_reduction : InP A → ∀ y n, ∃ r,
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits r) ∧
      (∀ x ∈ A, r x = y) ∧ ∀ x ∉ A, r x = n

polyTimeReducible_of_inP_of_mem_of_notMem : InP A → ∀ {y n}, y ∈ B → n ∉ B → PolyTimeReducible A B
polyTimeReducible_of_inP     : InP A → B ≠ 0 → B ≠ ⊤ → PolyTimeReducible A B
polyTimeReducible_empty_iff  : PolyTimeReducible A 0 ↔ A = 0
polyTimeReducible_univ_iff   : PolyTimeReducible A ⊤ ↔ A = ⊤
polyTimeReducible_iff_of_inP : InP A → (PolyTimeReducible A B ↔ (B = 0 → A = 0) ∧ (B = ⊤ → A = ⊤))
npHard_ne_empty   : NPHard B → B ≠ 0
npHard_ne_univ    : NPHard B → B ≠ ⊤
coNPHard_ne_empty : CoNPHard B → B ≠ 0
coNPHard_ne_univ  : CoNPHard B → B ≠ ⊤
```

**Group 2: the hypothesis `PEqNP` (6 theorems).**

```lean
npHard_iff_nontrivial_of_pEqNP   : PEqNP → ∀ B, NPHard B ↔ B ≠ 0 ∧ B ≠ ⊤
npComplete_iff_of_pEqNP          : PEqNP → ∀ B, NPComplete B ↔ InP B ∧ B ≠ 0 ∧ B ≠ ⊤
npComplete_iff_inNP_of_pEqNP     : PEqNP → ∀ B, NPComplete B ↔ InNP B ∧ B ≠ 0 ∧ B ≠ ⊤
coNPHard_iff_nontrivial_of_pEqNP : PEqNP → ∀ B, CoNPHard B ↔ B ≠ 0 ∧ B ≠ ⊤
coNPComplete_iff_of_pEqNP        : PEqNP → ∀ B, CoNPComplete B ↔ InP B ∧ B ≠ 0 ∧ B ≠ ⊤
npHard_iff_coNPHard_of_pEqNP     : PEqNP → ∀ B, NPHard B ↔ CoNPHard B
```

**Group 3: equivalent forms of `PEqNP` and of `PNeNP` (12 theorems).**

```lean
pEqNP_iff_npHard_of_inP     : InP B → B ≠ 0 → B ≠ ⊤ → (PEqNP ↔ NPHard B)
pEqNP_iff_npComplete_of_inP : InP B → B ≠ 0 → B ≠ ⊤ → (PEqNP ↔ NPComplete B)
pEqNP_iff_coNPHard_of_inP   : InP B → B ≠ 0 → B ≠ ⊤ → (PEqNP ↔ CoNPHard B)
pEqNP_iff_npHard_firstBitLanguage     : PEqNP ↔ NPHard firstBitLanguage
pEqNP_iff_npComplete_firstBitLanguage : PEqNP ↔ NPComplete firstBitLanguage
pEqNP_iff_coNPHard_firstBitLanguage   : PEqNP ↔ CoNPHard firstBitLanguage
pEqNP_iff_forall_nontrivial_npHard : PEqNP ↔ ∀ B, B ≠ 0 → B ≠ ⊤ → NPHard B
pEqNP_iff_exists_inP_npHard        : PEqNP ↔ ∃ B, InP B ∧ NPHard B
pNeNP_iff_exists_nontrivial_not_npHard       : PNeNP ↔ ∃ B, B ≠ 0 ∧ B ≠ ⊤ ∧ ¬NPHard B
pNeNP_iff_exists_nontrivial_inP_not_npHard   : PNeNP ↔ ∃ B, InP B ∧ B ≠ 0 ∧ B ≠ ⊤ ∧ ¬NPHard B
pNeNP_iff_exists_nontrivial_inP_not_coNPHard : PNeNP ↔ ∃ B, InP B ∧ B ≠ 0 ∧ B ≠ ⊤ ∧ ¬CoNPHard B
pNeNP_iff_forall_inP_not_npHard    : PNeNP ↔ ∀ B, InP B → ¬NPHard B
```

**Group 4: implications with conclusion `PEqNP` or `PNeNP` (4 theorems).**

```lean
pEqNP_of_npHard_inP              : NPHard B → InP B → PEqNP
pEqNP_of_coNPHard_inP            : CoNPHard B → InP B → PEqNP
pNeNP_of_nontrivial_not_npHard   : B ≠ 0 → B ≠ ⊤ → ¬NPHard B → PNeNP
pNeNP_of_nontrivial_not_coNPHard : B ≠ 0 → B ≠ ⊤ → ¬CoNPHard B → PNeNP
```

18 + 6 + 12 + 4 = 40. Every statement is the one in the source, and the six
statements quoted in the header comment are identical to the declarations.

**Directions.** In `polyTimeReducible_of_inP` the language of P is the
*source* and the arbitrary language the *target*: `A` reduces to `B`. The
other direction would be false: a language that reduces to a language of P
is in P. Indeed, for `B` in P, neither empty nor full,
`PolyTimeReducible A B ↔ InP A` (scratch, `reducible_to_inP_iff`), so the
hypothesis `InP A` cannot be dropped. In `npHard_iff_nontrivial_of_pEqNP`
the hypothesis is `PEqNP`, and only the direction from right to left uses
it, as the documents say. The four implications of group 4 go from a
statement about one language to the global statement, never the other way.

**What the names resolve to.** `InP`, `InNP`, `PEqNP`, `PNeNP` print as the
definitions of `Statement.lean`; `PolyTimeReducible`, `NPHard`, `NPComplete`
as those of `Composition.lean`; `InCoNP` as that of `Closure.lean`,
`complement` as that of `Complement.lean`, `CoNPHard`, `CoNPComplete` as
those of `CoNP.lean`; `firstBitLanguage` as `{x | x.head? = some true}`.
`NPHard B` is `∀ A, InNP A → PolyTimeReducible A B`: it does not ask that
`B` be in NP. I listed every constant the module adds to the environment:
exactly 43, the 40 theorems and the 3 definitions. There is no axiom, no
`opaque`, no instance, no auxiliary constant, and none of the 43 has the
same last name component as any other constant of the environment. Nothing
is shadowed. No constant outside the module uses it; only the root file
imports it.

## 2. The main reduction

**The argument, derived again.** Let `dec` decide `A` in polynomial time.
Since `B` is not empty it has a member `y`; since it is not everything it
has a non-member `n`. Put `r(x) = y` if `dec(x)` is true and `r(x) = n`
otherwise. Then `x ∈ A` gives `r(x) = y ∈ B`, and `x ∉ A` gives
`r(x) = n ∉ B`; and `r` is computed by running the decider and then writing
one of two fixed words. That is the proof in the file. The existence of `y`
and `n` is where classical logic enters: "not empty, hence has a member" is
proved by contradiction (`HPNP.ne_empty_iff`, `HPNP.ne_univ_iff`).

I proved the theorem a second time in scratch with a table of my own, of a
different design: three states that remember the first symbol read and
write nothing until the end of the input, where `y` or `n` is written
(Appendix A, part A). The file's table has one state and writes at each
symbol. Both go through `Universal.transducerComputable` and
`compComputableInPolyTime`.

**One fixed map, correct for all bitstrings.** For given `dec`, `y`, `n` the
map `HPNP.pickRed dec y n` is one function, and `HPNP.pickRed_mem` states
`x ∈ A ↔ pickRed dec y n x ∈ B` for every `x`, from `y ∈ B`, `n ∉ B` and
"`dec` decides `A`". It takes no value other than the two words (scratch,
`range_sub`), and the two words may coincide.

**What `pickRed_computable` assumes.** Only
`Nonempty (TM2ComputableInPolyTime encodeBits encodeBool dec)`. The words
`y` and `n` are quantified after that hypothesis and are arbitrary; nothing
is said about a target language. So for every fixed pair of words the map is
computable in polynomial time. The machine is the decider's machine followed
by the transducer machine run on the decider's one-symbol output
`encodeBool (dec x) = [dec x]`. The output encoding `encodeBits` is the
identity, as `PolyTimeReducible` requires (both by `rfl`, scratch). The time
bound is not stated in the file. Read off the two definitions (by `rfl`,
scratch `S5`), it is

```
(C (2 + 2c) * X + C (3 + 2c)).comp (X + C b * p) + C 2 * (X + C b * p) + C 2 + p
```

where `p` is the decider's time polynomial, `b` the push bound of its
machine and `c = max |y| |n|` (scratch, `trC_pick`). It is a polynomial in
the length of the input for every fixed pair of words, and it depends on the
words only through the length of the longer one. It is generous: the
transducer is charged for an input as long as the composition theorem's
bound on the intermediate word, which here has one symbol.

**Is the statement still correct when `B` is undecidable?** Yes. The map
depends on `dec`, `y` and `n`, not on any procedure for `B`; the definition
of `PolyTimeReducible A B` mentions `B` only in `x ∈ A ↔ r x ∈ B`. What is
lost is effectiveness: among the maps `pickRed dec y n`, one for each pair of
words and each of them polynomial-time, at least one is a reduction, and
the theorem does not say which. For a decidable `B` a pair can be found by
search; for an arbitrary set there is no general procedure, and none is
claimed. The header comment and the progress report say this.
`polyTimeReducible_of_inP_of_mem_of_notMem` is the form with the words
given. Two scratch statements make the point concrete (Appendix A, part B):

```lean
theorem exists_outside_np_hard_under_pEqNP :
    ∃ B : Language Bool, ¬ InP B ∧ ¬ InNP B ∧ (∀ A, InP A → PolyTimeReducible A B) ∧
      (PEqNP → NPHard B) ∧ (PEqNP → ¬ NPComplete B)
theorem exists_undecidable_hard_under_pEqNP :
    ∃ B : Language Bool,
      (¬ ∃ decide : List Bool → Bool, (∀ x, x ∈ B ↔ decide x = true) ∧
        Nonempty (TM2Computable encodeBits encodeBool decide)) ∧
      (∀ A, InP A → PolyTimeReducible A B) ∧ (PEqNP → NPHard B)
```

The second language is decided by no machine of the model in any time
(`exists_not_tm2Decidable`). Both are not explicit; they come from counting
arguments. This is the textbook situation: every language of P reduces to
the halting problem.

**Is this the textbook fact?** Yes. "If P = NP, every language in P other
than ∅ and Σ* is NP-complete" is a standard exercise on many-one
reductions, and `npComplete_iff_of_pEqNP` is that statement with its
converse. The characterisation of group 2 needs the hypothesis exactly: for
each of the four characterisations, "it holds for every `B`" is equivalent
to `PEqNP` (scratch, part C), and if P ≠ NP the first-bit language is a
counterexample (`char_fails_of_pNeNP`).

**Instances** (kernel-checked in scratch; only `mutually_reducible` is
reproduced in the appendix). The empty language does not reduce to the full
one, nor the full one to the empty one; each reduces to itself and to the
first-bit language; the first-bit language reduces to neither. Any two
languages of P that are neither empty nor full reduce to each other. With
`y = []` and `n = [true]` the explicit form gives a reduction of the
first-bit language to the language of strings of even length. `pickRed` and
the table take the expected values on five concrete inputs (`decide`).

## 3. The four groups, and why nothing is decided

**Group 1 does not mention the question, even in proofs.** On the dependency
graph (constants used by a declaration, transitively, inside the project)
21 of the 43 constants of the module reach neither `PEqNP` nor `PNeNP`: the
18 theorems of group 1 and the 3 definitions. Of the other 22 theorems, 16
reach `PEqNP` only and the 6 whose names begin with `pNeNP` reach both.

**No theorem of the file is `PEqNP`, `PNeNP` or the negation of either.**
Every statement with conclusion `PEqNP` or `PNeNP` has hypotheses (group 4).
In the whole project no constant has one of these four statements as its
type (scratch `S2`).

**Group 2** says nothing if P ≠ NP. Its hypothesis is not known to be
satisfiable.

**Groups 3 and 4.** Each has a side, or a set of hypotheses, that is exactly
as hard as the question. The table says why none is a route to a proof. The
letters refer to Appendix A.

| Theorem | The part that is not `PEqNP` or `PNeNP` | Why it is not easier than the question |
| --- | --- | --- |
| `pEqNP_iff_npHard_of_inP`, `pEqNP_iff_npHard_firstBitLanguage` | `NPHard B` for an easy `B` | It contains "3-SAT reduces to `B`", and for `B` in P that is "3-SAT is in P": `NPHard firstBitLanguage ↔ PolyTimeReducible ThreeSat firstBitLanguage ↔ InP ThreeSat` (part H). The repository already had `pEqNP_iff_inP_threeSat`; the new equivalence has the same content with the easy language on the other side. |
| `pEqNP_iff_npComplete_of_inP`, `pEqNP_iff_npComplete_firstBitLanguage` | `NPComplete B` | For a language of P, NP-complete and NP-hard are the same (`f2`). |
| `pEqNP_iff_coNPHard_of_inP`, `pEqNP_iff_coNPHard_firstBitLanguage` | `CoNPHard B` | It is `NPHard` of the complement, which is again in P and neither empty nor full (`f7`). |
| `pEqNP_iff_forall_nontrivial_npHard` | every language other than `0` and `⊤` is NP-hard | Its single instance at the first-bit language is equivalent to the whole statement (`e3`). |
| `pEqNP_iff_exists_inP_npHard` | some language of P is NP-hard | To use it one must exhibit an NP-hard language in P, that is, a polynomial-time algorithm for an NP-hard problem. |
| `pNeNP_iff_exists_nontrivial_not_npHard` | some language other than `0` and `⊤` is not NP-hard | For every such language, of whatever complexity, non-hardness implies `PNeNP`. So a proof of non-hardness under many-one reductions is, for any language but the two trivial ones, a proof of P ≠ NP. |
| `pNeNP_iff_exists_nontrivial_inP_not_npHard`, `pNeNP_iff_exists_nontrivial_inP_not_coNPHard` | the same for a language of P | For each language of P other than `0` and `⊤`, non-hardness is equivalent to `PNeNP` (`e1`). |
| `pNeNP_iff_forall_inP_not_npHard` | no language of P is NP-hard | The instances at `0` and `⊤` are the two facts of `ReductionSanity.lean`. Every other instance is, alone, equivalent to the whole statement and to `PNeNP` (`e2`, `e2'`). The statement cannot be approached language by language: the first language that is not trivial is the whole question. |
| `pEqNP_of_npHard_inP` | `NPHard B` and `InP B` | Some `B` satisfies both exactly when `PEqNP` (`d1`). |
| `pEqNP_of_coNPHard_inP` | `CoNPHard B` and `InP B` | The same (`d2`). |
| `pNeNP_of_nontrivial_not_npHard` | `B ≠ 0`, `B ≠ ⊤`, `¬ NPHard B` | Some `B` satisfies all three exactly when `PNeNP` (`d3`). |
| `pNeNP_of_nontrivial_not_coNPHard` | `B ≠ 0`, `B ≠ ⊤`, `¬ CoNPHard B` | The same (`d4`). |

**Can the repository feed the four implications?** No. I listed every
statement of the project of the form `C L` or `¬ C L` with `C` one of
`InP`, `InNP`, `InCoNP`, `NPHard`, `NPComplete`, `CoNPHard`, `CoNPComplete`
and no binder (95 statements at `fa50a8e`). The only non-hardness facts are
`¬ NPHard 0`, `¬ NPHard ⊤`, `¬ CoNPHard 0`, `¬ CoNPHard ⊤`: the third
hypothesis of the two `pNeNP_of_…` theorems is proved exactly for the two
languages that the first two hypotheses exclude. There are 51 hardness or
completeness facts and 10 facts `InP L`, and no language occurs in both
lists. This search sees only statements without binders; it is a
description, not a proof.

## 4. What is trivial, and which theorems restate one another

One theorem of the file touches a machine: `HPNP.pickRed_computable`, in
nine lines, by composing two existing theorems. `polyTimeReducible_of_inP`
adds the choice of the two words. The other 38 are short logic. Kernel-
checked in scratch (Appendix A, part F):

- `npHard_ne_empty`, `npHard_ne_univ`, `coNPHard_ne_empty`,
  `coNPHard_ne_univ` restate the four non-hardness facts of
  `ReductionSanity.lean` and `CoNP.lean`. The header says so.
- `polyTimeReducible_empty_iff` and `polyTimeReducible_univ_iff` are
  `red_empty` and `red_univ` with the converse, which is reflexivity. The
  header says so.
- `npComplete_iff_inNP_of_pEqNP` is `npHard_iff_nontrivial_of_pEqNP` and the
  definition of `NPComplete`. The header says so. Under `PEqNP` it says the
  same as `npComplete_iff_of_pEqNP`, since then `InNP B ↔ InP B`.
- `pEqNP_of_npHard_inP` is `pEqNP_of_npComplete_inP` of `Composition.lean`
  again: a language of P is in NP, so an NP-hard language in P is
  NP-complete (`f1`). The header says so; the progress report does not.
- For a language of P, `NPHard B ↔ NPComplete B` (`f2`). So
  `pEqNP_iff_npHard_of_inP` and `pEqNP_iff_npComplete_of_inP` are one
  statement, and so are the two first-bit forms.
- `pNeNP_iff_forall_inP_not_npHard` is the negation of
  `pEqNP_iff_exists_inP_npHard`, and `pNeNP_iff_exists_nontrivial_not_npHard`
  the negation of `pEqNP_iff_forall_nontrivial_npHard` (`f3`, `f4`: one
  rewriting and one `simp only` each).
- The three first-bit forms are instances of the three forms with a
  parameter.
- **`npHard_iff_coNPHard_of_pEqNP` is true for a trivial reason.** Under
  `PEqNP` the classes NP and coNP coincide (`npEqCoNP_of_pEqNP` in
  `CoNP.lean`), so `NPHard` and `CoNPHard` quantify over the same class. No
  reduction is needed, and `NPEqCoNP` alone suffices (`f5`). The statement
  for all `B` is in fact equivalent to `NPEqCoNP` (`f5'`). The file derives
  it from the two characterisations, which hides this. For the same reason
  `coNPHard_iff_nontrivial_of_pEqNP` and `coNPComplete_iff_of_pEqNP` say
  the same as their NP forms (`f6'`, `f9`). The coNP theorems without the
  hypothesis are the NP theorems applied to the complement:
  `pEqNP_of_coNPHard_inP` is proved that way in the file, and
  `pEqNP_iff_coNPHard_of_inP` can be (`f7`).

Nothing here is presented as more than it is in the header comment, which
calls the file "a standard textbook exercise". The progress report lists
the equivalent forms without saying that they are one fact, and gives the
coNP statements as "mirror images" without the reason (D5).

## 5. Exploration (`#eval`, not proof)

I wrote my own version of the map (`if d x then y else n`), my own runner
for the table (a loop that appends `y` or `n` for each input bit), and six
deciders: first bit, odd number of ones, even length, palindrome, contains
`11`, length three.

| Test | Comparisons | Mismatches |
| --- | --- | --- |
| `Universal.trRun (pickδ y n) pickFin ()` against my runner: 49 pairs of words of length ≤ 2, all 2 047 words of length ≤ 10 | 100 303 | 0 |
| The table on the two one-symbol words gives `y` and `n`: 961 pairs of words of length ≤ 4 | 1 922 | 0 |
| `pickRed` against my map: the six deciders and the two constant ones, 49 pairs of words, all 8 191 bitstrings of length ≤ 12 | 3 210 872 | 0 |
| `dA x = dB (pickRed dA y n x)`: all 36 ordered pairs of the six deciders, `y` the first member and `n` the first non-member of the target, all 8 191 bitstrings | 294 876 | 0 |
| The same with the "always yes" and "always no" deciders as source | 98 292 | 0 |

Negative controls, to see that the test can fail: with the two words
exchanged, all 8 191 strings are mismatches; with target "all strings"
(no non-member exists) the 4 096 non-members of the source are mismatches;
with target "no string" the 4 095 members are.

## 6. Circularity

None. The file imports `CoNP`, `Universal`, `FirstBit`, `ReductionSanity`
and, privately, `Mathlib.Tactic`; nothing but the root file imports it. Its
43 constants reach 305 project constants in 11 modules (`Statement`,
`Complement`, `PSubsetNP`, `FirstBit`, `Composition`, `ReductionSanity`,
`SingleTapeToStack`, `Closure`, `Universal`, `CoNP`, and itself). Among
these, the theorems outside the module whose statements mention a class, a
hardness notion, a reduction or the question are 22: `pNeNP_iff_not_pEqNP`,
`inP_imp_inNP`, `inP_complement`, `inP_firstBit`, `inNP_firstBit`,
`inP_of_reducible`, `polyTimeReducible_refl`, `pEqNP_of_npComplete_inP`,
`red_empty`, `red_univ`, `not_npHard_empty`, `not_npHard_univ`,
`inCoNP_of_inP`, `inCoNP_complement_iff`, `inNP_iff_inCoNP_of_pEqNP`,
`inCoNP_iff_inP_of_pEqNP`, `polyTimeReducible_complement`,
`polyTimeReducible_complement_iff`, `npHard_iff_coNPHard_complement`,
`coNPHard_iff_npHard_complement`, `not_coNPHard_empty`,
`not_coNPHard_univ`. No hardness or completeness theorem of any language is
among them. From `Universal.lean` only the transducer machinery is used, not
the universal language.

## 7. Hole search

No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`,
`extern`, `opaque`, `set_option`, macro, notation, `#eval`, `partial`,
`termination_by`, `decreasing_by`, `import all`, `private`, class, instance
or `decide` tactic. The only attribute is `@[expose]` on the
`public section`, the module-system form of the other files. One `simp`
(without lemmas, in `pick_trRun_encodeBool`), three `by_contra`, two
`by_cases`. The non-ASCII characters are the usual symbols
(`≠ ⟨ ⟩ ↔ ⊤ ∧ · → ∈ ∃ δ ∀ ¬ ∉ ▸ ↦ × ∘`); no tab, no line longer than 97
characters.

## 8. Recompilation and axiom lines

Exit code 0, nothing on the error stream, output byte-identical to
[`replay-HardnessUnderPEqNP.txt`](../../formalization/evidence/replay-HardnessUnderPEqNP.txt)
(44 lines for 40 declarations; two lists wrap over three lines). I compiled
at `38d0567` and again after `fa50a8e`.

The file has 40 theorems and 40 `#print axioms` lines, one for each theorem
and in the same order. 36 list `propext`, `Classical.choice`, `Quot.sound`;
`HPNP.pick_trRun` lists `propext`; `HPNP.pick_trRun_encodeBool` lists
`propext`, `Quot.sound`; `HPNP.pickRed_of_mem` and `HPNP.pickRed_of_notMem`
depend on no axiom. The three definitions depend on no axiom (scratch).

The 48 stored replay files other than that of `HamCycle.lean` contain 1 695
declaration lines, which is the 1 655 of the last full run plus these 40.
This is a count of stored lines, not a replay.

## 9. Documents, sentence by sentence

| Where | Sentence (abridged) | Verdict |
| --- | --- | --- |
| PROGRESS, status | "kernel-checked; not yet independently audited. Classical; a standard textbook exercise. The main statements were first compiled in a scratch file by the audit of `ReductionSanity.lean` … the file itself has had no audit." | True until this report (R2). |
| PROGRESS, first paragraph | "about 570 lines, of which about 180 are the header comment; 40 theorems" | 572, 184, 40. Accurate. |
| same | "proves the converse of the two non-hardness facts …: a language in P reduces to every language other than the empty and the full one, so if P = NP every other language is NP-hard" | Accurate. The converse meant is the conditional one, as the sentence itself says. |
| same | "defines no language, no class and no notion of reduction, and it involves no encoding" | Accurate: the three definitions are a transition table, an end-of-input output and the map. |
| same | "`0` is the empty language and `⊤` the language of all bitstrings; `B ≠ 0` says that `B` has a member …" | Accurate. |
| PROGRESS, bold sentence | "Nothing in this section decides P versus NP, and no language is proved NP-hard. Neither `PEqNP` nor `PNeNP` is proved. The theorems are of four kinds …" | Accurate (section 3). The four kinds are the right ones and all 40 theorems fall under them. |
| PROGRESS, first kind | "`polyTimeReducible_of_inP` … `B` is arbitrary; it need not be in NP or decidable … `polyTimeReducible_iff_of_inP` … any two languages of P that are neither empty nor full reduce to each other" | Accurate; confirmed on the dependency graph and by scratch part B. |
| PROGRESS, second kind | "`NPHard B ↔ B ≠ 0 ∧ B ≠ ⊤` for every language `B`; … the textbook remark …. These theorems say nothing if P ≠ NP. In the first of them only the direction from right to left uses the hypothesis …" | Accurate. It does not say in so many words that `NPHard B` does not ask for `B ∈ NP` (D4, R3). |
| PROGRESS, third kind | the seven named equivalences and their readings | Each reading matches its statement. It is not said that they are one fact (D5, R4). |
| PROGRESS, fourth kind | "`pEqNP_of_npHard_inP` … `pNeNP_of_nontrivial_not_npHard` … some language meets the hypotheses of the first exactly when P = NP, and those of the second exactly when P ≠ NP" | Accurate (`d1`, `d3`). The first restates an older theorem (D5, R5). |
| PROGRESS | "So for a language of P other than the two trivial ones, "is NP-hard" is the statement P = NP in another form … not evidence about it." | Accurate, and the right warning. |
| PROGRESS | "the two facts of `ReductionSanity.lean` are the only statements of the form "`B` is not NP-hard" that can be proved without proving P ≠ NP" | Accurate. |
| PROGRESS, coNP paragraph | seven names; "Under `PEqNP`, NP-hardness and coNP-hardness are the same property" | All names exist with that content. True, for a trivial reason that is not given (D5, R6). |
| PROGRESS, reduction paragraph | "The map is `HPNP.pickRed dec y n` … Its only values are the two words … the two words are not explicit … gives no procedure for finding one … No new Turing machine was written … chosen for the convenience of the proof. No explicit time bound is stated." | Accurate in every clause (section 2). |
| PROGRESS | "Many-one reductions are essential to the two exceptions … Turing reductions and logarithmic-space reductions are not formalized." | Accurate. |
| PROGRESS | "Not proved: `PEqNP`; `PNeNP`; NP-hardness of any language; which languages outside P are NP-hard if P ≠ NP (Ladner's theorem is not formalized)." | Accurate for this file, which is how the section reads. |
| PROGRESS, `ReductionSanity` bullet | "The converse textbook remark … is not in the repository; that report checked it in a scratch file." | Out of date (D1, R1). |
| GUIDE, row | "Every language in P reduces to every language that is neither empty nor full. So if P = NP, a language is NP-hard exactly when it is neither empty nor full; and, with no hypothesis, a language in P that is neither empty nor full is NP-hard exactly when P = NP." | Accurate. "With no hypothesis" means "nothing assumed about P versus NP"; the theorem has three hypotheses on the language, which the sentence states (D4, R9). |
| GUIDE, row | the three theorem names | Exist, and are the right ones to name. |
| GUIDE, row | "Implications from the hypothesis P = NP and equivalent forms of the question: nothing is decided, and no language is proved NP-hard. Many-one reductions only. Not independently reviewed." | Accurate; the last sentence is out of date with this report. It does not say that "NP-hard" covers languages outside NP (D4, R9). |
| GUIDE, section "coNP and the polynomial hierarchy" | the prose before the table | Does not mention the row (D4, R10). |
| GUIDE, "What is not established" | "The theorems "if P = NP then NP = coNP", … and "P = NP exactly when this problem is in P" are implications and equivalences between open statements." | Accurate; the new kind, "P = NP exactly when this easy problem is NP-hard", is the one most easily misquoted and is not in the list (D4, R11). |
| GUIDE, opening | "There are 47 Lean files with about 52,000 lines." "Each of the 47 files is in the scope of at least one report." | Out of date (D2, R7, R8). |
| GUIDE | "At present 1,655 theorems in the 47 files pass it: the figure is from a full run over all 47 files, made on 2026-12-25 at commit `bef4439`." | A true record of that run; it no longer covers every file. Left to the coordinator's full run (D2). |
| GUIDE | "in each of the reports on the five most recent files the auditor …"; "In the five most recent files they found no defect in a Lean statement." | Written when the five most recent files were `SubsetSumStrict`, `CnfSatBin`, `PolyHierarchy`, `Partition` and `ExactThreeSat`. With this file, and with `HamCycle.lean`, the five most recent are others (D2, R12, R13). |
| LEAN_VERIFICATION | the entry with ten theorem names, under "each reporting only `propext`, `Classical.choice` and `Quot.sound`" | All ten exist; each lists exactly those three axioms. Accurate. |
| README | the module name in the list of the third row | The row says nothing of what the module proves and has no caveat for it (D3, R14, R15). |
| Lean header | the six quoted statements; "No language, no class and no notion of reduction is defined here" | Identical to the declarations; accurate. |
| Lean header | "What these statements are, and what they are not" (six points) | Accurate. It says that `NPHard B` does not ask that `B` be in NP and that undecidable languages are covered. |
| Lean header | "The reduction" (three points) | Accurate, including that the table is only ever run on words of one symbol and that the transducer is a convenience. |
| Lean header | "Results" (four groups), the hypotheses of the helper theorems | All 40 theorems are named in the header: the 31 outside the namespace `HPNP` in the four groups, each in the right one, and the 9 helpers in the paragraphs on the reduction. The hypotheses are as printed. `npHard_iff_coNPHard_of_pEqNP` is listed without the remark that it needs only NP = coNP (D5, R16). |
| Lean header | "What is NOT proved", "Source" | Accurate. The comparison with Appendix A of the earlier audit is right: the statements are the same, up to new names and, in two of them, exchanged sides. |
| docstrings | all 43 | Each matches its declaration. |

Every identifier named in the section of the progress report (48), in the
guide's row and in the entry of the verification guide exists as a
declaration (checked by program). The synthesis reports contain no sentence
that this file makes out of date; they are dated records. In the earlier
audit, "Unresolved step 1" (the converse is not in the repository) is
resolved by this file.

## 10. Defects

No defect in a Lean statement. No high or medium defect. No vacuous
hypothesis in group 1 (the hypotheses of `polyTimeReducible_of_inP` are
satisfied by the first-bit language on both sides). The hypothesis `PEqNP`
of group 2 and the hypotheses of group 4 are not known to be satisfiable;
that is their nature, and the documents say so.

**D1 (low; PROGRESS; out of date).** The bullet on `ReductionSanity.lean`
still says that the converse remark is not in the repository. Replacement
R1.

**D2 (low; GUIDE; out of date).** The guide counts 47 Lean files in two
places and says that each is in the scope of an audit report. With this file
there were 48; since `fa50a8e` there are 49, of which `HamCycle.lean` has no
audit. R7 and R8 are written for the tree at `fa50a8e` (49 files, 57 158
lines); without `HamCycle.lean` the figures would be 48 and about 53,000
(52 815 lines), and the clause on `HamCycle` would go. The sentence that
quotes 1,655 theorems "in the 47 files" at commit `bef4439` is a record of
one run and needs the figures of a new full run; I give no replacement for
it. The two sentences about "the five most recent files" were written about
`SubsetSumStrict`, `CnfSatBin`, `PolyHierarchy`, `Partition` and
`ExactThreeSat`; R12 and R13 name the files, so that the sentences do not
change meaning when a file is added.

**D3 (low; README; incomplete).** `HardnessUnderPEqNP` is in the list of
modules of the third row, but the row does not say what it proves and the
third column has no caveat for it. Replacements R14, R15.

**D4 (low; PROGRESS and GUIDE; incomplete).** (i) The header comment says
that `NPHard B` does not ask that `B` be in NP, so that under `PEqNP` even
undecidable languages are NP-hard. The progress report says this only of the
target of the reduction, and the guide not at all. R3, R9. (ii) The guide's
row says "with no hypothesis" of a theorem with three hypotheses on the
language; "nothing assumed about P versus NP" is meant. R9. (iii) The row
stands in the table of the section "coNP and the polynomial hierarchy",
whose prose does not mention it, and the guide's list of "equivalences
between open statements" lacks the new kind. R10, R11.

**D5 (low; PROGRESS and the header; what is trivial is not said).** The
progress report lists seven equivalent forms without saying that they are
one fact in several forms, does not say that `pEqNP_of_npHard_inP` restates
`pEqNP_of_npComplete_inP`, and gives "under `PEqNP`, NP-hardness and
coNP-hardness are the same property" without the reason, which is that NP
and coNP then coincide (section 4). Nothing false is said. R4, R5, R6, and
R16 for the header.

**D6 (information; Lean).** `npHard_iff_coNPHard_of_pEqNP` assumes more than
it needs: `NPEqCoNP` suffices and is equivalent to the conclusion for all
`B`. A possible Lean change, not in `replacements.json`: state it from
`NPEqCoNP` (three lines, scratch `f5`) and keep the present theorem as a
corollary.

**Two places are out of date after this report**: the status line of the
section (R2) and the last sentence of the guide's caveat (R9).

Replacements (16, in `replacements.json` of the session; 15 for documents
and one for the header comment, which the coordinator defers):

| No. | File | Change |
| --- | --- | --- |
| R1 | PROGRESS | `ReductionSanity` bullet: the converse is now proved in `HardnessUnderPEqNP.lean` |
| R2 | PROGRESS | status: "kernel-checked; independently audited", with a link to this report |
| R3 | PROGRESS | second kind: `NPHard B` does not ask that `B` be in NP |
| R4 | PROGRESS | third kind: these are one fact in several forms |
| R5 | PROGRESS | fourth kind: `pEqNP_of_npHard_inP` is `pEqNP_of_npComplete_inP` again |
| R6 | PROGRESS | coNP paragraph: the reason is NP = coNP; no reduction is needed |
| R7 | GUIDE | "47 Lean files with about 52,000 lines" becomes "49 … about 57,000" |
| R8 | GUIDE | "Each of the 49 files except the most recent, `HamCycle`, is in the scope of at least one report" |
| R9 | GUIDE | the row: "nothing assumed about P versus NP"; "NP-hard" does not require membership in NP; "Not independently reviewed" removed |
| R10 | GUIDE | a short paragraph before the table that says what the row is |
| R11 | GUIDE | "What is not established": add "P = NP exactly when this easy problem is NP-hard" |
| R12, R13 | GUIDE | "the five most recent files" named; `HardnessUnderPEqNP` added to the second sentence |
| R14, R15 | README | what the module proves; what it does not establish |
| R16 | `HardnessUnderPEqNP.lean` | header, group 2: NP-hard = coNP-hard needs only NP = coNP |

R7 and R8 must be revisited when `HamCycle.lean` has been audited. R8 rests
on a check by program at `fa50a8e`: each of the 47 files registered before
this one is named in at least one audit report (the earlier audit checked
that each is in the scope paragraph of one), this report covers the 48th,
and no report names `HamCycle.lean`.

## Conventions and my judgement

| Convention | For convenience? | Documented? | Judgement |
| --- | --- | --- | --- |
| Reductions are many-one and polynomial-time | inherited from `Composition.lean` | yes | The notion for which the remark is a textbook exercise. It is what makes `0` and `⊤` exceptions; under Turing reductions there would be none. |
| `NPHard B` does not ask that `B` be in NP | inherited | header yes; PROGRESS partly; GUIDE no (D4) | Standard. It is why the characterisation covers undecidable languages. |
| "Neither empty nor full" is written `B ≠ 0`, `B ≠ ⊤` | yes, to match `ReductionSanity.lean` | yes, with `ne_empty_iff` and `ne_univ_iff` | Equivalent to "has a member and a non-member" by classical logic only. The form with given words is provided as well. |
| The two words are not explicit in the main theorem | forced, since `B` is arbitrary | yes | The right reading of an existence statement. No procedure is claimed. |
| The word is written by the generic transducer, with a one-state table, on a one-symbol input | yes | yes | Harmless. The table also acts on longer words (it replaces every bit), which is never used. A different table gives the same theorem (Appendix A, part A). |
| No explicit time bound | yes | yes | Enough for membership of the map in polynomial time. The polynomial can be read off (section 2). |
| The first-bit language as the witness in the forms without a parameter | yes | yes; the forms with a parameter are given | Any language of P with a member and a non-member would do. |
| `PEqNP` on the left of every equivalence | cosmetic | not applicable | The appendix of the earlier audit had two of them the other way round. No difference. |
| `PEqNP` as the hypothesis of "NP-hard = coNP-hard" | yes | not said (D5, D6) | True, and stronger than needed. |

## What the tests did not cover

- No Turing machine was run. `HPNP.pickRed_computable` rests on the kernel,
  on `compComputableInPolyTime` and on `Universal.transducerComputable`,
  both audited earlier and not examined again.
- The exploration uses eight deciders of my choosing, inputs of length at
  most 12 and words of length at most 2 (4 for the one-symbol runs). It
  tests values of the map, not running time. The general statements rest on
  the kernel.
- An undecidable target cannot be tested by evaluation. That case is covered
  by two kernel-checked scratch statements whose languages are not explicit.
- The definitions of P, NP, coNP, reductions and hardness were not
  re-audited.
- The dependency counts and the list of hardness facts are read from the
  compiled environment over named constants; the list of facts sees only
  statements without binders. They are descriptions, not proof obligations.
- `lakew build` and the replay script were not run (not permitted here).
- `HamCycle.lean`, added during the audit, was not examined.

## Unresolved steps and next obligations

1. `PEqNP` and `PNeNP` are open, and this file does not bear on them. Each
   statement of groups 3 and 4 is as hard as the question (section 3).
2. Totals: the guide's sentence with 1,655 theorems at `bef4439` needs a
   full replay run over all registered files; R7 and R8 need another look
   when `HamCycle.lean` has an audit.
3. Optional Lean changes, a few lines each and none needed (Appendix A):
   "NP-hard = coNP-hard" from `NPEqCoNP`, with its converse (`f5`, `f5'`);
   the sharp form `PolyTimeReducible A B ↔ InP A` for a target in P
   (`reducible_to_inP_iff`); that each characterisation of group 2 holds for
   all `B` exactly when `PEqNP` (part C).
4. Not formalized, as the documents say: Turing reductions (under which the
   two trivial languages would be NP-hard exactly when P = NP),
   logarithmic-space reductions, and Ladner's theorem.

## Scope and outcome of this review

Performed: exact statements and definitions by `#check` and `#print`; a
listing of every constant the module adds; reading of the file in full; the
main argument derived again and proved again in scratch with a different
transducer; the hypothesis of `HPNP.pickRed_computable` and the time
polynomial of its machine; undecidable targets; the sorting of all 40
theorems into four groups, with the dependence on `PEqNP` and `PNeNP` read
from the dependency graph, and for each statement of groups 3 and 4 the
reason why it is no route to a proof; which theorems are trivial or restate
others; `#eval` comparison with my own implementations; a search of the
whole project for facts that could feed the four implications; hole search;
circularity; recompilation and comparison with the evidence, twice; every
sentence about the file in the four documents and in the header comment;
sentences elsewhere that the file makes out of date.

Not performed: a re-audit of imported files; `lakew build` and the replay
script; any examination of `HamCycle.lean`.

Three faults of my scratch files were repaired: a helper named `closure`
clashed with Mathlib's, a goal was not beta-reduced before a rewrite, and a
theorem was named with the reserved word `mutual`. No check of the
repository failed.

Verdict: **accepted. No high or medium defect; no defect in a Lean
statement.** The file proves the standard remark on many-one reductions: a
language of P reduces to every language with a member and a non-member, so
under the hypothesis P = NP exactly the empty and the full language fail to
be NP-hard. The statement is correct for arbitrary, also undecidable,
targets, as an existence statement; the map is polynomial-time for every
fixed pair of words. Nothing in the file decides `PEqNP` or `PNeNP`, and
each of its equivalences and implications about the question has a side as
hard as the question. The documents are accurate and need the small
corrections listed above.

## Appendix A: scratch facts (kernel-checked)

Header used for parts A to F: `import PvsNpCertificates.HardnessUnderPEqNP`,
`PvsNpCertificates.NotAllInP`, `PvsNpCertificates.ConstantMachine`,
`PvsNpCertificates.Universal`, `PvsNpCertificates.CoNP`, `Mathlib.Tactic`;
`open PvsNpCertificates Turing Computability`; in a non-module file outside
the repository. Standard three axioms or fewer for every declaration. Not
reproduced: 17 `example`s (the instances at the trivial languages and the
hand-built values of section 2) and two auxiliary lemmas.

```lean
/-! ## A. An independent derivation of the main reduction, with my own transducer -/

/-- My table: remember the first symbol read; write nothing while reading. -/
def δ' : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some a, _ => (some a, [])

/-- At the end write `y` if the first symbol was `true`, otherwise `n`. -/
def fin' (y n : List Bool) : Option Bool → List Bool
  | some true => y
  | _ => n

theorem run' (y n : List Bool) (b : Bool) :
    Universal.trRun δ' (fin' y n) none (encodeBool b) = cond b y n := by
  cases b <;> rfl

theorem my_reducible_of_inP {A B : Language Bool} (hA : InP A) {y n : List Bool}
    (hy : y ∈ B) (hn : n ∉ B) : PolyTimeReducible A B := by
  obtain ⟨dec, hdec, ⟨C⟩⟩ := hA
  have T := Universal.transducerComputable encodeBool δ' (fin' y n) none
  refine ⟨fun x => Universal.trRun δ' (fin' y n) none (encodeBool (dec x)),
    ⟨compComputableInPolyTime C T⟩, fun x => ?_⟩
  show x ∈ A ↔ Universal.trRun δ' (fin' y n) none (encodeBool (dec x)) ∈ B
  rw [run', hdec x]
  cases dec x <;> simp [hy, hn]

/-- The classical step, isolated: a language that is not empty has a member (this is where
classical logic enters), and one that is not full has a non-member. -/
theorem my_reducible_of_inP' {A B : Language Bool} (hA : InP A) (h0 : B ≠ 0) (h1 : B ≠ ⊤) :
    PolyTimeReducible A B := by
  have hy : ∃ y, y ∈ B := by
    by_contra h
    exact h0 (Set.eq_empty_of_forall_notMem fun y hy => h ⟨y, hy⟩)
  have hn : ∃ n, n ∉ B := by
    by_contra h
    exact h1 (Set.eq_univ_of_forall fun n => by_contra fun hn => h ⟨n, hn⟩)
  obtain ⟨y, hy⟩ := hy
  obtain ⟨n, hn⟩ := hn
  exact my_reducible_of_inP hA hy hn

/-! ## B. The statement of `polyTimeReducible_of_inP`: sharpness and instances -/

/-- B1. When the target is in P the hypothesis `InP A` is necessary: the languages that
reduce to a language of P, neither empty nor full, are exactly the languages of P. -/
theorem reducible_to_inP_iff {A B : Language Bool} (hB : InP B) (h0 : B ≠ 0) (h1 : B ≠ ⊤) :
    PolyTimeReducible A B ↔ InP A :=
  ⟨fun h => inP_of_reducible h hB, fun hA => polyTimeReducible_of_inP hA h0 h1⟩

/-- B2. Languages of P that are neither empty nor full reduce to each other. -/
theorem mutually_reducible {A B : Language Bool} (hA : InP A) (hB : InP B) (a0 : A ≠ 0) (a1 : A ≠ ⊤)
    (b0 : B ≠ 0) (b1 : B ≠ ⊤) : PolyTimeReducible A B ∧ PolyTimeReducible B A :=
  ⟨polyTimeReducible_of_inP hA b0 b1, polyTimeReducible_of_inP hB a0 a1⟩

/-- B4. `NPHard` does not ask for membership in NP: some language in neither P nor NP is
NP-hard if P = NP, and every language of P reduces to it whatever holds. -/
theorem exists_outside_np_hard_under_pEqNP :
    ∃ B : Language Bool, ¬ InP B ∧ ¬ InNP B ∧ (∀ A, InP A → PolyTimeReducible A B) ∧
      (PEqNP → NPHard B) ∧ (PEqNP → ¬ NPComplete B) := by
  obtain ⟨L, hP, hNP⟩ := exists_not_inP_not_inNP
  have h0 : L ≠ 0 := by rintro rfl; exact hP inP_empty
  have h1 : L ≠ ⊤ := by rintro rfl; exact hP inP_univ
  exact ⟨L, hP, hNP, fun A hA => polyTimeReducible_of_inP hA h0 h1,
    fun h => (npHard_iff_nontrivial_of_pEqNP h L).mpr ⟨h0, h1⟩, fun _ hc => hNP hc.1⟩

/-- B5. The same for a language that no machine of the model decides, in any time. -/
theorem exists_undecidable_hard_under_pEqNP :
    ∃ B : Language Bool,
      (¬ ∃ decide : List Bool → Bool, (∀ x, x ∈ B ↔ decide x = true) ∧
        Nonempty (TM2Computable encodeBits encodeBool decide)) ∧
      (∀ A, InP A → PolyTimeReducible A B) ∧ (PEqNP → NPHard B) := by
  obtain ⟨L, hL⟩ := exists_not_tm2Decidable
  have hP : ¬ InP L := fun ⟨d, hd, ⟨C⟩⟩ =>
    hL ⟨d, hd, ⟨C.toTM2ComputableInTime.toTM2Computable⟩⟩
  have h0 : L ≠ 0 := by rintro rfl; exact hP inP_empty
  have h1 : L ≠ ⊤ := by rintro rfl; exact hP inP_univ
  exact ⟨L, hL, fun A hA => polyTimeReducible_of_inP hA h0 h1,
    fun h => (npHard_iff_nontrivial_of_pEqNP h L).mpr ⟨h0, h1⟩⟩

/-! ## C. The hypothesis `PEqNP` of the second group is exactly what is needed -/

theorem pEqNP_iff_forall_iff :
    PEqNP ↔ ∀ B : Language Bool, (NPHard B ↔ B ≠ 0 ∧ B ≠ ⊤) :=
  ⟨fun h B => npHard_iff_nontrivial_of_pEqNP h B,
   fun h => pEqNP_iff_npHard_firstBitLanguage.mpr
     ((h _).mpr ⟨firstBit_ne_empty, firstBit_ne_univ⟩)⟩

theorem pEqNP_iff_forall_npComplete_iff :
    PEqNP ↔ ∀ B : Language Bool, (NPComplete B ↔ InP B ∧ B ≠ 0 ∧ B ≠ ⊤) :=
  ⟨fun h B => npComplete_iff_of_pEqNP h B,
   fun h => pEqNP_iff_npComplete_firstBitLanguage.mpr
     ((h _).mpr ⟨inP_firstBit, firstBit_ne_empty, firstBit_ne_univ⟩)⟩

theorem pEqNP_iff_forall_npComplete_iff' :
    PEqNP ↔ ∀ B : Language Bool, (NPComplete B ↔ InNP B ∧ B ≠ 0 ∧ B ≠ ⊤) :=
  ⟨fun h B => npComplete_iff_inNP_of_pEqNP h B,
   fun h => pEqNP_iff_npComplete_firstBitLanguage.mpr
     ((h _).mpr ⟨inNP_firstBit, firstBit_ne_empty, firstBit_ne_univ⟩)⟩

theorem pEqNP_iff_forall_coNPHard_iff :
    PEqNP ↔ ∀ B : Language Bool, (CoNPHard B ↔ B ≠ 0 ∧ B ≠ ⊤) :=
  ⟨fun h B => coNPHard_iff_nontrivial_of_pEqNP h B,
   fun h => pEqNP_iff_coNPHard_firstBitLanguage.mpr
     ((h _).mpr ⟨firstBit_ne_empty, firstBit_ne_univ⟩)⟩

/-- If P ≠ NP the characterisation fails, and the first-bit language is a counterexample. -/
theorem char_fails_of_pNeNP (h : PNeNP) :
    ¬ (NPHard firstBitLanguage ↔ firstBitLanguage ≠ 0 ∧ firstBitLanguage ≠ ⊤) := fun hi =>
  pNeNP_iff_not_pEqNP.mp h
    (pEqNP_iff_npHard_firstBitLanguage.mpr (hi.mpr ⟨firstBit_ne_empty, firstBit_ne_univ⟩))

/-! ## D. Fourth kind: some language meets the hypotheses exactly when the conclusion holds -/

theorem d1 : (∃ B : Language Bool, NPHard B ∧ InP B) ↔ PEqNP :=
  ⟨fun ⟨_, hH, hP⟩ => pEqNP_of_npHard_inP hH hP,
   fun h => ⟨firstBitLanguage, pEqNP_iff_npHard_firstBitLanguage.mp h, inP_firstBit⟩⟩

theorem d2 : (∃ B : Language Bool, CoNPHard B ∧ InP B) ↔ PEqNP :=
  ⟨fun ⟨_, hH, hP⟩ => pEqNP_of_coNPHard_inP hH hP,
   fun h => ⟨firstBitLanguage, pEqNP_iff_coNPHard_firstBitLanguage.mp h, inP_firstBit⟩⟩

theorem d3 : (∃ B : Language Bool, B ≠ 0 ∧ B ≠ ⊤ ∧ ¬ NPHard B) ↔ PNeNP :=
  pNeNP_iff_exists_nontrivial_not_npHard.symm

theorem d4 : (∃ B : Language Bool, B ≠ 0 ∧ B ≠ ⊤ ∧ ¬ CoNPHard B) ↔ PNeNP :=
  ⟨fun ⟨_, h0, h1, hB⟩ => pNeNP_of_nontrivial_not_coNPHard h0 h1 hB,
   fun h => by
     obtain ⟨B, -, hB⟩ := pNeNP_iff_exists_nontrivial_inP_not_coNPHard.mp h
     exact ⟨B, hB⟩⟩

/-! ## E. Third kind: the other side is the question again, instance by instance -/

/-- For one language of P, neither empty nor full, non-hardness is already P ≠ NP. -/
theorem e1 {B : Language Bool} (hB : InP B) (h0 : B ≠ 0) (h1 : B ≠ ⊤) : ¬ NPHard B ↔ PNeNP :=
  (not_congr (pEqNP_iff_npHard_of_inP hB h0 h1)).symm.trans pNeNP_iff_not_pEqNP.symm

/-- The universal statement of `pNeNP_iff_forall_inP_not_npHard` is equivalent to its single
instance at the first-bit language. -/
theorem e2 : (∀ B : Language Bool, InP B → ¬ NPHard B) ↔ ¬ NPHard firstBitLanguage :=
  ⟨fun h => h _ inP_firstBit,
   fun h => pNeNP_iff_forall_inP_not_npHard.mp
     ((e1 inP_firstBit firstBit_ne_empty firstBit_ne_univ).mp h)⟩

/-- Every instance of it at a language of P other than `0` and `⊤` is equivalent to the whole;
the instances at `0` and `⊤` are the two facts of `ReductionSanity.lean`. -/
theorem e2' {B : Language Bool} (hB : InP B) (h0 : B ≠ 0) (h1 : B ≠ ⊤) :
    (∀ C : Language Bool, InP C → ¬ NPHard C) ↔ ¬ NPHard B :=
  pNeNP_iff_forall_inP_not_npHard.symm.trans (e1 hB h0 h1).symm

theorem e3 : (∀ B : Language Bool, B ≠ 0 → B ≠ ⊤ → NPHard B) ↔ NPHard firstBitLanguage :=
  ⟨fun h => h _ firstBit_ne_empty firstBit_ne_univ,
   fun h => pEqNP_iff_forall_nontrivial_npHard.mp (pEqNP_iff_npHard_firstBitLanguage.mpr h)⟩

/-! ## F. Theorems that restate one another -/

/-- F1. `pEqNP_of_npHard_inP` is `pEqNP_of_npComplete_inP` of `Composition.lean`. -/
theorem f1 {B : Language Bool} (hB : NPHard B) (hP : InP B) : PEqNP :=
  pEqNP_of_npComplete_inP ⟨inP_imp_inNP B hP, hB⟩ hP

/-- F2. For a language of P, NP-hard and NP-complete are the same. -/
theorem f2 {B : Language Bool} (hP : InP B) : NPHard B ↔ NPComplete B :=
  ⟨fun h => ⟨inP_imp_inNP B hP, h⟩, fun h => h.2⟩

/-- F3. `pNeNP_iff_forall_inP_not_npHard` is the negation of `pEqNP_iff_exists_inP_npHard`. -/
theorem f3 : PNeNP ↔ ∀ B : Language Bool, InP B → ¬ NPHard B := by
  rw [pNeNP_iff_not_pEqNP, pEqNP_iff_exists_inP_npHard]
  simp only [not_exists, not_and]

/-- F4. `pNeNP_iff_exists_nontrivial_not_npHard` is the negation of
`pEqNP_iff_forall_nontrivial_npHard`. -/
theorem f4 : PNeNP ↔ ∃ B : Language Bool, B ≠ 0 ∧ B ≠ ⊤ ∧ ¬ NPHard B := by
  rw [pNeNP_iff_not_pEqNP, pEqNP_iff_forall_nontrivial_npHard]
  simp only [not_forall, exists_prop]

/-- F5. NP-hard = coNP-hard needs only NP = coNP: the two definitions then quantify over the
same class. No reduction is built. -/
theorem f5 (h : NPEqCoNP) (B : Language Bool) : NPHard B ↔ CoNPHard B :=
  ⟨fun hB A hA => hB A ((h A).mpr hA), fun hB A hA => hB A ((h A).mp hA)⟩

/-- F5'. And it is equivalent to NP = coNP. -/
theorem f5' : NPEqCoNP ↔ ∀ B : Language Bool, NPHard B ↔ CoNPHard B := by
  refine ⟨f5, fun h => ?_⟩
  obtain ⟨U, hU, hH⟩ := exists_npComplete
  rw [npEqCoNP_iff_np_subset_coNP]
  intro L hL
  have hc : InCoNP (complement L) := (inCoNP_complement_iff L).mpr hL
  exact inNP_of_reducible ((h U).mp hH (complement L) hc) hU

/-- F6. So `npHard_iff_coNPHard_of_pEqNP` follows from `npEqCoNP_of_pEqNP` alone … -/
theorem f6 (h : PEqNP) (B : Language Bool) : NPHard B ↔ CoNPHard B :=
  f5 (npEqCoNP_of_pEqNP h) B

/-- … and the coNP characterisation is the NP one read through it. -/
theorem f6' (h : PEqNP) (B : Language Bool) : CoNPHard B ↔ B ≠ 0 ∧ B ≠ ⊤ :=
  (f6 h B).symm.trans (npHard_iff_nontrivial_of_pEqNP h B)

/-- F6''. Likewise coNP-complete and NP-complete coincide under `PEqNP`. -/
theorem f9 (h : PEqNP) (B : Language Bool) : CoNPComplete B ↔ NPComplete B :=
  and_congr (inNP_iff_inCoNP_of_pEqNP h B).symm (f6 h B).symm

/-- F7. The unconditional coNP statements are the NP statements for the complement. -/
theorem f7 {B : Language Bool} (hB : InP B) (h0 : B ≠ 0) (h1 : B ≠ ⊤) : PEqNP ↔ CoNPHard B := by
  rw [coNPHard_iff_npHard_complement]
  refine pEqNP_iff_npHard_of_inP (inP_complement B hB) ?_ ?_
  · intro e
    apply h1
    rw [← complement_complement B, e, complement_empty]
  · intro e
    apply h0
    rw [← complement_complement B, e, complement_univ]

/-- F8. Under `PEqNP` the two forms of the NP-complete characterisation say the same. -/
theorem f8 (h : PEqNP) (B : Language Bool) : InNP B ↔ InP B := ⟨h B, inP_imp_inNP B⟩

/-- The map takes no value other than the two words. -/
theorem range_sub (dec : List Bool → Bool) (y n x : List Bool) :
    HPNP.pickRed dec y n x = y ∨ HPNP.pickRed dec y n x = n := by
  unfold HPNP.pickRed; cases dec x <;> simp
```

Part H, the link with 3-SAT (additional import `PvsNpCertificates.CnfSat`):

```lean
/-- NP-hardness of the first-bit language is the statement that 3-SAT reduces to it … -/
theorem npHard_firstBit_iff_threeSat_reduces :
    NPHard firstBitLanguage ↔ PolyTimeReducible ThreeSat firstBitLanguage :=
  ⟨fun h => h _ threeSat_npComplete.1, fun h => npHard_of_reducible npHard_threeSat h⟩

/-- … and that is the statement that 3-SAT is in P. -/
theorem threeSat_reduces_firstBit_iff_inP :
    PolyTimeReducible ThreeSat firstBitLanguage ↔ InP ThreeSat :=
  ⟨fun h => inP_of_reducible h inP_firstBit,
   fun h => polyTimeReducible_of_inP h firstBit_ne_empty firstBit_ne_univ⟩

/-- So the new equivalence and the old one (`pEqNP_iff_inP_threeSat`) have the same content. -/
theorem npHard_firstBit_iff_inP_threeSat : NPHard firstBitLanguage ↔ InP ThreeSat :=
  npHard_firstBit_iff_threeSat_reduces.trans threeSat_reduces_firstBit_iff_inP

/-- For any language `B` of P, neither empty nor full, and any NP-complete `C`:
`B` is NP-hard exactly when `C` is in P. -/
theorem npHard_iff_inP_of_npComplete {B C : Language Bool} (hB : InP B) (h0 : B ≠ 0) (h1 : B ≠ ⊤)
    (hC : NPComplete C) : NPHard B ↔ InP C :=
  (pEqNP_iff_npHard_of_inP hB h0 h1).symm.trans (pEqNP_iff_npComplete_inP hC)
```

The time polynomial (section 2):

```lean
/-- The emission bound of the one-state table is the longer of the two words. -/
theorem trC_pick (y n : List Bool) :
    Universal.trC (HPNP.pickδ y n) HPNP.pickFin = max y.length n.length := by
  apply le_antisymm
  · unfold Universal.trC
    apply Finset.sup_le
    rintro ⟨s, o⟩ -
    rcases o with _ | b
    · simp [Universal.trEm, HPNP.pickFin]
    · cases b <;> simp [Universal.trEm, HPNP.pickδ]
  · apply max_le
    · exact Universal.trC_spec (HPNP.pickδ y n) HPNP.pickFin () (some true)
    · exact Universal.trC_spec (HPNP.pickδ y n) HPNP.pickFin () (some false)

/-- The time polynomial of the machine that the proof of `pickRed_computable` builds, read off
by `rfl`: it depends on the two words only through `trC`, i.e. through `max |y| |n|`. -/
example {dec : List Bool → Bool} (C : TM2ComputableInPolyTime encodeBits encodeBool dec)
    (y n : List Bool) :
    (compComputableInPolyTime C
      (Universal.transducerComputable encodeBool (HPNP.pickδ y n) HPNP.pickFin ())).time =
      (Polynomial.C (2 + 2 * Universal.trC (HPNP.pickδ y n) HPNP.pickFin) * Polynomial.X +
          Polynomial.C (3 + 2 * Universal.trC (HPNP.pickδ y n) HPNP.pickFin)).comp
        (Polynomial.X + Polynomial.C (Composition.pushBound C.tm) * C.time) +
      Polynomial.C 2 * (Polynomial.X + Polynomial.C (Composition.pushBound C.tm) * C.time) +
      Polynomial.C 2 + C.time := rfl

/-- The function computed by that machine is `pickRed dec y n`, up to unfolding. -/
example {dec : List Bool → Bool} (y n : List Bool) :
    ((fun b : Bool => Universal.trRun (HPNP.pickδ y n) HPNP.pickFin () (encodeBool b)) ∘ dec) =
      HPNP.pickRed dec y n := by
  funext x
  exact HPNP.pick_trRun_encodeBool y n (dec x)
```

## Appendix B: the exploration (scratch, `#eval`, not proof)

```lean
/-- all bitstrings of length exactly `k` -/
def exact : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (exact k).flatMap fun w => [false :: w, true :: w]

/-- all bitstrings of length at most `k`, shortest first -/
def upTo (k : Nat) : List (List Bool) := (List.range (k + 1)).flatMap exact

-- my own versions of the map and of the table's run
def myPick (d : List Bool → Bool) (y n : List Bool) (x : List Bool) : List Bool :=
  if d x = true then y else n

def myRun (y n : List Bool) (l : List Bool) : List Bool := Id.run do
  let mut out : Array Bool := #[]
  for b in l do
    out := out ++ (if b then y else n).toArray
  return out.toList

def dFirst (x : List Bool) : Bool := match x with | true :: _ => true | _ => false
def dParity (x : List Bool) : Bool := (x.filter id).length % 2 == 1
def dEven (x : List Bool) : Bool := x.length % 2 == 0
def dPal (x : List Bool) : Bool := x == x.reverse
def dHas11 : List Bool → Bool
  | true :: true :: _ => true
  | _ :: t => dHas11 t
  | [] => false
def dLen3 (x : List Bool) : Bool := x.length == 3

def deciders : List (String × (List Bool → Bool)) :=
  [("first", dFirst), ("parity", dParity), ("even", dEven), ("pal", dPal), ("has11", dHas11),
   ("len3", dLen3)]

/-- first member and first non-member, by search up to length 6 -/
def firstYes (d : List Bool → Bool) : Option (List Bool) := (upTo 6).find? d
def firstNo (d : List Bool → Bool) : Option (List Bool) := (upTo 6).find? fun x => !d x

-- the reduction property for every ordered pair of the six deciders
#eval Id.run do
  let mut total := 0
  let mut bad := 0
  for (_, dA) in deciders do
    for (_, dB) in deciders do
      match firstYes dB, firstNo dB with
      | some y, some n =>
        for x in upTo 12 do
          total := total + 1
          if dA x != dB (HPNP.pickRed dA y n x) then bad := bad + 1
      | _, _ => pure ()
  return (total, bad)          -- (294876, 0)

-- the other tests compare `HPNP.pickRed d y n x` with `myPick d y n x`, and
-- `Universal.trRun (HPNP.pickδ y n) HPNP.pickFin () l` with `myRun y n l`
```
