# A reader's guide

This guide is for a mathematically literate reader who has never used Lean and
knows only the informal idea of P versus NP. It explains what the repository
contains, why its proofs can be trusted without being read, how to read the
central definitions, and where to start.

It adds no claims. Exact statements, evidence and limitations are in
[the progress report](PROGRESS.md); where this guide and that report differ,
the report is right.

## What this repository is and is not

**It is not a proof that P ≠ NP or that P = NP, and it is not progress towards
one.** No new theorem is claimed.

It is a collection of more than 48,000 lines of proofs, in the proof language
Lean 4, of *known, classical* results of complexity theory: facts found in
textbooks, some of them more than fifty years old. The results about P and NP
are all stated for one fixed, formal definition of those classes.

Three things are unusual about it:

- The proofs were written by AI agents, not by a person.
- Every proof was checked by the Lean kernel, a small program that accepts a
  proof only if each step follows from the definitions and the logical rules.
- Separate AI agents, working without the authors' conclusions, then audited
  the *statements*: do the definitions and theorems say what the accompanying
  prose says they say? Their reports are in
  [`research/reports/`](../research/reports/). Two small files were not
  audited; the progress report names them.

The proofs are long and are not written to be read. The statements are short,
and this guide is about them.

## How to trust a proof you cannot read

### What the kernel guarantees

Each theorem in a Lean file has a *statement* (a formula) and a *proof*, from
which Lean builds a formal derivation that the kernel checks mechanically. If
the file compiles, the statement follows from the definitions it mentions and
the axioms of Lean's logic, whoever wrote the proof and whether or not anyone
understands it. A wrong proof does not compile.

So a reader need not check the proofs, only that each *statement* means what
is claimed. That is a much smaller job: the central definitions here take
about twenty lines.

### What `#print axioms` shows

There are ways to make Lean accept something unproved: writing `sorry` in
place of a proof, or declaring a new axiom. The command `#print axioms name`
lists every axiom that the proof of `name` depends on, however indirectly. A
`sorry` anywhere in that chain shows up in the list as `sorryAx`.

For the theorems in this repository the list contains at most three entries:
`propext`, `Classical.choice` and `Quot.sound`. These are the standard axioms
of Lean's mathematical library, Mathlib; they amount to ordinary classical
mathematics. Nothing else is assumed. The script
`scripts/verify_lean_certificates.py` recompiles every source file and checks
each printed axiom list. It also rejects files that contain the tokens
`sorry`, `admit`, `set_option` or `native_decide`. It checks only theorems
that carry a `#print axioms` line, and it does not check that a theorem named
in the prose is the one printed.

### What the audits add

The kernel cannot tell whether a definition called `InNP` deserves the name.
A theorem can be true for a silly reason, for example because a definition is
accidentally empty. The audits looked for exactly that. They compared
definitions with textbook notions, looked for hidden hypotheses, and checked
that statements are not vacuous. They found errors in the prose several times,
and the documents were corrected. The audits are themselves the work of AI
agents: a second reading, not a guarantee.

### What still rests on human judgement

- **That the definitions capture the textbook notions.** This is a written
  argument, reviewed by the audits. In the end somebody must read a
  definition and agree that it says "polynomial time"; the one offered for
  that is in
  [`SingleTape.lean`](../formalization/PvsNpCertificates/SingleTape.lean).
- **Mathlib and the toolchain.** The machine models (`TM0`, `TM2`) are
  Mathlib's. The Lean compiler and the precompiled Mathlib files were used as
  distributed, not rebuilt or audited here. The setup script has not been
  tried on a fresh copy of the repository.
- **The encodings.** Whether a particular encoding of circuits or formulas as
  bitstrings is a fair rendering of the textbook problem is a judgement.
- **The long proofs.** No human has read them. They rest on the kernel alone.

## Reading the statement

The file
[`Statement.lean`](../formalization/PvsNpCertificates/Statement.lean) is 78
lines long, and most of it is comments. This section goes through it.

### Notation

- `∀ x, …` means "for all `x`". `∃ x, …` means "there exists `x` such that".
- `A ∧ B` is "A and B", `A ∨ B` is "A or B", `¬ A` is "not A", `A → B` is "A
  implies B", and `A ↔ B` is "A if and only if B".
- `x : T` means "`x` is an object of type `T`"; read a type as a set.
- `Bool` is the set of the two truth values `true` and `false`, used as bits.
- `List Bool` is the set of finite sequences of bits: bitstrings.
- `x.length` is the length of the list `x`.
- `A × B` is the set of pairs. For a pair `xc`, `xc.1` and `xc.2` are its
  components.
- `A → B` between types is the set of functions from `A` to `B`.
  `fun x => e` is the function sending `x` to `e`.
- `ℕ` is the natural numbers. `Polynomial ℕ` is the set of polynomials with
  natural-number coefficients, and `p.eval n` is the value `p(n)`. So
  `p.eval x.length` is `p(|x|)`.
- `Prop` is the type of statements. `def Name : Prop := …` gives a name to a
  statement. It does not assert that the statement is true.
- `Nonempty T` says that the type `T` has at least one element.

### Languages

A *language* is a set of bitstrings; a decision problem is identified with the
set of inputs whose answer is "yes". Lean writes this type `Language Bool`,
and `x ∈ L` means that the bitstring `x` belongs to `L`.

### The machine model

"Polynomial time" needs a model of computation. The file uses Mathlib's
*multi-stack machine*: finitely many stacks (lists that can be read and
changed only at one end), a finite program, and a finite internal memory. The
input starts on one stack, and the machine must halt with the answer on
another.

Mathlib's `TM2ComputableInPolyTime enc_in enc_out f` is the type of
certificates that the function `f` is computed in polynomial time. An element
consists of a machine, a polynomial `time`, and a proof that on every input
`a` the machine halts within `time(length of the encoded input)` steps with
the encoding of `f a` as its output. The two encodings say how inputs and
outputs are written as lists of symbols.

This is not the single-tape Turing machine of the textbooks. To remove the
doubt, [`Equivalence.lean`](../formalization/PvsNpCertificates/Equivalence.lean)
proves that the classes defined below are the same as those defined with
single-tape Turing machines. Each model simulates the other with polynomial
overhead, and both simulations are proved in Lean.

### Encodings

```lean
def encodeBits : List Bool → List Bool := fun x => x
```

A bitstring is given to a machine as itself.

```lean
def encodePair : List Bool × List Bool → List (Bool ⊕ Bool) :=
  fun xc => xc.1.map Sum.inl ++ xc.2.map Sum.inr
```

A verifier (see below) receives two bitstrings, an instance `x` and a
certificate `c`. `Bool ⊕ Bool` is two disjoint copies of the bits: "left"
bits and "right" bits. The pair is written as the bits of `x` marked left,
followed (`++` joins lists) by the bits of `c` marked right. The marks show
where `x` ends.

### P

```lean
def InP (L : Language Bool) : Prop :=
  ∃ decide : List Bool → Bool,
    (∀ x, x ∈ L ↔ decide x = true) ∧
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool decide)
```

In words: `L` is in P if there is a function `decide` from bitstrings to truth
values such that

1. `x` is in `L` exactly when `decide x` is `true`, and
2. some machine computes `decide` in polynomial time.

`encodeBool` is Mathlib's encoding of a truth value as a single symbol.
`Nonempty (…)` says only that such a machine and time bound exist.

### NP

```lean
def InNP (L : Language Bool) : Prop :=
  ∃ (verify : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify) ∧
    ∀ x, x ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval x.length ∧ verify (x, c) = true
```

In words: `L` is in NP if there are a function `verify`, taking an instance
and a certificate to a truth value, and a polynomial `p`, such that

1. some machine computes `verify` in polynomial time, and
2. `x` is in `L` exactly when some certificate `c` of length at most `p(|x|)`
   makes `verify (x, c)` true.

This is the "solutions can be checked quickly" definition: a filled-in Sudoku
grid is a certificate, and checking it is the verifier. The length bound
matters: the verifier's time is measured against the length of instance and
certificate together, so an unboundedly long certificate would buy it
unbounded time.

### The question

```lean
def PEqNP : Prop := ∀ L : Language Bool, InNP L → InP L
def PNeNP : Prop := ∃ L : Language Bool, InNP L ∧ ¬ InP L
```

`PEqNP` says that every language in NP is in P. `PNeNP` says that some
language in NP is not in P. These are *names for statements*. Neither is
proved anywhere in the repository, and neither is assumed as an axiom. (Some
theorems have the form "if `PEqNP` then …"; that is an implication, not an
assumption.)

The only theorem in the file is

```lean
theorem pNeNP_iff_not_pEqNP : PNeNP ↔ ¬ PEqNP
```

which says that the two statements are negations of each other. Its proof is
three lines of logic.

`PEqNP` gives only one inclusion, NP ⊆ P. The other, P ⊆ NP, is the theorem
`inP_imp_inNP`, proved in a separate file.

## A map of the results

All files are in
[`formalization/PvsNpCertificates/`](../formalization/PvsNpCertificates/). All
results are classical. None bears on whether `PEqNP` holds. The "caveat"
column gives the limitation that matters most; the progress report has the
rest.

### The statement and sanity checks

These show that the definitions behave as P and NP should.

| File | What is proved, in one sentence | Main theorem | Caveat |
| --- | --- | --- | --- |
| `Statement` | Nothing beyond the fact that the two statements are negations of each other. | `pNeNP_iff_not_pEqNP` | States the question only. |
| `ConstantMachine` | The empty language and the language of all bitstrings are in P and in NP. | `inP_empty`, `inNP_univ` | Shows only that the definitions are not vacuous. |
| `FirstBit` | The language of bitstrings whose first bit is 1 is in P and NP. | `inP_firstBit` | One easy example. |
| `PSubsetNP` | Every language in P is in NP. | `inP_imp_inNP` | Elementary. |
| `Complement` | If a language is in P, so is its complement. | `inP_complement` | Elementary. |
| `Determinism`, `FunctionUnique` | A machine has at most one output and one halting time per input. | `output_unique`, `fun_unique` | The function computed is determined by the machine *together with* its labelling of symbols, not by the bare machine. |
| `NotAllInP` | Only countably many languages are in P or in NP, so some language is in neither. | `exists_not_inP`, `exists_not_inNP` | The language is not explicit; says nothing about a language in NP outside P. |

### Model independence

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `SingleTape` | Nothing; it defines P and NP with single-tape Turing machines. | (definitions) | That these are the textbook definitions is a reviewed written judgement. |
| `SingleTapeToStack`, `StackToSingleTape` | Each machine model simulates the other with polynomial overhead. | `tm2_of_singleTape`, `singleTape_of_tm2` | Proofs rest on the kernel alone. |
| `Equivalence` | The multi-stack and single-tape classes, and the two forms of each statement, coincide. | `pEqNP_iff_singleTapePEqNP` | Both sides share the encodings and the certificate convention; an error there would be mirrored on both sides. |

### Reductions and NP-completeness

A language `A` *reduces* to `B` if a polynomial-time function maps members of
`A` to members of `B` and non-members to non-members. `B` is *NP-complete* if
it is in NP and every language in NP reduces to it.

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `Composition` | Running one polynomial-time machine after another is polynomial-time; if `B` is NP-complete then P = NP exactly when `B` is in P. | `compComputableInPolyTime`, `pEqNP_iff_npComplete_inP` | Says nothing about whether any NP-complete language is in P. |
| `ReductionSanity` | The empty and the full language are not NP-hard. | `not_npHard_empty` | Not independently reviewed. |
| `Universal` | An NP-complete language exists. | `exists_npComplete` | The language is an artificial "does this machine accept within this many steps" language, not a natural problem. |
| `CircuitSat` | Circuit satisfiability is NP-complete (the circuit form of the Cook–Levin theorem). | `circuitSat_npComplete` | One specific encoding in which every bitstring is read as a circuit and wire references are written in unary; the binary variant is not formalized. |
| `CnfSat` | Satisfiability of CNF formulas, and of formulas with at most three literals per clause, is NP-complete. | `cnfSat_npComplete`, `threeSat_npComplete` | Unary variable indices (binary indices are in `CnfSatBin`); every bitstring decodes to a formula; "3-SAT" here means *at most* three literals per clause (exactly three, with repeated literals allowed, is in `ExactThreeSat`). |
| `IndependentSet` | Independent Set (a graph has `k` pairwise non-adjacent vertices) is NP-complete. | `independentSet_npComplete` | All numbers, including `k`, in unary; every bitstring decodes to an instance. |
| `VertexCover` | Vertex Cover (at most `k` vertices touch every edge) is NP-complete, by reductions to and from Independent Set. | `vertexCover_npComplete` | Same unary code and total decoder as Independent Set; out-of-range edges ignored. |
| `Clique` | Clique (`k` vertices pairwise joined by edges) is NP-complete, by reductions to and from Independent Set through an explicit complement graph. | `clique_npComplete` | Same unary code and total decoder as Independent Set; the reductions add one vertex and raise `k` by one. |
| `ThreeColoring` | 3-Colourability (a graph can be coloured with three colours so that no edge joins two vertices of the same colour) is NP-complete, by reduction from 3-SAT. | `threeColorable_npComplete` | Same unary code and total decoder as Independent Set, with `k` ignored; out-of-range edges impose nothing (the reduction's output can contain some); a loop on a vertex makes a non-member. |
| `DominatingSet` | Dominating Set (at most `k` vertices such that every other vertex is adjacent to one of them) is NP-complete, by reduction from CNF-SAT. | `dominatingSet_npComplete` | Same unary code and total decoder as Independent Set; loops and out-of-range edges have no effect. |
| `HittingSet` | Hitting Set (at most `k` elements meeting every set of a family) is NP-complete, by reduction from CNF-SAT. | `hittingSet_npComplete` | The code writes the family as a CNF code (element `e` = literal with variable `e / 2`), chosen so the reduction copies its input; equivalence with a plain unary element code is not formalized. |
| `SetCover` | Set Cover (at most `k` sets of a family covering the numbers below `n`) is NP-complete, by a machine-computed duality with Hitting Set. | `setCover_npComplete` | Explicit universe; elements in plain unary; the union-of-family variant is not formalized. |
| `StrictGraphs` | The five graph problems remain NP-complete when only canonical codes of clean instances (no loops, no edges outside the vertex range) count as members; recognising such codes is in P. | `inP_strictCode`, `independentSetStrict_npComplete` | Repeated edges and any `k` are still allowed; numbers remain unary. |
| `SubsetSum` | Subset Sum (does some sublist of a list of numbers add up to a target?) with numbers written in binary is NP-complete, by reduction from 3-SAT. | `subsetSum_npComplete` | One particular binary format (little-endian, target first, leading zeros allowed and used by the reduction); its strict canonical version is in `SubsetSumStrict`; other formats are not formalized. |
| `SubsetSumStrict` | Subset Sum with binary numbers remains NP-complete when only canonical codes (no leading zeros, at least the target, nothing after the last number) are members: a polynomial-time normaliser reduces the lenient language to the strict one, and recognising canonical codes is in P. | `subsetSumStrict_npComplete`, `subsetSum_reducible_subsetSumStrict` | Still the one binary format of `SubsetSum` (little-endian, target first, three-token code); other binary formats and translations between formats are not formalized. |
| `CnfSatBin` | Satisfiability of CNF formulas, and of formulas with at most three literals per clause, remains NP-complete when variable indices are written in binary. | `cnfSatBin_npComplete`, `threeSatBin_npComplete` | One particular binary format (little-endian rows, leading zeros allowed, every bitstring decodes to a formula); the hardness reduction only renames the variable `x` to `2^x - 1`, whose numeral is `x` one bits (one digit for every unary mark, so nothing is compressed); other binary formats are not formalized. |
| `PolyHierarchy` | The polynomial hierarchy, defined level by level with bounded quantifiers: level 1 is NP, every level `k` is closed under reductions and is the class given by `k` alternating polynomially bounded quantifiers over a language of P, and if P = NP then every level is contained in P. | `sigmaP_subset_inP_of_pEqNP`, `pEqNP_iff_inPH_subset_inP`, `sigmaP_iff_alt` | No collapse or separation is proved, only implications from hypotheses such as P = NP, and whether the hierarchy is proper stays open; one particular pair code for pairs and tuples; oracle machines and the inclusion in PSPACE are not formalized. |
| `Partition` | Partition (can a list of numbers be split into two parts of equal sum?) with numbers written in binary is NP-complete, by a reduction from 3-SAT that writes the numbers of the Subset Sum instance of `SubsetSum`, without its target, and one balancing number; it remains NP-complete when only canonical codes are members. | `partition_npComplete`, `partitionStrict_npComplete` | The one binary format of `SubsetSum` without a target (little-endian; in the lenient language leading zeros are allowed and used by the reduction; the empty string is a member of both languages); no explicit reduction from Subset Sum; other formats are not formalized. |
| `ExactThreeSat` | Satisfiability of CNF formulas with exactly three literals in every clause is NP-complete, by a padding reduction from 3-SAT with at most three literals per clause that is computed by one finite-state transducer. | `exactThreeSat_npComplete`, `threeSat_reducible_exactThreeSat` | A clause is a list, so repeated literals are allowed and counted, and the reduction's output uses them (clauses such as `¬z ∨ ¬z ∨ ¬z` and `l ∨ z ∨ z`); the variants with three pairwise different literals or three different variables per clause are not formalized; unary variable indices and the total decoder of `CnfSat`. |
| `CoNP` | coNP-hardness and coNP-completeness; unsatisfiability is coNP-complete; if P = NP then NP = coNP; NP = coNP exactly when unsatisfiability is in NP. | `pNeNP_of_not_npEqCoNP`, `npEqCoNP_iff_inNP_compl_cnfSat` | Between P = NP and NP = coNP only the implication from the first to the second is proved (the converse is open); nothing is decided. |

Closure properties and coNP:

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `Closure` | P and NP are each closed under union and intersection; NP is closed under reductions; if P = NP then NP = coNP (coNP: languages whose complement is in NP). | `inNP_sup`, `inNP_of_reducible`, `inNP_iff_inCoNP_of_pEqNP` | Textbook material; the long simulation proofs rest on the kernel. |

### Time and space classes

EXP is the class of languages decidable in time `2^(polynomial)`. PSPACE is
the class decidable with polynomially much memory.

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `Diagonal` | An explicitly defined language is not in P. | `diagLanguage_not_inP` | Built by diagonalization for this purpose; not a natural problem; nothing about NP. |
| `DiagonalUpper` | That language is decidable in time `C · 2^(3n)`. | `exists_expTime_not_polyTime` | One separation, not the general time-hierarchy theorem. |
| `ExpTime` | P ⊆ NP ⊆ EXP, and P ≠ EXP. | `inEXP_of_inNP`, `exists_inEXP_not_inP` | See the note below on `pNeNP_or_np_ne_exp`. |
| `PSpace` | P ⊆ NP ⊆ PSPACE ⊆ EXP. | `p_np_pspace_exp_chain` | PSPACE is defined for the multi-stack model (stack lengths, halting required); its equality with single-tape polynomial space is standard but not formalized. |

A note on two theorems whose statements mention `PNeNP`. `ExpTime` proves
`pNeNP_or_np_ne_exp`: "P ≠ NP, or some language in EXP is not in NP".
`PSpace` proves a three-way version. These are true, but they **carry no
information about P versus NP**. Each is a short logical consequence of
P ≠ EXP, holds whichever way the question is resolved, and does not say which
alternative holds.

### Circuits

A Boolean circuit is a network of AND, OR and NOT gates. A De Morgan formula
is an expression built with binary AND and OR from variables and negated
variables; its size is its number of leaves. P/poly is the class of languages
that have, for each input length `n`, a circuit of size polynomial in `n`.

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `Counting`, `Circuits`, `CircuitsComplete` | For every `n ≥ 1` some function of `n` bits has no circuit with `2^n / (4n)` or fewer gates (Shannon, 1949). | `exists_function_requiring_size` | A counting argument: it exhibits no such function and says nothing about NP. `CircuitsComplete` is not independently reviewed. |
| `PPoly`, `PPolySanity` | Every language in P has polynomial-size circuits, so a language in NP without them would give P ≠ NP. | `inPPoly_of_inP`, `pNeNP_of_not_inPPoly` | No circuit lower bound for any language in NP is proved. |
| `Khrapchenko`, `LowerBoundSanity` | Every De Morgan formula for the parity of `n` bits has at least `n²` leaves (Khrapchenko, 1971). | `parity_formula_size` | About formulas, not circuits; the method cannot exceed a quadratic bound. |

### Bridges to other projects and the Left to Solve contributions

Two other projects have published Lean statements of P versus NP: Google
DeepMind's `formal-conjectures` and the public site Left to Solve.

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `FormalConjecturesBridge` | A local copy of the `formal-conjectures` statement of P ≠ NP is equivalent to `PNeNP`. | `fc_P_ne_NP_iff` | About the local copy, compiled with this repository's versions of Lean and Mathlib; transfer to the upstream declarations is not machine-checked. |
| `LeftToSolve`, `LeftToSolveR1` | The same for the Left to Solve statement, and two steps of reductions posted there. | `lts_main_iff`, `LTS.R3_H3`, `LTS.R1_H2_R1_H2` | The same caveat for the equivalence. The two steps were later checked and merged upstream (below). |

On Left to Solve, contributors post *reductions*: lists of intermediate steps
that would together imply a problem's statement. Four proofs of such steps
from this project were merged into the upstream repository on 2026-12-24
(pull requests 354800, 354941, 355832 and 355836), after passing upstream's
own automatic check. The last two exist only as files for the upstream
toolchain, in [`research/upstream/`](../research/upstream/); they are not part
of this repository's Lean project and are not covered by its replay script.

These four steps are **machine-construction facts**. They say that certain
machines built from given ones (compositions, paddings, a parse-and-compare
verifier) run within stated time bounds. They are not progress on the
problem. Where the progress report looks at the rest of a reduction, the
difficulty lies elsewhere: the reduction containing `R1.H2.R1.H2` also needs
a hypothesis that, given the other steps, implies P ≠ NP, and the other
unproved step of the reduction containing `R3.H3` reads informally as
NEXP ⊄ EXP, a well-known open problem. On that site a step earns points only
if its whole reduction is completed, and for a reduction to P ≠ NP that is
not to be expected.

One further contribution is a *review report*
([issue 355745](https://github.com/lefttosolve2/open-math-agents/issues/355745)):
a Lean disproof, compiled with the upstream toolchain and kept in
`research/upstream/`, of step `R7.H3` of another contributor's reduction. The step
asserted that a table-lookup function has no polynomial-size circuits; it has
circuits of linear size. The report had not been confirmed by upstream
contributors when this guide was written. Details are in
[`research/upstream/README.md`](../research/upstream/README.md).

## Where to start reading

For a reader who wants to understand one thing properly, in this order:

1. **[`Statement.lean`](../formalization/PvsNpCertificates/Statement.lean)**
   (78 lines), with the section above beside it.

2. **[`ConstantMachine.lean`](../formalization/PvsNpCertificates/ConstantMachine.lean)**
   (174 lines), the smallest complete machine construction. For a fixed bit
   `b` it defines a machine with an input stack and an output stack. Each
   step removes one symbol from the input stack; when the machine finds that
   stack empty it puts `b` on the output stack and halts. On an input of
   length `n` this takes exactly `n + 1` steps.

   The file then proves what the machine does. `const_step_cons` and
   `const_step_nil` describe a single step. `const_iterate` shows by induction
   that `n + 1` steps lead from the start to the halting configuration with
   output `b`. `constComputableInPolyTime` packages this, with the polynomial
   `X + 1`, as a certificate of polynomial-time computability. The last
   theorems conclude that the empty language (always "no") and the full
   language (always "yes") are in P and in NP. The larger constructions
   follow broadly the same pattern: define a machine, describe one step,
   induct over the run, bound the time.

3. **The statement of `inP_imp_inNP`** in
   [`PSubsetNP.lean`](../formalization/PvsNpCertificates/PSubsetNP.lean):

   ```lean
   theorem inP_imp_inNP (L : Language Bool) : InP L → InNP L
   ```

   If `L` is in P then `L` is in NP. The idea is one line: the verifier
   ignores the certificate and runs the decider. The file is about 450 lines,
   because the verifier must be an actual machine that discards the
   certificate, restores the instance and runs the decider's program. Read
   the statement and skip the proof.

4. **The four statements of
   [`Equivalence.lean`](../formalization/PvsNpCertificates/Equivalence.lean)**
   (68 lines), with the single-tape definitions in
   [`SingleTape.lean`](../formalization/PvsNpCertificates/SingleTape.lean):

   ```lean
   theorem inP_iff_singleTapeInP (L : Language Bool) : InP L ↔ SingleTapeInP L
   theorem inNP_iff_singleTapeInNP (L : Language Bool) : InNP L ↔ SingleTapeInNP L
   theorem pEqNP_iff_singleTapePEqNP : PEqNP ↔ SingleTapePEqNP
   theorem pNeNP_iff_singleTapePNeNP : PNeNP ↔ SingleTapePNeNP
   ```

   Membership in P, and in NP, is the same whether defined with multi-stack
   or single-tape machines, so the two forms of "P = NP" and of "P ≠ NP" are
   equivalent.

After that, [the progress report](PROGRESS.md) lists every result with its
exact statement.

## What this is good for, honestly

Possible uses:

- **A checked reference for definitions.** One compiled definition of P, NP,
  reductions, NP-completeness, coNP, the polynomial hierarchy (by bounded
  quantifiers), EXP, PSPACE and P/poly, with sanity checks, and with P and NP
  proved to agree with local copies of two other projects' definitions.
- **A worked example of formalizing machine constructions.** Proving that a
  concrete machine runs in a given time is laborious.
- **Components that fill a known gap.** The pinned version of Mathlib has no
  theorem that polynomial-time machines of this kind compose, and no timed
  simulation between its machine models. Both are proved here, though not in
  a form a library would accept.
- **A test case for AI-assisted formalization.** The repository records what
  agents produced, what the kernel accepted and what the audits corrected.

Limits:

- **No human author understands all of it.** The proofs were written by AI
  agents and no person has read them. The audits were also done by AI agents,
  not by complexity theorists.
- **The proofs are not idiomatic.** They have not been reviewed for style,
  generality or maintainability.
- **Encodings are sometimes non-standard.** Most NP-completeness results use decoders that accept every bitstring (strict formats, in which only canonical codes are members, are treated for the five graph problems, for Subset Sum and for Partition) and unary indices and numbers (binary numbers are treated for Subset Sum and for Partition, and binary variable indices for CNF-SAT and 3-SAT in `CnfSatBin`). Binary variants of the other problems are not formalized.
- **Nothing has been accepted into any library.** The only outside acceptance
  is the four Left to Solve steps, merged after that project's automatic
  check.
- **Nothing here bears on whether P = NP.** Every result is prior art. Stating
  a question formally and proving textbook facts around it is not progress on
  the question.
