# A reader's guide

This guide is for a mathematically literate reader who has never used Lean and
knows only the informal idea of P versus NP. It explains what the repository
contains, why its proofs can be trusted without being read, how to read the
central definitions, what has and has not been established, and where to
start. It describes the repository as it stood on 2026-12-25.

It adds no claims. Exact statements, evidence and limitations are in
[the progress report](PROGRESS.md); where this guide and that report differ,
the report is right.

## What this repository is and is not

**It is not a proof that P ≠ NP or that P = NP, and it is not progress towards
one.** No new theorem is claimed.

It is a collection of proofs, in the proof language Lean 4, of *known,
classical* results of complexity theory: facts found in textbooks, some of
them more than fifty years old. There are 50 Lean files with about 60,000
lines. The results about P and NP are all stated for one fixed, formal
definition of those classes.

Three things are unusual about it:

- The proofs were written by AI agents, not by a person.
- Every proof was checked by the Lean kernel, a small program that accepts a
  proof only if each step follows from the definitions and the logical rules.
- Separate AI agents, working without the authors' conclusions, then audited
  the *statements*: do the definitions and theorems say what the accompanying
  prose says they say? Their reports are in
  [`research/reports/`](../research/reports/). Each of the 50 files except the
  most recent, `UndirHamCycle`, is in the scope of at least one report.

The proofs are long and are not written to be read. The statements are short,
and this guide is about them.

### What has been proved, in brief

In plain words, and in the order of the map further down:

1. **The question is written down.** P, NP and the statements "P = NP" and
   "P ≠ NP" are defined formally. Simple checks show that the definitions are
   not accidentally empty and do not admit everything.
2. **The definitions do not depend on the kind of machine.** Two different
   models of Turing machine give the same P and the same NP. Machines can be
   run one after another, and one machine can imitate any other.
3. **A chain of classical problems is NP-complete**, that is, as hard as any
   problem in NP: circuit satisfiability, satisfiability of formulas (SAT and
   3-SAT), Independent Set, Vertex Cover, Clique, 3-Colourability, Dominating
   Set, Hitting Set, Set Cover, Hamiltonian Cycle (for directed and for
   undirected graphs), Subset Sum and Partition.
4. **Some of these results are repeated for other ways of writing the
   input**: formats that reject badly written inputs, and numbers written in
   binary instead of as tally marks.
5. **The classes sit inside each other as the textbooks say**:
   P ⊆ NP ⊆ PSPACE ⊆ EXP, and P ≠ EXP. Around this chain: coNP, the
   polynomial hierarchy, circuits of polynomial size, and two classical lower
   bounds.
6. **The definitions agree with those of two other projects**, for local
   copies of their definitions. Four small proofs were accepted by one of
   them, the public site Left to Solve.

None of this says whether P = NP. Several theorems have the form "if P = NP
then …". Such a theorem is an implication. It does not say that P = NP, and
it decides nothing.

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
mathematics. Nothing else is assumed.

### What the replay tool checks

The script `scripts/verify_lean_certificates.py`, called the replay tool
below, repeats these checks for the whole repository. It builds the project,
recompiles every registered source file and compares each printed axiom list
with the three permitted axioms. It fails on any compiler warning, rejects
files that contain the tokens `sorry`, `admit`, `set_option` or
`native_decide`, and fails if a Lean file in the source directory is not
registered in the project. Its reports are kept in
[`formalization/evidence/`](../formalization/evidence/).

At present 2,129 theorems in the 50 files pass it: the figure is from a full
run over all 50 files, made on 2026-12-30 after `UndirHamCycle` was added.

The tool has two limits. It checks only theorems that carry a `#print axioms`
line; a lemma without one is covered only if a checked theorem depends on it.
And it does not check that a theorem named in the prose is the one printed.
A saved report is a record, not a certificate: the check is meant to be run
again (see "Running the checks yourself" below).

### What the audits add, and what they leave out

The kernel cannot tell whether a definition called `InNP` deserves the name.
A theorem can be true for a silly reason, for example because a definition is
accidentally empty. The audits looked for exactly that. They compared
definitions with textbook notions, looked for hidden hypotheses, and checked
that statements are not vacuous.

An audit is a review of one or a few files by an AI agent that had no part in
writing them. What it covers is stated in its report, and the reports differ
in scope. As an example, in each of the reports on `SubsetSumStrict`,
`CnfSatBin`, `PolyHierarchy`, `Partition` and `ExactThreeSat` the auditor

- printed the exact statements and definitions from Lean and compared them,
  sentence by sentence, with the prose in the documents and in the file's
  header comment;
- judged whether each definition deserves its name, using small examples
  worked by hand and checked by the kernel in scratch files;
- worked through the main arguments again independently, and compared the
  file's functions with programs of the auditor's own on many inputs,
  including every bitstring up to some length;
- searched the file for holes and for unusual commands;
- recompiled the file and compared the output with the stored evidence.

The same reports say what was left out:

- The proofs were not checked step by step. That is the kernel's job.
- Definitions and machines covered by earlier reports were not examined
  again.
- The full build and the replay tool were not run; only the file under
  review was recompiled.
- The comparisons on inputs are exploration, not proof. They stop at short
  inputs; the general statements rest on the kernel.
- The scratch files were not kept.

Several of the earlier audits are narrower: the progress report describes
them as audits of "statement-versus-prose agreement". Two small files,
`ReductionSanity` and `CircuitsComplete`, were copied from the appendices of
audit reports and were audited only later
([report](../research/reports/2026-12-25-reduction-sanity-circuits-complete-independent-audit.md)).
The Python computation has had no independent review.

The audits found errors in the prose several times, and the documents were
corrected. In the five files named above and in `HardnessUnderPEqNP` they
found no defect in a Lean statement. The audits are themselves the work of
AI agents and have not been
checked by a person: a second reading, not a guarantee.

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
- **The encodings.** Whether a particular way of writing circuits, formulas,
  graphs or lists of numbers as bitstrings is a fair rendering of the
  textbook problem is a judgement.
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
results are classical. None bears on whether `PEqNP` holds. Each table row
names a file, says in one sentence what it proves, and names a theorem to
look for. The "caveat" column gives the limitation that matters most; the
progress report has the rest.

The six groups below are those of the summary near the top of this guide.

### 1. The statement and its sanity checks

These files show that the definitions behave as P and NP should. A definition
that was accidentally empty, or that admitted every language, would make
every later theorem meaningless, and these checks rule that out. They are
elementary facts about the definitions and say nothing about any hard
problem.

| File | What is proved, in one sentence | Main theorem | Caveat |
| --- | --- | --- | --- |
| `Statement` | Nothing beyond the fact that the two statements are negations of each other. | `pNeNP_iff_not_pEqNP` | States the question only. |
| `ConstantMachine` | The empty language and the language of all bitstrings are in P and in NP. | `inP_empty`, `inNP_univ` | Shows only that the definitions are not vacuous. |
| `FirstBit` | The language of bitstrings whose first bit is 1 is in P and NP. | `inP_firstBit` | One easy example. |
| `PSubsetNP` | Every language in P is in NP. | `inP_imp_inNP` | Elementary. |
| `Complement` | If a language is in P, so is its complement. | `inP_complement` | Elementary. |
| `Determinism`, `FunctionUnique` | A machine has at most one output and one halting time per input. | `output_unique`, `fun_unique` | The function computed is determined by the machine *together with* its labelling of symbols, not by the bare machine. |
| `NotAllInP` | Only countably many languages are in P or in NP, so some language is in neither. | `exists_not_inP`, `exists_not_inNP` | The language is not explicit; says nothing about a language in NP outside P. |

### 2. Machine models: single tape, composition, a universal machine

"Polynomial time" should not depend on the kind of machine used to define it.
The statement uses machines with several stacks; textbooks use a machine with
one tape. The first three rows show that the two give the same P and the same
NP, because each kind of machine can imitate the other with only polynomial
extra time.

The other rows supply tools for everything that follows.

*Composition.* Running one polynomial-time machine after another is again
polynomial-time. Lean's library did not have this fact for these machines.

*Reductions.* A language `A` *reduces* to `B` if a polynomial-time function
maps members of `A` to members of `B` and non-members to non-members. A fast
method for `B` then gives a fast method for `A`. `B` is *NP-hard* if every
language in NP reduces to it, and *NP-complete* if it is also in NP. An
NP-complete problem is thus a hardest problem in NP: P = NP holds exactly
when it is in P. That is an equivalence. It does not say which side holds.

*A universal machine* is one machine that imitates any other machine from a
description of it. `Universal` builds one and uses it to show that an
NP-complete language exists at all. That language is artificial. Natural
problems follow in group 3.

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `SingleTape` | Nothing; it defines P and NP with single-tape Turing machines. | (definitions) | That these are the textbook definitions is a reviewed written judgement. |
| `SingleTapeToStack`, `StackToSingleTape` | Each machine model simulates the other with polynomial overhead. | `tm2_of_singleTape`, `singleTape_of_tm2` | Proofs rest on the kernel alone. |
| `Equivalence` | The multi-stack and single-tape classes, and the two forms of each statement, coincide. | `pEqNP_iff_singleTapePEqNP` | Both sides share the encodings and the certificate convention; an error there would be mirrored on both sides. |
| `Composition` | Running one polynomial-time machine after another is polynomial-time; if `B` is NP-complete then P = NP exactly when `B` is in P. | `compComputableInPolyTime`, `pEqNP_iff_npComplete_inP` | Says nothing about whether any NP-complete language is in P. |
| `ReductionSanity` | The empty and the full language are not NP-hard; if `B` is NP-hard and reduces to `C`, then `C` is NP-hard; some language is in neither P nor NP. | `not_npHard_empty`, `npHard_of_reducible` | Elementary. Nothing is assumed about P versus NP. |
| `Closure` | P and NP are each closed under union and intersection; NP is closed under reductions; if P = NP then NP = coNP (coNP: languages whose complement is in NP). | `inNP_sup`, `inNP_of_reducible`, `inNP_iff_inCoNP_of_pEqNP` | Textbook material; the long simulation proofs rest on the kernel. |
| `Universal` | An NP-complete language exists. | `exists_npComplete` | The language is an artificial "does this machine accept within this many steps" language, not a natural problem. |

### 3. The chain of NP-complete problems

Some terms first. A *CNF formula* is an AND of *clauses*; a clause is an OR
of *literals*; a literal is a variable or a negated variable. *SAT* asks
whether some assignment of true and false to the variables makes such a
formula true. *3-SAT* is the same question for formulas with at most three
literals in every clause. *Circuit satisfiability* asks the same of a
circuit, a network of logic gates. The other problems are described in the
table.

Each problem in this group is shown to be NP-complete: it is in NP, and every
problem in NP can be translated into it. The proofs form a chain. The first
link writes the run of an arbitrary verifier as a circuit; this is the
Cook–Levin theorem. Each later link translates a problem already known to be
NP-complete into the next one:

```text
every language in NP
 └─ circuit satisfiability
     └─ CNF-SAT and 3-SAT
         ├─ Independent Set ─┬─ Vertex Cover
         │                   └─ Clique
         ├─ 3-Colourability
         ├─ Dominating Set
         ├─ Hitting Set ─── Set Cover
         ├─ Directed Hamiltonian Cycle ─── Undirected Hamiltonian Cycle
         ├─ Subset Sum
         └─ Partition
```

A line stands for a translation that is computed by a polynomial-time machine
and is proved correct on every input. Independent Set, 3-Colourability,
Subset Sum and Partition are reached from 3-SAT; Dominating Set, Hitting Set
and Directed Hamiltonian Cycle from CNF-SAT.

Why this matters: these are the standard examples of problems whose solutions
are easy to check and for which no fast method of finding a solution is
known. Because each is NP-complete, P = NP holds exactly when any one of them
is in P, so they stand or fall together. The theorems establish that link and
nothing more. They do not say whether any of these problems is in P.

Three things to know about every row of the table:

- **Each theorem is about one way of writing instances as bitstrings.** A
  formula, a graph or a list of numbers must be written as a string of bits
  before a machine can read it, and the theorem is about the language of
  those strings. Other ways of writing the same problem are not covered
  unless a row says so.
- **Unary numbers.** Unless a row says otherwise, numbers (variable indices,
  vertex names, the bound `k`) are written in *unary*: the number 5 is five
  marks. Binary is the usual convention and is much shorter. For Subset Sum
  and Partition the difference is essential, because with unary numbers they
  are easy problems (a remark that is not formalized); these two are proved
  with binary numbers. For Independent Set, Vertex Cover, Clique and
  3-Colourability the audits argue informally that the versions with binary
  numbers are equivalent. That argument is not formalized. For SAT, binary
  notation is treated in group 4.
- **Lenient formats.** Every bitstring is read as some instance, however
  badly written, and is a member or not by conventions that the progress
  report lists. The conventions differ from problem to problem, for example
  in how an edge from a vertex to itself is treated.

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `CircuitSat` | Circuit satisfiability is NP-complete (the circuit form of the Cook–Levin theorem). | `circuitSat_npComplete` | One specific encoding in which every bitstring is read as a circuit and wire references are written in unary; the binary variant is not formalized. |
| `CnfSat` | Satisfiability of CNF formulas, and of formulas with at most three literals per clause, is NP-complete. | `cnfSat_npComplete`, `threeSat_npComplete` | Unary variable indices (binary indices are in `CnfSatBin`); every bitstring decodes to a formula; "3-SAT" here means *at most* three literals per clause (exactly three, with repeated literals allowed, is in `ExactThreeSat`). |
| `IndependentSet` | Independent Set (a graph has `k` pairwise non-adjacent vertices) is NP-complete. | `independentSet_npComplete` | All numbers, including `k`, in unary; every bitstring decodes to an instance. |
| `VertexCover` | Vertex Cover (at most `k` vertices touch every edge) is NP-complete, by reductions to and from Independent Set. | `vertexCover_npComplete` | Same unary code and total decoder as Independent Set; out-of-range edges ignored. |
| `Clique` | Clique (`k` vertices pairwise joined by edges) is NP-complete, by reductions to and from Independent Set through an explicit complement graph. | `clique_npComplete` | Same unary code and total decoder as Independent Set; the reductions add one vertex and raise `k` by one. |
| `ThreeColoring` | 3-Colourability (a graph can be coloured with three colours so that no edge joins two vertices of the same colour) is NP-complete, by reduction from 3-SAT. | `threeColorable_npComplete` | Same unary code and total decoder as Independent Set, with `k` ignored; out-of-range edges impose nothing (the reduction's output can contain some); a loop on a vertex makes a non-member. |
| `DominatingSet` | Dominating Set (at most `k` vertices such that every other vertex is adjacent to one of them) is NP-complete, by reduction from CNF-SAT. | `dominatingSet_npComplete` | Same unary code and total decoder as Independent Set; loops and out-of-range edges have no effect. |
| `HittingSet` | Hitting Set (at most `k` elements meeting every set of a family) is NP-complete, by reduction from CNF-SAT. | `hittingSet_npComplete` | The code writes the family as a CNF code (element `e` = literal with variable `e / 2`), chosen so the reduction copies its input; equivalence with a plain unary element code is not formalized. |
| `SetCover` | Set Cover (at most `k` sets of a family covering the numbers below `n`) is NP-complete, by a machine-computed duality with Hitting Set. | `setCover_npComplete` | Explicit universe; elements in plain unary; the union-of-family variant is not formalized. |
| `SubsetSum` | Subset Sum (does some sublist of a list of numbers add up to a target?) with numbers written in binary is NP-complete, by reduction from 3-SAT. | `subsetSum_npComplete` | One particular binary format (little-endian, target first, leading zeros allowed and used by the reduction); its strict canonical version is in `SubsetSumStrict`; other formats are not formalized. |
| `Partition` | Partition (can a list of numbers be split into two parts of equal sum?) with numbers written in binary is NP-complete, by a reduction from 3-SAT that writes the numbers of the Subset Sum instance of `SubsetSum`, without its target, and one balancing number; it remains NP-complete when only canonical codes are members. | `partition_npComplete`, `partitionStrict_npComplete` | The one binary format of `SubsetSum` without a target (little-endian; in the lenient language leading zeros are allowed and used by the reduction; the empty string is a member of both languages); no explicit reduction from Subset Sum; other formats are not formalized. |
| `HamCycle` | Directed Hamiltonian Cycle (a directed graph has a cycle through every vertex exactly once) is NP-complete, by a reduction from CNF-SAT and a verifier that checks a listed cycle. | `dirHamCycle_npComplete` | Directed graphs only, given as arc lists in the unary code and with the total decoder of Independent Set, with `k` ignored; the graph without vertices is a member; the reduction's graph closes the textbook construction into a cycle and replaces its junction and clause vertices by short paths; the undirected problem is treated in `UndirHamCycle`; Hamiltonian path and the travelling salesman problem are not formalized. |
| `UndirHamCycle` | Undirected Hamiltonian Cycle (an undirected graph has a cycle through every vertex exactly once) is NP-complete, by vertex splitting from the directed problem and a verifier that checks a listed cycle; the definition agrees with Mathlib's `SimpleGraph.IsHamiltonian` for every number of vertices. | `undirHamCycle_npComplete`, `UHam.hasHamCycle_iff_isHamiltonian` | Graphs given as pair lists in the unary code and with the total decoder of Independent Set, with `k` ignored; Mathlib's conventions for fewer than three vertices (the graph with one vertex is a member, graphs with no or two vertices are not), so the reduction maps a directed instance without vertices to a triangle; Hamiltonian path, the travelling salesman problem, strict formats and binary vertex numbers are not formalized. |

### 4. The same problems in stricter and more compact formats

The results of group 3 leave three doubts: the lenient formats, the unary
numbers, and what "3-SAT" means. These files settle each doubt for some of
the problems. The first table below shows for which.

*Strict formats.* A lenient format reads every bitstring as an instance. A
*strict* format admits only *canonical codes*: strings that are exactly the
code of an instance, with nothing malformed and nothing left over. Every
other string is a non-member. For the code in question this is the textbook
"set of encodings of yes-instances". NP-completeness is proved for strict
versions of five graph problems (Independent Set, Vertex Cover, Clique,
3-Colourability and Dominating Set), of Subset Sum and of Partition; for the
two Hamiltonian cycle problems no strict version is defined. For
Subset Sum and Partition a clean-up map, proved correct on every input,
turns every lenient input into a canonical code with the same answer. For
the five graph problems no such general map is formalized; their strict
versions are reached by translations whose outputs are always canonical.

*Binary notation.* Subset Sum and Partition are proved with binary numbers
from the start. `CnfSatBin` proves SAT and 3-SAT with variable indices in
binary. Its hardness half is weak, and the documents say so: the translation
from the unary format only renames variable number `x` to variable number
`2^x − 1`, whose binary numeral is `x` ones, so nothing is compressed. What
is new is the other half, a verifier for binary inputs, which can be far
shorter than unary ones. Hardness for formulas whose variables are numbered
consecutively is not proved.

*Exactly three literals.* 3-SAT in `CnfSat` allows clauses with fewer than
three literals. `ExactThreeSat` proves the version in which every clause has
exactly three, counted with repetition: `x ∨ x ∨ x` is a clause of three
literals. The stricter textbook versions, with three different literals or
three different variables in every clause, are not proved and do not follow
from it.

What is proved for which format ("proved" means that NP-completeness is
proved):

| Problem | Lenient format | Strict format | Numbers or indices written in |
| --- | --- | --- | --- |
| Circuit satisfiability | proved | not proved | unary |
| CNF-SAT, and 3-SAT with at most three literals per clause | proved | not proved | unary (`CnfSat`) and binary (`CnfSatBin`) |
| 3-SAT with exactly three literals per clause, repetitions counted | proved | not proved | unary |
| Independent Set, Vertex Cover, Clique, 3-Colourability, Dominating Set | proved | proved (`StrictGraphs`) | unary |
| Hitting Set, Set Cover | proved | not proved | unary |
| Directed Hamiltonian Cycle, Undirected Hamiltonian Cycle | proved | not proved | unary |
| Subset Sum, Partition | proved | proved (`SubsetSumStrict`, `Partition`) | binary, in one format |

Each binary result is about one particular format. Other binary formats, and
translations between formats, are not formalized.

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `StrictGraphs` | Independent Set, Vertex Cover, Clique, 3-Colourability and Dominating Set remain NP-complete when only canonical codes of clean instances (no loops, no edges outside the vertex range) count as members; recognising such codes is in P. | `inP_strictCode`, `independentSetStrict_npComplete` | Repeated edges and any `k` are still allowed; numbers remain unary. |
| `SubsetSumStrict` | Subset Sum with binary numbers remains NP-complete when only canonical codes (no leading zeros, at least the target, nothing after the last number) are members: a polynomial-time normaliser reduces the lenient language to the strict one, and recognising canonical codes is in P. | `subsetSumStrict_npComplete`, `subsetSum_reducible_subsetSumStrict` | Still the one binary format of `SubsetSum` (little-endian, target first, three-token code); other binary formats and translations between formats are not formalized. |
| `CnfSatBin` | Satisfiability of CNF formulas, and of formulas with at most three literals per clause, remains NP-complete when variable indices are written in binary. | `cnfSatBin_npComplete`, `threeSatBin_npComplete` | One particular binary format (little-endian rows, leading zeros allowed, every bitstring decodes to a formula); the hardness reduction only renames the variable `x` to `2^x - 1`, whose numeral is `x` one bits (one digit for every unary mark, so nothing is compressed); other binary formats are not formalized. |
| `ExactThreeSat` | Satisfiability of CNF formulas with exactly three literals in every clause is NP-complete, by a padding reduction from 3-SAT with at most three literals per clause that is computed by one finite-state transducer. | `exactThreeSat_npComplete`, `threeSat_reducible_exactThreeSat` | A clause is a list, so repeated literals are allowed and counted, and the reduction's output uses them (clauses such as `¬z ∨ ¬z ∨ ¬z` and `l ∨ z ∨ z`); the variants with three pairwise different literals or three different variables per clause are not formalized; unary variable indices and the total decoder of `CnfSat`. |

The strict format of Partition is in the `Partition` row of group 3.

### 5. How the classes sit inside each other, and circuits

These results are about whole classes of problems, not about single problems.

#### Time and space

EXP is the class of languages decidable in time `2^(polynomial)`. PSPACE is
the class decidable with polynomially much memory.

The chain P ⊆ NP ⊆ PSPACE ⊆ EXP says that each class contains the one before
it. P ≠ EXP says that the two ends differ: some problem can be solved in
exponential time and not in polynomial time. So at least one of the three
inclusions is strict. The proofs do not say which, and P versus NP is the
question whether the first one is.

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

#### coNP and the polynomial hierarchy

NP is about problems whose *yes*-answers have short proofs that can be
checked quickly. *coNP* is the mirror image: problems whose *no*-answers have
such proofs. Formally, a language is in coNP if its complement is in NP.
"This formula is unsatisfiable" is the standard example, and it is proved to
be coNP-complete, that is, hardest in coNP.

The *polynomial hierarchy* is a tower of classes built on these. Level 0 is
P and level 1 is NP. Each further level allows one more alternation of "there
is a short string such that" and "for all short strings".

What is proved: if P = NP, then NP = coNP, and every level of the tower is
contained in P (the hierarchy "collapses"). NP = coNP holds exactly when
unsatisfiability is in NP, and exactly when the whole hierarchy is contained
in NP.

These are implications and equivalences between open statements, and they
decide nothing. No collapse is proved and no separation is proved; whether
the levels are all different is open. Between P = NP and NP = coNP only the
direction from the first to the second is proved; the converse is not known.

The row for `HardnessUnderPEqNP` is about NP-hardness itself. A language in P
reduces to every language that has a member and a non-member; this needs no
hypothesis. So if P = NP every such language is NP-hard, and "NP-hard" then
says no more than "neither empty nor full". This decides nothing either.

The hierarchy is defined here by bounded quantifiers. The other textbook
definition, by machines that may put questions to the level below at no cost
(oracle machines), is not formalized. That the two definitions agree is a
theorem of the literature, not of this repository.

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `HardnessUnderPEqNP` | Every language in P reduces to every language that is neither empty nor full. So if P = NP, a language is NP-hard exactly when it is neither empty nor full; and, with nothing assumed about P versus NP, a language in P that is neither empty nor full is NP-hard exactly when P = NP. | `polyTimeReducible_of_inP`, `npHard_iff_nontrivial_of_pEqNP`, `pEqNP_iff_npHard_of_inP` | Implications from the hypothesis P = NP and equivalent forms of the question: nothing is decided, and no language is proved NP-hard. "NP-hard" does not require membership in NP, so if P = NP even undecidable languages are NP-hard. Many-one reductions only. |
| `CoNP` | coNP-hardness and coNP-completeness; unsatisfiability is coNP-complete; if P = NP then NP = coNP; NP = coNP exactly when unsatisfiability is in NP. | `pNeNP_of_not_npEqCoNP`, `npEqCoNP_iff_inNP_compl_cnfSat` | Between P = NP and NP = coNP only the implication from the first to the second is proved (the converse is open); nothing is decided. |
| `PolyHierarchy` | The polynomial hierarchy, defined level by level with bounded quantifiers: level 1 is NP, every level `k` is closed under reductions and is the class given by `k` alternating polynomially bounded quantifiers over a language of P, and if P = NP then every level is contained in P. | `sigmaP_subset_inP_of_pEqNP`, `pEqNP_iff_inPH_subset_inP`, `sigmaP_iff_alt` | No collapse or separation is proved, only implications from hypotheses such as P = NP, and whether the hierarchy is proper stays open; one particular pair code for pairs and tuples; oracle machines and the inclusion in PSPACE are not formalized. |

#### Circuits

A Boolean circuit is a network of AND, OR and NOT gates. A De Morgan formula
is an expression built with binary AND and OR from variables and negated
variables; its size is its number of leaves. P/poly is the class of languages
that have, for each input length `n`, a circuit of size polynomial in `n`.

Why circuits: every language in P has circuits of polynomial size. So a
problem in NP without circuits of polynomial size would give P ≠ NP. The
repository proves this link. It proves no such bound: there is no circuit
lower bound here for any problem in NP. The two lower bounds that are proved
are classical and far from that goal. Shannon's shows that functions needing
large circuits exist, without naming one. Khrapchenko's is for formulas, a
weaker model than circuits, and is only quadratic.

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `Counting`, `Circuits`, `CircuitsComplete` | For every `n ≥ 1` some function of `n` bits has no circuit with `2^n / (4n)` or fewer gates (Shannon, 1949). | `exists_function_requiring_size`, `exists_function_with_large_min_size` | A counting argument: it exhibits no such function and says nothing about NP. `CircuitsComplete` proves that every function has a circuit of some size, so the bound is not vacuous; no upper bound on that size is proved. |
| `PPoly`, `PPolySanity` | Every language in P has polynomial-size circuits, so a language in NP without them would give P ≠ NP. | `inPPoly_of_inP`, `pNeNP_of_not_inPPoly` | No circuit lower bound for any language in NP is proved. |
| `Khrapchenko`, `LowerBoundSanity` | Every De Morgan formula for the parity of `n` bits has at least `n²` leaves (Khrapchenko, 1971). | `parity_formula_size` | About formulas, not circuits; the method cannot exceed a quadratic bound. |

### 6. Bridges to other projects, and the Left to Solve contributions

Two other projects have published Lean statements of P versus NP: Google
DeepMind's `formal-conjectures` and the public site Left to Solve.

A bridge theorem says that such a statement and the `PNeNP` of this
repository are equivalent. The bridges here are proved for local copies of
the other projects' definitions; the table gives the caveat.

| File | What is proved | Main theorem | Caveat |
| --- | --- | --- | --- |
| `FormalConjecturesBridge` | A local copy of the `formal-conjectures` statement of P ≠ NP is equivalent to `PNeNP`. | `fc_P_ne_NP_iff` | About the local copy, compiled with this repository's versions of Lean and Mathlib; transfer to the upstream declarations is not machine-checked. |
| `LeftToSolve`, `LeftToSolveR1` | The same for the Left to Solve statement, and two steps of reductions posted there. | `lts_main_iff`, `LTS.R3_H3`, `LTS.R1_H2_R1_H2` | The same caveat for the equivalence. The two steps were later checked and merged upstream (below). |

On Left to Solve, contributors post *reductions*: lists of intermediate steps
that would together imply a problem's statement. Five proofs of such steps
from this project were merged into the upstream repository, four on
2026-12-24 (pull requests 354800, 354941, 355832 and 355836) and one on
2026-12-25 (pull request 367815), after passing upstream's own automatic
check. The third and fourth exist only as files for the upstream toolchain,
in [`research/upstream/`](../research/upstream/), and the fifth only in the
upstream repository; they are not part of this repository's Lean project and
are not covered by its replay script.

These five steps are **machine-construction facts**. They say that certain
machines built from given ones (compositions, paddings, a parse-and-compare
verifier) run within stated time bounds. They are not progress on the
problem. Where the progress report looks at the rest of a reduction, the
difficulty lies elsewhere: the reduction containing `R1.H2.R1.H2` also needs
a hypothesis that, given the other steps, implies P ≠ NP, and the one step
of the reduction containing `R3.H3` that is still unproved, `R3.H1`, is the
statement NEXP ⊄ EXP, a well-known open problem. Its Lean statement was read
closely on 2026-12-30
([report](../research/reports/2026-12-30-step-r3-h1-statement-reading.md)):
it says exactly that, and no degenerate case settles it. On that site a step
earns points only if its whole reduction is completed, and for a reduction
to P ≠ NP that is not to be expected.

One further contribution is a *review report*
([issue 355745](https://github.com/lefttosolve2/open-math-agents/issues/355745)):
a Lean disproof, compiled with the upstream toolchain and kept in
`research/upstream/`, of step `R7.H3` of another contributor's reduction. The step
asserted that a table-lookup function has no polynomial-size circuits; it has
circuits of linear size. Another contributor had reported the same defect
earlier, so the issue was closed as a duplicate of that report, which was
still open on 2026-12-30. A proof of one further item of the site's
catalogue, `mse-122690`, was prepared and not submitted, because upstream has
that statement under review. Details are in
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

5. **One NP-completeness theorem, through its header comment.** The more
   recent files begin with a long comment in plain prose: what is proved, the
   conventions a reader must know, and what is not proved.
   [`ExactThreeSat.lean`](../formalization/PvsNpCertificates/ExactThreeSat.lean)
   (about 790 lines) is a short one. Its language and its main theorem are

   ```lean
   def ExactThreeSat : Language Bool :=
     {w | (∀ c ∈ CnfS.decodeCnf w, c.length = 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}

   theorem exactThreeSat_npComplete : NPComplete ExactThreeSat
   ```

   In words: the language is the set of bitstrings `w` such that, in the
   formula that `w` decodes to, every clause has exactly three literals and
   some assignment satisfies the formula; and this language is NP-complete.
   The decoder `CnfS.decodeCnf` is part of the statement: it fixes how a
   bitstring is read as a formula, and the header says what it does with
   badly written strings.

After that, [the progress report](PROGRESS.md) lists every result with its
exact statement.

### Running the checks yourself

The project fixes one version of Lean and of Mathlib. From the top directory
of the repository:

```bash
./formalization/bootstrap.sh
./formalization/lakew build
./formalization/lakew env lean PvsNpCertificates/Statement.lean
python3 scripts/verify_lean_certificates.py
```

- The first command is needed once. It installs the fixed versions and can
  need several gigabytes of storage. It has not been tried on a fresh copy
  of the repository.
- The second compiles all files. A file with a wrong proof fails here.
- The third recompiles one file and prints its axiom lines. For this file
  there is one:
  `'PvsNpCertificates.pNeNP_iff_not_pEqNP' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- The fourth is the replay tool. A successful full run ends with a line of
  the form
  `PASS: … declarations rebuilt and audited with pinned dependencies`.
  With `--no-build` it reuses an existing build; with `--only` and a file
  name it runs Lean for that file alone.

[The verification guide](LEAN_VERIFICATION.md) has the details.

## What is not established

**About the question.**

- Neither `PEqNP` nor `PNeNP` is proved, and nothing here makes either more
  likely.
- No language in NP is shown to lie outside P, and no NP-complete problem is
  shown to lie in P.
- The theorems "if P = NP then NP = coNP", "if P = NP then every level of
  the hierarchy is contained in P", "P = NP exactly when this problem is
  in P" and "P = NP exactly when this easy problem is NP-hard" are
  implications and equivalences between open statements. The two
  "or" theorems of group 5 hold whichever way the question is resolved.

**About lower bounds and separations.**

- No circuit lower bound for any language in NP, and none for any explicit
  function. The one lower bound for an explicit function is Khrapchenko's,
  for formulas, and its method cannot give more than a quadratic bound.
- No general time-hierarchy theorem, only the single separation P ≠ EXP.
- No collapse and no separation in the polynomial hierarchy; no proof that
  the hierarchy lies in PSPACE; no complete problems for its levels above
  the first.
- No oracle machines. So the definition of the hierarchy by oracle machines
  is not formalized, and neither are the known obstacles to settling P
  versus NP that [the research direction](RESEARCH_DIRECTION.md) describes.
- That PSPACE as defined here equals polynomial space on single-tape
  machines.

**About encodings and variants.**

- Binary notation is formalized only for the numbers of Subset Sum and
  Partition and for the variable indices of SAT and 3-SAT, in one format
  each. Other binary formats, and translations between formats, are not.
  Circuit satisfiability and the graph and set problems are in unary only.
- For SAT with binary indices: hardness when the variables are numbered
  consecutively; a translation that writes the index `x` as the binary
  numeral of `x`; a strict format; the exactly-three variant.
- Strict formats for circuit satisfiability, for the satisfiability
  languages, for Hitting Set, for Set Cover and for the two Hamiltonian
  cycle problems.
- Hamiltonian path and the travelling salesman problem. Only the two cycle
  problems, for directed and for undirected graphs, are proved.
- 3-SAT with three pairwise different literals, or with three different
  variables, in every clause.
- The textbook translation from Subset Sum to Partition as an explicit map.
  That each of the two reduces to the other is proved, but only as a
  consequence of NP-completeness. Also not formalized: that the two problems
  are easy when the numbers are in unary.
- Set Cover with the universe given as the union of the sets, and hardness
  of Set Cover for instances whose sets lie inside the universe.

**About the checking.**

- No person has read the proofs, and the audits are reviews by AI agents.
- The Python computation has had no independent review.
- The bridge theorems are about local copies of the other projects'
  definitions.
- The setup script has not been tried on a fresh copy of the repository.

### Open obligations

No research route has been selected: the maintainer has not chosen a line of
attack on the question, and [the research direction](RESEARCH_DIRECTION.md)
lists candidates, not a plan. The obligations below are gaps in the formal
record. Closing them would make the record more complete. It would not be
progress on P versus NP.

- An independent review of the Python computation.
- The general time-hierarchy theorem.
- For the satisfiability languages: a strict format; a translation from the
  unary to the binary format that writes the index `x` as the numeral of
  `x`; 3-SAT without repeated literals in a clause.
- An explicit translation from Subset Sum to Partition. It needs a machine
  that adds binary numbers, which the repository does not have.
- Other binary formats for Subset Sum and Partition, and binary encodings of
  circuits and of the graph and set problems.
- The definition of the polynomial hierarchy by oracle machines, and its
  equivalence with the definition used here.
- Upstream: the defect of step `R7.H3` awaits confirmation there (the earlier
  report by another contributor is still open), and the prepared proof of
  `mse-122690` is held back while upstream reviews that statement.
- A trial of the setup script on a fresh copy of the repository.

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
- **Encodings are sometimes non-standard.** Most NP-completeness results use
  formats in which every bitstring is an instance, and unary indices and
  numbers. Strict formats and binary notation are treated only for the
  problems listed in group 4 of the map.
- **Nothing has been accepted into any library.** The only outside acceptance
  is the four Left to Solve steps, merged after that project's automatic
  check.
- **Nothing here bears on whether P = NP.** Every result is prior art. Stating
  a question formally and proving textbook facts around it is not progress on
  the question.
