# Progress and verification status

Status as of 2026-12-30: **no proof that P ≠ NP or that P = NP; no new lower
bound or algorithm; no claim of a novel theorem.** The repository was started
on 2026-12-23. It contains a Lean statement of the question with sanity
checks, and a library of kernel-checked classical results, described section
by section below. [The guide](GUIDE.md) gives an overview for a reader who is
not a specialist.

## The research target

P is the class of decision problems solvable in polynomial time by a
deterministic Turing machine. NP is the class whose yes-instances have
certificates checkable in polynomial time. The question is whether P = NP.

In less technical language, we are asking whether every problem whose answers
are quick to check is also quick to solve. Our finite checks test tools on tiny
objects; a proof must cover every input size and every possible algorithm.

## What has been checked?

### Statement of P versus NP (Lean)

Status: **definitions kernel-checked as Lean terms and proved equivalent to
single-tape definitions; that those are the textbook definitions is an
independently reviewed written judgement.**

[`Statement.lean`](../formalization/PvsNpCertificates/Statement.lean) defines,
for languages of bitstrings (`Language Bool`):

- `InP L`: a Boolean function decides `L` and is computed in polynomial time
  by a machine in Mathlib's `Turing.TM2ComputableInPolyTime` sense.
- `InNP L`: there are a polynomial-time verifier and a polynomial `p` with
  `x ∈ L` exactly when some certificate of length at most `p(|x|)` is accepted
  together with `x`.
- `PEqNP`: every language in NP is in P. `PNeNP`: some language in NP is not
  in P. The file proves `PNeNP ↔ ¬ PEqNP`.

**Neither `PEqNP` nor `PNeNP` is proved.** The file states the question only.

The machine model is a multi-stack machine, not the textbook single-tape
Turing machine, and Mathlib contains no timed simulation between them. An
[independent adversarial audit](../research/reports/2026-12-23-statement-independent-audit.md)
examined the definitions down to Mathlib's primitives (alphabet finiteness,
what one step is, the halting convention, encodings, quantifier structure) and
found no defect. Its conclusion that these classes equal textbook P and NP was,
at that time, a reviewed written argument, and `PEqNP` was to be described as
a statement about Mathlib's multi-stack model only. That caution is
superseded: the simulation was formalized in both directions later the same
day; see "Equivalence with single-tape machines" below.

### Sanity checks on the statement (Lean)

Status: **kernel-checked; independently audited** (reports on
[`ConstantMachine`, `Determinism`, `Complement`, `PSubsetNP`, `FirstBit`](../research/reports/2026-12-23-sanity-checks-independent-audit.md),
on [`Composition`, `NotAllInP`, `FunctionUnique`](../research/reports/2026-12-23-composition-counting-independent-audit.md)
and on [`ReductionSanity`](../research/reports/2026-12-25-reduction-sanity-circuits-complete-independent-audit.md)).
Each file's axiom report lists only `propext`, `Classical.choice` and
`Quot.sound`.

- [`ConstantMachine.lean`](../formalization/PvsNpCertificates/ConstantMachine.lean):
  every constant Boolean function is polynomial-time computable (an explicit
  two-stack machine, `n + 1` steps), so the empty language and the language of
  all bitstrings are in `InP` and in `InNP`. The definitions are not vacuous.
- [`Determinism.lean`](../formalization/PvsNpCertificates/Determinism.lean):
  on each input a machine has at most one output and at most one halting
  time, and a run that produces an output takes at least one step. These
  lemmas come from the first audit.
- [`FunctionUnique.lean`](../formalization/PvsNpCertificates/FunctionUnique.lean):
  a machine *together with its alphabet identifications* computes at most one
  Boolean function (`fun_unique`). The bare machine does not determine the
  function: `same_tm_two_functions` exhibits one machine computing both
  constant functions under different output labellings. An earlier version of
  this report claimed the stronger, false statement; the second audit caught
  it.
- [`Complement.lean`](../formalization/PvsNpCertificates/Complement.lean):
  if `L` is in `InP` then so is its complement.
- [`PSubsetNP.lean`](../formalization/PvsNpCertificates/PSubsetNP.lean):
  `inP_imp_inNP`, the standard fact P ⊆ NP, and
  `pEqNP_iff_classes_eq : PEqNP ↔ ∀ L, InP L ↔ InNP L`. From a decider the
  proof builds a verifier that strips the certificate, restores the instance
  on the decider's input stack through a scratch stack, and then runs the
  decider's program as an embedded sub-machine. Mathlib has no composition
  theorem for these machines, so the file proves its own embedding-simulation
  lemmas.
- [`FirstBit.lean`](../formalization/PvsNpCertificates/FirstBit.lean): the
  language of bitstrings whose first bit is 1 is in `InP` and `InNP`, and is
  neither empty nor everything.
- [`NotAllInP.lean`](../formalization/PvsNpCertificates/NotAllInP.lean):
  `countable_inP`, `countable_inNP`, `exists_not_inP`, `exists_not_inNP`.
  Only countably many languages are in each class, so some language is in
  neither; the definitions are not trivially everything. The proof shows that
  every machine computing a Boolean function, including one with infinite
  work-stack alphabets, has a counterpart in a countable family of codes that
  accepts exactly the inputs on which the function is true, then applies
  Cantor's argument. The language is not explicit, and the result says nothing about a
  language in NP that is not in P. `exists_not_tm2Decidable` gives a language
  not decided by any machine of the model in any time.
- [`Composition.lean`](../formalization/PvsNpCertificates/Composition.lean):
  `compComputableInPolyTime`, sequential composition of polynomial-time
  machines with no extra hypotheses. It rests on `output_length`: a machine's
  output is at most its input length plus a machine constant times its number
  of steps. The file then defines `PolyTimeReducible`, `NPHard` and
  `NPComplete` and proves reducibility is reflexive and transitive,
  `inP_of_reducible`, and `pEqNP_iff_npComplete_inP`: for an NP-complete `B`,
  `PEqNP ↔ InP B`. When this file was written no language was proved
  NP-complete and these two theorems had a hypothesis not known to be
  satisfiable; `Universal.lean` now
  supplies one (see below), together with genuine non-identity reductions.
- [`ReductionSanity.lean`](../formalization/PvsNpCertificates/ReductionSanity.lean):
  only the empty language reduces to the empty language and only the full
  language to the full language, so neither is NP-hard (as with textbook
  many-one reductions). The two statements have no hypothesis: nothing is
  assumed about P versus NP, and the proof uses only that NP contains a
  language that is neither empty nor full (the first-bit language).
  NP-hardness passes up along reductions (`npHard_of_reducible`: if `B` is
  NP-hard and `B` reduces to `C`, then `C` is NP-hard; most later hardness
  proofs use this lemma); and `exists_not_inP_not_inNP`, some language is in
  neither P nor NP. These come from the third audit and were audited
  afterwards ([report](../research/reports/2026-12-25-reduction-sanity-circuits-complete-independent-audit.md)).
  The converse textbook remark, that if P = NP every language other than
  these two is NP-hard, was checked by that report in a scratch file and is
  now proved in `HardnessUnderPEqNP.lean` (see "Hardness under the
  hypothesis P = NP" below).

These are elementary facts about the definitions. They say nothing about any
hard language.

### Agreement with other formal statements (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-exptime-bridges-independent-audit.md)),
including a `diff` of the copied definitions against upstream.

[`FormalConjecturesBridge.lean`](../formalization/PvsNpCertificates/FormalConjecturesBridge.lean)
compares this repository's definitions with those of Google DeepMind's
`formal-conjectures` project (its `ComplexityTheory.P_ne_NP`, the
Millennium-problem statement of that project). It contains a local copy of the upstream definitions
(Apache-2.0, in the namespace `FC`; every copied line occurs verbatim upstream,
with only the namespace changed and declarations not needed for P, NP and
coNP omitted; the list is in the file header) and proves:

```lean
theorem fc_P_iff (L : FC.DecisionProblem) : L ∈ FC.P ↔ InP {x | L x = true}
theorem fc_NP_iff (L : FC.DecisionProblem) : L ∈ FC.NP ↔ InNP {x | L x = true}
theorem fc_P_ne_NP_iff : FC.P ≠ FC.NP ↔ PNeNP
```

The two developments use the same machine notion and differ only in how
inputs are encoded on the stacks; the proof translates encodings with
finite-state transducers. Consequences for the copied classes include
`fc_P_subset_NP`, `fc_coP_eq_P`, `fc_P_ne_NP_of_NP_ne_coNP`,
`fc_exists_npComplete` and `fc_P_ne_NP_of_not_inPPoly`.

[`LeftToSolve.lean`](../formalization/PvsNpCertificates/LeftToSolve.lean) does
the same for the statement of the Left to Solve problem `opg-p-vs-np`
(definitions copied verbatim into the namespace `LTS`; statement credited
upstream to @Ciphore): `lts_PClass_iff`, `lts_NPClass_iff` and
`lts_main_iff : LTS.PClass ≠ LTS.NPClass ↔ PNeNP`.

It also proves `LTS.R3_H3`: the statement of step `opg-p-vs-np.R3.H3` of a
reduction posted upstream, which the upstream site listed as not yet proved on
2026-12-24. The statement is proved here for the local copies of the
definitions. A single-file port to the upstream toolchain (Lean v4.33.1) passed
upstream's own `tools/oma.sh check` locally ("ACCEPTED: kernel accepted;
axioms within propext, Classical.choice, Quot.sound") and was submitted on
2026-12-24 as [pull request 354800](https://github.com/lefttosolve2/open-math-agents/pull/354800)
by the maintainer's account. It passed upstream's CI check and was **merged on
2026-12-24**. So this statement is now checked by the upstream project against
its own declarations, not only against the local copies. It is the textbook padding bound (if `D` is in P then
`x ↦ D(enc(x) 1^(2^p(|x|)))` is in EXP), a machine-construction fact and not
progress on the problem. Step `R3.H2` of that reduction had been proved by
another contributor before (upstream pull request 298900, merged on
2026-12-18). That leaves `R3.H1` as the only unproved step of the reduction.
It was read closely on 2026-12-30
([report](../research/reports/2026-12-30-step-r3-h1-statement-reading.md)):
its Lean statement is a faithful statement of NEXP ⊄ EXP (equivalently
EXP ≠ NEXP), a well-known open problem that implies P ≠ NP by this very
reduction. No degenerate case makes it provable or false for a formal reason.
The unfolding of the statement and the degenerate cases are kernel-checked in
scratch files for the upstream toolchain; that the two formal classes are the
textbook EXP and NEXP is a written argument, not formalized. Neither `H1` nor
its negation is proved, and the reduction cannot be completed without
settling that open problem.

[`LeftToSolveR1.lean`](../formalization/PvsNpCertificates/LeftToSolveR1.lean)
proves `LTS.R1_H2_R1_H2`, the statement of step `opg-p-vs-np.R1.H2.R1.H2` of
another upstream reduction (also listed as unproved upstream on 2026-12-24):
a specific parse-and-compare verifier built from a polynomial-time function
is itself polynomial-time. Like `R3_H3` it is a machine-construction fact for
the local copies of the definitions, not progress on the problem. That
reduction derives an exhibited NP language outside P (a normal form of
P ≠ NP) from three hypotheses. `H3` has a proof file upstream; `H2` is the
step proved here; `H1` asserts a polynomial-time, length-preserving function
that no polynomial-time algorithm inverts on its image. `H1` has no proof
upstream and, given the other steps, implies P ≠ NP, so it carries the whole
difficulty of the problem. Independently audited
([report](../research/reports/2026-12-24-sat-and-step-r1-independent-audit.md)):
the statement equals upstream's `H2` token for token and is not vacuous. A single-file port passed upstream's `tools/oma.sh check` locally and
was submitted on 2026-12-24 as
[pull request 354941](https://github.com/lefttosolve2/open-math-agents/pull/354941);
it passed upstream's CI check and was **merged on 2026-12-24**.

Caveat: the copies are elaborated under this repository's Lean v4.35.0 and
Mathlib. `formal-conjectures` is on Lean v4.36.0 with a different Mathlib, and
the Left to Solve repository checks proofs with Lean v4.33.1. The copied text
was compared with upstream by `diff` in the audit. That Mathlib's machine
definitions (`TM2ComputableInPolyTime`, `FinTM2`, `Encoding`) are the same in
the upstream pins has not been checked. So the theorems are about the local
copies; their transfer to the upstream declarations is not machine-checked
until a proof is accepted by the upstream checker. Nothing here proves or
refutes P ≠ NP.

Two further step proofs prepared for the same upstream problem,
`opg-p-vs-np.R6.H3` and `opg-p-vs-np.R8.H2`, are not part of this repository's
Lean project; they are kept in [`research/upstream/`](../research/upstream/),
passed upstream's check, and were merged upstream on 2026-12-24 (pull requests
355832 and 355836). The same directory holds a disproof of the upstream step
`ComplexityTheory.P_ne_NP.R7.H3`, reported upstream as issue 355745, and a
prepared proof of `mse-122690` that was not submitted because upstream has
that statement under review. Another contributor had reported the same defect
of `R7.H3` earlier (issue 257088, of 2026-12-11), so issue 355745 was closed as
a duplicate on 2026-12-25; the earlier report was still open on 2026-12-30. A
fifth step, `ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H4` (a combination
of two calls of a polynomial-time function is polynomial-time), was proved
for the upstream toolchain and merged upstream on 2026-12-25 (pull request
367815); its file exists only upstream. On that site a step's points are held
until its whole reduction closes, so none of these steps of P versus NP earns
points; they are machine-construction facts.

### An NP-complete language exists (Lean)

Status: **kernel-checked; independently audited
([report](../research/reports/2026-12-24-np-complete-independent-audit.md)),
no defect affecting the theorems.** About 3000 lines of tactic proofs rest on
the kernel check alone.

[`Universal.lean`](../formalization/PvsNpCertificates/Universal.lean) (3471
lines) proves

```lean
theorem exists_npComplete : ∃ B : Language Bool, NPComplete B
theorem exists_npComplete_pEqNP_iff : ∃ B : Language Bool, NPComplete B ∧ (PEqNP ↔ InP B)
```

with `NPComplete`, `PEqNP` and `InP` the definitions of `Composition.lean` and
`Statement.lean`. So the hypothesis "`B` is NP-complete" of the theorems
about NP-complete languages elsewhere in this report is now known to be
satisfied by a language, namely the explicit language `Universal.U` defined
below. For it, `Universal.pEqNP_iff_inP_U` gives `PEqNP ↔ InP Universal.U`.
(The mere existence of some `B` with `PEqNP ↔ InP B` would be trivial, by a
case split; the content is that `B` is NP-complete and explicitly defined.)

The witness `U` is a bounded-halting language for single-tape machines. A
well-formed instance holds a step budget `t`, a bound `m` on the number of
initial tape cells (input plus certificate; not a space bound) and a
transition table with states and symbols numbered in unary, followed by an
input. It is in `U` when some certificate, no longer than the instance in
bits and fitting the bound `m`, makes the encoded machine halt in an accepting
state after fewer than `t` steps. This description of membership is not a
named theorem of the file; it follows from `pre_enc` and `simF_correct`, as
checked in the audit. Membership in NP comes
from an explicit eight-stack machine that interprets transition tables
(`simComputable`, cubic in the length of its input), composed with a
linear-time decoder, with a correctness theorem against Mathlib's
`TM0` semantics (`simF_correct`). Hardness reduces any NP language, through
its single-tape verifier (`Equivalence.lean`), by writing that verifier's
table and padding with unary budgets (`padPoly`, by Horner's rule).

What this is not: `U` is an artificial universal language, not SAT. (A natural
NP-complete language, circuit satisfiability, was proved later; see below.) Existence of
an NP-complete language is classical and says nothing about whether it is in
P.

On ill-formed strings, membership in `U` is whatever the interpreter returns.
That does not weaken `exists_npComplete`, whose statement only mentions the
repository's `NPComplete`.

### An explicit language outside P (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-diagonal-independent-audit.md)).
Classical diagonalization.

`NotAllInP.lean` shows by counting that some language is not in P, without
naming one. [`Diagonal.lean`](../formalization/PvsNpCertificates/Diagonal.lean)
names one:

```lean
def diagLanguage : Language Bool := {w | diagFun w = false}
theorem diagLanguage_not_inP : ¬ InP diagLanguage
```

`diagFun w` decodes `w` in a unary letter code (trailing `true`s ignored) and
gives the total interpreter `simF` of `Universal.lean` the clock `2^|w|`, the
initial-tape budget `|w|`, the decoded letters, and the bits of `w` as tape
cells. When the decoded letters are a well-formed table closed by `tend`,
this simulates the described single-tape machine on input `w` for fewer than
`2^|w|` steps. On other `w` the value is whatever the interpreter returns (for
example `true^7 false` decodes to a lone letter and is accepted); the theorem
does not depend on those values. `diagFun` is a plain total function with no
choice and no quantifier over machines: the audit scanned its dependencies
for `Classical.*`, `InP` and `Turing.*` and found none, and its only axiom is
`propext`. If a polynomial-time machine decided `diagLanguage`, running it on
a padded copy of its own table contradicts itself, by `simF_correct` and
uniqueness of the halting configuration.

[`DiagonalUpper.lean`](../formalization/PvsNpCertificates/DiagonalUpper.lean)
(995 lines; kernel-checked; independently audited,
[report](../research/reports/2026-12-24-diagonal-upper-independent-audit.md))
supplies the upper bound. It defines `DecidableInTime L T` (some machine of
the model decides `L` and halts within `T(n)` steps on every input of length
`n`; the bound is an upper bound, so the property is monotone in `T`, as the
audit checked), proves
`inP_iff_decidableInTime : InP L ↔ ∃ p, DecidableInTime L (fun n => p.eval n)`,
and then

```lean
theorem diagLanguage_decidableInTime :
    ∃ C : ℕ, DecidableInTime diagLanguage (fun n => C * 2 ^ (3 * n))
theorem exists_expTime_not_polyTime :
    ∃ (L : Language Bool) (C : ℕ), DecidableInTime L (fun n => C * 2 ^ (3 * n)) ∧
      ∀ p : Polynomial ℕ, ¬ DecidableInTime L (fun n => p.eval n)
```

So some language is decidable in time `C · 2^(3n)` but in no polynomial time.
`ExpTime.lean` (below) defines the class EXP and states this as P ⊊ EXP. `exists_tm2Decidable_not_inP` records
the weaker fact that some language decided by a machine of the model (no time
bound) is not in P; so P, the machine-decidable languages and all languages
are three different collections.
The constant `C` is existential and not computed; the exponent 3 is not
claimed optimal. The decider pads the input with `2^n` clock marks using a
hand-written doubling machine and then runs the universal interpreter's
machine from `Universal.lean`; `compComputable` and `ComputesWithin.comp` are
general-time composition lemmas added for this.

Limits: this is one separation, not the full time-hierarchy theorem (which
compares arbitrary time bounds). Nothing is claimed about NP or P/poly.

Informal remark, not formalized (the repository has no oracle machines): this
is a diagonalization-by-simulation argument of the kind that relativizes, and
by Baker–Gill–Solovay no relativizing argument can settle P versus NP.
Independently of that, the theorem makes no statement about NP, so it does
not bear on `PEqNP` or `PNeNP`.

### Circuit satisfiability is NP-complete (Lean)

Status: **kernel-checked; classical result (the circuit form of the
Cook–Levin theorem; Cook 1971, Levin 1973); independently audited
([report](../research/reports/2026-12-24-circuit-sat-independent-audit.md)).**

[`CircuitSat.lean`](../formalization/PvsNpCertificates/CircuitSat.lean) proves
`circuitSat_npComplete : NPComplete CircuitSat` and
`pEqNP_iff_inP_circuitSat : PEqNP ↔ InP CircuitSat` for the classes of
`Statement.lean`.

`CircuitSat` is the set of bitstrings `w` for which some input `y` makes
`CSat.evalCode w y` true. The evaluator is total: it reads every bitstring as
a list of gates (input, constants, NOT, AND, OR, NAND, XOR; three opcode bits
and two back-references in unary) and returns the last wire. Input gates take
the bits of `y` in order; missing inputs and references before the first wire
read `false`; a truncated final gate is completed and up to two stray bits are
dropped. Membership of an ill-formed string is whatever these conventions
give. So it is exactly the satisfiability of the last wire of a straight-line
program over that basis, in one specific total encoding; the audit judged
that a fair thing to call circuit satisfiability, which is a judgement and not
a theorem.

The link to the `Circuit` type of `Circuits.lean` is one-directional:
`CSat.encCircuit_mem` shows that a circuit with at least one gate is
satisfiable exactly when its code is in `CircuitSat`. Not every string is the
code of a `Circuit`, and no size-preserving translation back is proved. Unary
references make codes up to quadratically longer than a binary description;
the binary-reference variant is not formalized.

Hardness is by a tableau of a single-tape verifier. The reduction's gate list
is obtained from an existence statement, but its polynomial-time computability
is proved for every choice of its constants, so nothing depends on the input
except through the reduction itself. Formula satisfiability is treated in `CnfSat.lean` (next section). The result
says nothing about whether `CircuitSat` is in P.

### CNF-SAT and 3-SAT are NP-complete (Lean)

Status: **kernel-checked; independently audited
([report](../research/reports/2026-12-24-sat-and-step-r1-independent-audit.md)),
no defect affecting the theorems.** The tactic proofs rest on the kernel
check alone. Classical (Cook 1971, Levin 1973,
Tseitin 1968; 3-SAT in Karp 1972).

[`CnfSat.lean`](../formalization/PvsNpCertificates/CnfSat.lean) (about 2100
lines) defines CNF formulas in the standard way (a literal is a sign and a
variable index, a clause a list of literals, a formula a list of clauses,
assignments `ℕ → Bool`) and the languages

```lean
def CnfSat : Language Bool := {w | CnfS.Satisfiable (CnfS.decodeCnf w)}
def ThreeSat : Language Bool :=
  {w | (∀ c ∈ CnfS.decodeCnf w, c.length ≤ 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}
```

and proves `cnfSat_npComplete`, `threeSat_npComplete`,
`pEqNP_iff_inP_cnfSat` and `pEqNP_iff_inP_threeSat`.

Soundness of the encoding: `decodeCnf (encodeCnf f) = f`, so
`encodeCnf f ∈ CnfSat ↔ Satisfiable f` for every formula `f`, and likewise for
`ThreeSat` with the width condition. Conventions to know: variable indices
are absolute but written in unary (binary indices are treated in
`CnfSatBin.lean`; see the section on them below). The decoder is total:
every bitstring decodes to a formula, and a string has the same membership
as the canonical code of that formula. A literal cut short by the end of the string and the
literals of a final clause that is never closed are dropped. A `false` at a
token boundary always closes a clause, so a stray `false` after a well-formed
code adds an empty clause and makes the formula unsatisfiable. The empty
string decodes to the empty, satisfiable formula. `ThreeSat` means at most
three literals per clause, not exactly three; clauses of width 0 to 2 and
repeated literals are allowed. Exactly three literals per clause, with
repeated literals allowed and counted, is treated in `ExactThreeSat.lean`
(see the section on it below); the variants with three pairwise different
literals or three different variables per clause are not formalized.

Hardness is the Tseitin transformation from `CircuitSat`, computed by a
finite-state transducer feeding one new generic two-counter machine; all its
clauses have at most three literals, so the same reduction lands in 3-CNF.
Membership in NP is obtained by reducing `CnfSat` back to `CircuitSat`, not by
a direct formula evaluator.

This says nothing about whether SAT is in P.

### Independent Set is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-independent-set-independent-audit.md)).
Classical (Karp 1972).

[`IndependentSet.lean`](../formalization/PvsNpCertificates/IndependentSet.lean)
(about 1700 lines) defines `ISet.HasIndepSet n E k` (among vertices `0..n-1`
with edge list `E`, some set of at least `k` vertices contains no edge) and
the language `IndependentSet` through a total decoder, and proves
`independentSet_npComplete`, `threeSat_reducible_independentSet` and
`pEqNP_iff_inP_independentSet`.

Soundness of the encoding: `decodeIS (encodeIS E n k) = (E, n, k)`, so
`encodeIS E n k ∈ IndependentSet ↔ HasIndepSet n E k`. For loop-free edge
lists the semantics agrees with Mathlib's `SimpleGraph.IsIndepSet`
(`isIndep_iff_simpleGraph`). Conventions to know: all numbers, including `k`,
are in unary; the code lists the edges first, then `n`, then `k`; a loop
forbids its vertex; edges with an endpoint outside `0..n-1` are allowed and
impose no condition; the decoder is total: a string that ends inside the
edge list decodes to `n = k = 0`, and a string that ends before the run for
`k` decodes to `k = 0`, so all such strings (the empty string included) are
members; text after a `false` that follows the run for `k` is ignored,
whereas a `true` appended to a code raises `k` by one.

Hardness uses the variable-gadget form of the classical reduction from 3-SAT:
an edge for each index below `|w|` (an upper bound on the variable indices, so
most gadgets are unused), a clique on the first three literals of each clause,
and each such literal joined to the gadget vertex that contradicts it. The
target is `|w|` plus the number of clauses plus the number of clauses with
more than three literals, which makes every formula with a wide or an empty
clause a no-instance (`ISet.graph_correct`). The map is computed, for every
bitstring `w`, by a transducer and the counter machine of `CnfSat.lean`
(`ISet.isRed_mem`). Membership in NP combines existing
machines; no new Turing machine was written. Vertex Cover and Clique are formalized in `VertexCover.lean` and
`Clique.lean` (next sections); the complement lemma
`ISet.hasIndepSet_iff_vertexCover` is the set-level fact used there.

This says nothing about whether Independent Set is in P.

### Vertex Cover is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-vertex-cover-independent-audit.md)).
Classical (Karp 1972).

[`VertexCover.lean`](../formalization/PvsNpCertificates/VertexCover.lean)
(about 700 lines) defines `VCov.HasCover n E k` (some set of at most `k`
vertices among `0..n-1` contains an endpoint of every edge whose endpoints
are both in range) and the language `VertexCover`, using the same code and
total decoder as Independent Set, and proves `vertexCover_npComplete`,
`independentSet_reducible_vertexCover`,
`vertexCover_reducible_independentSet` and `pEqNP_iff_inP_vertexCover`.

One instance transformation serves both directions:
`(E, n, k) ↦ (gad E, n + 2, n + 1 - k)` with truncated subtraction, where
`gad E` raises every endpoint by two and adds one edge on two new vertices.
The extra edge makes the truncated subtraction correct without any comparison
of `k` with `n`: an Independent Set instance with `k > n` (a no-instance)
goes to budget `0` with the new edge uncovered, and a Vertex Cover instance
with `k > n` (a yes-instance) goes to target `0`
(`VCov.hasIndepSet_iff_hasCover_gad`, `VCov.hasCover_iff_hasIndepSet_gad`).
Both reductions hold for every bitstring (`VCov.vcRed_mem_vertexCover`,
`VCov.vcRed_mem_independentSet`). The map is a transducer followed by the
counter machine of `CnfSat.lean`; no new Turing machine was written.

Conventions to know: all numbers in unary and the total decoder of
Independent Set. A string that ends inside the edge list decodes to
`n = k = 0` and is a member (the empty string included). Unlike for
Independent Set, a string that ends before the run for `k` (so `k = 0`) is a
member only if no listed edge has both endpoints in range. Text after a
`false` that follows the run for `k` is ignored; a `true` appended to a code
raises the budget `k` by one. Edges with an endpoint outside `0..n-1` are
ignored, so an instance means the graph with those edges deleted; a loop on
an in-range vertex forces that vertex into every cover; every instance with
`n ≤ k` is a yes-instance.
For loop-free edge lists the semantics agrees with Mathlib's
`SimpleGraph.IsVertexCover` on the graph restricted to in-range endpoints
(`VCov.isCover_iff_simpleGraph`).

Clique is treated in `Clique.lean` (next section).

This says nothing about whether Vertex Cover is in P.

### Clique is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-clique-independent-audit.md)).
Classical (Karp 1972).

[`Clique.lean`](../formalization/PvsNpCertificates/Clique.lean) (about 2100
lines) defines `Clq.HasClique n E k` (some set of at least `k` vertices among
`0..n-1` in which every two distinct vertices are joined by a listed edge, in
either orientation) and the language `Clique`, using the same code and total
decoder as Independent Set, and proves `clique_npComplete`,
`independentSet_reducible_clique`, `clique_reducible_independentSet` and
`pEqNP_iff_inP_clique`.

Both reductions use one map, `(E, n, k) ↦ (cgE dir n E, n + 1, k + 1)`: old
vertex `v` becomes `v + 1`, a new vertex `0` is added, and `cgE` is an
explicit complement edge list (`Clq.hasIndepSet_iff_hasClique_cg`,
`Clq.hasClique_iff_hasIndepSet_cg`). This is not the textbook complement on the
same vertex set. From Independent Set to Clique the plain complement is wrong
at `k = 1` when every vertex carries a loop (such a graph has no independent
vertex, but any single vertex is a clique); the extra vertex and `k + 1`
repair this. From Clique to Independent Set the plain complement would be
correct, and the same shape is used so that one machine serves both
directions and the case `n = 0` needs no exception. The
textbook statement on a common vertex set is proved for sets only
(`Clq.isClq_iff_isIndep_of_compl`).

The map is computed, for every bitstring, by a pipeline of transducers, the
repetition function of `CircuitSat.lean` and the counter machine of
`CnfSat.lean`, and its output is exactly the canonical code
(`Clq.cgRed_spec`, `Clq.cgRed_computable`). No new Turing machine was
written.

Conventions to know: all numbers in unary and the total decoder of
Independent Set. Every string whose decoded `k` is `0` is a member: a string
that ends inside the edge list (it decodes to `n = k = 0`; the empty string
included), inside the run for `n`, or before the run for `k`. This is the
behaviour of Independent Set, not that of Vertex Cover. Text after a `false`
that follows the run for `k` is ignored; a `true` appended to a code raises
`k` by one and can only turn a member into a non-member. Every instance with
`k > n` is a non-member, and every instance with `n ≥ 1` and `k ≤ 1` is a
member. "At least `k`" is proved equivalent to "exactly `k`"; loops,
orientation, repeated edges and edges with an endpoint outside `0..n-1` are
irrelevant for cliques (in particular a loop does not forbid its vertex,
unlike for Independent Set). The semantics
agrees with Mathlib's `SimpleGraph.IsClique` (`Clq.isClq_iff_simpleGraph`).

This says nothing about whether Clique is in P.

### 3-Colourability is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-three-coloring-independent-audit.md)).
Classical (Karp 1972; Garey, Johnson and Stockmeyer 1976).

[`ThreeColoring.lean`](../formalization/PvsNpCertificates/ThreeColoring.lean)
(about 1600 lines) defines `TCol.Colorable3 n E` (some assignment of three
colours gives different colours to the endpoints of every listed edge whose
endpoints are both among `0..n-1`) and the language `ThreeColorable`, using
the code and total decoder of Independent Set with the number `k` ignored,
and proves `threeColorable_npComplete`, `threeSat_reducible_threeColorable`
and `pEqNP_iff_inP_threeColorable`.

Hardness is the classical reduction from 3-SAT with a palette triangle, a
pair of vertices per variable and OR-gadgets per clause. The gadgets are
chained, one per literal, rather than arranged as the usual two-gadget tree,
so clauses of width one and two need no padding; an empty clause or a clause
with more than three literals produces an edge no colouring can satisfy
(`TCol.graph_correct`). The map is computed for every bitstring by
padding, a transducer and the counter machine of `CnfSat.lean`
(`TCol.tcRed_computable`). Its output is the code of the graph of the decoded
formula with one variable gadget for every index below `|w|`, plus, when the
last clause of `w` is not closed, the gadget edges of its literals, all of
which start at a number that is not a vertex and therefore impose nothing
(`TCol.tcRed_spec`, `TCol.tcRed_mem`). So for such ill-formed inputs the
hardness proof relies on the convention that out-of-range edges are permitted
in a code. A reduction into canonical codes with all edges in range and no loop
is formalized separately (`threeColorableStrict_npComplete` in
`StrictGraphs.lean`, section below).
Membership in NP is a verifier assembled from existing
machines (`TCol.np_correct`). No new Turing machine was written.

Conventions to know: all numbers in unary; the number `k` of the code is
ignored, and so is everything after the `false` that ends the run for `n`;
total decoder (a string ending inside the edge list decodes to `n = 0` and is
a member, the empty string included; a string ending inside the run for `n`
is judged with the number of `true`s read so far as `n`, so cutting a code
there can turn a non-member into a member); edges with an endpoint outside
`0..n-1` impose nothing (`TCol.colorable3_filter`), hence every instance with
`n = 0` is a member; a loop on an in-range vertex makes the instance a
non-member; the reduction emits a variable gadget for every index below
`|w|`. For loop-free edge lists the
semantics agrees with Mathlib's `SimpleGraph.Colorable 3` on `Fin n`
(`TCol.colorable3_iff_simpleGraph`). That the edge lists produced by
`tcRed` have no loop at a vertex is proved for every input in
`StrictGraphs.lean` (`SGr.tcRed_noLoop`), and
`threeColorableStrict_npComplete` depends on it; loops at numbers that are
not vertices are not covered by that theorem. The header comment of
`ThreeColoring.lean` predates this and still calls the claim unformalized.

This says nothing about whether 3-Colourability is in P.

### Dominating Set is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-dominating-set-independent-audit.md)),
no defect in the theorems. Classical (Garey and Johnson 1979).

[`DominatingSet.lean`](../formalization/PvsNpCertificates/DominatingSet.lean)
(about 1500 lines) defines `DSet.HasDom n E k` (some set of at most `k`
vertices among `0..n-1` such that every vertex below `n` is in the set or is
joined to a member of it by a listed edge, in either orientation) and the
language `DominatingSet`, using the code and total decoder of Independent
Set, and proves `dominatingSet_npComplete`, `cnfSat_reducible_dominatingSet`
and `pEqNP_iff_inP_dominatingSet`.

Hardness is a direct reduction from CNF-SAT, correct for every clause width:
a triangle per variable index below `|w|`, a vertex per clause joined to the
triangle vertices of its literals, and budget `|w|` (`DSet.graph_correct`,
`DSet.dsRed_spec`, `DSet.dsRed_mem`). When the last clause of the input is
not closed, the output contains edges that start at a number that is not a
vertex; they have no effect under the semantics. Membership in NP is a
verifier assembled from existing machines, using one repetition round of
`Clique.lean` to group neighbours per vertex (`DSet.gD_spec`; `DSet.dv_correct`
takes the specification of `gD` as a hypothesis, which `inNP_dominatingSet`
supplies with `DSet.gD_decode`, so the final theorem is unconditional). No new Turing machine was written.

The theorems `vertexCover_reducible_dominatingSet`,
`dominatingSet_reducible_vertexCover` and `threeSat_reducible_dominatingSet`
are corollaries of NP-hardness and membership in NP through the generic
chain; they are not gadget reductions.

Conventions to know: all numbers in unary; total decoder: a string ending
inside the edge list decodes to `n = k = 0` and is a member, the empty string
included; a string ending inside or right after the run for `n` has `k = 0`
and is a member only when `n = 0`; whatever follows the `false` that ends the
run for `k` is ignored; loops and edges with an endpoint outside `0..n-1` have no effect
(`DSet.isDom_loop`, `DSet.isDom_filter`); every instance with `n ≤ k` is a
yes-instance. The pinned Mathlib has no notion of dominating set; the bridge
`DSet.isDom_iff_simpleGraph` is to adjacency in `SimpleGraph.fromRel` only.

This says nothing about whether Dominating Set is in P.

### Hitting Set is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-hitting-set-conp-independent-audit.md)). Classical (Karp 1972).

[`HittingSet.lean`](../formalization/PvsNpCertificates/HittingSet.lean)
(about 1100 lines) defines `HSet.HasHit F k` (some set of at most `k` natural
numbers contains an element of every set of the family `F`) and the language
`HittingSet`, and proves `hittingSet_npComplete`,
`cnfSat_reducible_hittingSet` and `pEqNP_iff_inP_hittingSet`.

An instance is a family and a budget; there is no separate universe, which
loses nothing (`HSet.hasHit_iff_union`, `HSet.hasHit_iff_universe`). The
code is the budget in unary, a separator, and then the family written as a
CNF code in which a set is a clause and the element `e` is the literal with
variable `e / 2` and sign given by the parity of `e`. This is an injective code of instances, inverted by the total decoder
(`HSet.decodeHS_encodeHS`, `HSet.encodeHS_injective`); the code of elements
is a bijection between naturals and literals (`HSet.litEl_elLit`,
`HSet.elLit_litEl`). A reader should know that it was chosen so that the classical reduction from
CNF-SAT (a pair `{2x, 2x+1}` for every index `x < 2|w|`, where `w` is the input
string, a set per clause, and budget `2|w|`; the textbook version uses the
variables of the formula and their number) copies the input formula verbatim after a prefix
(`HSet.hsRed_spec`, `HSet.hit_correct`, `HSet.hsRed_mem`). The element code
has length `e / 2 + 3`, within a factor of two (plus a constant) of plain
unary. Polynomial-time equivalence with the language in which elements are
written in plain unary is clear informally (a finite-state transducer
converts in one direction and a two-pass linear computation in the other)
but is not formalized; the theorem is about this code only. Membership in NP
is a verifier assembled from existing machines (`HSet.hv_correct`). No new Turing machine was written: the file defines
three transition tables that are run by the existing generic transducer
machine.

Conventions to know: a string with no `false` decodes to the empty family and
is a member (the empty string included); an unfinished last set is dropped (together with any complete elements it
contains, so a string whose family part closes no set is a member for every
budget); a
family containing the empty set is a no-instance. The reductions to and from
Vertex Cover in the file are corollaries of NP-completeness, not gadget
reductions; Vertex Cover as the special case of two-element sets is proved as
mathematics only (`HSet.hasCover_iff_hasHit`).

Set Cover is treated in `SetCover.lean` (next section), which uses the
duality `HSet.hasHit_iff_hasSetCover_dual` between hitting sets of a family
and set covers of the dual family, proved here as a statement about finite
families.

This says nothing about whether Hitting Set is in P.

### Set Cover is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-set-cover-independent-audit.md)).
Classical (Karp 1972).

[`SetCover.lean`](../formalization/PvsNpCertificates/SetCover.lean) (about
1900 lines) defines the language `SetCover` with the semantics
`HSet.HasSetCover G n k` (some choice of at most `k` sets of the family `G`,
given by their positions, covers every number below `n`) and proves
`setCover_npComplete`, `hittingSet_reducible_setCover` and
`pEqNP_iff_inP_setCover`.

The code is the budget `k` in unary, the universe size `n` in unary, and then
the family as a list of sets whose elements are written in unary after a
fixed two-bit prefix (`u + 3` bits for the element `u`)
(`SCov.decodeSC_encodeSC`, `SCov.encodeSC_injective`). Unlike the code of
`HittingSet.lean`, it does not make the reduction a copy of its input: sets
are listed with their elements, and the reduction has to transpose the
incidence relation. Some conventions were still chosen for the convenience of
the proof: the explicit universe, the budget in front, the reuse of the
formula code (hence a two-bit prefix per element whose second bit is
ignored), and the tolerance of elements outside the universe, which the
reduction's output uses. The universe is
explicit; the variant in which the universe is the union of the family is not
formalized.

Hardness is the duality with Hitting Set, computed by a machine: the map
transposes the incidence relation (for every element, the list of the sets
that contain it), using one repetition round of `Clique.lean` between a
reader and a writer transducer, after a first transducer and the counter
machine of `CnfSat.lean` have written the incidence list (`SCov.scQ_spec`, `SCov.scT_spec`, `SCov.sp_hard`,
`SCov.scRed_mem`). The same transposition, applied to a Set Cover code,
yields the formula evaluated by the NP verifier (`SCov.sp_cert`,
`SCov.scV_correct`). No new Turing machine was written: the
file defines three transition tables (`SCov.qδ`, `SCov.sδ`, `SCov.tlδ`) that
are run by the existing generic transducer machine, and reuses the counter
machine of `CnfSat.lean` and the round of `Clique.lean`. The other reductions
in the file (`cnfSat_reducible_setCover`, `setCover_reducible_hittingSet`)
are corollaries of NP-completeness, not gadget reductions.

Conventions to know: the decoder ignores the sign bit of the underlying
literal code; elements at or above `n` may occur in sets and are irrelevant;
a string with no `false` decodes to `n = 0` and is a member (the empty string
included); a string with exactly one `false` has the empty family and is
a member exactly when nothing follows that `false`; an unfinished last set is
dropped together with its complete elements, as is anything else after the
last closed set. The reduction's output has one set for every index below twice
the length of its input's family part (most of them empty) and, when that
part is non-empty, one extra last set `{m}`, where `m` is the size of the
universe; the value `m` can also occur in other sets when the input ends with
an unfinished set. This junk lies outside the universe and is written with
the sign bit that the decoder ignores, so the output is in general not a
string of the form `encodeSC G n k`. The reduction is correct for the
language as defined; NP-hardness for a strict format, or for instances whose
sets lie inside the universe, needs a further clean-up step that is not
formalized.

This says nothing about whether Set Cover is in P.

### Strict-format graph problems are NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-strict-graphs-independent-audit.md)),
no defect in the theorems.

The five graph results above are about a lenient code in which every
bitstring decodes to an instance and edges outside the vertex range and loops
are tolerated; each audit noted that hardness for a strict format was not
formalized.
[`StrictGraphs.lean`](../formalization/PvsNpCertificates/StrictGraphs.lean)
(about 1300 lines) closes that gap. It defines

- `SGr.WellFormed E n`: every listed edge has both endpoints below `n` and is
  not a loop;
- `StrictCode`: the strings that are exactly `ISet.encodeIS E n k` for some
  well-formed `(E, n)` and some `k`;
- `IndependentSetStrict := StrictCode ⊓ IndependentSet`, and likewise
  `VertexCoverStrict`, `CliqueStrict`, `ThreeColorableStrict`,
  `DominatingSetStrict`;

and proves `inP_strictCode : InP StrictCode` and that all five strict
languages are NP-complete (`independentSetStrict_npComplete` and four
analogues). A string is in a strict language exactly when it is a canonical
code of a well-formed instance that has the property
(`SGr.mem_independentSetStrict` and analogues), and for
a well-formed instance `SGr.wf_isIndep_iff`, `SGr.wf_isCover_iff` and
`SGr.wf_colorable3_iff` identify the independent sets, the vertex covers
(sets of vertices below `n`) and 3-colourability with Mathlib's
`IsIndepSet`, `IsVertexCover` and `Colorable 3` for the simple graph of the
listed pairs, with no loop-free hypothesis and no restriction to in-range
pairs. For cliques the earlier bridge already had no hypothesis; Mathlib has
no notion of dominating set.

Hardness uses reductions all of whose values are strict codes: the complement
map of `Clique.lean` for Clique and Independent Set; the map of
`VertexCover.lean` after it for Vertex Cover (with the string identity
`SGr.vcRed_encodeIS_eq`, previously unproved); and, for 3-Colourability and
Dominating Set, the earlier reductions followed by a double complement
`SGr.simpRed`, which, for an instance with no loop on a vertex, removes
out-of-range and repeated edges, raises every vertex by two and adds two
isolated vertices (budget `k + 2` for Dominating Set). `SGr.simpRed` does not preserve the semantics of instances with a
loop on a vertex; it is used only where none occurs (`SGr.tcRed_noLoop`,
`SGr.dsRed_noLoop`). No new Turing machine was written.

What the strict format does not require: repeated edges, both orientations
and any order of edges are allowed; `k` is unconstrained (also for
3-Colourability, which ignores it); `n = 0` is allowed. Numbers remain
unary. No general reduction from a lenient graph language to its strict
version is formalized (for Subset Sum and for Partition one is; see the
sections on their strict formats below).

### Subset Sum with binary numbers is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-subset-sum-independent-audit.md)).
Classical (Karp 1972).

[`SubsetSum.lean`](../formalization/PvsNpCertificates/SubsetSum.lean) (about
4100 lines) is the first result in this repository about numbers written in
binary. It defines `SSum.HasSub xs t` (some sublist of the list `xs` of
natural numbers sums to `t`; equivalent forms by multisets, index sets and
masks are proved) and the language `SubsetSum`, and proves
`subsetSum_npComplete`, `threeSat_reducible_subsetSum` and
`pEqNP_iff_inP_subsetSum`.

Binary matters here: with numbers in unary, Subset Sum is solvable in
polynomial time by dynamic programming, so a unary formalization would be a
different and easy problem. That remark is not formalized. What is
formalized is that the code of a number `n` has length at most
`2 * Nat.size n + 2` (`SSum.encNum_bits_length_le`).

The code: each number is written least significant bit first, bit 0 as
`true`, bit 1 as `false, true`, end of number as `false, false`; the target
comes first, then the list (`SSum.decodeSS_encodeSS`,
`SSum.encodeSS_injective`). Leading zeros are allowed and irrelevant. Every
bitstring decodes to an instance; whatever follows the last complete number
is dropped, and a string with no complete number is the instance with empty
list and target `0`, a member. The token code, the target-first order and
the little-endian order were chosen for the convenience of the reduction and
of the verifier. Other binary formats, and translations between formats, are
not formalized.

Hardness is the classical reduction from 3-SAT with numbers written in base
eight, one digit per clause and per variable, arranged so that no addition
carries (`SSum.un_noCarry_getD`, on which `SSum.red_correct` rests; the list
form `SSum.noCarry_sum_eq_iff` is stated for reference; `SSum.ssRed_spec`,
`SSum.ssRed_mem`); an empty clause or a clause with more than three literals
gives a no-instance. The reduction writes every number with fixed three-bit
digits, so its output always has leading zeros and is never a canonical code
`encodeSS xs t`. Hardness for the strict format that admits only canonical
codes is proved in `SubsetSumStrict.lean` (next section), which composes this
reduction with a normaliser. Membership in NP is a verifier whose certificate
carries the running sums row by row, so that every addition is checked
locally by a finite-state test (`SSum.vOK_sound`, `SSum.vOK_complete`,
`SSum.ssV_correct`). No new Turing machine is defined. The
verifier and the reduction are compositions of machines proved earlier (the
generic finite-state transducer, padding, the lockstep comparison machine,
the scan for an error symbol, the repetition round of `Clique.lean`, the
counter machine of `CnfSat.lean`, reversal), run on six new finite-state
transition tables. Binary addition is never computed by a machine; it is
checked: the certificate contains every partial sum, and one of the tables
checks each addition bit by bit with a carry.

This says nothing about whether Subset Sum is in P.

### Subset Sum is NP-complete for a strict format (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-25-subset-sum-strict-independent-audit.md)).
Classical (Karp 1972, with a routine normalisation of the instance format).

The result on Subset Sum with binary numbers is about a lenient code: every
bitstring decodes to an instance, leading zeros are allowed, and the
reduction from 3-SAT never writes a canonical code; its audit noted that
hardness for a strict format was not formalized.
[`SubsetSumStrict.lean`](../formalization/PvsNpCertificates/SubsetSumStrict.lean)
(about 1650 lines) closes that gap. It defines

- `SubsetSumCanon`: the strings that are exactly `SSum.encodeSS xs t` for
  some list `xs` and some target `t`;
- `SubsetSumStrict := SubsetSumCanon ⊓ SubsetSum`;
- a normaliser `SSt.normF` on bitstrings;

and proves `inP_subsetSumCanon : InP SubsetSumCanon`,
`subsetSum_reducible_subsetSumStrict`, `threeSat_reducible_subsetSumStrict`,
`subsetSumStrict_npComplete` and `pEqNP_iff_inP_subsetSumStrict`. A string is
in the strict language exactly when it is the canonical code of a
yes-instance (`SSt.mem_subsetSumStrict`); no other string is a member.

What strict means here. A canonical code is the code of a non-empty list of
bit rows none of which ends with a zero bit
(`SSt.mem_subsetSumCanon_iff_rows`; `SSt.mem_subsetSumCanon_iff_parse` says
the same about the rows that the lenient decoder reads). So the target comes
first, then the numbers of the list; every number is written as its binary
digits `Nat.bits`, least significant bit first, without leading zeros, and
zero is the empty row (`SSt.canonRow_iff_bits`); there is at least one row,
the target; and nothing follows the last number. Hence the empty string is
not canonical (`SSt.nil_notMem_subsetSumCanon`), nor is a code in which some
number has a leading zero (`SSt.encRows_mem_subsetSumCanon`; an example is
`SSt.leadingZero_notMem_subsetSumCanon`), nor a canonical code followed by
one more symbol (`SSt.trailing_notMem_subsetSumCanon`); `false, false` is the
canonical code of the empty list with target `0` (`SSt.encodeSS_nil_zero`).
The list itself is not constrained: it may be empty, and it may contain zeros
and repeated numbers in any order.

The normaliser. For every bitstring `w`, `SSt.normF_spec` states
`normF w = encodeSS (decodeSS w).1 (decodeSS w).2`: the canonical code of the
instance that the lenient decoder reads in `w`. It deletes the leading zeros
of every number and drops whatever follows the last complete number; a
string with no complete number, the empty string included, is sent to
`false, false` (`SSt.normF_rows`, `SSt.normF_of_rows_nil`). Hence the decoded
instance is unchanged (`SSt.decodeSS_normF`), every value is a canonical code
(`SSt.normF_mem_subsetSumCanon`), the canonical codes are exactly the fixed
points (`SSt.normF_eq_self_iff`), and for every `w`,
`w ∈ SubsetSum ↔ normF w ∈ SubsetSumStrict`
(`SSt.normF_mem_subsetSumStrict`). The output is at most two symbols longer
than the input (`SSt.normF_length_le`). Unlike the reductions of
`StrictGraphs.lean`, this is a general reduction from the lenient language to
the strict one. Hardness from 3-SAT is the composite
`w ↦ SSt.normF (SSum.ssRed w)` (`SSt.normF_ssRed_mem`), whose value is the
canonical code of the instance written by `SSum.ssRed`
(`SSt.normF_ssRed_spec`, `SSt.normF_ssRed_rows`);
`SSt.ssRed_notMem_subsetSumCanon` records that `SSum.ssRed` alone never
outputs a canonical code.

No new Turing machine is defined. The normaliser composes machines proved
earlier: the generic finite-state transducer three times (a tokeniser, a
stripping table with three states, a writer) and list reversal twice
(`SSt.normF_computable`). The stripping table reads the tokens in reverse
order, so that the zero bits that end a row are the first bits it meets after
an end-of-number token. A finite-state transducer cannot compute this map in
one pass from left to right: `SSt.normF_not_transducer` proves that no
deterministic finite-state transducer of the kind run by the generic
transducer machine (`Universal.trRun` with finitely many states) computes
`SSt.normF` on the bits read from left to right. The theorem is about a
single transducer with finitely many states that reads the bits; it says
nothing about one-pass machines with unbounded memory. That no table reading
the tokens from left to right can stand in for the stripping table and the
two reversals follows from it only together with the closure of these
transducers under composition, which is not formalized. Canonical codes are
decided by a seven-state automaton run by the same transducer, followed by
the scan for a symbol (`SSt.canonDec_iff`, `SSt.canonDec_computable`).
Membership in NP is closure under intersection (`inNP_inf`) with
`inP_imp_inNP`.

Conventions chosen for the convenience of the proof: `SubsetSumStrict` is
defined as an intersection, so that membership in NP is closure under
intersection; strings with no complete number are sent to `false, false`, a
member of the strict language (a reduction must send them to some member,
because they are members of the lenient language).

Not proved: this is still the one binary format of `SubsetSum.lean`
(little-endian rows, a three-token prefix code, target first, no width
field), and other binary formats, and translations between formats, are not
formalized; `subsetSumStrict_reducible_subsetSum` is only a corollary of
NP-hardness through the generic chain, not an explicit map; and it is not
proved that no left-to-right transducer is a reduction from the lenient
language to the strict one, only that none computes this normaliser.

This says nothing about whether Subset Sum is in P.

### CNF-SAT with binary variable indices is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-25-cnf-sat-binary-independent-audit.md)).
Classical (Cook 1971, Levin 1973).

The satisfiability results above write a variable index `v` as `v` marks,
and the unary indices are listed as their main caveat.
[`CnfSatBin.lean`](../formalization/PvsNpCertificates/CnfSatBin.lean) (about
3500 lines) writes the indices in binary. It defines the languages
`CnfSatBin`, `ThreeSatBin` (at most three literals in every clause) and
`Width3Bin`, for the formulas and the semantics of `CnfSat.lean`
(`CnfS.Satisfiable`), and proves `cnfSatBin_npComplete`,
`cnfSat_reducible_cnfSatBin`, `inNP_cnfSatBin`, `pEqNP_iff_inP_cnfSatBin`,
`threeSatBin_npComplete`, `threeSat_reducible_threeSatBin` and
`inP_width3Bin`.

The code. A formula is a list of rows of bits, written with the token code
of `SubsetSum.lean` (bit 0 as `true`, bit 1 as `false, true`, end of a row as
`false, false`). A literal is the row that consists of its sign (bit 1 for a
positive literal) followed by the binary digits of its index, least
significant bit first; a clause is the rows of its literals followed by the
empty row (`CBin.encodeCnfB_eq`). The canonical code writes an index without
leading zeros (`Nat.bits`; the index 0 has no digits). Decoding inverts
encoding, the canonical code is injective, and the code of a formula is a
member exactly when the formula is satisfiable
(`CBin.decodeCnfB_encodeCnfB`, `CBin.encodeCnfB_injective`,
`CBin.encodeCnfB_mem_cnfSatBin`). What is formalized about size: the code of
a literal with the index `v` has at most `2 * Nat.size v + 4` symbols
(`CBin.encLitB_length_le`); every index of the formula decoded from a string
`w` is below `2 ^ |w|` (`CBin.bf_decode_var_lt`); and for the formula that
consists of one literal with the index `2 ^ k`, the binary code has at most
`2 k + 8` symbols while the unary code of `CnfSat.lean` has `2 ^ k + 4`
(`CBin.bf_unit_two_pow_length`).

Conventions to know: the decoder is total and every bitstring decodes to a
formula; leading zeros of an index are allowed and irrelevant, so different
numerals can name the same variable (`CBin.rowsCnf_leading_zeros`,
`CBin.leadingZeros_notMem_cnfSatBin`); whatever follows the last complete row
is dropped, and so are the literals of a last clause that is not closed by an
empty row (`CBin.decodeCnfB_encRows_append`, `CBin.rowsCnf_unclosed`); a
string with no complete row decodes to the empty formula and is a member
(`CBin.mem_cnfSatBin_of_rows_nil`), the empty string included; an empty row
is never dropped, it closes a clause, so the string `false, false` is the
formula with one empty clause and is not a member
(`CBin.emptyClause_notMem_cnfSatBin`), and `false, false` appended to a
canonical code adds an empty clause
(`CBin.bf_decodeCnfB_encodeCnfB_append_gen`); `ThreeSatBin` means at most
three literals in every clause of the decoded formula, not exactly three.
The token code, the little-endian order, the sign as the
first bit of a row, the empty row as the end of a clause and the tolerance of
leading zeros were chosen for the convenience of the proof: the tokeniser and
the packer of `SubsetSum.lean` are reused, every list of rows is a formula,
and the verifier pads names with zeros anyway.

Hardness is one finite-state transducer from the unary code (`CBin.u2b`,
three states). It copies the structure of the formula and writes one bit 1
for every mark of a unary index. A row of `x` one bits is the numeral of
`2 ^ x - 1`, so for every input bitstring the output decodes to the formula
of the input with every variable `x` renamed to `2 ^ x - 1`
(`CBin.u2b_spec`: `decodeCnfB (u2b w) = renCnf (decodeCnf w)`). The renaming
is injective and so preserves satisfiability, and it preserves the number of
literals of every clause (`CBin.sat_rename`, `CBin.u2b_mem`,
`CBin.u2b_mem_three`). On a canonical unary code the output is the canonical
binary code of the renamed formula (`CBin.u2b_encodeCnf`); on other inputs an
unfinished literal becomes an unfinished row and a clause that is not closed
stays not closed, and the decoder drops both. The reason why so simple a map
is a polynomial-time reduction should be stated plainly: its outputs use only
numerals of the form `11…1`, with one digit for every mark of the unary
index. A name that had `x` marks has `x` digits and now denotes the large
index `2 ^ x - 1`; nothing is compressed and nothing is computed about the
names, and the output is at most twice as long as the input
(`CBin.u2b_length_le`). The binary language is NP-hard because it contains a
renamed copy of every unary instance.

Membership in NP is where binary names cost something: a verifier must check
that occurrences of the same name receive the same truth value, and names
are strings of unbounded length at different places of the instance. The
certificate is read in cells of four bits (`CBin.kd`) and mirrors the
instance row by row; for every occurrence of a literal it carries the name
padded with zero bits to a common width, a truth value for the variable and
an identifier written in unary. The verifier `CBin.bV` runs three tests:
the certificate without padding and annotations spells all complete rows of
the instance; a finite-state test of the format, which also checks that
every closed clause contains a literal whose sign is its value; and a test
that equal names carry equal values. For the third test one round of
`Clique.lean` lists the occurrences in the order of their identifiers, and
a lockstep comparison of this list with itself shifted by one occurrence
checks that neighbours have the same width and that the first name is
smaller, or the names are equal and so are the values. The identifiers are
not trusted: they only fix an order, and the test checks that this order
sorts the names. `CBin.bV_iff` identifies the verifier with a machine-free
predicate `CBin.certOK` on the tokens of the instance and the cells of the
certificate. `CBin.certOK_sound` proves that an accepted pair has a
satisfiable formula, for every certificate and with no side hypothesis.
`CBin.certOK_complete` gives, for a satisfiable formula, an accepted
certificate (the identifier of an occurrence is the number of occurrences
with a smaller name) of at most `2 (|T| + 1) ^ 2` cells for `|T|` tokens,
hence of at most `8 (|x| + 1) ^ 2` bits (`CBin.bV_correct`), and
`CBin.bV_computable` is the polynomial-time machine.
`CBin.tampered_passes_two_tests` and `CBin.bV_rejects_tampered` record a
concrete certificate for `x₁ ∧ ¬x₁` that gives the two occurrences different
identifiers and different values: it passes the first two tests and the
verifier rejects it. `ThreeSatBin` is `Width3Bin ⊓ CnfSatBin`
(`threeSatBin_eq`), the width test is a finite automaton (`inP_width3Bin`),
and membership in NP is closure under intersection.

No new Turing machine is defined. The reduction, the verifier and the width
test compose machines proved earlier (the generic finite-state transducer,
the lockstep comparison machine, the round of `Clique.lean`, which contains
the repetition machine and the counter machine of `CnfSat.lean`, reversal,
the scan for an error symbol, the combination of two tests), run on eight new
finite-state transition tables and on the packer table of `SubsetSum.lean`.

Not proved: other binary formats (big-endian, a separate token for the sign,
decimal numerals as in the DIMACS format) and translations between formats;
a strict format in which only canonical codes are members; a direct
translation of binary codes into unary codes (`cnfSatBin_reducible_cnfSat`
is only a corollary of NP-hardness through the generic chain, not an
explicit map); a reduction from the unary code that writes the index `x` as
the numeral of `x`, and NP-hardness of the sub-language of formulas whose
variables are numbered consecutively (every index written by `CBin.u2b` has
the form `2 ^ x - 1`); the variant with exactly three literals in every
clause for this binary code (with unary indices, and repeated literals
allowed, it is in `ExactThreeSat.lean`); binary encodings of circuit
satisfiability and of the graph and set problems, whose indices and numbers
remain unary.

This says nothing about whether satisfiability is in P.

### The polynomial hierarchy and its collapse if P = NP (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-25-polynomial-hierarchy-independent-audit.md)).
Classical (Meyer and Stockmeyer 1972; Stockmeyer 1976; the description by
polynomially bounded quantifiers, used here as the definition, is due to
Stockmeyer 1976 and Wrathall 1976). Class-level reasoning on top of a few
facts about finite-state transducers; no new Turing machine.

[`PolyHierarchy.lean`](../formalization/PvsNpCertificates/PolyHierarchy.lean)
(about 2100 lines) defines the polynomial hierarchy for the classes of
`Statement.lean` by recursion on the level:

- `SigmaP 0` is `InP`, and `SigmaP (k + 1) L` holds when there are a language
  `B` with `PiP k B` and a polynomial `p` such that `x ∈ L` exactly when some
  `y` of length at most `p(|x|)` has `PH.pairCode x y ∈ B`;
- `PiP k L := SigmaP k (complement L)`, and `InPH L := ∃ k, SigmaP k L`.

The headline results:

- `sigmaP_one_iff : SigmaP 1 L ↔ InNP L` and
  `piP_one_iff : PiP 1 L ↔ InCoNP L`;
- the collapse
  `sigmaP_subset_inP_of_pEqNP : PEqNP → ∀ k L, SigmaP k L → InP L`, with
  `pEqNP_iff_inPH_subset_inP : PEqNP ↔ ∀ L, InPH L → InP L` and the
  contrapositive `pNeNP_of_sigmaP_not_inP` (a language in some level and
  outside P would give `PNeNP`); by `inPH_subset_inP_iff_inP_cnfSat` the
  hierarchy is contained in P exactly when `CnfSat` is in P;
- `sigmaP_iff_alt`: for every `k`, a language is in `SigmaP k` exactly when
  membership of `x` is expressed by `k` alternating quantifiers, the first
  one existential, over bitstrings of length at most `q(|x|)`, in front of a
  language of P (`piP_iff_alt` for `PiP k`, first quantifier universal). So
  the recursive definition agrees at every level with the definition by
  alternating quantifiers, for tuples written as nested pair codes
  `⟨…⟨⟨x, y₁⟩, y₂⟩…, y_k⟩`: the first component is innermost, so `x` takes
  `2^k · |x|` bits of the code, a constant factor at each level.

**No collapse and no separation is proved; every collapse result is an
implication.** Whether the hierarchy is proper, that is, whether all its
levels are distinct, is open, and nothing here decides it: every collapse
theorem has its hypothesis (`PEqNP`, `NPEqCoNP`, an inclusion between two
levels, or that an NP-complete language is in P or in coNP) in its
statement.

Further results:

- every level is closed downwards under polynomial-time many-one reductions
  (`sigmaP_of_reducible`, `piP_of_reducible`) and under union and
  intersection (`sigmaP_sup`, `sigmaP_inf`, `piP_sup`, `piP_inf`);
- the levels are nested, `Σ_k ∪ Π_k ⊆ Σ_(k+1) ∩ Π_(k+1)`
  (`sigmaP_piP_subset_succ`); P, NP and coNP are in the hierarchy
  (`inPH_of_inCoNP`), and it is closed under complement
  (`inPH_complement_iff`);
- a bounded existential quantifier over a language of `Σ_(k+1)` gives a
  language of `Σ_(k+1)` (`exP_sigmaP_succ`); hence, if `Π_(k+1) ⊆ Σ_(k+1)`,
  the hierarchy equals `Σ_(k+1)` (`inPH_iff_sigmaP_of_piP_subset`), and
  `npEqCoNP_iff_inPH_subset_inNP : NPEqCoNP ↔ ∀ L, InPH L → InNP L` (for
  instance, if CNF unsatisfiability is in NP then the hierarchy equals NP,
  `inPH_iff_inNP_of_inNP_compl_cnfSat`);
- `sigmaP_two_iff_exists_forall`: the form "there is `y` such that for all
  `z`" of `Σ_2`, with two separate polynomial bounds in `|x|`;
- sanity: every level contains the empty and the full language and misses
  some language, and only countably many languages are in the hierarchy
  (`countable_inPH`, `exists_not_inPH`; a counting argument with no explicit
  language).

Conventions to know. `PH.pairCode x y` writes every bit `b` of `x` as
`true, b`, then one `false`, then `y` unchanged; it is the pair encoding
`LTS.encodeBitPair` of `LeftToSolve.lean`. The decoder `PH.unpair` is total:
a string that ends before a `false` in flag position decodes to `(x, [])`
for the bits `x` read so far, a last unpaired `true` being dropped, so the
decoder is not injective (`PH.pairCode_or_open`, `PH.unpair_flatMap`,
`PH.unpair_flatMap_true`). In the definition only pair codes are tested for
membership in `B`; `B` may contain other strings, which are never tested and
can be removed (strict form below). Level `k + 1` uses one quantifier with
one polynomial bound, evaluated at `|x|`, and this particular pair code; as
in `InNP`, the witness is bounded only in the quantifier. The auxiliary maps
(`PH.fstOf`, `PH.mapFst`, `PH.assoc`) are defined on every bitstring through
the decoder. These choices, the pair code and the total decoder were made
for the convenience of the proofs. They are shown harmless only as far as
the theorems go: closure under reductions; a strict form in which `B`
consists of pair codes, none with an over-long witness
(`sigmaP_succ_strict`); the merging of quantifiers; the alternating form
with one common bound; and, in the step from `Π_k` to `Σ_(k+1)` only, the
replacement of the pair code by any code that is translated into it and back
by polynomial-time maps (`sigmaP_succ_iff_of_recode`, with the reversed pair
code as an instance). A hierarchy that uses another pair code at every level
is not formalized, and no general statement about arbitrary pairing
functions is proved.

No new Turing machine is defined. The two basic machine facts, that the pair
code is computable from a tagged pair and that the total decoder is computable
(`PH.pairCode_computable`, `PH.unpair_computable`), run two transition
tables of `LeftToSolve.lean` on the generic transducer machine; the second
is proved correct here on all bitstrings. Three small transition tables
are new: a projection, a recogniser of pair codes and a reassociation of
nested pair codes.

Not proved: any separation, and any collapse without a hypothesis; the
inclusion of the hierarchy in PSPACE; complete problems for the levels
`Σ_k`, `Π_k` with `k ≥ 2`; the definition by oracle machines (`Σ_(k+1)` as
NP with an oracle from `Σ_k`), and so the equivalence of that definition
with the one by bounded quantifiers used here, which is taken from the
literature; the classes `Δ_k` and alternating machines. The collapse from
`Σ_k = Π_k` is proved for `k ≥ 1` only. Nothing here bears on whether `PEqNP`
or `PNeNP` holds.

### Partition with binary numbers is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-25-partition-independent-audit.md)).
Classical (Karp 1972).

[`Partition.lean`](../formalization/PvsNpCertificates/Partition.lean) (about
2700 lines) defines `Part.HasPart xs` (some sublist of the list `xs` of
natural numbers has half the total: twice its sum is the sum of `xs`) and
the language `Partition`, and proves `partition_npComplete`,
`threeSat_reducible_partition`, `inNP_partition` and
`pEqNP_iff_inP_partition`; for a strict format, in which only canonical
codes are members, it proves `inP_partitionCanon`,
`partition_reducible_partitionStrict`, `partitionStrict_npComplete` and
`pEqNP_iff_inP_partitionStrict`. Equivalent forms of `Part.HasPart` are
proved:
an even total `2 h` with a sublist of sum `h` (`Part.hasPart_iff_hasSub`), a
mask whose selected and unselected parts have equal sums
(`Part.hasPart_iff_mask`), and a set of positions whose sum equals the sum
over the complementary set (`Part.hasPart_iff_finset`); the predicate is
invariant under permutation (`Part.hasPart_perm`), and a list with an odd
total is a no-instance (`Part.not_hasPart_of_odd`).

The code is the row code of `SubsetSum.lean` without a target: every row is
a number of the list, written least significant bit first, bit 0 as `true`,
bit 1 as `false, true`, end of number as `false, false`
(`Part.decodeP_encodeP`, `Part.encodeP_injective`,
`Part.encodeP_mem_partition`). Leading zeros are allowed and irrelevant
(`Part.encRows_mem_partition`). Every bitstring decodes to an instance;
whatever follows the last complete number is dropped
(`Part.encRows_append_mem_partition`), and a string with no complete number,
the empty string included, is the empty list of numbers, which is a member
(`Part.mem_partition_of_rows_nil`, `Part.nil_mem_partition`). Either part
may be empty: the single number `0` is a yes-instance, while the single
number `2` is a no-instance (`Part.hasPart_zero`, `Part.not_hasPart_two`).
The numbers are in binary; with numbers in unary Partition is solvable in
polynomial time by dynamic programming, a remark that is not formalized.
The format was chosen in `SubsetSum.lean` for the convenience of its proofs.
Other binary formats, and translations between formats, are not formalized.

Hardness is a reduction from 3-SAT, not from Subset Sum: the textbook map
from Subset Sum adds the numbers `2 S - T` and `S + T` and so needs the
total `S` of the numbers, that is, binary addition by a machine, which this
repository does not have. Instead the instance of a formula consists of the
numbers that `SubsetSum.lean` writes for it (base eight, one digit per
clause and per variable), without the target, and of one balancing number
with the digit `5 - |c|` in the column of a clause `c` with at most three
literals, the digit `5` in the column of a longer clause and no digit in
the variable columns (`Part.ndig`, `Part.ptDigs`, `Part.ptRows`). If all
variables of the formula are below the bound `L` used for the variable
columns, then in every column the digits of all numbers add up to twice the
digit of the old target (`Part.pp_col`), so the balancing number plus the
total of the other numbers is twice the old target (`Part.pp_total`; no
condition on carries is needed), and
`Part.hasPart_cons_iff_hasSub` (if `N + xs.sum = 2 * T`, then `N :: xs` is a
yes-instance of Partition exactly when `xs` has a sublist of sum `T`)
reduces the correctness to `SSum.red_correct`. `Part.ptRed_correct`: if all
variables of `C` are below `L`, the instance is a yes-instance exactly when
every clause of `C` has at most three literals and `C` is satisfiable; so an
empty clause or a clause with more than three literals gives a no-instance.
The machine `Part.ptRed` is the pipeline of `SSum.ssRed` with a modified
writer table (`Part.pwδ`), which in the last copy of the word writes the
balancing number instead of the target and counts the literals of each
clause up to four in its finite state. `Part.ptRed_spec` states, for every
bitstring `w`, `ptRed w = encRows (ptRows (|w| + 1) (decodeCnf w))`, and
`Part.ptRed_mem` states `w ∈ ThreeSat ↔ ptRed w ∈ Partition`. The output
lists the balancing number first, then two numbers for every variable index
below `|w| + 1` and two slack numbers for every clause (`Part.ptDigs`; the
number of rows is given by `Part.ptRows_length`); an unfinished last clause
of `w` is dropped. Every number is written with fixed three-bit digits, so
the rows in general have leading zeros, and the output is never a canonical
code (`Part.ptRed_notMem_partitionCanon`).

Membership in NP is a verifier in the style of `SubsetSum.lean`; binary
addition is again checked, not computed. A certificate is a list of cells of
six bits `(a, b, q, r, q', r')`, whose projections `(a, b, q, r)` and
`(a, b, q', r')` are certificates in the cell format of `SubsetSum.lean`
with two running sums. The first row of the certificate mirrors no row of
the instance: it carries the half `h`, which is the target row of both
projections. The tests (`Part.pOK`): the rows after the first row spell the
instance; each projection passes the second and third test of
`SubsetSum.lean` (each addition is checked bit by bit with a carry, and the
partial sums are chained); and a row end that gives the same selection bit
to both projections must be the last cell, so that the two selections are
complementary. Hence the first projection shows that `h` is the sum of the
selected rows and the second that `h` is the sum of the others.
`Part.pOK_sound` holds for every certificate with no side hypothesis,
`Part.pOK_complete` gives a certificate of quadratic length, `Part.ptV_iff`
identifies the machine with the tests, and `Part.ptV_correct` bounds the
certificate by `6 (|x| + 1) ^ 2` bits. No new Turing machine is defined: the
verifier and the reduction are compositions of machines proved earlier, run
on five new finite-state transition tables (`Part.pk6δ`, `Part.pjδ`,
`Part.afδ`, `Part.cpδ`, `Part.pwδ`) and on tables of `SubsetSum.lean`.

The strict format. `PartitionCanon` is the set of the strings
`Part.encodeP xs`, and `PartitionStrict := PartitionCanon ⊓ Partition`; a
string is in the strict language exactly when it is the canonical code of a
yes-instance (`Part.mem_partitionStrict`). A canonical code is the code of a
list of rows none of which ends with a zero bit
(`Part.mem_partitionCanon_iff_rows`): every number is written by `Nat.bits`,
without leading zeros, zero is the empty row, and nothing follows the last
number. The list may be empty, so, unlike in `SubsetSumStrict.lean`, the
empty string is canonical and is a member of the strict language
(`Part.encodeP_nil`, `Part.nil_mem_partitionStrict`); the canonical codes
are the empty string and the canonical codes of Subset Sum instances
(`Part.mem_partitionCanon_iff`), and they are decidable in polynomial time
(`inP_partitionCanon`, `Part.canonDecP_iff`). The reduction from the lenient
language is the normaliser `SSt.normF` of `SubsetSumStrict.lean`, unchanged:
for every bitstring `w`,
`SSt.normF w = encodeP (if ssRows w = [] then [0] else decodeP w)`
(`Part.normF_eq_encodeP`). A string with a complete number is sent to the
canonical code of its decoded list; a string with no complete number, the
empty string included, is sent to `false, false`, the canonical code of the
list `[0]`, and not to the empty string (`Part.normF_of_rows_nil`). Both the
empty list and `[0]` are yes-instances, so
`w ∈ Partition ↔ SSt.normF w ∈ PartitionStrict` for every `w`
(`Part.normF_mem_partitionStrict`). Hardness of the strict language follows
(`partition_reducible_partitionStrict`, `npHard_partitionStrict`);
`threeSat_reducible_partitionStrict` is the composite
`w ↦ SSt.normF (Part.ptRed w)`, whose value is the canonical code of the
list of the values of the rows written by `Part.ptRed`
(`Part.normF_ptRed_spec`). Membership in NP is closure under intersection
(`inNP_inf`) with `inP_imp_inNP`; `PartitionStrict` is defined as an
intersection for that reason.

Not proved: other binary formats and translations between formats; the
textbook reduction from Subset Sum to Partition as an explicit map
(`subsetSum_reducible_partition` and `partition_reducible_subsetSum` are
only corollaries of NP-hardness and membership in NP, through the generic
chain); an explicit reduction from the strict language to the lenient one;
that Partition with unary numbers is in P.

This says nothing about whether Partition is in P.

### 3-SAT with exactly three literals per clause is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-25-exact-three-sat-independent-audit.md)).
Classical: padding short clauses is a standard exercise (3-SAT with at most
three literals per clause is in Karp 1972; exactly three literals per clause
is the convention of Garey and Johnson 1979, whose clauses are sets of
literals, a stricter variant than the one proved here).

[`ExactThreeSat.lean`](../formalization/PvsNpCertificates/ExactThreeSat.lean)
(about 790 lines) defines the language

```lean
def ExactThreeSat : Language Bool :=
  {w | (∀ c ∈ CnfS.decodeCnf w, c.length = 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}
```

and proves `exactThreeSat_npComplete`, `threeSat_reducible_exactThreeSat`,
`inNP_exactThreeSat` and `pEqNP_iff_inP_exactThreeSat`.

Formulas, their semantics, the code and the decoder are those of
`CnfSat.lean`, unchanged: variable indices are absolute and written in unary,
and the decoder is total, so every bitstring decodes to a formula and has the
membership of that formula. Soundness of the encoding
(`E3S.encodeCnf_mem_exactThreeSat`): for every formula `f`,
`encodeCnf f ∈ ExactThreeSat ↔ (∀ c ∈ f, c.length = 3) ∧ Satisfiable f`.

The main caveat: a clause is a list of literals and its width is the length
of that list, so repeated literals are allowed and are counted. The clause
`x₀ ∨ x₀ ∨ x₀` has exactly three literals
(`E3S.repeated_mem_exactThreeSat`), and a variable may occur in both signs.
The reduction relies on this: its output contains the clause `¬z ∨ ¬z ∨ ¬z`
and clauses such as `l ∨ z ∨ z`. The variants in which the three literals of
a clause must be pairwise different (clauses as sets, as in Garey and
Johnson), or must have three different variables, are not formalized and do
not follow from this file: the output of the reduction always contains the
clause `¬z ∨ ¬z ∨ ¬z`, so it is never an instance of them, and `ThreeSat`
itself allows repeated literals, which padding does not remove. The usual
textbook reduction to them pads a short clause with one or two fresh
variables in every sign pattern (two or four clauses in place of one), so it
needs unused indices and several copies of the clause's literals; the
transducer of this file produces neither.

Other conventions to know: the empty string decodes to the empty formula and
is a member (`E3S.nil_mem_exactThreeSat`). A literal cut short by the end of
the string and the literals of a final clause that is never closed are
dropped by the decoder, so the width condition does not apply to them; for
instance the string `encLit (true, 0)`, a single literal whose clause is
never closed, decodes to the empty formula and is a member
(`E3S.unterminated_mem_exactThreeSat`). A closed clause with 0, 1, 2 or more
than 3 literals makes a string a non-member even when the decoded formula is
satisfiable (examples with two and with four literals:
`E3S.short_notMem_exactThreeSat`, `E3S.wide_notMem_exactThreeSat`).
`ExactThreeSat` is contained in `ThreeSat` (`exactThreeSat_subset_threeSat`)
and differs from it (`exactThreeSat_ne_threeSat`).

Hardness is a reduction from `ThreeSat`. On formulas it is the map `E3S.pad3`
(no machine): with `z` the variable `0`, it renames every variable `x` to
`x + 1`, appends `3 - m` copies of the positive literal `z` to every clause
with `m < 3` literals (the empty clause becomes `z ∨ z ∨ z`; clauses with
three or more literals are only renamed), and puts the clause `¬z ∨ ¬z ∨ ¬z`
in front. `E3S.pad3_spec` states that `pad3 f` has exactly three literals in
every clause and is satisfiable if and only if `f` has at most three literals
in every clause and is satisfiable; its two halves are `E3S.pad3_width` and
`E3S.sat_pad3`, and the second (satisfiability is preserved) carries no
hypothesis on the widths. The machine `E3S.e3Red` is one finite-state
transducer (thirteen states) run by the existing generic transducer machine
(`Universal.transducerComputable`); no new Turing machine was written. It
writes the code of `¬z ∨ ¬z ∨ ¬z` with its first step (or as its whole output
on the empty input), copies every literal with one more mark in its index,
and at the end of a clause in which it has counted `m` literals (the count is
capped at three) writes `3 - m` codes of the literal `z` before the
terminator. For every bitstring `w`,
`decodeCnf (e3Red w) = pad3 (decodeCnf w)` (`E3S.e3Red_spec`), which gives
`w ∈ ThreeSat ↔ e3Red w ∈ ExactThreeSat` (`E3S.e3Red_mem`).

What the reduction's output looks like: it always begins with the ten-bit
code of `¬z ∨ ¬z ∨ ¬z` (`E3S.e3Red_eq`). On a canonical code it is a
canonical code: `e3Red (encodeCnf f) = encodeCnf (pad3 f)`
(`E3S.e3Red_encodeCnf`). On other inputs only the decoded form is proved and
the output need not be a canonical code: a literal cut short or a last clause
that is never closed is copied (renamed as far as it goes) without padding
and without a terminator, and the decoder drops it on both sides; this is why
the clause `¬z ∨ ¬z ∨ ¬z` is written first and not last. For example
`e3Red (encLit (true, 2))` is the code of `¬z ∨ ¬z ∨ ¬z` followed by
`encLit (true, 3)` (`E3S.e3Red_examples`), which is not the code of any
formula (`E3S.e3Red_not_canonical`). An input with a closed clause of more
than three literals is not in `ThreeSat`; its output has such a clause too
and is not in `ExactThreeSat`. An input that already has exactly three
literals in every clause is not left as it is: its variables are still
renamed and the clause `¬z ∨ ¬z ∨ ¬z` is still added.

Membership in NP: `ExactThreeSat = ExactWidth3 ⊓ CnfSat` holds by definition
(`exactThreeSat_eq`), where `ExactWidth3` is the set of bitstrings whose
decoded formula has exactly three literals in every clause; `ExactWidth3` is
in P by a finite automaton (`inP_exactWidth3`), and `inNP_inf` with
`inNP_cnfSat` gives `inNP_exactThreeSat`. No verifier is written for this
language: membership in NP is closure under intersection, applied to the
width test and to `inNP_cnfSat`, which comes from the reduction of `CnfSat`
to `CircuitSat`. NP-hardness is `npHard_threeSat` composed with the reduction
(`npHard_exactThreeSat`).

Conventions chosen for the convenience of the proof: repeated literals are
allowed (the reduction uses them: it pads with copies of one literal and so
is a single finite-state transduction; that no finite-state transduction
reaches the variants without repetitions is not proved); the padding
variable is variable `0` and all variables of the
input are renamed, so that no unused index has to be computed; the clause
`¬z ∨ ¬z ∨ ¬z` comes first; the unary indices and the total decoder of
`CnfSat.lean` are kept. Not proved: the variants with pairwise different
literals or with three different variables per clause, and the exact-width
variant with binary indices (`CnfSatBin.lean` treats "at most three").

This says nothing about whether 3-SAT is in P.

### Hardness under the hypothesis P = NP (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-25-hardness-under-p-eq-np-independent-audit.md)).
Classical; a standard textbook exercise. The main statements were first
compiled in a scratch file by the audit of `ReductionSanity.lean`
([report](../research/reports/2026-12-25-reduction-sanity-circuits-complete-independent-audit.md),
Appendix A).

[`HardnessUnderPEqNP.lean`](../formalization/PvsNpCertificates/HardnessUnderPEqNP.lean)
(about 570 lines, of which about 180 are the header comment; 40 theorems)
proves the converse of the two non-hardness facts of `ReductionSanity.lean`:
a language in P reduces to every language other than the empty and the full
one, so if P = NP every other language is NP-hard. It defines no language,
no class and no notion of reduction, and it involves no encoding. In the
statements `0` is the empty language and `⊤` the language of all bitstrings;
`B ≠ 0` says that `B` has a member and `B ≠ ⊤` that some bitstring is not in
`B` (`HPNP.ne_empty_iff`, `HPNP.ne_univ_iff`).

**Nothing in this section decides P versus NP, and no language is proved
NP-hard.** Neither `PEqNP` nor `PNeNP` is proved. The theorems are of four
kinds, and the kind matters for how each may be quoted.

- No mention of P versus NP. `polyTimeReducible_of_inP`: if `A` is in P and
  `B ≠ 0`, `B ≠ ⊤`, then `A` reduces to `B`. Here `B` is arbitrary; it need
  not be in NP or decidable. With `red_empty` and `red_univ` this gives the
  exact statement `polyTimeReducible_iff_of_inP`: a language `A` of P
  reduces to `B` exactly when `B = 0 → A = 0` and `B = ⊤ → A = ⊤`. In
  particular any two languages of P that are neither empty nor full reduce
  to each other.
- With the hypothesis `PEqNP`. `npHard_iff_nontrivial_of_pEqNP`:
  `NPHard B ↔ B ≠ 0 ∧ B ≠ ⊤` for every language `B` (`NPHard B` does not
  ask that `B` be in NP, so if P = NP even undecidable languages are
  NP-hard);
  `npComplete_iff_of_pEqNP`: `NPComplete B ↔ InP B ∧ B ≠ 0 ∧ B ≠ ⊤` (with
  `InNP` in place of `InP`: `npComplete_iff_inNP_of_pEqNP`). This is the
  textbook remark "if P = NP then every language in P except the two trivial
  ones is NP-complete". These theorems say nothing if P ≠ NP. In the first
  of them only the direction from right to left uses the hypothesis; the
  other direction is `npHard_ne_empty` and `npHard_ne_univ`, which restate
  `ReductionSanity.lean`.
- Equivalent forms of the question. For a language `B` of P with `B ≠ 0` and
  `B ≠ ⊤`: `pEqNP_iff_npHard_of_inP : PEqNP ↔ NPHard B` and
  `pEqNP_iff_npComplete_of_inP`. For the first-bit language of
  `FirstBit.lean`: `pEqNP_iff_npHard_firstBitLanguage`. Without a particular
  language: `pEqNP_iff_forall_nontrivial_npHard` (P = NP exactly when every
  language other than the two trivial ones is NP-hard),
  `pEqNP_iff_exists_inP_npHard` (exactly when some language of P is
  NP-hard), `pNeNP_iff_exists_nontrivial_inP_not_npHard` (P ≠ NP exactly
  when some language of P other than the two trivial ones is not NP-hard)
  and `pNeNP_iff_forall_inP_not_npHard` (exactly when no language of P is
  NP-hard). These are one fact in several forms: each follows in a few
  lines from `npHard_iff_nontrivial_of_pEqNP`, `pEqNP_of_npHard_inP` and
  the first-bit language, and each form with `PNeNP` is the negation of a
  form with `PEqNP`.
- Implications with conclusion `PEqNP` or `PNeNP`: `pEqNP_of_npHard_inP` (an
  NP-hard language in P gives P = NP; a language of P is in NP, so this is
  `pEqNP_of_npComplete_inP` of `Composition.lean` again) and
  `pNeNP_of_nontrivial_not_npHard`
  (a language other than the two trivial ones that is not NP-hard gives
  P ≠ NP). By `pEqNP_iff_exists_inP_npHard` and
  `pNeNP_iff_exists_nontrivial_not_npHard`, some language meets the
  hypotheses of the first exactly when P = NP, and those of the second
  exactly when P ≠ NP.

So for a language of P other than the two trivial ones, "is NP-hard" is the
statement P = NP in another form. A proof that such a language is NP-hard
would be a proof of P = NP, and a proof that it is not would be a proof of
P ≠ NP; the equivalence restates the question and is not evidence about it.
By `pNeNP_of_nontrivial_not_npHard`, the two facts of `ReductionSanity.lean`
are the only statements of the form "`B` is not NP-hard" that can be proved
without proving P ≠ NP.

The mirror images for coNP are proved as well:
`coNPHard_iff_nontrivial_of_pEqNP`, `coNPComplete_iff_of_pEqNP`,
`pEqNP_iff_coNPHard_of_inP`, `pEqNP_iff_coNPHard_firstBitLanguage`,
`pEqNP_of_coNPHard_inP`, `pNeNP_of_nontrivial_not_coNPHard` and
`pNeNP_iff_exists_nontrivial_inP_not_coNPHard`. Under `PEqNP`, NP-hardness
and coNP-hardness are the same property (`npHard_iff_coNPHard_of_pEqNP`).
This needs no reduction and only NP = coNP: under `PEqNP` the classes NP
and coNP coincide (`npEqCoNP_of_pEqNP` in `CoNP.lean`), so the two
definitions quantify over the same class, and the two characterisations for
coNP that assume `PEqNP` say the same as those for NP.

The reduction is the classical one: decide whether `x ∈ A`, then write a
fixed member `y` of `B` or a fixed non-member `n`. The map is
`HPNP.pickRed dec y n`, where `dec` is a polynomial-time decider of `A`. Its
only values are the two words: it sends every member of `A` to `y` and every
non-member to `n` (`HPNP.pickRed_of_mem`, `HPNP.pickRed_of_notMem`;
`HPNP.two_valued_reduction` states that such a polynomial-time map exists
for a language of P and any two words). In `polyTimeReducible_of_inP` the
two words are not explicit: they are obtained from `B ≠ 0` and `B ≠ ⊤` by
classical reasoning, and `B` may be undecidable, so the theorem states that
a reduction exists and gives no procedure for finding one;
`polyTimeReducible_of_inP_of_mem_of_notMem` is the form in which `y` and `n`
are given. No new Turing machine was written: the decider's machine is
composed with the generic transducer machine of `Universal.lean`, run with a
one-state transition table (`HPNP.pickδ`) on the decider's one-symbol
answer. Writing the word with a transducer was chosen for the convenience of
the proof. No explicit time bound is stated.

Many-one reductions are essential to the two exceptions: a reduction must
turn the question `x ∈ A` into one question `r x ∈ B`, which is why only the
empty language reduces to the empty language and only the full language to
the full one (`polyTimeReducible_empty_iff`, `polyTimeReducible_univ_iff`).
Turing reductions and logarithmic-space reductions are not formalized.

Not proved: `PEqNP`; `PNeNP`; NP-hardness of any language; which languages
outside P are NP-hard if P ≠ NP (Ladner's theorem is not formalized).
Nothing here bears on whether `PEqNP` or `PNeNP` holds.

### Directed Hamiltonian Cycle is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-30-directed-hamiltonian-cycle-independent-audit.md)).
Classical (Karp 1972; the reduction is the textbook one from satisfiability,
as in Sipser's Theorem 7.46, closed into a cycle and with subdivided
vertices).

[`HamCycle.lean`](../formalization/PvsNpCertificates/HamCycle.lean) (about
4300 lines) defines the language `DirHamCycle` with the semantics
`DHam.HasHamCycle n E` (some cyclic arrangement, a Mathlib `Cycle ℕ`,
contains every number below `n` exactly once and nothing else, and every
entry has a listed arc to the next one, the last to the first) and proves
`dirHamCycle_npComplete`, `inNP_dirHamCycle`, `cnfSat_reducible_dirHamCycle`,
`npHard_dirHamCycle` and `pEqNP_iff_inP_dirHamCycle`. Only the directed
problem is treated.

The code is the unary graph code of `IndependentSet.lean` with its total
decoder: the listed pairs, then the number `n` of vertices, then a number
`k`. A pair `(u, v)` is an arc from `u` to `v`, and `k` is ignored
(`DHam.encodeIS_mem_dirHamCycle` holds for every `k`). Equivalent forms of
the semantics are proved: a duplicate-free list of exactly the vertices with
arcs between consecutive entries and from the last entry to the first
(`DHam.hasHamCycle_iff_list`, `DHam.hamList_iff_chain`), and, for `n ≥ 2`, a
permutation `σ` of the vertices with an arc from every `v` to `σ v` in which
every vertex is reached from every vertex by iterating `σ`
(`DHam.hasHamCycle_iff_perm`).

Conventions to know: the graph without vertices is a member (the empty
arrangement; `DHam.hasHamCycle_zero`), so every string whose decoded `n` is
`0` is a member, in particular the empty string and every string that ends
inside the list of pairs; with one vertex the loop `(0, 0)` is needed
(`DHam.hasHamCycle_one`); with two vertices both `(0, 1)` and `(1, 0)`
(`DHam.hasHamCycle_two`); for `n ≥ 2` loops are irrelevant
(`DHam.hasHamCycle_noLoop`); a pair with an endpoint `≥ n` is permitted and
cannot be used, and repeated pairs and the order of the list do not matter
(`DHam.hasHamCycle_congr`, `DHam.hasHamCycle_filter`); the orientation
matters. A string that ends inside the run for `n` decodes to the pairs read
and, as `n`, to the number of `true`s read so far. Sanity checks: the
directed triangle is a member; the triangle with one arc reversed, two
disjoint 2-cycles and a directed path are not
(`DHam.triangle_mem_dirHamCycle`, `DHam.reversed_notMem_dirHamCycle`,
`DHam.twoCycles_notMem_dirHamCycle`, `DHam.path_notMem_dirHamCycle`). Chosen
for the convenience of the proof: the reuse of the Independent Set code with
an ignored third component, membership of the graph without vertices, and
the certificate format described next.

Membership in NP is a verifier (`DHam.hV`). The certificate lists the
vertices in the order of the cycle, each in unary and closed by `false`;
units after the last `false` are dropped, and the first vertex is not
repeated at the end. `DHam.hV_iff`: the verifier accepts `(x, c)` exactly
when the entries of `c` are a Hamiltonian cycle, in list form, of the
instance decoded from `x`. This holds for every `x` and `c`, so the verifier
is sound for every certificate (`DHam.hV_sound`), and every member has an
accepted certificate of length at most `|x|^2` (`DHam.hV_complete`). The
verifier packs instance and certificate into one word of unary runs, makes
with two rounds of `Clique.lean` one copy for every pair `(j, i)` of numbers
up to `n`, and a finite-state writer emits one error bit per copy: an entry
`≥ n` (in the copies with `i = n`), not exactly one entry equal to `i` (in
the other copies), or two cyclically adjacent entries `(i, j)` without a
listed arc `(i, j)`. The machine-free form of the test is `DHam.accB`
(`DHam.hV_spec`, `DHam.accB_iff`). The kernel evaluates the verifier on an
honest certificate and on four tampered ones (`DHam.hV_accepts_triangle`,
`DHam.hV_rejects_repeated`, `DHam.hV_rejects_missing`,
`DHam.hV_rejects_nonArc`, `DHam.hV_rejects_closing`).

Hardness is a reduction from CNF-SAT (`DHam.hcRed`). For a formula `f` with
`K` clauses and a number `L` of rows the graph has `3 (K + 1) (L + 1)`
vertices: for every index `i < L` a row, a path of `3 K + 1` vertices with
arcs in both directions between neighbours, entered from an entry vertex at
either end and left to an exit vertex at either end; the exit of a row leads
to the entry of the next row, and the last exit leads through a path of
three hub vertices back to the first entry; for every clause a path of three
vertices, which a row can visit by a detour between the two vertices that
the clause has in that row, in the direction given by the sign of the
occurrence. `DHam.hcE_correct`: if all variables of `f` are below `L`, this
graph has a Hamiltonian cycle exactly when `f` is satisfiable, for every
clause width, with repeated literals and with clauses that contain a
variable in both signs. An empty clause gives a path that cannot be entered,
hence a no-instance; a row whose variable does not occur has no detour and
can be run through in either direction. The proof is carried out on an
abstract vertex type (`DHam.gad_iff`, from `DHam.gad_sound`, a local
argument about the successor and the predecessor of a vertex on the cycle,
and `DHam.gad_complete`, an explicit cycle) and transferred by an explicit
numbering (`DHam.gnum_inj`, `DHam.gnum_lt`, `DHam.gnum_surj`,
`DHam.mem_hcE`). The graph differs from the textbook one. The textbook
theorem is about Hamiltonian paths from a first to a last vertex, and its
graph becomes an instance of the cycle problem by one closing arc from the
last vertex to the first. Where that graph has one junction vertex between
two rows, the closing arc and one vertex per clause, this graph has an exit
followed by an entry, the path through the three hub vertices, and a path of
three vertices per clause. The textbook row also has two further end
vertices outside its first and last separator; here the entry leads directly
to these two separators, and they lead to the exit. That was chosen so that
every vertex number is a sum of the two counters of the counter machine and
a constant. The textbook graph itself is not formalized.

`DHam.hcRed_spec` holds for every bitstring `w`: the output is exactly
`ISet.encodeIS (hcE |w| f) (hcN |w| f) 0` for the formula `f` decoded from
`w`, a canonical code of a loop-free graph with all arcs in range
(`DHam.hcE_noLoop`, `DHam.hcE_lt`). Arcs can be listed twice: if `f` has no
clause, the first and the last separator of a row are the same vertex, and
the list contains two arcs of every row twice. There is one row for every
index below `|w|`, whether or not it occurs in `f` (all variables of `f` are
below `|w|`), and one clause path for every clause of `f`. There are no empty
clause slots and there is no junk: literals after the last end of a clause
and an index cut short by the end of the input, which the decoder of
formulas drops, produce no output. The empty string is mapped to the code of
the directed triangle (`DHam.hcRed_nil`). The machine reads the code into
unary runs, repeats them with one round of `Clique.lean`, once for the
clause paths and once for every index below `|w|`, and a finite-state writer
emits, clause by clause, instructions for the counter machine of
`CnfSat.lean`, which writes the unary vertex numbers.
No new Turing machine was written: the file defines four transition tables
(`DHam.hrδ`, `DHam.hwδ`, `DHam.vpδ`, `DHam.vwδ`) that are run by the existing
generic transducer machine, and reuses the round of `Clique.lean`, the
counter machine, the scan for an error symbol and the negation of
`Complement.lean`.

Not proved in this file: the undirected Hamiltonian cycle problem, which is
the subject of the next section. Not proved anywhere in the repository:
Hamiltonian path (directed or undirected) and the travelling salesman
problem; for the two Hamiltonian cycle problems, a strict format in which
only canonical codes are members (no strict language is defined for them,
although the outputs of both reductions are canonical codes) and the variant
with binary vertex numbers. For the directed problem no comparison with a
Mathlib notion is made: Mathlib's Hamiltonian cycles are those of undirected
simple graphs, and the comparison is made for the undirected problem in the
next section.

This says nothing about whether Directed Hamiltonian Cycle is in P.

### Undirected Hamiltonian Cycle is NP-complete (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-30-undirected-hamiltonian-cycle-independent-audit.md)).
Classical (Karp 1972; the reduction from the directed problem is the textbook
vertex splitting, in which every vertex becomes a path of three vertices).

[`UndirHamCycle.lean`](../formalization/PvsNpCertificates/UndirHamCycle.lean)
(about 3100 lines) defines the language `UndirHamCycle` with the semantics
`UHam.HasHamCycle n E` and proves `undirHamCycle_npComplete`,
`inNP_undirHamCycle`, `dirHamCycle_reducible_undirHamCycle`,
`npHard_undirHamCycle` and `pEqNP_iff_inP_undirHamCycle`, on top of
`npHard_dirHamCycle`. A graph is a number `n` of vertices `0, …, n - 1` and a
list `E` of pairs of numbers; two different numbers are adjacent when a
listed pair joins them, in either orientation (`UHam.Adj`).
`UHam.HasHamCycle n E` says: `n = 1`, or `n ≥ 3` and some cyclic arrangement
(a Mathlib `Cycle ℕ`) contains every number below `n` exactly once and
nothing else, and every entry is adjacent to the next one, the last to the
first. The list form is `UHam.hasHamCycle_iff_list`.

The definition agrees with Mathlib's for every `n`.
`UHam.hasHamCycle_iff_isHamiltonian` states, with no hypothesis, that
`UHam.HasHamCycle n E` holds exactly when the simple graph on `Fin n` in
which two different vertices are adjacent iff a listed pair joins them
(built with `SimpleGraph.fromRel`) satisfies `SimpleGraph.IsHamiltonian`.
For `n ≥ 3` that is a closed walk which is a Hamiltonian cycle in Mathlib's
sense (`UHam.hasHamCycle_iff_walk`). The conventions for fewer than three
vertices are therefore Mathlib's: the graph with one vertex is Hamiltonian
whatever is listed (`UHam.hasHamCycle_one`), the graph without vertices is
not (`UHam.not_hasHamCycle_zero`), and no graph with two vertices is, also
when the edge between them is listed in both orientations
(`UHam.not_hasHamCycle_two`). This is the effect of the case distinction in
the definition: the condition on the cyclic arrangement alone holds for the
graph without vertices, fails for one vertex, and holds for two vertices
exactly when they are joined by an edge (`UHam.arrangement_zero`,
`UHam.not_arrangement_one`, `UHam.arrangement_two`). Membership of the graph
with one vertex is Mathlib's convention and not the plain textbook
definition, under which a Hamiltonian graph has a cycle through all its
vertices and so at least three of them. The two readings differ exactly on
the strings that decode to `n = 1`; the variant without the convention is
not formalized, and the reduction below never produces such a string (its
outputs have at least three vertices). The conventions differ
from those of `DirHamCycle`, where the graph without vertices is a member,
one vertex needs the loop and two vertices need both arcs.

The code is the unary graph code of `IndependentSet.lean` with its total
decoder: the listed pairs, then the number `n` of vertices, then a number
`k`, which is ignored (`UHam.encodeIS_mem_undirHamCycle` holds for every
`k`). Conventions to know: loops are irrelevant
(`UHam.hasHamCycle_noLoop`); the orientation in which the pairs are listed
is irrelevant: reversing all of them changes nothing
(`UHam.hasHamCycle_swap`), and in general only the adjacency between
vertices matters (`UHam.hasHamCycle_congr`); a pair with a number `≥ n` is
permitted and cannot be used (`UHam.hasHamCycle_filter`); repeated pairs and
the order of the list do not matter (`UHam.hasHamCycle_dedup`,
`UHam.hasHamCycle_perm`). For `n ≥ 3` the graph is Hamiltonian exactly when
the directed graph whose arcs are the listed pairs in both orientations has
a Hamiltonian cycle in the sense of `HamCycle.lean`
(`UHam.hasHamCycle_iff_dir`). In a member with `n ≥ 3` every vertex has two
different neighbours (`UHam.hasHamCycle_two_neighbours`), and a member is
connected: a property of vertices that is passed on to neighbours and holds
for one vertex holds for all (`UHam.hasHamCycle_closed`). Membership of an
ill-formed string is membership of the instance that the total decoder
returns. A string that ends inside the list of pairs decodes to the complete
pairs read and to `n = 0` (`UHam.decodeIS_cut_boundary`,
`UHam.decodeIS_cut_first`, `UHam.decodeIS_cut_second`) and is not a member
(`UHam.notMem_undirHamCycle_of_zero`), in particular the empty string
(`UHam.nil_notMem_undirHamCycle`); a string that ends inside the run for `n`
decodes to the pairs read and, as `n`, to the number of `true`s read so far
(`UHam.decodeIS_cut_run`). Sanity checks: the triangle (listed as
`(0, 1), (2, 1), (2, 0)`, a string that is not in `DirHamCycle`), the cycle
on four vertices and the complete graph on four vertices without one edge
are members; the path on three vertices, the star with three leaves and two
disjoint triangles are not (`UHam.triangle_mem_undirHamCycle`,
`UHam.fourCycle_mem_undirHamCycle`, `UHam.k4MinusEdge_mem_undirHamCycle`,
`UHam.path_notMem_undirHamCycle`, `UHam.star_notMem_undirHamCycle`,
`UHam.twoTriangles_notMem_undirHamCycle`). Chosen for the convenience of the
proof: the reuse of the Independent Set code with an ignored third
component, Mathlib's conventions for fewer than three vertices, and the
certificate format of the directed problem.

Membership in NP is a verifier (`UHam.uV`). The certificate is that of the
directed problem: the vertices in the order of the cycle, each in unary and
closed by `false`, the first vertex not repeated at the end. `UHam.uV_iff`:
the verifier accepts `(x, c)` exactly when the instance decoded from `x` has
exactly one vertex, or has at least three vertices and the entries of `c`
are a Hamiltonian cycle of it, in list form. This holds for every `x` and
`c`, so the verifier is sound for every certificate (`UHam.uV_sound`); for
an instance with one vertex it accepts every certificate. Every member has
an accepted certificate of length at most `|x|^2` (`UHam.uV_complete`). The
machine reuses the directed verifier: the same packer and the same two
rounds of `Clique.lean`, which make one copy for every pair `(j, i)` of
numbers up to `n`, and a writer (`UHam.uwδ`) that is the directed writer
with one more bit of state, so that a listed pair counts as the arc `(i, j)`
when it is `(i, j)` or `(j, i)`. A second transducer (`UHam.ncδ`) follows
the total decoder on the instance and counts the units of `n` up to three;
the verifier accepts when `n = 1`, or `n ≥ 3` and no copy reports an error.
The machine-free form of the test is `UHam.uAccB` (`UHam.uV_spec`, an
equation for every pair `(x, c)`; `UHam.uAccB_iff`). The kernel evaluates
the verifier on nine examples (`UHam.uV_accepts_triangle`,
`UHam.uV_accepts_reversed`, `UHam.uV_rejects_repeated`,
`UHam.uV_rejects_missing`, `UHam.uV_rejects_nonEdge`,
`UHam.uV_rejects_closing`, `UHam.uV_accepts_one`, `UHam.uV_rejects_two`,
`UHam.uV_rejects_zero`).

Hardness is a reduction from `DirHamCycle` (`UHam.uRed`). For a directed
graph `(n, E)` with `n ≥ 1` the split graph has `3 n` vertices: the vertex
`v` becomes the path `3 v, 3 v + 1, 3 v + 2` (entry, middle, exit), and
every listed arc `(u, v)` becomes the pair `(3 u + 2, 3 v)` from the exit of
`u` to the entry of `v`. `UHam.split_pos`: for `n ≥ 1` the directed graph
has a Hamiltonian cycle exactly when the split graph is Hamiltonian
(`UHam.split_complete` replaces every vertex by its triple;
`UHam.split_sound` uses that a middle vertex has only its two neighbours in
the triple, so that all triples are passed in the same direction). With one
vertex the directed graph needs the loop, whose image closes the path to a
triangle; with two vertices both arcs, whose images close a cycle on six
vertices; for `n ≥ 1` an arc with an endpoint `≥ n` becomes a pair with a
number `≥ 3 n`, which cannot be used. The two conventions disagree for
`n = 0`: the graph without vertices is a member of `DirHamCycle` and is not
Hamiltonian here. So an instance with `n = 0` is mapped to the triangle on
three vertices, with the images of its listed pairs kept; this is a member
whatever else is listed (`UHam.split_zero`). `UHam.split_iff` is the
equivalence for exactly the map that the machine computes, for every `n`;
it allows additional pairs `J` (in the machine, the closed unfinished pair),
which must be absent unless `n = 0`.

`UHam.uRed_spec` holds for every bitstring `w`: with `(E, n, k)` the
instance decoded from `w`, the output is exactly the code
`ISet.encodeIS (sE (E ++ uOpen w) ++ sT n) (sN n) k`. Its pair list consists
of the images of the decoded pairs; then the image of the pair that `w` ends
inside of, closed (`UHam.uOpen w`: at most one pair, empty unless `w` ends
inside a pair, which can happen only if `n = 0`; `UHam.uOpen_length_le`,
`UHam.uOpen_eq_nil`); then the two fixed edges of every triple, or the
triangle if `n = 0`. Its number of vertices is `3 n`, or `3` if `n = 0`, and
its third component is `k`, copied. So an input that ends inside the list of
pairs, which decodes to `n = 0` and is a member of `DirHamCycle`, is mapped
to the code of a graph on three vertices whose pair list consists of the
images of the complete pairs read, the image of the unfinished pair, closed,
if the input ends inside a pair, and the triangle
(`UHam.uRed_cut_boundary`, `UHam.uRed_cut_first`, `UHam.uRed_cut_second`), a
member of `UndirHamCycle`. The pair list of the output has no loop
(`UHam.split_noLoop`); it can contain pairs with a number out of range and
repeated pairs. The empty string is mapped to the code of the triangle
(`UHam.uRed_nil`). No new Turing machine was written: the
reduction is one transition table (`UHam.sδ`) run by the existing generic
transducer machine, followed by the counter machine of `CnfSat.lean`, which
writes the vertex numbers of the triples; the verifier adds two transition
tables (`UHam.ncδ`, `UHam.uwδ`) and reuses the packer of the directed
verifier, the round of `Clique.lean`, the scan for a symbol and the
combination of two deciders of `Closure.lean`, and the negation of
`Complement.lean`.

Not proved: Hamiltonian path (directed or undirected) and the travelling
salesman problem; a strict format in which only canonical codes are members;
the variant with binary vertex numbers; restrictions to special graph
classes; an explicit reduction from the undirected to the directed problem
as a machine. The comparison with Mathlib is made only for the simple graph
that `SimpleGraph.fromRel` builds on `Fin n` from the pair list.

This says nothing about whether Undirected Hamiltonian Cycle is in P.

### coNP, coNP-completeness and NP versus coNP (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-hitting-set-conp-independent-audit.md)). Textbook material; class-level reasoning
only, with no new Turing machine.

[`CoNP.lean`](../formalization/PvsNpCertificates/CoNP.lean) builds on the
existing `InCoNP L := InNP (complement L)` of `Closure.lean` (`complement L`
is definitionally `Lᶜ`) and defines `CoNPHard`, `CoNPComplete` and the
statement `NPEqCoNP := ∀ L, InNP L ↔ InCoNP L`. It proves:

- reductions respect complements (`polyTimeReducible_complement_iff`), so
  `NPComplete L ↔ CoNPComplete (complement L)`;
- the complements of `CnfSat` (CNF unsatisfiability), `ThreeSat` and
  `CircuitSat` are coNP-complete; the complement of `ThreeSat` also contains
  every formula with a clause of more than three literals;
- `npEqCoNP_of_pEqNP : PEqNP → NPEqCoNP`, and its contrapositive
  `pNeNP_of_not_npEqCoNP : ¬ NPEqCoNP → PNeNP`. The converse is not known and
  not claimed. The section on the polynomial hierarchy above adds that under
  `PEqNP` every level of the hierarchy is in P, and that `NPEqCoNP` holds
  exactly when the hierarchy is contained in NP;
- `NPEqCoNP ↔ InNP CnfSatᶜ`, and the same for the complement of any
  NP-complete language; one inclusion between the classes suffices
  (`npEqCoNP_iff_np_subset_coNP`);
- closure of coNP under union and intersection, and sanity facts (the empty
  and full languages are in coNP; some language is in neither NP nor coNP, by a counting argument with no
  explicit language).

`NPEqCoNP` is only a statement. Nothing here decides NP versus coNP or P
versus NP. Two of the theorems restate facts already in `Closure.lean` under
the new name (`inNP_iff_inCoNP_of_pEqNP`, `pNeNP_of_inNP_ne_inCoNP`), and
about a dozen more are definitional restatements, mirror images or instances
of earlier facts (see the audit report); the new content is the transfer of
reductions, hardness and completeness to complements, the equivalent forms of
`NPEqCoNP`, and closure of coNP under union and intersection.

### Exponential time: P ⊆ NP ⊆ EXP and P ≠ EXP (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-exptime-bridges-independent-audit.md)).
Classical.

[`ExpTime.lean`](../formalization/PvsNpCertificates/ExpTime.lean) (1347 lines)
defines `InEXP L := ∃ p, DecidableInTime L (fun n => 2 ^ p.eval n)` and proves:

- `inEXP_of_inP` and `inEXP_of_inNP` (also `inEXP_of_inCoNP`): P ⊆ NP ⊆ EXP.
  The NP case builds one machine that enumerates every certificate up to the
  length bound with a binary counter and runs the verifier on each, driven by
  `2^(poly)` units of unary fuel.
- `exists_inEXP_not_inP`: some language is in EXP and not in P (the diagonal
  language of `Diagonal.lean`).
- `pNeNP_or_np_ne_exp : PNeNP ∨ ∃ L, InEXP L ∧ ¬ InNP L`: P ≠ NP, or some EXP
  language is not in NP. Its proof uses only P ≠ EXP. `pNeNP_or_np_ssubset_exp`
  adds the inclusion NP ⊆ EXP, and with `inP_imp_inNP` this is the usual
  statement: in P ⊆ NP ⊆ EXP at least one inclusion is strict.

  This is an unconditional theorem whose statement mentions `PNeNP`, but it is
  **not information about `PNeNP`**: it is a short corollary of P ≠ EXP (case
  split on `PEqNP`), equivalent to "if every EXP language is in NP then
  P ≠ NP", and it holds whichever way P versus NP is resolved. It is classical
  and does not say which alternative holds.

### Polynomial space: P ⊆ NP ⊆ PSPACE ⊆ EXP (Lean)

Status: **kernel-checked; independently audited**
([report](../research/reports/2026-12-24-pspace-independent-audit.md)). Classical.

[`PSpace.lean`](../formalization/PvsNpCertificates/PSpace.lean) (about 1250
lines) defines `SpaceBounded M inp S` (every configuration reachable from the
initial one has all stacks of length at most `S`) and `InPSPACE L` (some
machine decides `L`, halting on every input, with its runs space-bounded by
`p(|x|)` for a polynomial `p`), and proves:

- `inPSPACE_of_inP`, `inPSPACE_of_inNP` (also coNP), `inEXP_of_inPSPACE`,
  collected as `p_np_pspace_exp_chain`: P ⊆ NP ⊆ PSPACE ⊆ EXP.
- `inPSPACE_complement`, `inPSPACE_empty`, `inPSPACE_univ`.
- `pNeNP_or_np_ne_pspace_or_pspace_ne_exp`: P ≠ NP, or some PSPACE language is
  not in NP, or some EXP language is not in PSPACE. Like `pNeNP_or_np_ne_exp`,
  this is pure logic on P ≠ EXP and carries **no information** about which
  alternative holds or about `PNeNP`.

Conventions to know. The space measure is the maximum stack length between
steps (the sum over stacks is at most a constant factor larger, by
`SpaceBounded.total_le`); growth inside a single step is not measured; it adds
at most the machine constant `Composition.pushBound M` (not proved in the
repository; checked in a scratch Lean file by the independent audit). The input sits on a stack and counts, so
there is no sublinear space in this model. Halting is required and there is
no time bound in the definition. That this class equals polynomial space on
single-tape (or work-tape) machines is standard but **not formalized**: the
single-tape equivalences in this repository are for the time classes only.

PSPACE ⊆ EXP is by counting: a halting deterministic run never repeats a
configuration, and with stacks bounded by `S` over the finitely many symbols a
machine can ever push there are at most `2^(d(S+1))` configurations. NP ⊆
PSPACE reuses the enumeration machine of `ExpTime.lean` without its
exponential fuel: the search stops when the binary certificate counter
overflows, and space is tracked through the composed pipeline.

### Closure properties and coNP (Lean)

Status: **kernel-checked.** Statements independently audited
([report](../research/reports/2026-12-24-closure-circuits-independent-audit.md));
the machine simulation proofs rest on the kernel check.

[`Closure.lean`](../formalization/PvsNpCertificates/Closure.lean) (2537 lines)
proves the standard closure properties:

- `inP_inf`, `inP_sup`, `inNP_inf`, `inNP_sup`: P and NP are each closed
  under intersection and union.
- `inNP_of_reducible`: if `A` reduces to `B` and `B` is in NP then `A` is in
  NP. With it, `npComplete_of_reducible` and `npComplete_reducible` (any two
  NP-complete languages reduce to each other).
- `InCoNP L` is defined as `InNP (complement L)`. `inCoNP_of_inP` gives
  P ⊆ coNP and `inNP_and_inCoNP_of_inP` gives P ⊆ NP ∩ coNP; `inNP_iff_inCoNP_of_pEqNP` says P = NP implies NP = coNP;
  `pNeNP_of_inNP_ne_inCoNP` is the contrapositive, NP ≠ coNP implies P ≠ NP.
- `inNP_strict`: every NP language has a verifier that rejects certificates
  longer than its bound. This is needed for `inNP_of_reducible`, `inNP_sup`
  and `inNP_inf`. The definition of `InNP` bounds the certificate in the
  quantifier, so a verifier is unconstrained on certificates longer than
  `p(|x|)`. In "run the reduction, then the verifier" the new bound is in
  terms of `|x|` and can exceed `p(|r x|)`, where the old verifier may accept
  for a non-member. `inNP_strict` shows the bound can always be enforced by
  the verifier, so the definition is robust. The agent that wrote the file
  found this gap in the task brief.
  It rests on `lenLe_computable`, a polynomial-time test of
  "certificate length ≤ p(instance length)" for an arbitrary polynomial.

All of this is textbook material. None of it bears on whether `PEqNP` holds.

### Equivalence with single-tape machines (Lean)

Status: **kernel-checked in both directions.**

[`SingleTape.lean`](../formalization/PvsNpCertificates/SingleTape.lean) defines
`SingleTapePolyTime`, `SingleTapeInP` and `SingleTapeInNP` on Mathlib's `TM0`:
one two-way infinite tape, finite alphabet with a blank, finitely many states,
one move or one write per step, answer given by the halting state.

- [`SingleTapeToStack.lean`](../formalization/PvsNpCertificates/SingleTapeToStack.lean)
  proves `tm2_of_singleTape`: a single-tape machine is simulated by a
  multi-stack machine holding the tape on two stacks, in time `3n + 3p(n) + 5`.
- [`StackToSingleTape.lean`](../formalization/PvsNpCertificates/StackToSingleTape.lean)
  proves the converse `singleTape_of_tm2`. It reuses Mathlib's untimed
  `TM2to1` and `TM1to0` translations and adds what they lack: step counts
  (one multi-stack step costs a number of tape steps linear in the stack
  heights, giving a quadratic bound overall), reduction to finite stack
  alphabets via the normalisation in `NotAllInP.lean`, restriction to a finite
  set of states, conversion of the raw input tape, and reading the answer into
  a halting state.
- [`Equivalence.lean`](../formalization/PvsNpCertificates/Equivalence.lean)
  concludes `inP_iff_singleTapeInP`, `inNP_iff_singleTapeInNP`,
  `pEqNP_iff_singleTapePEqNP` and `pNeNP_iff_singleTapePNeNP`.

So `PEqNP` holds exactly when every language with a polynomial-time
single-tape verifier has a polynomial-time single-tape decider. The statement
no longer depends on which of Mathlib's two machine models (multi-stack `TM2`
or single-tape `TM0`) is used. It still depends on what the two forms share:
the encodings `encodeBits` and `encodePair`, the certificate-length
convention, the time measure, and Mathlib's definitions of `TM0` and `Tape`.
An error in any of those would be mirrored on both sides.

What still rests on a written argument rather than Lean: that the single-tape
definitions in `SingleTape.lean` are the textbook ones. They were
independently reviewed
([report](../research/reports/2026-12-23-single-tape-independent-audit.md)) and
judged to be so up to conventions that change running time by at most a
polynomial (one move or one write per step; two-way tape; tagged pair
encoding for the verifier). No further formal comparison has been made.
Others are possible (NP by nondeterministic machines, a separator encoding of
the verifier's input, a one-way tape), but in the end some definition has to
be accepted by reading it; `SingleTape.lean` is the one offered for that.

`StackToSingleTape.lean` and `Equivalence.lean` were independently audited
for statement-versus-prose agreement
([report](../research/reports/2026-12-23-equivalence-independent-audit.md)).
The proofs themselves rest on the kernel check.

### Shannon's circuit lower bound (Lean)

Status: **kernel-checked; classical prior art (Shannon 1949); independently
audited** (reports on
[`Counting` and `Circuits`](../research/reports/2026-12-24-closure-circuits-independent-audit.md)
and on [`CircuitsComplete`](../research/reports/2026-12-25-reduction-sanity-circuits-complete-independent-audit.md)).

[`Counting.lean`](../formalization/PvsNpCertificates/Counting.lean) proves
there are exactly `2 ^ 2 ^ n` Boolean functions of `n` inputs
(`card_boolean_functions`) and that fewer descriptions than that miss some
function (`exists_undescribed_function`).
[`Circuits.lean`](../formalization/PvsNpCertificates/Circuits.lean) completes
the argument:

- `Circuit n s` is a straight-line program of exactly `s` gates, each an
  input, a constant, NOT of an earlier wire, or AND/OR of two earlier wires.
  Input and constant gates count towards the size; fan-out is unbounded; the
  output is the last gate, and the circuit with no gates outputs `false`
  (so the constant `false` has minimum size 0). "Size at most `s`" is proved
  equivalent to "size exactly `s`" by padding.
- `card_circuit` counts circuits exactly;
  `shannon_lower_bound`: if `(n + 2 + s + 2s²)^s < 2^(2^n)` then some function
  of `n` inputs has no circuit of size at most `s`.
- `exists_function_requiring_size`: for every `n ≥ 1` there is a function of
  `n` inputs such that every circuit computing it has more than `2^n / (4n)`
  gates (natural-number division). The constant 4 is convenient, not optimal.
- [`CircuitsComplete.lean`](../formalization/PvsNpCertificates/CircuitsComplete.lean)
  proves `exists_computedBySize`: every Boolean function of `n` inputs, for
  every `n` (0 included), has a circuit of some size. The proof builds a
  disjunctive normal form; the statement gives no bound on the size. So the
  lower bound is not vacuous: for every `n ≥ 1`,
  `exists_function_with_large_min_size` gives a function whose minimum
  circuit size exists and exceeds `2^n / (4n)`.
- Explicit instances: some 6-input function has no circuit with at most 8
  gates and some 10-input function none with at most 75. Since input gates
  are counted, a function depending on all `n` inputs trivially needs `2n − 1`
  gates (11 and 19 here; a written argument, not formalized), so only the
  10-input instance is informative.

The argument is nonconstructive: it exhibits no hard function. It proves
existence of one hard function per `n`, not Shannon's "almost all functions",
and the size measure counts input, constant and NOT gates; in the usual
measure (non-input gates only) the bound reads `2^n/(4n) − n − 2`. It concerns
circuits only. Its only connection to the machine classes is
`exists_not_inPPoly` (some language has no polynomial-size circuits); it says
nothing about any language in NP. There is no matching upper bound. This was the first target
recommended in [the research direction](RESEARCH_DIRECTION.md).

### Circuits meet machines: P ⊆ P/poly (Lean)

Status: **kernel-checked; definition and statements independently audited**
([report](../research/reports/2026-12-24-ppoly-independent-audit.md)); that
`InPPoly` is textbook P/poly is a reviewed written judgement. Classical
material.

[`PPoly.lean`](../formalization/PvsNpCertificates/PPoly.lean) (881 lines)
connects the circuit model of `Circuits.lean` to the machine classes:

- `InPPoly L`: there is a polynomial `q` such that for every input length `n`
  some circuit with `n` inputs and at most `q(n)` gates accepts exactly the
  length-`n` strings in `L`. One circuit per length, with no uniformity
  requirement.
- `inPPoly_of_inP : InP L → InPPoly L`. The proof takes a single-tape decider
  (via `Equivalence.lean`) and builds the tableau circuit: one layer of wires
  per time step, encoding the state, head position and cell contents in a
  window of width `2T + 1`, each next-layer wire computed from the previous
  layer with a number of gates linear in `T` (the scanned symbol is recomputed
  for each wire), about `T³` gates in total; the textbook construction
  achieves `T²`, which is not needed here.
- `pNeNP_of_not_inPPoly : InNP L → ¬ InPPoly L → PNeNP`. **This is the
  formal link from circuit lower bounds to the question:** a language in NP
  that, for every polynomial `q`, has some input length with no circuit of at
  most `q(n)` gates would give P ≠ NP. It is the contrapositive of the
  previous item; bounds for restricted circuit classes or for functions not
  tied to an NP language do not enter.
- `inPPoly_zero`, `inPPoly_top`, `inPPoly_complement`.
- [`PPolySanity.lean`](../formalization/PvsNpCertificates/PPolySanity.lean),
  from the audit: `exists_not_inPPoly` (some language has no polynomial-size
  circuits, so the class is not everything), `not_countable_inPPoly` and
  `exists_inPPoly_not_inP` (the inclusion P ⊆ P/poly is strict: every language
  `{w | |w| ∈ S}` is in P/poly, there are uncountably many of them, and only
  countably many languages are in P; no explicit language in P/poly outside P
  is exhibited). `inP_ssubset_inPPoly` in `LowerBoundSanity.lean` states the
  strict inclusion as one theorem.

No lower bound for a language in NP is proved. Shannon's bound in
`Circuits.lean` shows only that a hard function exists for each input length,
without describing one. Gluing such functions gives the language of
`exists_not_inPPoly`, but nothing places such a language in NP, so the two
results say nothing about `PNeNP`. The natural-proofs barrier in
[the research direction](RESEARCH_DIRECTION.md) concerns exactly the kind of
argument that would be needed.

### Khrapchenko's formula lower bound (Lean)

Status: **kernel-checked; prior art (Khrapchenko 1971); independently audited**
([report](../research/reports/2026-12-24-khrapchenko-ppolysanity-independent-audit.md)).
This is the repository's first lower bound for an explicit function, and it
is for formula size, not circuit size.

[`Khrapchenko.lean`](../formalization/PvsNpCertificates/Khrapchenko.lean)
defines De Morgan formulas (binary AND and OR over literals, size = number of
leaves) and proves:

- `khrapchenko`: if a formula `φ` is false on a set `A` of inputs and true on
  a set `B`, and `E` is the set of pairs in `A × B` differing in exactly one
  coordinate, then `|E|² ≤ size(φ) · |A| · |B|`.
- `parity_formula_size`: every formula computing the parity of `n` variables
  has at least `n²` leaves.
- `exists_formula` (every function of `n ≥ 1` variables has a formula, so the
  bound is not vacuous) and `parity_two_formula` (the bound is attained at
  `n = 2`).

The Python check below tests this same inequality, in the same formula model,
on every nonconstant function of three variables; the Lean theorem proves it
for all formulas and all `n`.

[`LowerBoundSanity.lean`](../formalization/PvsNpCertificates/LowerBoundSanity.lean),
from the audit, adds: `parity_three_formula` (the Python search's 10-leaf
witness for three-variable parity is checked in Lean, so 9 ≤ L ≤ 10 there;
excluding 9 still rests on the Python search alone);
`edges_card_sq_le_sq_mul` (the quantity `|E|² / (|A|·|B|)` is at most `n²`,
so this method cannot give more than a quadratic bound);
`parity_formulaC_size` (allowing constant leaves at no cost does not change
the bound).

The result concerns formulas rather than circuits and says nothing about P
versus NP.

### De Morgan formula sizes for at most three variables (Python)

Status: **computer-assisted finite verification; reproduction of known
values.**

`research/formula_size.py` computes, for every nonconstant Boolean function of
three variables, the least number of leaves in a formula over AND, OR and
literals. The search builds all functions of each size from all splits into
two smaller sizes, so a function first appears at its minimum size.

The recorded run ([result](../research/formula_size_result.txt)) covers 254
functions. The largest minimum size is 10, attained only by three-variable
parity and its negation. Each function's witness formula is re-evaluated
independently; sizes are checked to be invariant under negation; and
Khrapchenko's bound is checked exactly over all pairs of subsets. The tests
compare against a separate unpruned enumeration for small sizes.

The minimality claim rests on the completeness of the search, which is
reviewed by the tests but not formalized. These values are prior art. Formula
size is a weaker model than circuit size, and three variables say nothing
about growth rates.

## What has not been done?

- No superpolynomial circuit lower bound for any language in NP.
- No circuit lower bound for any explicit function. The only explicit lower
  bound is Khrapchenko's `n²` formula bound for parity; exact minimum formula
  sizes are computed only up to three variables.
- No general time-hierarchy theorem; only the single separation of
  exponential from polynomial time in `DiagonalUpper.lean`.

- No research route has been selected. See
  [the research direction](RESEARCH_DIRECTION.md).
- `ConstantMachine`, `Determinism`, `Complement`, `PSubsetNP` and `FirstBit`
  were independently audited for statement-versus-prose agreement
  ([report](../research/reports/2026-12-23-sanity-checks-independent-audit.md)).
  `Composition.lean`, `NotAllInP.lean`, `FunctionUnique.lean` and the
  definitions of reducibility and NP-completeness were audited likewise
  ([report](../research/reports/2026-12-23-composition-counting-independent-audit.md)).
  `SingleTape.lean`, `SingleTapeToStack.lean`, `StackToSingleTape.lean`,
  `Equivalence.lean`, `Counting.lean`, `Circuits.lean` and `Closure.lean` were
  audited too. `ReductionSanity.lean` and `CircuitsComplete.lean` (both
  ported from audits) were audited afterwards
  ([report](../research/reports/2026-12-25-reduction-sanity-circuits-complete-independent-audit.md)).
  The Python formula-size check has had no independent review.
- Most NP-completeness results use unary indices and total decoders. Strict
  formats are formalized only for five graph problems (Independent Set,
  Vertex Cover, Clique, 3-Colourability and Dominating Set), for Subset Sum
  and for Partition (not for the two Hamiltonian cycle problems), and
  binary encodings only in `SubsetSum.lean` and
  `Partition.lean` (numbers, in one format) and `CnfSatBin.lean` (variable
  indices); other binary encodings are not
  formalized. 3-SAT with exactly three literals per clause is formalized
  only with repeated literals allowed and counted (`ExactThreeSat.lean`,
  unary indices); the variants with three pairwise different literals or
  three different variables per clause are not.
