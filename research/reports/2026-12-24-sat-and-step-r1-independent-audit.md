# Independent audit of `CnfSat.lean` (SAT, 3-SAT) and `LeftToSolveR1.lean` (step `R1.H2.R1.H2`)

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:

- [`CnfSat.lean`](../../formalization/PvsNpCertificates/CnfSat.lean)
  (2094 lines, SHA-256 `ac7523d4…e1e6dd`);
- [`LeftToSolveR1.lean`](../../formalization/PvsNpCertificates/LeftToSolveR1.lean)
  (1217 lines, SHA-256 `6b4ff426…072e20`);
- their descriptions in `docs/PROGRESS.md`, `docs/LEAN_VERIFICATION.md`,
  `docs/RESEARCH_DIRECTION.md` and `README.md`.

Both at commit `9ba97a0`. The definitions of `InP`, `InNP`,
`PolyTimeReducible`, `NPHard`, `NPComplete`, the language `CircuitSat`, and
the copies `LTS.*` in `LeftToSolve.lean` were audited earlier
([circuit SAT](2026-12-24-circuit-sat-independent-audit.md),
[bridges](2026-12-24-exptime-bridges-independent-audit.md)) and were not
re-audited, except that the `LTS` copies were compared again with upstream.

## Plain-language summary

`CnfSat.lean` claims Lean proofs that satisfiability of CNF formulas and of
3-CNF formulas are NP-complete for this repository's definitions.
`LeftToSolveR1.lean` claims a proof of one step of a reduction posted on the
public project Left to Solve. The Lean kernel accepted both files. This audit
checked what the kernel cannot: that the theorems say what the prose says,
that the languages deserve their names, that hardness is not obtained by a
trick, and that the documentation is accurate.

Outcome:

- **`CnfSat.lean`: the theorems are as claimed and I found no flaw in them.**
  The semantic definitions are the textbook ones. `CnfSat` and `ThreeSat` are
  CNF-SAT and (at most 3)-SAT in one specific total, unary-index encoding.
  Hardness is a fixed string transformation (the Tseitin transformation) from
  `CircuitSat`; membership in NP by a reduction back to `CircuitSat` is
  legitimate and not circular.
- **`LeftToSolveR1.lean`: the statement is upstream's `H2`, word for word, and
  is not vacuous.** It is a machine-construction fact. After it, the only
  hypothesis of that upstream reduction without a proof file in the local
  upstream checkout is `H1`, which is at least as strong as the upstream main
  statement P ≠ NP.
- **Defects are in the prose and bookkeeping only** (section "Defects"). The
  most useful correction: a stray `false` after a well-formed code is *not*
  ignored by the decoder; it adds an empty clause and makes the formula
  unsatisfiable.

Nothing here bears on whether P equals NP.

## Verification level

| Item | Level |
| --- | --- |
| The 29 theorems with `#print axioms` lines in `CnfSat.lean` (listed in section A5) | kernel-checked; file recompiled for this audit: exit 0, no warnings, output identical to [`replay-CnfSat.txt`](../../formalization/evidence/replay-CnfSat.txt) |
| `threeSat_eq` | kernel-checked, but **no `#print axioms` line in the source**; scratch: `propext`, `Classical.choice`, `Quot.sound` |
| `LTS.R1_H2_R1_H2` | kernel-checked; file recompiled: exit 0, no warnings, output identical to [`replay-LeftToSolveR1.txt`](../../formalization/evidence/replay-LeftToSolveR1.txt) |
| "Statements are the documented ones; no shadowing; no hidden hypothesis" | checked by elaboration and an environment scan in scratch files |
| "`LTS.R1_H2_R1_H2` is upstream's `H2`" | token comparison of the two texts, and the upstream text of `H1`, `H2`, `H3` pasted into a scratch file under `open LTS`: `H2` is proved by the local theorem and equals its type by `rfl`. For the **local copies** of the definitions, under Lean v4.35.0. Not checked by upstream. |
| Scratch lemmas of the appendix | compiled against the pinned project in a scratch directory; **not** in the repository, not replay evidence |
| "These languages are fairly called SAT and 3-SAT"; remarks on exactly-3 and binary indices | written judgement, not formalized |
| What the other upstream hypotheses say and which have proofs | read from the local upstream checkout (commit `e2100cf`, dated 2026-12-24 17:28 UTC); not compiled; the upstream website was not consulted |

I did not read tactic bodies line by line, did not run `lakew build`, the
replay script or the bootstrap, changed no Git state, used no network, and
edited no existing file.

---

## Part A. `CnfSat.lean`

### A1. Exact statements

Printed with `pp.fullNames` (prefix `PvsNpCertificates.` dropped here):

```text
inNP_cnfSat : InNP CnfSat
npHard_cnfSat : NPHard CnfSat
cnfSat_npComplete : NPComplete CnfSat
pEqNP_iff_inP_cnfSat : PEqNP ↔ InP CnfSat
inNP_threeSat : InNP ThreeSat
npHard_threeSat : NPHard ThreeSat
threeSat_npComplete : NPComplete ThreeSat
pEqNP_iff_inP_threeSat : PEqNP ↔ InP ThreeSat
circuitSat_reducible_cnfSat : PolyTimeReducible CircuitSat CnfSat
circuitSat_reducible_threeSat : PolyTimeReducible CircuitSat ThreeSat
cnfSat_reducible_circuitSat : PolyTimeReducible CnfSat CircuitSat
inP_width3 : InP Width3
threeSat_eq : ThreeSat = Width3 ⊓ CnfSat
CnfS.decodeCnf_encodeCnf : ∀ (f : CnfS.Cnf), CnfS.decodeCnf (CnfS.encodeCnf f) = f
CnfS.encodeCnf_mem_cnfSat : ∀ (f : CnfS.Cnf), CnfS.encodeCnf f ∈ CnfSat ↔ CnfS.Satisfiable f
CnfS.encodeCnf_mem_threeSat : ∀ (f : CnfS.Cnf),
  CnfS.encodeCnf f ∈ ThreeSat ↔ (∀ c ∈ f, c.length ≤ 3) ∧ CnfS.Satisfiable f
CnfS.cnfSat_iff_list : ∀ (w : List Bool), w ∈ CnfSat ↔
  ∃ y, y.length ≤ w.length ∧ CnfS.cnfEval (fun v => y.getD v false) (CnfS.decodeCnf w) = true
def CnfSat : Language Bool := {w | CnfS.Satisfiable (CnfS.decodeCnf w)}
def ThreeSat : Language Bool :=
  {w | (∀ c ∈ CnfS.decodeCnf w, c.length ≤ 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}
def Width3 : Language Bool := {w | ∀ c ∈ CnfS.decodeCnf w, c.length ≤ 3}
```

- The thirteen top-level theorems take **no arguments**. All `variable` lines
  are inside the sections `AbsUpd` and `AbsSteps`, closed long before.
- `NPComplete`, `NPHard`, `PolyTimeReducible` are declared in module
  `Composition`; `InNP`, `InP`, `PEqNP` in `Statement`; `CircuitSat` in
  `CircuitSat`; they print as the audited definitions.
- Environment scan for constants whose last name component is `NPComplete`,
  `NPHard`, `InNP`, `InP`, `PEqNP`, `PNeNP`, `PolyTimeReducible`,
  `CircuitSat`, `CnfSat`, `ThreeSat`, `Width3`, `Satisfiable`, `encodeBits`,
  `encodePair`, `runGates`, `decodeCnf`, `encodeCnf`, `cnfEval`,
  `TM2ComputableInPolyTime`, `FinTM2`, `Language`: exactly one of each.
  (`evalCode` and `parse` have unrelated namesakes in Lean, Lake, Std, Aesop
  and Mathlib; inside the project only `CSat.evalCode` and `CSat.parse`.)
  Nothing is shadowed inside `CnfS`.

### A2. Are these SAT and 3-SAT?

**Semantics.** A literal is `(sign, index) : Bool × ℕ`; a clause a list of
literals; a formula a list of clauses; an assignment `ℕ → Bool`.

```lean
def litEval (σ : ℕ → Bool) (l : Lit) : Bool := σ l.2 == l.1
def clauseEval (σ : ℕ → Bool) (c : Clause) : Bool := c.any (litEval σ)
def cnfEval (σ : ℕ → Bool) (f : Cnf) : Bool := f.all (clauseEval σ)
def Satisfiable (f : Cnf) : Prop := ∃ σ : ℕ → Bool, cnfEval σ f = true
```

`litEval σ (true, v) = σ v` and `litEval σ (false, v) = !σ v` (both proved in
scratch), so a positive literal is the variable and a negative one its
negation. Scratch lemma `cnfEval_iff`:
`cnfEval σ f = true ↔ ∀ c ∈ f, ∃ l ∈ c, σ l.2 = l.1`. The empty clause is
false (`List.any [] = false`), the empty formula true (`List.all [] = true`).
This is the textbook definition. Assignments are total functions on `ℕ`
instead of on the variables that occur; that is equivalent, since a formula
mentions finitely many variables (`cnfSat_iff_list` states a finite form).
Repeated literals, tautological clauses and repeated clauses are allowed, as
in most textbooks.

**Encoding.** `encLit (s, v) = true :: s :: true^v ++ [false]`;
`encClause c = (codes of its literals) ++ [false]`;
`encodeCnf f = concatenation`. `decodeCnf_encodeCnf` is stated for **all**
formulas `f` with no side condition. So `encodeCnf` is injective (scratch
`encodeCnf_injective`, a one-line corollary). It is not surjective (`[true]`
is not a code; scratch `not_surj`). Every string has the same membership as
the canonical code of its decoded formula (scratch `mem_iff_canon`,
`mem3_iff_canon`).

**Non-standard conventions, each assessed.**

| Convention | Assessment |
| --- | --- |
| Variable indices are absolute and written in unary | The code of a formula with `n` variables has length at least of order `n²` if all are used, against `n log n` in binary. NP-hardness is unaffected: the reduction's output is produced by a polynomial-time machine. Membership in NP is not harder for a longer code. The binary-index variant is also NP-complete by an easy argument (a binary code of length `m` has at most `m` literal occurrences, so variables can be renamed to indices below `m`), but this is **not formalized**. Stated in the docstring and in PROGRESS. |
| Total decoder: every bitstring denotes a formula | Legitimate for a total encoding and the same style as `CircuitSat`. Details below; they must be stated exactly. |
| A literal cut short by the end of the string is dropped | Confirmed: `decodeCnf [T] = []`, `[T,T] ↦ []`, `[T,T,T,T] ↦ []` (cut after the start bit, after the sign, inside the index). |
| The literals of a clause that is never closed are dropped | Confirmed: `decodeCnf [T,T,T,T,F] = []` (a complete literal `x₂`, no terminator); `decodeCnf ([T,T,F,F] ++ [T,F,F]) = [[(T,0)]]`. A truncated literal therefore loses its whole open clause: `decodeCnf ([T,T,F] ++ [T,F,T,T]) = []`. |
| "Everything after the last clause terminator is ignored" | True as worded, but easy to misread. A clause terminator is *any* `false` read at a token boundary. **A stray `false` appended to a well-formed code is not ignored: it is an empty clause.** `decodeCnf ([T,T,F,F] ++ [F]) = [[(T,0)], []]`, and scratch `stray_false_flips`: `[T,T,F,F] ∈ CnfSat` but `[T,T,F,F] ++ [F] ∉ CnfSat`. Trailing bits containing no token-boundary `false` are ignored (`[T,T,F,F] ++ [T,T,T,T,T] ↦ [[(T,0)]]`). The same phenomenon was found for `CircuitSat`. No theorem is affected; the prose should say it. |
| Every bitstring is in or out by the decoded formula; in particular `[] ∈ CnfSat` and `[] ∈ ThreeSat` | Confirmed (`nil_mem_cnfSat`, `nil_mem_threeSat`): the empty string decodes to the empty formula. Also `[false] ∉ CnfSat` (one empty clause). Harmless. |
| `ThreeSat` is "at most three literals per clause", judged on the decoded formula | See the remark below. A wide clause that is never closed does not count: scratch `wide_unclosed` (a unit clause followed by four unclosed literals is in `ThreeSat`), and `wide_closed` (one more `false` closes the clause; the string stays in `CnfSat` and leaves `ThreeSat`). Consistent with the definition; stated in the docstring. |
| Clauses of width 0, 1, 2 are allowed in `ThreeSat`; so are repeated literals and tautological clauses | Follows from "at most 3". |
| Assignments in `cnfSat_iff_list` are bitstrings of length at most `|w|`, read with default `false` | Correct, because every variable of `decodeCnf w` is below `|w|` (`decode_var_lt`). |

Density by evaluation (exploration, not proof): of the strings of length
0, 1, …, 10 the numbers in `CnfSat` are 1, 1, 2, 4, 8, 14, 26, 50, 92, 172,
320, and the same numbers are in `ThreeSat` (no four-literal clause fits in
ten bits).

**Remark on "at most 3" versus "exactly 3" (not formalized).** Textbooks
differ. Karp (1972) and many later texts take at most three literals; Garey
and Johnson and Sipser take exactly three, Sipser allowing a repeated literal;
some texts require three distinct variables. NP-completeness of the
at-most-3 version is a standard form of the result, and it is the form the
Tseitin transformation gives directly. If repeated literals are allowed, as
here, the exactly-3 version follows by a simple further reduction: repeat a
literal in each clause of width 1 or 2, and replace an empty clause by
`(x ∨ x ∨ x) ∧ (¬x ∨ ¬x ∨ ¬x)`. If three distinct variables are required one
needs fresh variables, the usual seven- or eight-clause gadget. Neither is
proved in the file, and the file and the documents say so. No defect; the
phrase "3-SAT" must keep the gloss "at most three literals".

**Hand-built instances** (kernel-checked in scratch; raw strings, `T`/`F`
for `true`/`false`):

| Formula | Code | Result |
| --- | --- | --- |
| `(x₀ ∨ ¬x₁) ∧ x₁` | `TTF TFTF F TTTF F` | `encodeCnf` gives this string and `decodeCnf` returns the formula (`rfl` and `decide`); in `CnfSat` and in `ThreeSat` |
| `x₀ ∧ ¬x₀` | `TTFF TFFF` | not in `CnfSat`, not in `ThreeSat` |
| `x₀ ∨ ¬x₁ ∨ x₂ ∨ ¬x₃` | `encodeCnf …` | in `CnfSat`, not in `ThreeSat` |
| `(x₀ ∨ ¬x₁ ∨ x₂) ∧ x₅ ∧ (¬x₀ ∨ ¬x₂)` | `encodeCnf …` | in `ThreeSat` |
| `(x₀ ∨ ¬x₀) ∧ (x₀ ∨ ¬x₀) ∧ (x₁ ∨ x₁)` | `encodeCnf …` | in `ThreeSat` |

Judgement: `CnfSat` is the satisfiability problem for CNF formulas and
`ThreeSat` the one for CNF formulas of width at most three, each in a total,
self-delimiting, unary-index encoding with error cases resolved by
convention. Calling them SAT (more exactly CNF-SAT) and 3-SAT is fair
provided the conventions above are stated. "SAT" in the sense of
satisfiability of arbitrary propositional formulas (not in CNF) is not
treated.

### A3. Is hardness genuine?

**Statement.** `NPHard CnfSat` is `∀ A, InNP A → PolyTimeReducible A CnfSat`.
It is `npHard_of_reducible npHard_circuitSat circuitSat_reducible_cnfSat`,
i.e. transitivity through the audited `npHard_circuitSat`.

**The reduction function is a fixed string transformation.**

```lean
def tsRed (w : List Bool) : List Bool := absF (Universal.trRun tsδ tsFin tsStart w) 0 0
```

`tsδ`, `tsFin`, `tsStart` are a finite-state transducer with state type
`Bool × Bool × Bool × TsPh` (five phases), given by pattern matching;
`absF` is a structurally recursive interpreter of seven instructions with two
counters. `tsRed` is a plain (compiled) `def`. In scratch,
`#print axioms CnfS.tsRed` reports **no axioms**, and a transitive scan of the
constants it uses finds no `Classical.choice` and no `Language`; the project
constants are `absF`, `trRun`, `tsδ`, `tsFin`, `tsStart`, `tsEndI`, `tsGateS`,
`tsTailI`, `tsAliasI`, `tsCnfI`, `tsClI`, `tsLitI`, `tsIxI`, the two
inductive types and matchers. It does not mention membership in any language.

**Polynomial time.** `tsRed_computable` composes
`Universal.transducerComputable` (generic, earlier audited file) with

```text
CnfS.absComputable : Nonempty (TM2ComputableInPolyTime id id fun l => CnfS.absF l 0 0)
```

which is unconditional. `absMachine` has an explicit program `absProg` (a
plain `def` by pattern matching on eight labels) and time bound
`(n + 1)(2n + 5)`. `Classical.choice` enters `absRevComputable` only through
`h.some`, the choice of a *run witness* for a fixed machine and input from a
proof that one exists; no program, table or time polynomial depends on the
input.

**Correctness is stated for all gate lists and matches `CircuitSat`.**

```text
CnfS.tseitin_sat : ∀ (gs : List CSat.RGate),
  CnfS.Satisfiable (CnfS.tseitin gs) ↔ ∃ y, (CSat.runGates gs y []).headD false = true
CnfS.tseitin_width : ∀ (gs : List CSat.RGate), ∀ c ∈ CnfS.tseitin gs, c.length ≤ 3
CnfS.ts_red : ∀ (w : List Bool),
  CnfS.absF (Universal.trRun CnfS.tsδ CnfS.tsFin CnfS.tsStart w) 0 0 =
    CnfS.encodeCnf (CnfS.tseitin (CSat.parse w))
```

`CircuitSat = {w | ∃ y, CSat.evalCode w y = true}` and
`CSat.evalCode w y = (CSat.runGates (CSat.parse w) y []).headD false`, so the
right-hand side of `tseitin_sat` at `gs = CSat.parse w` is membership of `w`
in `CircuitSat` verbatim; `tsRed_mem` closes by `rfl` after rewriting. There
is no side condition on `gs`: all eight opcodes, input gates anywhere,
dangling references.

- Empty gate list: `tseitin [] = [[(true, 0)], [(false, 0)]]` (`rfl`), the
  unsatisfiable `x₀ ∧ ¬x₀`; `tsRed [] = TTFF TFFF` (`decide`); and
  `[] ∉ CircuitSat` follows through `tsRed_mem` (scratch). Agrees with
  `evalCode`, which returns `false` on the empty gate list.
- Dangling references: wire `j` is variable `3j + 3`, and a reference `a` at
  gate `i` is aliased to variable `3 (i - a)` with truncated subtraction, so a
  reference before the first wire is variable `0`, forced false by the last
  clause. This matches `v.getD a false`. Checked on `tseitin [NOT 5]` by
  `rfl`; the general case is `tseitin_sat`.
- Input gates get no gate clause, so their variable is free: the witness `y`
  and the assignment correspond.

**3-SAT hardness** uses the same function: `tsRed_mem_three` adds
`tseitin_width`.

**Membership in NP.** `inNP_cnfSat := inNP_of_reducible
cnfSat_reducible_circuitSat inNP_circuitSat`. This is legitimate:

- `inNP_of_reducible : PolyTimeReducible A B → InNP B → InNP A` is the general
  pull-back lemma of `Closure.lean`.
- `inNP_circuitSat` is proved in `CircuitSat.lean` from an evaluator machine
  (`CSat.evalComputable`) and the witness bound `CSat.circuitSat_iff`.
  `CircuitSat.lean` is imported by `CnfSat.lean`, so it cannot depend on it;
  there is no circularity.
- The reduction `ccRed w = absF (trRun ccδ ccFin ccStart (none^|w| ++ w.map some)) 0 0`
  is again a plain `def` with no axioms and no `Decidable.decide` on a
  proposition. Its correctness is an equation of Boolean values for every
  `y`, not a statement about membership:

  ```text
  CnfS.cc_eval : ∀ (w y : List Bool),
    CSat.evalCode (ccRed-expression w) y = CnfS.cnfEval (fun v => y.getD v false) (CnfS.decodeCnf w)
  ```

  `cc_mem` then needs `decode_var_lt` (every variable index is below `|w|`)
  to turn an arbitrary assignment into a list of `|w|` bits.

`inNP_threeSat` is `inNP_inf` applied to `inP_width3` (a five-state counter
automaton, via the generic transducer theorem) and `inNP_cnfSat`, using
`threeSat_eq`, which holds by `rfl`.

**Consistency.** `CnfSat ≠ 0`, `≠ ⊤`, `ThreeSat ≠ 0`, `≠ ⊤` are proved from
concrete instances, as an NP-hard language must satisfy
(`not_npHard_empty`, `not_npHard_univ`).

### A4. Holes and tricks

Search of `CnfSat.lean` for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `ofReduceBool`,
`trustCompiler`, `macro`, `elab`, `syntax`, `notation`, `infix`, `run_cmd`,
`#eval`, `partial`, `decreasing_by`, `termination_by`, `attribute`,
`private`, `local`, `irreducible`, `csimp`, `Classical`, `choose`,
`classical` (tactic), `import all`: **no occurrence** (the word "classical"
in the docstring aside). All recursive definitions are structural.

- Attribute: only `@[expose]` on the single `public section`.
- Instances: four `Fintype` instances (`AbsI`, `AbsStk`, `AbsLbl`, `TsPh`),
  each an explicit list; four `deriving DecidableEq`.
- `noncomputable`: only `absMachine` (through the `Fintype` fields of
  `FinTM2`, as in earlier files). Every function that produces data from the
  input (`toks`, `grp`, `decodeCnf`, `absF`, `tseitin`, `tsRed`, `ccRed`,
  `wStep`) is a compiled `def`.
- `decide`: in `absProg` (equality of a register with a constant
  instruction), in the width predicates (`c.length ≤ 3`, `c.val < 4`). Never
  on a proposition about a language.
- Imports: `public import` of `CircuitSat` and `Closure`, `import
  Mathlib.Tactic`.

### A5. Recompilation and evidence

```sh
cd formalization && ./lakew env lean PvsNpCertificates/CnfSat.lean
```

Exit 0, about 9 seconds, no warnings, 29 lines, **identical to
`replay-CnfSat.txt`** (`diff` empty). Axioms: `propext`, `Classical.choice`,
`Quot.sound` or a subset; `CnfS.cnfSat_ne_zero` and
`CnfS.unterminated_mem_cnfSat` use none.

| Theorem named in the documents or the docstring | `#print axioms` line |
| --- | --- |
| `cnfSat_npComplete`, `pEqNP_iff_inP_cnfSat`, `threeSat_npComplete`, `pEqNP_iff_inP_threeSat` | yes |
| `inNP_cnfSat`, `npHard_cnfSat`, `inNP_threeSat`, `npHard_threeSat` | yes |
| `circuitSat_reducible_cnfSat`, `circuitSat_reducible_threeSat`, `cnfSat_reducible_circuitSat`, `inP_width3` | yes |
| `CnfS.decodeCnf_encodeCnf`, `CnfS.encodeCnf_mem_cnfSat`, `CnfS.encodeCnf_mem_threeSat`, `CnfS.cnfSat_iff_list` | yes |
| `CnfS.cnfSat_ne_zero`, `CnfS.cnfSat_ne_top`, `CnfS.threeSat_ne_zero`, `CnfS.threeSat_ne_top`, `CnfS.wide_notMem_threeSat`, `CnfS.unterminated_mem_cnfSat` | yes |
| `CnfS.absComputable`, `CnfS.tseitin_sat`, `CnfS.tseitin_width`, `CnfS.ts_red`, `CnfS.cc_eval`, `CnfS.decode_var_lt`, `CnfS.cc_mem` | yes |
| `threeSat_eq` | **no** (scratch: `propext`, `Classical.choice`, `Quot.sound`, which come from the lattice instance on `Language`; the proof is `rfl`) |

`threeSat_eq` is used by `inNP_threeSat`, so its axioms are covered
transitively.

### A6. Documentation

**Module docstring of `CnfSat.lean`.** Accurate on the headline theorems, the
semantics, the code format, the Tseitin variable numbering, the two clauses
per alias, the empty gate list, the quadratic counter machine, the padding
with `|w|` marks, the width automaton, and the rejected alternatives. Two
imprecisions:

1. "Whatever follows the last clause-closing `false` is ignored" should be
   followed by: "A `false` at a token boundary always closes a clause, so a
   stray `false` after a well-formed code adds an empty clause and makes the
   formula unsatisfiable."
2. "a string consisting of unclosed literals decodes to the empty formula and
   is in both languages (`CnfS.unterminated_mem_cnfSat`)": true, but the
   cited lemma proves membership in `CnfSat` only. Either drop "both" or add
   the `ThreeSat` conjunct to the lemma.

**`docs/PROGRESS.md`, section "SAT and 3-SAT are NP-complete (Lean)".**

| Sentence | Verdict | Replacement |
| --- | --- | --- |
| Heading "SAT and 3-SAT are NP-complete (Lean)" | acceptable; "SAT" here is CNF-SAT | "CNF-SAT and 3-SAT are NP-complete (Lean)" |
| "Status: **kernel-checked; headline statements confirmed by the synthesizing agent; not yet independently audited.**" | stale after this report | "Status: **kernel-checked; independently audited ([report](../research/reports/2026-12-24-sat-and-step-r1-independent-audit.md)), no defect affecting the theorems.** The tactic proofs rest on the kernel check alone." |
| "the decoder is total, ignoring everything after the last clause terminator, so every bitstring is a code (the empty string decodes to the empty, satisfiable formula)" | imprecise twice: not every bitstring is a code (`encodeCnf` is not surjective), and "ignoring" hides that a stray `false` is itself a terminator | "the decoder is total: every bitstring decodes to a formula, and a string has the same membership as the canonical code of that formula. A literal cut short by the end of the string and the literals of a final clause that is never closed are dropped. A `false` at a token boundary always closes a clause, so a stray `false` after a well-formed code adds an empty clause and makes the formula unsatisfiable. The empty string decodes to the empty, satisfiable formula." |
| "`ThreeSat` means at most three literals per clause, not exactly three." | correct | add: "Clauses of width 0 to 2 and repeated literals are allowed. The exactly-three variant is not formalized." |
| "Hardness is the Tseitin transformation from `CircuitSat`, computed by a finite-state transducer feeding one new generic two-counter machine; all its clauses have at most three literals, so the same reduction lands in 3-CNF." | correct | none |
| "Membership in NP is obtained by reducing `CnfSat` back to `CircuitSat`, not by a direct formula evaluator." | correct | none |
| "This says nothing about whether SAT is in P." | correct | none |

The line near the end of PROGRESS ("The NP-completeness results use unary
indices and total decoders; binary encodings and exactly-3-literal 3-SAT are
not formalized.") is correct.

**`docs/LEAN_VERIFICATION.md`.** The `CnfSat.lean` entry is correct. There is
**no entry for `LeftToSolveR1.lean`** (see part B).

**`docs/RESEARCH_DIRECTION.md`.** "now that SAT and 3-SAT are proved
NP-complete" is acceptable; more exact: "now that CNF-SAT and 3-SAT (at most
three literals per clause) are proved NP-complete in unary-index encodings".

**`README.md`.** The row "Composition, reductions, closure, NP-completeness"
says "(Circuit satisfiability, SAT and 3-SAT are proved NP-complete in
`CircuitSat` and `CnfSat`, in unary-index encodings.)". Correct, but it sits
in the column "What it does **not** establish" and the modules are not in the
first column. Suggested: add `CircuitSat`, `CnfSat` to the module list of
that row and move the sentence to the status column as "circuit
satisfiability, CNF-SAT and 3-SAT (at most three literals per clause) are
NP-complete, in total unary-index encodings". Separately, the row "Sanity
checks" lists "any natural hard language" as not established; that is still
true of the sanity checks themselves but reads as stale next to the row
below it. Suggested: "any language proved to be outside P that is in NP".

---

## Part B. `LeftToSolveR1.lean`

### B1. The statement and its match with upstream

```lean
theorem LTS.R1_H2_R1_H2 :
    let parse : List Bool → Bool → Option (List Bool × List Bool) :=
      List.rec (fun _ => none) (fun b t rest data =>
        if data then (rest false).map (fun r => (b :: r.1, r.2))
        else if b then rest true else some ([], t))
    ∀ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id f) →
      IsPolyTimeVerifier (fun qw =>
        decide (qw.2.head? = some false) &&
        (parse qw.2.tail false).any (fun r =>
          decide (qw.1 = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1)))
```

- **Token comparison.** The body of upstream's `def H2 : Prop :=` in
  `reductions/opg-p-vs-np.R1.H2.R1.lean` (local checkout, commit `e2100cf`)
  and the statement above, split on whitespace: 91 tokens each, identical.
  The only difference is the namespace in which `IsPolyTimeVerifier` and
  `encodeBitPair` resolve (`PvsNpCertificates.LTS` instead of
  `OMA.S_opg_p_vs_np`).
- **Elaboration check.** The upstream text of `H1`, `H2`, `H3` was pasted
  unchanged into a scratch file under `open PvsNpCertificates.LTS`. It
  elaborates, `theorem h2 : H2 := LTS.R1_H2_R1_H2` compiles, and
  `H2 = type_of% @LTS.R1_H2_R1_H2` holds by `rfl`.
- **The copied definitions.** Lines 97–121 of `LeftToSolve.lean`
  (`encodeBitsWithEnd`, `encodeBitPair`, `IsPolyTimeDecision`,
  `IsPolyTimeVerifier`, `PClass`, `NPClass`) are byte-identical to the
  corresponding lines of upstream `statements/opg-p-vs-np.lean` (`diff`
  empty). Exactly one constant of each name exists in the environment.
- No hidden hypothesis: the theorem takes no arguments; the `variable
  {G : Type}` of namespace `LTSRone` does not reach it.
- A detail of the pinned Lean: the stored type prints with `have parse := …`
  instead of `let parse := …` (Lean converts a non-dependent `let` in a
  theorem statement). The two are definitionally equal, as the `rfl` above
  confirms. It has no effect here; it is one more reason why transfer to
  upstream needs upstream's own checker.

The caveat already in PROGRESS stands: the theorem is about the local copies
under Lean v4.35.0 and this repository's Mathlib; that Mathlib's
`TM2ComputableInPolyTime`, `FinTM2` and `encodeBool` are the same in
upstream's pin was not checked; nothing was submitted upstream.

### B2. Not vacuous

- The hypothesis is satisfiable: `Turing.idComputableInPolyTime` gives
  `Nonempty (TM2ComputableInPolyTime id id (id : List Bool → List Bool))`.
- The conclusion is a genuine claim:
  `IsPolyTimeVerifier R = Nonempty (TM2ComputableInPolyTime encodeBitPair encodeBool R)`.
- The verifier is not constant. Scratch, with `R f` the function in the
  statement: `R id ([T,T,F], [F,T,T,F]) = true`,
  `R id ([T,T,F], [T,T,T,F]) = false` (wrong tag bit),
  `R id ([T,F,F], [F,T,T,F]) = false` (wrong `q`); and
  `IsPolyTimeVerifier (R id)` by the theorem.
- Scratch lemma `R_spec` proves the docstring's "in words" description, which
  the file itself does not state as a theorem:

  ```lean
  theorem R_spec (f : List Bool → List Bool) (q w : List Bool) :
      R f (q, w) = true ↔ ∃ v p, w = false :: (encodeBitsWithEnd v ++ p) ∧
        q = encodeBitsWithEnd (f v) ++ p ∧ (p ++ [true]) <+: v
  ```

  This is the same relation as upstream's `verifier_spec`.

### B3. `parse`

`LTSRone.parse` is the `List.rec` term of the statement (equal by `rfl`). It
is `noncomputable` only because the code generator does not compile
`List.rec`; it uses no axiom. `parse t false` reads `t` at a marker position,
`parse t true` at a data position. Tests by `rfl`:

| Input (mode `false`) | Result |
| --- | --- |
| `[]` | `none` |
| `[F]` | `some ([], [])` |
| `[T]`, `[T,T]`, `[T,T,T]` | `none` (no terminator) |
| `[T,T,F]` | `some ([T], [])` |
| `[T,F,F]` | `some ([F], [])` |
| `[T,F,T,T,F,T,F,T]` | `some ([F,T], [T,F,T])` |
| `[F,T,T,T]` | `some ([], [T,T,T])` (the rest is returned verbatim) |
| `encodeBitsWithEnd [T,F,T] ++ [F,F]` | `some ([T,F,T], [F,F])` |

The file proves `parse_sound` (a successful parse inverts the code). The
converse `parse (encodeBitsWithEnd v ++ p) false = some (v, p)` is not in the
file; it is proved in scratch (`parse_complete`, no axioms), giving
`parse t false = some (v, p) ↔ t = encodeBitsWithEnd v ++ p`. The docstring's
description of `parse` is correct.

### B4. The pipeline

Statements read (not the tactic bodies):

```text
zipComputable : ∀ {G} [Fintype G] (t : G) (d : G → Bool),
  Nonempty (TM2ComputableInPolyTime id id (zipFun d))
partComputable : ∀ {G} [Fintype G] (t : G) (d : G → Bool),
  Nonempty (TM2ComputableInPolyTime id id (partFun d))
parse_sound : ∀ t v p, (parse t false = some (v, p) → t = encodeBitsWithEnd v ++ p) ∧
  (parse t true = some (v, p) → true :: t = encodeBitsWithEnd v ++ p)
A_eq : ∀ q w, Afun (q, w) = (decide (w.head? = some false) && (parse w.tail false).isSome)
B_good : ∀ f q v p, Bfun f (q, false :: (encodeBitsWithEnd v ++ p)) =
  decide (encodeBitsWithEnd (f v) ++ p ≠ q)
C_good : ∀ q v p, Cfun (q, false :: (encodeBitsWithEnd v ++ p)) = !decide (p ++ [true] <+: v)
verifier_eq : ∀ f qw, (the verifier of the statement) qw = (Afun qw && (!Bfun f qw && !Cfun qw))
```

with `zipFun d y = (zipPad (y.filter d) (y.filter (¬d))).reverse` and
`partFun d y = y.filter d ++ y.filter (¬d)`. This is the pipeline the
docstring describes: a well-formedness test `A`, an inequality test `B` that
applies `f` through `pairMapComputableInPolyTime`, a prefix test `C`,
combined by `bothComputableInPolyTime`. `B_good` and `C_good` describe `B`
and `C` only on well-formed certificates; `verifier_eq` handles ill-formed
ones through `A` (when `A` is false the conjunction is false whatever `B` and
`C` return). That case split is correct. The time bounds `4n + 3` and
`3n + 3` are the polynomials in `zipComputable` and `partComputable`.

`f` enters only through the hypothesis, used once in `B_computable`
(`TM2ComputableInPolyTime id id f` is read as
`TM2ComputableInPolyTime encodeBits encodeBits f`, a definitional unfolding).

### B5. Holes and tricks

The same search as in A4: **no occurrence** of any listed keyword.

- Attribute: only `@[expose]` on the `public section`.
- Instances: five `Fintype` instances (`ZpK`, `ZpL`, `PtK`, `PtL`, `Ph`),
  explicit lists; five `deriving DecidableEq`.
- `noncomputable`: `parse` (see B3), `zpMachine`, `ptMachine` (through
  `Fintype` fields). The programs `zpProg`, `ptProg` are plain `def`s by
  pattern matching on labels, parametric in a default symbol `t` and a
  predicate `d`. `Afun`, `Bfun`, `Cfun`, `zipFun`, `partFun`, the transducers
  are compiled `def`s.
- `Classical.choice` enters through `h.some` in `zipComputable` and
  `partComputable` (run witness for a fixed machine and input) and through
  the imported combinators. No machine depends on the input by choice. The
  machine for the verifier depends on `f` only through the machine supplied
  by the hypothesis, which is what the statement says.
- `decide`: in the statement itself and in the predicates `neP`, `pfP`.

### B6. Recompilation and evidence

```sh
cd formalization && ./lakew env lean PvsNpCertificates/LeftToSolveR1.lean
```

Exit 0, about 7 seconds, no warnings, one line,
`'PvsNpCertificates.LTS.R1_H2_R1_H2' depends on axioms: [propext, Classical.choice, Quot.sound]`,
**identical to `replay-LeftToSolveR1.txt`**.

### B7. The upstream reduction, factually

Read from the local upstream checkout at commit `e2100cf`; nothing compiled.

- `statements/opg-p-vs-np.lean`: `theorem main : PClass ≠ NPClass := by sorry`.
- `reductions/opg-p-vs-np.R1.lean` (credited upstream to @Oceanswave):
  `main : H1 → H2 → (statement of main)`, where
  - `R1.H2` says: there are `d`, a polynomial-time verifier `R` accepting only
    witnesses of length exactly `|x|^d + d`, and the language `L` it defines,
    with `L` **not** decidable in polynomial time. This is an exhibited
    language in NP outside P, i.e. P ≠ NP in a normal form.
  - `R1.H1` says that `R1.H2` implies `PClass ≠ NPClass`. A proof file
    `proofs/opg-p-vs-np.R1.H1.lean` exists in the checkout.
- `reductions/opg-p-vs-np.R1.H2.R1.lean` (credited upstream to @Eloitor):
  `main : H1 → H2 → H3 → R1.H2`, where
  - **`H1`** (hypothesis `opg-p-vs-np.R1.H2.R1.H1`): there is a
    polynomial-time, length-preserving `f : List Bool → List Bool` such that
    for every polynomial-time `g` some `v` has `f (g (f v)) ≠ f v`. In words:
    a length-preserving function that no polynomial-time algorithm inverts on
    its whole image (worst-case one-wayness; no injectivity, no average-case
    hardness). **No proof file exists in the checkout, committed or not.** By the two `main`
    theorems, `H1` together with `H2`, `H3` and `R1.H1` implies
    `PClass ≠ NPClass`. So `H1` is at least as strong as the main statement
    once the other steps are proved; it is open. (The converse, that P ≠ NP
    gives such an `f`, is the standard equivalence with worst-case one-way
    functions; I did not check it for this length-preserving form.)
  - **`H2`** (this step): the verifier compilation statement of B1. No proof
    file in the committed tree at `e2100cf`.
  - **`H3`**: for every polynomial-time decider `D`, the function
    `y ↦ (p ↦ p ++ [D (encodeBitPair (y, p))])^[|y|] []` is polynomial-time
    (prefix search with `|y|` calls). A proof file
    `proofs/opg-p-vs-np.R1.H2.R1.H3.lean` exists in the checkout (credited
    there to @para1lel).
  - The upstream file also proves, without hypotheses, `pair_length`,
    `pair_injective`, `parse_iff`, `verifier_spec` (from `H2`),
    `search_correct` and `main`.

So within this chain, `H2` and `H3` are machine-construction facts, `R1.H1`
is a short logical step, and all the mathematical difficulty is in `H1`.
Proving `H2` removes one routine obligation; it does not reduce the
difficulty of what remains. Whether upstream's site lists `H2` as unproved
was not checked here (no network); the committed tree has no proof file for
it.

The working tree of that checkout also holds two **untracked, uncommitted**
files, `proofs/opg-p-vs-np.R1.H2.R1.H2.lean` (3558 lines, ending in
`theorem OMA.solution : OMA.R_opg_p_vs_np_R1_H2_R1.H2`) and
`proofs/opg-p-vs-np.R3.H3.lean`. They look like self-contained ports of this
repository's proofs into upstream's submission format. They are not part of
upstream, are outside the scope of this audit, and were neither read beyond
the header nor compiled. A keyword search of the first for `sorry`, `admit`,
`axiom`, `native_decide` found nothing. If one is submitted, upstream's
checker, not this audit, decides whether it is accepted.

### B8. Documentation

**`docs/PROGRESS.md`**, paragraph on `LeftToSolveR1.lean`:

| Sentence | Verdict | Replacement |
| --- | --- | --- |
| "proves `LTS.R1_H2_R1_H2`, the statement of step `opg-p-vs-np.R1.H2.R1.H2` of another upstream reduction (also listed as unproved upstream on 2026-12-24)" | correct as far as checked (statement identical; no proof file in the committed tree of the upstream checkout of that date) | none |
| "a specific parse-and-compare verifier built from a polynomial-time function is itself polynomial-time" | correct | none |
| "Like `R3_H3` it is a machine-construction fact for the local copies of the definitions, not progress on the problem; the same reduction has a genuinely open hypothesis." | correct but weaker than the facts | "Like `R3_H3` it is a machine-construction fact for the local copies of the definitions, not progress on the problem. That reduction derives an exhibited NP language outside P (step `R1.H2`, a normal form of P ≠ NP) from three hypotheses. `H3` (iterating a polynomial-time decider on growing prefixes) has a proof file upstream; `H2` is the step proved here; `H1` asserts a polynomial-time, length-preserving function that no polynomial-time algorithm inverts on its image. `H1` has no proof upstream and, given the other steps, implies P ≠ NP, so it carries the whole difficulty of the problem." |
| "Not independently audited." | stale after this report | "Independently audited ([report](../research/reports/2026-12-24-sat-and-step-r1-independent-audit.md)): the statement equals upstream's `H2` token for token and is not vacuous; no defect found." |

**`docs/LEAN_VERIFICATION.md`** has no entry for `LeftToSolveR1.lean`. Add:
"[`LeftToSolveR1.lean`](../formalization/PvsNpCertificates/LeftToSolveR1.lean):
`LTS.R1_H2_R1_H2`, for the local copy (`LTS`) of the Left to Solve
definitions."

**Module docstring of `LeftToSolveR1.lean`.** Accurate. "It relativizes" is
an unformalized remark and reads as such. One addition would help: the "in
words" description is not a theorem of the file (it is `R_spec` in the
appendix here).

---

## Defects, by severity

| # | Severity | Defect | Action |
| --- | --- | --- | --- |
| 1 | low (prose) | PROGRESS says the decoder ignores "everything after the last clause terminator, so every bitstring is a code". A stray `false` is itself a terminator and flips a satisfiable code to unsatisfiable; and not every bitstring is a code | replacement in A6; add the same sentence to the `CnfSat.lean` docstring |
| 2 | low (prose) | PROGRESS understates the upstream reduction: the remaining hypothesis `H1` is not merely "genuinely open", it implies P ≠ NP given the other steps | replacement in B8 |
| 3 | low (bookkeeping) | `docs/LEAN_VERIFICATION.md` has no entry for `LeftToSolveR1.lean` | add the line in B8 |
| 4 | low (bookkeeping) | `threeSat_eq` has no `#print axioms` line | add one line; regenerate the replay file |
| 5 | low (prose) | Two status lines in PROGRESS ("not yet independently audited", "Not independently audited") are stale after this report | replacements in A6, B8 |
| 6 | note | `CnfSat.lean` docstring cites `unterminated_mem_cnfSat` for membership in "both languages"; the lemma covers `CnfSat` only | reword or extend the lemma |
| 7 | note | README: the SAT sentence sits in the "does not establish" column and the modules `CircuitSat`, `CnfSat` are not named in the first column | suggestion in A6 |
| 8 | note | The "in words" description of the `R1.H2.R1.H2` verifier and the completeness of `parse` are not theorems of the file | optional: add `parse_complete` and `R_spec` from the appendix |

No defect affects the truth of any theorem in either file. I found no
high- or medium-severity defect.

## Unresolved steps and next obligations

- Exactly-three-literal 3-SAT. Next obligation: a reduction
  `PolyTimeReducible ThreeSat Exact3Sat` that repeats a literal in short
  clauses and replaces an empty clause by `(x ∨ x ∨ x) ∧ (¬x ∨ ¬x ∨ ¬x)`.
- Binary-index encodings of formulas and circuits.
- Satisfiability of arbitrary propositional formulas (not in CNF).
- A theorem in the repository stating what an arbitrary string means:
  `w ∈ CnfSat ↔ encodeCnf (decodeCnf w) ∈ CnfSat` (scratch `mem_iff_canon`).
- Transfer of `LTS.R1_H2_R1_H2` to upstream: only upstream's checker (Lean
  v4.33.1, its Mathlib) can establish it. Submission is a decision for the
  maintainer.
- Upstream `H1` of the reduction `R1.H2.R1` is open and is as hard as the
  problem.

## Residual trust assumptions

- The Lean 4.35.0 kernel, the pinned Mathlib, and the three standard axioms.
- That `InP`, `InNP`, `PolyTimeReducible`, `CircuitSat` are the intended
  notions (earlier audits; not re-examined).
- That the built `.olean` files of the imports correspond to their sources
  (I recompiled the two audited files only, against the existing build).
- Tactic bodies were not read; soundness of the proofs rests on the kernel.
- The judgement that the languages are fairly named is a written judgement,
  supported by section A2 but not a theorem.
- The upstream facts of B7 describe a local checkout at one commit.

## Appendix: scratch files (not in the repository)

Compiled with `cd formalization && ./lakew env lean <file>` in a scratch
directory; all exit 0. `T`, `F` abbreviate `true`, `false`. Statements only
where the proof is one line; full proofs for the lemmas proposed for
inclusion.

```lean
import PvsNpCertificates.CnfSat
import Mathlib.Tactic
open PvsNpCertificates PvsNpCertificates.CnfS

theorem encodeCnf_injective : Function.Injective encodeCnf :=
  Function.LeftInverse.injective decodeCnf_encodeCnf                -- propext, Quot.sound
theorem mem_iff_canon (w : List Bool) : w ∈ CnfSat ↔ encodeCnf (decodeCnf w) ∈ CnfSat := by
  rw [encodeCnf_mem_cnfSat]; rfl
theorem mem3_iff_canon (w : List Bool) : w ∈ ThreeSat ↔ encodeCnf (decodeCnf w) ∈ ThreeSat := by
  rw [encodeCnf_mem_threeSat]; rfl
theorem cnfEval_iff (σ : ℕ → Bool) (f : Cnf) :
    cnfEval σ f = true ↔ ∀ c ∈ f, ∃ l ∈ c, σ l.2 = l.1 := by
  simp [cnfEval, clauseEval, litEval]

example : encodeCnf [[(T, 0), (F, 1)], [(T, 1)]] = [T,T,F, T,F,T,F, F, T,T,T,F, F] := rfl
example : decodeCnf [T,T,F, T,F,T,F, F, T,T,T,F, F] = [[(T, 0), (F, 1)], [(T, 1)]] := by decide
theorem ex1 : [T,T,F, T,F,T,F, F, T,T,T,F, F] ∈ CnfSat := ⟨fun _ => true, rfl⟩
theorem ex1' : [T,T,F, T,F,T,F, F, T,T,T,F, F] ∈ ThreeSat := ⟨by decide, fun _ => true, rfl⟩
theorem ex2 : [T,T,F,F, T,F,F,F] ∉ CnfSat := by
  rintro ⟨σ, hσ⟩
  have h : cnfEval σ [[(T, 0)], [(F, 0)]] = true := hσ
  revert h; unfold cnfEval clauseEval litEval; cases σ 0 <;> simp

example : decodeCnf [F] = [[]] := rfl
example : decodeCnf [T] = [] := rfl
example : decodeCnf [T,T] = [] := rfl
example : decodeCnf [T,T,T,T] = [] := rfl
example : decodeCnf [T,T,T,T,F] = [] := rfl
example : decodeCnf ([T,T,F,F] ++ [T,F,F]) = [[(T,0)]] := rfl
example : decodeCnf ([T,T,F] ++ [T,F,T,T]) = [] := rfl
example : decodeCnf ([T,T,F,F] ++ [F]) = [[(T,0)],[]] := rfl
example : decodeCnf ([T,T,F,F] ++ [T,T,T,T,T]) = [[(T,0)]] := rfl
theorem stray_false_flips : [T,T,F,F] ∈ CnfSat ∧ [T,T,F,F] ++ [F] ∉ CnfSat := by
  refine ⟨⟨fun _ => true, rfl⟩, ?_⟩
  rintro ⟨σ, hσ⟩
  have h : cnfEval σ [[(T,0)],[]] = true := hσ
  simp [cnfEval, clauseEval] at h
theorem wide_unclosed :
    [T,T,F,F] ++ (encLit (T,1) ++ encLit (T,2) ++ encLit (T,3) ++ encLit (T,4)) ∈ ThreeSat :=
  ⟨by decide, fun _ => true, rfl⟩

example : tseitin [] = [[(T, 0)], [(F, 0)]] := rfl
example : tsRed [] = [T,T,F,F, T,F,F,F] := by decide
example : ([] : List Bool) ∉ CircuitSat := by rw [tsRed_mem]; exact ex2
```

```lean
import PvsNpCertificates.LeftToSolveR1
import Mathlib.Tactic
open PvsNpCertificates LTSRone LTS

theorem parse_complete (v p : List Bool) :
    parse (encodeBitsWithEnd v ++ p) false = some (v, p) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    show parse (true :: b :: (encodeBitsWithEnd v ++ p)) false = _
    rw [parse_true_cons, parse_cons_true, ih]; rfl

theorem parse_iff (t v p : List Bool) :
    parse t false = some (v, p) ↔ t = encodeBitsWithEnd v ++ p :=
  ⟨(parse_sound t v p).1, fun h => h ▸ parse_complete v p⟩            -- no axioms

noncomputable def R (f : List Bool → List Bool) (qw : List Bool × List Bool) : Bool :=
  decide (qw.2.head? = some false) &&
    (parse qw.2.tail false).any (fun r =>
      decide (qw.1 = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))

theorem R_spec (f : List Bool → List Bool) (q w : List Bool) :
    R f (q, w) = true ↔ ∃ v p, w = false :: (encodeBitsWithEnd v ++ p) ∧
      q = encodeBitsWithEnd (f v) ++ p ∧ (p ++ [true]) <+: v := by
  constructor
  · intro h
    simp only [R, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hh, ha⟩ := h
    cases w with
    | nil => simp at hh
    | cons a t =>
      have ha' : a = false := by simpa using hh
      subst ha'
      cases hp : parse t false with
      | none => simp [hp] at ha
      | some r =>
        obtain ⟨v, p⟩ := r
        simp [hp] at ha
        exact ⟨v, p, by rw [(parse_iff t v p).1 hp], ha.1, ha.2⟩
  · rintro ⟨v, p, rfl, rfl, hp⟩
    simp [R, parse_complete, encodeBitPair, hp]                        -- propext, Quot.sound

theorem id_ok : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id id) :=
  ⟨Turing.idComputableInPolyTime _⟩
theorem R_id_verifier : IsPolyTimeVerifier (R id) := LTS.R1_H2_R1_H2 id id_ok
theorem R_id_true : R id ([T, T, F], [F, T, T, F]) = true := by
  rw [R_spec]; exact ⟨[T], [], rfl, rfl, by simp⟩
theorem R_id_false : R id ([T, T, F], [T, T, T, F]) = false := by
  rw [Bool.eq_false_iff, Ne, R_spec]; rintro ⟨v, p, h, -⟩; cases h
```

The third scratch file is the upstream text of `def H1`, `def H2`, `def H3`
(extracted mechanically, unchanged) under `open PvsNpCertificates.LTS`,
followed by `theorem h2 : H2 := PvsNpCertificates.LTS.R1_H2_R1_H2` and
`theorem h2_def : H2 = (type_of% @PvsNpCertificates.LTS.R1_H2_R1_H2) := rfl`.
The density figures of A2 come from `#eval` of a brute-force search and are
exploration, not proof.
