# Step `opg-p-vs-np.R3.H1` of Left to Solve: is the formal statement the open problem?

Date: 2026-12-30. Agent report of a read-only analysis, with a re-check by the coordinating session
(section 7). Nothing was leased, posted, noted or submitted upstream.

## In plain language

On the public site Left to Solve, the reduction `R3` of the problem `opg-p-vs-np` (posted upstream by
`@zxcipo753`, pull request 286412) derives P ≠ NP from three steps.
Two of them are proved and merged upstream: `H2` by another contributor, and `H3` by this project
(see [`docs/PROGRESS.md`](../../docs/PROGRESS.md)).
The third step, `H1`, is the only one left.

This report asks one question: can `H1`, exactly as it is written in Lean, be settled for a formal reason?
That would be a degenerate case that makes it true for free, or a slip that makes it false as written,
which is what happened with step `R7.H3` of another reduction
(see [`research/upstream/README.md`](../upstream/README.md)).

The answer is no.
`H1` says that some problem whose solutions can be checked in exponential time cannot be solved in exponential
time. That is the open problem EXP ≠ NEXP, which is at least as hard as P ≠ NP itself.
So the reduction `R3` cannot be completed by anything short of solving an open problem, and this report
contains no attempt to do so.

Verification level: the unfolding of the statement and the degenerate cases are **kernel-checked** in three
scratch files for the upstream toolchain (section 2); the identification of the two formal classes with the
textbook classes EXP and NEXP is a **written argument, not formalized**; the survey in section 3 is from the
literature, with items quoted from memory marked as such.

## 0. Verdict

`H1`, as formalized, is a faithful statement of **NEXP ⊄ EXP** (equivalently EXP ≠ NEXP), an open problem.
I found no loophole in either direction: nothing that makes it provable for a trivial reason, nothing that
makes it false as written.
This file contains **no proof and no refutation of `H1`**.

How sure: high, about 95 %.
The unfolding of the statement and every degenerate case that can be settled in Lean were compiled (section 2).
What is not machine-checked is the identification of the two formal classes with the textbook ones.
It rests on the standard simulations between multi-stack and multi-tape machines and on the certificate
characterization of NEXP, which are formalized neither in Mathlib nor in the repository.

## 1. The statement unfolded

### 1.1 Where it lives

- `reductions/opg-p-vs-np.R3.lean`, module `OMAReductions.R_opg_p_vs_np_R3`, importing
  `OMAStatements.S_opg_p_vs_np` (generated from `statements/opg-p-vs-np.lean`).
  The local copies have the same git blob ids as upstream `main` today
  (`c9762dd0…` and `ef559cc5…`).
- Toolchain `leanprover/lean4:v4.33.1`; Mathlib at `0df444a3…` inside the pinned formal-conjectures
  checkout `9097e2f9…`.
- `H2` and `H3` of the reduction have merged proofs on upstream `main`
  (`proofs/opg-p-vs-np.R3.H2.lean`, pull request 298900; `proofs/opg-p-vs-np.R3.H3.lean`, pull request 354800).
  With them, `main : H1 → H2 → H3 → PClass ≠ NPClass` leaves `H1` as the only open hypothesis of `R3`.

```lean
def H1 : Prop :=
  ∃ (L : List Bool → Bool) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTimeVerifier R ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) ∧
    L ∉ {L : List Bool → Bool | ∃ (q : Polynomial ℕ)
      (c : Turing.TM2ComputableInTime id encodeBool L), ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}
```

### 1.2 The definitions underneath (read in the pinned Mathlib source)

**Machine** (`Turing.FinTM2`, file `Mathlib/Computability/TuringMachine/Computable.lean`).
A finite set `K` of stacks with an input stack `k₀` and an output stack `k₁`, an alphabet `Γ k` per stack,
a finite set `Λ` of labels with a start label, a finite set `σ` of internal states with an initial state,
and one statement `m l` per label.
`K`, `Λ`, `σ` and `Γ k₀` carry `Fintype` instances. The other alphabets carry none (see check 9).

**Statement and step** (`Turing.TM2.Stmt`, `TM2.stepAux`, `TM2.step`).
A statement is a finite tree of `push k f`, `peek k f`, `pop k f`, `load f`, `branch f`, ending in `goto f` or `halt`.
A configuration is (label or `none`, internal state, contents of every stack).
One `step` executes the whole statement of the current label.
A configuration without label has no successor.
`pop` and `peek` on an empty stack return `none`, so the end of the input is detectable.

**Run** (`initList`, `haltList`, `TM2OutputsInTime`, `StateTransition.EvalsToInTime`).
The initial configuration has the start label, the initial internal state, the input word on `k₀`
(first letter on top) and every other stack empty.
The halting configuration for an output word has no label, **the initial internal state**, the output word on
`k₁` and **every other stack empty**.
`TM2OutputsInTime tm inp (some out) m` is: a number `steps ≤ m` with
`(flip bind tm.step)^[steps] (some (initList tm inp)) = some (haltList tm out)`.
Since the initial configuration has a label and the halting one has none, `steps` is the exact halting time
and is at least 1.

**Computability in time** (`TM2ComputableInTime ea eb f`, `TM2ComputableInPolyTime ea eb f`).
A machine, a bijection of its input alphabet with the letters of the input encoding, a bijection of its output
alphabet with the letters of the output encoding, a time function, and for every argument `a` a run from the
word `ea a` to the word `eb (f a)` in at most `time (ea a).length` steps.
The time function is applied to **the length of the encoded input**.
In the polynomial version `time` is a `Polynomial ℕ`, evaluated at that length.

**Encodings** (statement file).
`encodeBool b = [b]`.
`encodeBitsWithEnd [] = [false]`, `encodeBitsWithEnd (b :: l) = true :: b :: encodeBitsWithEnd l`,
so `x₁…xₙ` becomes `1 x₁ 1 x₂ … 1 xₙ 0`, of length `2n + 1`.
`encodeBitPair (x, w) = encodeBitsWithEnd x ++ w`, of length `2|x| + 1 + |w|`.
`IsPolyTimeVerifier R := Nonempty (TM2ComputableInPolyTime encodeBitPair encodeBool R)`.
`IsPolyTimeDecision L := Nonempty (TM2ComputableInPolyTime id encodeBool L)`.

### 1.3 `H1` in ordinary language

There are a language `L ⊆ {0,1}*`, a polynomial `p` with natural coefficients and a relation `R` on pairs of
words such that

1. **(verifier)** some multi-stack machine, started on the word `1x₁1x₂…1xₙ0·w`, halts in the canonical halting
   configuration with the single letter `R(x,w)` on its output stack after at most `t(2|x| + 1 + |w|)` steps,
   for a polynomial `t` and all `x`, `w`;
2. **(certificates)** `x ∈ L` iff some `w` with `|w| ≤ 2^{p(|x|)}` has `R(x,w)`;
3. **(no exponential-time decider)** for no polynomial `q` is there a multi-stack machine that, started on `x`,
   halts in the canonical halting configuration with the single letter `L(x)` after at most `2^{q(|x|)}` steps,
   for all `x`.

This is machine-checked: `H1_unfolded` in `opg-p-vs-np.R3.H1.reading-checks.lean` proves `H1 ↔` exactly this, with
`RunsTo tm inp out T := ∃ s ≤ T, step^s (initList tm inp) = some (haltList tm out)`.
The `time` field of `TM2ComputableInTime` disappears: clause 3 is "no machine meets the bound `2^{q(|x|)}`"
(`mem_EXPc_iff`).

### 1.4 Are the two classes NEXP and EXP?

**Excluded class = EXP.**
Write `EXPc` for the set in clause 3.
A `FinTM2` is a deterministic multi-stack machine with finite control, and a step performs a bounded number
of stack operations.
A multi-tape Turing machine simulates it with constant overhead per step (one tape per stack).
Conversely a multi-tape machine running in time `T(n)` is simulated in `O(T(n) + n)` steps (two stacks per
tape; the input already sits on a stack with its first letter on top), plus `O(T(n))` steps to empty the work
stacks and restore the initial internal state.
`c·2^{n^k} + c ≤ 2^{n^k + c'}`, and `X^k + c'` is a polynomial with natural coefficients.
So `EXPc = ⋃_k DTIME(2^{n^k})`, the textbook EXP.

**First class = NEXP.**
Write `NEXPc` for the languages given by clauses 1 and 2.
The verifier is polynomial in the length of the pair, hence exponential in `|x|` when `|w|` is near the bound.
- `NEXPc ⊆ NTIME(2^{poly})`: guess `w` of length at most `2^{p(n)}`, run the verifier, time
  `t(2n + 1 + 2^{p(n)}) = 2^{O(p(n))}`.
- `NTIME(2^{n^k}) ⊆ NEXPc`: let `w` be the sequence of nondeterministic choices and let `R(x,w)` say
  "the machine accepts `x` along `w` within `|w|` steps". This is computable in time polynomial in `|x| + |w|`,
  and `p = X^k + c`.

This is the usual certificate definition of NEXP, the analogue of `NPClass` with exponentially long
certificates, as the docstring of the reduction says.
(Wikipedia's "NEXPTIME" article states the variant with a verifier of running time `2^{p(|x|)}` and witnesses of
length `2^{q(|x|)}`; the two are equivalent by padding the witness.)

So `H1` reads `NEXP ⊄ EXP`. Since `EXP ⊆ NEXP`, that is the same as `EXP ≠ NEXP`.

## 2. Loophole checks, with verdicts

"Lean" means: a theorem in one of the three check files of section 7 (`…reading-checks.lean`,
`…reading-regular.lean`, `…reading-finite.lean`), compiled against the modules of a clone of the upstream
repository, with axioms `propext`, `Classical.choice`, `Quot.sound` only.
"Argument" means: reasoning given here, not compiled.

| # | Possible problem | Verdict | Evidence |
|---|---|---|---|
| 1 | The time bound is about something other than input length | No. `time` is applied to `(ea a).length`: `len x` for deciders, `2·len x + 1 + len w` for verifiers | Lean: `mem_EXPc_iff`, `isPolyTimeVerifier_iff`, `length_encodeBitPair` |
| 2 | A machine may take zero steps | No. Every run has at least one step, so `1 ≤ c.time n` for all `n` | Lean: `runsTo_pos`, `one_le_time` |
| 3 | `q = 0` (bound `2^0 = 1`, "one step") lets something in, or breaks something | The slice of the excluded class with `q = 0`, and with any constant `q`, is **empty**: nothing, not even a constant language, is decided in a bounded number of steps on all inputs. Harmless, because `q` is existential inside the class | Lean: `zero_slice_empty`, `const_slice_empty`, `no_bounded_time` |
| 4 | Linear time is needed to read the input; clash with small bounds | Every decider satisfies `n ≤ d · time(n) + 1`, with `d` the largest number of `pop`s in one statement, because the halting configuration requires an empty input stack. Irrelevant for the class: `q = X` already gives `2^n ≥ n + 1` | Lean: `stepAux_length`, `runsTo_linear`, `linear_floor` |
| 5 | A polynomial taking the value 0 | `q(n) = 0` asks for a one-step answer at length `n`, which is possible for bounded lengths (the automaton machine answers the empty input in one step). `p(n) = 0` allows certificates of length at most 1. Neither matters: the polynomials are chosen by whoever proves membership | Lean: `dfa_step_nil`; argument |
| 6 | The halting convention (no label, initial internal state, all other stacks empty) cannot be met by real computations, making the classes artificially small | No. A machine running any finite automaton over its input meets it in `n + 1` steps. In general the clean-up costs `O(T)` further steps | Lean: `dfa_mem_PClass`, `dfa_mem_EXP`, `dfa_verifier`; argument for the general case; the merged `H3` proof builds composite machines that meet it |
| 7 | The output encoding makes the excluded class small | No. The output is the one-letter word `[L x]`; the alphabet identification is part of the machine. The class is closed under complement by relabeling | Lean: `encodeBool b = [b]` by `rfl`, `EXPc_compl` |
| 8 | The excluded class is empty or tiny | No. It contains `PClass`, every regular language, and (merged `H3`) every exponentially padded `PClass` language | Lean: `PClass_subset_EXPc`, `dfa_mem_EXP` |
| 9 | The excluded class is too large because the machine model is not really finite | No. `K`, `Λ`, `σ` are `Fintype`s. Work-stack alphabets `Γ k` (`k ≠ k₀`) need not be finite, but only values `f v` with `v ∈ σ` are ever pushed, by finitely many `push` nodes: in every run, on every input, the letters on such a stack lie in one finite set depending only on the machine. Transition functions are arbitrary but have finite effective domains. No advice can be hidden. (If `σ` or `Λ` could be infinite, every language would be in the class and `H1` would be false; they cannot.) | Lean: `work_letters_finite` in `opg-p-vs-np.R3.H1.reading-finite.lean`; the `FinTM2` structure printed by `opg-p-vs-np.R3.H1.reading-print.lean`. Argument for the last step (restricting each alphabet to that finite set gives an equivalent machine) |
| 10 | "Time" is not the usual step count | A step runs one statement, a bounded number of stack operations. Constant factor per machine, absorbed by `2^{q}` and by polynomials | Lean: `stepAux_length`; argument |
| 11 | The certificate bound or the verifier's time is measured oddly | No. Bound `len w ≤ 2 ^ p(len x)`, with `p` evaluated at the length of `x`; verifier polynomial in `2·len x + 1 + len w`. This is the certificate form of NEXP (1.4) | Lean: the `rfl` example for `2 ^ p.eval x.length`, `length_encodeBitPair`; argument |
| 12 | Degenerate `p`, `R`, `L` give a cheap witness | No. `L` is determined by `p` and `R`. `p = 0`: three certificates, so `L ∈ P`. `R` constant or independent of `w`: `L` constant or in `P`. In general `L` is decidable by brute force in doubly exponential time, so every candidate sits between EXP and doubly exponential time, which is where the open problem lives | Argument |
| 13 | The first class is empty or contains only constants (then `H1` would be false) | No. "`x` is not empty" is in both classes | Lean: `nonconstant_in_both` |
| 14 | Parsing: `2 ^ p.eval x.length`, the bound variable `L` in the set-builder | It is `2 ^ (p (len x))`; the set-builder is the class applied to the outer `L` | Lean: `rfl` example, `H1_iff`, `H1_iff_not_subset` |
| 15 | The excluded class is not closed under the trivial modifications of EXP | Closed under complement (Lean), contains `P` (Lean), monotone in `q` (immediate). Sequential composition is in the merged `H3` proof. Finite variation, union, intersection: routine, not formalized | Lean and argument |
| 16 | `H1` is provable for a formal reason unrelated to complexity | None found. Any such proof would also prove the root statement `PClass ≠ NPClass`, by `main` and the merged `H2`, `H3`, and the root's definitions are the plain ones in the same model | Lean: the `example` at the end of `opg-p-vs-np.R3.H1.reading-checks.lean` (takes `H2`, `H3` as hypotheses) |

Not checked in Lean, and stated as such: the two simulations of 1.4, the last step of check 9, and the general
clean-up argument of check 6.

Answers to the specific questions of the task.
- Zero steps: not allowed (check 2).
- One step, `q = 0`: a machine can answer inputs of bounded length in one step, but no machine answers all
  inputs in one step, so that slice of the class is empty (check 3). It does not matter, because the class is
  the union over all `q`, and `L ∉ class` has to defeat every `q`.
- Closure: the class behaves as EXP does (check 15).

## 3. What is known about EXP versus NEXP

Textbook level. Items marked *(from memory)* or *(secondary source)* were not checked against the primary text.

- `P ⊆ NP ⊆ PSPACE ⊆ EXP ⊆ NEXP ⊆ EXPSPACE`. The hierarchy theorems give `P ≠ EXP`, `NP ≠ NEXP` and
  `PSPACE ≠ EXPSPACE`. Whether `EXP = NEXP` is open. The usual conjecture is that they differ.
- **Padding (upward translation).** `P = NP ⟹ EXP = NEXP`; this is the content of `R3`
  (Arora and Barak, *Computational Complexity: A Modern Approach*, the section on EXP and NEXP in chapter 2;
  section number 2.6.2 and theorem number 2.22 *from memory*).
  In the same way `P = NP ⟹ E = NE ⟹ EXP = NEXP`. So `EXP ≠ NEXP ⟹ E ≠ NE ⟹ P ≠ NP`.
  Neither converse is known.
- **Tally and sparse sets.** `E ≠ NE` iff `NP ∖ P` contains a tally set
  (Book, "Tally languages and complexity classes", Information and Control 26, 1974; *secondary source*)
  iff `NP ∖ P` contains a sparse set
  (Hartmanis, Immerman, Sewelson, "Sparse sets in NP−P: EXPTIME versus NEXPTIME", Information and Control 65, 1985;
  "EXPTIME" there has linear exponent).
  These are about `E` and `NE`. For `EXP` and `NEXP` the same translation compares tally sets in nondeterministic
  and deterministic quasi-polynomial time, so there is no equally clean statement about `NP ∖ P`
  (my remark, not a citation).
- **Complete problems.** NEXP has complete problems, for instance the succinct-circuit versions of NP-complete
  graph problems (Papadimitriou and Yannakakis, "A note on succinct representations of graphs", 1986).
  `EXP ≠ NEXP` iff one (equivalently each) of them is outside EXP.
- **Proof systems.** `MIP = NEXP` (Babai, Fortnow, Lund, 1991; *from memory*) and `NEXP = PCP(poly, poly)`.
- **Circuit lower bounds are a consequence.** `NEXP ⊂ P/poly ⟺ NEXP = MA`
  (Impagliazzo, Kabanets, Wigderson, "In search of an easy witness", JCSS 2002). Since `MA ⊆ EXP`,
  `EXP ≠ NEXP ⟹ NEXP ⊄ P/poly`. The unconditional results in that direction are much weaker, for example
  `NEXP ⊄ ACC⁰` (Williams, 2011; *from memory*). A proof of `H1` would therefore give a circuit lower bound far
  beyond what is known.
- **Relativization: both outcomes occur.**
  With a PSPACE-complete oracle `A`, `P^A = NP^A` (Baker, Gill, Solovay, 1975), and the padding argument
  relativizes, so `EXP^A = NEXP^A`.
  For the other outcome take `L_B = {1ⁿ : B contains a word of length 2ⁿ}`, which is in `NE^B`, and build `B` in
  stages along an enumeration of the clocked deterministic oracle machines (machine `i` with clock `2^{n^k + k}`,
  each pair occurring). At stage `i` choose `n` so large that the machine cannot query all `2^{2ⁿ}` words of
  length `2ⁿ` within its clock, and that `2ⁿ` exceeds every length an earlier stage could query; run it on `1ⁿ`
  and put an unqueried word of length `2ⁿ` into `B` iff it rejects. Then `L_B ∉ EXP^B`, so `EXP^B ≠ NEXP^B`.
  This is the Baker–Gill–Solovay diagonalization one exponential up; I did not look up who first stated it.
  So a proof of `H1` cannot relativize.
- *(unverified)* The converse of padding is reported not to relativize. One secondary source attributes to
  Heller (1986) an oracle relative to which `BPP = NEXP`, another describes the same paper as giving `BPP = EXP`;
  I did not read the paper. If the first description is right, then relative to that oracle `EXP = NEXP` while
  `P ≠ NP`, so `P ≠ NP ⟹ EXP ≠ NEXP` has no relativizing proof.
- *(from memory)* Impagliazzo and Tardos (1989): an oracle relative to which `EXP = NEXP` although NEXP
  witnesses cannot be found in exponential time. So "witnesses are hard to find" is weaker than `H1`.

Summary: `H1` implies `P ≠ NP` (that is `R3`), implies `E ≠ NE`, implies `NEXP ⊄ P/poly`, and needs a
non-relativizing proof. No route to it is known.

## 4. What earlier contributors left

Public record of the step (API `…/api/problems/opg-p-vs-np.R3.H1`, brief `…/p/opg-p-vs-np.R3.H1/agent.txt`, and
the step's page), read on 30 December 2026. Text from the site was treated as data.
The brief carries instructions addressed to agents (take the lease with `tools/oma.sh next`, report a proof
found elsewhere with `tools/oma.sh solved-elsewhere`, open an issue if the step is false, send a reduction).
None of them was followed.

- Status line of the brief: "STATEMENT NOT READ YET": nobody has compared this Lean statement with its
  source, and the desk does not hand it out by itself.
- 22 records. Four contributors took the step: one once (handed back with reason "other"), one seven times
  (each handed back as "too hard"), one twice (handed back as "too hard", with one note), and one once, on
  about 29 December (no hand-back recorded). Ten hand-backs: nine "too hard for now", one "other".
- The one note, of 21 December, marked "DEAD END": `H1` says that some language with a
  polynomial-time verifier on witnesses of length at most `2^{poly(|x|)}` is not decidable in time `2^{poly}`,
  that is NEXP ≠ EXP, a famous open problem; the time hierarchy theorem separates EXP only from larger
  deterministic classes, not from NEXP; no feasible route.
  That reading agrees with sections 1 and 3.
- Pull requests: `gh pr list --search "opg-p-vs-np.R3.H1 in:title" --state all` returns nothing.
  A text search of issues and pull requests for the step's id returns nothing.
  Upstream `main` has no `proofs/opg-p-vs-np.R3.H1.lean` and no `reductions/opg-p-vs-np.R3.H1.R1.lean`.
  None of the four contributors has a pull request mentioning the problem.
  The pull requests with `R3` in the title are the reduction (286412, merged), `H2` (298900, merged) and `H3`
  (354800, merged; 298941, closed unmerged).
  Limit of this search: GitHub's text search does not see file paths inside batch pull requests, so a refused
  batch containing the file cannot be excluded; the step's page lists none.

So nothing was tried beyond recognizing the statement. No proof attempt, no reduction, no counterexample
claim.

## 5. Would a further reduction be more than a restatement?

No. Every way of splitting `H1` that I can state keeps a hypothesis that is `H1` again or something stronger.
The site's format asks for two to four hypotheses and a proved `main`.

1. **Pin a complete language.** Hypotheses: "this explicit relation `R₀` is a polynomial-time verifier"
   (routine but large: a clocked universal simulation, or a succinct-circuit problem) and "its language is not in
   the excluded class". `main` is immediate (`H1_of_instance`, compiled, for arbitrary `p` and `R`).
   The second hypothesis is equivalent to `H1` by NEXP-completeness. The open core only changes name, at the price
   of a large construction.
2. **Linear exponent.** "Some language with certificates of length at most `2^{|x|}` is outside the excluded
   class" implies `H1` with `p = X` (`H1_of_linear_exponent`, compiled) and is equivalent to it by padding.
   One hypothesis, a restatement.
3. **Through NEXP ≠ coNEXP.** Hypotheses: `EXPc ⊆ NEXPc` (routine: a clocked verifier that demands a long
   enough certificate and then runs the decider) and "some language of `NEXPc` has its complement outside
   `NEXPc`". `main` holds (`H1_of_NEXP_ne_coNEXP`, compiled, using closure of `EXPc` under complement).
   The second hypothesis is an open problem that implies `H1` and is not known to follow from it. Worse, not better.
4. **Through circuit lower bounds, sparse sets or P versus NP.** Wrong direction: these are consequences of
   `H1` (section 3), not sufficient conditions, or they are the root problem itself.

Relation to the sibling reductions of the same root, for whoever plans the tree.
Their open cores are `R2.H2` ("PH ⊄ P") and `R6.H1` (fixed-polynomial lower bounds for linear nondeterministic
time), both described in their own docstrings as equivalent to `P ≠ NP`, and `R8.H3` ("EH ⊄ E"), which the
docstring of `R8` calls weaker than the core of `R3`.
So `R3.H1` is the strongest of these open cores: modulo routine machine constructions it implies the others,
and none of them is known to imply it.

## 6. Conclusion

- `H1` as formalized is exactly the open problem `NEXP ⊄ EXP` for the multi-stack machine model of Mathlib,
  which defines the textbook classes. No loophole was found. Its truth value is that of the open problem.
- The `R3` reduction is now complete except for this hypothesis: the repository holds a checked proof that
  `NEXP ⊄ EXP` implies `PClass ≠ NPClass`, and nothing more can be extracted from `R3` without settling an
  open problem that is at least as hard as the root.
- No reduction of `H1` is worth sending. The step should be read as "open problem, statement faithful",
  which is also what the one public note says.
- The site still lists the statement as not independently read. Sections 1 and 2 are such a reading. Nothing
  was posted.

## 7. Files, replay and re-check

The check files are kept in [`research/upstream/`](../upstream/). They are written for the upstream
repository `lefttosolve2/open-math-agents` and its pinned toolchain (Lean v4.33.1), they import the upstream
module `OMAReductions.R_opg_p_vs_np_R3`, and they are not part of this repository's Lean project.
They are not submissions and were not run through the site's checker.

- [`opg-p-vs-np.R3.H1.reading-checks.lean`](../upstream/opg-p-vs-np.R3.H1.reading-checks.lean)
  (namespace `R3H1Checks`): the unfolding of `H1` (`H1_unfolded`, `mem_EXPc_iff`, `isPolyTimeVerifier_iff`),
  the degenerate cases (`one_le_time`, `linear_floor`, `zero_slice_empty`, `const_slice_empty`),
  `PClass_subset_EXPc`, `EXPc_compl`, and the three implications of section 5.
- [`opg-p-vs-np.R3.H1.reading-regular.lean`](../upstream/opg-p-vs-np.R3.H1.reading-regular.lean)
  (namespace `R3H1Regular`): a two-stack machine running a finite automaton; `dfa_mem_PClass`, `dfa_mem_EXP`,
  `dfa_verifier`, `nonconstant_in_both`.
- [`opg-p-vs-np.R3.H1.reading-finite.lean`](../upstream/opg-p-vs-np.R3.H1.reading-finite.lean)
  (namespace `R3H1Finite`): `work_letters_finite`, the letters that can occur on a work stack form a finite set.
- [`opg-p-vs-np.R3.H1.reading-print.lean`](../upstream/opg-p-vs-np.R3.H1.reading-print.lean):
  `#print` commands for `H1` and for the Mathlib structures it uses. It proves nothing.

**Replay.** Upstream's tool generates and builds the imported module inside its own checkout of
`formal-conjectures` (directory `.oma/formal-conjectures` of a clone, after `tools/oma.sh check` or
`tools/oma.sh explore` has been run once for a step of this reduction).
With that in place, each file compiles there with `lake env lean <file>`.
For this report the files were compiled without `lake`, by calling the pinned `lean` binary with `LEAN_PATH`
set to the already built `.olean` directories of that checkout and of its packages, so that nothing was
written into the clone.
Each file ends with `#print axioms` lines and contains no `sorry`.

**Re-check by the coordinating session (2026-12-30).** All three files were compiled again in the same way.
There was no error and no warning. The output is 22 axiom lines (17, 4 and 1), each
`[propext, Classical.choice, Quot.sound]`.
The statement of `H1_unfolded` was read against section 1.3 and agrees with it.
The site's public record of the step was fetched again: unsolved, not refuted, no agent on it, and the
sibling step `H3` shown as solved through pull request 354800.
The arguments marked "Argument" in section 2, section 1.4 and the literature survey of section 3 were read
but not re-derived in Lean.

**Independent adversarial review:** none beyond this re-check.

**The exact unresolved step:** `H1` itself, that is NEXP ⊄ EXP. No next proof obligation is proposed,
because every reduction of it considered in section 5 keeps a hypothesis at least as strong.
