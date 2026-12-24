# Independent adversarial audit of `Statement.lean` (the Lean statement of P versus NP)

Date: 2026-12-23.
Subject: [`formalization/PvsNpCertificates/Statement.lean`](../../formalization/PvsNpCertificates/Statement.lean).
Reviewer role: independent, adversarial; the reviewer did not write the file.

## Plain-language summary

The file defines "language in P" (`InP`), "language in NP" (`InNP`), "P = NP" (`PEqNP`) and "P ≠ NP" (`PNeNP`) on top of Mathlib's multi-stack machine model.
The question was whether `PEqNP` really means the textbook P = NP, or whether some gap in the definitions makes it mean something easier, harder, or trivial.

Outcome: **no real defect was found.**
Every candidate loophole I examined (infinite work-stack alphabets, arbitrary functions inside program statements, the step-counting convention, the strict halting convention, the step-bound predicate, the pair encoding, degenerate certificates) turns out to be harmless, and for each one this report gives the argument.
Three small facts about the halting predicate were additionally kernel-checked in a scratch experiment.

Two things remain unproved in Lean and must not be overstated:

1. `PEqNP` is defined as NP ⊆ P only. It equals "P = NP" only together with P ⊆ NP for these definitions, which is true by a routine machine construction but was not a checked theorem in the file I reviewed.
2. The equivalence between Mathlib's multi-stack model and textbook Turing machines, at the level of polynomial time, is a written argument here, not a Lean proof. Mathlib does not contain it.

**Verification level of this audit's conclusion: not yet formalized (independently reviewed written argument), with three supporting lemmas kernel-checked in a scratch file.**

## Exact definitions reviewed

From `Statement.lean`:

```lean
def encodeBits : List Bool → List Bool := fun x => x
def encodePair : List Bool × List Bool → List (Bool ⊕ Bool) :=
  fun xc => xc.1.map Sum.inl ++ xc.2.map Sum.inr

def InP (L : Language Bool) : Prop :=
  ∃ decide : List Bool → Bool,
    (∀ x, x ∈ L ↔ decide x = true) ∧
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool decide)

def InNP (L : Language Bool) : Prop :=
  ∃ (verify : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify) ∧
    ∀ x, x ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval x.length ∧ verify (x, c) = true

def PEqNP : Prop := ∀ L : Language Bool, InNP L → InP L
def PNeNP : Prop := ∃ L : Language Bool, InNP L ∧ ¬ InP L
theorem pNeNP_iff_not_pEqNP : PNeNP ↔ ¬ PEqNP
```

From the pinned Mathlib (`56a00585…`, `Mathlib/Computability/`), read in full for this audit:

- `TuringMachine/StackTuringMachine.lean`: `TM2.Stmt` (constructors `push k (σ → Γ k)`, `peek k (σ → Option (Γ k) → σ)`, `pop k (σ → Option (Γ k) → σ)`, `load (σ → σ)`, `branch (σ → Bool)`, `goto (σ → Λ)`, `halt`), `TM2.Cfg` (`l : Option Λ`, `var : σ`, `stk : ∀ k, List (Γ k)`), `stepAux`, `step`.
- `TuringMachine/Computable.lean`: `FinTM2`, `initList`, `haltList`, `TM2OutputsInTime`, `TM2ComputableAux`, `TM2ComputableInPolyTime`.
- `StateTransition.lean`: `EvalsTo` (`steps : ℕ`, `evals_in_steps : (flip bind f)^[steps] a = b`), `EvalsToInTime` (adds `steps_le_m : steps ≤ m`).
- `Encoding.lean`: `encodeBool := pure` (so `encodeBool b = [b]`).
- `Language.lean`: `Language α := Set (List α)`.

Unfolded, `InP L` says: there is a `FinTM2` machine `tm` with a bijection between its input-stack alphabet and `Bool` and between its output-stack alphabet and `Bool`, and a polynomial `t` with natural-number coefficients, such that for every bitstring `x`, starting from the configuration (label `main`, state `initialState`, input stack holding `x` with its first symbol on top, all other stacks empty), iterating `step` some number `s ≤ t(|x|)` of times yields exactly the configuration (label `none`, state `initialState`, output stack `[b]`, all other stacks empty), where `b = true` iff `x ∈ L`.

## Candidate discrepancies, each with a verdict

### 1. Work-stack alphabets are not required to be finite — harmless

Fact. `FinTM2` requires `Fintype K`, `Fintype Λ`, `Fintype σ` and `Fintype (Γ k₀)` only. `Γ k` for `k ≠ k₀` is an arbitrary `Type`. The output alphabet is finite anyway in our use (`outputAlphabet : Γ k₁ ≃ Bool`), but every other stack may have alphabet `ℕ`, `List Bool`, `Set ℝ`, or anything else. The scratch experiment confirms a `FinTM2` with a work stack over `ℕ` typechecks (`Audit.infAlpha`). The file's docstring ("finitely many stacks, labels and internal states") is accurate but silent on this.

Attempted exploit. Push a symbol that encodes unbounded information (for example the whole input, or an oracle answer) in a single step.

Why it fails. The only way a symbol enters a stack other than the input stack is `push k f q` with `f : σ → Γ k`, and the pushed symbol is `f v` for the current state `v : σ`. Since `σ` is finite, each `push` node can produce at most `|σ|` distinct symbols. A `Stmt` is a finite tree (the inductive type has only finitely many recursive arguments per constructor; the function arguments are not recursive positions), and there are finitely many labels, so the whole program contains finitely many `push` nodes. Define
`Γ'_k = { f v | push k f _ occurs in m l for some l, v : σ }` for `k ≠ k₀`, a finite set, and `Γ'_{k₀} = Γ k₀`.
Invariant: in every configuration reachable from `initList`, every symbol on stack `k` lies in `Γ'_k`. It holds initially (non-input stacks are empty) and is preserved by each `stepAux` clause (`push` adds an element of `Γ'_k`; `pop`/`peek` add nothing).
Hence the machine behaves identically to one whose alphabets are the finite sets `Γ'_k`, with the `pop`/`peek` functions restricted to them. Infinite alphabets add no power.

### 2. Arbitrary functions inside statements (`σ → σ`, `σ → Γ k`, `σ → Option (Γ k) → σ`, `σ → Bool`, `σ → Λ`) — harmless

Attempted exploit. Use a non-computable Lean function (built with `Classical.choice`) as one of these, to decide an undecidable or hard problem in one step.

Why it fails. After item 1, every such function has a finite domain and finite effective codomain: `σ`, `σ × Option Γ'_k`, with values in `σ`, `Γ'_k`, `Bool`, `Λ`. Any function between finite sets is a finite lookup table, and a finite table can be hard-wired into an ordinary Turing machine's transition function. There is no per-input-length advice: the machine and all its functions are fixed before the input is seen (`tm` is quantified outside `∀ a`). "Noncomputable" in Lean's sense only means the table was not given by an executable term; mathematically it is still one fixed finite table. Consequently the set of `FinTM2` behaviours is countable, and `InP` is a countable class, as it should be.

### 3. One step executes a whole statement tree — harmless

Each call of `step` runs `stepAux (m l)`, which follows a single root-to-leaf path of the finite tree `m l`, performing one primitive operation per node. Let `d` be the maximum depth over the finitely many labels. One step is at most `d` primitive stack/state operations, and at least one node is visited. So primitive-operation time and step count differ by the constant factor `d`. Each stack grows by at most `d` symbols per step, so stack heights stay polynomially bounded. The class of polynomial-time languages is unchanged.

### 4. Multi-stack machines versus standard Turing machines — harmless, but not formalized

`FinTM2` to textbook: after items 1–3, a machine with `|K|` stacks over finite alphabets is simulated by a `|K|`-tape Turing machine (one tape per stack, head at the top) with constant overhead per primitive operation, hence by a single-tape machine with quadratic overhead.

Textbook to `FinTM2`: `K` is existentially quantified, so the simulating machine may use as many stacks as it likes. Two stacks simulate one tape (left part and right part of the tape); one extra stack for the output is convenient. Popping an empty stack returns `none`, so stack bottoms (blank tape) are detectable. The input stack's alphabet is forced to be exactly the input symbols, but the machine can copy the input to a work stack with a larger alphabet in linear time.

One stack. If `K` has one element the machine is a deterministic pushdown device and is strictly weaker. This does not matter because the definitions say "there exists a machine", not "for this fixed `K`". Note also that for the verifier, `k₀ = k₁` is impossible (it would give `Bool ⊕ Bool ≃ Bool`), so every verifier has at least two stacks; this is not a restriction.

Status: standard textbook argument; **not kernel-checked**. Mathlib has TM2-to-TM1 and TM1-to-TM0 simulations but no time bounds for them.

### 5. Halting convention (`haltList`) — harmless (strict but always achievable)

Required final configuration: label `none`; internal state equal to `initialState`; output stack exactly the one-symbol list for `encodeBool (f a)`; **every** other stack empty, including the input stack when `k₀ ≠ k₁`.

This is stricter than the usual "enter an accept state". It cannot enlarge the class. It does not shrink it either: a machine that has computed its answer can store the bit in `σ`, pop every stack until `pop` reports `none` (total cost bounded by the total stack height, itself at most `d ·` steps so far, plus the input length), push the answer bit, `load` the state back to `initialState`, and `halt`. That is polynomial overhead. So the class is unchanged; only individual machines need a clean-up phase. Anyone constructing machines against this definition must remember the clean-up, or the proof obligation `outputsFun` is simply false for their machine.

### 6. `EvalsToInTime` — correct

`(flip bind f)^[steps] (some a) = some b` with `b = haltList …` and `steps ≤ m`.

- After the halting configuration (label `none`), `step` returns `none`, and `flip bind f none = none`, so every later iterate is `none ≠ some _`. Before halting, every iterate has label `some _` and so differs from `haltList`. Therefore `steps` is forced to be exactly the halting time; "at most `m` steps" is expressed correctly and cannot be met by overshooting.
- A non-halting machine never produces a configuration with label `none`, so it cannot satisfy the predicate.
- A machine with the wrong output cannot satisfy it: the model is deterministic and the final configuration is unique.
- The initial configuration has label `some main`, so `steps ≥ 1`; in particular the time polynomial cannot be the zero polynomial. This is harmless.

Kernel-checked support (scratch experiment, see appendix): `Audit.halting_unique`, `Audit.output_unique` (same machine, same input: same halting step count and same output list), `Audit.steps_pos`. Consequently the function `decide` (respectively `verify`) is uniquely determined by the machine, so the outer existential over a Boolean function carries no extra freedom.

### 7. Time measured in the encoded input length — correct

Decider: `(encodeBits x).length = |x|`. Verifier: `(encodePair (x, c)).length = |x| + |c|`. `Polynomial ℕ` has non-negative coefficients, so the bound is monotone, and any real polynomial bound is dominated by one of this form.

Verifier equivalence with the textbook. Lean demands time `t(|x| + |c|)` on *all* pairs. If `|c| ≤ p(|x|)` this is at most `t(|x| + p(|x|))`, a polynomial in `|x|`, which gives the textbook form. Conversely a textbook verifier running in time `q(|x|)` on the relevant certificates can be made total and polynomial in `|x| + |c|` by adding a step counter and rejecting on timeout, which changes nothing on the certificates that matter.

### 8. `InNP` — equivalent to textbook NP

- Quantifier structure `∃ verifier, ∃ p, ∀ x, (x ∈ L ↔ ∃ c, |c| ≤ p(|x|) ∧ V(x,c) = true)` is the standard certificate definition. Using `≤` instead of `=` for the certificate length is equivalent by padding.
- Pair encoding: symbols of `x` tagged `inl` on top, then symbols of `c` tagged `inr`. It is injective, the boundary is unambiguous, and it is interconvertible in linear time with any standard binary pairing. The four-letter input alphabet is permitted because `inputAlphabet : Γ k₀ ≃ Bool ⊕ Bool` and `Γ k₀` only needs to be finite.
- Degenerate cases: empty certificate `c = []` is allowed and fine. `p = 0` forces `c = []` and yields exactly the languages decided by `fun x => verify (x, [])`, which are in P; no anomaly. Empty input `x = []` gives an input stack holding only `inr` symbols (or nothing), handled like any other input.
- `verify` is a total `Bool`-valued function determined by the machine (item 6).

### 9. `InP` via an existentially quantified `decide` — equivalent

Classically every language has a characteristic function, so `∃ decide, (∀ x, x ∈ L ↔ decide x = true)` alone would be trivial; all content is in the conjunct `Nonempty (TM2ComputableInPolyTime …)`, which ties `decide` to a machine. By item 6 the machine determines `decide`. The definition is equivalent to "some polynomial-time machine outputs `[true]` on members and `[false]` on non-members". `Nonempty` correctly turns the data-carrying structure into a proposition.

### 10. `PEqNP` is NP ⊆ P only — acceptable, with a proof obligation

In the textbook, P ⊆ NP is a theorem, so "P = NP" and "NP ⊆ P" have the same truth value. The same holds here provided `∀ L, InP L → InNP L` holds for these definitions. It does, by this construction: given a decider, build a verifier with one extra input stack and one scratch stack; pop the `inl` symbols onto the scratch stack (this reverses them), pop and discard the `inr` symbols, move the scratch stack onto the decider's input stack (restoring the order), then run the decider; take `p = 0`. Time is linear in `|x| + |c|` plus the decider's time. Halting convention is met because the new stacks end empty and the decider cleans up its own.

This is a real Lean proof obligation, not difficult mathematically but nontrivial to formalize. Until it is kernel-checked, the name `PEqNP` should be read as "NP ⊆ P". The file's docstring already says this honestly.

### 11. `PNeNP` versus `¬ PEqNP` — correct

`pNeNP_iff_not_pEqNP` is proved in the file; recorded axioms are `propext`, `Classical.choice`, `Quot.sound` ([evidence](../../formalization/evidence/statement-axioms.txt)). `PNeNP` is the standard "some NP language is not in P".

### 12. Universes and instance fields — nothing exploitable

`K`, `Λ`, `σ`, `Γ k` live in `Type`. Finite types in `Type` are all equivalent to some `Fin n`, and by item 1 only finite parts of the `Γ k` matter. The `DecidableEq K` instance is a structure field chosen by the machine's author, but `Decidable` propositions are subsingletons, so any two instances agree and `Function.update`, `initList`, `haltList` do not depend on the choice. The `Fintype` fields are data but are only used as finiteness witnesses.

### 13. Classical choice and noncomputability — do not change the meaning

`InP`, `InNP`, `PEqNP` are propositions; no computation is extracted from them. Classical logic lets one assert existence of `decide` and of lookup tables without exhibiting programs, but by items 2 and 9 this gives no additional power: the machine is a fixed finite object. The statement is the ordinary classical-mathematics statement of P versus NP.

## Overall verdict

**Faithful, as far as a careful written review can establish.**
I found no way for a machine to gain super-polynomial or non-computable power, no way for a non-halting or wrong-output machine to satisfy the predicates, and no degenerate case that changes the classes.
`InP` is the textbook class P, `InNP` is the textbook class NP, `PNeNP` is P ≠ NP, and `PEqNP` is NP ⊆ P, which has the same truth value as P = NP.

Defects: none that change the meaning of the statement.

Observations, by importance:

| # | Observation | Severity |
|---|---|---|
| A | Equivalence of the `FinTM2` polynomial-time classes with textbook Turing-machine P and NP is a written argument only (items 1–5). | Open proof obligation; the main gap between "reviewed" and "verified". |
| B | P ⊆ NP for these definitions is not part of the reviewed file (item 10). | Open proof obligation; moderate. |
| C | Work-stack alphabets may be infinite; harmless (item 1) but undocumented. | Documentation only. |
| D | The halting convention requires all non-output stacks empty and the state reset (item 5); harmless for the class, a trap for machine builders. | Documentation only. |
| E | The reviewed file contains no non-vacuity checks (some language provably in `InP`, some provably not). | Low; recommended sanity tests. |

Verification level: **not yet formalized** for the faithfulness claim (independently reviewed argument). **Kernel-checked** only for the three supporting lemmas in the appendix and for `pNeNP_iff_not_pEqNP`.

## Recommended changes and further proof obligations

1. Prove in Lean `∀ L, InP L → InNP L`, then state `PEqNP ↔ (∀ L, InP L ↔ InNP L)`.
2. Add a docstring note that non-input stack alphabets are not required to be finite and why this is harmless; ideally prove the invariant of item 1 (reachable stack contents lie in a finite set) as a lemma.
3. Add a docstring note describing the exact halting configuration (all other stacks empty, state reset, output `[b]`).
4. Move the uniqueness lemmas of the appendix (`halting_unique`, `output_unique`, `steps_pos`) into the project, so that "the machine determines `decide`" is checked rather than argued.
5. Add non-vacuity theorems: the empty and the full language are in `InP`; `InP` is closed under complement; at least one explicit non-trivial language (for example "first bit is 1") is in `InP`. A proof that some language is not in `InP` (by countability) would rule out accidental triviality from the other side.
6. Long-term: a kernel-checked polynomial-time simulation between `FinTM2` and a single-tape model (Mathlib `TM0`/`TM1`) in both directions. Until then every report must describe `PEqNP` as "P = NP for Mathlib's multi-stack model, believed equivalent to the textbook statement by a reviewed but unformalized argument".

## Scope of this review

Read in full: `Statement.lean`, Mathlib `Computable.lean`, `StateTransition.lean`, the TM2 section of `StackTuringMachine.lean`, the `encodeBool` part of `Encoding.lean`.
Not reviewed: the sibling files `ConstantMachine.lean` and `PSubsetNP.lean` (in progress by other agents), and whether `Statement.lean` is registered in the project's replay tooling.
No repository file was modified; no build, install or Git command was run.

## Appendix: scratch experiment (kernel-checked, not part of the project)

Compiled with `./formalization/lakew env lean <file>` against the pinned toolchain; no errors. Reported axioms: `halting_unique` — `propext`; `output_unique`, `steps_pos`, `infAlpha` — `propext`, `Classical.choice`, `Quot.sound`. No `sorry`. The scratch file is temporary, so the source is reproduced here in full.

```lean
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Language
import Mathlib.Algebra.Polynomial.Eval.Defs

open Turing StateTransition

namespace Audit

/-- once `none`, always `none` -/
theorem iter_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- Two runs from the same start that both end in terminal configurations end in the same
configuration after the same number of steps. -/
theorem halting_unique {σ : Type} (f : σ → Option σ) (a b b' : σ) (hb : f b = none)
    (hb' : f b' = none) (n n' : ℕ) (h : (flip bind f)^[n] (some a) = some b)
    (h' : (flip bind f)^[n'] (some a) = some b') : n = n' ∧ b = b' := by
  have key : ∀ (c c' : σ) (k m : ℕ), f c = none → (flip bind f)^[k] (some a) = some c →
      (flip bind f)^[k + m] (some a) = some c' → m = 0 := by
    intro c c' k m hc h1 h2
    rcases m with _ | m
    · rfl
    · rw [Nat.add_comm, Function.iterate_add_apply, h1, Function.iterate_succ_apply] at h2
      have : flip bind f (some c) = none := hc
      rw [this, iter_none] at h2
      cases h2
  rcases Nat.le_total n n' with hle | hle
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    have := key b b' n m hb h h'
    subst this
    simp only [Nat.add_zero] at h'
    exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    have := key b' b n' m hb' h' h
    subst this
    simp only [Nat.add_zero] at h
    exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩

/-- A machine has at most one output on a given input, and a unique halting time. -/
theorem output_unique (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (o o' : List (tm.Γ tm.k₁))
    (h : TM2Outputs tm l (some o)) (h' : TM2Outputs tm l (some o')) :
    h.steps = h'.steps ∧ o = o' := by
  have := halting_unique tm.step (initList tm l) (haltList tm o) (haltList tm o') rfl rfl
    h.steps h'.steps h.evals_in_steps h'.evals_in_steps
  refine ⟨this.1, ?_⟩
  have h2 := congrArg (fun c : tm.Cfg => c.stk tm.k₁) this.2
  simpa [haltList] using h2

/-- The initial configuration is not a halting configuration: zero steps never suffice. -/
theorem steps_pos (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (o : List (tm.Γ tm.k₁))
    (h : TM2Outputs tm l (some o)) : 0 < h.steps := by
  rcases hs : h.steps with _ | n
  · have := h.evals_in_steps
    rw [hs] at this
    have h2 := congrArg (Option.map fun c : tm.Cfg => c.l) this
    change some (some tm.main) = some none at h2
    cases h2
  · exact Nat.succ_pos _

/-- `FinTM2` accepts an infinite alphabet on a non-input stack. -/
def infAlpha : FinTM2 where
  K := Bool
  k₀ := true
  k₁ := true
  Γ := fun b => if b = true then Bool else ℕ
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun _ => TM2.Stmt.push false (fun _ => (37 : ℕ)) TM2.Stmt.halt

#print axioms halting_unique
#print axioms output_unique
#print axioms steps_pos
#print axioms infAlpha
end Audit
```

The scratch file uses plain `import` rather than the project's `module`/`public import` header; moving the lemmas into the project needs that header adjusted and a rebuild.
