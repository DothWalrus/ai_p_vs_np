# Independent audit of `PSpace.lean`

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:
[`PSpace.lean`](../../formalization/PvsNpCertificates/PSpace.lean) (1246
lines) and its description in [`docs/PROGRESS.md`](../../docs/PROGRESS.md)
(section "Polynomial space: P ⊆ NP ⊆ PSPACE ⊆ EXP"),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md) and
[`README.md`](../../README.md). `InP`, `InNP`, `PNeNP`, `complement`,
`InCoNP`, `InEXP`, `DecidableInTime`, the enumeration machine `ExpTime.enTM`,
the counter lemmas `inc_cover`/`dec_pad`/`npAcc_iff`, `Composition.compTM` and
`NotAllInP.pushSyms`/`step_inv` were audited earlier (see the
[ExpTime audit](2026-12-24-exptime-bridges-independent-audit.md) and the
reports it cites) and were not re-audited. Proofs were not re-read line by
line; the Lean kernel is trusted for them.

## Plain-language summary

`PSpace.lean` defines "decidable in polynomial space" for the repository's
multi-stack machine model and proves the textbook chain
P ⊆ NP ⊆ PSPACE ⊆ EXP. The kernel had accepted it but nobody other than the
author had read it. This audit checked what the kernel cannot: that the
definition means polynomial space, that the theorems say what the documents
say, that nothing is true for a silly reason, that nothing is hidden, and that
the prose does not claim more than is proved.

Outcome:

- **No Lean defect.** Every documented statement is exactly as documented,
  with no hidden hypotheses and no shadowed definitions. The file recompiles
  with exit 0, no warnings, and output byte-identical to the recorded replay
  evidence.
- **`InPSPACE` is textbook PSPACE**, by a written argument (section 2). The
  one informal step the file itself flags, that stacks cannot grow by more
  than a machine constant *inside* a step, was proved in a scratch Lean file
  during this audit (section 2.2; not part of the repository).
- **What is not formalized:** any equivalence between this space class and a
  single-tape or work-tape space class. The repository's single-tape
  equivalence theorems are about time only.
- **`InPSPACE` is not every language** (scratch proof), PSPACE ⊆ EXP really is
  configuration counting, and NP ⊆ PSPACE really is a search over exactly the
  certificates of length at most `p(n)` with no exponential fuel left.
- **The disjunction** `pNeNP_or_np_ne_pspace_or_pspace_ne_exp` is described
  honestly: it is pure logic on P ≠ EXP. A scratch proof shows the same
  statement holds with *any* predicate on languages in place of `InPSPACE`.
- **Four low-severity documentation points** (section 7). None is a false
  claim.

Nothing here bears on whether P equals NP.

## Verification level

- The repository statements: **kernel-checked** (pinned Lean v4.35.0, axioms
  `propext`, `Classical.choice`, `Quot.sound` only), statements now
  **independently reviewed**.
- "`InPSPACE` equals textbook PSPACE": **written argument, independently
  reviewed, not formalized**, except the intra-step bound, which is
  **kernel-checked in a scratch file only** (source reproduced in section
  2.2 so it can be re-run).
- Scratch theorems of this audit (sections 2.2, 3): kernel-checked, same three
  axioms, not added to the repository.

## 1. Exact statements

Obtained with `#check`/`#print` under `set_option pp.fullNames true` from a
scratch file importing `PvsNpCertificates.PSpace`.

```
def PvsNpCertificates.SpaceBounded : (M : Turing.FinTM2) → List (M.Γ M.k₀) → ℕ → Prop :=
fun M inp S => ∀ (t : ℕ) (c : Turing.TM2.Cfg M.Γ M.Λ M.σ),
  (flip Bind.bind (Turing.TM2.step M.m))^[t] (Option.some (Turing.initList M inp)) = Option.some c →
    ∀ (k : M.K), (c.stk k).length ≤ S

def PvsNpCertificates.InPSPACE : Language Bool → Prop :=
fun L => ∃ decide, (∀ (x : List Bool), x ∈ L ↔ decide x = Bool.true) ∧
  ∃ C p, ∀ (x : List Bool),
    PvsNpCertificates.SpaceBounded C.tm
      (List.map C.inputAlphabet.invFun (PvsNpCertificates.encodeBits x)) (Polynomial.eval x.length p)
  -- C : Turing.TM2Computable PvsNpCertificates.encodeBits Computability.encodeBool decide
  -- p : Polynomial ℕ

inPSPACE_of_inP      : ∀ {L : Language Bool}, InP L → InPSPACE L
inPSPACE_of_inNP     : ∀ {L : Language Bool}, InNP L → InPSPACE L
inPSPACE_of_inCoNP   : ∀ {L : Language Bool}, InCoNP L → InPSPACE L
inEXP_of_inPSPACE    : ∀ {L : Language Bool}, InPSPACE L → InEXP L
inPSPACE_complement  : ∀ {L : Language Bool}, InPSPACE L → InPSPACE (complement L)
inPSPACE_empty       : InPSPACE 0
inPSPACE_univ        : InPSPACE ⊤
p_np_pspace_exp_chain :
  (∀ L, InP L → InNP L) ∧ (∀ L, InNP L → InPSPACE L) ∧ ∀ L, InPSPACE L → InEXP L
pNeNP_or_np_ne_pspace_or_pspace_ne_exp :
  PNeNP ∨ (∃ L, InPSPACE L ∧ ¬InNP L) ∨ ∃ L, InEXP L ∧ ¬InPSPACE L
inPSPACE_iff_spaceComputable : ∀ (L : Language Bool), InPSPACE L ↔
  ∃ d, (∀ x, x ∈ L ↔ d x = Bool.true) ∧
    ∃ p, PSp.SpaceComputable encodeBits Computability.encodeBool d fun n => Polynomial.eval n p
PSp.halt_time_bound : ∀ (M : Turing.FinTM2), ∃ d, ∀ inp b (n B : ℕ),
  (flip Bind.bind (Turing.TM2.step M.m))^[n] (Option.some (Turing.initList M inp)) = Option.some b →
    Turing.TM2.step M.m b = Option.none → SpaceBounded M inp B → n ≤ 2 ^ (d * (B + 1))
PSp.comp_space : ∀ (M₁ M₂ : Turing.FinTM2) (t : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀) inp mid out (n₁ n₂ B : ℕ),
  (run of M₁ on inp reaches haltList M₁ mid in n₁ steps) →
  (run of M₂ on mid.map t reaches haltList M₂ out in n₂ steps) →
  SpaceBounded M₁ inp B → SpaceBounded M₂ (List.map t mid) B →
  mid.length + Composition.pushBound (Composition.compTM M₁ M₂ t) * (mid.length + 1 + (mid.length + 1)) ≤ B →
  SpaceBounded (Composition.compTM M₁ M₂ t) inp B
PSp.enum_space : ∀ {α β A S : Type} [Fintype A] [Fintype S] {ea : β → List A} {g : β → Bool} {τ : ℕ → ℕ},
  PSp.SpaceComputable ea Computability.encodeBool g τ →
  ∀ (a₀ : A) (s₀ : S) (ini : Bool → S) (δ : S → A → S × A) (fin : S → Bool) (R : β → β),
  (∀ b, (ExpTime.passRun δ (ini (g b)) (ea b)).2 = ea (R b)) →
  ∀ (start w : α → β),
  (∀ a, ∃ k, (∀ j < k, fin (passRun δ (ini (g (R^[j] (start a)))) (ea (R^[j] (start a)))).1 = false) ∧
             fin (passRun δ (ini (g (R^[k] (start a)))) (ea (R^[k] (start a)))).1 = true ∧
             w a = R^[k + 1] (start a)) →
  ∃ c, PSp.SpaceComputable (fun a => ea (start a)) ea w fun n => τ n + (n + 2 + c * (n + 2))
```

(Namespace prefixes `PvsNpCertificates.` dropped after the first two for
readability; the two run hypotheses of `comp_space` are abbreviated in words.)

Checks:

- `InP`, `InNP`, `PNeNP`, `encodeBits` resolve to `Statement.lean`,
  `complement` to `Complement.lean`, `InCoNP` to `Closure.lean`, `InEXP` to
  `ExpTime.lean`. A repository-wide search finds exactly one definition of
  each, and exactly one of `SpaceBounded` and `InPSPACE`. No shadowing.
- No hypotheses beyond those displayed; the only implicit arguments are `L`
  and the type/instance arguments of `enum_space`.
- The docstring signatures in the file header (lines 12–29) agree with the
  compiled statements.
- `inPSPACE_iff_spaceComputable` is a reordering of existential quantifiers
  (proof: two anonymous-constructor shuffles); it adds no content and hides
  none.

## 2. Is `InPSPACE` textbook PSPACE?

**Judgement: yes.** Unfolded to Mathlib primitives:

- `FinTM2`: finite set `K` of stacks, finite label set `Λ`, finite internal
  state set `σ`, finite alphabet on the input stack `k₀` only; one statement
  tree `m l` per label.
- A configuration `TM2.Cfg` is exactly `(l : Option Λ, var : σ, stk : ∀ k,
  List (Γ k))`. There is no other component, so all unbounded information is
  on the stacks; the rest is finite control.
- `TM2.step` returns `none` iff the label is `none`; otherwise it runs the
  whole statement tree of the current label (`TM2.stepAux`).
- `initList M inp`: label `main`, state `initialState`, input on stack `k₀`,
  other stacks empty. `haltList M out`: label `none`, state `initialState`,
  `out` on stack `k₁`, other stacks empty.
- `TM2Computable ea eb f` carries, **for every input `a`**, a
  `StateTransition.EvalsTo` witness: a number `steps` with
  `(flip bind step)^[steps] (some (initList …)) = some (haltList … (eb (f a)))`.

### 2.1 Point-by-point

1. **Halting with the right answer is forced.** `outputsFun` is a dependent
   function over all inputs, so on every `x` the run reaches, after finitely
   many steps, the configuration `haltList` holding `encodeBool (decide x) =
   [decide x]`; that configuration has label `none`, hence is halting. The
   first conjunct ties `decide` to `L`. Since iterates after halting are
   `none`, `steps` is exactly the halting time. This is essential and
   present: `halt_time_bound` takes the halting run as an explicit
   hypothesis and `inEXP_of_inPSPACE` supplies it from `C.outputsFun x`.
2. **Quantifier order.** `∃ decide … ∃ C p, ∀ x`: one machine and one
   polynomial for all inputs. The bound is `p.eval x.length` and the input
   placed on the stack is `x` itself (`encodeBits` is the identity), so the
   bound is in the true input length.
3. **Which configurations are measured.** All configurations reached after any
   number of steps, initial and halting included. A scratch lemma
   (`audit_sb_iff`) confirms that for a run halting after `n` steps
   `SpaceBounded M inp S` is equivalent to the bound for `t ≤ n` only.
   On a non-halting run `SpaceBounded` is *not* vacuous (it constrains
   infinitely many configurations); it is satisfiable by a looping machine,
   which is why halting has to come from `TM2Computable`, and does.
4. **Maximum versus sum.** `SpaceBounded.total_le` gives sum ≤ `|K| · S`.
   Constant factor; same class.
5. **Input counts.** `SpaceBounded.input_le` gives `|inp| ≤ S`. No sublinear
   classes can be expressed; irrelevant for PSPACE.
6. **Symbols versus bits; infinite work alphabets.** `Γ k` may be infinite for
   `k ≠ k₀`, but a `push k f q` node pushes `f v` with `v : σ` finite, and
   there are finitely many labels, so the set `PSp.symSet M` of symbols that
   can ever be on a stack is finite (`symSet_finite`, `run_stkOK`). Hence a
   symbol costs at most `⌈log₂ |symSet M|⌉` bits, a machine constant, and the
   `pop`/`peek` functions `σ → Option (Γ k) → σ` are finite tables on the
   reachable symbols. Symbol count and bit count agree up to a constant
   factor per machine.
7. **Hidden storage.** None possible: `σ`, `Λ`, `K` are `Fintype`s and the
   configuration has no further field. The statement trees are arbitrary Lean
   functions (possibly classical), but on finite domains, so each machine is a
   finite object; non-uniformity cannot enter because the machine is fixed
   before the input is quantified.
8. **Clean halting configuration.** `haltList` requires all stacks but the
   output empty and the state reset. Emptying stacks uses no additional space,
   so this does not change the class.

### 2.2 Growth inside a step (the file's one informal remark)

Only configurations between steps are measured, and one step executes a whole
statement tree. The file says the excess is at most `Composition.pushBound M`
and marks this as informal. The argument is airtight: along any root-to-leaf
path of a statement tree, the length of stack `k` at any intermediate point is
the length before the step, plus the number of pushes to `k` so far, minus the
number of effective pops so far; pops never increase a length, so the
intermediate length is at most the pre-step length plus the number of pushes
on the path, which is at most `maxPush (M.m l) ≤ pushBound M`. Interleaving
pops with pushes cannot beat this bound, because a pop only lowers the running
value.

This was made rigorous in a scratch file. `peak q v S k` is the largest length
of stack `k` over all intermediate stack states of `TM2.stepAux q v S`,
following the Mathlib equations of `stepAux` case by case:

```lean
import PvsNpCertificates.PSpace
open PvsNpCertificates Turing Computability Function
open PvsNpCertificates.Composition

section
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

def peak : TM2.Stmt Γ Λ σ → σ → (∀ k, List (Γ k)) → K → ℕ
  | .push k' f q, v, S, k => max (S k).length (peak q v (update S k' (f v :: S k')) k)
  | .peek k' f q, v, S, k => peak q (f v (S k').head?) S k
  | .pop k' f q, v, S, k => max (S k).length (peak q (f v (S k').head?) (update S k' (S k').tail) k)
  | .load a q, v, S, k => peak q (a v) S k
  | .branch f q₁ q₂, v, S, k => cond (f v) (peak q₁ v S k) (peak q₂ v S k)
  | .goto _, _, S, k => (S k).length
  | .halt, _, S, k => (S k).length

theorem peak_le (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    peak q v S k ≤ (S k).length + maxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h₁ := ih v (update S k' (f v :: S k'))
    have h₂ := length_update_cons_le S k' (f v) k
    simp only [peak, maxPush]; omega
  | peek k' f q ih => simpa only [peak, maxPush] using ih _ _
  | pop k' f q ih =>
    have h₁ := ih (f v (S k').head?) (update S k' (S k').tail)
    have h₂ := length_update_tail_le S k' k
    simp only [peak, maxPush]; omega
  | load f q ih => simpa only [peak, maxPush] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    have h₁ := ih₁ v S
    have h₂ := ih₂ v S
    simp only [peak, maxPush]
    cases f v
    · simp only [Bool.cond_false]; omega
    · simp only [Bool.cond_true]; omega
  | goto f => simp [peak, maxPush]
  | halt => simp [peak, maxPush]
end

theorem audit_intra_step (M : FinTM2) (inp : List (M.Γ M.k₀)) (S : ℕ) (h : SpaceBounded M inp S)
    (t : ℕ) (l : M.Λ) (v : M.σ) (T : ∀ k, List (M.Γ k))
    (hc : (flip bind (TM2.step M.m))^[t] (some (initList M inp)) = some ⟨some l, v, T⟩) (k : M.K) :
    @peak M.K M.kDecidableEq M.Γ M.Λ M.σ (M.m l) v T k ≤ S + pushBound M := by
  have h₁ := @peak_le M.K M.kDecidableEq M.Γ M.Λ M.σ (M.m l) v T k
  have h₂ := h t _ hc k
  have h₃ := maxPush_le_pushBound M l
  simp only at h₂
  omega
```

Both compile with no errors or warnings; `#print axioms` gives `[propext,
Classical.choice, Quot.sound]`. A companion lemma (`end_le_peak`, also
compiled) shows the post-step stack is among the states `peak` measures. So a
run that is `SpaceBounded` by `S` never has more than `S + pushBound M`
symbols on a stack at any moment, inside steps included. The only residual
informality is that `peak` is this audit's definition of "intermediate state";
it is a transcription of the `stepAux` equations and can be compared with them
by eye.

### 2.3 Equivalence with single-tape polynomial space (written; not formalized)

*Multi-stack ⇒ single tape.* Let `M` be `SpaceBounded` by `S = p(n)` with `k`
stacks and finite reachable alphabet `Σ = symSet M`. A single-tape machine
keeps `k` tracks of `S + c` cells each over `Σ ∪ {blank}` (or `k` consecutive
segments), `c = pushBound M`. One step of `M` inspects at most a constant
number of top symbols per stack (the number of `pop`/`peek` nodes on a path)
and writes at most `c`, so it is simulated in a bounded number of sweeps
without leaving the `k(S + c)` cells. Space `O(S)`.

*Single tape ⇒ multi-stack.* A deterministic single-tape machine deciding `L`
in space `s(n) ≥ n` is simulated by the usual two-stack representation of a
tape (left of head, right of head) plus the input stack, each stack holding at
most `s(n) + O(1)` symbols between steps; at the end the stacks are emptied
and the answer bit pushed on the output stack. A textbook definition that does
not require halting (Arora–Barak style) gives the same class for polynomial
bounds, by the standard clock: a non-halting space-`s` computation repeats a
configuration, so a binary step counter of `O(s(n))` cells can cut it off, and
polynomials are space-constructible. With a read-only input tape and work-tape
space `s(n)`, total space is `n + s(n)`, again polynomial.

**None of section 2.3 is in the repository.** The files
`SingleTapeToStack.lean` and `StackToSingleTape.lean` prove equivalence of the
*time* classes (`InP`, `InNP`) between the two models; there is no single-tape
space class and no space-preserving simulation. The claim "`InPSPACE` is
PSPACE" therefore rests on (a) the definition review above and (b) the
standard simulations, exactly as "`InEXP` is EXP" did before the time bridges.

### 2.4 Attempts to break the definition

- *Unbounded information off the stacks:* impossible (2.1 item 7).
- *Exploit unmeasured intra-step growth:* bounded by a machine constant,
  kernel-checked (2.2).
- *Exploit an infinite work alphabet to pack many bits per symbol:* only
  finitely many symbols reachable (2.1 item 6); the counting proof of
  PSPACE ⊆ EXP would fail otherwise and it does not.
- *Non-halting machines:* excluded by `TM2Computable` (2.1 item 1).
- *Input-dependent machine or polynomial:* excluded by quantifier order.
- *Class collapses to everything or to nothing:* no (section 3); it contains
  `InNP` and is contained in `InEXP`.

## 3. Non-triviality and the chain

Scratch, kernel-checked, axioms `[propext, Classical.choice, Quot.sound]`:

```lean
theorem audit_exists_not_inPSPACE : ∃ L : Language Bool, ¬ InPSPACE L := by
  obtain ⟨L, hL⟩ := exists_not_tm2Decidable
  exact ⟨L, fun ⟨d, hd, C, _, _⟩ => hL ⟨d, hd, ⟨C⟩⟩⟩

theorem audit_disj_generic (Q : Language Bool → Prop) :
    PNeNP ∨ (∃ L, Q L ∧ ¬ InNP L) ∨ (∃ L, InEXP L ∧ ¬ Q L) := by
  obtain ⟨L, hE, hnP⟩ := exists_inEXP_not_inP
  by_cases h₁ : Q L
  · by_cases h₂ : InNP L
    · exact Or.inl ⟨L, h₂, hnP⟩
    · exact Or.inr (Or.inl ⟨L, h₁, h₂⟩)
  · exact Or.inr (Or.inr ⟨L, hE, h₁⟩)
```

- `InPSPACE` is not every language (the witness is a language decided by no
  machine at all, from `NotAllInP.lean`; a cardinality argument, so this shows
  non-triviality, not a separation between named classes).
- `p_np_pspace_exp_chain` states the three inclusions correctly, each as
  `∀ L, A L → B L`, in the right direction; its proof term is the triple
  `⟨inP_imp_inNP, inPSPACE_of_inNP, inEXP_of_inPSPACE⟩`.
- `pNeNP_or_np_ne_pspace_or_pspace_ne_exp`: `audit_disj_generic` proves the
  same statement with an **arbitrary** predicate `Q` in place of `InPSPACE`,
  from `exists_inEXP_not_inP` alone. So the theorem uses neither the
  inclusions nor any property of polynomial space. The repository's own proof
  is literally this case split. PROGRESS and the file's docstring say so
  ("pure logic on P ≠ EXP … no information"); the description is honest. The
  inclusions are what make the conventional reading "one of the three
  inclusions is strict" legitimate, and they are proved separately.

## 4. Soundness of the two substantive theorems, in outline

### PSPACE ⊆ EXP

Genuinely configuration counting.

- `PSp.symSet M` = input symbols ∪ symbols pushable by some statement; finite.
  `run_stkOK`: every stack symbol along a run from an input configuration lies
  in it.
- `cfgCode M enc B : Cfg → Option Λ × σ × (K → Fin B → Option (Fin a))` with
  `enc` injective on `symSet M`; `cfgCode_inj` is injectivity on
  configurations with good symbols and stacks of length ≤ `B`.
- `no_repeat`: in a run reaching a halting `b` after `n` steps, iterates
  `i < j ≤ n` differ. `halting_steps_lt_card`: pigeonhole, `n < card` of the
  code type.
- `halt_time_bound`: `d = |Λ| + 1 + |σ| + a·|K|` depends only on `M`, and
  `n ≤ 2^(d(B+1))` for **every** input, halting configuration and bound `B`.
  The halting hypothesis and the `SpaceBounded` hypothesis are both explicit.
- `inEXP_of_inPSPACE` reuses the same machine with time function
  `2^((C e · (p+1)).eval n) = 2^(e·(p(n)+1))`, which is `InEXP` on the nose.

The arithmetic `(|Λ|+1)·|σ|·((a+1)^B)^|K| ≤ 2^(d(B+1))` is correct by
inspection.

### NP ⊆ PSPACE

The decider is: front end (reverse, pad, reverse, relabel) → enumeration
machine around the verifier check → flag-reading transducer.

- *No fuel.* `psStart P x = ⟨0, 0, x, replicate (P n) false, false⟩` has both
  fuel fields zero; `npRound` keeps them zero; the proof records
  `(encSt (psStart P x)).length = (encSt (psEnd V P x)).length = n + P(n) + 1`.
  The `2^poly` unary fuel of `inEXP_of_inNP` is absent from every string the
  pipeline handles.
- *Stopping rule.* `psFin s = s.2.1`, which by `np_pass` equals
  `b.c.all id`: the round whose counter was all ones is the last. With
  `all_iter_iff` this is round index `2^P(n) − 1`, so exactly `2^P(n)` rounds
  run and `psEnd = npRound^[2^P(n)] psStart`.
- *Exactly the right certificates.* `P = p + 1`. The flag equals
  `npAcc V x 0…0 (2^P(n))`, i.e. `∃ i < 2^P(n), V (x, dec (inc^[i] 0…0))`.
  Completeness: a certificate `c` with `|c| ≤ p(n)` is `dec` of the counter
  `0…0 1 c` of length `P(n)`, which is reached (`inc_cover`, `dec_pad`).
  Soundness: `dec` of a length-`P(n)` counter has length ≤ `p(n)`
  (`dec_length`). So the search ranges over exactly the certificates of
  length ≤ `p(n)` (the empty certificate twice, harmlessly).
- *Space of every stage is polynomial.*
  - Front end: polynomial time, hence space `n + c₀·time(n)`
    (`SpaceComputable.of_within`, from `spaceBounded_of_time`).
  - Check: polynomial time `q` (`check_computes`), hence space
    `τ(m) = m + c_g·q(m)` in the state length `m`.
  - Search: `enum_space` gives `τ(m) + (m + 2) + c·(m + 2)`, with the bound
    `B` fixed through the induction over rounds (`en_main_tr`), using that a
    round preserves the state length. Independent of the number of rounds.
  - Post-processing transducer: polynomial time, hence polynomial space.
  - Compositions: `comp_len` adds the stage bounds plus
    `ℓ + c·(2ℓ + 2)` for the transfer of the intermediate string of length
    `ℓ(n) = n + P(n) + 1`.
  The final bound is closed under the `PB` ("polynomially bounded") rules by
  a tactic block; had any stage been super-polynomial that block could not
  have been accepted. No exponential quantity appears in any space bound.
- *Choice.* The only `Classical.choose` in the file (line 860) picks the
  *step count* of a run whose existence is proved, inside a `Prop`-valued
  existence statement. The machine (`enTM …`, `compTM …`) is fixed before the
  input is introduced, and the shape of `InPSPACE` (`∃ C p, ∀ x`) makes
  input-dependence impossible in any case.

## 5. Hole search

Whole-word search of `PSpace.lean` for `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`,
`macro`, `notation`, `syntax`, `elab`, `infix`, `#eval`, `partial`,
`decreasing_by`, `termination_by`, `import all`, `instance`, `attribute`,
`private`, `local`, `noncomputable`, `irreducible`, `unseal`: **no
occurrences**. Present and benign: `@[expose] public section` (line 118),
`omit [Fintype A] in` (672), `inferInstanceAs` for a structure field (897),
`open … in` (1126), `abbrev revΓ` (877), one `.choose` (860, discussed above).
Imports are three project modules and `Mathlib.Tactic`. The only commands
besides definitions and theorems are the sixteen `#print axioms` lines.

## 6. Recompilation and evidence

```
cd formalization && ./lakew env lean PvsNpCertificates/PSpace.lean
```

Exit 0, no warnings, 16 output lines, byte-identical to
[`replay-PSpace.txt`](../../formalization/evidence/replay-PSpace.txt)
(`cmp` clean; SHA-256 `56f98efe…1f9947` for both). Source SHA-256 at audit
time: `e2b57265…231f0a8c`. Every line reports exactly
`[propext, Classical.choice, Quot.sound]`. `PSpace` is imported by the root
module `PvsNpCertificates.lean`, so the replay script covers it. `lakew build`
and the replay script were not run (outside this audit's remit).

Doc-named declarations and their axiom lines:

| Declaration | `#print axioms` line |
| --- | --- |
| `SpaceBounded`, `InPSPACE` | definitions; not applicable |
| `SpaceBounded.total_le`, `SpaceBounded.input_le` | yes |
| `inPSPACE_of_inP`, `inPSPACE_of_inNP`, `inPSPACE_of_inCoNP` | yes |
| `inEXP_of_inPSPACE`, `inPSPACE_complement` | yes |
| `inPSPACE_empty`, `inPSPACE_univ` | yes |
| `p_np_pspace_exp_chain`, `pNeNP_or_np_ne_pspace_or_pspace_ne_exp` | yes |
| `inPSPACE_iff_spaceComputable` | yes |
| `PSp.halt_time_bound`, `PSp.comp_space`, `PSp.enum_space` | yes |
| `PSp.symSet_finite`, `PSp.run_stkOK`, `PSp.cfgCode_inj`, `PSp.no_repeat`, `PSp.halting_steps_lt_card`, `PSp.spaceBounded_of_time`, `PSp.all_iter_iff`, `PSp.ps_front`, `PSp.Tr.of_emb`, `PSp.Tr.of_growth` (named only in the file header) | no own line; each is used in the proof of a printed theorem, so covered transitively |

## 7. Documentation points

No sentence in the three documents is false. Four low-severity points.

**D1 (low). Audit status is stale.** PROGRESS:

> Status: **kernel-checked; headline statements confirmed by the synthesizing
> agent; not yet independently audited.** Classical.

Replacement:

> Status: **kernel-checked; independently audited**
> ([report](../research/reports/2026-12-24-pspace-independent-audit.md)).
> Classical.

**D2 (low). The intra-step bound is stated as fact without its status.**
PROGRESS:

> growth inside a single step is not measured, which adds at most a machine
> constant.

The source file marks this remark as informal; PROGRESS does not. Replacement:

> growth inside a single step is not measured; it adds at most the machine
> constant `Composition.pushBound M` (not proved in the repository; checked in
> a scratch Lean file by the independent audit).

(Optionally move the audit's `peak_le` into `PSpace.lean` and cite it.)

**D3 (low; omission). No statement that equivalence with textbook PSPACE is
unformalized.** PROGRESS lists the conventions but does not say what connects
this class to the single-tape one, while elsewhere the repository advertises
single-tape bridges, which a reader may assume cover space. Add after the
"Conventions to know" paragraph:

> That this class equals polynomial space on single-tape (or work-tape)
> machines is standard but **not formalized**: the single-tape equivalences in
> this repository are for the time classes only.

**D4 (low). README names PSPACE without saying the definition is local.**
README, "Sanity checks" row:

> P ⊆ NP ⊆ PSPACE ⊆ EXP with P ≠ EXP

Replacement:

> P ⊆ NP ⊆ PSPACE ⊆ EXP with P ≠ EXP (PSPACE as defined for this machine
> model: polynomially many stack symbols, halting required)

Checked and found accurate: the PROGRESS description of `SpaceBounded` and
`InPSPACE`; "P ⊆ NP ⊆ PSPACE ⊆ EXP"; the description of the disjunction as
carrying no information; "at most `2^(d(S+1))` configurations"; "reuses the
enumeration machine … without its exponential fuel"; "about 1250 lines"
(1246); the LEAN_VERIFICATION list; the file header, including "Savitch-free"
and "Nothing here separates P from PSPACE, NP from PSPACE, or PSPACE from EXP
individually".

## Unresolved steps and next obligations

1. **Space equivalence with a single-tape model** (section 2.3). Concrete
   obligation: define single-tape `SpaceBounded` (cells visited) and prove the
   two simulations preserve polynomial space, reusing the machines of
   `SingleTapeToStack.lean` and `StackToSingleTape.lean`.
2. **Intra-step bound in the repository.** Port `peak`/`peak_le` from section
   2.2, or keep the remark flagged as informal.
3. Not attempted here and not claimed by the file: Savitch's theorem, NPSPACE,
   a PSPACE-complete language, a space hierarchy, or any individual
   separation among P, NP, PSPACE, EXP.

## Scope of this review

Performed: statement extraction; definition review down to Mathlib; written
equivalence argument; four scratch theorems (non-triviality, generic
disjunction, halting-run form of `SpaceBounded`, intra-step bound);
statement-level reading of both substantive proofs; hole search; recompilation
and byte comparison with evidence; documentation comparison. Not performed:
line-by-line proof reading (kernel-trusted); `lakew build`; the replay script;
re-audit of imported files.

Replay of the scratch checks: save the code blocks of sections 2.2 and 3 (the
latter under `import PvsNpCertificates.PSpace` and
`open PvsNpCertificates Turing Computability`) to a file outside the
repository and run `cd formalization && ./lakew env lean <absolute path>`.
