module

public import PvsNpCertificates.SingleTape
public import PvsNpCertificates.NotAllInP
public import PvsNpCertificates.Composition
public import Mathlib.Computability.TuringMachine.StackTuringMachine
public import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

/-!
Multi-stack polynomial time implies single-tape polynomial time.

Main result, fully proved (no hypotheses beyond those in its statement):

  `singleTape_of_tm2 : Nonempty (TM2ComputableInPolyTime ea encodeBool g) →
     SingleTapePolyTime ea g`

with the consequences `singleTapeInP_of_inP` and `singleTapeInNP_of_inNP`.
This is one direction of the comparison between the machine model of
`Statement.lean` and the single-tape model of `SingleTape.lean`. The converse
direction is not in this file.

## Route

Mathlib already simulates `TM2` (stacks) by `TM1` (`Turing.TM2to1`: the stacks
are tracks of one tape, a marked cell is the common bottom) and `TM1` by `TM0`
(`Turing.TM1to0`), but without step counts, with an infinite state type, with
a tape alphabet that is finite only if every stack alphabet is, and from a
prepared initial tape. This file adds exactly what is missing.

* S1 `Steps`, `steps_sim`: runs with exact step counts and a timed version of
  simulation: if each source step from a `Good` configuration costs at most
  `C` target steps, `t` source steps cost at most `t * C`.
* S2 `tm1to0_stmt`, `tm1to0_step`, `tm1to0_run`: a `TM1` step costs at most
  `wdepth + 1` steps of `TM1to0.tr`.
* S3 `go_steps`, `ret_steps`, `tm2to1_stmt`, `tm2to1_step`, `stk_length_run`,
  `tm2to1_run`: a `TM2` step costs at most `1 + A * (2 * (H + A) + 2)` steps
  of `TM2to1.tr`, where `A` bounds the stack actions per statement and `H`
  the stack heights; heights grow by at most `P` per step. The combinatorial
  heart (`TM2to1.tr_respects_aux₂`, the effect of one stack action on the
  tracks) is reused from Mathlib unchanged.
* S4 finiteness. Stack alphabets: `NotAllInP.run_sim` replaces the machine by
  a step-for-step equivalent one whose stacks all use `Fin a`, so the track
  alphabet is a `Fintype`. States: `restrict` cuts a `TM0` machine down to a
  supporting set of states (`restrict_run`), and Mathlib's `tr_supports`
  lemmas provide a finite supporting set.
* S5 input and output conventions. `TM2to1` expects the input stack reversed
  along the tape with the head on the marked bottom cell. Reversing a tape is
  avoided by running the *mirror image* of the emulator (`mirror`,
  `mirror_run`): in the mirrored layout the input is already in place and
  only the head position and the mark are wrong. `wrap` therefore scans right
  to the first blank, steps back, marks that cell (`wrap_pre`,
  `length + 2` steps, `pre_tape`), runs the inner machine, and when it stops
  takes one more step into a state `done b`, where `b` is read off the output
  track of the scanned cell (`head_readOut`). `package` assembles these;
  `core` is the theorem for machines with finite stack alphabets.

## Time bound

If the stack machine runs in time `p(n)`, the single-tape machine runs in
time `n + 3 + 3 * p(n) * (1 + A * (2 * (n + P * p(n) + A) + 2))`, quadratic
in `p(n)`. Here `A` and `P` are constants of the machine.

## What is used and what is not

No new axioms. Nothing here bears on whether `PEqNP` or `PNeNP` holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability StateTransition Function

namespace StackToSingleTape

/-! ### S1. Runs with step counts -/

/-- `Steps f n a b`: exactly `n` applications of the partial step function `f`
lead from `a` to `b`. -/
def Steps {α : Type} (f : α → Option α) (n : ℕ) (a b : α) : Prop :=
  (flip bind f)^[n] (some a) = some b

section Generic

variable {α : Type} {f : α → Option α}

theorem Steps.zero (f : α → Option α) (a : α) : Steps f 0 a a := rfl

theorem Steps.head {a b c : α} {n : ℕ} (h : f a = some b) (h' : Steps f n b c) :
    Steps f (n + 1) a c := by
  have e : flip bind f (some a) = some b := h
  unfold Steps
  rw [iterate_succ_apply, e]
  exact h'

theorem Steps.single {a b : α} (h : f a = some b) : Steps f 1 a b :=
  Steps.head h (Steps.zero f b)

theorem Steps.trans {a b c : α} {m n : ℕ} (h : Steps f m a b) (h' : Steps f n b c) :
    Steps f (m + n) a c := by
  unfold Steps
  rw [Nat.add_comm, iterate_add_apply, h]
  exact h'

/-- Two configurations with the same successor have the same nonempty runs. -/
theorem Steps.congr_head {a a' c : α} {n : ℕ} (h : f a = f a') (h' : Steps f (n + 1) a' c) :
    Steps f (n + 1) a c := by
  have e : flip bind f (some a) = flip bind f (some a') := h
  have h'' : (flip bind f)^[n + 1] (some a') = some c := h'
  unfold Steps
  rw [iterate_succ_apply] at h'' ⊢
  rw [e]
  exact h''

/-- Timed simulation. Suppose every step of `f` from a configuration that is
`Good` is simulated by at most `C` steps of `g`, preserving the relation `R`.
Then a run of `t` steps of `f` through `Good` configurations is simulated by
at most `t * C` steps of `g`. -/
theorem steps_sim {A B : Type} (f : A → Option A) (g : B → Option B) (R : A → B → Prop)
    (Good : A → Prop) (C : ℕ)
    (h : ∀ a a' b, R a b → Good a → f a = some a' → ∃ n ≤ C, ∃ b', R a' b' ∧ Steps g n b b')
    (t : ℕ) : ∀ (a a' : A) (b : B), R a b → Steps f t a a' →
      (∀ j < t, ∀ c, Steps f j a c → Good c) →
      ∃ n ≤ t * C, ∃ b', R a' b' ∧ Steps g n b b' := by
  induction t with
  | zero =>
    intro a a' b hR hrun _
    have e : some a = some a' := hrun
    cases e
    exact ⟨0, Nat.zero_le _, b, hR, Steps.zero g b⟩
  | succ t ih =>
    intro a a' b hR hrun hC
    have hrun' : (flip bind f)^[t] (f a) = some a' := by
      have h1 : (flip bind f)^[t + 1] (some a) = some a' := hrun
      rw [iterate_succ_apply] at h1
      exact h1
    cases hfa : f a with
    | none =>
      rw [hfa, iter_none] at hrun'
      cases hrun'
    | some a₁ =>
      rw [hfa] at hrun'
      obtain ⟨n₁, hn₁, b₁, hR₁, hs₁⟩ :=
        h a a₁ b hR (hC 0 (Nat.succ_pos t) a (Steps.zero f a)) hfa
      obtain ⟨n₂, hn₂, b₂, hR₂, hs₂⟩ := ih a₁ a' b₁ hR₁ hrun'
        (fun j hj c hc => hC (j + 1) (Nat.succ_lt_succ hj) c (Steps.head hfa hc))
      refine ⟨n₁ + n₂, ?_, b₂, hR₂, hs₁.trans hs₂⟩
      rw [Nat.succ_mul]
      omega

end Generic

/-! ### S2. Timed simulation of `TM1` by `TM0` (Mathlib's `TM1to0`) -/

section TimedTM1to0

variable {Γ Λ σ : Type} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]

/-- The largest number of `move`/`write` nodes on a branch of a `TM1`
statement. -/
def wdepth : TM1.Stmt Γ Λ σ → ℕ
  | .move _ q => wdepth q + 1
  | .write _ q => wdepth q + 1
  | .load _ q => wdepth q
  | .branch _ q₁ q₂ => max (wdepth q₁) (wdepth q₂)
  | .goto _ => 0
  | .halt => 0

/-- Executing the remaining statement `q` in the translated `TM0` machine
takes between `1` and `wdepth q + 1` steps and arrives at the translation of
the `TM1` result. -/
theorem tm1to0_stmt (M : Λ → TM1.Stmt Γ Λ σ) (q : TM1.Stmt Γ Λ σ) (v : σ) (T : Tape Γ) :
    ∃ n, n ≤ wdepth q ∧ Steps (TM0.step (TM1to0.tr M)) (n + 1) ⟨(some q, v), T⟩
      (TM1to0.trCfg M (TM1.stepAux q v T)) := by
  induction q generalizing v T with
  | move d q ih =>
    obtain ⟨n, hn, hs⟩ := ih v (T.move d)
    exact ⟨n + 1, Nat.succ_le_succ hn, Steps.head rfl hs⟩
  | write a q ih =>
    obtain ⟨n, hn, hs⟩ := ih v (T.write (a T.1 v))
    exact ⟨n + 1, Nat.succ_le_succ hn, Steps.head rfl hs⟩
  | load a q ih =>
    obtain ⟨n, hn, hs⟩ := ih (a T.1 v) T
    exact ⟨n, hn, Steps.congr_head rfl hs⟩
  | branch p q₁ q₂ ih₁ ih₂ =>
    cases e : p T.1 v
    · obtain ⟨n, hn, hs⟩ := ih₂ v T
      have e1 : TM1.stepAux (.branch p q₁ q₂) v T = TM1.stepAux q₂ v T := by
        simp only [TM1.stepAux, e]
        rfl
      rw [e1]
      exact ⟨n, hn.trans (le_max_right _ _),
        Steps.congr_head (by simp only [TM0.step, TM1to0.tr, TM1to0.trAux, e]; rfl) hs⟩
    · obtain ⟨n, hn, hs⟩ := ih₁ v T
      have e1 : TM1.stepAux (.branch p q₁ q₂) v T = TM1.stepAux q₁ v T := by
        simp only [TM1.stepAux, e]
        rfl
      rw [e1]
      exact ⟨n, hn.trans (le_max_left _ _),
        Steps.congr_head (by simp only [TM0.step, TM1to0.tr, TM1to0.trAux, e]; rfl) hs⟩
  | goto l =>
    exact ⟨0, Nat.le_refl _, Steps.single congr(some (TM0.Cfg.mk _ $(Tape.write_self T)))⟩
  | halt =>
    exact ⟨0, Nat.le_refl _, Steps.single congr(some (TM0.Cfg.mk _ $(Tape.write_self T)))⟩

/-- One `TM1` step costs at most `D + 1` steps of the translated `TM0`
machine, if every statement of the program has `wdepth ≤ D`. -/
theorem tm1to0_step (M : Λ → TM1.Stmt Γ Λ σ) (D : ℕ) (hD : ∀ l, wdepth (M l) ≤ D)
    (c c' : TM1.Cfg Γ Λ σ) (h : TM1.step M c = some c') :
    ∃ n ≤ D + 1, Steps (TM0.step (TM1to0.tr M)) n (TM1to0.trCfg M c) (TM1to0.trCfg M c') := by
  obtain ⟨l, v, T⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM1.stepAux (M l) v T) = some c' := h
    cases h'
    obtain ⟨n, hn, hs⟩ := tm1to0_stmt M (M l) v T
    exact ⟨n + 1, Nat.succ_le_succ (hn.trans (hD l)), hs⟩

/-- A `TM1` run of `t` steps is simulated by at most `t * (D + 1)` steps of
the translated `TM0` machine. -/
theorem tm1to0_run (M : Λ → TM1.Stmt Γ Λ σ) (D : ℕ) (hD : ∀ l, wdepth (M l) ≤ D) (t : ℕ)
    (c c' : TM1.Cfg Γ Λ σ) (h : Steps (TM1.step M) t c c') :
    ∃ n ≤ t * (D + 1),
      Steps (TM0.step (TM1to0.tr M)) n (TM1to0.trCfg M c) (TM1to0.trCfg M c') := by
  obtain ⟨n, hn, b', hb', hs⟩ := steps_sim (TM1.step M) (TM0.step (TM1to0.tr M))
    (fun a b => TM1to0.trCfg M a = b) (fun _ => True) (D + 1)
    (fun a a' b hR _ hstep => by
      subst hR
      obtain ⟨n, hn, hs⟩ := tm1to0_step M D hD a a' hstep
      exact ⟨n, hn, _, rfl, hs⟩)
    t c c' _ rfl h (fun _ _ _ _ => trivial)
  subst hb'
  exact ⟨n, hn, hs⟩

end TimedTM1to0

/-! ### S3. Timed simulation of `TM2` by `TM1` (Mathlib's `TM2to1`) -/

section TimedTM2to1

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The largest number of stack actions on a branch of a `TM2` statement. -/
def acts : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => acts q + 1
  | .peek _ _ q => acts q + 1
  | .pop _ _ q => acts q + 1
  | .load _ q => acts q
  | .branch _ q₁ q₂ => max (acts q₁) (acts q₂)
  | .goto _ => 0
  | .halt => 0

omit [DecidableEq K] in
theorem acts_run {k : K} (s : TM2to1.StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ) :
    acts (TM2to1.stRun s q) = acts q + 1 := by
  cases s <;> rfl

open TM2to1 in
/-- Walking right from the bottom marker to the top of stack `k`: one `TM1`
step per cell. -/
theorem go_steps (M : Λ → TM2.Stmt Γ Λ σ) {k : K} (o : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ)
    (v : σ) {S : List (Γ k)} {L : ListBlank (∀ k, Option (Γ k))}
    (hL : L.map (proj k) = ListBlank.mk (S.map some).reverse) (n : ℕ) (H : n ≤ S.length) :
    Steps (TM1.step (TM2to1.tr M)) n ⟨some (Λ'.go k o q), v, Tape.mk' ∅ (addBottom L)⟩
      ⟨some (Λ'.go k o q), v, (Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩ := by
  induction n with
  | zero => exact Steps.zero _ _
  | succ n IH =>
    refine (IH (le_of_lt H)).trans (Steps.single ?_)
    rw [iterate_succ_apply']
    simp only [TM1.step, TM1.stepAux, TM2to1.tr, Tape.mk'_nth_nat, Tape.move_right_n_head,
      addBottom_nth_snd]
    rw [stk_nth_val _ hL, List.getElem?_eq_getElem]
    · rfl
    · rwa [List.length_reverse]

open TM2to1 in
/-- Walking back left to the bottom marker: one `TM1` step per cell. -/
theorem ret_steps (M : Λ → TM2.Stmt Γ Λ σ) (q : TM2.Stmt Γ Λ σ) (v : σ)
    (L : ListBlank (∀ k, Option (Γ k))) (n : ℕ) :
    Steps (TM1.step (TM2to1.tr M)) n
      ⟨some (Λ'.ret q), v, (Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩
      ⟨some (Λ'.ret q), v, Tape.mk' ∅ (addBottom L)⟩ := by
  induction n with
  | zero => exact Steps.zero _ _
  | succ n IH =>
    refine Steps.head ?_ IH
    simp only [TM1.step]
    rw [Option.some_inj, TM2to1.tr, TM1.stepAux, Tape.move_right_n_head, Tape.mk'_nth_nat,
      addBottom_nth_succ_fst, TM1.stepAux, iterate_succ', Function.comp_apply,
      Tape.move_right_left]
    rfl

omit [DecidableEq K] in
theorem stWrite_length_le {k : K} (v : σ) (l : List (Γ k)) (s : TM2to1.StAct K Γ σ k) :
    (TM2to1.stWrite v l s).length ≤ l.length + 1 := by
  cases s <;> simp only [TM2to1.stWrite, List.length_cons, List.length_tail] <;> omega

open TM2to1 in
/-- Executing the translation of a `TM2` statement `q` from the bottom marker
costs at most `acts q * (2 * (H + acts q) + 2)` steps of `TM1`, where `H`
bounds all stack heights. -/
theorem tm2to1_stmt (M : Λ → TM2.Stmt Γ Λ σ) (q : TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)) (T : ListBlank (∀ k, Option (Γ k))) (H : ℕ),
      (∀ k, T.map (proj k) = ListBlank.mk ((S k).map some).reverse) →
      (∀ k, (S k).length ≤ H) →
      ∃ n ≤ acts q * (2 * (H + acts q) + 2), ∃ b, TrCfg (TM2.stepAux q v S) b ∧
        Steps (TM1.step (TM2to1.tr M)) n
          (TM1.stepAux (trNormal q) v (Tape.mk' ∅ (addBottom T))) b := by
  induction q using stmtStRec with
  | run k s q IH =>
    intro v S T H hT hH
    obtain ⟨T', hT', hrun⟩ := tr_respects_aux₂ (Λ := Λ)
      (q := TM1.Stmt.goto fun _ _ => Λ'.ret q) (v := v) hT s
    have hH' : ∀ k', (update S k (stWrite v (S k) s) k').length ≤ H + 1 := by
      intro k'
      by_cases hk : k' = k
      · subst hk
        rw [update_self]
        exact (stWrite_length_le v (S k') s).trans (Nat.succ_le_succ (hH k'))
      · rw [update_of_ne hk]
        exact (hH k').trans (Nat.le_succ H)
    obtain ⟨n', hn', b, hb, hs⟩ := IH (stVar v (S k) s) (update S k (stWrite v (S k) s)) T'
      (H + 1) hT' hH'
    have hgo := go_steps M s q v (hT k) _ le_rfl
    have hact : TM1.step (TM2to1.tr M)
        ⟨some (Λ'.go k s q), v, (Tape.move Dir.right)^[(S k).length] (Tape.mk' ∅ (addBottom T))⟩ =
        some ⟨some (Λ'.ret q), stVar v (S k) s,
          (Tape.move Dir.right)^[(update S k (stWrite v (S k) s) k).length]
            (Tape.mk' ∅ (addBottom T'))⟩ := by
      show some (TM1.stepAux (TM2to1.tr M (Λ'.go k s q)) v _) = _
      rw [TM2to1.tr, TM1.stepAux, Tape.move_right_n_head, Tape.mk'_nth_nat, addBottom_nth_snd,
        stk_nth_val _ (hT k), List.getElem?_eq_none (le_of_eq List.length_reverse),
        Option.isNone, cond, hrun, TM1.stepAux]
    have hret := ret_steps M q (stVar v (S k) s) T'
      (update S k (stWrite v (S k) s) k).length
    have hfin : TM1.step (TM2to1.tr M)
        ⟨some (Λ'.ret q), stVar v (S k) s, Tape.mk' ∅ (addBottom T')⟩ =
        some (TM1.stepAux (trNormal q) (stVar v (S k) s) (Tape.mk' ∅ (addBottom T'))) := by
      show some (TM1.stepAux (TM2to1.tr M (Λ'.ret q)) _ _) = _
      rw [TM2to1.tr, TM1.stepAux, Tape.mk'_head, addBottom_head_fst]
      rfl
    have htot := hgo.trans (Steps.head hact (hret.trans (Steps.head hfin hs)))
    rw [acts_run, trNormal_run, step_run]
    refine ⟨_, ?_, b, hb, htot⟩
    have h1 := hH k
    have h2 := hH' k
    have e : (acts q + 1) * (2 * (H + (acts q + 1)) + 2) =
        acts q * (2 * (H + 1 + acts q) + 2) + (2 * (H + acts q + 1) + 2) := by ring
    rw [e]
    omega
  | load a q IH =>
    intro v S T H hT hH
    exact IH (a v) S T H hT hH
  | branch p q₁ q₂ IH₁ IH₂ =>
    intro v S T H hT hH
    have hmono : ∀ a b : ℕ, a ≤ b → a * (2 * (H + a) + 2) ≤ b * (2 * (H + b) + 2) :=
      fun a b h => Nat.mul_le_mul h (by omega)
    unfold TM2.stepAux trNormal TM1.stepAux
    beta_reduce
    cases p v
    · obtain ⟨n, hn, b, hb, hs⟩ := IH₂ v S T H hT hH
      exact ⟨n, hn.trans (hmono _ _ (le_max_right _ _)), b, hb, hs⟩
    · obtain ⟨n, hn, b, hb, hs⟩ := IH₁ v S T H hT hH
      exact ⟨n, hn.trans (hmono _ _ (le_max_left _ _)), b, hb, hs⟩
  | goto l =>
    intro v S T H hT hH
    exact ⟨0, Nat.zero_le _, _, ⟨_, hT⟩, Steps.zero _ _⟩
  | halt =>
    intro v S T H hT hH
    exact ⟨0, Nat.zero_le _, _, ⟨_, hT⟩, Steps.zero _ _⟩

open TM2to1 in
/-- One `TM2` step costs at most `1 + A * (2 * (H + A) + 2)` steps of the
`TM1` emulator, where `A` bounds the number of stack actions of every
statement and `H` bounds all stack heights before the step. -/
theorem tm2to1_step (M : Λ → TM2.Stmt Γ Λ σ) (A : ℕ) (hA : ∀ l, acts (M l) ≤ A) (H : ℕ)
    (c c' : TM2.Cfg Γ Λ σ) (b : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) (hR : TrCfg c b)
    (hH : ∀ k, (c.stk k).length ≤ H) (h : TM2.step M c = some c') :
    ∃ n ≤ 1 + A * (2 * (H + A) + 2), ∃ b', TrCfg c' b' ∧
      Steps (TM1.step (TM2to1.tr M)) n b b' := by
  obtain @⟨- | l, v, S, L, hT⟩ := hR
  · cases h
  · have h' : some (TM2.stepAux (M l) v S) = some c' := h
    cases h'
    obtain ⟨n, hn, b', hb', hs⟩ := tm2to1_stmt M (M l) v S L H hT hH
    refine ⟨n + 1, ?_, b', hb', Steps.head rfl hs⟩
    have h1 : acts (M l) * (2 * (H + acts (M l)) + 2) ≤ A * (2 * (H + A) + 2) :=
      Nat.mul_le_mul (hA l) (by have := hA l; omega)
    omega

/-- Along a run, every stack grows by at most `P` per step, where `P` bounds
the number of pushes of every statement. -/
theorem stk_length_run (M : Λ → TM2.Stmt Γ Λ σ) (P : ℕ)
    (hP : ∀ l, Composition.maxPush (M l) ≤ P) (k : K) (j : ℕ) :
    ∀ c c' : TM2.Cfg Γ Λ σ, Steps (TM2.step M) j c c' →
      (c'.stk k).length ≤ (c.stk k).length + P * j := by
  induction j with
  | zero =>
    intro c c' h
    have e : some c = some c' := h
    cases e
    exact Nat.le_add_right _ _
  | succ j ih =>
    intro c c' h
    have h1 : (flip bind (TM2.step M))^[j + 1] (some c) = some c' := h
    rw [iterate_succ_apply] at h1
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      have e : flip bind (TM2.step M) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none := rfl
      rw [e, iter_none] at h1
      cases h1
    | some l =>
      have h2 := ih (TM2.stepAux (M l) v S) c' h1
      have h3 := Composition.stepAux_stk_length (M l) v S k
      have h4 := hP l
      have e : P * (j + 1) = P * j + P := Nat.mul_succ P j
      show (c'.stk k).length ≤ (S k).length + P * (j + 1)
      omega

open TM2to1 in
/-- **Timed `TM2 → TM1`.** A `TM2` run of `t` steps from a configuration with
all stacks of height at most `N` is simulated by the `TM1` emulator in at most
`t * (1 + A * (2 * (N + P * t + A) + 2))` steps. -/
theorem tm2to1_run (M : Λ → TM2.Stmt Γ Λ σ) (A P : ℕ) (hA : ∀ l, acts (M l) ≤ A)
    (hP : ∀ l, Composition.maxPush (M l) ≤ P) (N t : ℕ) (c c' : TM2.Cfg Γ Λ σ)
    (b : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) (hR : TrCfg c b)
    (hN : ∀ k, (c.stk k).length ≤ N) (h : Steps (TM2.step M) t c c') :
    ∃ n ≤ t * (1 + A * (2 * (N + P * t + A) + 2)), ∃ b', TrCfg c' b' ∧
      Steps (TM1.step (TM2to1.tr M)) n b b' := by
  refine steps_sim (TM2.step M) (TM1.step (TM2to1.tr M)) TrCfg
    (fun c => ∀ k, (c.stk k).length ≤ N + P * t) _
    (fun a a' b hR hG hstep => tm2to1_step M A hA (N + P * t) a a' b hR hG hstep)
    t c c' b hR h ?_
  intro j hj d hd k
  have h1 := stk_length_run M P hP k j c d hd
  have h2 := hN k
  have h3 : P * j ≤ P * t := Nat.mul_le_mul_left P (le_of_lt hj)
  omega

end TimedTM2to1

/-! ### S4. Machine-level plumbing on `TM0` -/

section MapRun

variable {α β : Type} {f : α → Option α} {g : β → Option β}

theorem Steps.succ_inv {a c : α} {n : ℕ} (h : Steps f (n + 1) a c) :
    ∃ b, f a = some b ∧ Steps f n b c := by
  have h1 : (flip bind f)^[n + 1] (some a) = some c := h
  rw [iterate_succ_apply] at h1
  cases hfa : f a with
  | none =>
    have e : flip bind f (some a) = none := hfa
    rw [e, iter_none] at h1
    cases h1
  | some b =>
    have e : flip bind f (some a) = some b := hfa
    rw [e] at h1
    exact ⟨b, rfl, h1⟩

/-- A map of configurations that carries steps to steps carries runs to runs
of the same length. -/
theorem Steps.map (emb : α → β) (h : ∀ a a', f a = some a' → g (emb a) = some (emb a'))
    (n : ℕ) : ∀ a b : α, Steps f n a b → Steps g n (emb a) (emb b) := by
  induction n with
  | zero =>
    intro a b hs
    have e : some a = some b := hs
    cases e
    exact Steps.zero g _
  | succ n ih =>
    intro a b hs
    obtain ⟨a₁, ha₁, hs₁⟩ := hs.succ_inv
    exact Steps.head (h a a₁ ha₁) (ih a₁ b hs₁)

end MapRun

section Restrict

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- The start state, as an element of a supporting set of states. -/
@[instance_reducible]
def subInhabited (M : TM0.Machine Γ Λ) (S : Set Λ) (hS : TM0.Supports M S) : Inhabited S :=
  ⟨⟨default, hS.1⟩⟩

open Classical in
/-- A `TM0` machine restricted to a supporting set of states. -/
noncomputable def restrict (M : TM0.Machine Γ Λ) (S : Set Λ) (hS : TM0.Supports M S) :
    @TM0.Machine Γ S (subInhabited M S hS) :=
  fun q a => (M q.1 a).bind fun x => if h : x.1 ∈ S then some (⟨x.1, h⟩, x.2) else none

/-- Forgetting that the state lies in the supporting set. -/
def subCfg (S : Set Λ) (c : TM0.Cfg Γ S) : TM0.Cfg Γ Λ := ⟨c.q.1, c.Tape⟩

omit [Inhabited Γ] in
theorem restrict_apply (M : TM0.Machine Γ Λ) (S : Set Λ) (hS : TM0.Supports M S) (q : S) (a : Γ)
    (q' : Λ) (s : TM0.Stmt Γ) (h : M q.1 a = some (q', s)) :
    restrict M S hS q a = some (⟨q', hS.2 h q.2⟩, s) := by
  have hq' : q' ∈ S := hS.2 h q.2
  unfold restrict
  rw [h]
  simp [hq']

theorem restrict_step (M : TM0.Machine Γ Λ) (S : Set Λ) (hS : TM0.Supports M S)
    (c : TM0.Cfg Γ S) (c' : TM0.Cfg Γ Λ) (h : TM0.step M (subCfg S c) = some c') :
    ∃ d, subCfg S d = c' ∧
      @TM0.step Γ S (subInhabited M S hS) _ (restrict M S hS) c = some d := by
  obtain ⟨q, T⟩ := c
  rcases Option.map_eq_some_iff.1 h with ⟨⟨q', s⟩, hM, rfl⟩
  have hM' : M q.1 T.1 = some (q', s) := hM
  have hr := restrict_apply M S hS q T.1 q' s hM'
  cases s with
  | move d =>
    refine ⟨⟨⟨q', hS.2 hM' q.2⟩, T.move d⟩, rfl, ?_⟩
    show Option.map _ (restrict M S hS q T.1) = _
    rw [hr]
    rfl
  | write a =>
    refine ⟨⟨⟨q', hS.2 hM' q.2⟩, T.write a⟩, rfl, ?_⟩
    show Option.map _ (restrict M S hS q T.1) = _
    rw [hr]
    rfl

theorem restrict_step_none (M : TM0.Machine Γ Λ) (S : Set Λ) (hS : TM0.Supports M S)
    (c : TM0.Cfg Γ S) (h : TM0.step M (subCfg S c) = none) :
    @TM0.step Γ S (subInhabited M S hS) _ (restrict M S hS) c = none := by
  obtain ⟨q, T⟩ := c
  have hM : M q.1 T.1 = none := Option.map_eq_none_iff.1 h
  show Option.map _ (restrict M S hS q T.1) = none
  unfold restrict
  rw [hM]
  rfl

/-- A run of the machine from a configuration with state in the supporting
set is a run of the restricted machine, of the same length. -/
theorem restrict_run (M : TM0.Machine Γ Λ) (S : Set Λ) (hS : TM0.Supports M S) (n : ℕ) :
    ∀ (c : TM0.Cfg Γ S) (c' : TM0.Cfg Γ Λ), Steps (TM0.step M) n (subCfg S c) c' →
      ∃ d, subCfg S d = c' ∧
        Steps (@TM0.step Γ S (subInhabited M S hS) _ (restrict M S hS)) n c d := by
  induction n with
  | zero =>
    intro c c' hs
    have e : some (subCfg S c) = some c' := hs
    cases e
    exact ⟨c, rfl, Steps.zero _ c⟩
  | succ n ih =>
    intro c c' hs
    obtain ⟨c₁, hc₁, hs₁⟩ := hs.succ_inv
    obtain ⟨d₁, rfl, hd₁⟩ := restrict_step M S hS c c₁ hc₁
    obtain ⟨d, hd, hsd⟩ := ih d₁ c' hs₁
    exact ⟨d, hd, Steps.head hd₁ hsd⟩

end Restrict

section Mirror

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- The opposite direction. -/
def flipDir : Dir → Dir
  | .left => .right
  | .right => .left

/-- A `TM0` statement with the direction of moves reversed. -/
def flipStmt : TM0.Stmt Γ → TM0.Stmt Γ
  | .move d => .move (flipDir d)
  | .write a => .write a

/-- The mirror image of a tape. -/
def flipTape (T : Tape Γ) : Tape Γ := ⟨T.head, T.right, T.left⟩

/-- The mirror image of a configuration. -/
def flipCfg (c : TM0.Cfg Γ Λ) : TM0.Cfg Γ Λ := ⟨c.q, flipTape c.Tape⟩

/-- The mirror image of a machine: left and right are exchanged. -/
def mirror (M : TM0.Machine Γ Λ) : TM0.Machine Γ Λ :=
  fun q a => (M q a).map fun x => (x.1, flipStmt x.2)

theorem flipTape_move (T : Tape Γ) (d : Dir) :
    flipTape (T.move d) = (flipTape T).move (flipDir d) := by
  cases T
  cases d <;> rfl

theorem mirror_step (M : TM0.Machine Γ Λ) (c : TM0.Cfg Γ Λ) :
    TM0.step (mirror M) (flipCfg c) = (TM0.step M c).map flipCfg := by
  obtain ⟨q, T⟩ := c
  show Option.map _ ((M q T.1).map _) = Option.map flipCfg (Option.map _ (M q T.1))
  rcases M q T.1 with _ | ⟨q', d | a⟩
  · rfl
  · exact congrArg some (congrArg (TM0.Cfg.mk q') (flipTape_move T d).symm)
  · rfl

theorem mirror_run (M : TM0.Machine Γ Λ) (n : ℕ) (c c' : TM0.Cfg Γ Λ)
    (h : Steps (TM0.step M) n c c') :
    Steps (TM0.step (mirror M)) n (flipCfg c) (flipCfg c') :=
  Steps.map flipCfg (fun a a' ha => by rw [mirror_step, ha]; rfl) n c c' h

end Mirror

section Wrap

/-- States of the wrapped machine: scan right over the input; step back onto
its last cell; run the inner machine; done, with an answer. -/
inductive WState (Λ : Type) : Type
  | scan : WState Λ
  | back : WState Λ
  | run : Λ → WState Λ
  | done : Bool → WState Λ
  deriving Fintype

variable {Γ Λ : Type} [Inhabited Γ] [DecidableEq Γ] [Inhabited Λ]

/-- The wrapped machine starts in `scan`. -/
@[instance_reducible]
def wInhabited (Λ : Type) : Inhabited (WState Λ) := ⟨WState.scan⟩

/-- The wrapped machine. It scans right to the first blank, steps back left,
applies `mark` to the cell there and starts the inner machine `M`. When `M`
has no transition, it records `r` of the state and scanned symbol in a halting
state. -/
def wrap (M : TM0.Machine Γ Λ) (mark : Γ → Γ) (r : Λ → Γ → Bool) :
    @TM0.Machine Γ (WState Λ) (wInhabited Λ)
  | .scan, a =>
    if a = default then some (.back, TM0.Stmt.move Dir.left)
    else some (.scan, TM0.Stmt.move Dir.right)
  | .back, a => some (.run default, TM0.Stmt.write (mark a))
  | .run q, a =>
    match M q a with
    | some x => some (.run x.1, x.2)
    | none => some (.done (r q a), TM0.Stmt.write a)
  | .done _, _ => none

/-- The answer of a state of the wrapped machine. -/
def wAccept : WState Λ → Bool
  | .done b => b
  | _ => false

/-- An inner configuration as a configuration of the wrapped machine. -/
def liftCfg (c : TM0.Cfg Γ Λ) : TM0.Cfg Γ (WState Λ) := ⟨.run c.q, c.Tape⟩

variable (M : TM0.Machine Γ Λ) (mark : Γ → Γ) (r : Λ → Γ → Bool)

theorem wrap_run_step (c c' : TM0.Cfg Γ Λ) (h : TM0.step M c = some c') :
    @TM0.step Γ (WState Λ) (wInhabited Λ) _ (wrap M mark r) (liftCfg c) = some (liftCfg c') := by
  obtain ⟨q, T⟩ := c
  rcases Option.map_eq_some_iff.1 h with ⟨⟨q', s⟩, hM, rfl⟩
  have hM' : M q T.1 = some (q', s) := hM
  have hw : wrap M mark r (.run q) T.1 = some (.run q', s) := by
    simp only [wrap, hM']
  show Option.map _ (wrap M mark r (.run q) T.1) = _
  rw [hw]
  rfl

theorem wrap_halt_step (q : Λ) (T : Tape Γ) (h : TM0.step M ⟨q, T⟩ = none) :
    @TM0.step Γ (WState Λ) (wInhabited Λ) _ (wrap M mark r) ⟨.run q, T⟩ =
      some ⟨.done (r q T.1), T.write T.1⟩ := by
  have hM : M q T.1 = none := Option.map_eq_none_iff.1 h
  have hw : wrap M mark r (.run q) T.1 = some (.done (r q T.1), TM0.Stmt.write T.1) := by
    simp only [wrap, hM]
  show Option.map _ (wrap M mark r (.run q) T.1) = _
  rw [hw]
  rfl

theorem wrap_done_step (b : Bool) (T : Tape Γ) :
    @TM0.step Γ (WState Λ) (wInhabited Λ) _ (wrap M mark r) ⟨.done b, T⟩ = none := rfl

theorem wrap_scan_step (T : Tape Γ) (h : T.1 ≠ default) :
    @TM0.step Γ (WState Λ) (wInhabited Λ) _ (wrap M mark r) ⟨.scan, T⟩ =
      some ⟨.scan, T.move Dir.right⟩ := by
  have hw : wrap M mark r .scan T.1 = some (.scan, TM0.Stmt.move Dir.right) := by
    simp only [wrap, h, ↓reduceIte]
  show Option.map _ (wrap M mark r .scan T.1) = _
  rw [hw]
  rfl

theorem wrap_blank_step (T : Tape Γ) (h : T.1 = default) :
    @TM0.step Γ (WState Λ) (wInhabited Λ) _ (wrap M mark r) ⟨.scan, T⟩ =
      some ⟨.back, T.move Dir.left⟩ := by
  have hw : wrap M mark r .scan T.1 = some (.back, TM0.Stmt.move Dir.left) := by
    simp only [wrap, h, ↓reduceIte]
  show Option.map _ (wrap M mark r .scan T.1) = _
  rw [hw]
  rfl

theorem wrap_back_step (T : Tape Γ) :
    @TM0.step Γ (WState Λ) (wInhabited Λ) _ (wrap M mark r) ⟨.back, T⟩ =
      some ⟨.run default, T.write (mark T.1)⟩ := rfl

/-- Scanning right over a block of non-blank cells. -/
theorem wrap_scan (l : List Γ) (hl : ∀ x ∈ l, x ≠ default) : ∀ l₀ : List Γ,
    Steps (@TM0.step Γ (WState Λ) (wInhabited Λ) _ (wrap M mark r)) l.length
      ⟨.scan, Tape.mk' (ListBlank.mk l₀) (ListBlank.mk l)⟩
      ⟨.scan, Tape.mk' (ListBlank.mk (l.reverse ++ l₀)) (ListBlank.mk [])⟩ := by
  induction l with
  | nil =>
    intro l₀
    exact Steps.zero _ _
  | cons x l ih =>
    intro l₀
    have hx : x ≠ default := hl x List.mem_cons_self
    have h1 := wrap_scan_step M mark r (Tape.mk' (ListBlank.mk l₀) (ListBlank.mk (x :: l))) hx
    rw [Tape.move_right_mk', ListBlank.head_mk, ListBlank.tail_mk, ListBlank.cons_mk] at h1
    have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) (x :: l₀)
    have e : (x :: l).reverse ++ l₀ = l.reverse ++ x :: l₀ := by simp
    rw [e]
    exact Steps.head h1 h2

/-- The whole preprocessing phase: from the raw input to the start of the
inner machine, with the head on the (marked) last input cell. -/
theorem wrap_pre (l : List Γ) (hl : ∀ x ∈ l, x ≠ default) :
    Steps (@TM0.step Γ (WState Λ) (wInhabited Λ) _ (wrap M mark r)) (l.length + 2)
      ⟨.scan, Tape.mk₁ l⟩
      ⟨.run default, Tape.mk' (ListBlank.mk l.reverse.tail)
        (ListBlank.cons (mark l.reverse.headI) (ListBlank.mk []))⟩ := by
  have h1 := wrap_scan M mark r l hl []
  rw [List.append_nil] at h1
  have h2 := wrap_blank_step M mark r (Tape.mk' (ListBlank.mk l.reverse) (ListBlank.mk [])) rfl
  rw [Tape.move_left_mk', ListBlank.head_mk, ListBlank.tail_mk] at h2
  have h3 := wrap_back_step M mark r
    (Tape.mk' (ListBlank.mk l.reverse.tail) (ListBlank.cons l.reverse.headI (ListBlank.mk [])))
  rw [Tape.write_mk', ListBlank.tail_cons] at h3
  exact h1.trans (Steps.head h2 (Steps.single h3))

end Wrap

/-! ### S5. Assembly -/

section Package

variable {Γ Λ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Inhabited Λ]

omit [Fintype Γ] [DecidableEq Γ] [Inhabited Λ] in
theorem flipTape_flipTape (T : Tape Γ) : flipTape (flipTape T) = T := rfl

/-- Packaging. Let `M₀` be a `TM0` machine with a finite supporting set of
states `F`. Suppose that, started in its mirror-image layout (head on the
marked last input cell, the input extending to the right in reverse), `M₀`
halts within the time budget with `r` of the scanned symbol equal to `g x`.
Then `g` is decided by a single-tape machine in polynomial time. -/
theorem package {α I : Type} (M₀ : TM0.Machine Γ Λ) (F : Finset Λ)
    (hF : TM0.Supports M₀ (↑F : Set Λ)) (mark : Γ → Γ) (r : Γ → Bool) (embed : I → Γ)
    (hemb : Injective embed) (hne : ∀ s, embed s ≠ default) (ea : α → List I) (g : α → Bool)
    (p : Polynomial ℕ)
    (h : ∀ x, ∃ (n₀ : ℕ) (qf : Λ) (T' : Tape Γ),
      n₀ + (ea x).length + 3 ≤ p.eval (ea x).length ∧
      Steps (TM0.step M₀) n₀
        ⟨default, flipTape (Tape.mk' (ListBlank.mk ((ea x).map embed).reverse.tail)
          (ListBlank.cons (mark ((ea x).map embed).reverse.headI) (ListBlank.mk [])))⟩
        ⟨qf, T'⟩ ∧
      TM0.step M₀ ⟨qf, T'⟩ = none ∧ r T'.head = g x) :
    SingleTapePolyTime ea g := by
  let iS : Inhabited (↑F : Set Λ) := subInhabited M₀ ↑F hF
  refine ⟨Γ, WState (↑F : Set Λ), inferInstance, inferInstance, inferInstance, wInhabited _,
    wrap (mirror (restrict M₀ ↑F hF)) mark (fun _ => r), embed, wAccept, p, hemb, hne,
    fun x => ?_⟩
  obtain ⟨n₀, qf, T', hle, hs, hhalt, hr⟩ := h x
  obtain ⟨d, hd, hsd⟩ := restrict_run M₀ ↑F hF n₀
    ⟨⟨default, hF.1⟩, flipTape (Tape.mk' (ListBlank.mk ((ea x).map embed).reverse.tail)
      (ListBlank.cons (mark ((ea x).map embed).reverse.headI) (ListBlank.mk [])))⟩ ⟨qf, T'⟩ hs
  have hdn := restrict_step_none M₀ ↑F hF d (by rw [hd]; exact hhalt)
  have hm := mirror_run (restrict M₀ ↑F hF) n₀ _ _ hsd
  have hmn : TM0.step (mirror (restrict M₀ ↑F hF)) (flipCfg d) = none := by
    rw [mirror_step, hdn]
    rfl
  have hw := Steps.map liftCfg (wrap_run_step (mirror (restrict M₀ ↑F hF)) mark (fun _ => r))
    n₀ _ _ hm
  have hpre := wrap_pre (mirror (restrict M₀ ↑F hF)) mark (fun _ => r) ((ea x).map embed)
    (by
      intro y hy
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
      exact hne s)
  have hfin := wrap_halt_step (mirror (restrict M₀ ↑F hF)) mark (fun _ => r) d.q
    (flipTape d.Tape) hmn
  have hT : d.Tape = T' := congrArg TM0.Cfg.Tape hd
  refine ⟨((ea x).map embed).length + 2 + n₀ + 1, ?_,
    ⟨.done (r (flipTape d.Tape).1), (flipTape d.Tape).write (flipTape d.Tape).1⟩, ?_,
    wrap_done_step _ _ _ _ _, ?_⟩
  · rw [List.length_map]
    omega
  · exact (hpre.trans hw).trans (Steps.single hfin)
  · show r (flipTape d.Tape).1 = g x
    rw [← hr, ← hT]
    rfl

end Package

section Core

theorem supportsStmt_univ {K : Type} {Γ : K → Type} {Λ σ : Type} [Fintype Λ]
    (q : TM2.Stmt Γ Λ σ) : TM2.SupportsStmt Finset.univ q := by
  induction q <;> simp_all [TM2.SupportsStmt]

theorem wdepth_trNormal {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    wdepth (TM2to1.trNormal (K := K) q) = 0 := by
  induction q <;> simp_all [TM2to1.trNormal, wdepth]

theorem wdepth_tr {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (l : TM2to1.Λ' K Γ Λ σ) : wdepth (TM2to1.tr M l) ≤ 2 := by
  cases l with
  | normal l =>
    rw [TM2to1.tr, wdepth_trNormal]
    exact Nat.zero_le _
  | go k s q => cases s <;> simp [TM2to1.tr, TM2to1.trStAct, wdepth]
  | ret q => simp [TM2to1.tr, wdepth, wdepth_trNormal]

variable {K : Type} [DecidableEq K] {Γ : K → Type}

/-- The tape cell holding the single symbol `c` on track `k`, unmarked. -/
def cell (k : K) (c : Γ k) : TM2to1.Γ' K Γ := (false, update (fun _ => none) k (some c))

/-- Set the bottom marker of a cell. -/
def markCell (a : TM2to1.Γ' K Γ) : TM2to1.Γ' K Γ := (true, a.2)

/-- Read the answer from track `k` of a cell. -/
def readOut (k : K) (acc : Γ k → Bool) (a : TM2to1.Γ' K Γ) : Bool := (a.2 k).elim false acc

theorem cell_snd (k : K) (c : Γ k) : (cell k c).2 k = some c := by
  show update (fun _ => none) k (some c) k = some c
  rw [update_self]

theorem cell_ne_default (k : K) (c : Γ k) : cell k c ≠ default := by
  intro h
  have h1 : (cell k c).2 k = (default : TM2to1.Γ' K Γ).2 k := by rw [h]
  have h3 : (default : TM2to1.Γ' K Γ).2 k = none := rfl
  rw [cell_snd, h3] at h1
  cases h1

theorem cell_injective (k : K) : Injective (cell (Γ := Γ) k) := by
  intro c c' h
  have h1 : (cell k c).2 k = (cell k c').2 k := by rw [h]
  rw [cell_snd, cell_snd] at h1
  exact Option.some.inj h1

/-- The tape left by the preprocessing phase is the mirror image of the
initial tape of Mathlib's `TM2to1` emulator. -/
theorem pre_tape (k : K) (L : List (Γ k)) :
    Tape.mk' (ListBlank.mk (L.map (cell k)).reverse.tail)
        (ListBlank.cons (markCell (L.map (cell k)).reverse.headI) (ListBlank.mk [])) =
      flipTape (Tape.mk₁ (TM2to1.trInit k L)) := by
  rw [← List.map_reverse]
  rfl

omit [DecidableEq K] in
open TM2to1 in
theorem head_readOut (k₁ : K) (acc : Γ k₁ → Bool) (o : Γ k₁)
    (L' : ListBlank (∀ k, Option (Γ k)))
    (h : L'.map (proj k₁) = ListBlank.mk (([o] : List (Γ k₁)).map some).reverse) :
    readOut k₁ acc (Tape.mk' ∅ (addBottom L')).head = acc o := by
  have h1 := congrArg ListBlank.head h
  rw [ListBlank.head_map] at h1
  have h2 : L'.head k₁ = some o := h1
  have h3 : (addBottom L').head = (true, L'.head) := ListBlank.head_cons _ _
  rw [Tape.mk'_head, h3]
  show (L'.head k₁).elim false acc = acc o
  rw [h2]
  rfl

variable [Fintype K] [∀ k, Fintype (Γ k)] {Λ σ : Type} [Fintype Λ] [Fintype σ]

/-- **Core theorem.** A `TM2` program with finitely many stacks, labels and
states, *all of whose stack alphabets are finite*, that decides `g` in
polynomial time (input on stack `k₀` through an injective symbol map, answer
as the single symbol left on stack `k₁`) yields a polynomial-time single-tape
decider for `g`. -/
theorem core {α I : Type} (M : Λ → TM2.Stmt Γ Λ σ) (k₀ k₁ : K) (main : Λ) (init : σ)
    (inp : I → Γ k₀) (hinp : Injective inp) (acc : Γ k₁ → Bool) (ea : α → List I)
    (g : α → Bool) (p : Polynomial ℕ)
    (hrun : ∀ x, ∃ t ≤ p.eval (ea x).length, ∃ o : Γ k₁, acc o = g x ∧
      Steps (TM2.step M) t ⟨some main, init, update (fun _ => []) k₀ ((ea x).map inp)⟩
        ⟨none, init, update (fun _ => []) k₁ [o]⟩) :
    SingleTapePolyTime ea g := by
  classical
  let _ : Inhabited Λ := ⟨main⟩
  let _ : Inhabited σ := ⟨init⟩
  have : Fintype (TM2to1.Γ' K Γ) := inferInstanceAs (Fintype (Bool × ∀ k, Option (Γ k)))
  obtain ⟨A, hA⟩ : ∃ A, ∀ l, acts (M l) ≤ A :=
    ⟨Finset.univ.sup fun l => acts (M l),
      fun l => Finset.le_sup (f := fun l => acts (M l)) (Finset.mem_univ l)⟩
  obtain ⟨P, hP⟩ : ∃ P, ∀ l, Composition.maxPush (M l) ≤ P :=
    ⟨Finset.univ.sup fun l => Composition.maxPush (M l),
      fun l => Finset.le_sup (f := fun l => Composition.maxPush (M l)) (Finset.mem_univ l)⟩
  have hS : TM0.Supports (TM1to0.tr (TM2to1.tr M))
      (↑(TM1to0.trStmts (TM2to1.tr M) (TM2to1.trSupp M Finset.univ)) : Set _) :=
    TM1to0.tr_supports (TM2to1.tr M)
      (TM2to1.tr_supports M ⟨Finset.mem_univ _, fun q _ => supportsStmt_univ (M q)⟩)
  refine package (TM1to0.tr (TM2to1.tr M)) _ hS markCell (readOut k₁ acc) (cell k₀ ∘ inp)
    ((cell_injective k₀).comp hinp) (fun s => cell_ne_default _ _) ea g
    (Polynomial.X + Polynomial.C 3 + Polynomial.C 3 * (p * (Polynomial.C 1 + Polynomial.C A *
      (Polynomial.C 2 * (Polynomial.X + Polynomial.C P * p + Polynomial.C A) +
        Polynomial.C 2)))) ?_
  intro x
  obtain ⟨t, ht, o, ho, hs⟩ := hrun x
  have hN : ∀ k, ((update (fun _ => []) k₀ ((ea x).map inp) : ∀ k, List (Γ k)) k).length ≤
      (ea x).length := by
    intro k
    by_cases h : k = k₀
    · subst h
      rw [update_self, List.length_map]
    · rw [update_of_ne h]
      exact Nat.zero_le _
  obtain ⟨n₁, hn₁, b', hb', hs₁⟩ := tm2to1_run M A P hA hP (ea x).length t _ _
    (TM1.init (TM2to1.trInit k₀ ((ea x).map inp))) (TM2to1.trCfg_init k₀ _) hN hs
  cases hb' with
  | mk L' hL' =>
    obtain ⟨n₀, hn₀, hs₀⟩ := tm1to0_run (TM2to1.tr M) 2 (wdepth_tr M) n₁ _ _ hs₁
    refine ⟨n₀, (none, init), Tape.mk' ∅ (TM2to1.addBottom L'), ?_, ?_, rfl, ?_⟩
    · have hX : n₁ ≤ p.eval (ea x).length *
          (1 + A * (2 * ((ea x).length + P * p.eval (ea x).length + A) + 2)) :=
        hn₁.trans (by gcongr)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      generalize p.eval (ea x).length *
        (1 + A * (2 * ((ea x).length + P * p.eval (ea x).length + A) + 2)) = X at hX ⊢
      omega
    · have e := pre_tape k₀ ((ea x).map inp)
      rw [List.map_map] at e
      rw [e]
      exact hs₀
    · have h1 := hL' k₁
      rw [update_self] at h1
      exact (head_readOut k₁ acc o L' h1).trans ho

end Core

end StackToSingleTape

open StackToSingleTape NotAllInP in
/-- **The hard direction.** Every Boolean function computed in polynomial
time by a multi-stack machine of `Statement.lean` is decided in polynomial
time by a single-tape Turing machine. -/
theorem singleTape_of_tm2 {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) (g : α → Bool) :
    Nonempty (TM2ComputableInPolyTime ea encodeBool g) → SingleTapePolyTime ea g := by
  rintro ⟨⟨⟨M, ia, oa⟩, p, hout⟩⟩
  let _ := M.kFin
  let _ := M.ΛFin
  let _ := M.σFin
  have : Finite (M.Γ M.k₀) := Finite.of_equiv αΓ ia.symm
  have : Finite (M.Γ M.k₁) := Finite.of_equiv Bool oa.symm
  let S : Set (Σ κ, M.Γ κ) :=
    (Set.range (Sigma.mk M.k₀) ∪ Set.range (Sigma.mk M.k₁)) ∪ ⋃ l, pushSyms (M.m l)
  have hS : S.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_iUnion fun l => pushSyms_finite (M.m l))
  have hS₀ : ∀ c : M.Γ M.k₀, (⟨M.k₀, c⟩ : Σ κ, M.Γ κ) ∈ S := fun c => Or.inl (Or.inl ⟨c, rfl⟩)
  have hS₁ : ∀ c : M.Γ M.k₁, (⟨M.k₁, c⟩ : Σ κ, M.Γ κ) ∈ S := fun c => Or.inl (Or.inr ⟨c, rfl⟩)
  have hSm : ∀ l, pushSyms (M.m l) ⊆ S := fun l q hq => Or.inr (Set.mem_iUnion.mpr ⟨l, hq⟩)
  obtain ⟨a, enc, henc⟩ := exists_injOn_fin S hS
  have hdec := decOf_enc S enc henc
  let eK := Fintype.equivFin M.K
  let eΛ := Fintype.equivFin M.Λ
  let eσ := Fintype.equivFin M.σ
  have hinj₀ : Injective (fun i : αΓ => enc ⟨M.k₀, ia.invFun i⟩) := by
    intro i j hij
    have h3 := henc (hS₀ _) (hS₀ _) hij
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h3
    exact ia.symm.injective h3
  have hinj₁ : ∀ b b' : Bool, enc ⟨M.k₁, oa.invFun b⟩ = enc ⟨M.k₁, oa.invFun b'⟩ → b = b' := by
    intro b b' hbb
    have h3 := henc (hS₁ _) (hS₁ _) hbb
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h3
    exact oa.symm.injective h3
  refine core (K := Fin (Fintype.card M.K)) (Γ := NΓ (Fintype.card M.K) a)
    (trProg eK eΛ eσ enc (decOf S enc) M.m) (eK M.k₀) (eK M.k₁) (eΛ M.main)
    (eσ M.initialState) (fun i : αΓ => enc ⟨M.k₀, ia.invFun i⟩) hinj₀
    (fun y => decide (y = enc ⟨M.k₁, oa.invFun true⟩)) ea g p (fun x => ?_)
  refine ⟨(hout x).steps, (hout x).steps_le_m, enc ⟨M.k₁, oa.invFun (g x)⟩, ?_, ?_⟩
  · cases hg : g x
    · exact decide_eq_false fun h => Bool.false_ne_true (hinj₁ _ _ h)
    · exact decide_eq_true rfl
  · have hx' : (flip bind (TM2.step M.m))^[(hout x).steps]
        (some ⟨some M.main, M.initialState,
          update (fun _ => []) M.k₀ ((ea x).map ia.invFun)⟩) =
        some ⟨none, M.initialState, update (fun _ => []) M.k₁ [oa.invFun (g x)]⟩ := by
      rw [← initList_eq', ← haltList_eq']
      exact (hout x).evals_in_steps
    have hrun := run_sim (eK := eK) (eΛ := eΛ) (eσ := eσ) S hdec M.m hSm M.k₀ M.k₁ M.main
      M.initialState _ (fun c _ => hS₀ c) _ _ hx'
    rw [List.map_map] at hrun
    exact hrun

/-- Every language in P is decided by a polynomial-time single-tape machine. -/
theorem singleTapeInP_of_inP {L : Language Bool} : InP L → SingleTapeInP L :=
  fun ⟨d, hd, hm⟩ => ⟨d, hd, singleTape_of_tm2 encodeBits d hm⟩

/-- Every language in NP has a polynomial-time single-tape verifier. -/
theorem singleTapeInNP_of_inNP {L : Language Bool} : InNP L → SingleTapeInNP L :=
  fun ⟨v, p, hm, hv⟩ => ⟨v, p, singleTape_of_tm2 encodePair v hm, hv⟩

#print axioms StackToSingleTape.steps_sim
#print axioms StackToSingleTape.tm1to0_run
#print axioms StackToSingleTape.tm2to1_run
#print axioms StackToSingleTape.package
#print axioms StackToSingleTape.core
#print axioms singleTape_of_tm2
#print axioms singleTapeInP_of_inP
#print axioms singleTapeInNP_of_inNP

end PvsNpCertificates
