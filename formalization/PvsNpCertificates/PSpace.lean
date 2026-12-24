module

public import PvsNpCertificates.ExpTime
public import PvsNpCertificates.NotAllInP
public import PvsNpCertificates.ConstantMachine
import Mathlib.Tactic

/-!
Polynomial space for the machine model of `Statement.lean`, and the chain
P ⊆ NP ⊆ PSPACE ⊆ EXP.

    def SpaceBounded (M : FinTM2) (inp : List (M.Γ M.k₀)) (S : ℕ) : Prop :=
      ∀ (t : ℕ) (c : TM2.Cfg M.Γ M.Λ M.σ),
        (flip bind (TM2.step M.m))^[t] (some (initList M inp)) = some c →
          ∀ k, (c.stk k).length ≤ S
    def InPSPACE (L : Language Bool) : Prop :=
      ∃ decide : List Bool → Bool, (∀ x, x ∈ L ↔ decide x = true) ∧
        ∃ (C : TM2Computable encodeBits encodeBool decide) (p : Polynomial ℕ),
          ∀ x, SpaceBounded C.tm (List.map C.inputAlphabet.invFun (encodeBits x))
            (p.eval x.length)
    theorem inPSPACE_of_inP : InP L → InPSPACE L
    theorem inPSPACE_of_inNP : InNP L → InPSPACE L
    theorem inPSPACE_of_inCoNP : InCoNP L → InPSPACE L
    theorem inEXP_of_inPSPACE : InPSPACE L → InEXP L
    theorem inPSPACE_complement : InPSPACE L → InPSPACE (complement L)
    theorem p_np_pspace_exp_chain :
        (∀ L, InP L → InNP L) ∧ (∀ L, InNP L → InPSPACE L) ∧ (∀ L, InPSPACE L → InEXP L)
    theorem pNeNP_or_np_ne_pspace_or_pspace_ne_exp :
        PNeNP ∨ (∃ L, InPSPACE L ∧ ¬ InNP L) ∨ (∃ L, InEXP L ∧ ¬ InPSPACE L)

## Status

All four stages are complete and nothing in this file is conditional: every
statement above is proved with no hypotheses beyond those displayed.

* S0: the definitions, `InPSPACE 0`, `InPSPACE ⊤`, closure under complement.
* S1: P ⊆ PSPACE.
* S2: PSPACE ⊆ EXP (counting configurations).
* S3: NP ⊆ PSPACE (exhaustive search that reuses its space and stops when its
  binary counter overflows), and the chain and disjunction above.

## The space measure

`SpaceBounded M inp S` says that in every configuration of the run of `M`
from the input configuration `initList M inp`, **each** stack holds at most
`S` symbols. Points an auditor should check:

* *Which configurations.* All configurations `(flip bind step)^[t]` reached
  after any number `t` of steps, the initial and the halting one included.
  After the machine has halted the iterate is `none`, so nothing is required.
* *Maximum over stacks, not the sum.* A machine has finitely many stacks, so
  the total number of symbols is at most `|K| * S`
  (`SpaceBounded.total_le`); for polynomial bounds the two measures define
  the same class.
* *The input stack counts.* The input is on a stack of the machine, so
  `|inp| ≤ S` (`SpaceBounded.input_le`): there is no read-only input tape
  and no sublinear space in this model. This is harmless for PSPACE.
* *Symbols, not bits.* Work-stack alphabets of `FinTM2` may be infinite, but
  only finitely many symbols can ever be on a stack (`PSp.symSet_finite`,
  `PSp.run_stkOK`), so a symbol is a constant number of bits per machine.
  The finite control (label and internal state) is not counted; it is
  constant per machine.
* *Steps are statement trees.* One step of `TM2` executes a whole statement
  tree, which may push and pop several symbols; only the configurations
  between steps are measured. Within a step a stack exceeds the measured
  value by at most `Composition.pushBound M`, a constant of the machine.
  (This intra-step remark is informal; only the bound between steps,
  `Composition.iterate_stk_length`, is formalised.)
* *Halting is required.* `InPSPACE` asks for a `TM2Computable`, that is, a
  machine that on every input halts in a clean halting configuration with
  the encoded answer on its output stack (`TM2Outputs`). No time bound is
  part of the definition. Without the halting requirement the definition
  would be meaningless; with it, a time bound `2 ^ poly` follows (S2).

## The proofs

* P ⊆ PSPACE: a step lengthens each stack by at most `pushBound M`
  (`Composition.iterate_stk_length`), so a run of `T` steps stays within
  `|inp| + pushBound M * T` (`PSp.spaceBounded_of_time`).
* PSPACE ⊆ EXP: encode the finitely many stack symbols of the machine
  injectively in some `Fin a` (as in `NotAllInP.lean`). A configuration with
  all stacks of length at most `B` is then determined by a code in the finite
  type `Option Λ × σ × (K → Fin B → Option (Fin a))` (`PSp.cfgCode_inj`). A
  halting deterministic run never repeats a configuration (`PSp.no_repeat`),
  so by the pigeonhole principle it has fewer steps than there are codes
  (`PSp.halting_steps_lt_card`), at most `2 ^ (d * (B + 1))` for a constant
  `d` of the machine (`PSp.halt_time_bound`). The same machine therefore
  decides the language within `2 ^ (d * (p(n) + 1))` steps.
* NP ⊆ PSPACE: the enumeration machine `ExpTime.enTM` is reused with a
  different stopping rule. `inEXP_of_inNP` drives it with `2 ^ poly` unary
  fuel marks, which takes exponential space; here the state carries no fuel
  (`PSp.psStart`) and the search stops after the round in which the binary
  certificate counter is all ones, detected through the carry of the
  increment at the end of the pass (`PSp.psFin`, `PSp.all_iter_iff`). The
  decider is the composition of a polynomial-time machine laying out the
  initial state (reverse, pad with `padPoly`, reverse, relabel;
  `PSp.ps_front`, using the reversal machine `PSp.revTM` written here), the
  enumeration machine around the polynomial-time check, and a transducer
  reading off the flag. Space is tracked with `PSp.Tr`, a run all of whose
  configurations satisfy a predicate: segments that embed a run of a
  component inherit its bound (`PSp.Tr.of_emb`), the remaining segments
  (transfer loops, each of length linear in the current string) are bounded
  by the per-step growth (`PSp.Tr.of_growth`). This gives the space of a
  composition (`PSp.comp_space`) and of the enumeration machine
  (`PSp.enum_space`); the latter does not depend on the number of rounds.

## What this is and is not

This is classical material (Savitch-free: only the trivial inclusions and the
configuration-counting argument). It has no bearing on whether P = NP. The
disjunction `pNeNP_or_np_ne_pspace_or_pspace_ne_exp` follows from the time
hierarchy statement `exists_inEXP_not_inP` by pure logic and, like
`pNeNP_or_np_ne_exp`, carries no information about which of the three
inclusions is strict. Nothing here separates P from PSPACE, NP from PSPACE,
or PSPACE from EXP individually, and neither `PEqNP` nor `PNeNP` is proved.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability StateTransition Function

/-- Every configuration of the run of `M` on the input `inp` (the initial
configuration, and the configuration after any number of steps while the
machine has not halted) has at most `S` symbols on each of its stacks. The
input stack is one of the stacks, so `S` is at least the input length. -/
def SpaceBounded (M : FinTM2) (inp : List (M.Γ M.k₀)) (S : ℕ) : Prop :=
  ∀ (t : ℕ) (c : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind (TM2.step M.m))^[t] (some (initList M inp)) = some c →
      ∀ k, (c.stk k).length ≤ S

/-- `L` is in PSPACE: some total Boolean function decides membership in `L`
and is computed by a machine (halting on every input with the encoded answer,
as `TM2Computable` requires) that on every input `x` never has more than
`p(length of x)` symbols on any stack, for a fixed polynomial `p`. No time
bound is required; `inEXP_of_inPSPACE` derives one. -/
def InPSPACE (L : Language Bool) : Prop :=
  ∃ decide : List Bool → Bool,
    (∀ x, x ∈ L ↔ decide x = true) ∧
    ∃ (C : TM2Computable encodeBits encodeBool decide) (p : Polynomial ℕ),
      ∀ x, SpaceBounded C.tm (List.map C.inputAlphabet.invFun (encodeBits x)) (p.eval x.length)

/-- A space bound may be increased. -/
theorem SpaceBounded.mono {M : FinTM2} {inp : List (M.Γ M.k₀)} {S S' : ℕ}
    (h : SpaceBounded M inp S) (hS : S ≤ S') : SpaceBounded M inp S' :=
  fun t c hc k => le_trans (h t c hc k) hS

/-- The input counts: a space bound is at least the length of the input. -/
theorem SpaceBounded.input_le {M : FinTM2} {inp : List (M.Γ M.k₀)} {S : ℕ}
    (h : SpaceBounded M inp S) : inp.length ≤ S := by
  have h₁ := h 0 (initList M inp) rfl M.k₀
  rw [PSubsetNP.initList_eq] at h₁
  have h₂ : (update (fun _ => []) M.k₀ inp : ∀ k, List (M.Γ k)) M.k₀ = inp := update_self ..
  simp only [h₂] at h₁
  exact h₁

/-- The total number of symbols on all stacks is at most the number of stacks
times the bound, so measuring the sum instead of the maximum changes a
polynomial bound by a constant factor only. -/
theorem SpaceBounded.total_le {M : FinTM2} {inp : List (M.Γ M.k₀)} {S : ℕ}
    (h : SpaceBounded M inp S) (t : ℕ) (c : TM2.Cfg M.Γ M.Λ M.σ)
    (hc : (flip bind (TM2.step M.m))^[t] (some (initList M inp)) = some c) :
    (@Finset.univ M.K M.kFin).sum (fun k => (c.stk k).length) ≤ @Fintype.card M.K M.kFin * S := by
  have h₁ := Finset.sum_le_card_nsmul (@Finset.univ M.K M.kFin) (fun k => (c.stk k).length) S
    (fun k _ => h t c hc k)
  simpa [Finset.card_univ] using h₁

namespace PSp

open _root_.PvsNpCertificates.Composition SingleTapeToStack DiagonalUpper

/-! ### Generic facts about runs -/

theorem iterate_some_of_le {α : Type} (f : α → Option α) (a b : α) (n t : ℕ)
    (h : (flip bind f)^[n] (some a) = some b) (ht : t ≤ n) :
    ∃ c, (flip bind f)^[t] (some a) = some c := by
  cases hc : (flip bind f)^[t] (some a) with
  | some c => exact ⟨c, rfl⟩
  | none =>
    exfalso
    have e : n = (n - t) + t := by omega
    rw [e, iterate_add_apply, hc, iterate_none] at h
    cases h

theorem iterate_none_of_gt {α : Type} (f : α → Option α) (a b : α) (n t : ℕ)
    (h : (flip bind f)^[n] (some a) = some b) (hb : f b = none) (ht : n < t) :
    (flip bind f)^[t] (some a) = none := by
  have e : t = (t - n - 1) + 1 + n := by omega
  rw [e, iterate_add_apply, h, iterate_succ_apply]
  have : flip bind f (some b) = none := hb
  rw [this, iterate_none]

theorem iterate_inv {α : Type} (f : α → Option α) (Inv : α → Prop)
    (hInv : ∀ a b, Inv a → f a = some b → Inv b) (a : α) (ha : Inv a) :
    ∀ (t : ℕ) (c : α), (flip bind f)^[t] (some a) = some c → Inv c := by
  intro t
  induction t with
  | zero =>
    intro c h
    cases h
    exact ha
  | succ t ih =>
    intro c h
    rw [iterate_succ_apply'] at h
    cases hc : (flip bind f)^[t] (some a) with
    | none =>
      rw [hc] at h
      cases h
    | some c' =>
      rw [hc] at h
      exact hInv c' c (ih c' hc) h

/-- A halting run does not repeat a configuration. -/
theorem no_repeat {α : Type} (f : α → Option α) (a b : α) (n i j : ℕ)
    (h : (flip bind f)^[n] (some a) = some b) (hb : f b = none) (hij : i < j) (hj : j ≤ n)
    (heq : (flip bind f)^[i] (some a) = (flip bind f)^[j] (some a)) : False := by
  have key : (flip bind f)^[n - (j - i)] (some a) = some b := by
    have e₁ : n - (j - i) = (n - j) + i := by omega
    have e₂ : n = (n - j) + j := by omega
    rw [e₁, iterate_add_apply, heq, ← iterate_add_apply, ← e₂]
    exact h
  have := iterate_none_of_gt f a b (n - (j - i)) n key hb (by omega)
  rw [this] at h
  cases h

/-- Pigeonhole: a halting run all of whose configurations are injectively
coded in a finite type is shorter than the size of that type. -/
theorem halting_steps_lt_card {α β : Type} [Fintype β] (f : α → Option α) (code : α → β)
    (Good : α → Prop) (hinj : ∀ x y, Good x → Good y → code x = code y → x = y)
    (a b : α) (n : ℕ) (h : (flip bind f)^[n] (some a) = some b) (hb : f b = none)
    (hgood : ∀ t c, (flip bind f)^[t] (some a) = some c → Good c) :
    n < Fintype.card β := by
  let g : Fin (n + 1) → β := fun i => code (((flip bind f)^[i.val] (some a)).getD a)
  have hg : Injective g := by
    intro i j hij
    obtain ⟨ci, hci⟩ := iterate_some_of_le f a b n i.val h (Nat.lt_succ_iff.mp i.2)
    obtain ⟨cj, hcj⟩ := iterate_some_of_le f a b n j.val h (Nat.lt_succ_iff.mp j.2)
    have hij' : code ci = code cj := by
      have := hij
      simp only [g, hci, hcj, Option.getD_some] at this
      exact this
    have hc : ci = cj := hinj _ _ (hgood _ _ hci) (hgood _ _ hcj) hij'
    have heq : (flip bind f)^[i.val] (some a) = (flip bind f)^[j.val] (some a) := by
      rw [hci, hcj, hc]
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact no_repeat f a b n i.val j.val h hb hlt (Nat.lt_succ_iff.mp j.2) heq
    · exact no_repeat f a b n j.val i.val h hb hlt (Nat.lt_succ_iff.mp i.2) heq.symm
  have := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin] at this
  omega

/-! ### Space bounds -/

theorem init_stk_length (M : FinTM2) (inp : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M inp).stk k).length ≤ inp.length := by
  rw [PSubsetNP.initList_eq]
  show ((update (fun _ => []) M.k₀ inp : ∀ k, List (M.Γ k)) k).length ≤ inp.length
  by_cases hk : k = M.k₀
  · subst hk
    rw [update_self]
  · rw [update_of_ne hk]
    simp

/-- A run that halts after `n` steps uses at most `|inp| + pushBound M * n`
cells on each stack. -/
theorem spaceBounded_of_time (M : FinTM2) (inp : List (M.Γ M.k₀)) (b : TM2.Cfg M.Γ M.Λ M.σ)
    (n : ℕ) (h : (flip bind (TM2.step M.m))^[n] (some (initList M inp)) = some b)
    (hb : TM2.step M.m b = none) : SpaceBounded M inp (inp.length + pushBound M * n) := by
  intro t c hc k
  by_cases ht : t ≤ n
  · have h₁ := iterate_stk_length M k t (initList M inp) c hc
    have h₂ := init_stk_length M inp k
    have h₃ := Nat.mul_le_mul_left (pushBound M) ht
    omega
  · have := iterate_none_of_gt (TM2.step M.m) (initList M inp) b n t h hb (by omega)
    rw [this] at hc
    cases hc

/-! ### Counting configurations -/

section Count

variable (M : FinTM2)

/-- The symbols that can occur on the stacks of `M`: input symbols and pushed symbols. -/
def symSet : Set (Σ κ, M.Γ κ) :=
  Set.range (Sigma.mk M.k₀) ∪ ⋃ l, NotAllInP.pushSyms (M.m l)

theorem symSet_finite : (symSet M).Finite := by
  have := M.ΛFin
  have := M.σFin
  have := M.Γk₀Fin
  exact (Set.finite_range _).union (Set.finite_iUnion fun l => NotAllInP.pushSyms_finite (M.m l))

/-- Along a run from an input configuration all stack symbols lie in `symSet M`. -/
theorem run_stkOK (inp : List (M.Γ M.k₀)) (t : ℕ) (c : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind (TM2.step M.m))^[t] (some (initList M inp)) = some c) :
    NotAllInP.StkOK (symSet M) c.stk := by
  have := M.kFin
  have := M.ΛFin
  have := M.σFin
  obtain ⟨a, enc, henc⟩ := NotAllInP.exists_injOn_fin (symSet M) (symSet_finite M)
  have hdec := NotAllInP.decOf_enc (symSet M) enc henc
  have hSm : ∀ l, NotAllInP.pushSyms (M.m l) ⊆ symSet M :=
    fun l p hp => Or.inr (Set.mem_iUnion.mpr ⟨l, hp⟩)
  refine iterate_inv (TM2.step M.m) (fun c => NotAllInP.StkOK (symSet M) c.stk)
    (fun c b hc hb => NotAllInP.step_inv (Fintype.equivFin M.K) (Fintype.equivFin M.Λ)
      (Fintype.equivFin M.σ) (symSet M) hdec M.m hSm c b hc hb) (initList M inp) ?_ t c h
  rw [NotAllInP.initList_eq']
  exact NotAllInP.stkOK_update (symSet M) _ (fun κ g hg => absurd hg List.not_mem_nil) M.k₀ inp
    (fun g _ => Or.inl ⟨g, rfl⟩)

/-- The code of a configuration with stacks of length at most `B`. -/
def cfgCode {a : ℕ} (enc : (Σ κ, M.Γ κ) → Fin a) (B : ℕ) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    Option M.Λ × M.σ × (M.K → Fin B → Option (Fin a)) :=
  (c.l, c.var, fun k i => ((c.stk k)[i.val]?).map (fun g => enc ⟨k, g⟩))

theorem cfgCode_inj {a : ℕ} (enc : (Σ κ, M.Γ κ) → Fin a) (henc : Set.InjOn enc (symSet M))
    (B : ℕ) (x y : TM2.Cfg M.Γ M.Λ M.σ)
    (hx : NotAllInP.StkOK (symSet M) x.stk ∧ ∀ k, (x.stk k).length ≤ B)
    (hy : NotAllInP.StkOK (symSet M) y.stk ∧ ∀ k, (y.stk k).length ≤ B)
    (h : cfgCode M enc B x = cfgCode M enc B y) : x = y := by
  obtain ⟨xl, xv, xs⟩ := x
  obtain ⟨yl, yv, ys⟩ := y
  simp only [cfgCode, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  subst h₁ h₂
  have hs : xs = ys := by
    funext k
    apply List.ext_getElem?
    intro i
    by_cases hi : i < B
    · have h₄ := congrFun (congrFun h₃ k) ⟨i, hi⟩
      simp only at h₄
      cases hxi : (xs k)[i]? with
      | none =>
        rw [hxi] at h₄
        cases hyi : (ys k)[i]? with
        | none => rfl
        | some gy => rw [hyi] at h₄; cases h₄
      | some gx =>
        rw [hxi] at h₄
        cases hyi : (ys k)[i]? with
        | none => rw [hyi] at h₄; cases h₄
        | some gy =>
          rw [hyi] at h₄
          have h₅ : enc ⟨k, gx⟩ = enc ⟨k, gy⟩ := Option.some.inj h₄
          have h₆ := henc (hx.1 k gx (List.mem_of_getElem? hxi)) (hy.1 k gy (List.mem_of_getElem? hyi)) h₅
          simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h₆
          rw [h₆]
    · have e₁ : (xs k)[i]? = none := List.getElem?_eq_none (by have := hx.2 k; simp only at this; omega)
      have e₂ : (ys k)[i]? = none := List.getElem?_eq_none (by have := hy.2 k; simp only at this; omega)
      rw [e₁, e₂]
  rw [hs]

/-- A machine that halts using at most `B` cells per stack halts within
`2 ^ (d * (B + 1))` steps, where `d` depends only on the machine. -/
theorem halt_time_bound : ∃ d : ℕ, ∀ (inp : List (M.Γ M.k₀)) (b : TM2.Cfg M.Γ M.Λ M.σ) (n B : ℕ),
    (flip bind (TM2.step M.m))^[n] (some (initList M inp)) = some b → TM2.step M.m b = none →
    SpaceBounded M inp B → n ≤ 2 ^ (d * (B + 1)) := by
  have := M.kFin
  have := M.ΛFin
  have := M.σFin
  obtain ⟨a, enc, henc⟩ := NotAllInP.exists_injOn_fin (symSet M) (symSet_finite M)
  refine ⟨Fintype.card M.Λ + 1 + Fintype.card M.σ + a * Fintype.card M.K, ?_⟩
  intro inp b n B h hb hsp
  have key := halting_steps_lt_card (TM2.step M.m) (cfgCode M enc B)
    (fun c => NotAllInP.StkOK (symSet M) c.stk ∧ ∀ k, (c.stk k).length ≤ B)
    (cfgCode_inj M enc henc B) (initList M inp) b n h hb
    (fun t c hc => ⟨run_stkOK M inp t c hc, hsp t c hc⟩)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at key
  have h₁ : Fintype.card M.Λ + 1 ≤ 2 ^ (Fintype.card M.Λ + 1) := le_of_lt Nat.lt_two_pow_self
  have h₂ : Fintype.card M.σ ≤ 2 ^ Fintype.card M.σ := le_of_lt Nat.lt_two_pow_self
  have h₃ : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h₄ : ((a + 1) ^ B) ^ Fintype.card M.K ≤ 2 ^ (a * Fintype.card M.K * B) := by
    calc ((a + 1) ^ B) ^ Fintype.card M.K ≤ ((2 ^ a) ^ B) ^ Fintype.card M.K :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left h₃ _) _
      _ = 2 ^ (a * Fintype.card M.K * B) := by rw [← pow_mul, ← pow_mul]; ring_nf
  have h₅ : (Fintype.card M.Λ + 1) * (Fintype.card M.σ * ((a + 1) ^ B) ^ Fintype.card M.K) ≤
      2 ^ (Fintype.card M.Λ + 1) * (2 ^ Fintype.card M.σ * 2 ^ (a * Fintype.card M.K * B)) :=
    Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₄)
  have h₆ : 2 ^ (Fintype.card M.Λ + 1) * (2 ^ Fintype.card M.σ * 2 ^ (a * Fintype.card M.K * B)) ≤
      2 ^ ((Fintype.card M.Λ + 1 + Fintype.card M.σ + a * Fintype.card M.K) * (B + 1)) := by
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    nlinarith [Nat.zero_le (Fintype.card M.Λ * B), Nat.zero_le (Fintype.card M.σ * B),
      Nat.zero_le (a * Fintype.card M.K), Nat.zero_le B]
  omega

end Count

end PSp

open PSp

/-! ## The inclusions -/

/-- P is contained in PSPACE. -/
theorem inPSPACE_of_inP {L : Language Bool} (h : InP L) : InPSPACE L := by
  obtain ⟨d, hd, ⟨C⟩⟩ := h
  refine ⟨d, hd, ⟨C.toTM2ComputableAux, fun a => (C.outputsFun a).toEvalsTo⟩,
    Polynomial.X + Polynomial.C (Composition.pushBound C.tm) * C.time, fun x => ?_⟩
  have h₁ := spaceBounded_of_time C.tm (List.map C.inputAlphabet.invFun (encodeBits x)) _ _
    (C.outputsFun x).evals_in_steps rfl
  refine SpaceBounded.mono h₁ ?_
  have h₂ := Nat.mul_le_mul_left (Composition.pushBound C.tm) (C.outputsFun x).steps_le_m
  simp only [List.length_map, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
  exact Nat.add_le_add_left h₂ _

/-- PSPACE is closed under complement. -/
theorem inPSPACE_complement {L : Language Bool} (h : InPSPACE L) : InPSPACE (complement L) := by
  obtain ⟨d, hd, C, p, hsp⟩ := h
  refine ⟨fun x => !d x, fun x => ?_,
    { tm := C.tm
      inputAlphabet := C.inputAlphabet
      outputAlphabet := C.outputAlphabet.trans Equiv.boolNot
      outputsFun := fun a => ?_ }, p, hsp⟩
  · change x ∉ L ↔ (!d x) = true
    rw [hd x]
    cases d x <;> decide
  · have key := C.outputsFun a
    have e : List.map (C.outputAlphabet.trans Equiv.boolNot).invFun (encodeBool (!d a)) =
        List.map C.outputAlphabet.invFun (encodeBool (d a)) := by
      cases d a <;> rfl
    rw [e]
    exact key

/-- PSPACE is contained in EXP: a machine that halts within polynomial space
has at most `2 ^ poly` configurations and cannot repeat one. -/
theorem inEXP_of_inPSPACE {L : Language Bool} (h : InPSPACE L) : InEXP L := by
  obtain ⟨d, hd, C, p, hsp⟩ := h
  obtain ⟨e, he⟩ := halt_time_bound C.tm
  refine ⟨Polynomial.C e * (p + 1), d, hd,
    { toTM2ComputableAux := C.toTM2ComputableAux
      time := fun n => 2 ^ (Polynomial.C e * (p + 1)).eval n
      outputsFun := fun x => ⟨C.outputsFun x, ?_⟩ }, rfl⟩
  have := he _ _ _ _ (C.outputsFun x).evals_in_steps rfl (hsp x)
  simpa [encodeBits] using this

/-- The empty language is in PSPACE. -/
theorem inPSPACE_empty : InPSPACE (0 : Language Bool) := inPSPACE_of_inP inP_empty

/-- The language of all bitstrings is in PSPACE. -/
theorem inPSPACE_univ : InPSPACE (⊤ : Language Bool) := inPSPACE_of_inP inP_univ

/-! ## NP is contained in PSPACE -/

namespace PSp

open _root_.PvsNpCertificates.Composition SingleTapeToStack DiagonalUpper ExpTime

/-! ### Runs all of whose configurations satisfy a predicate -/

/-- Every stack of the configuration has length at most `B`. -/
def StkLe {K : Type} {Γ : K → Type} {Λ σ : Type} (B : ℕ) (c : TM2.Cfg Γ Λ σ) : Prop :=
  ∀ k, (c.stk k).length ≤ B

/-- `b` is reached from `a` in `n` steps and every configuration on the way
(both ends included) satisfies `P`. -/
def Tr {α : Type} (f : α → Option α) (P : α → Prop) (n : ℕ) (a b : α) : Prop :=
  Reach f n a b ∧ ∀ t ≤ n, ∀ c, (flip bind f)^[t] (some a) = some c → P c

theorem Tr.trans {α : Type} {f : α → Option α} {P : α → Prop} {m k : ℕ} {a b c : α}
    (h₁ : Tr f P m a b) (h₂ : Tr f P k b c) : Tr f P (m + k) a c := by
  refine ⟨h₁.1.trans h₂.1, fun t ht x hx => ?_⟩
  by_cases h : t ≤ m
  · exact h₁.2 t h x hx
  · have e : t = (t - m) + m := by omega
    rw [e, iterate_add_apply] at hx
    have h1 : (flip bind f)^[m] (some a) = some b := h₁.1
    rw [h1] at hx
    exact h₂.2 (t - m) (by omega) x hx

theorem Tr.of_emb {α β : Type} (f : α → Option α) (g : β → Option β) (emb : α → β)
    (h : ∀ a a', f a = some a' → g (emb a) = some (emb a')) (P : α → Prop) (Q : β → Prop)
    (hPQ : ∀ c, P c → Q (emb c)) {n : ℕ} {a b : α} (hT : Tr f P n a b) :
    Tr g Q n (emb a) (emb b) := by
  refine ⟨iterate_emb f g emb h n a b hT.1, fun t ht x hx => ?_⟩
  obtain ⟨c, hc⟩ := iterate_some_of_le f a b n t hT.1 ht
  have := iterate_emb f g emb h t a c hc
  rw [this] at hx
  cases hx
  exact hPQ c (hT.2 t ht c hc)

theorem Tr.of_growth (M : FinTM2) {n : ℕ} {a b : TM2.Cfg M.Γ M.Λ M.σ}
    (h : Reach (TM2.step M.m) n a b) (B : ℕ)
    (hB : ∀ k, (a.stk k).length + pushBound M * n ≤ B) :
    Tr (TM2.step M.m) (StkLe B) n a b := by
  refine ⟨h, fun t ht c hc k => ?_⟩
  have h₁ := iterate_stk_length M k t a c hc
  have h₂ := Nat.mul_le_mul_left (pushBound M) ht
  have h₃ := hB k
  omega

theorem Tr.of_spaceBounded (M : FinTM2) (inp : List (M.Γ M.k₀)) (B : ℕ)
    (h : SpaceBounded M inp B) {n : ℕ} {b : TM2.Cfg M.Γ M.Λ M.σ}
    (hr : (flip bind (TM2.step M.m))^[n] (some (initList M inp)) = some b) :
    Tr (TM2.step M.m) (StkLe B) n (initList M inp) b :=
  ⟨hr, fun t _ c hc => h t c hc⟩

theorem spaceBounded_of_tr (M : FinTM2) (inp : List (M.Γ M.k₀)) (B n : ℕ)
    (b : TM2.Cfg M.Γ M.Λ M.σ) (h : Tr (TM2.step M.m) (StkLe B) n (initList M inp) b)
    (hb : TM2.step M.m b = none) : SpaceBounded M inp B := by
  intro t c hc
  by_cases ht : t ≤ n
  · exact h.2 t ht c hc
  · have := iterate_none_of_gt (TM2.step M.m) (initList M inp) b n t h.1 hb (by omega)
    rw [this] at hc
    cases hc

theorem update_nil_length {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) (l : List (Γ k))
    (k' : K) : ((update (fun _ => []) k l : ∀ k, List (Γ k)) k').length ≤ l.length := by
  by_cases h : k' = k
  · subst h
    rw [update_self]
  · rw [update_of_ne h]
    simp

/-! ### Space of a composition -/

section CompSpace

variable (M₁ M₂ : FinTM2) (t : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀)

theorem mkStk_le (B : ℕ) (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (h0 : scr.length ≤ B) (h1 : ∀ k, (S₁ k).length ≤ B)
    (h2 : ∀ k, (S₂ k).length ≤ B) : ∀ k, (mkStk M₁ M₂ scr S₁ S₂ k).length ≤ B
  | none => h0
  | some (Sum.inl k) => h1 k
  | some (Sum.inr k) => h2 k

/-- The composite machine uses no more space than its parts, apart from the
transfer of the intermediate string. -/
theorem comp_space (inp : List (M₁.Γ M₁.k₀)) (mid : List (M₁.Γ M₁.k₁))
    (out : List (M₂.Γ M₂.k₁)) (n₁ n₂ B : ℕ)
    (h₁ : (flip bind M₁.step)^[n₁] (some (initList M₁ inp)) = some (haltList M₁ mid))
    (h₂ : (flip bind M₂.step)^[n₂] (some (initList M₂ (mid.map t))) = some (haltList M₂ out))
    (s₁ : SpaceBounded M₁ inp B) (s₂ : SpaceBounded M₂ (mid.map t) B)
    (hB : mid.length + pushBound (compTM M₁ M₂ t) * (mid.length + 1 + (mid.length + 1)) ≤ B) :
    SpaceBounded (compTM M₁ M₂ t) inp B := by
  have TA := Tr.of_emb (TM2.step M₁.m) (TM2.step (prog M₁ M₂ t))
    (emb₁ M₂.initialState none [] (fun _ => []))
    (step_emb₁ t M₂.initialState none [] (fun _ => [])) (StkLe B) (StkLe B)
    (fun c hc => mkStk_le M₁ M₂ B [] c.stk (fun _ => []) (Nat.zero_le _) hc
      (fun _ => Nat.zero_le _))
    (Tr.of_spaceBounded M₁ inp B s₁ h₁)
  have TD := Tr.of_emb (TM2.step M₂.m) (TM2.step (prog M₁ M₂ t))
    (emb₂ M₁.initialState none [] (fun _ => []))
    (fun c c' h => by rw [step_emb₂, h]; rfl) (StkLe B) (StkLe B)
    (fun c hc => mkStk_le M₁ M₂ B [] (fun _ => []) c.stk (Nat.zero_le _)
      (fun _ => Nat.zero_le _) hc)
    (Tr.of_spaceBounded M₂ (mid.map t) B s₂ h₂)
  rw [PSubsetNP.initList_eq, haltList_eq] at TA TD
  obtain ⟨r₁, hB'⟩ := B_loop t M₁.initialState M₂.initialState (fun _ => []) (fun _ => [])
    mid none []
  rw [List.append_nil, update_nil_nil] at hB'
  obtain ⟨r₂, hC⟩ := C_loop t M₁.initialState M₂.initialState (fun _ => [])
    (mid.map t).reverse none (fun _ => [])
  rw [List.length_reverse, List.length_map, List.reverse_reverse, List.append_nil] at hC
  have s₁' := step_B_nil t M₁.initialState M₂.initialState r₁ (mid.map t).reverse
    (fun _ => []) (fun _ => [])
  rw [update_nil_nil] at s₁'
  have s₂' := step_C_nil t M₁.initialState M₂.initialState r₂ (fun _ => [])
    (update (fun _ => []) M₂.k₀ (mid.map t))
  have RBC := (Reach.trans hB' (Reach.single s₁')).trans (Reach.trans hC (Reach.single s₂'))
  have hk : ∀ k, (mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₁ mid) (fun _ => []) k).length ≤
      mid.length :=
    mkStk_le M₁ M₂ mid.length [] _ _ (Nat.zero_le _) (update_nil_length M₁.k₁ mid)
      (fun _ => Nat.zero_le _)
  have TBC := Tr.of_growth (compTM M₁ M₂ t) RBC B
    (fun k => le_trans (Nat.add_le_add_right (hk k) _) hB)
  refine spaceBounded_of_tr (compTM M₁ M₂ t) inp B (n₁ + (mid.length + 1 + (mid.length + 1)) + n₂)
    (haltList (compTM M₁ M₂ t) out) ?_ rfl
  rw [initList_compTM, haltList_compTM]
  exact (TA.trans TBC).trans TD

end CompSpace

/-! ### Functions computable within a space bound -/

section SC

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ} {S S' S₁ S₂ T : ℕ → ℕ}

/-- `f` is computed by a machine using at most `S n` cells on each stack on
every input whose encoding has length `n`. -/
def SpaceComputable (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) (S : ℕ → ℕ) : Prop :=
  ∃ M : TM2Computable ea eb f,
    ∀ a, SpaceBounded M.tm (List.map M.inputAlphabet.invFun (ea a)) (S (ea a).length)

theorem SpaceComputable.mono (h : SpaceComputable ea eb f S) (hS : ∀ n, S n ≤ S' n) :
    SpaceComputable ea eb f S' := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun a => SpaceBounded.mono (hM a) (hS _)⟩

theorem SpaceComputable.reenc {β' : Type} {eb' : β' → List βΓ} {f' : α → β'}
    (h : SpaceComputable ea eb f S) (he : ∀ a, eb (f a) = eb' (f' a)) :
    SpaceComputable ea eb' f' S := by
  obtain ⟨M, hM⟩ := h
  refine ⟨{ tm := M.tm
            inputAlphabet := M.inputAlphabet
            outputAlphabet := M.outputAlphabet
            outputsFun := fun a => ?_ }, hM⟩
  rw [← he a]
  exact M.outputsFun a

/-- Time `T` implies space `n + c T`. -/
theorem SpaceComputable.of_within (h : ComputesWithin ea eb f T) :
    ∃ c : ℕ, SpaceComputable ea eb f (fun n => n + c * T n) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨pushBound M.tm, M.toTM2Computable, fun a => ?_⟩
  have h₁ := spaceBounded_of_time M.tm (List.map M.inputAlphabet.invFun (ea a)) _ _
    (M.outputsFun a).evals_in_steps rfl
  refine SpaceBounded.mono h₁ ?_
  have h₂ := Nat.mul_le_mul_left (pushBound M.tm)
    (le_trans (M.outputsFun a).steps_le_m (hM _))
  simp only [List.length_map]
  exact Nat.add_le_add_left h₂ _

theorem SpaceComputable.comp (hf : SpaceComputable ea eb f S₁)
    (hg : SpaceComputable eb ec g S₂) :
    ∃ c : ℕ, ∀ S : ℕ → ℕ, (∀ a, S₁ (ea a).length ≤ S (ea a).length) →
      (∀ a, S₂ (eb (f a)).length ≤ S (ea a).length) →
      (∀ a, (eb (f a)).length + c * ((eb (f a)).length + 1 + ((eb (f a)).length + 1)) ≤
        S (ea a).length) →
      SpaceComputable ea ec (g ∘ f) S := by
  obtain ⟨M₁, h₁⟩ := hf
  obtain ⟨M₂, h₂⟩ := hg
  refine ⟨pushBound (compTM M₁.tm M₂.tm
    (fun x => M₂.inputAlphabet.invFun (M₁.outputAlphabet x))), fun S a₁ a₂ a₃ =>
    ⟨compComputable M₁ M₂, fun a => ?_⟩⟩
  have e := map_trans M₁.outputAlphabet M₂.inputAlphabet (eb (f a))
  have k₂ : (flip bind M₂.tm.step)^[(M₂.outputsFun (f a)).steps]
      (some (initList M₂.tm (List.map M₂.inputAlphabet.invFun (eb (f a))))) =
      some (haltList M₂.tm (List.map M₂.outputAlphabet.invFun (ec (g (f a))))) :=
    (M₂.outputsFun (f a)).evals_in_steps
  generalize (M₂.outputsFun (f a)).steps = n₂ at k₂
  have sp₂ := h₂ (f a)
  rw [← e] at k₂ sp₂
  refine comp_space M₁.tm M₂.tm _ _ _ _ _ _ (S (ea a).length) (M₁.outputsFun a).evals_in_steps k₂
    (SpaceBounded.mono (h₁ a) (a₁ a)) (SpaceBounded.mono sp₂ (a₂ a)) ?_
  simpa using a₃ a

/-- Composition when the intermediate string has length exactly `ℓ n`. -/
theorem SpaceComputable.comp_len (hf : SpaceComputable ea eb f S₁)
    (hg : SpaceComputable eb ec g S₂) (ℓ : ℕ → ℕ) (hℓ : ∀ a, (eb (f a)).length = ℓ (ea a).length) :
    ∃ c : ℕ, SpaceComputable ea ec (g ∘ f)
      (fun n => S₁ n + S₂ (ℓ n) + (ℓ n + c * (ℓ n + 1 + (ℓ n + 1)))) := by
  obtain ⟨c, hc⟩ := hf.comp hg
  refine ⟨c, hc _ (fun a => ?_) (fun a => ?_) (fun a => ?_)⟩
  · omega
  · rw [hℓ a]
    omega
  · rw [hℓ a]
    omega

end SC

/-! ### Space of the enumeration machine -/

section EnSpace

variable {M : FinTM2} {A S : Type} [Fintype A] [Fintype S] (e : A → M.Γ M.k₀) (a₀ : A) (s₀ : S)
  (ini : M.Γ M.k₁ → S) (δ : S → A → S × A) (fin : S → Bool)

omit [Fintype A] in
theorem enStk_le (B : ℕ) (io scr : List A) (St : ∀ k, List (M.Γ k)) (h0 : io.length ≤ B)
    (h1 : scr.length ≤ B) (h2 : ∀ k, (St k).length ≤ B) :
    ∀ k, (enStk M A io scr St k).length ≤ B
  | none => h0
  | some none => h1
  | some (some k) => h2 k

theorem en_growth {n N X B : ℕ} {a b : TM2.Cfg (enΓ M A) (enΛ M) (enσ M A S)}
    (h : Reach (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) n a b)
    (hX : ∀ k, (a.stk k).length ≤ X) (hn : n ≤ N)
    (hB : X + pushBound (enTM M A S e a₀ s₀ ini δ fin) * N ≤ B) :
    Tr (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) (StkLe B) n a b := by
  refine Tr.of_growth (enTM M A S e a₀ s₀ ini δ fin) h B (fun k => ?_)
  exact le_trans (Nat.add_le_add (hX k)
    (Nat.mul_le_mul_left (pushBound (enTM M A S e a₀ s₀ ini δ fin)) hn)) hB

theorem en_round_tr (s : List A) (y : M.Γ M.k₁) (n BM B : ℕ)
    (hM : Tr (TM2.step M.m) (StkLe BM) n
      ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ (s.map e)⟩
      ⟨none, M.initialState, update (fun _ => []) M.k₁ [y]⟩)
    (hBM : BM ≤ B)
    (hB : s.length + 2 + pushBound (enTM M A S e a₀ s₀ ini δ fin) * (s.length + 2) ≤ B)
    (r : Option A) (a : S) :
    ∃ r' m, Tr (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) (StkLe B) m
      ⟨some (Sum.inl .p2), (M.initialState, r, a), enStk M A [] s.reverse (fun _ => [])⟩
      ⟨some (Sum.inl .p5), (M.initialState, r', (passRun δ (ini y) s).1),
        enStk M A [] (passRun δ (ini y) s).2.reverse (fun _ => [])⟩ := by
  obtain ⟨r₁, h₁⟩ := en_loop_2 e a₀ s₀ ini δ fin M.initialState a s.reverse r []
    (fun _ => [])
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_reverse]
    at h₁
  have t₁ := en_step_2_nil e a₀ s₀ ini δ fin M.initialState r₁ a s
    (update (fun _ => []) M.k₀ (s.map e))
  have T₁ := en_growth e a₀ s₀ ini δ fin (h₁.trans (Reach.single t₁))
    (enStk_le (s.length + 2) [] s.reverse (fun _ => []) (by simp) (by simp) (fun _ => by simp))
    (N := s.length + 2) (by omega) hB
  have hs : s.length ≤ B := by omega
  have T₂ := Tr.of_emb (TM2.step M.m) (TM2.step (enProg M A S e a₀ s₀ ini δ fin))
    (enEmb none a s []) (en_step_emb e a₀ s₀ ini δ fin none a s []) (StkLe BM) (StkLe B)
    (fun c hc => enStk_le B s [] c.stk hs (Nat.zero_le _) (fun k => le_trans (hc k) hBM)) hM
  have t₂ := en_step_4 e a₀ s₀ ini δ fin M.initialState none a y s [] (fun _ => [])
  rw [update_nil_nil] at t₂
  obtain ⟨r₃, h₃⟩ := en_loop_5 e a₀ s₀ ini δ fin M.initialState (fun _ => []) s none (ini y) []
  rw [List.append_nil] at h₃
  have T₃ := en_growth e a₀ s₀ ini δ fin ((Reach.single t₂).trans h₃)
    (enStk_le (s.length + 2) s [] (update (fun _ => []) M.k₁ [y]) (by omega) (by simp)
      (fun k => le_trans (update_nil_length M.k₁ [y] k) (by simp)))
    (N := s.length + 2) (by omega) hB
  exact ⟨r₃, _, (T₁.trans T₂).trans T₃⟩

theorem en_main_tr {β : Type} (ea : β → List A) (gM : β → M.Γ M.k₁) (q : β → S)
    (hq : ∀ b, ini (gM b) = q b) (τ : ℕ → ℕ)
    (hM : ∀ b, ∃ n, Tr (TM2.step M.m) (StkLe (τ (ea b).length)) n
      ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ ((ea b).map e)⟩
      ⟨none, M.initialState, update (fun _ => []) M.k₁ [gM b]⟩)
    (R : β → β) (hR : ∀ b, (passRun δ (q b) (ea b)).2 = ea (R b)) (B : ℕ) :
    ∀ (k : ℕ) (b : β) (r : Option A) (a : S),
      τ (ea b).length ≤ B →
      (ea b).length + 2 + pushBound (enTM M A S e a₀ s₀ ini δ fin) * ((ea b).length + 2) ≤ B →
      (∀ j < k, fin (passRun δ (q (R^[j] b)) (ea (R^[j] b))).1 = false) →
      fin (passRun δ (q (R^[k] b)) (ea (R^[k] b))).1 = true →
      ∃ m, Tr (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) (StkLe B) m
          ⟨some (Sum.inl .p2), (M.initialState, r, a),
            enStk M A [] (ea b).reverse (fun _ => [])⟩
          ⟨none, (M.initialState, none, s₀),
            enStk M A (ea (R^[k + 1] b)) [] (fun _ => [])⟩ := by
  have hlen : ∀ b, (ea (R b)).length = (ea b).length := fun b => by
    rw [← hR, passRun_length]
  intro k
  induction k with
  | zero =>
    intro b r a hτ hB _ hd
    obtain ⟨n, hrun⟩ := hM b
    obtain ⟨r₁, m₁, h₁⟩ := en_round_tr e a₀ s₀ ini δ fin (ea b) (gM b) n _ B hrun hτ hB r a
    rw [hq, hR] at h₁
    have t₁ := en_step_5_done e a₀ s₀ ini δ fin M.initialState r₁ (passRun δ (q b) (ea b)).1
      (ea (R b)).reverse (fun _ => []) hd
    obtain ⟨r₂, h₂⟩ := en_loop_7 e a₀ s₀ ini δ fin M.initialState
      (passRun δ (q b) (ea b)).1 (fun _ => []) (ea (R b)).reverse none []
    rw [List.reverse_reverse, List.append_nil, List.length_reverse, hlen] at h₂
    have t₂ := en_step_7_nil e a₀ s₀ ini δ fin M.initialState r₂
      (passRun δ (q b) (ea b)).1 (ea (R b)) (fun _ => [])
    have T := en_growth e a₀ s₀ ini δ fin
      (((Reach.single t₁).trans h₂).trans (Reach.single t₂))
      (enStk_le ((ea b).length + 2) [] (ea (R b)).reverse (fun _ => []) (by simp)
        (by simp [hlen]) (fun _ => by simp))
      (N := (ea b).length + 2) (by omega) hB
    exact ⟨_, h₁.trans T⟩
  | succ k ih =>
    intro b r a hτ hB hnd hd
    obtain ⟨n, hrun⟩ := hM b
    obtain ⟨r₁, m₁, h₁⟩ := en_round_tr e a₀ s₀ ini δ fin (ea b) (gM b) n _ B hrun hτ hB r a
    rw [hq, hR] at h₁
    have hnd0 : fin (passRun δ (q b) (ea b)).1 = false := hnd 0 (Nat.succ_pos k)
    have t₁ := en_step_5_more e a₀ s₀ ini δ fin M.initialState r₁ (passRun δ (q b) (ea b)).1
      (ea (R b)).reverse (fun _ => []) hnd0
    have T := en_growth e a₀ s₀ ini δ fin (Reach.single t₁)
      (enStk_le ((ea b).length + 2) [] (ea (R b)).reverse (fun _ => []) (by simp)
        (by simp [hlen]) (fun _ => by simp))
      (N := (ea b).length + 2) (by omega) hB
    obtain ⟨m, h₂⟩ := ih (R b) none (passRun δ (q b) (ea b)).1 (by rw [hlen]; exact hτ)
      (by rw [hlen]; exact hB) (fun j hj => hnd (j + 1) (Nat.succ_lt_succ hj)) hd
    exact ⟨_, (h₁.trans T).trans h₂⟩

theorem en_run_tr {β : Type} (ea : β → List A) (gM : β → M.Γ M.k₁) (q : β → S)
    (hq : ∀ b, ini (gM b) = q b) (τ : ℕ → ℕ)
    (hM : ∀ b, ∃ n, Tr (TM2.step M.m) (StkLe (τ (ea b).length)) n
      ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ ((ea b).map e)⟩
      ⟨none, M.initialState, update (fun _ => []) M.k₁ [gM b]⟩)
    (R : β → β) (hR : ∀ b, (passRun δ (q b) (ea b)).2 = ea (R b)) (B k : ℕ) (b : β)
    (hτ : τ (ea b).length ≤ B)
    (hB : (ea b).length + 2 + pushBound (enTM M A S e a₀ s₀ ini δ fin) * ((ea b).length + 2) ≤ B)
    (hnd : ∀ j < k, fin (passRun δ (q (R^[j] b)) (ea (R^[j] b))).1 = false)
    (hd : fin (passRun δ (q (R^[k] b)) (ea (R^[k] b))).1 = true) :
    ∃ m, Tr (TM2.step (enTM M A S e a₀ s₀ ini δ fin).m) (StkLe B) m
        (initList (enTM M A S e a₀ s₀ ini δ fin) (ea b))
        (haltList (enTM M A S e a₀ s₀ ini δ fin) (ea (R^[k + 1] b))) := by
  rw [en_initList, en_haltList]
  obtain ⟨r₁, h₁⟩ := en_loop_1 e a₀ s₀ ini δ fin M.initialState s₀ (fun _ => []) (ea b) none []
  rw [List.append_nil] at h₁
  have t₁ := en_step_1_nil e a₀ s₀ ini δ fin M.initialState r₁ s₀ (ea b).reverse (fun _ => [])
  have T := en_growth e a₀ s₀ ini δ fin (h₁.trans (Reach.single t₁))
    (enStk_le ((ea b).length + 2) (ea b) [] (fun _ => []) (by simp) (by simp)
      (fun _ => by simp))
    (N := (ea b).length + 2) (by omega) hB
  obtain ⟨m, h₂⟩ := en_main_tr e a₀ s₀ ini δ fin ea gM q hq τ hM R hR B k b none s₀ hτ hB hnd hd
  exact ⟨_, T.trans h₂⟩

end EnSpace

/-- The enumeration combinator of `ExpTime.lean` with a space bound in place
of the time bound: if the check `g` is computed in space `τ`, the whole search
is computed in space `τ n + (n + 2) + c (n + 2)`, however many rounds it takes. -/
theorem enum_space {α β A S : Type} [Fintype A] [Fintype S] {ea : β → List A}
    {g : β → Bool} {τ : ℕ → ℕ} (hg : SpaceComputable ea encodeBool g τ) (a₀ : A) (s₀ : S)
    (ini : Bool → S) (δ : S → A → S × A) (fin : S → Bool)
    (R : β → β) (hR : ∀ b, (passRun δ (ini (g b)) (ea b)).2 = ea (R b))
    (start w : α → β)
    (h : ∀ a, ∃ k,
      (∀ j < k, fin (passRun δ (ini (g (R^[j] (start a)))) (ea (R^[j] (start a)))).1 = false) ∧
      fin (passRun δ (ini (g (R^[k] (start a)))) (ea (R^[k] (start a)))).1 = true ∧
      w a = R^[k + 1] (start a)) :
    ∃ c : ℕ, SpaceComputable (fun a => ea (start a)) ea w
      (fun n => τ n + (n + 2 + c * (n + 2))) := by
  obtain ⟨Mg, hMg⟩ := hg
  have hM : ∀ b, ∃ n, Tr (TM2.step Mg.tm.m) (StkLe (τ (ea b).length)) n
      ⟨some Mg.tm.main, Mg.tm.initialState,
        update (fun _ => []) Mg.tm.k₀ ((ea b).map Mg.inputAlphabet.invFun)⟩
      ⟨none, Mg.tm.initialState,
        update (fun _ => []) Mg.tm.k₁ [Mg.outputAlphabet.invFun (g b)]⟩ := by
    intro b
    have h₁ : (flip bind Mg.tm.step)^[(Mg.outputsFun b).steps]
        (some (initList Mg.tm (List.map Mg.inputAlphabet.invFun (ea b)))) =
        some (haltList Mg.tm [Mg.outputAlphabet.invFun (g b)]) :=
      (Mg.outputsFun b).evals_in_steps
    generalize (Mg.outputsFun b).steps = n at h₁
    have T := Tr.of_spaceBounded Mg.tm _ _ (hMg b) h₁
    rw [PSubsetNP.initList_eq, haltList_eq] at T
    exact ⟨_, T⟩
  have hrun : ∀ a, ∃ m, Tr (TM2.step (enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
        (fun y => ini (Mg.outputAlphabet y)) δ fin).m)
      (StkLe (τ (ea (start a)).length + ((ea (start a)).length + 2 +
        pushBound (enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
          (fun y => ini (Mg.outputAlphabet y)) δ fin) * ((ea (start a)).length + 2)))) m
      (initList (enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
        (fun y => ini (Mg.outputAlphabet y)) δ fin) (ea (start a)))
      (haltList (enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
        (fun y => ini (Mg.outputAlphabet y)) δ fin) (ea (w a))) := by
    intro a
    obtain ⟨k, hnd, hd, hw⟩ := h a
    rw [hw]
    exact en_run_tr Mg.inputAlphabet.invFun a₀ s₀ (fun y => ini (Mg.outputAlphabet y)) δ fin ea
      (fun b => Mg.outputAlphabet.invFun (g b)) (fun b => ini (g b)) (fun b => by simp) τ hM R hR
      _ k (start a) (Nat.le_add_right _ _) (Nat.le_add_left _ _) hnd hd
  refine ⟨pushBound (enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
      (fun y => ini (Mg.outputAlphabet y)) δ fin),
    { tm := enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
        (fun y => ini (Mg.outputAlphabet y)) δ fin
      inputAlphabet := Equiv.refl A
      outputAlphabet := Equiv.refl A
      outputsFun := fun a => ?_ }, fun a => ?_⟩
  · have e1 : List.map (Equiv.refl A).invFun (ea (start a)) = ea (start a) := by simp
    have e2 : List.map (Equiv.refl A).invFun (ea (w a)) = ea (w a) := by simp
    show TM2Outputs (enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
        (fun y => ini (Mg.outputAlphabet y)) δ fin)
      (List.map (Equiv.refl A).invFun (ea (start a)))
      (some (List.map (Equiv.refl A).invFun (ea (w a))))
    exact e1.symm ▸ e2.symm ▸ (⟨(hrun a).choose, (hrun a).choose_spec.1⟩ :
      TM2Outputs (enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
        (fun y => ini (Mg.outputAlphabet y)) δ fin) (ea (start a)) (some (ea (w a))))
  · have e1 : List.map (Equiv.refl A).invFun (ea (start a)) = ea (start a) := by simp
    show SpaceBounded (enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
        (fun y => ini (Mg.outputAlphabet y)) δ fin)
      (List.map (Equiv.refl A).invFun (ea (start a))) _
    obtain ⟨m, T⟩ := hrun a
    exact e1.symm ▸ spaceBounded_of_tr _ _ _ m _ T rfl

/-! ### A machine reversing its input -/

section Rev

variable (A : Type)

/-- Both stacks of the reversal machine hold letters of `A`. -/
abbrev revΓ : Bool → Type := fun _ => A

/-- Pop the input stack; if it was empty halt, otherwise push the letter on
the output stack and repeat. -/
def revStmt (a₀ : A) : TM2.Stmt (revΓ A) Unit (Option A) :=
  TM2.Stmt.pop false (fun _ o => o)
    (TM2.Stmt.branch (fun v => v.isNone) TM2.Stmt.halt
      (TM2.Stmt.push true (fun v => v.getD a₀)
        (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => ()))))

/-- The reversal machine. -/
def revTM [Fintype A] (a₀ : A) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := revΓ A
  Λ := Unit
  main := ()
  σ := Option A
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype A)
  m _ := revStmt A a₀

/-- The stacks of the reversal machine. -/
def revStk (l o : List A) : ∀ k, List (revΓ A k)
  | false => l
  | true => o

variable {A} [Fintype A] (a₀ : A)

theorem rev_step_cons (a : A) (l o : List A) :
    TM2.step (revTM A a₀).m ⟨some (), none, revStk A (a :: l) o⟩ =
      some ⟨some (), none, revStk A l (a :: o)⟩ := by
  have h : TM2.step (revTM A a₀).m ⟨some (), none, revStk A (a :: l) o⟩ =
      some ⟨some (), none, update (update (revStk A (a :: l) o) false l) true (a :: o)⟩ := rfl
  rw [h]
  congr 2
  funext k
  cases k <;> rfl

theorem rev_step_nil (o : List A) :
    TM2.step (revTM A a₀).m ⟨some (), none, revStk A [] o⟩ =
      some ⟨none, none, revStk A [] o⟩ := by
  have h : TM2.step (revTM A a₀).m ⟨some (), none, revStk A [] o⟩ =
      some ⟨none, none, update (revStk A [] o) false []⟩ := rfl
  rw [h]
  congr 2
  funext k
  cases k <;> rfl

theorem rev_loop (l : List A) : ∀ o : List A,
    Reach (TM2.step (revTM A a₀).m) l.length ⟨some (), none, revStk A l o⟩
      ⟨some (), none, revStk A [] (l.reverse ++ o)⟩ := by
  induction l with
  | nil => exact fun o => Reach.refl _ _
  | cons a l ih =>
    intro o
    have h := Reach.head (rev_step_cons a₀ a l o) (ih (a :: o))
    simpa using h

theorem rev_initList (l : List A) :
    initList (revTM A a₀) l = ⟨some (), none, revStk A l []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem rev_haltList (o : List A) :
    haltList (revTM A a₀) o = ⟨none, none, revStk A [] o⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem rev_run (l : List A) :
    (flip bind (revTM A a₀).step)^[l.length + 1] (some (initList (revTM A a₀) l)) =
      some (haltList (revTM A a₀) l.reverse) := by
  rw [rev_initList, rev_haltList]
  have h := (rev_loop a₀ l []).trans (Reach.single (rev_step_nil a₀ (l.reverse ++ [])))
  rw [List.append_nil] at h
  exact h

/-- Reversal is computable in linear time. -/
theorem revComputable (b₀ : A) : Nonempty (TM2ComputableInPolyTime (id : List A → List A)
    (id : List A → List A) List.reverse) := by
  refine ⟨{ tm := revTM A b₀
            inputAlphabet := Equiv.refl A
            outputAlphabet := Equiv.refl A
            time := Polynomial.X + 1
            outputsFun := fun l => ?_ }⟩
  have e1 : List.map (Equiv.refl A).invFun (id l) = l := by simp
  have e2 : List.map (Equiv.refl A).invFun (id l.reverse) = l.reverse := by simp
  have h : TM2OutputsInTime (revTM A b₀) l (some l.reverse)
      ((Polynomial.X + 1 : Polynomial ℕ).eval (id l).length) :=
    ⟨⟨l.length + 1, rev_run b₀ l⟩, by simp⟩
  exact e1.symm ▸ e2.symm ▸ h

end Rev

/-! ### The binary counter -/

/-- The value of a counter, least significant bit first. -/
def cval : List Bool → ℕ
  | [] => 0
  | b :: c => (if b then 1 else 0) + 2 * cval c

theorem all_iff (c : List Bool) : c.all id = true ↔ cval c + 1 = 2 ^ c.length := by
  induction c with
  | nil => simp [cval]
  | cons b c ih =>
    cases b
    · simp only [List.all_cons, id, Bool.false_and, cval, List.length_cons, pow_succ]
      constructor
      · intro h
        cases h
      · intro h
        exfalso
        simp only [Bool.false_eq_true, ite_false] at h
        omega
    · simp only [List.all_cons, id, Bool.true_and, cval, List.length_cons, pow_succ, ite_true]
      rw [ih]
      omega

theorem cval_inc (c : List Bool) (h : c.all id = false) : cval (inc c) = cval c + 1 := by
  induction c with
  | nil => simp at h
  | cons b c ih =>
    cases b
    · simp only [inc, cval, ite_true, Bool.false_eq_true, ite_false]
      omega
    · have h' : c.all id = false := by simpa using h
      simp only [inc, cval, ite_true, Bool.false_eq_true, ite_false, ih h']
      omega

theorem cval_zero (n : ℕ) : cval (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, cval, ih]

theorem cval_iter (n : ℕ) : ∀ i, i < 2 ^ n → cval (inc^[i] (List.replicate n false)) = i := by
  intro i
  induction i with
  | zero => exact fun _ => cval_zero n
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hna : (inc^[i] (List.replicate n false)).all id = false := by
      cases hc : (inc^[i] (List.replicate n false)).all id with
      | false => rfl
      | true =>
        have h₂ := (all_iff _).mp hc
        rw [h, inc_iter_length, List.length_replicate] at h₂
        omega
    rw [cval_inc _ hna, h]

/-- Counting up from zero, the counter is all ones exactly at step `2 ^ n - 1`. -/
theorem all_iter_iff (n i : ℕ) (hi : i < 2 ^ n) :
    (inc^[i] (List.replicate n false)).all id = true ↔ i + 1 = 2 ^ n := by
  rw [all_iff, cval_iter n i hi, inc_iter_length, List.length_replicate]

/-! ### Polynomial bounds -/

theorem PB.eval (p : Polynomial ℕ) {ℓ : ℕ → ℕ} (h : PB ℓ) : PB (fun n => p.eval (ℓ n)) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨p.comp r, fun n => ?_⟩
  rw [Polynomial.eval_comp]
  exact PSubsetNP.eval_mono p (hr n)

theorem SpaceComputable.exists_poly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {S : ℕ → ℕ} (h : SpaceComputable ea eb f S) (hS : PB S) :
    ∃ p : Polynomial ℕ, SpaceComputable ea eb f (fun n => p.eval n) := by
  obtain ⟨p, hp⟩ := hS
  exact ⟨p, h.mono hp⟩

/-! ### The certificate search without fuel -/

/-- The initial state of the search: no fuel marks, counter zero of length `P(n)`. -/
def psStart (P : Polynomial ℕ) (x : List Bool) : EState :=
  ⟨0, 0, x, List.replicate (P.eval x.length) false, false⟩

/-- The state after `2 ^ P(n)` rounds. -/
def psEnd (V : List Bool × List Bool → Bool) (P : Polynomial ℕ) (x : List Bool) : EState :=
  (npRound V)^[2 ^ P.eval x.length] (psStart P x)

/-- The round was the last one if the counter overflowed, that is, if the
carry of the increment is still set at the end of the pass. -/
def psFin (s : Bool × Bool × Bool) : Bool := s.2.1

/-- The layout of the initial state. -/
def psLay : Option Bool → List Sym
  | some b => [Sym.x b]
  | none => [Sym.c false]

/-- The initial state is computable in polynomial time: reverse, pad, reverse,
relabel. -/
theorem ps_front (P : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Sym → List Sym)
      (fun x => encSt (psStart P x))) := by
  obtain ⟨h₁⟩ := revComputable false
  obtain ⟨h₂⟩ := Universal.padPoly Bool P
  obtain ⟨h₃⟩ := revComputable (none : Option Bool)
  have h₄ := Universal.transducerComputable (id : List (Option Bool) → List (Option Bool))
    (fun (s : Unit) (o : Option Bool) => (s, psLay o)) (fun _ => [Sym.flag false]) ()
  have h := compComputableInPolyTime (compComputableInPolyTime
    (compComputableInPolyTime h₁ h₂) h₃) h₄
  have e : ((fun a : List (Option Bool) => Universal.trRun
        (fun (s : Unit) (o : Option Bool) => (s, psLay o)) (fun _ => [Sym.flag false]) () (id a)) ∘
      List.reverse ∘ (fun x : List Bool => List.replicate (P.eval x.length) none ++ x.map some) ∘
      List.reverse) = fun x => encSt (psStart P x) := by
    funext x
    simp only [Function.comp, id]
    rw [tr_flat, List.length_reverse, List.reverse_append, List.reverse_replicate,
      List.map_reverse, List.reverse_reverse, List.flatMap_append,
      fm_map_one psLay some Sym.x (fun _ => rfl), fm_rep_one psLay none (Sym.c false) _ rfl]
    simp [encSt, psStart]
  exact ⟨e ▸ h⟩

/-- The search, by the enumeration machine, stopping when the counter overflows. -/
theorem ps_search (V : List Bool × List Bool → Bool) (P : Polynomial ℕ) {τ : ℕ → ℕ}
    (hg : SpaceComputable encSt encodeBool (fun b : EState => V (b.x, dec b.c)) τ) :
    ∃ c : ℕ, SpaceComputable (fun x => encSt (psStart P x)) encSt (psEnd V P)
      (fun n => τ n + (n + 2 + c * (n + 2))) := by
  refine enum_space hg (Sym.flag false) (false, true, false) upIni upδ psFin (npRound V)
    (fun b => by simp only [np_pass]) (psStart P) (psEnd V P) (fun x => ?_)
  have hpos : 0 < 2 ^ P.eval x.length := by positivity
  have hc : ∀ j, ((npRound V)^[j] (psStart P x)).c =
      inc^[j] (List.replicate (P.eval x.length) false) := by
    intro j
    obtain ⟨u, hu⟩ := np_iter V 0 x (List.replicate (P.eval x.length) false) j
    unfold psStart
    rw [hu]
  refine ⟨2 ^ P.eval x.length - 1, ?_, ?_, ?_⟩
  · intro j hj
    simp only [np_pass, psFin]
    rw [hc]
    cases hall : (inc^[j] (List.replicate (P.eval x.length) false)).all id with
    | false => rfl
    | true =>
      have := (all_iter_iff (P.eval x.length) j (by omega)).mp hall
      omega
  · simp only [np_pass, psFin]
    rw [hc]
    exact (all_iter_iff (P.eval x.length) _ (by omega)).mpr (by omega)
  · unfold psEnd
    rw [Nat.sub_add_cancel hpos]

end PSp

open PSp ExpTime DiagonalUpper in
/-- NP is contained in PSPACE: try all certificates, reusing the space. -/
theorem inPSPACE_of_inNP {L : Language Bool} (h : InNP L) : InPSPACE L := by
  obtain ⟨V, p, ⟨hV⟩, hL⟩ := h
  obtain ⟨q, hg⟩ := check_computes hV
  have hP1 : ∀ n, (p + 1).eval n = p.eval n + 1 := fun n => by simp
  generalize p + 1 = P at hP1
  obtain ⟨hF₀⟩ := ps_front P
  obtain ⟨c₀, hF₁⟩ := SpaceComputable.of_within (ComputesWithin.of_poly hF₀)
  have hF : SpaceComputable encodeBits (fun x => encSt (psStart P x))
      (id : List Bool → List Bool) (fun n => n + c₀ * hF₀.time.eval n) :=
    SpaceComputable.reenc hF₁ (fun x => rfl)
  obtain ⟨cg, hg'⟩ := SpaceComputable.of_within hg
  obtain ⟨cs, hS⟩ := ps_search V P hg'
  have hPost : ComputesWithin encSt encodeBool (fun b : EState => b.flag) _ :=
    reenc (trComputes encSt (fun (s : Unit) (a : Sym) => (s, postOut a)) (fun _ => []) ())
      (fun b => (tr_flat postOut [] (encSt b)).trans (post_run b))
  obtain ⟨cp, hP⟩ := SpaceComputable.of_within hPost
  have hlen₁ : ∀ x : List Bool, (encSt (psStart P x)).length = x.length + P.eval x.length + 1 :=
    fun x => by
      simp [encSt, psStart]
      omega
  have hlen₂ : ∀ x : List Bool, (encSt (psEnd V P x)).length = x.length + P.eval x.length + 1 :=
    fun x => by
      unfold psEnd
      rw [np_iter_length, hlen₁]
  obtain ⟨c₁, h₁₂⟩ := SpaceComputable.comp_len hF hS (fun n => n + P.eval n + 1)
    (fun x => hlen₁ x)
  obtain ⟨c₂, h₁₂₃⟩ := SpaceComputable.comp_len h₁₂ hP (fun n => n + P.eval n + 1)
    (fun x => hlen₂ x)
  obtain ⟨p', C, hC⟩ := SpaceComputable.exists_poly h₁₂₃ (by
    repeat (first
      | exact PB.const _
      | exact PB.id
      | exact PB.poly _
      | apply PB.add
      | apply PB.mul
      | apply PB.eval))
  refine ⟨fun x => (psEnd V P x).flag, fun x => ?_, C, p', fun x => hC x⟩
  have hflag : (psEnd V P x).flag = npAcc V x (List.replicate (P.eval x.length) false)
      (2 ^ P.eval x.length) := by
    obtain ⟨u, hu⟩ := np_iter V 0 x (List.replicate (P.eval x.length) false)
      (2 ^ P.eval x.length)
    unfold psEnd psStart
    rw [hu]
  show x ∈ L ↔ (psEnd V P x).flag = true
  rw [hL x, hflag, npAcc_iff]
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨i, hi, hci⟩ := inc_cover (List.replicate (p.eval x.length - c.length) false ++ true :: c)
    have hlen : (List.replicate (p.eval x.length - c.length) false ++ true :: c).length =
        P.eval x.length := by
      rw [hP1]
      simp
      omega
    rw [hlen] at hi hci
    refine ⟨i, hi, ?_⟩
    rw [hci, dec_pad]
    exact hv
  · rintro ⟨i, -, hv⟩
    refine ⟨_, ?_, hv⟩
    have h₁ := dec_length (inc^[i] (List.replicate (P.eval x.length) false))
    rw [inc_iter_length, List.length_replicate] at h₁
    have h₂ := hP1 x.length
    omega

/-- coNP is contained in PSPACE. -/
theorem inPSPACE_of_inCoNP {L : Language Bool} (h : InCoNP L) : InPSPACE L := by
  have h₁ := inPSPACE_complement (inPSPACE_of_inNP h)
  rwa [complement_complement] at h₁

/-- The chain P ⊆ NP ⊆ PSPACE ⊆ EXP. -/
theorem p_np_pspace_exp_chain :
    (∀ L : Language Bool, InP L → InNP L) ∧ (∀ L : Language Bool, InNP L → InPSPACE L) ∧
      (∀ L : Language Bool, InPSPACE L → InEXP L) :=
  ⟨inP_imp_inNP, fun _ => inPSPACE_of_inNP, fun _ => inEXP_of_inPSPACE⟩

/-- At least one of the inclusions P ⊆ NP ⊆ PSPACE ⊆ EXP is strict: either
some NP language is not in P, or some PSPACE language is not in NP, or some
EXP language is not in PSPACE. This is pure logic applied to the language of
`exists_inEXP_not_inP` (in EXP and not in P): it does not use the inclusions,
and, like `pNeNP_or_np_ne_exp`, it carries no information about which of the
three alternatives holds. -/
theorem pNeNP_or_np_ne_pspace_or_pspace_ne_exp :
    PNeNP ∨ (∃ L : Language Bool, InPSPACE L ∧ ¬ InNP L) ∨
      (∃ L : Language Bool, InEXP L ∧ ¬ InPSPACE L) := by
  obtain ⟨L, hE, hnP⟩ := exists_inEXP_not_inP
  by_cases h₁ : InPSPACE L
  · by_cases h₂ : InNP L
    · exact Or.inl ⟨L, h₂, hnP⟩
    · exact Or.inr (Or.inl ⟨L, h₁, h₂⟩)
  · exact Or.inr (Or.inr ⟨L, hE, h₁⟩)

/-- `InPSPACE` in terms of `PSp.SpaceComputable`. -/
theorem inPSPACE_iff_spaceComputable (L : Language Bool) :
    InPSPACE L ↔ ∃ d : List Bool → Bool, (∀ x, x ∈ L ↔ d x = true) ∧
      ∃ p : Polynomial ℕ, PSp.SpaceComputable encodeBits encodeBool d (fun n => p.eval n) := by
  constructor
  · rintro ⟨d, hd, C, p, h⟩
    exact ⟨d, hd, p, C, h⟩
  · rintro ⟨d, hd, p, C, h⟩
    exact ⟨d, hd, C, p, h⟩

#print axioms SpaceBounded.input_le
#print axioms SpaceBounded.total_le
#print axioms inPSPACE_empty
#print axioms inPSPACE_univ
#print axioms inPSPACE_of_inP
#print axioms inPSPACE_complement
#print axioms PSp.halt_time_bound
#print axioms inEXP_of_inPSPACE
#print axioms PSp.comp_space
#print axioms PSp.enum_space
#print axioms PSp.revComputable
#print axioms inPSPACE_of_inNP
#print axioms inPSPACE_of_inCoNP
#print axioms p_np_pspace_exp_chain
#print axioms pNeNP_or_np_ne_pspace_or_pspace_ne_exp
#print axioms inPSPACE_iff_spaceComputable

end PvsNpCertificates
