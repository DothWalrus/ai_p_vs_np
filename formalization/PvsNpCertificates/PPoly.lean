module

public import PvsNpCertificates.Equivalence
public import PvsNpCertificates.CircuitsComplete
public import PvsNpCertificates.Complement
import Mathlib.Tactic

/-!
P is contained in P/poly: every language in `InP` has polynomial-size Boolean
circuits.

This is classical textbook material (the tableau construction; it is also the
core of the Cook-Levin theorem). Nothing here is new, and nothing here is a
circuit lower bound: no language is shown to lie outside `InPPoly`.

## Definition

`InPPoly L` is the non-uniform class P/poly in its circuit form: there is a
polynomial `q` such that for every input length `n` some circuit of
`Circuits.lean` on `n` inputs with at most `q.eval n` gates (input and constant
gates counted) accepts exactly the `x : Fin n → Bool` with `List.ofFn x ∈ L`.
Every bitstring of length `n` is `List.ofFn x` for a unique such `x`, so this
quantifies over all inputs of length `n`. `inPPoly_iff` restates it with
`ComputedBySizeLE`.

## What is proved (all unconditional, no hypotheses beyond the statements)

* `inPPoly_of_singleTapeInP : SingleTapeInP L → InPPoly L`
* `inPPoly_of_inP : InP L → InPPoly L` (through `inP_iff_singleTapeInP`)
* `pNeNP_of_not_inPPoly : InNP L → ¬ InPPoly L → PNeNP`
* sanity and closure: `inPPoly_zero`, `inPPoly_top`, `inPPoly_complement`.

`pNeNP_of_not_inPPoly` is an implication only. Its hypothesis, a language in
NP without polynomial-size circuits, is an open problem at least as hard as
P ≠ NP; the hard functions of `Circuits.lean` (Shannon) are obtained by
counting and are not known to be in NP, so the two files do not combine into
a separation.

## Proof outline (namespace `PPoly`)

1. A sized circuit builder. `Carries c f` says some wire of `c` computes `f`.
   `Cost n P g k` says any circuit carrying all of `P` extends by at most `k`
   gates to one that keeps its wires and also carries `g`. It is closed under
   constants, inputs, NOT, AND, OR and list disjunctions (`cost_any`), with
   explicit gate counts, and `extend_list` adds a whole family.
2. A positional model of `Turing.TM0`. `ACfg` records the state, an absolute
   head position in `ℤ` and the tape as a function `ℤ → Γ`; `aStep` is one
   step and leaves a halted configuration unchanged, so every run can be
   padded to exactly `T` steps. `rel_step`, `rel_halt` and `final_state` show
   it simulates `TM0.step`; `head_bounds` shows the head moves at most one
   cell per step.
3. The tableau. With `T = p.eval n` steps, the head starts at position `T` and
   stays in the window `0, …, 2 * T`. Layer `t` has one wire per state ("the
   state is `q`"), per window position ("the head is here") and per window
   position and symbol ("this cell holds `a`"). `aStep_q_bit`, `aStep_h_bit`
   and `aStep_f_bit` express each wire of layer `t + 1` as a disjunction over
   (state, scanned symbol) pairs of conjunctions of layer-`t` wires and
   constants depending only on the machine; `cost_step` turns this into at
   most `stepCost` gates per wire, `cost_init` handles layer `0` (each wire is
   a constant or a function of one input bit), `layers` stacks the layers and
   `tableau_circuit` adds the output gate. The total size `sizeBound` is the
   value of the explicit polynomial `sizePoly`.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-- `L` has polynomial-size circuits. -/
def InPPoly (L : Language Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n : ℕ, ∃ s ≤ q.eval n, ∃ c : Circuit n s,
    ∀ x : Fin n → Bool, c.eval x = true ↔ List.ofFn x ∈ L

namespace PPoly

/-! ### A sized circuit builder -/

/-- Boolean functions of `n` inputs. -/
abbrev BFn (n : ℕ) : Type := (Fin n → Bool) → Bool

/-- Some wire of `c` carries `f`. -/
def Carries {n s : ℕ} (c : Circuit n s) (f : BFn n) : Prop :=
  ∃ (i : ℕ) (hi : i < s), ∀ x, c.wire x i hi = f x

theorem Carries.snoc {n s : ℕ} {c : Circuit n s} {f : BFn n} (h : Carries c f)
    (g : Gate n s) : Carries (c.snoc g) f := by
  obtain ⟨i, hi, hf⟩ := h
  exact ⟨i, Nat.lt_succ_of_lt hi, fun x => (Circuit.wire_snoc c g x i hi).trans (hf x)⟩

theorem carries_snoc {n s : ℕ} (c : Circuit n s) (g : Gate n s) :
    Carries (c.snoc g) (fun x => g.eval x (fun a => c.wire x a a.isLt)) :=
  ⟨s, Nat.lt_succ_self s, fun x => Circuit.wire_snoc_last c g x _⟩

/-- A circuit carrying `f` yields a circuit with one more gate whose output
is `f`. -/
theorem Carries.computed {n s : ℕ} {c : Circuit n s} {f : BFn n} (h : Carries c f) :
    ComputedBySize n (s + 1) f := by
  obtain ⟨i, hi, hf⟩ := h
  refine ⟨c.snoc (.and ⟨i, hi⟩ ⟨i, hi⟩), ?_⟩
  funext x
  rw [Circuit.eval_snoc]
  simp only [Gate.eval, hf, Bool.and_self]

/-- `Cost n P g k`: any circuit carrying every function in `P` extends, by at
most `k` further gates, to a circuit that carries everything it carried
before and also carries `g`. -/
def Cost (n : ℕ) (P : Set (BFn n)) (g : BFn n) (k : ℕ) : Prop :=
  ∀ (s : ℕ) (c : Circuit n s), (∀ f ∈ P, Carries c f) →
    ∃ t ≤ s + k, ∃ c' : Circuit n t, (∀ f, Carries c f → Carries c' f) ∧ Carries c' g

section builder
variable {n : ℕ} {P : Set (BFn n)}

theorem Cost.mono {g : BFn n} {k k' : ℕ} (h : Cost n P g k) (hk : k ≤ k') :
    Cost n P g k' := by
  intro s c hP
  obtain ⟨t, ht, c', h1, h2⟩ := h s c hP
  exact ⟨t, by omega, c', h1, h2⟩

theorem cost_mem {f : BFn n} (hf : f ∈ P) : Cost n P f 0 :=
  fun s c hP => ⟨s, le_rfl, c, fun _ h => h, hP f hf⟩

theorem cost_const (b : Bool) : Cost n P (fun _ => b) 1 :=
  fun s c _ => ⟨s + 1, le_rfl, c.snoc (.const b), fun _ h => h.snoc _,
    carries_snoc c (.const b)⟩

theorem cost_input (j : Fin n) : Cost n P (fun x => x j) 1 :=
  fun s c _ => ⟨s + 1, le_rfl, c.snoc (.input j), fun _ h => h.snoc _,
    carries_snoc c (.input j)⟩

theorem Cost.not {g : BFn n} {k : ℕ} (hg : Cost n P g k) :
    Cost n P (fun x => !g x) (k + 1) := by
  intro s c hP
  obtain ⟨t, ht, c', hmono, i, hi, hgi⟩ := hg s c hP
  refine ⟨t + 1, by omega, c'.snoc (.not ⟨i, hi⟩), fun f h => (hmono f h).snoc _, ?_⟩
  have h := carries_snoc c' (.not ⟨i, hi⟩)
  simpa only [Gate.eval, hgi] using h

theorem Cost.and {f g : BFn n} {k l : ℕ} (hf : Cost n P f k) (hg : Cost n P g l) :
    Cost n P (fun x => f x && g x) (k + l + 1) := by
  intro s c hP
  obtain ⟨t, ht, c', hmono, hcf⟩ := hf s c hP
  obtain ⟨u, hu, c'', hmono', j, hj, hgj⟩ := hg t c' (fun f hf => hmono f (hP f hf))
  obtain ⟨i, hi, hfi⟩ := hmono' f hcf
  refine ⟨u + 1, by omega, c''.snoc (.and ⟨i, hi⟩ ⟨j, hj⟩),
    fun k h => (hmono' k (hmono k h)).snoc _, ?_⟩
  have h := carries_snoc c'' (.and ⟨i, hi⟩ ⟨j, hj⟩)
  simpa only [Gate.eval, hfi, hgj] using h

theorem Cost.or {f g : BFn n} {k l : ℕ} (hf : Cost n P f k) (hg : Cost n P g l) :
    Cost n P (fun x => f x || g x) (k + l + 1) := by
  intro s c hP
  obtain ⟨t, ht, c', hmono, hcf⟩ := hf s c hP
  obtain ⟨u, hu, c'', hmono', j, hj, hgj⟩ := hg t c' (fun f hf => hmono f (hP f hf))
  obtain ⟨i, hi, hfi⟩ := hmono' f hcf
  refine ⟨u + 1, by omega, c''.snoc (.or ⟨i, hi⟩ ⟨j, hj⟩),
    fun k h => (hmono' k (hmono k h)).snoc _, ?_⟩
  have h := carries_snoc c'' (.or ⟨i, hi⟩ ⟨j, hj⟩)
  simpa only [Gate.eval, hfi, hgj] using h

/-- A disjunction over a list costs one constant plus, per entry, the entry's
cost and one OR gate. -/
theorem cost_any {α : Type} (l : List α) (F : α → BFn n) (k : ℕ)
    (h : ∀ a ∈ l, Cost n P (F a) k) :
    Cost n P (fun x => l.any fun a => F a x) (l.length * (k + 2) + 1) := by
  induction l with
  | nil => simpa using cost_const (n := n) (P := P) false
  | cons a l ih =>
    have h1 := (h a (List.mem_cons_self)).or (ih fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.any_cons]
    refine h1.mono ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- A function of a single input bit costs at most eight gates. -/
theorem cost_of_input (g : Bool → Bool) (j : Fin n) : Cost n P (fun x => g (x j)) 8 := by
  have e : (fun x : Fin n → Bool => g (x j)) =
      fun x => (x j && g true) || (!(x j) && g false) := by
    funext x
    cases x j <;> simp
  rw [e]
  exact (((cost_input j).and (cost_const (g true))).or
    ((cost_input j).not.and (cost_const (g false)))).mono (by omega)

/-- Adding a whole list of functions, each of cost at most `k`. -/
theorem extend_list {α : Type} (G : α → BFn n) (k : ℕ) (l : List α)
    (h : ∀ a ∈ l, Cost n P (G a) k) :
    ∀ (s : ℕ) (c : Circuit n s), (∀ f ∈ P, Carries c f) →
      ∃ t ≤ s + l.length * k, ∃ c' : Circuit n t,
        (∀ f, Carries c f → Carries c' f) ∧ ∀ a ∈ l, Carries c' (G a) := by
  induction l with
  | nil => exact fun s c _ => ⟨s, by simp, c, fun _ h => h, by simp⟩
  | cons a l ih =>
    intro s c hP
    obtain ⟨t, ht, c', hmono, hl⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb)) s c hP
    obtain ⟨u, hu, c'', hmono', ha⟩ := h a (List.mem_cons_self) t c'
      (fun f hf => hmono f (hP f hf))
    refine ⟨u, ?_, c'', fun f hf => hmono' f (hmono f hf), ?_⟩
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hmono' _ (hl b hb)

end builder

/-! ### Selecting from a one-hot family -/

theorem any_pick {α : Type} [DecidableEq α] (l : List α) (a0 : α) (h : a0 ∈ l)
    (X : α → Bool) : (l.any fun a => decide (a0 = a) && X a) = X a0 := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, -, rfl, hx⟩
    exact hx
  · intro hx
    exact ⟨a0, h, rfl, hx⟩

theorem any_pick2 {α β : Type} [DecidableEq α] [DecidableEq β] (l : List (α × β))
    (a0 : α) (b0 : β) (h : (a0, b0) ∈ l) (X : α × β → Bool) :
    (l.any fun p => (decide (a0 = p.1) && decide (b0 = p.2)) && X p) = X (a0, b0) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, -, ⟨rfl, rfl⟩, hx⟩
    exact hx
  · intro hx
    exact ⟨(a0, b0), h, ⟨rfl, rfl⟩, hx⟩

/-- The cell positions `0, …, N - 1` as integers. -/
def window (N : ℕ) : List ℤ := (List.range N).map fun i : ℕ => (i : ℤ)

theorem length_window (N : ℕ) : (window N).length = N := by simp [window]

theorem mem_window {N : ℕ} {j : ℤ} : j ∈ window N ↔ ∃ i : ℕ, i < N ∧ (i : ℤ) = j := by
  simp [window]

/-! ### A positional model of the single-tape machine

A configuration is a state, an absolute head position and the tape contents
as a function of absolute position. A halted configuration is left unchanged
by a step, so runs can be padded to a common length. -/

/-- A configuration with absolute positions. -/
structure ACfg (Γ Λ : Type) where
  /-- The machine state. -/
  q : Λ
  /-- The head position. -/
  h : ℤ
  /-- The tape contents. -/
  f : ℤ → Γ

section model
variable {Γ Λ : Type}

/-- The state after applying transition result `o` in state `q`. -/
def nextQ (o : Option (Λ × TM0.Stmt Γ)) (q : Λ) : Λ :=
  match o with
  | none => q
  | some (q', _) => q'

/-- The head position after applying transition result `o` at position `h`. -/
def hNew (o : Option (Λ × TM0.Stmt Γ)) (h : ℤ) : ℤ :=
  match o with
  | some (_, TM0.Stmt.move Dir.left) => h - 1
  | some (_, TM0.Stmt.move Dir.right) => h + 1
  | _ => h

/-- The old head position from which transition result `o` leads to `j`. -/
def hSel (o : Option (Λ × TM0.Stmt Γ)) (j : ℤ) : ℤ :=
  match o with
  | some (_, TM0.Stmt.move Dir.left) => j + 1
  | some (_, TM0.Stmt.move Dir.right) => j - 1
  | _ => j

/-- The symbol written by transition result `o`, if any. -/
def wSel (o : Option (Λ × TM0.Stmt Γ)) : Option Γ :=
  match o with
  | some (_, TM0.Stmt.write b) => some b
  | _ => none

theorem hNew_eq_iff (o : Option (Λ × TM0.Stmt Γ)) (h j : ℤ) :
    hNew o h = j ↔ h = hSel o j := by
  rcases o with _ | ⟨q', (d | b)⟩
  · exact Iff.rfl
  · cases d
    · change h - 1 = j ↔ h = j + 1
      omega
    · change h + 1 = j ↔ h = j - 1
      omega
  · exact Iff.rfl

theorem hNew_bounds (o : Option (Λ × TM0.Stmt Γ)) (h : ℤ) :
    h - 1 ≤ hNew o h ∧ hNew o h ≤ h + 1 := by
  rcases o with _ | ⟨q', (d | b)⟩
  · change h - 1 ≤ h ∧ h ≤ h + 1
    omega
  · cases d
    · change h - 1 ≤ h - 1 ∧ h - 1 ≤ h + 1
      omega
    · change h - 1 ≤ h + 1 ∧ h + 1 ≤ h + 1
      omega
  · change h - 1 ≤ h ∧ h ≤ h + 1
    omega

/-- One step of the positional model; a halted configuration is unchanged. -/
def aStep [Inhabited Λ] (M : TM0.Machine Γ Λ) (d : ACfg Γ Λ) : ACfg Γ Λ :=
  ⟨nextQ (M d.q (d.f d.h)) d.q, hNew (M d.q (d.f d.h)) d.h,
    match wSel (M d.q (d.f d.h)) with
    | none => d.f
    | some b => Function.update d.f d.h b⟩

/-- The positional configuration `d` represents the machine configuration
`c`. -/
def Rel [Inhabited Γ] [Inhabited Λ] (c : TM0.Cfg Γ Λ) (d : ACfg Γ Λ) : Prop :=
  d.q = c.q ∧ ∀ i, d.f i = c.Tape.nth (i - d.h)

variable [Inhabited Γ] [Inhabited Λ]

theorem Rel.head {c : TM0.Cfg Γ Λ} {d : ACfg Γ Λ} (hr : Rel c d) : d.f d.h = c.Tape.head := by
  rw [hr.2, sub_self]
  rfl

theorem rel_step (M : TM0.Machine Γ Λ) {c c' : TM0.Cfg Γ Λ} {d : ACfg Γ Λ} (hr : Rel c d)
    (h : TM0.step M c = some c') : Rel c' (aStep M d) := by
  have hhead := hr.head
  obtain ⟨hq, hf⟩ := hr
  obtain ⟨q, T⟩ := c
  obtain ⟨dq, dh, df⟩ := d
  change dq = q at hq
  subst hq
  change df dh = T.head at hhead
  change ∀ i, df i = T.nth (i - dh) at hf
  simp only [TM0.step] at h
  unfold aStep
  simp only [hhead]
  rcases hM : M dq T.head with _ | ⟨q', (dir | b)⟩
  · rw [hM] at h
    simp at h
  · rw [hM] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    cases dir
    · refine ⟨rfl, fun i => ?_⟩
      change df i = (T.move Dir.left).nth (i - (dh - 1))
      rw [Tape.move_left_nth, hf]
      congr 1
      omega
    · refine ⟨rfl, fun i => ?_⟩
      change df i = (T.move Dir.right).nth (i - (dh + 1))
      rw [Tape.move_right_nth, hf]
      congr 1
      omega
  · rw [hM] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨rfl, fun i => ?_⟩
    change Function.update df dh b i = (T.write b).nth (i - dh)
    rw [Tape.write_nth, Function.update_apply]
    by_cases hi : i = dh
    · subst hi
      simp
    · have : i - dh ≠ 0 := by omega
      rw [ite_eq_right hi, ite_eq_right this, hf]

theorem rel_halt (M : TM0.Machine Γ Λ) {c : TM0.Cfg Γ Λ} {d : ACfg Γ Λ} (hr : Rel c d)
    (h : TM0.step M c = none) : aStep M d = d := by
  have hhead := hr.head
  obtain ⟨hq, hf⟩ := hr
  obtain ⟨q, T⟩ := c
  obtain ⟨dq, dh, df⟩ := d
  change dq = q at hq
  subst hq
  change df dh = T.head at hhead
  simp only [TM0.step, Option.map_eq_none_iff] at h
  unfold aStep
  simp only [hhead, h]
  rfl

theorem iterate_none (M : TM0.Machine Γ Λ) (k : ℕ) :
    (flip bind (TM0.step M))^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

theorem rel_iterate (M : TM0.Machine Γ Λ) (k : ℕ) :
    ∀ (c0 c : TM0.Cfg Γ Λ) (d0 : ACfg Γ Λ), Rel c0 d0 →
      (flip bind (TM0.step M))^[k] (some c0) = some c → Rel c ((aStep M)^[k] d0) := by
  induction k with
  | zero =>
    intro c0 c d0 hr h
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact hr
  | succ k ih =>
    intro c0 c d0 hr h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind (TM0.step M))^[k] (TM0.step M c0) = some c at h
    rcases hs : TM0.step M c0 with _ | c1
    · rw [hs, iterate_none] at h
      cases h
    · rw [hs] at h
      exact ih c1 c (aStep M d0) (rel_step M hr hs) h

/-- A run that halts after `k` steps is represented, after any `T ≥ k` steps
of the positional model, by a configuration in the halting state. -/
theorem final_state (M : TM0.Machine Γ Λ) {k T : ℕ} (hkT : k ≤ T) {c0 c : TM0.Cfg Γ Λ}
    {d0 : ACfg Γ Λ} (hr : Rel c0 d0)
    (hrun : (flip bind (TM0.step M))^[k] (some c0) = some c) (hhalt : TM0.step M c = none) :
    ((aStep M)^[T] d0).q = c.q := by
  have h1 := rel_iterate M k c0 c d0 hr hrun
  have h2 := rel_halt M h1 hhalt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkT
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed h2]
  exact h1.1

omit [Inhabited Γ] in
theorem head_bounds (M : TM0.Machine Γ Λ) (d0 : ACfg Γ Λ) (t : ℕ) :
    d0.h - t ≤ ((aStep M)^[t] d0).h ∧ ((aStep M)^[t] d0).h ≤ d0.h + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := hNew_bounds (M ((aStep M)^[t] d0).q (((aStep M)^[t] d0).f ((aStep M)^[t] d0).h))
      ((aStep M)^[t] d0).h
    change d0.h - (t + 1 : ℕ) ≤ hNew _ _ ∧ hNew _ _ ≤ d0.h + (t + 1 : ℕ)
    push_cast
    omega

/-! ### One step, bit by bit -/

variable [DecidableEq Γ] [DecidableEq Λ]

omit [Inhabited Γ] in
theorem aStep_q_bit (M : TM0.Machine Γ Λ) (d : ACfg Γ Λ) (l : List (Λ × Γ))
    (hl : (d.q, d.f d.h) ∈ l) (q' : Λ) :
    decide ((aStep M d).q = q') = l.any fun p =>
      (decide (d.q = p.1) && decide (d.f d.h = p.2)) &&
        decide (nextQ (M p.1 p.2) p.1 = q') := by
  rw [any_pick2 l _ _ hl]
  rfl

omit [Inhabited Γ] in
theorem aStep_h_bit (M : TM0.Machine Γ Λ) (d : ACfg Γ Λ) (l : List (Λ × Γ))
    (hl : (d.q, d.f d.h) ∈ l) (j : ℤ) :
    decide ((aStep M d).h = j) = l.any fun p =>
      (decide (d.q = p.1) && decide (d.f d.h = p.2)) &&
        decide (d.h = hSel (M p.1 p.2) j) := by
  rw [any_pick2 l _ _ hl]
  exact decide_eq_decide.mpr (hNew_eq_iff _ _ _)

omit [Inhabited Γ] in
theorem aStep_f_bit (M : TM0.Machine Γ Λ) (d : ACfg Γ Λ) (l : List (Λ × Γ))
    (hl : (d.q, d.f d.h) ∈ l) (j : ℤ) (a' : Γ) :
    decide ((aStep M d).f j = a') = l.any fun p =>
      (decide (d.q = p.1) && decide (d.f d.h = p.2)) &&
        ((decide (d.h = j) && decide (wSel (M p.1 p.2) = some a')) ||
          (!(decide (d.h = j) && (wSel (M p.1 p.2)).isSome) && decide (d.f j = a'))) := by
  rw [any_pick2 l _ _ hl]
  unfold aStep
  rcases hw : wSel (M d.q (d.f d.h)) with _ | b
  · simp
  · by_cases hj : d.h = j
    · subst hj
      simp
    · have hj' : j ≠ d.h := fun h => hj h.symm
      simp [hj, hj']

omit [Inhabited Γ] [Inhabited Λ] [DecidableEq Λ] in
theorem head_bit (d : ACfg Γ Λ) (N : ℕ) (h0 : 0 ≤ d.h) (hN : d.h < N) (a : Γ) :
    decide (d.f d.h = a) =
      (window N).any fun j => decide (d.h = j) && decide (d.f j = a) := by
  rw [any_pick (window N) d.h (mem_window.mpr ⟨d.h.toNat, by omega, by omega⟩)
    (fun j => decide (d.f j = a))]

end model

/-! ### The tableau as a family of wires -/

theorem length_pairs (Γ Λ : Type) [Fintype Γ] [Fintype Λ] :
    (Finset.univ : Finset (Λ × Γ)).toList.length = Fintype.card Λ * Fintype.card Γ := by
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod]

/-- Indices of the wires of one layer: a state, a head position in the
window, or a window cell together with a symbol. -/
abbrev Idx (Γ Λ : Type) (N : ℕ) : Type := Λ ⊕ (Fin N ⊕ (Fin N × Γ))

theorem card_idx (Γ Λ : Type) [Fintype Γ] [Fintype Λ] (N : ℕ) :
    (Finset.univ : Finset (Idx Γ Λ N)).toList.length =
      Fintype.card Λ + (N + N * Fintype.card Γ) := by
  rw [Finset.length_toList, Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

section tableau
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {n : ℕ}

/-- Each cell of the initial tape is, as a function of the input, either one
embedded input bit or the blank. -/
theorem init_cell (embed : Bool → Γ) (n : ℕ) (i : ℤ) :
    (∃ k : Fin n, ∀ x : Fin n → Bool,
      (Tape.mk₁ ((List.ofFn x).map embed)).nth i = embed (x k)) ∨
    (∀ x : Fin n → Bool, (Tape.mk₁ ((List.ofFn x).map embed)).nth i = default) := by
  rcases i with m | m
  · have key : ∀ x : Fin n → Bool, (Tape.mk₁ ((List.ofFn x).map embed)).nth (Int.ofNat m) =
        ((List.ofFn x).map embed).getI m := by
      intro x
      change (Tape.mk₁ ((List.ofFn x).map embed)).nth (m : ℤ) = _
      rw [Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat, ListBlank.nth_mk]
    by_cases hm : m < n
    · refine Or.inl ⟨⟨m, hm⟩, fun x => ?_⟩
      rw [key, List.getI_eq_getElem _ (by simpa using hm)]
      simp
    · refine Or.inr fun x => ?_
      rw [key, List.getI_eq_default _ (by simpa using Nat.le_of_not_lt hm)]
  · exact Or.inr fun x => rfl

variable (M : TM0.Machine Γ Λ) (embed : Bool → Γ) (T : ℕ)

/-- The initial positional configuration on input `x`: the head is at
position `T` and the input occupies positions `T, …, T + n - 1`. -/
def d0 (x : Fin n → Bool) : ACfg Γ Λ :=
  ⟨default, T, fun i => (Tape.mk₁ ((List.ofFn x).map embed)).nth (i - T)⟩

/-- The positional configuration after `t` steps on input `x`. -/
def cfg (t : ℕ) (x : Fin n → Bool) : ACfg Γ Λ := (aStep M)^[t] (d0 embed T x)

theorem rel_init (x : Fin n → Bool) :
    Rel (TM0.init ((List.ofFn x).map embed) : TM0.Cfg Γ Λ) (d0 embed T x) :=
  ⟨rfl, fun _ => rfl⟩

theorem cfg_succ (t : ℕ) (x : Fin n → Bool) :
    cfg M embed T (t + 1) x = aStep M (cfg M embed T t x) :=
  Function.iterate_succ_apply' _ _ _

theorem cfg_h {t : ℕ} (ht : t ≤ T) (x : Fin n → Bool) :
    0 ≤ (cfg M embed T t x).h ∧ (cfg M embed T t x).h < ((2 * T + 1 : ℕ) : ℤ) := by
  have h := head_bounds M (d0 embed T x) t
  change (T : ℤ) - t ≤ (cfg M embed T t x).h ∧ (cfg M embed T t x).h ≤ (T : ℤ) + t at h
  push_cast
  omega

variable [DecidableEq Γ] [DecidableEq Λ]

/-- "The state after `t` steps is `q`." -/
def QB (t : ℕ) (q : Λ) : BFn n := fun x => decide ((cfg M embed T t x).q = q)

/-- "The head after `t` steps is at position `j`." -/
def HB (t : ℕ) (j : ℤ) : BFn n := fun x => decide ((cfg M embed T t x).h = j)

/-- "Cell `j` after `t` steps holds `a`." -/
def CB (t : ℕ) (j : ℤ) (a : Γ) : BFn n := fun x => decide ((cfg M embed T t x).f j = a)

/-- "The scanned symbol after `t` steps is `a`." -/
def SB (t : ℕ) (a : Γ) : BFn n :=
  fun x => decide ((cfg M embed T t x).f (cfg M embed T t x).h = a)

/-- The wires of layer `t`, for the window of positions `0, …, 2 * T`. -/
def W (t : ℕ) : Idx Γ Λ (2 * T + 1) → BFn n :=
  Sum.elim (QB M embed T t)
    (Sum.elim (fun j => HB M embed T t ((j : ℕ) : ℤ))
      (fun p => CB M embed T t ((p.1 : ℕ) : ℤ) p.2))

theorem cost_QB (t : ℕ) (q : Λ) :
    Cost n (Set.range (W M embed T t)) (QB M embed T t q) 0 :=
  cost_mem (f := QB M embed T t q) ⟨Sum.inl q, rfl⟩

theorem cost_HB {t : ℕ} (ht : t ≤ T) (j : ℤ) :
    Cost n (Set.range (W M embed T t)) (HB M embed T t j) 1 := by
  by_cases hj : 0 ≤ j ∧ j < ((2 * T + 1 : ℕ) : ℤ)
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, (i : ℤ) = j := ⟨j.toNat, by omega⟩
    have hi : i < 2 * T + 1 := by omega
    have hmem : (HB M embed T t (i : ℤ) : BFn n) ∈ Set.range (W M embed T t) :=
      ⟨Sum.inr (Sum.inl ⟨i, hi⟩), rfl⟩
    exact (cost_mem hmem).mono (by omega)
  · have e : (HB M embed T t j : BFn n) = fun _ => false := by
      funext x
      have := cfg_h M embed T ht x
      exact decide_eq_false (by omega)
    rw [e]
    exact cost_const false

theorem cost_CB (t : ℕ) (i : ℕ) (hi : i < 2 * T + 1) (a : Γ) :
    Cost n (Set.range (W M embed T t)) (CB M embed T t (i : ℤ) a) 0 :=
  cost_mem (f := CB M embed T t (i : ℤ) a) ⟨Sum.inr (Sum.inr (⟨i, hi⟩, a)), rfl⟩

theorem cost_SB {t : ℕ} (ht : t ≤ T) (a : Γ) :
    Cost n (Set.range (W M embed T t)) (SB M embed T t a) (4 * (2 * T + 1) + 1) := by
  have e : (SB M embed T t a : BFn n) = fun x => (window (2 * T + 1)).any fun j =>
      HB M embed T t j x && CB M embed T t j a x := by
    funext x
    have h := cfg_h M embed T ht x
    exact head_bit (cfg M embed T t x) (2 * T + 1) h.1 h.2 a
  rw [e]
  refine (cost_any (window (2 * T + 1))
    (fun j x => HB M embed T t j x && CB M embed T t j a x) 2 ?_).mono ?_
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_window.mp hj
    exact ((cost_HB M embed T ht (i : ℤ)).and (cost_CB M embed T t i hi a)).mono (by omega)
  · rw [length_window]
    omega

theorem cost_AB {t : ℕ} (ht : t ≤ T) (q : Λ) (a : Γ) :
    Cost n (Set.range (W M embed T t))
      (fun x => QB M embed T t q x && SB M embed T t a x) (4 * (2 * T + 1) + 2) :=
  ((cost_QB M embed T t q).and (cost_SB M embed T ht a)).mono (by omega)

/-- The number of gates spent on one wire of a non-initial layer. -/
def stepCost (a g T : ℕ) : ℕ := a * g * (4 * (2 * T + 1) + 12 + 2) + 1

/-- Every wire of layer `t + 1` is obtained from the wires of layer `t` with
at most `stepCost` gates. -/
theorem cost_step [Fintype Γ] [Fintype Λ] {t : ℕ} (ht : t ≤ T) (i : Idx Γ Λ (2 * T + 1)) :
    Cost n (Set.range (W M embed T t)) (W M embed T (t + 1) i)
      (stepCost (Fintype.card Λ) (Fintype.card Γ) T) := by
  have hmem : ∀ x : Fin n → Bool, ((cfg M embed T t x).q,
      (cfg M embed T t x).f (cfg M embed T t x).h) ∈ (Finset.univ : Finset (Λ × Γ)).toList :=
    fun x => Finset.mem_toList.mpr (Finset.mem_univ _)
  have hlen : (Finset.univ : Finset (Λ × Γ)).toList.length * (4 * (2 * T + 1) + 12 + 2) + 1 ≤
      stepCost (Fintype.card Λ) (Fintype.card Γ) T := by
    rw [length_pairs Γ Λ, stepCost]
  rcases i with q' | j | ⟨j, a'⟩
  · change Cost n _ (QB M embed T (t + 1) q') _
    have e : (QB M embed T (t + 1) q' : BFn n) = fun x => (Finset.univ : Finset (Λ × Γ)).toList.any
        fun p => (QB M embed T t p.1 x && SB M embed T t p.2 x) &&
          decide (nextQ (M p.1 p.2) p.1 = q') := by
      funext x
      change decide ((cfg M embed T (t + 1) x).q = q') = _
      rw [cfg_succ]
      exact aStep_q_bit M (cfg M embed T t x) _ (hmem x) q'
    rw [e]
    refine (cost_any _ (fun (p : Λ × Γ) x => (QB M embed T t p.1 x && SB M embed T t p.2 x) &&
      decide (nextQ (M p.1 p.2) p.1 = q')) (4 * (2 * T + 1) + 12) ?_).mono hlen
    intro p _
    exact ((cost_AB M embed T ht p.1 p.2).and (cost_const _)).mono (by omega)
  · change Cost n _ (HB M embed T (t + 1) ((j : ℕ) : ℤ)) _
    have e : (HB M embed T (t + 1) ((j : ℕ) : ℤ) : BFn n) = fun x =>
        (Finset.univ : Finset (Λ × Γ)).toList.any
        fun p => (QB M embed T t p.1 x && SB M embed T t p.2 x) &&
          HB M embed T t (hSel (M p.1 p.2) ((j : ℕ) : ℤ)) x := by
      funext x
      change decide ((cfg M embed T (t + 1) x).h = _) = _
      rw [cfg_succ]
      exact aStep_h_bit M (cfg M embed T t x) _ (hmem x) _
    rw [e]
    refine (cost_any _ (fun (p : Λ × Γ) x => (QB M embed T t p.1 x && SB M embed T t p.2 x) &&
      HB M embed T t (hSel (M p.1 p.2) ((j : ℕ) : ℤ)) x) (4 * (2 * T + 1) + 12) ?_).mono hlen
    intro p _
    exact ((cost_AB M embed T ht p.1 p.2).and (cost_HB M embed T ht _)).mono (by omega)
  · change Cost n _ (CB M embed T (t + 1) ((j : ℕ) : ℤ) a') _
    have e : (CB M embed T (t + 1) ((j : ℕ) : ℤ) a' : BFn n) = fun x =>
        (Finset.univ : Finset (Λ × Γ)).toList.any
        fun p => (QB M embed T t p.1 x && SB M embed T t p.2 x) &&
          ((HB M embed T t ((j : ℕ) : ℤ) x && decide (wSel (M p.1 p.2) = some a')) ||
            (!(HB M embed T t ((j : ℕ) : ℤ) x && (wSel (M p.1 p.2)).isSome) &&
              CB M embed T t ((j : ℕ) : ℤ) a' x)) := by
      funext x
      change decide ((cfg M embed T (t + 1) x).f _ = a') = _
      rw [cfg_succ]
      exact aStep_f_bit M (cfg M embed T t x) _ (hmem x) _ a'
    rw [e]
    refine (cost_any _ (fun (p : Λ × Γ) x => (QB M embed T t p.1 x && SB M embed T t p.2 x) &&
      ((HB M embed T t ((j : ℕ) : ℤ) x && decide (wSel (M p.1 p.2) = some a')) ||
        (!(HB M embed T t ((j : ℕ) : ℤ) x && (wSel (M p.1 p.2)).isSome) &&
          CB M embed T t ((j : ℕ) : ℤ) a' x))) (4 * (2 * T + 1) + 12) ?_).mono hlen
    intro p _
    have hH := cost_HB (n := n) M embed T ht ((j : ℕ) : ℤ)
    have hC := cost_CB (n := n) M embed T t j j.isLt a'
    exact ((cost_AB M embed T ht p.1 p.2).and
      ((hH.and (cost_const _)).or ((hH.and (cost_const _)).not.and hC))).mono (by omega)

/-- Every wire of layer `0` is a constant or a function of one input bit. -/
theorem cost_init (i : Idx Γ Λ (2 * T + 1)) :
    Cost n (∅ : Set (BFn n)) (W M embed T 0 i) 8 := by
  rcases i with q | j | ⟨j, a⟩
  · change Cost n _ (fun _ : Fin n → Bool => decide ((default : Λ) = q)) _
    exact (cost_const _).mono (by omega)
  · change Cost n _ (fun _ : Fin n → Bool => decide ((T : ℤ) = ((j : ℕ) : ℤ))) _
    exact (cost_const _).mono (by omega)
  · change Cost n _ (fun x : Fin n → Bool => decide
      ((Tape.mk₁ ((List.ofFn x).map embed)).nth (((j : ℕ) : ℤ) - T) = a)) _
    rcases init_cell embed n (((j : ℕ) : ℤ) - T) with ⟨k, hk⟩ | hk
    · have e : (fun x : Fin n → Bool => decide
          ((Tape.mk₁ ((List.ofFn x).map embed)).nth (((j : ℕ) : ℤ) - T) = a)) =
          fun x => (fun b => decide (embed b = a)) (x k) := by
        funext x
        rw [hk]
      rw [e]
      exact cost_of_input (fun b => decide (embed b = a)) k
    · have e : (fun x : Fin n → Bool => decide
          ((Tape.mk₁ ((List.ofFn x).map embed)).nth (((j : ℕ) : ℤ) - T) = a)) =
          fun _ => decide ((default : Γ) = a) := by
        funext x
        rw [hk]
      rw [e]
      exact (cost_const _).mono (by omega)

/-- Some circuit carries every wire of layer `t`. -/
theorem layers [Fintype Γ] [Fintype Λ] (t : ℕ) (ht : t ≤ T) :
    ∃ s ≤ (Fintype.card Λ + ((2 * T + 1) + (2 * T + 1) * Fintype.card Γ)) * 8 +
        t * ((Fintype.card Λ + ((2 * T + 1) + (2 * T + 1) * Fintype.card Γ)) *
          stepCost (Fintype.card Λ) (Fintype.card Γ) T),
      ∃ c : Circuit n s, ∀ i, Carries c (W M embed T t i) := by
  induction t with
  | zero =>
    obtain ⟨s, hs, c, -, hc⟩ := extend_list (P := (∅ : Set (BFn n))) (W M embed T 0) 8
      (Finset.univ : Finset (Idx Γ Λ (2 * T + 1))).toList
      (fun i _ => cost_init M embed T i) 0 (fun i => i.elim0) (by simp)
    rw [card_idx Γ Λ] at hs
    exact ⟨s, by omega, c, fun i => hc i (Finset.mem_toList.mpr (Finset.mem_univ _))⟩
  | succ t ih =>
    obtain ⟨s, hs, c, hc⟩ := ih (by omega)
    obtain ⟨s', hs', c', -, hc'⟩ := extend_list (P := Set.range (W M embed T t))
      (W M embed T (t + 1)) (stepCost (Fintype.card Λ) (Fintype.card Γ) T)
      (Finset.univ : Finset (Idx Γ Λ (2 * T + 1))).toList
      (fun i _ => cost_step M embed T (by omega) i) s c (by rintro f ⟨i, rfl⟩; exact hc i)
    rw [card_idx Γ Λ] at hs'
    refine ⟨s', ?_, c', fun i => hc' i (Finset.mem_toList.mpr (Finset.mem_univ _))⟩
    rw [Nat.succ_mul t]
    omega

/-- The explicit size of the tableau circuit for `T` steps of a machine with
`a` states and `g` tape symbols. -/
def sizeBound (a g T : ℕ) : ℕ :=
  (a + ((2 * T + 1) + (2 * T + 1) * g)) * 8 +
    T * ((a + ((2 * T + 1) + (2 * T + 1) * g)) * stepCost a g T) + (a * 4 + 2)

/-- The tableau circuit: a circuit of size at most `sizeBound` whose output
is `accept` applied to the state of the positional model after `T` steps. -/
theorem tableau_circuit [Fintype Γ] [Fintype Λ] (accept : Λ → Bool) :
    ∃ s ≤ sizeBound (Fintype.card Λ) (Fintype.card Γ) T, ∃ c : Circuit n s,
      ∀ x, c.eval x = accept (cfg M embed T T x).q := by
  obtain ⟨s, hs, c, hc⟩ := layers (n := n) M embed T T le_rfl
  have e : (fun x : Fin n → Bool => accept (cfg M embed T T x).q) =
      fun x => (Finset.univ : Finset Λ).toList.any fun q => QB M embed T T q x && accept q := by
    funext x
    exact (any_pick _ (cfg M embed T T x).q (Finset.mem_toList.mpr (Finset.mem_univ _))
      accept).symm
  have hcost : Cost n (Set.range (W M embed T T))
      (fun x : Fin n → Bool => accept (cfg M embed T T x).q) (Fintype.card Λ * 4 + 1) := by
    rw [e]
    refine (cost_any _ (fun (q : Λ) x => QB M embed T T q x && accept q) 2 ?_).mono ?_
    · intro q _
      exact ((cost_QB M embed T T q).and (cost_const (accept q))).mono (by omega)
    · rw [Finset.length_toList, Finset.card_univ]
  obtain ⟨s', hs', c', -, hc'⟩ := hcost s c (by rintro f ⟨i, rfl⟩; exact hc i)
  obtain ⟨c'', hc''⟩ := hc'.computed
  refine ⟨s' + 1, ?_, c'', fun x => congrFun hc'' x⟩
  unfold sizeBound
  omega

end tableau

/-! ### The size bound is a polynomial -/

/-- A polynomial whose value at `n` is `sizeBound a g (p.eval n)`. -/
noncomputable def sizePoly (p : Polynomial ℕ) (a g : ℕ) : Polynomial ℕ :=
  (Polynomial.C a + ((Polynomial.C 2 * p + Polynomial.C 1) +
      (Polynomial.C 2 * p + Polynomial.C 1) * Polynomial.C g)) * Polynomial.C 8 +
    p * ((Polynomial.C a + ((Polynomial.C 2 * p + Polynomial.C 1) +
      (Polynomial.C 2 * p + Polynomial.C 1) * Polynomial.C g)) *
      (Polynomial.C a * Polynomial.C g *
        (Polynomial.C 4 * (Polynomial.C 2 * p + Polynomial.C 1) + Polynomial.C 12 +
          Polynomial.C 2) + Polynomial.C 1)) +
    Polynomial.C (a * 4 + 2)

theorem sizePoly_eval (p : Polynomial ℕ) (a g n : ℕ) :
    (sizePoly p a g).eval n = sizeBound a g (p.eval n) := by
  simp only [sizePoly, sizeBound, stepCost, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]

end PPoly

/-! ### P is contained in P/poly -/

/-- A language decided in polynomial time by a single-tape machine has
polynomial-size circuits. -/
theorem inPPoly_of_singleTapeInP {L : Language Bool} (h : SingleTapeInP L) : InPPoly L := by
  obtain ⟨dec, hdec, Γ, Λ, _, _, _, _, M, embed, accept, p, -, -, hrun⟩ := h
  classical
  refine ⟨PPoly.sizePoly p (Fintype.card Λ) (Fintype.card Γ), fun n => ?_⟩
  obtain ⟨s, hs, c, hc⟩ := PPoly.tableau_circuit (n := n) M embed (p.eval n) accept
  refine ⟨s, by rw [PPoly.sizePoly_eval]; exact hs, c, fun x => ?_⟩
  obtain ⟨k, hk, cf, hrun', hhalt, hacc⟩ := hrun (List.ofFn x)
  have hk' : k ≤ p.eval n := by simpa [encodeBits] using hk
  have hq := PPoly.final_state M hk' (PPoly.rel_init embed (p.eval n) x) hrun' hhalt
  rw [hc x, hdec]
  change accept ((PPoly.aStep M)^[p.eval n] (PPoly.d0 embed (p.eval n) x)).q = true ↔ _
  rw [hq, hacc]

/-- **P ⊆ P/poly.** -/
theorem inPPoly_of_inP {L : Language Bool} : InP L → InPPoly L :=
  fun h => inPPoly_of_singleTapeInP ((inP_iff_singleTapeInP L).mp h)

/-- A language in NP without polynomial-size circuits would separate P from
NP. No such language is exhibited here. -/
theorem pNeNP_of_not_inPPoly {L : Language Bool} : InNP L → ¬ InPPoly L → PNeNP :=
  fun h₁ h₂ => ⟨L, h₁, fun h => h₂ (inPPoly_of_inP h)⟩

/-! ### Sanity checks and closure properties -/

/-- `InPPoly` in terms of `ComputedBySizeLE`: for each input length, the
characteristic function of `L` on that length has a circuit of size at most
`q.eval n`. -/
theorem inPPoly_iff {L : Language Bool} :
    InPPoly L ↔ ∃ q : Polynomial ℕ, ∀ n : ℕ, ∃ f : (Fin n → Bool) → Bool,
      ComputedBySizeLE n (q.eval n) f ∧ ∀ x, f x = true ↔ List.ofFn x ∈ L := by
  constructor
  · rintro ⟨q, h⟩
    refine ⟨q, fun n => ?_⟩
    obtain ⟨s, hs, c, hc⟩ := h n
    exact ⟨c.eval, ⟨s, hs, c, rfl⟩, hc⟩
  · rintro ⟨q, h⟩
    refine ⟨q, fun n => ?_⟩
    obtain ⟨f, ⟨s, hs, c, rfl⟩, hf⟩ := h n
    exact ⟨s, hs, c, hf⟩

/-- The empty language has polynomial-size (indeed constant-size) circuits. -/
theorem inPPoly_zero : InPPoly (0 : Language Bool) := by
  refine ⟨Polynomial.C 1, fun n => ?_⟩
  obtain ⟨c, hc⟩ := computedBySize_const n false
  refine ⟨1, by simp, c, fun x => ?_⟩
  rw [hc]
  simp [Language.notMem_zero]

/-- The language of all bitstrings has polynomial-size circuits. -/
theorem inPPoly_top : InPPoly (⊤ : Language Bool) := by
  refine ⟨Polynomial.C 1, fun n => ?_⟩
  obtain ⟨c, hc⟩ := computedBySize_const n true
  refine ⟨1, by simp, c, fun x => ?_⟩
  rw [hc]
  exact ⟨fun _ => trivial, fun _ => rfl⟩

/-- Negating the output of a circuit costs one gate. -/
theorem computedBySize_not {n s : ℕ} (c : Circuit n s) :
    ComputedBySize n (s + 1) (fun x => !c.eval x) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨c.snoc (.const true), ?_⟩
    funext x
    rw [Circuit.eval_snoc]
    simp [Gate.eval, Circuit.eval]
  · refine ⟨c.snoc (.not ⟨s - 1, Nat.sub_one_lt_of_lt hs⟩), ?_⟩
    funext x
    rw [Circuit.eval_snoc]
    simp [Gate.eval, Circuit.eval, hs]

/-- P/poly is closed under complement. -/
theorem inPPoly_complement {L : Language Bool} (h : InPPoly L) : InPPoly (complement L) := by
  obtain ⟨q, h⟩ := h
  refine ⟨q + Polynomial.C 1, fun n => ?_⟩
  obtain ⟨s, hs, c, hc⟩ := h n
  obtain ⟨c', hc'⟩ := computedBySize_not c
  refine ⟨s + 1, by simpa using hs, c', fun x => ?_⟩
  rw [hc']
  change (!c.eval x) = true ↔ List.ofFn x ∉ L
  rw [← hc x]
  cases c.eval x <;> simp

#print axioms PPoly.extend_list
#print axioms PPoly.cost_any
#print axioms PPoly.rel_step
#print axioms PPoly.rel_halt
#print axioms PPoly.final_state
#print axioms PPoly.head_bounds
#print axioms PPoly.cost_step
#print axioms PPoly.cost_init
#print axioms PPoly.layers
#print axioms PPoly.tableau_circuit
#print axioms PPoly.sizePoly_eval
#print axioms inPPoly_of_singleTapeInP
#print axioms inPPoly_of_inP
#print axioms pNeNP_of_not_inPPoly
#print axioms inPPoly_iff
#print axioms inPPoly_zero
#print axioms inPPoly_top
#print axioms computedBySize_not
#print axioms inPPoly_complement

end PvsNpCertificates
