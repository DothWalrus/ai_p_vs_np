module

public import PvsNpCertificates.Circuits
import Mathlib.Tactic

/-!
Completeness of the circuit model of `Circuits.lean`.

Every Boolean function is computed by some circuit, so the lower bound of
`Circuits.lean` is not vacuous: some function has a well-defined minimum
circuit size and that minimum exceeds `2 ^ n / (4 * n)`. The construction is a
disjunctive normal form and gives no useful size bound.

These lemmas originate from the independent audit of 2026-12-24, which noted
that without them "needs more than k gates" could hold vacuously.
-/

@[expose] public section

namespace PvsNpCertificates

namespace Circuit
variable {n s : ℕ}

/-- The last wire of `c.snoc g` carries the value of `g`. -/
theorem wire_snoc_last (c : Circuit n s) (g : Gate n s) (x : Fin n → Bool)
    (h : s < s + 1) :
    (c.snoc g).wire x s h = g.eval x (fun a => c.wire x a a.isLt) := by
  have hgate : c.snoc g ⟨s, h⟩ = g :=
    Fin.snoc_last (α := fun i : Fin (s + 1) => Gate n i) g c
  rw [wire, hgate]
  congr 1
  funext a
  exact wire_snoc c g x a a.isLt

theorem wire_snoc' (c : Circuit n s) (g : Gate n s) (x : Fin n → Bool) (i : ℕ)
    (h : i < s + 1) (hi : i < s) : (c.snoc g).wire x i h = c.wire x i hi :=
  wire_snoc c g x i hi

theorem eval_eq_wire (c : Circuit n (s + 1)) (x : Fin n → Bool) :
    c.eval x = c.wire x s (Nat.lt_succ_self s) := by
  rw [eval, dite_eq_left (Nat.succ_pos s)]
  simp only [Nat.add_sub_cancel]

end Circuit

/-- The empty circuit. -/
def emptyCircuit (n : ℕ) : Circuit n 0 := fun i => i.elim0

/-- XOR of two inputs with 6 gates: in0, in1, or(0,1), and(0,1), not 3, and(2,4). -/
def xorCircuit : Circuit 2 6 :=
  (((((((emptyCircuit 2).snoc (.input 0)).snoc (.input 1)).snoc (.or ⟨0, by omega⟩ ⟨1, by omega⟩)).snoc
    (.and ⟨0, by omega⟩ ⟨1, by omega⟩)).snoc (.not ⟨3, by omega⟩)).snoc
    (.and ⟨2, by omega⟩ ⟨4, by omega⟩))

theorem xorCircuit_eval (x : Fin 2 → Bool) : xorCircuit.eval x = xor (x 0) (x 1) := by
  simp [xorCircuit, Circuit.eval_snoc, Circuit.wire_snoc_last, Circuit.wire_snoc', Gate.eval]
  cases x 0 <;> cases x 1 <;> rfl

/-! ### Completeness: every Boolean function has a circuit -/

/-- Some wire of `c` carries `f`. -/
def Circuit.Has {n s : ℕ} (c : Circuit n s) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (i : ℕ) (hi : i < s), ∀ x, c.wire x i hi = f x

theorem Circuit.Has.snoc {n s : ℕ} {c : Circuit n s} {f : (Fin n → Bool) → Bool}
    (h : c.Has f) (g : Gate n s) : (c.snoc g).Has f := by
  obtain ⟨i, hi, hf⟩ := h
  exact ⟨i, Nat.lt_succ_of_lt hi, fun x => (Circuit.wire_snoc c g x i hi).trans (hf x)⟩

theorem Circuit.has_snoc {n s : ℕ} (c : Circuit n s) (g : Gate n s) :
    (c.snoc g).Has (fun x => g.eval x (fun a => c.wire x a a.isLt)) :=
  ⟨s, Nat.lt_succ_self s, fun x => Circuit.wire_snoc_last c g x _⟩

/-- `f` can be added to any circuit: every circuit extends to one that still
carries all the functions it carried and also carries `f`. -/
def Addable (n : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (s : ℕ) (c : Circuit n s), ∃ (t : ℕ) (c' : Circuit n t),
    (∀ g, c.Has g → c'.Has g) ∧ c'.Has f

theorem addable_const (n : ℕ) (b : Bool) : Addable n (fun _ => b) := fun _ c =>
  ⟨_, c.snoc (.const b), fun _ h => h.snoc _, Circuit.has_snoc c (.const b)⟩

theorem addable_input (n : ℕ) (j : Fin n) : Addable n (fun x => x j) := fun _ c =>
  ⟨_, c.snoc (.input j), fun _ h => h.snoc _, Circuit.has_snoc c (.input j)⟩

theorem Addable.not {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Addable n f) :
    Addable n (fun x => !f x) := by
  intro s c
  obtain ⟨t, c', hmono, i, hi, hfi⟩ := hf s c
  refine ⟨_, c'.snoc (.not ⟨i, hi⟩), fun g h => (hmono g h).snoc _, ?_⟩
  have h := Circuit.has_snoc c' (.not ⟨i, hi⟩)
  simpa only [Gate.eval, hfi] using h

theorem Addable.and {n : ℕ} {f g : (Fin n → Bool) → Bool} (hf : Addable n f)
    (hg : Addable n g) : Addable n (fun x => f x && g x) := by
  intro s c
  obtain ⟨t, c', hmono, hcf⟩ := hf s c
  obtain ⟨u, c'', hmono', j, hj, hgj⟩ := hg t c'
  obtain ⟨i, hi, hfi⟩ := hmono' f hcf
  refine ⟨_, c''.snoc (.and ⟨i, hi⟩ ⟨j, hj⟩),
    fun k h => (hmono' k (hmono k h)).snoc _, ?_⟩
  have h := Circuit.has_snoc c'' (.and ⟨i, hi⟩ ⟨j, hj⟩)
  simpa only [Gate.eval, hfi, hgj] using h

theorem Addable.or {n : ℕ} {f g : (Fin n → Bool) → Bool} (hf : Addable n f)
    (hg : Addable n g) : Addable n (fun x => f x || g x) := by
  intro s c
  obtain ⟨t, c', hmono, hcf⟩ := hf s c
  obtain ⟨u, c'', hmono', j, hj, hgj⟩ := hg t c'
  obtain ⟨i, hi, hfi⟩ := hmono' f hcf
  refine ⟨_, c''.snoc (.or ⟨i, hi⟩ ⟨j, hj⟩),
    fun k h => (hmono' k (hmono k h)).snoc _, ?_⟩
  have h := Circuit.has_snoc c'' (.or ⟨i, hi⟩ ⟨j, hj⟩)
  simpa only [Gate.eval, hfi, hgj] using h

/-- A literal: `x j` or its negation, according to `b`. -/
theorem addable_literal (n : ℕ) (j : Fin n) (b : Bool) : Addable n (fun x => x j == b) := by
  cases b
  · have h := (addable_input n j).not
    have e : (fun x : Fin n → Bool => x j == false) = fun x => !x j := by
      funext x; cases x j <;> rfl
    rw [e]; exact h
  · have e : (fun x : Fin n → Bool => x j == true) = fun x => x j := by
      funext x; cases x j <;> rfl
    rw [e]; exact addable_input n j

/-- A conjunction of literals over a list of variables. -/
theorem addable_minterm (n : ℕ) (a : Fin n → Bool) (l : List (Fin n)) :
    Addable n (fun x => l.all fun j => x j == a j) := by
  induction l with
  | nil => simpa using addable_const n true
  | cons j l ih => simpa only [List.all_cons] using (addable_literal n j (a j)).and ih

/-- A disjunction of selected minterms. -/
theorem addable_dnf (n : ℕ) (f : (Fin n → Bool) → Bool) (L : List (Fin n → Bool)) :
    Addable n (fun x => L.any fun a => f a && (List.finRange n).all fun j => x j == a j) := by
  induction L with
  | nil => simpa using addable_const n false
  | cons a L ih =>
    simp only [List.any_cons]
    cases hfa : f a
    · simpa only [Bool.false_and, Bool.false_or] using ih
    · simpa only [Bool.true_and] using (addable_minterm n a (List.finRange n)).or ih

theorem addable_all (n : ℕ) (f : (Fin n → Bool) → Bool) : Addable n f := by
  have h := addable_dnf n f (Finset.univ : Finset (Fin n → Bool)).toList
  have e : (fun x : Fin n → Bool => (Finset.univ : Finset (Fin n → Bool)).toList.any fun a =>
      f a && (List.finRange n).all fun j => x j == a j) = f := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
      Bool.and_eq_true, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const]
    constructor
    · rintro ⟨a, hfa, hxa⟩
      have : x = a := funext hxa
      rw [this]; exact hfa
    · intro hfx
      exact ⟨x, hfx, fun _ => rfl⟩
  rw [e] at h
  exact h

/-- **Completeness of the circuit model.** Every Boolean function of `n` inputs
is computed by a circuit of some size. -/
theorem exists_computedBySize (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ s, ComputedBySize n s f := by
  obtain ⟨t, c, -, i, hi, hfi⟩ := addable_all n f 0 (fun i => i.elim0)
  refine ⟨t + 1, c.snoc (.and ⟨i, hi⟩ ⟨i, hi⟩), ?_⟩
  funext x
  rw [Circuit.eval_snoc]
  simp only [Gate.eval, hfi, Bool.and_self]

theorem exists_computedBySizeLE (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ s, ComputedBySizeLE n s f :=
  (exists_computedBySize n f).imp fun _ h => computedBySizeLE_iff.mpr h

/-- Non-vacuous form of Shannon's bound: some function has a well-defined
minimum circuit size, and that minimum exceeds `2 ^ n / (4 * n)`. -/
theorem exists_function_with_large_min_size (n : ℕ) (hn : 1 ≤ n) :
    ∃ (f : (Fin n → Bool) → Bool) (s : ℕ), 2 ^ n / (4 * n) < s ∧
      ComputedBySize n s f ∧ ∀ t, t < s → ¬ ComputedBySize n t f := by
  classical
  obtain ⟨f, hf⟩ := exists_function_requiring_size n hn
  have hex := exists_computedBySize n f
  refine ⟨f, Nat.find hex, hf _ (computedBySizeLE_iff.mpr (Nat.find_spec hex)),
    Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩

#print axioms xorCircuit_eval
#print axioms exists_computedBySize
#print axioms exists_computedBySizeLE
#print axioms exists_function_with_large_min_size

end PvsNpCertificates
