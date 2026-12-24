module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Bits
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
Khrapchenko's quadratic lower bound on De Morgan formula size.

This is prior art (V. M. Khrapchenko, 1971); nothing here is new. A De Morgan
formula on `n` variables is a binary tree whose internal nodes are AND or OR
and whose leaves are literals (a variable or its negation). Its size is the
number of leaves. This is the same model as the Python companion
`research/formula_size.py`, which checks the inequality below numerically for
at most three variables.

What is proved:

* `khrapchenko`: if a formula `φ` is false on every point of a finite set `A`
  and true on every point of a finite set `B`, and `edges A B` is the set of
  pairs `(a, b)` in `A × B` that differ in exactly one coordinate, then
  `(edges A B).card ^ 2 ≤ φ.size * A.card * B.card`.
* `parity_formula_size`: every De Morgan formula computing the parity of `n`
  variables has at least `n ^ 2` leaves.
* Sanity checks: `exists_formula` (every Boolean function of at least one
  variable is computed by some formula, so the parity bound is not vacuous),
  `parity_two_formula` (a formula of size 4 for parity of two variables, so
  the bound is attained at `n = 2`), and `formula_zero_isEmpty` (there is no
  formula on zero variables, because this model has no constant leaves).

What is not shown. The bound is not tight in general: the exhaustive search in
`research/formula_size.py` finds minimum size 10 for parity of three
variables, against the bound 9 here. The argument cannot give more than a
quadratic bound in the number of variables for any function. Formulas are a
weaker model than circuits (no reuse of subresults), so this gives no circuit
lower bound, and it says nothing about P versus NP.
-/

@[expose] public section

namespace PvsNpCertificates

/-- De Morgan formulas on `n` variables: binary AND and OR, with negation
only at the leaves. There are no constant leaves. -/
inductive Formula (n : ℕ) : Type
  /-- The literal `x i`. -/
  | var (i : Fin n) : Formula n
  /-- The literal `¬ x i`. -/
  | nvar (i : Fin n) : Formula n
  /-- Conjunction. -/
  | and (a b : Formula n) : Formula n
  /-- Disjunction. -/
  | or (a b : Formula n) : Formula n

/-- The value of a formula on an input. -/
def Formula.eval {n : ℕ} : Formula n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .nvar i, x => !x i
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x

/-- The size of a formula: its number of leaves. -/
def Formula.size {n : ℕ} : Formula n → ℕ
  | .var _ => 1
  | .nvar _ => 1
  | .and a b => a.size + b.size
  | .or a b => a.size + b.size

/-- The number of coordinates in which two inputs differ. -/
def diffCount {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ b i).card

/-- The pairs `(a, b)` with `a ∈ A` and `b ∈ B` that differ in exactly one
coordinate. -/
def edges {n : ℕ} (A B : Finset (Fin n → Bool)) :
    Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  (A ×ˢ B).filter fun p => diffCount p.1 p.2 = 1

/-- The number of coordinates of an input that are `true`. -/
def weight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- Parity: `true` exactly when an odd number of coordinates are `true`
(`Nat.bodd k` is `true` exactly when `k` is odd; see `parity_eq_true_iff`). -/
def parity {n : ℕ} (x : Fin n → Bool) : Bool :=
  (weight x).bodd

/-- The input `x` with coordinate `i` negated. -/
def flipAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

namespace Khrapchenko

/-- A Cauchy–Schwarz-type inequality over the natural numbers. -/
theorem sq_add_le {e₁ e₂ x₁ x₂ y₁ y₂ : ℕ}
    (h₁ : e₁ ^ 2 ≤ x₁ * y₁) (h₂ : e₂ ^ 2 ≤ x₂ * y₂) :
    (e₁ + e₂) ^ 2 ≤ (x₁ + x₂) * (y₁ + y₂) := by
  have h : 2 * e₁ * e₂ ≤ x₁ * y₂ + x₂ * y₁ := by
    rw [← Nat.pow_le_pow_iff_left (n := 2) (by norm_num)]
    have hm : e₁ ^ 2 * e₂ ^ 2 ≤ (x₁ * y₁) * (x₂ * y₂) := Nat.mul_le_mul h₁ h₂
    zify at hm ⊢
    nlinarith [sq_nonneg ((x₁ : ℤ) * y₂ - x₂ * y₁)]
  nlinarith

theorem bool_eq_of_ne : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide

theorem diffCount_comm {n : ℕ} (a b : Fin n → Bool) :
    diffCount a b = diffCount b a := by
  simp [diffCount, ne_comm]

/-- If two inputs differ in exactly one coordinate and differ at `i`, they
agree everywhere else. -/
theorem eq_of_diffCount_one {n : ℕ} {a b : Fin n → Bool} {i : Fin n}
    (hi : a i ≠ b i) (h : diffCount a b = 1) (j : Fin n) (hj : j ≠ i) :
    a j = b j := by
  unfold diffCount at h
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
  have hi' : i ∈ Finset.univ.filter (fun i => a i ≠ b i) := by simp [hi]
  by_contra hne
  have hj' : j ∈ Finset.univ.filter (fun i => a i ≠ b i) := by simp [hne]
  rw [hk, Finset.mem_singleton] at hi' hj'
  exact hj (hj'.trans hi'.symm)

theorem mem_edges {n : ℕ} {A B : Finset (Fin n → Bool)}
    {p : (Fin n → Bool) × (Fin n → Bool)} :
    p ∈ edges A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ diffCount p.1 p.2 = 1 := by
  simp [edges, and_assoc]

/-- If every point of `A` differs from every point of `B` at coordinate `i`,
then each point of `A` has at most one neighbour in `B`. -/
theorem edges_card_le_left {n : ℕ} {A B : Finset (Fin n → Bool)} (i : Fin n)
    (h : ∀ a ∈ A, ∀ b ∈ B, a i ≠ b i) : (edges A B).card ≤ A.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_edges.mp hp).1
  · intro p hp q hq hpq
    have hp' := mem_edges.mp hp
    have hq' := mem_edges.mp hq
    have hpq' : p.1 = q.1 := hpq
    refine Prod.ext hpq ?_
    funext j
    by_cases hj : j = i
    · subst hj
      refine bool_eq_of_ne (p.1 j) _ _ (h _ hp'.1 _ hp'.2.1) ?_
      rw [hpq']
      exact h _ hq'.1 _ hq'.2.1
    · rw [← eq_of_diffCount_one (h _ hp'.1 _ hp'.2.1) hp'.2.2 j hj,
        ← eq_of_diffCount_one (h _ hq'.1 _ hq'.2.1) hq'.2.2 j hj, hpq']

/-- If every point of `A` differs from every point of `B` at coordinate `i`,
then each point of `B` has at most one neighbour in `A`. -/
theorem edges_card_le_right {n : ℕ} {A B : Finset (Fin n → Bool)} (i : Fin n)
    (h : ∀ a ∈ A, ∀ b ∈ B, a i ≠ b i) : (edges A B).card ≤ B.card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    exact (mem_edges.mp hp).2.1
  · intro p hp q hq hpq
    have hp' := mem_edges.mp hp
    have hq' := mem_edges.mp hq
    have hpq' : p.2 = q.2 := hpq
    refine Prod.ext ?_ hpq
    funext j
    by_cases hj : j = i
    · subst hj
      refine bool_eq_of_ne (p.2 j) _ _ (h _ hp'.1 _ hp'.2.1).symm ?_
      rw [hpq']
      exact (h _ hq'.1 _ hq'.2.1).symm
    · rw [eq_of_diffCount_one (h _ hp'.1 _ hp'.2.1) hp'.2.2 j hj,
        eq_of_diffCount_one (h _ hq'.1 _ hq'.2.1) hq'.2.2 j hj, hpq']

/-- The leaf case of Khrapchenko's theorem. -/
theorem edges_card_sq_le {n : ℕ} {A B : Finset (Fin n → Bool)} (i : Fin n)
    (h : ∀ a ∈ A, ∀ b ∈ B, a i ≠ b i) :
    (edges A B).card ^ 2 ≤ A.card * B.card := by
  rw [sq]
  exact Nat.mul_le_mul (edges_card_le_left i h) (edges_card_le_right i h)

/-- Splitting the false side: the edge count is subadditive. -/
theorem edges_card_le_split_left {n : ℕ} (A B : Finset (Fin n → Bool))
    (p : (Fin n → Bool) → Prop) [DecidablePred p] :
    (edges A B).card ≤
      (edges (A.filter p) B).card + (edges (A.filter fun a => ¬ p a) B).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro q hq
  have hq' := mem_edges.mp hq
  rw [Finset.mem_union, mem_edges, mem_edges, Finset.mem_filter, Finset.mem_filter]
  by_cases hp : p q.1
  · exact Or.inl ⟨⟨hq'.1, hp⟩, hq'.2⟩
  · exact Or.inr ⟨⟨hq'.1, hp⟩, hq'.2⟩

/-- Splitting the true side: the edge count is subadditive. -/
theorem edges_card_le_split_right {n : ℕ} (A B : Finset (Fin n → Bool))
    (p : (Fin n → Bool) → Prop) [DecidablePred p] :
    (edges A B).card ≤
      (edges A (B.filter p)).card + (edges A (B.filter fun b => ¬ p b)).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro q hq
  have hq' := mem_edges.mp hq
  rw [Finset.mem_union, mem_edges, mem_edges, Finset.mem_filter, Finset.mem_filter]
  by_cases hp : p q.2
  · exact Or.inl ⟨hq'.1, ⟨hq'.2.1, hp⟩, hq'.2.2⟩
  · exact Or.inr ⟨hq'.1, ⟨hq'.2.1, hp⟩, hq'.2.2⟩

theorem weight_update_true {n : ℕ} (x : Fin n → Bool) (i : Fin n)
    (hx : x i = false) : weight (Function.update x i true) = weight x + 1 := by
  unfold weight
  have hset : (Finset.univ.filter fun j => Function.update x i true j = true) =
      insert i (Finset.univ.filter fun j => x j = true) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hx]

theorem parity_flipAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    parity (flipAt x i) = !parity x := by
  unfold parity flipAt
  cases hx : x i
  · rw [Bool.not_false, weight_update_true x i hx, Nat.bodd_succ]
  · have hy : Function.update x i (!true) i = false := by simp
    have hback : Function.update (Function.update x i (!true)) i true = x := by
      rw [Function.update_idem, ← hx, Function.update_eq_self]
    have hw := weight_update_true (Function.update x i (!true)) i hy
    rw [hback] at hw
    rw [hw, Nat.bodd_succ, Bool.not_not]

theorem diffCount_flipAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    diffCount x (flipAt x i) = 1 := by
  unfold diffCount flipAt
  have hset : (Finset.univ.filter fun j => x j ≠ Function.update x i (!x i) j) = {i} := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [hset, Finset.card_singleton]

theorem flipAt_injective {n : ℕ} (x : Fin n → Bool) :
    Function.Injective (flipAt x) := by
  intro i j hij
  by_contra hne
  have h := congrFun hij i
  unfold flipAt at h
  rw [Function.update_self, Function.update_of_ne hne] at h
  cases hx : x i <;> simp [hx] at h

/-- A conjunction of a list of formulas (given at least one variable). -/
theorem exists_all {n : ℕ} (i₀ : Fin n) (l : List (Formula n)) :
    ∃ φ : Formula n, ∀ x, φ.eval x = l.all fun ψ => ψ.eval x := by
  induction l with
  | nil => exact ⟨.or (.var i₀) (.nvar i₀), fun x => by simp [Formula.eval]⟩
  | cons a l ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨.and a φ, fun x => by simp [Formula.eval, hφ]⟩

/-- A disjunction of a list of formulas (given at least one variable). -/
theorem exists_any {n : ℕ} (i₀ : Fin n) (l : List (Formula n)) :
    ∃ φ : Formula n, ∀ x, φ.eval x = l.any fun ψ => ψ.eval x := by
  induction l with
  | nil => exact ⟨.and (.var i₀) (.nvar i₀), fun x => by simp [Formula.eval]⟩
  | cons a l ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨.or a φ, fun x => by simp [Formula.eval, hφ]⟩

/-- A formula that is true exactly at the point `a`. -/
theorem exists_minterm {n : ℕ} (i₀ : Fin n) (a : Fin n → Bool) :
    ∃ φ : Formula n, ∀ x, φ.eval x = true ↔ x = a := by
  obtain ⟨φ, hφ⟩ := exists_all i₀
    ((List.finRange n).map fun i => if a i then Formula.var i else Formula.nvar i)
  refine ⟨φ, fun x => ?_⟩
  rw [hφ, List.all_eq_true, funext_iff]
  constructor
  · intro h i
    have hi := h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    cases ha : a i <;> simp [ha, Formula.eval] at hi <;> simp [hi]
  · intro h ψ hψ
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hψ
    cases ha : a i <;> simp [Formula.eval, h i, ha]

end Khrapchenko

open Khrapchenko

/-- **Khrapchenko's theorem** (1971). If a De Morgan formula `φ` is false on
`A` and true on `B`, then the square of the number of pairs in `A × B` at
Hamming distance one is at most `φ.size * A.card * B.card`. -/
theorem khrapchenko {n : ℕ} (φ : Formula n) (A B : Finset (Fin n → Bool))
    (hA : ∀ a ∈ A, φ.eval a = false) (hB : ∀ b ∈ B, φ.eval b = true) :
    (edges A B).card ^ 2 ≤ φ.size * A.card * B.card := by
  induction φ generalizing A B with
  | var i =>
    simp only [Formula.size, one_mul]
    refine edges_card_sq_le i fun a ha b hb => ?_
    have h1 : a i = false := hA a ha
    have h2 : b i = true := hB b hb
    simp [h1, h2]
  | nvar i =>
    simp only [Formula.size, one_mul]
    refine edges_card_sq_le i fun a ha b hb => ?_
    have h1 : (!a i) = false := hA a ha
    have h2 : (!b i) = true := hB b hb
    simp only [Bool.not_eq_false', Bool.not_eq_true'] at h1 h2
    simp [h1, h2]
  | and φ₁ φ₂ ih₁ ih₂ =>
    have hB' : ∀ b ∈ B, φ₁.eval b = true ∧ φ₂.eval b = true := fun b hb => by
      simpa [Formula.eval] using hB b hb
    have h₁ := ih₁ (A.filter fun a => φ₁.eval a = false) B
      (fun a ha => (Finset.mem_filter.mp ha).2) (fun b hb => (hB' b hb).1)
    have h₂ := ih₂ (A.filter fun a => ¬ φ₁.eval a = false) B
      (fun a ha => by
        have ha' := Finset.mem_filter.mp ha
        have := hA a ha'.1
        simp only [Formula.eval, Bool.and_eq_false_iff] at this
        exact this.resolve_left ha'.2)
      (fun b hb => (hB' b hb).2)
    have hsplit := edges_card_le_split_left A B fun a => φ₁.eval a = false
    have hcard := Finset.card_filter_add_card_filter_not (s := A)
      (fun a => φ₁.eval a = false)
    rw [mul_assoc] at h₁ h₂
    have key := sq_add_le h₁ h₂
    rw [← add_mul, hcard] at key
    calc (edges A B).card ^ 2 ≤ _ := Nat.pow_le_pow_left hsplit 2
      _ ≤ _ := key
      _ = _ := by simp only [Formula.size, mul_assoc]
  | or φ₁ φ₂ ih₁ ih₂ =>
    have hA' : ∀ a ∈ A, φ₁.eval a = false ∧ φ₂.eval a = false := fun a ha => by
      simpa [Formula.eval] using hA a ha
    have h₁ := ih₁ A (B.filter fun b => φ₁.eval b = true)
      (fun a ha => (hA' a ha).1) (fun b hb => (Finset.mem_filter.mp hb).2)
    have h₂ := ih₂ A (B.filter fun b => ¬ φ₁.eval b = true)
      (fun a ha => (hA' a ha).2)
      (fun b hb => by
        have hb' := Finset.mem_filter.mp hb
        have := hB b hb'.1
        simp only [Formula.eval, Bool.or_eq_true] at this
        exact this.resolve_left hb'.2)
    have hsplit := edges_card_le_split_right A B fun b => φ₁.eval b = true
    have hcard := Finset.card_filter_add_card_filter_not (s := B)
      (fun b => φ₁.eval b = true)
    rw [mul_assoc] at h₁ h₂
    have key := sq_add_le h₁ h₂
    rw [← mul_add, hcard] at key
    calc (edges A B).card ^ 2 ≤ _ := Nat.pow_le_pow_left hsplit 2
      _ ≤ _ := key
      _ = _ := by simp only [Formula.size, mul_assoc]

/-- `parity x` is `true` exactly when an odd number of coordinates are
`true`. -/
theorem parity_eq_true_iff {n : ℕ} (x : Fin n → Bool) :
    parity x = true ↔ Odd (weight x) := by
  unfold parity
  rw [Nat.odd_iff, Nat.mod_two_of_bodd]
  cases (weight x).bodd <;> simp

/-- **Khrapchenko's bound for parity.** Every De Morgan formula computing the
parity of `n` variables has at least `n ^ 2` leaves. -/
theorem parity_formula_size (n : ℕ) (φ : Formula n)
    (h : ∀ x, φ.eval x = parity x) : n ^ 2 ≤ φ.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let A : Finset (Fin n → Bool) := Finset.univ.filter fun x => parity x = false
  let B : Finset (Fin n → Bool) := Finset.univ.filter fun x => parity x = true
  have hmain := khrapchenko φ A B
    (fun a ha => by rw [h]; exact (Finset.mem_filter.mp ha).2)
    (fun b hb => by rw [h]; exact (Finset.mem_filter.mp hb).2)
  have hEA : A.card * n ≤ (edges A B).card := by
    have hc : (A ×ˢ (Finset.univ : Finset (Fin n))).card = A.card * n := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hc]
    apply Finset.card_le_card_of_injOn fun p => (p.1, flipAt p.1 p.2)
    · intro p hp
      have hp1 := (Finset.mem_product.mp hp).1
      refine mem_edges.mpr ⟨hp1, ?_, diffCount_flipAt _ _⟩
      have hpar : parity p.1 = false := (Finset.mem_filter.mp hp1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [parity_flipAt, hpar, Bool.not_false]
    · intro p _ q _ hpq
      have hpq' : (p.1, flipAt p.1 p.2) = (q.1, flipAt q.1 q.2) := hpq
      have h1 : p.1 = q.1 := (Prod.mk.inj hpq').1
      have h2 : flipAt p.1 p.2 = flipAt q.1 q.2 := (Prod.mk.inj hpq').2
      rw [← h1] at h2
      exact Prod.ext h1 (flipAt_injective _ h2)
  have hEB : B.card * n ≤ (edges A B).card := by
    have hc : (B ×ˢ (Finset.univ : Finset (Fin n))).card = B.card * n := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hc]
    apply Finset.card_le_card_of_injOn fun p => (flipAt p.1 p.2, p.1)
    · intro p hp
      have hp1 := (Finset.mem_product.mp hp).1
      have hpar : parity p.1 = true := (Finset.mem_filter.mp hp1).2
      refine mem_edges.mpr ⟨?_, hp1, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [parity_flipAt, hpar, Bool.not_true]
      · rw [diffCount_comm]
        exact diffCount_flipAt _ _
    · intro p _ q _ hpq
      have hpq' : (flipAt p.1 p.2, p.1) = (flipAt q.1 q.2, q.1) := hpq
      have h1 : p.1 = q.1 := (Prod.mk.inj hpq').2
      have h2 : flipAt p.1 p.2 = flipAt q.1 q.2 := (Prod.mk.inj hpq').1
      rw [← h1] at h2
      exact Prod.ext h1 (flipAt_injective _ h2)
  have hzero : parity (fun _ : Fin n => false) = false := by
    simp [parity, weight]
  have hApos : 0 < A.card :=
    Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
  have hBpos : 0 < B.card :=
    Finset.card_pos.mpr ⟨flipAt (fun _ => false) ⟨0, hn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [parity_flipAt, hzero, Bool.not_false]⟩⟩
  have hprod : (A.card * n) * (B.card * n) ≤ (edges A B).card ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hEA hEB
  have hfinal : n ^ 2 * (A.card * B.card) ≤ φ.size * (A.card * B.card) := by
    calc n ^ 2 * (A.card * B.card) = (A.card * n) * (B.card * n) := by ring
      _ ≤ _ := hprod
      _ ≤ _ := hmain
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hfinal (Nat.mul_pos hApos hBpos)

/-- Every Boolean function of at least one variable is computed by some De
Morgan formula (a disjunction of minterms). In particular the hypothesis of
`parity_formula_size` is satisfiable for every `n ≥ 1`. -/
theorem exists_formula {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool) :
    ∃ φ : Formula n, ∀ x, φ.eval x = f x := by
  have i₀ : Fin n := ⟨0, hn⟩
  choose m hm using fun a : Fin n → Bool => exists_minterm i₀ a
  obtain ⟨φ, hφ⟩ := exists_any i₀
    ((Finset.univ.filter fun a => f a = true).toList.map m)
  refine ⟨φ, fun x => ?_⟩
  rw [Bool.eq_iff_iff, hφ, List.any_eq_true]
  constructor
  · rintro ⟨ψ, hψ, hx⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hψ
    rw [Finset.mem_toList, Finset.mem_filter] at ha
    rw [(hm a x).mp hx]
    exact ha.2
  · intro hx
    exact ⟨m x, List.mem_map.mpr ⟨x, by simp [hx], rfl⟩, (hm x x).mpr rfl⟩

/-- There is no formula on zero variables: the model has no constant
leaves. So `parity_formula_size 0` holds vacuously. -/
theorem formula_zero_isEmpty : IsEmpty (Formula 0) := by
  refine ⟨fun φ => ?_⟩
  induction φ with
  | var i => exact i.elim0
  | nvar i => exact i.elim0
  | and _ _ ih _ => exact ih
  | or _ _ ih _ => exact ih

/-- The bound `n ^ 2` is attained at `n = 2`: `(x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)` has
four leaves and computes parity. -/
theorem parity_two_formula :
    ∃ φ : Formula 2, φ.size = 4 ∧ ∀ x, φ.eval x = parity x := by
  refine ⟨.or (.and (.var 0) (.nvar 1)) (.and (.nvar 0) (.var 1)), rfl, ?_⟩
  decide

#print axioms khrapchenko
#print axioms parity_formula_size
#print axioms parity_eq_true_iff
#print axioms exists_formula
#print axioms formula_zero_isEmpty
#print axioms parity_two_formula

end PvsNpCertificates
