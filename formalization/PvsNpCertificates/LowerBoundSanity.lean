module

public import PvsNpCertificates.Khrapchenko
public import PvsNpCertificates.PPolySanity
public import PvsNpCertificates.PPoly
import Mathlib.Tactic

/-!
Sanity checks for `Khrapchenko.lean` and `PPolySanity.lean`, from the
independent audit of 2026-12-24.

* The Python search's witness for three-variable parity is a formula with 10
  leaves (`parity_three_formula`); with the lower bound this gives 9 ≤ L ≤ 10
  in Lean. Excluding 9 still rests on the Python search.
* `edges_card_sq_le_sq_mul`: Khrapchenko's quantity is at most `n ^ 2`, so the
  method cannot give more than a quadratic bound.
* `FormulaC`: allowing constant leaves at no cost does not change the parity
  bound (`parity_formulaC_size`).
* `inP_ssubset_inPPoly`: P is a proper subclass of P/poly.
-/

@[expose] public section

namespace PvsNpCertificates

open Khrapchenko

/-! ### A. The Python witness for three-variable parity -/

/-- The witness printed in `research/formula_size_result.txt`:
`(x0 ∧ ((x1 ∧ x2) ∨ (¬x1 ∧ ¬x2))) ∨ (¬x0 ∧ ((x1 ∨ x2) ∧ (¬x1 ∨ ¬x2)))`. -/
def parityThreeWitness : Formula 3 :=
  .or (.and (.var 0) (.or (.and (.var 1) (.var 2)) (.and (.nvar 1) (.nvar 2))))
      (.and (.nvar 0) (.and (.or (.var 1) (.var 2)) (.or (.nvar 1) (.nvar 2))))

/-- Parity of three variables has a formula with 10 leaves, and every formula
for it has at least 9. Whether 9 is possible is not decided here. -/
theorem parity_three_formula :
    (∃ φ : Formula 3, φ.size = 10 ∧ ∀ x, φ.eval x = parity x) ∧
    ∀ φ : Formula 3, (∀ x, φ.eval x = parity x) → 9 ≤ φ.size :=
  ⟨⟨parityThreeWitness, rfl, by decide⟩, fun φ h => parity_formula_size 3 φ h⟩

/-- The bound is attained at `n = 1` too. -/
theorem parity_one_formula :
    ∃ φ : Formula 1, φ.size = 1 ∧ ∀ x, φ.eval x = parity x :=
  ⟨.var 0, rfl, by decide⟩

theorem Formula.size_pos {n : ℕ} (φ : Formula n) : 0 < φ.size := by
  induction φ with
  | var i => exact Nat.one_pos
  | nvar i => exact Nat.one_pos
  | and a b iha ihb => exact Nat.add_pos_left iha _
  | or a b iha ihb => exact Nat.add_pos_left iha _

/-! ### B. The method gives at most `n ^ 2` -/

theorem eq_flipAt_of_diffCount_one {n : ℕ} {a b : Fin n → Bool}
    (h : diffCount a b = 1) : ∃ i, b = flipAt a i := by
  have h' := h
  unfold diffCount at h'
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h'
  have hne : a i ≠ b i := by
    have : i ∈ Finset.univ.filter (fun i => a i ≠ b i) := by rw [hi]; simp
    simpa using this
  refine ⟨i, ?_⟩
  funext j
  by_cases hj : j = i
  · subst hj
    unfold flipAt
    rw [Function.update_self]
    revert hne
    cases a j <;> cases b j <;> simp
  · unfold flipAt
    rw [Function.update_of_ne hj]
    exact (eq_of_diffCount_one hne h j hj).symm

theorem edges_card_le_mul_left {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (edges A B).card ≤ A.card * n := by
  have hc : (A ×ˢ (Finset.univ : Finset (Fin n))).card = A.card * n := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (f := fun p : (Fin n → Bool) × Fin n => (p.1, flipAt p.1 p.2)))
  intro p hp
  obtain ⟨h1, _, h3⟩ := mem_edges.mp hp
  obtain ⟨i, hi⟩ := eq_flipAt_of_diffCount_one h3
  refine Finset.mem_image.mpr ⟨(p.1, i), Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩, ?_⟩
  exact Prod.ext rfl hi.symm

theorem edges_card_le_mul_right {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (edges A B).card ≤ B.card * n := by
  have hc : (B ×ˢ (Finset.univ : Finset (Fin n))).card = B.card * n := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (f := fun p : (Fin n → Bool) × Fin n => (flipAt p.1 p.2, p.1)))
  intro p hp
  obtain ⟨_, h2, h3⟩ := mem_edges.mp hp
  rw [diffCount_comm] at h3
  obtain ⟨i, hi⟩ := eq_flipAt_of_diffCount_one h3
  refine Finset.mem_image.mpr ⟨(p.2, i), Finset.mem_product.mpr ⟨h2, Finset.mem_univ _⟩, ?_⟩
  exact Prod.ext hi.symm rfl

/-- **The limit of Khrapchenko's measure.** For any sets `A`, `B` of inputs on
`n` variables, `|E(A,B)|² ≤ n² · |A| · |B|`. So the lower bound that
`khrapchenko` yields for a formula, `|E|² / (|A| · |B|)`, never exceeds `n²`,
whatever function and whatever sets are chosen. -/
theorem edges_card_sq_le_sq_mul {n : ℕ} (A B : Finset (Fin n → Bool)) :
    (edges A B).card ^ 2 ≤ n ^ 2 * A.card * B.card := by
  calc (edges A B).card ^ 2 = (edges A B).card * (edges A B).card := sq _
    _ ≤ (A.card * n) * (B.card * n) :=
        Nat.mul_le_mul (edges_card_le_mul_left A B) (edges_card_le_mul_right A B)
    _ = n ^ 2 * A.card * B.card := by ring

/-! ### C. Constant leaves do not help -/

/-- De Morgan formulas with constant leaves allowed. -/
inductive FormulaC (n : ℕ) : Type
  | const (b : Bool) : FormulaC n
  | var (i : Fin n) : FormulaC n
  | nvar (i : Fin n) : FormulaC n
  | and (a b : FormulaC n) : FormulaC n
  | or (a b : FormulaC n) : FormulaC n

def FormulaC.eval {n : ℕ} : FormulaC n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .nvar i, x => !x i
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x

/-- Number of literal leaves; constant leaves are free (the measure most
favourable to an upper bound, hence the strongest lower-bound statement). -/
def FormulaC.size {n : ℕ} : FormulaC n → ℕ
  | .const _ => 0
  | .var _ => 1
  | .nvar _ => 1
  | .and a b => a.size + b.size
  | .or a b => a.size + b.size

/-- Constants can be simplified away: a formula with constants either computes
a constant function or is equivalent to a constant-free formula with no more
literal leaves. -/
theorem FormulaC.simplify {n : ℕ} (φ : FormulaC n) :
    (∃ b, ∀ x, φ.eval x = b) ∨
    ∃ ψ : Formula n, ψ.size ≤ φ.size ∧ ∀ x, ψ.eval x = φ.eval x := by
  induction φ with
  | const b => exact Or.inl ⟨b, fun _ => rfl⟩
  | var i => exact Or.inr ⟨.var i, le_rfl, fun _ => rfl⟩
  | nvar i => exact Or.inr ⟨.nvar i, le_rfl, fun _ => rfl⟩
  | and a b iha ihb =>
    rcases iha with ⟨ba, ha⟩ | ⟨ψa, hsa, ha⟩
    · cases ba
      · exact Or.inl ⟨false, fun x => by simp [FormulaC.eval, ha x]⟩
      · rcases ihb with ⟨bb, hb⟩ | ⟨ψb, hsb, hb⟩
        · exact Or.inl ⟨bb, fun x => by simp [FormulaC.eval, ha x, hb x]⟩
        · exact Or.inr ⟨ψb, by simp only [FormulaC.size]; omega,
            fun x => by simp [FormulaC.eval, ha x, hb x]⟩
    · rcases ihb with ⟨bb, hb⟩ | ⟨ψb, hsb, hb⟩
      · cases bb
        · exact Or.inl ⟨false, fun x => by simp [FormulaC.eval, hb x]⟩
        · exact Or.inr ⟨ψa, by simp only [FormulaC.size]; omega,
            fun x => by simp [FormulaC.eval, ha x, hb x]⟩
      · exact Or.inr ⟨.and ψa ψb, by simp only [FormulaC.size, Formula.size]; omega,
          fun x => by simp [FormulaC.eval, Formula.eval, ha x, hb x]⟩
  | or a b iha ihb =>
    rcases iha with ⟨ba, ha⟩ | ⟨ψa, hsa, ha⟩
    · cases ba
      · rcases ihb with ⟨bb, hb⟩ | ⟨ψb, hsb, hb⟩
        · exact Or.inl ⟨bb, fun x => by simp [FormulaC.eval, ha x, hb x]⟩
        · exact Or.inr ⟨ψb, by simp only [FormulaC.size]; omega,
            fun x => by simp [FormulaC.eval, ha x, hb x]⟩
      · exact Or.inl ⟨true, fun x => by simp [FormulaC.eval, ha x]⟩
    · rcases ihb with ⟨bb, hb⟩ | ⟨ψb, hsb, hb⟩
      · cases bb
        · exact Or.inr ⟨ψa, by simp only [FormulaC.size]; omega,
            fun x => by simp [FormulaC.eval, ha x, hb x]⟩
        · exact Or.inl ⟨true, fun x => by simp [FormulaC.eval, hb x]⟩
      · exact Or.inr ⟨.or ψa ψb, by simp only [FormulaC.size, Formula.size]; omega,
          fun x => by simp [FormulaC.eval, Formula.eval, ha x, hb x]⟩

/-- Khrapchenko's bound for parity, for formulas that may use constants, for
every `n` including `0`. -/
theorem parity_formulaC_size (n : ℕ) (φ : FormulaC n)
    (h : ∀ x, φ.eval x = parity x) : n ^ 2 ≤ φ.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases φ.simplify with ⟨b, hb⟩ | ⟨ψ, hs, hψ⟩
  · exfalso
    have h0 := (h (fun _ => false)).symm.trans (hb _)
    have h1 := (h (flipAt (fun _ => false) ⟨0, hn⟩)).symm.trans (hb _)
    rw [parity_flipAt, h0] at h1
    cases b <;> simp at h1
  · exact le_trans (parity_formula_size n ψ fun x => (hψ x).trans (h x)) hs

/-- With constants every function has a formula, including at `n = 0`. -/
theorem exists_formulaC {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ φ : FormulaC n, ∀ x, φ.eval x = f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨.const (f Fin.elim0), fun x => ?_⟩
    have : x = Fin.elim0 := Subsingleton.elim _ _
    rw [this]; rfl
  · obtain ⟨ψ, hψ⟩ := exists_formula hn f
    have emb : ∀ χ : Formula n, ∃ φ : FormulaC n, ∀ x, φ.eval x = χ.eval x := by
      intro χ
      induction χ with
      | var i => exact ⟨.var i, fun _ => rfl⟩
      | nvar i => exact ⟨.nvar i, fun _ => rfl⟩
      | and a b iha ihb =>
        obtain ⟨a', ha⟩ := iha; obtain ⟨b', hb⟩ := ihb
        exact ⟨.and a' b', fun x => by simp [FormulaC.eval, Formula.eval, ha x, hb x]⟩
      | or a b iha ihb =>
        obtain ⟨a', ha⟩ := iha; obtain ⟨b', hb⟩ := ihb
        exact ⟨.or a' b', fun x => by simp [FormulaC.eval, Formula.eval, ha x, hb x]⟩
    obtain ⟨φ, hφ⟩ := emb ψ
    exact ⟨φ, fun x => (hφ x).trans (hψ x)⟩

/-! ### D. P/poly: strict inclusion stated in one theorem -/

/-- Every language determined by input length is some `lenLang S`. -/
theorem eq_lenLang_of_length_determined (L : Language Bool)
    (h : ∀ v w : List Bool, v.length = w.length → (v ∈ L ↔ w ∈ L)) :
    ∃ S : Set ℕ, L = lenLang S := by
  refine ⟨{n | List.replicate n false ∈ L}, ?_⟩
  ext w
  exact h w (List.replicate w.length false) (by simp)

/-- P is strictly contained in P/poly, as one statement. -/
theorem inP_ssubset_inPPoly :
    {L : Language Bool | InP L} ⊂ {L : Language Bool | InPPoly L} := by
  refine ⟨fun L hL => inPPoly_of_inP hL, fun hsub => ?_⟩
  obtain ⟨L, hL, hnot⟩ := exists_inPPoly_not_inP
  exact hnot (hsub hL)

#print axioms parity_three_formula
#print axioms parity_one_formula
#print axioms Formula.size_pos
#print axioms edges_card_sq_le_sq_mul
#print axioms FormulaC.simplify
#print axioms parity_formulaC_size
#print axioms exists_formulaC
#print axioms eq_lenLang_of_length_determined
#print axioms inP_ssubset_inPPoly

end PvsNpCertificates
