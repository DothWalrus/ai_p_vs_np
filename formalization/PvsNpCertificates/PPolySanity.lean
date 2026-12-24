module

public import PvsNpCertificates.PPoly
public import PvsNpCertificates.NotAllInP
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic

/-!
Sanity checks on `InPPoly` (from the independent audit of 2026-12-24).

* `ofFn_surjective_length`, `inPPoly_iff_lists`: `InPPoly` quantifies over
  exactly the bitstrings of each length.
* `exists_not_inPPoly`: some language has no polynomial-size circuits, so
  `InPPoly` is not the class of all languages. Nonconstructive (Shannon's
  counting bound, one hard function per length, glued by choice).
* `inPPoly_lenLang`: every language determined by the input length alone is in
  `InPPoly`; hence `not_countable_inPPoly` and `exists_inPPoly_not_inP`:
  the inclusion P ⊆ P/poly is strict.

Nothing here is a lower bound for a language in NP.
-/

@[expose] public section

namespace PvsNpCertificates

/-! ### `List.ofFn` enumerates the strings of length `n` exactly once -/

theorem ofFn_surjective_length (n : ℕ) (w : List Bool) :
    w.length = n ↔ ∃ x : Fin n → Bool, List.ofFn x = w := by
  constructor
  · rintro rfl
    exact ⟨w.get, List.ofFn_get w⟩
  · rintro ⟨x, rfl⟩
    exact List.length_ofFn

theorem ofFn_injective_bits (n : ℕ) :
    Function.Injective (List.ofFn : (Fin n → Bool) → List Bool) :=
  List.ofFn_injective

/-- `InPPoly` stated over lists: the circuit for length `n` decides membership
of every bitstring of length `n`. -/
theorem inPPoly_iff_lists {L : Language Bool} :
    InPPoly L ↔ ∃ q : Polynomial ℕ, ∀ n : ℕ, ∃ s ≤ q.eval n, ∃ c : Circuit n s,
      ∀ w : List Bool, ∀ h : w.length = n,
        (c.eval (fun i => w.get (i.cast h.symm)) = true ↔ w ∈ L) := by
  constructor
  · rintro ⟨q, h⟩
    refine ⟨q, fun n => ?_⟩
    obtain ⟨s, hs, c, hc⟩ := h n
    refine ⟨s, hs, c, ?_⟩
    rintro w rfl
    have := hc w.get
    rwa [List.ofFn_get] at this
  · rintro ⟨q, h⟩
    refine ⟨q, fun n => ?_⟩
    obtain ⟨s, hs, c, hc⟩ := h n
    refine ⟨s, hs, c, fun x => ?_⟩
    have := hc (List.ofFn x) List.length_ofFn
    rw [← this]
    have e : (fun i : Fin n => (List.ofFn x).get (i.cast (List.length_ofFn (f := x)).symm)) = x := by
      funext i
      simp
    rw [e]

/-! ### Some language is outside `InPPoly` -/

/-- A polynomial with natural coefficients is bounded by `p(1) * n ^ deg p`
for `n ≥ 1`. -/
theorem eval_le_mul_pow (p : Polynomial ℕ) {n : ℕ} (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- Every polynomial is eventually beaten by Shannon's bound: for some
`n ≥ 1`, `4 * n * q(n) ≤ 2 ^ n`. -/
theorem exists_poly_le_shannon (q : Polynomial ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ 4 * n * q.eval n ≤ 2 ^ n := by
  set C := q.eval 1 with hC
  set d := q.natDegree with hd
  set m := 2 * d + C + 4 with hm
  refine ⟨2 ^ (2 * m), Nat.one_le_two_pow, ?_⟩
  have h1 := eval_le_mul_pow q (n := 2 ^ (2 * m)) Nat.one_le_two_pow
  have hC2 : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  have hm2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hexp : 2 + 2 * m + C + 2 * m * d ≤ 2 ^ (2 * m) := by
    have : (m + 1) * (m + 1) ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hm2 hm2
    rw [two_mul, pow_add]
    nlinarith
  calc 4 * 2 ^ (2 * m) * q.eval (2 ^ (2 * m))
      ≤ 4 * 2 ^ (2 * m) * (C * (2 ^ (2 * m)) ^ d) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ 2 * 2 ^ (2 * m) * (2 ^ C * 2 ^ (2 * m * d)) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC2)
    _ = 2 ^ (2 + 2 * m + C + 2 * m * d) := by ring
    _ ≤ 2 ^ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) hexp

/-- The language whose length-`n` slice is `f n`. -/
def sliceLang (f : ∀ n : ℕ, (Fin n → Bool) → Bool) : Language Bool :=
  {w | ∃ (n : ℕ) (x : Fin n → Bool), w = List.ofFn x ∧ f n x = true}

theorem ofFn_mem_sliceLang (f : ∀ n : ℕ, (Fin n → Bool) → Bool) {n : ℕ} (x : Fin n → Bool) :
    List.ofFn x ∈ sliceLang f ↔ f n x = true := by
  constructor
  · rintro ⟨m, y, hxy, hy⟩
    obtain rfl : n = m := by simpa using congrArg List.length hxy
    rwa [List.ofFn_injective hxy]
  · intro h
    exact ⟨n, x, rfl, h⟩

/-- **P/poly is not everything.** Some language has no polynomial-size
circuits. The language is not explicit: its slices are Shannon's hard
functions, chosen nonconstructively. -/
theorem exists_not_inPPoly : ∃ L : Language Bool, ¬ InPPoly L := by
  classical
  have hex : ∀ n : ℕ, ∃ f : (Fin n → Bool) → Bool,
      1 ≤ n → ∀ s, ComputedBySizeLE n s f → 2 ^ n / (4 * n) < s := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨f, hf⟩ := exists_function_requiring_size n hn
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => false, fun h => absurd h hn⟩
  choose f hf using hex
  refine ⟨sliceLang f, ?_⟩
  rintro ⟨q, h⟩
  obtain ⟨n, hn, hq⟩ := exists_poly_le_shannon q
  obtain ⟨s, hs, c, hc⟩ := h n
  have hcf : c.eval = f n := by
    funext x
    have := (hc x).trans (ofFn_mem_sliceLang f x)
    cases h1 : c.eval x <;> cases h2 : f n x <;> simp_all
  have hlt := hf n hn s ⟨s, le_rfl, c, hcf⟩
  have hle : q.eval n ≤ 2 ^ n / (4 * n) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hq)
  omega

/-! ### P/poly is strictly larger than P -/

/-- The language of all strings whose length lies in `S`. -/
def lenLang (S : Set ℕ) : Language Bool := {w | w.length ∈ S}

/-- Every language determined by the input length has constant-size circuits,
whatever `S` is (decidable or not). -/
theorem inPPoly_lenLang (S : Set ℕ) : InPPoly (lenLang S) := by
  classical
  refine ⟨Polynomial.C 1, fun n => ?_⟩
  obtain ⟨c, hc⟩ := computedBySize_const n (decide (n ∈ S))
  refine ⟨1, by simp, c, fun x => ?_⟩
  rw [hc]
  change decide (n ∈ S) = true ↔ (List.ofFn x).length ∈ S
  rw [List.length_ofFn, decide_eq_true_eq]

theorem lenLang_injective : Function.Injective lenLang := by
  intro S T h
  ext n
  have h' : List.replicate n false ∈ lenLang S ↔ List.replicate n false ∈ lenLang T := by rw [h]
  change (List.replicate n false).length ∈ S ↔ (List.replicate n false).length ∈ T at h'
  simpa using h'

/-- Uncountably many languages have polynomial-size circuits. -/
theorem not_countable_inPPoly : ¬ Set.Countable {L : Language Bool | InPPoly L} := by
  intro hcount
  have h1 : (lenLang ⁻¹' {L : Language Bool | InPPoly L}).Countable :=
    hcount.preimage_of_injOn lenLang_injective.injOn
  have h2 : lenLang ⁻¹' {L : Language Bool | InPPoly L} = Set.univ :=
    Set.eq_univ_of_forall fun S => inPPoly_lenLang S
  rw [h2, Set.countable_univ_iff] at h1
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective g hg

/-- **P ≠ P/poly as classes:** some language has polynomial-size circuits and
is not in P. -/
theorem exists_inPPoly_not_inP : ∃ L : Language Bool, InPPoly L ∧ ¬ InP L := by
  by_contra hcon
  push Not at hcon
  exact not_countable_inPPoly (countable_inP.mono fun L hL => hcon L hL)

#print axioms ofFn_surjective_length
#print axioms ofFn_injective_bits
#print axioms inPPoly_iff_lists
#print axioms eval_le_mul_pow
#print axioms exists_poly_le_shannon
#print axioms ofFn_mem_sliceLang
#print axioms exists_not_inPPoly
#print axioms inPPoly_lenLang
#print axioms lenLang_injective
#print axioms not_countable_inPPoly
#print axioms exists_inPPoly_not_inP

end PvsNpCertificates
