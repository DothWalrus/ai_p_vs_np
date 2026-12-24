import OMAReductions.R_ComplexityTheory_P_ne_NP_R7

-- Problem: ComplexityTheory.P_ne_NP, step R7.H3
-- Credit: @DothWalrus

/-
The truth-table lookup language has linear-size circuits

Step `H3` of reduction `ComplexityTheory.P_ne_NP.R7` says that the lookup function
`x ↦ x[addr x]`, where `addr x` is the number written (least significant bit first) by the last
`m = Nat.log 2 n` bits of an input `x` of length `n`, has no polynomial-size gate-list circuits.
This file refutes it: a tree of multiplexers computes the function with at most `3 * 2 ^ m - 3`
gates, and `2 ^ m ≤ n`, so already the budget `A * (n + 1) ^ d` with `A = 3`, `d = 1` suffices
at every positive length.

Construction. For a selector position `k`, an offset `base` and a `stride`, let
`sel k base stride x = x[base + stride * addr (x.drop k)]`. Then
`sel n base stride x = x[base]` is an input wire, and for `k < n`
`sel k base stride x = if x[k] then sel (k+1) (base + stride) (2 * stride) x
                               else sel (k+1) base (2 * stride) x`,
which costs the two sub-circuits plus three gates (`s ∧ a`, `¬ s ∧ b`, `∨`).
The lookup function is `sel (n - m) 0 1`.
-/

namespace R7H3

/-- A gate: a binary Boolean operation and the two wires it reads. -/
abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

/-- One evaluation step of the gate-list model: append the value of the gate. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

/-- All wire values of a gate list on an input. -/
def wires (gs : List Gate) (x : List Bool) : List Bool := gs.foldl step x

/-- The value of one wire. -/
def val (gs : List Gate) (x : List Bool) (i : ℕ) : Bool := (wires gs x)[i]?.getD false

/-- Topological validity: gate `i` reads wires below `n + i`. -/
def Valid (n : ℕ) (gs : List Gate) : Prop :=
  ∀ i (hi : i < gs.length), gs[i].2.1 < n + i ∧ gs[i].2.2 < n + i

/-- The address written by a list of bits, least significant bit first. -/
abbrev addr (l : List Bool) : ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0 l

theorem foldl_step_extends (hs : List Gate) : ∀ w : List Bool, ∃ t, hs.foldl step w = w ++ t := by
  induction hs with
  | nil => intro w; exact ⟨[], by simp⟩
  | cons g hs ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (step w g)
    refine ⟨[g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)] ++ t, ?_⟩
    rw [List.foldl_cons, ht, step, List.append_assoc]

theorem wires_length (gs : List Gate) : ∀ x : List Bool, (wires gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; rfl
  | cons g gs ih =>
    intro x
    have h := ih (step x g)
    simp only [wires, List.foldl_cons] at h ⊢
    rw [h]
    simp only [step, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Wires of a prefix keep their values. -/
theorem val_of_prefix {gs gs' : List Gate} (h : gs <+: gs') (x : List Bool) {i : ℕ}
    (hi : i < x.length + gs.length) : val gs' x i = val gs x i := by
  obtain ⟨hs, rfl⟩ := h
  obtain ⟨t, ht⟩ := foldl_step_extends hs (wires gs x)
  have hl := wires_length gs x
  unfold val
  rw [show wires (gs ++ hs) x = wires gs x ++ t by rw [← ht, wires, wires, List.foldl_append]]
  rw [List.getElem?_append_left (by omega)]

/-- Input wires carry the input. -/
theorem val_input (gs : List Gate) (x : List Bool) {i : ℕ} (hi : i < x.length) :
    val gs x i = x.getD i false := by
  rw [val_of_prefix (List.nil_prefix (l := gs)) x (by simpa using hi)]
  simp [val, wires]

/-- The new wire of an appended gate. -/
theorem val_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    val (gs ++ [g]) x (x.length + gs.length) = g.1 (val gs x g.2.1) (val gs x g.2.2) := by
  have hl := wires_length gs x
  unfold val
  rw [show wires (gs ++ [g]) x = step (wires gs x) g by simp [wires, List.foldl_append]]
  rw [step, List.getElem?_append_right (by omega)]
  simp [hl]

theorem valid_snoc {n : ℕ} {gs : List Gate} (hv : Valid n gs) (op : Bool → Bool → Bool) {a b : ℕ}
    (ha : a < n + gs.length) (hb : b < n + gs.length) : Valid n (gs ++ [(op, a, b)]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases h : i < gs.length
  · rw [List.getElem_append_left h]
    exact hv i h
  · have hi' : i = gs.length := by omega
    subst hi'
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨ha, hb⟩

/-- A multiplexer: three gates computing `if s then a else b`. -/
theorem mux {n : ℕ} {gs : List Gate} (hv : Valid n gs) {s a b : ℕ}
    (hs : s < n + gs.length) (ha : a < n + gs.length) (hb : b < n + gs.length) :
    ∃ (gs' : List Gate) (w : ℕ), gs <+: gs' ∧ Valid n gs' ∧ gs'.length = gs.length + 3 ∧
      w < n + gs'.length ∧ ∀ x : List Bool, x.length = n →
        val gs' x w = if val gs x s then val gs x a else val gs x b := by
  let g1 : List Gate := gs ++ [(fun p q => p && q, s, a)]
  let g2 : List Gate := g1 ++ [(fun p q => !p && q, s, b)]
  let g3 : List Gate := g2 ++ [(fun p q => p || q, n + gs.length, n + gs.length + 1)]
  have l1 : g1.length = gs.length + 1 := by simp [g1]
  have l2 : g2.length = gs.length + 2 := by simp [g2, l1]
  have l3 : g3.length = gs.length + 3 := by simp [g3, l2]
  have p1 : gs <+: g1 := List.prefix_append _ _
  have p2 : g1 <+: g2 := List.prefix_append _ _
  have p3 : g2 <+: g3 := List.prefix_append _ _
  have v1 : Valid n g1 := valid_snoc hv _ hs ha
  have v2 : Valid n g2 := valid_snoc v1 _ (by omega) (by omega)
  have v3 : Valid n g3 := valid_snoc v2 _ (by omega) (by omega)
  refine ⟨g3, n + gs.length + 2, (p1.trans p2).trans p3, v3, l3, by omega, ?_⟩
  intro x hx
  subst hx
  have e3 := val_snoc g2 (fun p q => p || q, x.length + gs.length, x.length + gs.length + 1) x
  have e2 := val_snoc g1 (fun p q => !p && q, s, b) x
  have e1 := val_snoc gs (fun p q => p && q, s, a) x
  rw [l2] at e3
  rw [l1] at e2
  simp only at e1 e2 e3
  rw [show x.length + gs.length + 2 = x.length + (gs.length + 2) by omega, e3]
  rw [val_of_prefix p2 x (i := x.length + gs.length) (by omega), e1]
  rw [show x.length + gs.length + 1 = x.length + (gs.length + 1) by omega, e2]
  rw [val_of_prefix p1 x hs, val_of_prefix p1 x hb]
  cases val gs x s <;> simp

/-- The multiplexer tree. With `j` selector bits left (positions `k, …, n - 1`) it adds at most
`3 * 2 ^ j - 3` gates and produces a wire carrying `x[base + stride * addr (x.drop k)]`. -/
theorem mux_tree (n : ℕ) : ∀ (j k base stride : ℕ) (gs : List Gate), k + j = n →
    base + stride * 2 ^ j < n + stride → Valid n gs →
    ∃ (gs' : List Gate) (w : ℕ), gs <+: gs' ∧ Valid n gs' ∧
      gs'.length + 3 ≤ gs.length + 3 * 2 ^ j ∧ w < n + gs'.length ∧
      ∀ x : List Bool, x.length = n →
        val gs' x w = x.getD (base + stride * addr (x.drop k)) false := by
  intro j
  induction j with
  | zero =>
    intro k base stride gs hk hb hv
    refine ⟨gs, base, List.prefix_refl _, hv, by simp, by omega, ?_⟩
    intro x hx
    have hbase : base < x.length := by omega
    rw [val_input gs x hbase, List.drop_of_length_le (by omega)]
    simp
  | succ j ih =>
    intro k base stride gs hk hb hv
    rw [Nat.pow_succ] at hb
    have hb1 : base + 2 * stride * 2 ^ j < n + 2 * stride := by nlinarith
    have hb2 : base + stride + 2 * stride * 2 ^ j < n + 2 * stride := by nlinarith
    obtain ⟨g1, w1, p1, v1, l1, hw1, e1⟩ := ih (k + 1) base (2 * stride) gs (by omega) hb1 hv
    obtain ⟨g2, w2, p2, v2, l2, hw2, e2⟩ := ih (k + 1) (base + stride) (2 * stride) g1 (by omega) hb2 v1
    have hlen12 : g1.length ≤ g2.length := p2.length_le
    obtain ⟨g3, w3, p3, v3, l3, hw3, e3⟩ :=
      mux v2 (s := k) (a := w2) (b := w1) (by omega) hw2 (by omega)
    refine ⟨g3, w3, (p1.trans p2).trans p3, v3, ?_, hw3, ?_⟩
    · rw [Nat.pow_succ]; omega
    · intro x hx
      have hkx : k < x.length := by omega
      rw [e3 x hx, e2 x hx, val_of_prefix p2 x (i := w1) (by omega), e1 x hx, val_input g2 x hkx]
      rw [List.drop_eq_getElem_cons hkx]
      simp only [addr, List.foldr_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkx,
        Option.getD_some]
      cases x[k] with
      | false =>
        simp only [Bool.false_eq_true, if_false, Bool.toNat_false]
        congr 2
        ring
      | true =>
        simp only [if_true, Bool.toNat_true]
        congr 2
        ring

end R7H3

theorem OMA.disproof : ¬ (OMA.R_ComplexityTheory_P_ne_NP_R7.H3) := by
  intro h
  obtain ⟨n, hn, hard⟩ := h 3 1
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hmn : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  obtain ⟨gs, w, -, hv, hlen, hw, hval⟩ :=
    R7H3.mux_tree n (Nat.log 2 n) (n - Nat.log 2 n) 0 1 [] (by omega) (by omega)
      (by intro i hi; simp at hi)
  obtain ⟨x, hx, hne⟩ := hard (gs, w) ⟨hw, hv⟩ (by simp at hlen ⊢; omega)
  apply hne
  have e := hval x hx
  rw [Nat.zero_add, Nat.one_mul] at e
  rw [hx]
  exact e
