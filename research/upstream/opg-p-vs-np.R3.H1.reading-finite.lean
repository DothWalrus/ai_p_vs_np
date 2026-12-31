import OMAReductions.R_opg_p_vs_np_R3

/-!
# Scratch check for step `opg-p-vs-np.R3.H1` (never submitted): work-stack alphabets are
effectively finite

`Turing.FinTM2` asks for `Fintype` instances on the stack index type, the labels, the internal
states and the alphabet of the input stack only.  The alphabets of the other stacks are
arbitrary types.  This file checks that nothing can be hidden there: in every run started from
an initial configuration, the letters found on a stack other than the input stack all lie in one
finite set that depends only on the machine (`work_letters_finite`).  The reason is that a
letter is only ever pushed as `f v` for one of the finitely many `push` nodes of the program and
one of the finitely many internal states `v`.

Nothing here proves or refutes `H1`.
-/

open Turing Function

namespace R3H1Finite

section Stmt

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The letters that statement `s` can push on stack `k`. -/
def pushed (k : K) : TM2.Stmt Γ Λ σ → Set (Γ k)
  | TM2.Stmt.push k' f q => {a | ∃ (h : k' = k) (v : σ), a = h ▸ f v} ∪ pushed k q
  | TM2.Stmt.peek _ _ q => pushed k q
  | TM2.Stmt.pop _ _ q => pushed k q
  | TM2.Stmt.load _ q => pushed k q
  | TM2.Stmt.branch _ q₁ q₂ => pushed k q₁ ∪ pushed k q₂
  | TM2.Stmt.goto _ => ∅
  | TM2.Stmt.halt => ∅

theorem pushed_finite [Finite σ] (k : K) (s : TM2.Stmt Γ Λ σ) : (pushed k s).Finite := by
  induction s with
  | push k' f q ih =>
    show ({a | ∃ (h : k' = k) (v : σ), a = h ▸ f v} ∪ pushed k q).Finite
    refine Set.Finite.union ?_ ih
    by_cases h : k' = k
    · subst h
      refine (Set.finite_range f).subset ?_
      rintro a ⟨_, v, rfl⟩
      exact ⟨v, rfl⟩
    · refine Set.finite_empty.subset ?_
      rintro a ⟨h', _⟩
      exact absurd h' h
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

/-- After one statement, a letter on stack `k` was there before or was pushed by the statement. -/
theorem stepAux_mem (k : K) (s : TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)) (a : Γ k),
      a ∈ (TM2.stepAux s v S).stk k → a ∈ S k ∨ a ∈ pushed k s := by
  induction s with
  | push k' f q ih =>
    intro v S a ha
    simp only [TM2.stepAux] at ha
    rcases ih v _ a ha with h | h
    · by_cases hk : k' = k
      · subst hk
        rw [update_self] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inl ⟨rfl, v, rfl⟩)
        · exact Or.inl h
      · rw [update_of_ne (Ne.symm hk)] at h
        exact Or.inl h
    · exact Or.inr (Or.inr h)
  | peek k' f q ih =>
    intro v S a ha
    simp only [TM2.stepAux] at ha
    exact ih _ _ a ha
  | pop k' f q ih =>
    intro v S a ha
    simp only [TM2.stepAux] at ha
    rcases ih _ _ a ha with h | h
    · refine Or.inl ?_
      by_cases hk : k' = k
      · subst hk
        rw [update_self] at h
        exact List.mem_of_mem_tail h
      · rw [update_of_ne (Ne.symm hk)] at h
        exact h
    · exact Or.inr h
  | load f q ih =>
    intro v S a ha
    simp only [TM2.stepAux] at ha
    exact ih _ _ a ha
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S a ha
    simp only [TM2.stepAux] at ha
    cases hf : f v with
    | true =>
      rw [hf] at ha
      exact (ih₁ v S a ha).imp id Or.inl
    | false =>
      rw [hf] at ha
      exact (ih₂ v S a ha).imp id Or.inr
  | goto f =>
    intro v S a ha
    exact Or.inl ha
  | halt =>
    intro v S a ha
    exact Or.inl ha

end Stmt

/-- All letters the machine can push on stack `k`. -/
def pushedTM (tm : FinTM2) (k : tm.K) : Set (tm.Γ k) :=
  ⋃ l : tm.Λ, pushed k (tm.m l)

theorem pushedTM_finite (tm : FinTM2) (k : tm.K) : (pushedTM tm k).Finite := by
  have : Finite tm.Λ := @Finite.of_fintype _ tm.ΛFin
  have : Finite tm.σ := @Finite.of_fintype _ tm.σFin
  exact Set.finite_iUnion fun l => pushed_finite k (tm.m l)

theorem step_mem (tm : FinTM2) (k : tm.K) (c c' : tm.Cfg) (h : tm.step c = some c')
    (a : tm.Γ k) (ha : a ∈ c'.stk k) : a ∈ c.stk k ∨ a ∈ pushedTM tm k := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    have h' : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
    subst h'
    rcases stepAux_mem k (tm.m l) v S a ha with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Set.mem_iUnion.mpr ⟨l, h1⟩)

theorem iterate_mem (tm : FinTM2) (k : tm.K) : ∀ (t : ℕ) (c c' : tm.Cfg),
    (flip bind tm.step)^[t] (some c) = some c' →
      ∀ a ∈ c'.stk k, a ∈ c.stk k ∨ a ∈ pushedTM tm k := by
  intro t
  induction t with
  | zero =>
    intro c c' h a ha
    simp only [iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact Or.inl ha
  | succ t ih =>
    intro c c' h a ha
    rw [iterate_succ_apply'] at h
    cases hmid : (flip bind tm.step)^[t] (some c) with
    | none =>
      rw [hmid] at h
      cases h
    | some c'' =>
      rw [hmid] at h
      have h' : tm.step c'' = some c' := h
      rcases step_mem tm k c'' c' h' a ha with h1 | h1
      · exact ih c c'' hmid a h1
      · exact Or.inr h1

theorem initList_eq (M : FinTM2) (l : List (M.Γ M.k₀)) :
    initList M l = ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ l⟩ := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp
  · simp [h]

/-- In any run from an initial configuration, on any input, the letters found on a stack other
than the input stack lie in one finite set that depends only on the machine and the stack. -/
theorem work_letters_finite (tm : FinTM2) (k : tm.K) (hk : k ≠ tm.k₀) :
    ∃ F : Set (tm.Γ k), F.Finite ∧ ∀ (inp : List (tm.Γ tm.k₀)) (t : ℕ) (c : tm.Cfg),
      (flip bind tm.step)^[t] (some (initList tm inp)) = some c → ∀ a ∈ c.stk k, a ∈ F := by
  refine ⟨pushedTM tm k, pushedTM_finite tm k, fun inp t c h a ha => ?_⟩
  rcases iterate_mem tm k t _ c h a ha with h1 | h1
  · rw [initList_eq] at h1
    simp only [ne_eq, hk, not_false_eq_true, update_of_ne] at h1
    simp at h1
  · exact h1

end R3H1Finite

#print axioms R3H1Finite.work_letters_finite
