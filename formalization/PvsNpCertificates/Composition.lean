module

public import PvsNpCertificates.PSubsetNP
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic

/-!
Sequential composition of polynomial-time machines, polynomial-time
many-one reductions, and the definitions of NP-hardness and NP-completeness
for the classes of `Statement.lean`.

Given machines `M₁` (computing `f`) and `M₂` (computing `g`) we build one
machine for `g ∘ f`. Its stacks are those of `M₁`, those of `M₂` and one
scratch stack. It runs in four phases.

* A. Run `M₁`'s program, relabelled; `halt` becomes a jump to phase B.
* B. Pop `M₁`'s output stack onto the scratch stack, translating each symbol
  to `M₂`'s input alphabet. This reverses the string.
* C. Pop the scratch stack onto `M₂`'s input stack. This reverses again.
* D. Run `M₂`'s program, relabelled.

For the time bound, the length of `M₁`'s output is bounded by the input
length plus `pushBound M₁` times the number of steps, where `pushBound` is
the largest number of pushes on a branch of a statement of the program.

No language is proved NP-complete here, and nothing here bears on whether
`PEqNP` or `PNeNP` holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability StateTransition Function

namespace Composition

open PSubsetNP

/-! ### Generic facts about iterating a step function -/

theorem iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih

/-- A partial simulation: `emb` need only commute with steps that succeed. -/
theorem iterate_emb {α β : Type*} (f : α → Option α) (g : β → Option β) (emb : α → β)
    (h : ∀ a a', f a = some a' → g (emb a) = some (emb a')) (n : ℕ) :
    ∀ a b, (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (emb a)) = some (emb b) := by
  induction n with
  | zero =>
    intro a b hab
    cases hab
    rfl
  | succ n ih =>
    intro a b hab
    rw [iterate_succ_apply] at hab ⊢
    cases hfa : f a with
    | none =>
      have : flip bind f (some a) = none := hfa
      rw [this, iterate_none] at hab
      cases hab
    | some a' =>
      have h₁ : flip bind f (some a) = some a' := hfa
      have h₂ : flip bind g (some (emb a)) = some (emb a') := h a a' hfa
      rw [h₁] at hab
      rw [h₂]
      exact ih a' b hab

theorem haltList_eq (M : FinTM2) (l : List (M.Γ M.k₁)) :
    haltList M l = ⟨none, M.initialState, update (fun _ => []) M.k₁ l⟩ := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [h]

/-! ### Stack growth: the output is no longer than input plus `c * steps` -/

section Growth

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The largest number of `push` nodes on a branch of a statement. -/
def maxPush : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => maxPush q + 1
  | .peek _ _ q => maxPush q
  | .pop _ _ q => maxPush q
  | .load _ q => maxPush q
  | .branch _ q₁ q₂ => max (maxPush q₁) (maxPush q₂)
  | .goto _ => 0
  | .halt => 0

theorem length_update_cons_le (S : ∀ k, List (Γ k)) (k' : K) (x : Γ k') (k : K) :
    (update S k' (x :: S k') k).length ≤ (S k).length + 1 := by
  by_cases h : k = k'
  · subst h
    simp
  · simp [h]

theorem length_update_tail_le (S : ∀ k, List (Γ k)) (k' : K) (k : K) :
    (update S k' (S k').tail k).length ≤ (S k).length := by
  by_cases h : k = k'
  · subst h
    simp
  · simp [h]

theorem stepAux_stk_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + maxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h₁ := ih v (update S k' (f v :: S k'))
    have h₂ := length_update_cons_le S k' (f v) k
    simp only [TM2.stepAux, maxPush]
    omega
  | peek k' f q ih =>
    simpa only [TM2.stepAux, maxPush] using ih _ _
  | pop k' f q ih =>
    have h₁ := ih (f v (S k').head?) (update S k' (S k').tail)
    have h₂ := length_update_tail_le S k' k
    simp only [TM2.stepAux, maxPush]
    omega
  | load f q ih =>
    simpa only [TM2.stepAux, maxPush] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    have h₁ := ih₁ v S
    have h₂ := ih₂ v S
    simp only [TM2.stepAux, maxPush]
    cases f v
    · simp only [Bool.cond_false]
      omega
    · simp only [Bool.cond_true]
      omega
  | goto f => simp [TM2.stepAux, maxPush]
  | halt => simp [TM2.stepAux, maxPush]

end Growth

/-- The largest number of pushes any single step of `M` can perform. -/
def pushBound (M : FinTM2) : ℕ :=
  @Finset.sup ℕ M.Λ _ _ (@Finset.univ M.Λ M.ΛFin) (fun l => maxPush (M.m l))

theorem maxPush_le_pushBound (M : FinTM2) (l : M.Λ) : maxPush (M.m l) ≤ pushBound M :=
  @Finset.le_sup ℕ M.Λ _ _ (@Finset.univ M.Λ M.ΛFin) (fun l => maxPush (M.m l)) l
    (@Finset.mem_univ M.Λ M.ΛFin l)

theorem step_stk_length (M : FinTM2) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : TM2.step M.m c = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + pushBound M := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    cases h'
    have h₁ := stepAux_stk_length (M.m l) v S k
    have h₂ := maxPush_le_pushBound M l
    show ((TM2.stepAux (M.m l) v S).stk k).length ≤ (S k).length + pushBound M
    omega

theorem iterate_stk_length (M : FinTM2) (k : M.K) (n : ℕ) :
    ∀ c c' : TM2.Cfg M.Γ M.Λ M.σ, (flip bind (TM2.step M.m))^[n] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + pushBound M * n := by
  induction n with
  | zero =>
    intro c c' h
    cases h
    simp
  | succ n ih =>
    intro c c' h
    rw [iterate_succ_apply] at h
    cases hc : TM2.step M.m c with
    | none =>
      have : flip bind (TM2.step M.m) (some c) = none := hc
      rw [this, iterate_none] at h
      cases h
    | some c₁ =>
      have h₁ : flip bind (TM2.step M.m) (some c) = some c₁ := hc
      rw [h₁] at h
      have h₂ := ih c₁ c' h
      have h₃ := step_stk_length M c c₁ hc k
      rw [Nat.mul_succ]
      omega

/-- If `M` maps `inp` to `out` in `n` steps then `out` is at most
`pushBound M * n` longer than `inp`. -/
theorem output_length (M : FinTM2) (inp : List (M.Γ M.k₀)) (out : List (M.Γ M.k₁)) (n : ℕ)
    (h : (flip bind M.step)^[n] (some (initList M inp)) = some (haltList M out)) :
    out.length ≤ inp.length + pushBound M * n := by
  rw [initList_eq, haltList_eq] at h
  have h₁ := iterate_stk_length M M.k₁ n _ _ h
  have h₂ : (update (fun _ => []) M.k₁ out : ∀ k, List (M.Γ k)) M.k₁ = out := update_self ..
  have h₃ : ((update (fun _ => []) M.k₀ inp : ∀ k, List (M.Γ k)) M.k₁).length ≤ inp.length := by
    by_cases hk : M.k₁ = M.k₀
    · rw [hk, update_self]
    · rw [update_of_ne hk]
      simp
  simp only [h₂] at h₁
  omega

/-! ### The composite machine -/

variable (M₁ M₂ : FinTM2) (t : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀)

/-- Stack alphabets of the composite. `none` is the scratch stack,
`some (Sum.inl k)` is stack `k` of `M₁`, `some (Sum.inr k)` is stack `k` of `M₂`. -/
abbrev Γ' : Option (M₁.K ⊕ M₂.K) → Type
  | none => M₂.Γ M₂.k₀
  | some (Sum.inl k) => M₁.Γ k
  | some (Sum.inr k) => M₂.Γ k

/-- Labels of the composite: labels of `M₁`, the phase B loop (`false`), the
phase C loop (`true`), labels of `M₂`. -/
abbrev Λ' : Type := M₁.Λ ⊕ (Bool ⊕ M₂.Λ)

/-- Internal states of the composite: a state of each machine and a register
for the symbol in transit during phases B and C. -/
abbrev σ' : Type := M₁.σ × M₂.σ × Option (M₂.Γ M₂.k₀)

section PushOpt

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

open Classical in
/-- Push the symbol `get s` if there is one. No default symbol is needed: if
the alphabet is empty the push is omitted. -/
noncomputable def pushOpt (k : K) (get : σ → Option (Γ k)) (q : TM2.Stmt Γ Λ σ) :
    TM2.Stmt Γ Λ σ :=
  if h : Nonempty (Γ k) then .push k (fun s => (get s).getD (Classical.choice h)) q else q

theorem stepAux_pushOpt (k : K) (get : σ → Option (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) (g : Γ k) (hg : get v = some g) :
    TM2.stepAux (pushOpt k get q) v S = TM2.stepAux q v (update S k (g :: S k)) := by
  have h : Nonempty (Γ k) := ⟨g⟩
  simp [pushOpt, h, TM2.stepAux, hg]

end PushOpt

/-- A statement of `M₁`, relabelled for the composite; `halt` jumps to phase B. -/
def tr₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (tr₁ q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr₁ q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (tr₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr₁ q₁) (tr₁ q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl false))

/-- A statement of `M₂`, relabelled for the composite. -/
def tr₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (tr₂ q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr₂ q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (tr₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr₂ q₁) (tr₂ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (f s.2.1)))
  | .halt => .halt

/-- The program of the composite. -/
noncomputable def prog : Λ' M₁ M₂ → TM2.Stmt (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)
  | Sum.inl l => tr₁ M₁ M₂ (M₁.m l)
  | Sum.inr (Sum.inl false) =>
    .pop (some (Sum.inl M₁.k₁)) (fun s (o : Option (M₁.Γ M₁.k₁)) => (s.1, s.2.1, o.map t))
      (.branch (fun s => s.2.2.isNone) (.goto fun _ => Sum.inr (Sum.inl true))
        (pushOpt (Γ := Γ' M₁ M₂) none (fun s => s.2.2)
          (.goto fun _ => Sum.inr (Sum.inl false))))
  | Sum.inr (Sum.inl true) =>
    .pop none (fun s (o : Option (M₂.Γ M₂.k₀)) => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2.isNone) (.goto fun _ => Sum.inr (Sum.inr M₂.main))
        (pushOpt (Γ := Γ' M₁ M₂) (some (Sum.inr M₂.k₀)) (fun s => s.2.2)
          (.goto fun _ => Sum.inr (Sum.inl true))))
  | Sum.inr (Sum.inr l) => tr₂ M₁ M₂ (M₂.m l)

/-- The composite as a bundled machine. -/
noncomputable def compTM : FinTM2 where
  K := Option (M₁.K ⊕ M₂.K)
  kDecidableEq := inferInstance
  kFin := by
    letI := M₁.kFin
    letI := M₂.kFin
    exact inferInstance
  k₀ := some (Sum.inl M₁.k₀)
  k₁ := some (Sum.inr M₂.k₁)
  Γ := Γ' M₁ M₂
  Λ := Λ' M₁ M₂
  main := Sum.inl M₁.main
  ΛFin := by
    letI := M₁.ΛFin
    letI := M₂.ΛFin
    exact inferInstance
  σ := σ' M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  σFin := by
    letI := M₁.σFin
    letI := M₂.σFin
    letI := M₂.Γk₀Fin
    exact inferInstance
  Γk₀Fin := M₁.Γk₀Fin
  m := prog M₁ M₂ t

/-! ### Stacks of the composite -/

/-- The stacks of the composite, given the scratch stack and the stacks of
the two machines. -/
def mkStk (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k, List (Γ' M₁ M₂ k)
  | none => scr
  | some (Sum.inl k) => S₁ k
  | some (Sum.inr k) => S₂ k

variable {M₁ M₂}

@[simp] theorem mkStk_scr (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) : mkStk M₁ M₂ scr S₁ S₂ none = scr := rfl

@[simp] theorem mkStk_one (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) :
    mkStk M₁ M₂ scr S₁ S₂ (some (Sum.inl k)) = S₁ k := rfl

@[simp] theorem mkStk_two (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) :
    mkStk M₁ M₂ scr S₁ S₂ (some (Sum.inr k)) = S₂ k := rfl

theorem update_mkStk_scr (scr scr' : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    update (mkStk M₁ M₂ scr S₁ S₂) none scr' = mkStk M₁ M₂ scr' S₁ S₂ := by
  funext k
  rcases k with _ | k | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem update_mkStk_one (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) (x : List (M₁.Γ k)) :
    update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k)) x = mkStk M₁ M₂ scr (update S₁ k x) S₂ := by
  funext k'
  rcases k' with _ | k' | k'
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k')) x (some (Sum.inl k')) =
        update S₁ k' x k'
      rw [update_self, update_self]
    · have h' : (some (Sum.inl k') : Option (M₁.K ⊕ M₂.K)) ≠ some (Sum.inl k) := by simpa using h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k)) x (some (Sum.inl k')) =
        update S₁ k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl
  · exact update_of_ne (by simp) ..

theorem update_mkStk_two (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) (x : List (M₂.Γ k)) :
    update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k)) x = mkStk M₁ M₂ scr S₁ (update S₂ k x) := by
  funext k'
  rcases k' with _ | k' | k'
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k')) x (some (Sum.inr k')) =
        update S₂ k' x k'
      rw [update_self, update_self]
    · have h' : (some (Sum.inr k') : Option (M₁.K ⊕ M₂.K)) ≠ some (Sum.inr k) := by simpa using h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k)) x (some (Sum.inr k')) =
        update S₂ k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl

theorem mkStk_nil :
    mkStk M₁ M₂ [] (fun _ => []) (fun _ => []) = fun _ => [] := by
  funext k
  rcases k with _ | k | k <;> rfl

theorem update_nil_nil {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) :
    update (fun _ => [] : ∀ k, List (Γ k)) k [] = fun _ => [] :=
  update_eq_self k (fun _ => [] : ∀ k, List (Γ k))

/-! ### Phases A and D: simulation of the two machines -/

/-- A configuration of `M₁` as a configuration of the composite. A halted
configuration of `M₁` becomes the entry point of phase B. -/
def emb₁ (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₂ : ∀ k, List (M₂.Γ k)) (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) :
    TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl false)) Sum.inl), (c.var, v₂, r), mkStk M₁ M₂ scr c.stk S₂⟩

/-- A configuration of `M₂` as a configuration of the composite. -/
def emb₂ (v₁ : M₁.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) :
    TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inr l)), (v₁, c.var, r), mkStk M₁ M₂ scr S₁ c.stk⟩

theorem stepAux_tr₁ (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₂ : ∀ k, List (M₂.Γ k)) (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ)
    (S : ∀ k, List (M₁.Γ k)) :
    TM2.stepAux (tr₁ M₁ M₂ q) (v, v₂, r) (mkStk M₁ M₂ scr S S₂) =
      emb₁ v₂ r scr S₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [tr₁, update_mkStk_one] using ih _ _
  | peek k f q ih => simpa [tr₁] using ih _ _
  | pop k f q ih => simpa [tr₁, update_mkStk_one] using ih _ _
  | load f q ih => simpa [tr₁] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr₁, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem stepAux_tr₂ (v₁ : M₁.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ)
    (S : ∀ k, List (M₂.Γ k)) :
    TM2.stepAux (tr₂ M₁ M₂ q) (v₁, v, r) (mkStk M₁ M₂ scr S₁ S) =
      emb₂ v₁ r scr S₁ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [tr₂, update_mkStk_two] using ih _ _
  | peek k f q ih => simpa [tr₂] using ih _ _
  | pop k f q ih => simpa [tr₂, update_mkStk_two] using ih _ _
  | load f q ih => simpa [tr₂] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr₂, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem step_emb₁ (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₂ : ∀ k, List (M₂.Γ k)) (c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ)
    (h : TM2.step M₁.m c = some c') :
    TM2.step (prog M₁ M₂ t) (emb₁ v₂ r scr S₂ c) = some (emb₁ v₂ r scr S₂ c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M₁.m l) v S) = some c' := h
    cases h'
    exact congrArg some (stepAux_tr₁ v₂ r scr S₂ (M₁.m l) v S)

theorem step_emb₂ (v₁ : M₁.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) :
    TM2.step (prog M₁ M₂ t) (emb₂ v₁ r scr S₁ c) =
      (TM2.step M₂.m c).map (emb₂ v₁ r scr S₁) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l => exact congrArg some (stepAux_tr₂ v₁ r scr S₁ (M₂.m l) v S)

/-! ### Phase B: move `M₁`'s output onto the scratch stack, translating -/

theorem step_B_cons (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (g : M₁.Γ M₁.k₁)
    (w : List (M₁.Γ M₁.k₁)) (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
        mkStk M₁ M₂ scr (update S₁ M₁.k₁ (g :: w)) S₂⟩ =
      some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, some (t g)),
        mkStk M₁ M₂ (t g :: scr) (update S₁ M₁.k₁ w) S₂⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, mkStk_one, update_self, List.head?_cons,
    Option.map_some, Option.isNone_some, Bool.cond_false, List.tail_cons, update_mkStk_one,
    update_idem]
  refine congrArg some ((stepAux_pushOpt (Γ := Γ' M₁ M₂) none
    (fun s : σ' M₁ M₂ => s.2.2) _ (v₁, v₂, some (t g)) _ (t g) rfl).trans ?_)
  simp [TM2.stepAux, update_mkStk_scr]

theorem step_B_nil (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀))
    (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
        mkStk M₁ M₂ scr (update S₁ M₁.k₁ []) S₂⟩ =
      some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, none),
        mkStk M₁ M₂ scr (update S₁ M₁.k₁ []) S₂⟩ := by
  simp [TM2.step, prog, TM2.stepAux, update_mkStk_one]

theorem B_loop (v₁ : M₁.σ) (v₂ : M₂.σ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (w : List (M₁.Γ M₁.k₁)) :
    ∀ (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀)),
      ∃ r', (flip bind (TM2.step (prog M₁ M₂ t)))^[w.length]
          (some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
            mkStk M₁ M₂ scr (update S₁ M₁.k₁ w) S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r'),
          mkStk M₁ M₂ ((w.map t).reverse ++ scr) (update S₁ M₁.k₁ []) S₂⟩ := by
  induction w with
  | nil => exact fun r scr => ⟨r, rfl⟩
  | cons g w ih =>
    intro r scr
    obtain ⟨r', hr'⟩ := ih (some (t g)) (t g :: scr)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (prog M₁ M₂ t))
        (some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
          mkStk M₁ M₂ scr (update S₁ M₁.k₁ (g :: w)) S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, some (t g)),
          mkStk M₁ M₂ (t g :: scr) (update S₁ M₁.k₁ w) S₂⟩ :=
      step_B_cons t v₁ v₂ r g w scr S₁ S₂
    rw [this, hr']
    simp

/-! ### Phase C: move the scratch stack onto `M₂`'s input stack -/

theorem step_C_cons (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (g : M₂.Γ M₂.k₀)
    (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r),
        mkStk M₁ M₂ (g :: scr) S₁ S₂⟩ =
      some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, some g),
        mkStk M₁ M₂ scr S₁ (update S₂ M₂.k₀ (g :: S₂ M₂.k₀))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, mkStk_scr, List.head?_cons,
    Option.isNone_some, Bool.cond_false, List.tail_cons, update_mkStk_scr]
  refine congrArg some ((stepAux_pushOpt (Γ := Γ' M₁ M₂) (some (Sum.inr M₂.k₀))
    (fun s : σ' M₁ M₂ => s.2.2) _ (v₁, v₂, some g) _ g rfl).trans ?_)
  simp [TM2.stepAux, update_mkStk_two]

theorem step_C_nil (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r),
        mkStk M₁ M₂ [] S₁ S₂⟩ =
      some ⟨some (Sum.inr (Sum.inr M₂.main)), (v₁, v₂, none), mkStk M₁ M₂ [] S₁ S₂⟩ := by
  simp [TM2.step, prog, TM2.stepAux, update_mkStk_scr]

theorem C_loop (v₁ : M₁.σ) (v₂ : M₂.σ) (S₁ : ∀ k, List (M₁.Γ k)) (u : List (M₂.Γ M₂.k₀)) :
    ∀ (r : Option (M₂.Γ M₂.k₀)) (S₂ : ∀ k, List (M₂.Γ k)),
      ∃ r', (flip bind (TM2.step (prog M₁ M₂ t)))^[u.length]
          (some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r), mkStk M₁ M₂ u S₁ S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r'),
          mkStk M₁ M₂ [] S₁ (update S₂ M₂.k₀ (u.reverse ++ S₂ M₂.k₀))⟩ := by
  induction u with
  | nil =>
    intro r S₂
    refine ⟨r, ?_⟩
    simp [update_eq_self]
  | cons g u ih =>
    intro r S₂
    obtain ⟨r', hr'⟩ := ih (some g) (update S₂ M₂.k₀ (g :: S₂ M₂.k₀))
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (prog M₁ M₂ t))
        (some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r), mkStk M₁ M₂ (g :: u) S₁ S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, some g),
          mkStk M₁ M₂ u S₁ (update S₂ M₂.k₀ (g :: S₂ M₂.k₀))⟩ :=
      step_C_cons t v₁ v₂ r g u S₁ S₂
    rw [this, hr']
    simp [update_idem, update_self]

/-! ### Initial and halting configurations of the composite -/

theorem initList_compTM (inp : List (M₁.Γ M₁.k₀)) :
    initList (compTM M₁ M₂ t) inp =
      ⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩ := by
  refine (initList_eq (compTM M₁ M₂ t) inp).trans ?_
  show (⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
    update (fun _ => []) (some (Sum.inl M₁.k₀)) inp⟩ :
      TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)) = _
  rw [← update_mkStk_one, mkStk_nil]
  rfl

theorem haltList_compTM (out : List (M₂.Γ M₂.k₁)) :
    haltList (compTM M₁ M₂ t) out =
      ⟨none, (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ out)⟩ := by
  refine (haltList_eq (compTM M₁ M₂ t) out).trans ?_
  show (⟨none, (M₁.initialState, M₂.initialState, none),
    update (fun _ => []) (some (Sum.inr M₂.k₁)) out⟩ :
      TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)) = _
  rw [← update_mkStk_two, mkStk_nil]
  rfl

/-! ### The whole run -/

/-- If `M₁` maps `inp` to `mid` in `n₁` steps and `M₂` maps the translation
of `mid` to `out` in `n₂` steps, the composite maps `inp` to `out` in
`n₂ + (1 + (|mid| + (1 + (|mid| + n₁))))` steps. -/
theorem comp_run (inp : List (M₁.Γ M₁.k₀)) (mid : List (M₁.Γ M₁.k₁))
    (mid' : List (M₂.Γ M₂.k₀)) (hmid : mid.map t = mid') (out : List (M₂.Γ M₂.k₁))
    (n₁ n₂ : ℕ)
    (h₁ : (flip bind M₁.step)^[n₁] (some (initList M₁ inp)) = some (haltList M₁ mid))
    (h₂ : (flip bind M₂.step)^[n₂] (some (initList M₂ mid')) = some (haltList M₂ out)) :
    (flip bind (compTM M₁ M₂ t).step)^[n₂ + (1 + (mid.length + (1 + (mid.length + n₁))))]
        (some (initList (compTM M₁ M₂ t) inp)) =
      some (haltList (compTM M₁ M₂ t) out) := by
  subst hmid
  rw [initList_compTM, haltList_compTM]
  show (flip bind (TM2.step (prog M₁ M₂ t)))^[n₂ + (1 + (mid.length + (1 + (mid.length + n₁))))]
      (some ⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩) =
    some ⟨none, (M₁.initialState, M₂.initialState, none),
      mkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ out)⟩
  rw [initList_eq, haltList_eq] at h₁ h₂
  have hA : (flip bind (TM2.step (prog M₁ M₂ t)))^[n₁]
      (some ⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩) =
      some ⟨some (Sum.inr (Sum.inl false)), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₁ mid) (fun _ => [])⟩ :=
    iterate_emb (TM2.step M₁.m) (TM2.step (prog M₁ M₂ t))
      (emb₁ M₂.initialState none [] (fun _ => []))
      (step_emb₁ t M₂.initialState none [] (fun _ => [])) n₁ _ _ h₁
  obtain ⟨r₁, hB⟩ := B_loop t M₁.initialState M₂.initialState (fun _ => []) (fun _ => [])
    mid none []
  rw [List.append_nil, update_nil_nil] at hB
  obtain ⟨r₂, hC⟩ := C_loop t M₁.initialState M₂.initialState (fun _ => [])
    (mid.map t).reverse none (fun _ => [])
  rw [List.length_reverse, List.length_map, List.reverse_reverse, List.append_nil] at hC
  have hD := iterate_map (TM2.step M₂.m) (TM2.step (prog M₁ M₂ t))
    (emb₂ M₁.initialState none [] (fun _ => []))
    (step_emb₂ t M₁.initialState none [] (fun _ => [])) n₂
    (some ⟨some M₂.main, M₂.initialState, update (fun _ => []) M₂.k₀ (mid.map t)⟩)
  rw [iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, hA, hB,
    iterate_one]
  have s₁ : flip bind (TM2.step (prog M₁ M₂ t))
      (some ⟨some (Sum.inr (Sum.inl false)), (M₁.initialState, M₂.initialState, r₁),
        mkStk M₁ M₂ (mid.map t).reverse (fun _ => []) (fun _ => [])⟩) =
      some ⟨some (Sum.inr (Sum.inl true)), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ (mid.map t).reverse (fun _ => []) (fun _ => [])⟩ := by
    have := step_B_nil t M₁.initialState M₂.initialState r₁ (mid.map t).reverse
      (fun _ => []) (fun _ => [])
    rw [update_nil_nil] at this
    exact this
  rw [s₁, hC]
  have s₂ : flip bind (TM2.step (prog M₁ M₂ t))
      (some ⟨some (Sum.inr (Sum.inl true)), (M₁.initialState, M₂.initialState, r₂),
        mkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₀ (mid.map t))⟩) = _ :=
    step_C_nil t M₁.initialState M₂.initialState r₂ _ _
  rw [s₂]
  have h₂' : (flip bind (TM2.step M₂.m))^[n₂]
      (some ⟨some M₂.main, M₂.initialState, update (fun _ => []) M₂.k₀ (mid.map t)⟩) =
      some ⟨none, M₂.initialState, update (fun _ => []) M₂.k₁ out⟩ := h₂
  rw [h₂'] at hD
  exact hD

/-- The step count of `comp_run` is bounded by a polynomial in the input
length. -/
theorem comp_time (p₁ p₂ : Polynomial ℕ) (c N n₁ n₂ m : ℕ) (h₁ : n₁ ≤ p₁.eval N)
    (hm : m ≤ N + c * n₁) (h₂ : n₂ ≤ p₂.eval m) :
    n₂ + (1 + (m + (1 + (m + n₁)))) ≤
      (p₂.comp (Polynomial.X + Polynomial.C c * p₁) +
        Polynomial.C 2 * (Polynomial.X + Polynomial.C c * p₁) + Polynomial.C 2 + p₁).eval N := by
  have h₃ : c * n₁ ≤ c * p₁.eval N := Nat.mul_le_mul_left c h₁
  have h₄ : m ≤ N + c * p₁.eval N := by omega
  have h₅ := eval_mono p₂ h₄
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_comp]
  generalize c * Polynomial.eval N p₁ = z at *
  omega

/-- `comp_run` and `comp_time` packaged for one input. -/
theorem comp_steps_le (inp : List (M₁.Γ M₁.k₀)) (mid : List (M₁.Γ M₁.k₁)) (n₁ n₂ N m : ℕ)
    (p₁ p₂ : Polynomial ℕ)
    (h : (flip bind M₁.step)^[n₁] (some (initList M₁ inp)) = some (haltList M₁ mid))
    (hN : inp.length = N) (hm : mid.length = m) (h₁ : n₁ ≤ p₁.eval N) (h₂ : n₂ ≤ p₂.eval m) :
    n₂ + (1 + (mid.length + (1 + (mid.length + n₁)))) ≤
      (p₂.comp (Polynomial.X + Polynomial.C (pushBound M₁) * p₁) +
        Polynomial.C 2 * (Polynomial.X + Polynomial.C (pushBound M₁) * p₁) +
          Polynomial.C 2 + p₁).eval N := by
  have := output_length M₁ inp mid n₁ h
  rw [hN, hm] at this
  rw [hm]
  exact comp_time p₁ p₂ (pushBound M₁) N n₁ n₂ m h₁ this h₂

theorem map_trans {A B C : Type} (e₁ : A ≃ B) (e₂ : C ≃ B) (l : List B) :
    (l.map e₁.invFun).map (fun x => e₂.invFun (e₁ x)) = l.map e₂.invFun := by
  rw [List.map_map]
  congr 1
  funext x
  simp

end Composition

open Composition in
/-- Sequential composition of polynomial-time machines. -/
noncomputable def compComputableInPolyTime {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) where
  tm := compTM hf.tm hg.tm (fun x => hg.inputAlphabet.invFun (hf.outputAlphabet x))
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  time := hg.time.comp (Polynomial.X + Polynomial.C (pushBound hf.tm) * hf.time) +
    Polynomial.C 2 * (Polynomial.X + Polynomial.C (pushBound hf.tm) * hf.time) +
      Polynomial.C 2 + hf.time
  outputsFun := fun a =>
    { steps := (hg.outputsFun (f a)).steps +
        (1 + ((List.map hf.outputAlphabet.invFun (eb (f a))).length +
          (1 + ((List.map hf.outputAlphabet.invFun (eb (f a))).length +
            (hf.outputsFun a).steps))))
      evals_in_steps := comp_run _ _ _ _ (map_trans hf.outputAlphabet hg.inputAlphabet _) _ _ _
        (hf.outputsFun a).evals_in_steps (hg.outputsFun (f a)).evals_in_steps
      steps_le_m := comp_steps_le _ _ _ _ _ _ _ _ (hf.outputsFun a).evals_in_steps
        (List.length_map _) (List.length_map _) (hf.outputsFun a).steps_le_m
        (hg.outputsFun (f a)).steps_le_m }

/-! ### Reductions and NP-completeness -/

/-- `A` is polynomial-time many-one reducible to `B`. -/
def PolyTimeReducible (A B : Language Bool) : Prop :=
  ∃ r : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits r) ∧ ∀ x, x ∈ A ↔ r x ∈ B

theorem polyTimeReducible_refl (A : Language Bool) : PolyTimeReducible A A :=
  ⟨id, ⟨idComputableInPolyTime encodeBits⟩, fun _ => Iff.rfl⟩

theorem polyTimeReducible_trans {A B C : Language Bool} :
    PolyTimeReducible A B → PolyTimeReducible B C → PolyTimeReducible A C := by
  rintro ⟨r, ⟨hr⟩, h₁⟩ ⟨s, ⟨hs⟩, h₂⟩
  exact ⟨s ∘ r, ⟨compComputableInPolyTime hr hs⟩, fun x => (h₁ x).trans (h₂ (r x))⟩

/-- P is closed downwards under polynomial-time reductions. -/
theorem inP_of_reducible {A B : Language Bool} : PolyTimeReducible A B → InP B → InP A := by
  rintro ⟨r, ⟨hr⟩, h₁⟩ ⟨decide, hdec, ⟨C⟩⟩
  exact ⟨decide ∘ r, fun x => (h₁ x).trans (hdec (r x)), ⟨compComputableInPolyTime hr C⟩⟩

/-- `B` is NP-hard: every language in NP reduces to it in polynomial time.
This is only a definition; no language is proved NP-hard here. -/
def NPHard (B : Language Bool) : Prop := ∀ A : Language Bool, InNP A → PolyTimeReducible A B

/-- `B` is NP-complete: in NP and NP-hard. -/
def NPComplete (B : Language Bool) : Prop := InNP B ∧ NPHard B

theorem pEqNP_of_npComplete_inP {B : Language Bool} : NPComplete B → InP B → PEqNP :=
  fun hB hP A hA => inP_of_reducible (hB.2 A hA) hP

theorem pEqNP_iff_npComplete_inP {B : Language Bool} (hB : NPComplete B) : PEqNP ↔ InP B :=
  ⟨fun h => h B hB.1, pEqNP_of_npComplete_inP hB⟩

#print axioms Composition.output_length
#print axioms Composition.comp_run
#print axioms compComputableInPolyTime
#print axioms polyTimeReducible_refl
#print axioms polyTimeReducible_trans
#print axioms inP_of_reducible
#print axioms pEqNP_of_npComplete_inP
#print axioms pEqNP_iff_npComplete_inP

end PvsNpCertificates
