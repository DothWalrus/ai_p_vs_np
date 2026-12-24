import OMAReductions.R_opg_p_vs_np_R6

-- Problem: opg-p-vs-np, step R6.H3
-- Credit: @DothWalrus

/-!
# Step R6.H3: a linear-time map followed by a decider of time `a * (n ^ k + 1)`

Let `f` be computed by a multi-stack machine within `b * (n + 1)` steps, with
`|f x| ≤ b * (|x| + 1)`, and let `D` be decided within `a * (n ^ k + 1)` steps, `k ≥ 1`.
Then `x ↦ D (f x)` is decided within `C * (n ^ k + 1)` steps, where
`C = a * (b ^ k * 2 ^ k) + a + 2 + 3 * b`.

The machine is the sequential composition of the two given machines.

Tools, all proved in this file:
* `compTM` and `comp_run`: sequential composition of two `FinTM2` machines (run the
  first, move its output to a scratch stack while translating the alphabet, move
  the scratch stack to the input stack of the second, run the second), with the
  exact step count;
* `ComputesWithin` and `ComputesWithin.comp`: composition with arbitrary time
  bounds, given a bound on the length of the intermediate output. The composite
  runs within `T₂ (ℓ n) + 2 ℓ n + 2 + T₁ n` steps;
* `fixed_poly_arith`: the arithmetic that turns this bound into `C * (n ^ k + 1)`.

This is a closure property of the machine model only. It says nothing about whether
the classes of the problem statement differ.
-/

open Turing Computability StateTransition Function OMA.S_opg_p_vs_np

namespace R6H3

/-! ### Generic facts about iterating a step function -/

/-- If `emb` commutes with one step, it commutes with any number of steps. -/
theorem iterate_map {α β : Type*} (f : α → Option α) (g : β → Option β) (emb : α → β)
    (h : ∀ a, g (emb a) = (f a).map emb) (n : ℕ) (o : Option α) :
    (flip bind g)^[n] (o.map emb) = ((flip bind f)^[n] o).map emb := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply]
    have : flip bind g (o.map emb) = (flip bind f o).map emb := by
      cases o with
      | none => rfl
      | some a => exact h a
    rw [this, ih]

/-! ### Initial and halting configurations in explicit form -/

theorem initList_eq (M : FinTM2) (l : List (M.Γ M.k₀)) :
    initList M l = ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ l⟩ := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp
  · simp [h]
/-! ### Chaining runs of a step function -/

/-- `b` is reached from `a` in exactly `n` steps. -/
def Reach {α : Type} (f : α → Option α) (n : ℕ) (a b : α) : Prop :=
  (flip bind f)^[n] (some a) = some b

theorem Reach.refl {α : Type} (f : α → Option α) (a : α) : Reach f 0 a a := rfl

theorem Reach.trans {α : Type} {f : α → Option α} {m k : ℕ} {a b c : α}
    (h₁ : Reach f m a b) (h₂ : Reach f k b c) : Reach f (m + k) a c := by
  unfold Reach at *
  rw [Nat.add_comm, iterate_add_apply, h₁]
  exact h₂

theorem Reach.head {α : Type} {f : α → Option α} {n : ℕ} {a b c : α}
    (h₁ : f a = some b) (h₂ : Reach f n b c) : Reach f (n + 1) a c := by
  unfold Reach at *
  rw [iterate_succ_apply]
  have : flip bind f (some a) = some b := h₁
  rw [this]
  exact h₂

theorem Reach.single {α : Type} {f : α → Option α} {a b : α}
    (h : f a = some b) : Reach f 1 a b := h
/-! ### Partial simulations -/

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

section Comp

/-! ## Sequential composition of two machines -/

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

theorem map_trans {A B C : Type} (e₁ : A ≃ B) (e₂ : C ≃ B) (l : List B) :
    (l.map e₁.invFun).map (fun x => e₂.invFun (e₁ x)) = l.map e₂.invFun := by
  rw [List.map_map]
  congr 1
  funext x
  simp
end Comp

section Within

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ} {T T' T₁ T₂ : ℕ → ℕ}

/-- `f` is computed by a machine that halts within `T n` steps on every input
whose encoding has length `n`. -/
def ComputesWithin (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) (T : ℕ → ℕ) : Prop :=
  ∃ M : TM2ComputableInTime ea eb f, ∀ n, M.time n ≤ T n

theorem ComputesWithin.of_poly (h : TM2ComputableInPolyTime ea eb f) :
    ComputesWithin ea eb f (fun n => h.time.eval n) :=
  ⟨h.toTM2ComputableInTime, fun _ => le_rfl⟩

theorem ComputesWithin.mono (h : ComputesWithin ea eb f T) (hT : ∀ n, T n ≤ T' n) :
    ComputesWithin ea eb f T' := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun n => le_trans (hM n) (hT n)⟩

theorem ComputesWithin.congr {f' : α → β} (h : ComputesWithin ea eb f T) (hf : ∀ a, f a = f' a) :
    ComputesWithin ea eb f' T := by
  have e : f = f' := funext hf
  rw [← e]
  exact h

/-- Sequential composition with arbitrary time bounds: if the encoded output
of `f` has length at most `ℓ n` on inputs of length `n` and `T₂` is monotone,
the composite runs within `T₂ (ℓ n) + 2 ℓ n + 2 + T₁ n` steps. -/
theorem ComputesWithin.comp (hf : ComputesWithin ea eb f T₁) (hg : ComputesWithin eb ec g T₂)
    (hT₂ : Monotone T₂) (ℓ : ℕ → ℕ) (hℓ : ∀ a, (eb (f a)).length ≤ ℓ (ea a).length) :
    ComputesWithin ea ec (g ∘ f) (fun n => T₂ (ℓ n) + (1 + (ℓ n + (1 + (ℓ n + T₁ n))))) := by
  obtain ⟨M₁, h₁⟩ := hf
  obtain ⟨M₂, h₂⟩ := hg
  refine ⟨{ tm := compTM M₁.tm M₂.tm (fun x => M₂.inputAlphabet.invFun (M₁.outputAlphabet x))
            inputAlphabet := M₁.inputAlphabet
            outputAlphabet := M₂.outputAlphabet
            time := fun n => T₂ (ℓ n) + (1 + (ℓ n + (1 + (ℓ n + T₁ n))))
            outputsFun := fun a =>
              ⟨⟨_, comp_run _ _ _ _ (map_trans M₁.outputAlphabet M₂.inputAlphabet _) _ _ _
                (M₁.outputsFun a).evals_in_steps (M₂.outputsFun (f a)).evals_in_steps⟩, ?_⟩ },
    fun n => le_rfl⟩
  have a₁ := le_trans (M₁.outputsFun a).steps_le_m (h₁ _)
  have a₂ := le_trans (le_trans (M₂.outputsFun (f a)).steps_le_m (h₂ _)) (hT₂ (hℓ a))
  have a₃ := hℓ a
  simp only [List.length_map]
  omega

end Within

/-! ## The arithmetic of the time bound -/

theorem succ_pow_le (n k : ℕ) : (n + 1) ^ k ≤ 2 ^ k * (n ^ k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.zero_add, Nat.one_pow]
    exact Nat.le_trans Nat.one_le_two_pow (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have h₁ : n + 1 ≤ 2 * n := by omega
    have h₂ : (n + 1) ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left h₁ k
    rw [Nat.mul_pow] at h₂
    exact Nat.le_trans h₂ (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem fixed_poly_arith (a b k n : ℕ) (hk : 1 ≤ k) :
    a * ((b * (n + 1)) ^ k + 1) + (1 + (b * (n + 1) + (1 + (b * (n + 1) + b * (n + 1))))) ≤
      (a * (b ^ k * 2 ^ k) + a + 2 + 3 * b) * (n ^ k + 1) := by
  have h₀ : n ≤ n ^ k := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · calc n = n ^ 1 := (Nat.pow_one n).symm
        _ ≤ n ^ k := Nat.pow_le_pow_right hn hk
  have h₁ : (b * (n + 1)) ^ k ≤ b ^ k * 2 ^ k * (n ^ k + 1) := by
    rw [Nat.mul_pow, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (succ_pow_le n k)
  have h₂ : a * ((b * (n + 1)) ^ k + 1) ≤ a * (b ^ k * 2 ^ k) * (n ^ k + 1) + a := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _
  have h₃ : b * (n + 1) ≤ b * (n ^ k + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ h₀)
  have h₄ : (a * (b ^ k * 2 ^ k) + a + 2 + 3 * b) * (n ^ k + 1) =
      a * (b ^ k * 2 ^ k) * (n ^ k + 1) + a * (n ^ k + 1) + 2 * (n ^ k + 1) +
        3 * (b * (n ^ k + 1)) := by ring
  have h₅ : a ≤ a * (n ^ k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [h₄]
  omega

end R6H3

open R6H3 in
theorem OMA.solution : OMA.R_opg_p_vs_np_R6.H3 := by
  rintro D f a b k hk ⟨cD, hD⟩ ⟨cf, hf⟩ hlen
  have hF : ComputesWithin (id : List Bool → List Bool) (id : List Bool → List Bool) f
      (fun n => b * (n + 1)) := ⟨cf, hf⟩
  have hG : ComputesWithin (id : List Bool → List Bool) encodeBool D
      (fun n => a * (n ^ k + 1)) := ⟨cD, hD⟩
  have hmono : Monotone (fun n : ℕ => a * (n ^ k + 1)) := fun m n h =>
    Nat.mul_le_mul_left a (Nat.succ_le_succ (Nat.pow_le_pow_left h k))
  obtain ⟨M, hM⟩ := hF.comp hG hmono (fun n => b * (n + 1)) hlen
  exact ⟨a * (b ^ k * 2 ^ k) + a + 2 + 3 * b, M,
    fun n => Nat.le_trans (hM n) (fixed_poly_arith a b k n hk)⟩
