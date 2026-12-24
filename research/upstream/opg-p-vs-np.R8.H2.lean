import OMAReductions.R_opg_p_vs_np_R8

-- Problem: opg-p-vs-np, step R8.H2
-- Credit: @DothWalrus

/-!
# Step R8.H2: padding with a linear exponent followed by a polynomial-time decider

For a constant `c` and a polynomial-time decider `D`, the function
`x ↦ D (encodeBitsWithEnd x ++ true ^ (2 ^ (c |x| + c)))` is computed by a multi-stack
machine within `2 ^ (C n + C)` steps for some constant `C`.

The machine is a sequential composition of four machines, for the polynomial
`p = c X + c`.

1. `padPoly`: `x ↦ none ^ p(|x|) ++ x.map some`. Built by Horner induction on `p`
   from a finite-state transducer (tagging the letters, or prepending a constant
   number of marks) and the machine `mulNMachine`, which multiplies the number of
   leading marks by the length of the rest of the input.
2. `pdMachine`: a unary counter starts at one and is doubled once for every mark
   read; the other letters are kept and written first. This turns the output of
   stage 1 into `x.map some ++ none ^ (2 ^ p(|x|))`.
3. The finite-state transducer `finδ`, which writes
   `encodeBitsWithEnd x ++ true ^ (2 ^ p(|x|))`.
4. The given polynomial-time machine for `D`.

Tools, all proved in this file:
* `compTM` and `comp_run`: sequential composition of two `FinTM2` machines (run the
  first, move its output to a scratch stack while translating the alphabet, move
  the scratch stack to the input stack of the second, run the second), with the
  exact step count;
* `ComputesWithin` and `ComputesWithin.comp`: composition with arbitrary time
  bounds, given a bound on the length of the intermediate output;
* `trTM` and `transducerComputable`: every deterministic finite-state transducer
  is computed in linear time;
* `ExpLin T`, meaning `T n ≤ 2 ^ (C n + C)` for some constant `C`, which is closed
  under sums, products, powers and substitution into a polynomial. In particular
  every polynomial in `n` and every polynomial in `2 ^ (c n + c)` is of this form,
  which is why the exponent of the final bound stays linear.

The construction is a padding argument only. It says nothing about whether the
classes of the problem statement differ.
-/

open Turing Computability StateTransition Function OMA.S_opg_p_vs_np

namespace R8H2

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

/-- Polynomials with natural-number coefficients are monotone. -/
theorem eval_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial k a =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h k)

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


/-! ## Finite-state transducers -/

/-- Output of a deterministic finite-state transducer with transition/output
function `δ` and end-of-input output `fin`, started in state `s`. -/
def trRun {A B S : Type} (δ : S → A → S × List B) (fin : S → List B) : S → List A → List B
  | s, [] => fin s
  | s, a :: l => (δ s a).2 ++ trRun δ fin (δ s a).1 l
section Transducer


/-- The three stacks of the transducer machine. -/
inductive TrK
  | inp | scr | out
  deriving DecidableEq

instance : Fintype TrK :=
  ⟨{.inp, .scr, .out}, fun k => by cases k <;> simp⟩

/-- The three phases of the transducer machine. -/
inductive TrL
  | read | emit | move
  deriving DecidableEq

instance : Fintype TrL :=
  ⟨{.read, .emit, .move}, fun k => by cases k <;> simp⟩

/-- Scratch symbols: letter number `i` of the emission of state `s` on `o`. -/
abbrev TrI (A S : Type) (c : ℕ) : Type := S × Option A × Fin (c + 1)

/-- Stack alphabets. -/
abbrev trΓ (A B S : Type) (c : ℕ) : TrK → Type
  | .inp => A
  | .scr => TrI A S c
  | .out => B

/-- Internal states: transducer state, last input letter, emission counter,
last scratch symbol. -/
abbrev Trσ (A S : Type) (c : ℕ) : Type := S × Option A × Fin (c + 1) × Option (TrI A S c)

variable {A B S : Type} (δ : S → A → S × List B) (fin : S → List B) (s₀ : S) (c : ℕ)

/-- The emission of state `s` on input letter `o` (`none` is end of input). -/
def trEm (s : S) : Option A → List B
  | some a => (δ s a).2
  | none => fin s

/-- The next state. -/
def trNx (s : S) : Option A → S
  | some a => (δ s a).1
  | none => s

/-- The output letter denoted by a scratch symbol. -/
def trDec (x : TrI A S c) : Option B := (trEm δ fin x.1 x.2.1)[x.2.2.val]?

/-- The program. -/
noncomputable def trProg : TrL → TM2.Stmt (trΓ A B S c) TrL (Trσ A S c)
  | .read =>
    .pop .inp (fun v (o : Option A) => (v.1, o, 0, v.2.2.2)) (.goto fun _ => .emit)
  | .emit =>
    .branch (fun v => decide (v.2.2.1.val < (trEm δ fin v.1 v.2.1).length))
      (.push .scr (fun v => (v.1, v.2.1, v.2.2.1))
        (.load (fun v => (v.1, v.2.1, v.2.2.1 + 1, v.2.2.2)) (.goto fun _ => .emit)))
      (.branch (fun v => v.2.1.isNone) (.goto fun _ => .move)
        (.load (fun v => (trNx δ v.1 v.2.1, none, 0, v.2.2.2)) (.goto fun _ => .read)))
  | .move =>
    .pop .scr (fun v (o : Option (TrI A S c)) => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isNone) (.load (fun _ => (s₀, none, 0, none)) .halt)
        (pushOpt (Γ := trΓ A B S c) .out (fun v => v.2.2.2.bind (trDec δ fin c))
          (.goto fun _ => .move)))

/-- The transducer machine. -/
noncomputable def trTM [Fintype A] [Fintype S] : FinTM2 where
  K := TrK
  k₀ := .inp
  k₁ := .out
  Γ := trΓ A B S c
  Λ := TrL
  main := .read
  σ := Trσ A S c
  initialState := (s₀, none, 0, none)
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := trProg δ fin s₀ c

/-- The three stacks, given their contents. -/
def trStk (i : List A) (L : List (TrI A S c)) (o : List B) : ∀ k, List (trΓ A B S c k)
  | .inp => i
  | .scr => L
  | .out => o

theorem trStk_inp (i i' : List A) (L : List (TrI A S c)) (o : List B) :
    update (trStk c i L o) .inp i' = trStk c i' L o := by
  funext k
  cases k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem trStk_scr (i : List A) (L L' : List (TrI A S c)) (o : List B) :
    update (trStk c i L o) .scr L' = trStk c i L' o := by
  funext k
  cases k
  · exact update_of_ne (by simp) ..
  · exact update_self ..
  · exact update_of_ne (by simp) ..

theorem trStk_out (i : List A) (L : List (TrI A S c)) (o o' : List B) :
    update (trStk c i L o) .out o' = trStk c i L o' := by
  funext k
  cases k
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · exact update_self ..

/-! ### Single steps -/

section Steps

variable (s : S) (o : Option A) (i : Fin (c + 1)) (r : Option (TrI A S c))
  (inp : List A) (L : List (TrI A S c)) (out : List B)

theorem tr_step_read :
    TM2.step (trProg δ fin s₀ c) ⟨some .read, (s, o, i, r), trStk c inp L out⟩ =
      some ⟨some .emit, (s, inp.head?, 0, r), trStk c inp.tail L out⟩ := by
  simp [trProg, trStk, trStk_inp]

theorem tr_step_emit_push (h : i.val < (trEm δ fin s o).length) :
    TM2.step (trProg δ fin s₀ c) ⟨some .emit, (s, o, i, r), trStk c inp L out⟩ =
      some ⟨some .emit, (s, o, i + 1, r), trStk c inp ((s, o, i) :: L) out⟩ := by
  simp [trProg, trStk, trStk_scr, h]

theorem tr_step_emit_next (a : A) (h : ¬ i.val < (trEm δ fin s (some a)).length) :
    TM2.step (trProg δ fin s₀ c) ⟨some .emit, (s, some a, i, r), trStk c inp L out⟩ =
      some ⟨some .read, ((δ s a).1, none, 0, r), trStk c inp L out⟩ := by
  simp [trProg, h, trNx]

theorem tr_step_emit_end (h : ¬ i.val < (trEm δ fin s none).length) :
    TM2.step (trProg δ fin s₀ c) ⟨some .emit, (s, none, i, r), trStk c inp L out⟩ =
      some ⟨some .move, (s, none, i, r), trStk c inp L out⟩ := by
  simp [trProg, h]

theorem tr_step_move_cons (x : TrI A S c) (b : B) (h : trDec δ fin c x = some b) :
    TM2.step (trProg δ fin s₀ c) ⟨some .move, (s, o, i, r), trStk c inp (x :: L) out⟩ =
      some ⟨some .move, (s, o, i, some x), trStk c inp L (b :: out)⟩ := by
  have e : TM2.step (trProg δ fin s₀ c) ⟨some .move, (s, o, i, r), trStk c inp (x :: L) out⟩ =
      some (TM2.stepAux (pushOpt (Γ := trΓ A B S c) (Λ := TrL) TrK.out
        (fun v : Trσ A S c => v.2.2.2.bind (trDec δ fin c)) (.goto fun _ => TrL.move))
        (s, o, i, some x) (trStk c inp L out)) := by
    simp [trProg, trStk, trStk_scr]
  rw [e, stepAux_pushOpt _ _ _ _ _ b (by simpa using h)]
  simp [trStk, trStk_out]

theorem tr_step_move_nil :
    TM2.step (trProg δ fin s₀ c) ⟨some .move, (s, o, i, r), trStk c inp [] out⟩ =
      some ⟨none, (s₀, none, 0, none), trStk c inp [] out⟩ := by
  simp [trProg, trStk, trStk_scr]

end Steps

/-! ### Loops -/

/-- The emission loop: push the remaining letters of the current emission. -/
theorem tr_emit_loop (hc : ∀ s o, (trEm δ fin s o).length ≤ c) (s : S) (o : Option A)
    (r : Option (TrI A S c)) (inp : List A) (out : List B) (m : ℕ) :
    ∀ (i : Fin (c + 1)) (L : List (TrI A S c)) (bs : List B),
      i.val + m = (trEm δ fin s o).length → L.map (trDec δ fin c) = bs.map some →
      ∃ (i' : Fin (c + 1)) (L' : List (TrI A S c)),
        Reach (TM2.step (trProg δ fin s₀ c)) m
          ⟨some .emit, (s, o, i, r), trStk c inp L out⟩
          ⟨some .emit, (s, o, i', r), trStk c inp L' out⟩ ∧
        ¬ i'.val < (trEm δ fin s o).length ∧
        L'.map (trDec δ fin c) =
          (((trEm δ fin s o).drop i.val).reverse ++ bs).map some := by
  induction m with
  | zero =>
    intro i L bs hi hL
    refine ⟨i, L, Reach.refl _ _, by omega, ?_⟩
    rw [List.drop_of_length_le (by omega)]
    simpa using hL
  | succ m ih =>
    intro i L bs hi hL
    have hlt : i.val < (trEm δ fin s o).length := by omega
    have hc' := hc s o
    have hv : (i + 1).val = i.val + 1 :=
      Fin.val_add_one_of_lt (Fin.lt_def.mpr (by simp [Fin.last]; omega))
    have hd : trDec δ fin c (s, o, i) = some ((trEm δ fin s o)[i.val]) := by
      simp [trDec, hlt]
    obtain ⟨i', L', hR, hi', hL'⟩ := ih (i + 1) ((s, o, i) :: L)
      ((trEm δ fin s o)[i.val] :: bs) (by omega) (by simp [hd, hL])
    refine ⟨i', L', ?_, hi', ?_⟩
    · have h := Reach.head (tr_step_emit_push δ fin s₀ c s o i r inp L out hlt) hR
      exact h
    · have hdr : ((trEm δ fin s o).drop i.val).reverse =
          ((trEm δ fin s o).drop (i.val + 1)).reverse ++ [(trEm δ fin s o)[i.val]] := by
        rw [List.drop_eq_getElem_cons hlt, List.reverse_cons]
      rw [hL', hv, hdr, List.append_assoc]
      rfl

/-- Reading the whole input. -/
theorem tr_read_loop (hc : ∀ s o, (trEm δ fin s o).length ≤ c) (r : Option (TrI A S c))
    (l : List A) :
    ∀ (s : S) (o : Option A) (i : Fin (c + 1)) (L : List (TrI A S c)) (bs : List B),
      L.map (trDec δ fin c) = bs.map some →
      ∃ (s' : S) (i' : Fin (c + 1)) (L' : List (TrI A S c)),
        Reach (TM2.step (trProg δ fin s₀ c)) ((trRun δ fin s l).length + 2 * l.length + 2)
          ⟨some .read, (s, o, i, r), trStk c l L ([] : List B)⟩
          ⟨some .move, (s', none, i', r), trStk c [] L' []⟩ ∧
        L'.map (trDec δ fin c) = ((trRun δ fin s l).reverse ++ bs).map some := by
  induction l with
  | nil =>
    intro s o i L bs hL
    obtain ⟨i', L', hR, hi', hL'⟩ := tr_emit_loop δ fin s₀ c hc s none r [] []
      (trEm δ fin s none).length 0 L bs (by simp) hL
    refine ⟨s, i', L', ?_, ?_⟩
    · have h := Reach.head (tr_step_read δ fin s₀ c s o i r [] L [])
        (hR.trans (Reach.single (tr_step_emit_end δ fin s₀ c s i' r [] L' [] hi')))
      have e : (trRun δ fin s ([] : List A)).length + 2 * ([] : List A).length + 2 =
          (trEm δ fin s none).length + 1 + 1 := rfl
      rw [e]
      exact h
    · simpa [trRun, trEm] using hL'
  | cons a l ih =>
    intro s o i L bs hL
    obtain ⟨i₁, L₁, hR₁, hi₁, hL₁⟩ := tr_emit_loop δ fin s₀ c hc s (some a) r l []
      (trEm δ fin s (some a)).length 0 L bs (by simp) hL
    obtain ⟨s', i', L', hR₂, hL'⟩ := ih (δ s a).1 none 0 L₁ _ hL₁
    refine ⟨s', i', L', ?_, ?_⟩
    · have h := Reach.head (tr_step_read δ fin s₀ c s o i r (a :: l) L [])
        ((hR₁.trans (Reach.single (tr_step_emit_next δ fin s₀ c s i₁ r l L₁ [] a hi₁))).trans
          hR₂)
      have e : (trRun δ fin s (a :: l)).length + 2 * (a :: l).length + 2 =
          (trEm δ fin s (some a)).length + 1 +
            ((trRun δ fin (δ s a).1 l).length + 2 * l.length + 2) + 1 := by
        simp only [trRun, trEm, List.length_append, List.length_cons]
        omega
      rw [e]
      exact h
    · rw [hL']
      simp [trRun, trEm]

/-- Moving the scratch stack to the output stack. -/
theorem tr_move_loop (s : S) (o : Option A) (i : Fin (c + 1)) (inp : List A)
    (L : List (TrI A S c)) :
    ∀ (r : Option (TrI A S c)) (bs out : List B), L.map (trDec δ fin c) = bs.map some →
      ∃ r', Reach (TM2.step (trProg δ fin s₀ c)) L.length
        ⟨some .move, (s, o, i, r), trStk c inp L out⟩
        ⟨some .move, (s, o, i, r'), trStk c inp [] (bs.reverse ++ out)⟩ := by
  induction L with
  | nil =>
    intro r bs out hL
    cases bs with
    | nil => exact ⟨r, Reach.refl _ _⟩
    | cons b bs => simp at hL
  | cons x L ih =>
    intro r bs out hL
    cases bs with
    | nil => simp at hL
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨r', hR⟩ := ih (some x) bs (b :: out) hL.2
      refine ⟨r', ?_⟩
      have h := Reach.head (tr_step_move_cons δ fin s₀ c s o i r inp L out x b hL.1) hR
      simpa using h

/-! ### The whole run -/

theorem tr_initList [Fintype A] [Fintype S] (l : List A) :
    initList (trTM δ fin s₀ c) l =
      ⟨some TrL.read, (s₀, none, 0, none), trStk c l [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem tr_haltList [Fintype A] [Fintype S] (out : List B) :
    haltList (trTM δ fin s₀ c) out =
      ⟨none, (s₀, none, 0, none), trStk c [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem tr_run [Fintype A] [Fintype S] (hc : ∀ s o, (trEm δ fin s o).length ≤ c)
    (l : List A) :
    (flip bind (trTM δ fin s₀ c).step)^[2 * (trRun δ fin s₀ l).length + 2 * l.length + 3]
        (some (initList (trTM δ fin s₀ c) l)) =
      some (haltList (trTM δ fin s₀ c) (trRun δ fin s₀ l)) := by
  have hh := tr_haltList δ fin s₀ c (trRun δ fin s₀ l)
  rw [tr_initList]
  obtain ⟨s', i', L', hR₁, hL'⟩ := tr_read_loop δ fin s₀ c hc none l s₀ none 0 [] [] rfl
  rw [List.append_nil] at hL'
  obtain ⟨r', hR₂⟩ := tr_move_loop δ fin s₀ c s' none i' [] L' none _ [] hL'
  have hlen : L'.length = (trRun δ fin s₀ l).length := by
    have := congrArg List.length hL'
    simpa using this
  rw [List.reverse_reverse, List.append_nil, hlen] at hR₂
  have key := (hR₁.trans hR₂).trans
    (Reach.single (tr_step_move_nil δ fin s₀ c s' none i' r' [] (trRun δ fin s₀ l)))
  have e : 2 * (trRun δ fin s₀ l).length + 2 * l.length + 3 =
      (trRun δ fin s₀ l).length + 2 * l.length + 2 + (trRun δ fin s₀ l).length + 1 := by
    omega
  rw [e]
  have key' : (flip bind (TM2.step (trProg δ fin s₀ c)))^[_] (some _) = some _ := key
  exact key'.trans (congrArg some hh.symm)

theorem tr_out_length (hc : ∀ s o, (trEm δ fin s o).length ≤ c) (l : List A) :
    ∀ s, (trRun δ fin s l).length ≤ c * (l.length + 1) := by
  induction l with
  | nil =>
    intro s
    have := hc s none
    simpa [trRun, trEm] using this
  | cons a l ih =>
    intro s
    have h₁ := hc s (some a)
    have h₂ := ih (δ s a).1
    simp only [trRun, List.length_append, List.length_cons]
    simp only [trEm] at h₁
    have : c * (l.length + 1 + 1) = c * (l.length + 1) + c := by rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The emission bound: the longest emission. -/
noncomputable def trC [Fintype A] [Fintype S] : ℕ :=
  Finset.univ.sup fun p : S × Option A => (trEm δ fin p.1 p.2).length

theorem trC_spec [Fintype A] [Fintype S] (s : S) (o : Option A) :
    (trEm δ fin s o).length ≤ trC δ fin :=
  Finset.le_sup (f := fun p : S × Option A => (trEm δ fin p.1 p.2).length)
    (Finset.mem_univ (s, o))

theorem tr_time (c n m : ℕ) (h : m ≤ c * (n + 1)) :
    2 * m + 2 * n + 3 ≤
      (Polynomial.C (2 + 2 * c) * Polynomial.X + Polynomial.C (3 + 2 * c) :
        Polynomial ℕ).eval n := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have : c * (n + 1) = c * n + c := by rw [Nat.mul_add, Nat.mul_one]
  have h₂ : (2 + 2 * c) * n = 2 * n + 2 * (c * n) := by rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem tr_outputs [Fintype A] [Fintype S] (l : List A) :
    Nonempty (TM2OutputsInTime (trTM δ fin s₀ (trC δ fin)) l (some (trRun δ fin s₀ l))
      ((Polynomial.C (2 + 2 * trC δ fin) * Polynomial.X + Polynomial.C (3 + 2 * trC δ fin) :
        Polynomial ℕ).eval l.length)) :=
  ⟨⟨⟨_, tr_run δ fin s₀ (trC δ fin) (trC_spec δ fin) l⟩,
    tr_time _ _ _ (tr_out_length δ fin (trC δ fin) (trC_spec δ fin) l s₀)⟩⟩

theorem tr_outputs' {α : Type} [Fintype A] [Fintype S] (ea : α → List A) (a : α) :
    Nonempty (TM2OutputsInTime (trTM δ fin s₀ (trC δ fin))
      (List.map (Equiv.refl A).invFun (ea a))
      (some (List.map (Equiv.refl B).invFun (id (trRun δ fin s₀ (ea a)))))
      ((Polynomial.C (2 + 2 * trC δ fin) * Polynomial.X + Polynomial.C (3 + 2 * trC δ fin) :
        Polynomial ℕ).eval (ea a).length)) := by
  have e1 : List.map (Equiv.refl A).invFun (ea a) = ea a := by simp
  have e2 : List.map (Equiv.refl B).invFun (id (trRun δ fin s₀ (ea a))) =
      trRun δ fin s₀ (ea a) := by simp
  have h := (tr_outputs δ fin s₀ (ea a)).some
  exact ⟨e1.symm ▸ e2.symm ▸ h⟩

end Transducer

/-- A function computed by a deterministic finite-state transducer is
computable in polynomial (linear) time. -/
noncomputable def transducerComputable {α A B S : Type} [Fintype A] [Fintype S] (ea : α → List A)
    (δ : S → A → S × List B) (fin : S → List B) (s₀ : S) :
    TM2ComputableInPolyTime ea (id : List B → List B) (fun a => trRun δ fin s₀ (ea a)) where
  tm := trTM δ fin s₀ (trC δ fin)
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl B
  time := Polynomial.C (2 + 2 * trC δ fin) * Polynomial.X + Polynomial.C (3 + 2 * trC δ fin)
  outputsFun a := (tr_outputs' δ fin s₀ ea a).some
/-! ### Transducers within linear time -/

/-- A transducer is computed in linear time, with an explicit time function. -/
theorem trComputes {α A B S : Type} [Fintype A] [Fintype S] (ea : α → List A)
    (δ : S → A → S × List B) (fin : S → List B) (s₀ : S) :
    ComputesWithin ea (id : List B → List B) (fun a => trRun δ fin s₀ (ea a))
      (fun n => (2 + 2 * trC δ fin) * n + (3 + 2 * trC δ fin)) :=
  (ComputesWithin.of_poly (transducerComputable ea δ fin s₀)).mono
    (fun n => by simp [transducerComputable])

theorem lin_time_mono (c d : ℕ) : Monotone (fun n : ℕ => c * n + d) := by
  intro a b h
  have := Nat.mul_le_mul_left c h
  show c * a + d ≤ c * b + d
  omega

/-! ## Functions bounded by two to a linear function -/

/-- Bounded by `2 ^ (C * n + C)` for some constant `C`. -/
def ExpLin (T : ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ n, T n ≤ 2 ^ (C * n + C)

theorem expLin_of_le {T T' : ℕ → ℕ} (h : ExpLin T) (hT : ∀ n, T' n ≤ T n) : ExpLin T' := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, fun n => le_trans (hT n) (hq n)⟩

theorem expLin_const (c : ℕ) : ExpLin (fun _ => c) :=
  ⟨c, fun n => le_trans (le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩

theorem expLin_id : ExpLin (fun n => n) :=
  ⟨1, fun n => le_trans (le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by norm_num) (by
      show n ≤ 1 * n + 1
      omega))⟩

/-- Two to a linear function. -/
theorem expLin_two_pow_lin (c d : ℕ) : ExpLin (fun n => 2 ^ (c * n + d)) :=
  ⟨c + d, fun n => Nat.pow_le_pow_right (by norm_num) (by
    rw [Nat.add_mul]
    omega)⟩

theorem expLin_add {T T' : ℕ → ℕ} (h : ExpLin T) (h' : ExpLin T') :
    ExpLin (fun n => T n + T' n) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  refine ⟨q + q' + 1, fun n => ?_⟩
  have a₁ : 2 ^ (q * n + q) ≤ 2 ^ ((q + q') * n + (q + q')) :=
    Nat.pow_le_pow_right (by norm_num) (by
      rw [Nat.add_mul]
      omega)
  have a₂ : 2 ^ (q' * n + q') ≤ 2 ^ ((q + q') * n + (q + q')) :=
    Nat.pow_le_pow_right (by norm_num) (by
      rw [Nat.add_mul]
      omega)
  have a₃ := hq n
  have a₄ := hq' n
  have a₅ : 2 ^ ((q + q') * n + (q + q')) * 2 ≤ 2 ^ ((q + q' + 1) * n + (q + q' + 1)) := by
    rw [← pow_succ]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [Nat.add_mul (q + q') 1 n]
    omega
  show T n + T' n ≤ 2 ^ ((q + q' + 1) * n + (q + q' + 1))
  omega

theorem expLin_mul {T T' : ℕ → ℕ} (h : ExpLin T) (h' : ExpLin T') :
    ExpLin (fun n => T n * T' n) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  refine ⟨q + q', fun n => ?_⟩
  have e : (q + q') * n + (q + q') = (q * n + q) + (q' * n + q') := by ring
  rw [e, pow_add]
  exact Nat.mul_le_mul (hq n) (hq' n)

theorem expLin_pow {T : ℕ → ℕ} (h : ExpLin T) (k : ℕ) : ExpLin (fun n => T n ^ k) := by
  induction k with
  | zero => exact expLin_of_le (expLin_const 1) (fun n => by rw [pow_zero])
  | succ k ih => exact expLin_of_le (expLin_mul ih h) (fun n => by rw [pow_succ])

/-- A polynomial of a function bounded by `2 ^ (C n + C)` is bounded in the same way. -/
theorem expLin_eval (r : Polynomial ℕ) {T : ℕ → ℕ} (h : ExpLin T) :
    ExpLin (fun n => r.eval (T n)) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    exact expLin_of_le (expLin_add hp hq) (fun n => by rw [Polynomial.eval_add])
  | monomial k a =>
    exact expLin_of_le (expLin_mul (expLin_const a) (expLin_pow h k))
      (fun n => by rw [Polynomial.eval_monomial])

/-- Computed within `2 ^ (C n + C)` steps for some `C`. -/
def ExpComputes {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Prop :=
  ∃ T : ℕ → ℕ, ExpLin T ∧ ComputesWithin ea eb f T

/-- Sequential composition, when the intermediate length and the second time
bound at that length are bounded by `2 ^ (C n + C)`. -/
theorem expComputes_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ} {T₂ : ℕ → ℕ}
    (hf : ExpComputes ea eb f) (hg : ComputesWithin eb ec g T₂) (hT₂ : Monotone T₂)
    (ℓ : ℕ → ℕ) (hℓ : ∀ a, (eb (f a)).length ≤ ℓ (ea a).length) (hℓE : ExpLin ℓ)
    (hTE : ExpLin (fun n => T₂ (ℓ n))) : ExpComputes ea ec (g ∘ f) := by
  obtain ⟨T₁, hT₁, hf'⟩ := hf
  exact ⟨_, expLin_add hTE (expLin_add (expLin_const 1) (expLin_add hℓE
    (expLin_add (expLin_const 1) (expLin_add hℓE hT₁)))), hf'.comp hg hT₂ ℓ hℓ⟩

section Pad


/-! ### Multiplying a unary counter by the length of the rest of the input -/

/-- The five stacks of the multiplication machine. -/
inductive MulNStk
  | inp | acc | xs | prod | out
  deriving DecidableEq

instance : Fintype MulNStk :=
  ⟨{.inp, .acc, .xs, .prod, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the multiplication machine. -/
inductive MulNLbl
  | ld | mul | fwd | bwd | o1 | o2 | o3
  deriving DecidableEq

instance : Fintype MulNLbl :=
  ⟨{.ld, .mul, .fwd, .bwd, .o1, .o2, .o3}, fun k => by cases k <;> simp⟩

variable {A : Type}

/-- Number of leading `none`s. -/
def mulNLead : List (Option A) → ℕ
  | none :: l => mulNLead l + 1
  | _ => 0

/-- What follows the leading `none`s. -/
def mulNRest : List (Option A) → List (Option A)
  | none :: l => mulNRest l
  | l => l

/-- The function computed by the multiplication machine. -/
def mulNFun (y : List (Option A)) : List (Option A) :=
  List.replicate (mulNLead y * (mulNRest y).length) none ++ mulNRest y

/-- Is the top of a stack a `none` letter? -/
def mulNIsMark : Option (Option A) → Bool
  | some none => true
  | _ => false

theorem mulN_split (y : List (Option A)) :
    y = List.replicate (mulNLead y) none ++ mulNRest y := by
  induction y with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none =>
      show none :: l = List.replicate (mulNLead l + 1) none ++ mulNRest l
      rw [List.replicate_succ, List.cons_append, ← ih]
    | some a => rfl

theorem mulN_rest_head (y : List (Option A)) : mulNIsMark (mulNRest y).head? = false := by
  induction y with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => exact ih
    | some a => rfl

theorem mulNLead_pad (v : ℕ) (x : List A) :
    mulNLead (List.replicate v none ++ x.map some) = v := by
  induction v with
  | zero => cases x <;> rfl
  | succ v ih =>
    show mulNLead (List.replicate v none ++ x.map some) + 1 = v + 1
    rw [ih]

theorem mulNRest_pad (v : ℕ) (x : List A) :
    mulNRest (List.replicate v none ++ x.map some) = x.map some := by
  induction v with
  | zero => cases x <;> rfl
  | succ v ih => exact ih

theorem mulNFun_pad (v : ℕ) (x : List A) :
    mulNFun (List.replicate v none ++ x.map some) =
      List.replicate (v * x.length) none ++ x.map some := by
  unfold mulNFun
  rw [mulNLead_pad, mulNRest_pad, List.length_map]

/-- The program. The internal state is the last symbol read (if any). -/
def mulNProg (A : Type) :
    MulNLbl → TM2.Stmt (fun _ : MulNStk => Option A) MulNLbl (Option (Option A))
  | .ld =>
    .peek .inp (fun _ o => o)
      (.branch (fun s => mulNIsMark s)
        (.pop .inp (fun s _ => s) (.push .acc (fun _ => none) (.goto fun _ => .ld)))
        (.goto fun _ => .mul))
  | .mul =>
    .pop .acc (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .o1) (.goto fun _ => .fwd))
  | .fwd =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .bwd)
        (.push .xs (fun s => s.getD none) (.push .prod (fun _ => none) (.goto fun _ => .fwd))))
  | .bwd =>
    .pop .xs (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .mul)
        (.push .inp (fun s => s.getD none) (.goto fun _ => .bwd)))
  | .o1 =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .o2)
        (.push .xs (fun s => s.getD none) (.goto fun _ => .o1)))
  | .o2 =>
    .pop .xs (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .o3)
        (.push .out (fun s => s.getD none) (.goto fun _ => .o2)))
  | .o3 =>
    .pop .prod (fun _ o => o)
      (.branch (fun s => s.isNone) (.load (fun _ => none) .halt)
        (.push .out (fun _ => none) (.goto fun _ => .o3)))

/-- The multiplication machine. -/
noncomputable def mulNMachine (A : Type) [Fintype A] : FinTM2 where
  K := MulNStk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option A
  Λ := MulNLbl
  main := .ld
  σ := Option (Option A)
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Option A))
  m := mulNProg A

/-- The five stacks, given their contents. -/
def mulNStk (i a x p o : List (Option A)) : MulNStk → List (Option A)
  | .inp => i
  | .acc => a
  | .xs => x
  | .prod => p
  | .out => o

theorem mulN_upd_inp (i i' a x p o : List (Option A)) :
    update (mulNStk i a x p o) .inp i' = mulNStk i' a x p o := by
  funext k; cases k <;> simp [mulNStk]

theorem mulN_upd_acc (i a a' x p o : List (Option A)) :
    update (mulNStk i a x p o) .acc a' = mulNStk i a' x p o := by
  funext k; cases k <;> simp [mulNStk]

theorem mulN_upd_xs (i a x x' p o : List (Option A)) :
    update (mulNStk i a x p o) .xs x' = mulNStk i a x' p o := by
  funext k; cases k <;> simp [mulNStk]

theorem mulN_upd_prod (i a x p p' o : List (Option A)) :
    update (mulNStk i a x p o) .prod p' = mulNStk i a x p' o := by
  funext k; cases k <;> simp [mulNStk]

theorem mulN_upd_out (i a x p o o' : List (Option A)) :
    update (mulNStk i a x p o) .out o' = mulNStk i a x p o' := by
  funext k; cases k <;> simp [mulNStk]

/-! #### Single steps -/

section Steps

variable (s : Option (Option A)) (i a x p o : List (Option A))

theorem mulN_step_ld_mark :
    TM2.step (mulNProg A) ⟨some .ld, s, mulNStk (none :: i) a x p o⟩ =
      some ⟨some .ld, some none, mulNStk i (none :: a) x p o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_inp, mulN_upd_acc, mulNIsMark]

theorem mulN_step_ld_exit (h : mulNIsMark i.head? = false) :
    TM2.step (mulNProg A) ⟨some .ld, s, mulNStk i a x p o⟩ =
      some ⟨some .mul, i.head?, mulNStk i a x p o⟩ := by
  simp [mulNProg, mulNStk, h]

theorem mulN_step_mul_cons (c : Option A) :
    TM2.step (mulNProg A) ⟨some .mul, s, mulNStk i (c :: a) x p o⟩ =
      some ⟨some .fwd, some c, mulNStk i a x p o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_acc]

theorem mulN_step_mul_nil :
    TM2.step (mulNProg A) ⟨some .mul, s, mulNStk i [] x p o⟩ =
      some ⟨some .o1, none, mulNStk i [] x p o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_acc]

theorem mulN_step_fwd_cons (c : Option A) :
    TM2.step (mulNProg A) ⟨some .fwd, s, mulNStk (c :: i) a x p o⟩ =
      some ⟨some .fwd, some c, mulNStk i a (c :: x) (none :: p) o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_inp, mulN_upd_xs, mulN_upd_prod]

theorem mulN_step_fwd_nil :
    TM2.step (mulNProg A) ⟨some .fwd, s, mulNStk [] a x p o⟩ =
      some ⟨some .bwd, none, mulNStk [] a x p o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_inp]

theorem mulN_step_bwd_cons (c : Option A) :
    TM2.step (mulNProg A) ⟨some .bwd, s, mulNStk i a (c :: x) p o⟩ =
      some ⟨some .bwd, some c, mulNStk (c :: i) a x p o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_inp, mulN_upd_xs]

theorem mulN_step_bwd_nil :
    TM2.step (mulNProg A) ⟨some .bwd, s, mulNStk i a [] p o⟩ =
      some ⟨some .mul, none, mulNStk i a [] p o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_xs]

theorem mulN_step_o1_cons (c : Option A) :
    TM2.step (mulNProg A) ⟨some .o1, s, mulNStk (c :: i) a x p o⟩ =
      some ⟨some .o1, some c, mulNStk i a (c :: x) p o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_inp, mulN_upd_xs]

theorem mulN_step_o1_nil :
    TM2.step (mulNProg A) ⟨some .o1, s, mulNStk [] a x p o⟩ =
      some ⟨some .o2, none, mulNStk [] a x p o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_inp]

theorem mulN_step_o2_cons (c : Option A) :
    TM2.step (mulNProg A) ⟨some .o2, s, mulNStk i a (c :: x) p o⟩ =
      some ⟨some .o2, some c, mulNStk i a x p (c :: o)⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_xs, mulN_upd_out]

theorem mulN_step_o2_nil :
    TM2.step (mulNProg A) ⟨some .o2, s, mulNStk i a [] p o⟩ =
      some ⟨some .o3, none, mulNStk i a [] p o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_xs]

theorem mulN_step_o3_cons (c : Option A) :
    TM2.step (mulNProg A) ⟨some .o3, s, mulNStk i a x (c :: p) o⟩ =
      some ⟨some .o3, some c, mulNStk i a x p (none :: o)⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_prod, mulN_upd_out]

theorem mulN_step_o3_nil :
    TM2.step (mulNProg A) ⟨some .o3, s, mulNStk i a x [] o⟩ =
      some ⟨none, none, mulNStk i a x [] o⟩ := by
  simp [mulNProg, mulNStk, mulN_upd_prod]

end Steps

/-! #### Loops -/

theorem mulN_ld_loop (r x p o : List (Option A)) (v : ℕ) :
    ∀ (s : Option (Option A)) (a : List (Option A)), ∃ s',
      Reach (TM2.step (mulNProg A)) v
        ⟨some .ld, s, mulNStk (List.replicate v none ++ r) a x p o⟩
        ⟨some .ld, s', mulNStk r (List.replicate v none ++ a) x p o⟩ := by
  induction v with
  | zero => exact fun s a => ⟨s, Reach.refl _ _⟩
  | succ v ih =>
    intro s a
    obtain ⟨s', h⟩ := ih (some none) (none :: a)
    refine ⟨s', ?_⟩
    have h' := Reach.head (mulN_step_ld_mark s (List.replicate v none ++ r) a x p o) h
    have e : List.replicate v none ++ none :: a = List.replicate (v + 1) (none : Option A) ++ a := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e] at h'
    exact h'

theorem mulN_fwd_loop (a o : List (Option A)) (r : List (Option A)) :
    ∀ (s : Option (Option A)) (x p : List (Option A)), ∃ s',
      Reach (TM2.step (mulNProg A)) r.length
        ⟨some .fwd, s, mulNStk r a x p o⟩
        ⟨some .fwd, s', mulNStk [] a (r.reverse ++ x) (List.replicate r.length none ++ p) o⟩ := by
  induction r with
  | nil => exact fun s x p => ⟨s, Reach.refl _ _⟩
  | cons c r ih =>
    intro s x p
    obtain ⟨s', h⟩ := ih (some c) (c :: x) (none :: p)
    refine ⟨s', ?_⟩
    have h' := Reach.head (mulN_step_fwd_cons s r a x p o c) h
    have e : List.replicate r.length none ++ none :: p =
        List.replicate (c :: r).length (none : Option A) ++ p := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]; rfl
    rw [e] at h'
    simpa using h'

theorem mulN_bwd_loop (a p o : List (Option A)) (t : List (Option A)) :
    ∀ (s : Option (Option A)) (i : List (Option A)), ∃ s',
      Reach (TM2.step (mulNProg A)) t.length
        ⟨some .bwd, s, mulNStk i a t p o⟩
        ⟨some .bwd, s', mulNStk (t.reverse ++ i) a [] p o⟩ := by
  induction t with
  | nil => exact fun s i => ⟨s, Reach.refl _ _⟩
  | cons c t ih =>
    intro s i
    obtain ⟨s', h⟩ := ih (some c) (c :: i)
    refine ⟨s', ?_⟩
    have h' := Reach.head (mulN_step_bwd_cons s i a t p o c) h
    simpa using h'

/-- One round of the multiplication loop. -/
theorem mulN_round (s : Option (Option A)) (r a p o : List (Option A)) (c : Option A) :
    ∃ s', Reach (TM2.step (mulNProg A)) (2 * r.length + 3)
      ⟨some .mul, s, mulNStk r (c :: a) [] p o⟩
      ⟨some .mul, s', mulNStk r a [] (List.replicate r.length none ++ p) o⟩ := by
  have s₁ := mulN_step_mul_cons s r a [] p o c
  obtain ⟨s₂, h₂⟩ := mulN_fwd_loop a o r (some c) [] p
  rw [List.append_nil] at h₂
  have s₃ := mulN_step_fwd_nil s₂ a r.reverse (List.replicate r.length none ++ p) o
  obtain ⟨s₄, h₄⟩ := mulN_bwd_loop a (List.replicate r.length none ++ p) o r.reverse none []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₄
  have s₅ := mulN_step_bwd_nil s₄ r a (List.replicate r.length none ++ p) o
  have key := ((((Reach.single s₁).trans h₂).trans (Reach.single s₃)).trans h₄).trans
    (Reach.single s₅)
  have e : 1 + r.length + 1 + r.length + 1 = 2 * r.length + 3 := by omega
  rw [e] at key
  exact ⟨none, key⟩

theorem mulN_mul_loop (r o : List (Option A)) (a : List (Option A)) :
    ∀ (s : Option (Option A)) (p : List (Option A)), ∃ s',
      Reach (TM2.step (mulNProg A)) (a.length * (2 * r.length + 3))
        ⟨some .mul, s, mulNStk r a [] p o⟩
        ⟨some .mul, s', mulNStk r [] [] (List.replicate (a.length * r.length) none ++ p) o⟩ := by
  induction a with
  | nil =>
    intro s p
    refine ⟨s, ?_⟩
    simpa using Reach.refl (TM2.step (mulNProg A))
      (⟨some .mul, s, mulNStk r [] [] p o⟩ : TM2.Cfg _ _ _)
  | cons c a ih =>
    intro s p
    obtain ⟨s₁, h₁⟩ := mulN_round s r a p o c
    obtain ⟨s₂, h₂⟩ := ih s₁ (List.replicate r.length none ++ p)
    refine ⟨s₂, ?_⟩
    have key := h₁.trans h₂
    have e₁ : 2 * r.length + 3 + a.length * (2 * r.length + 3) =
        (c :: a).length * (2 * r.length + 3) := by
      rw [List.length_cons]
      ring
    have e₂ : List.replicate (a.length * r.length) none ++ (List.replicate r.length none ++ p) =
        List.replicate ((c :: a).length * r.length) (none : Option A) ++ p := by
      rw [List.length_cons, Nat.succ_mul, List.replicate_add, List.append_assoc]
    rw [e₁, e₂] at key
    exact key

theorem mulN_o1_loop (a p o : List (Option A)) (r : List (Option A)) :
    ∀ (s : Option (Option A)) (x : List (Option A)), ∃ s',
      Reach (TM2.step (mulNProg A)) r.length
        ⟨some .o1, s, mulNStk r a x p o⟩
        ⟨some .o1, s', mulNStk [] a (r.reverse ++ x) p o⟩ := by
  induction r with
  | nil => exact fun s x => ⟨s, Reach.refl _ _⟩
  | cons c r ih =>
    intro s x
    obtain ⟨s', h⟩ := ih (some c) (c :: x)
    refine ⟨s', ?_⟩
    have h' := Reach.head (mulN_step_o1_cons s r a x p o c) h
    simpa using h'

theorem mulN_o2_loop (i a p : List (Option A)) (t : List (Option A)) :
    ∀ (s : Option (Option A)) (o : List (Option A)), ∃ s',
      Reach (TM2.step (mulNProg A)) t.length
        ⟨some .o2, s, mulNStk i a t p o⟩
        ⟨some .o2, s', mulNStk i a [] p (t.reverse ++ o)⟩ := by
  induction t with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c t ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (c :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (mulN_step_o2_cons s i a t p o c) h
    simpa using h'

theorem mulN_o3_loop (i a x : List (Option A)) (t : List (Option A)) :
    ∀ (s : Option (Option A)) (o : List (Option A)), ∃ s',
      Reach (TM2.step (mulNProg A)) t.length
        ⟨some .o3, s, mulNStk i a x t o⟩
        ⟨some .o3, s', mulNStk i a x [] (List.replicate t.length none ++ o)⟩ := by
  induction t with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c t ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (none :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (mulN_step_o3_cons s i a x t o c) h
    have e : List.replicate t.length none ++ none :: o =
        List.replicate (c :: t).length (none : Option A) ++ o := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]; rfl
    rw [e] at h'
    exact h'

/-! #### The whole run -/

theorem mulN_initList [Fintype A] (l : List (Option A)) :
    initList (mulNMachine A) l = ⟨some MulNLbl.ld, none, mulNStk l [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem mulN_haltList [Fintype A] (out : List (Option A)) :
    haltList (mulNMachine A) out = ⟨none, none, mulNStk [] [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem mulN_time_arith (v n : ℕ) :
    v + 1 + v * (2 * n + 3) + 1 + n + 1 + n + 1 + v * n + 1 ≤
      3 * ((v + n) * (v + n)) + 4 * (v + n) + 5 := by
  have h : v * n ≤ (v + n) * (v + n) := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have e : v * (2 * n + 3) = 2 * (v * n) + 3 * v := by ring
  rw [e]
  omega

/-- The machine computes `mulNFun` within `3 N² + 4 N + 5` steps on inputs of
length `N`. -/
theorem mulN_run [Fintype A] (y : List (Option A)) :
    ∃ m ≤ 3 * (y.length * y.length) + 4 * y.length + 5,
      (flip bind (mulNMachine A).step)^[m] (some (initList (mulNMachine A) y)) =
        some (haltList (mulNMachine A) (mulNFun y)) := by
  rw [mulN_initList, mulN_haltList]
  have hy := mulN_split y
  have hr := mulN_rest_head y
  generalize mulNLead y = v at hy
  generalize hrr : mulNRest y = r at hy hr
  have hlen : y.length = v + r.length := by
    rw [hy, List.length_append, List.length_replicate]
  unfold mulNFun
  rw [hrr]
  have hv : mulNLead y = v := by
    rw [hy]
    clear hy hlen hrr
    induction v with
    | zero =>
      cases r with
      | nil => rfl
      | cons c r => cases c <;> simp_all [mulNLead, mulNIsMark]
    | succ v ih => exact congrArg (· + 1) ih
  rw [hv]
  obtain ⟨s₁, h₁⟩ := mulN_ld_loop r [] [] [] v none []
  rw [List.append_nil, ← hy] at h₁
  have t₁ := mulN_step_ld_exit s₁ r (List.replicate v none) [] [] [] hr
  obtain ⟨s₂, h₂⟩ := mulN_mul_loop r [] (List.replicate v none) r.head? []
  rw [List.length_replicate, List.append_nil] at h₂
  have t₂ := mulN_step_mul_nil s₂ r [] (List.replicate (v * r.length) none) []
  obtain ⟨s₃, h₃⟩ := mulN_o1_loop [] (List.replicate (v * r.length) none) [] r none []
  rw [List.append_nil] at h₃
  have t₃ := mulN_step_o1_nil s₃ [] r.reverse (List.replicate (v * r.length) none) []
  obtain ⟨s₄, h₄⟩ := mulN_o2_loop [] [] (List.replicate (v * r.length) none) r.reverse none []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₄
  have t₄ := mulN_step_o2_nil s₄ [] [] (List.replicate (v * r.length) none) r
  obtain ⟨s₅, h₅⟩ := mulN_o3_loop [] [] [] (List.replicate (v * r.length) none) none r
  rw [List.length_replicate] at h₅
  have t₅ := mulN_step_o3_nil s₅ [] [] [] (List.replicate (v * r.length) none ++ r)
  have key := ((((((((h₁.trans (Reach.single t₁)).trans h₂).trans (Reach.single t₂)).trans
    h₃).trans (Reach.single t₃)).trans h₄).trans (Reach.single t₄)).trans h₅).trans
    (Reach.single t₅)
  have key' : (flip bind (TM2.step (mulNProg A)))^[_] (some _) = some _ := key
  refine ⟨_, ?_, key'⟩
  rw [hlen]
  exact mulN_time_arith v r.length

theorem mulN_time_eval (N : ℕ) :
    (Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X +
      Polynomial.C 5 : Polynomial ℕ).eval N = 3 * (N * N) + 4 * N + 5 := by
  simp [pow_two]

/-- `mulNFun` is computable in polynomial time. -/
theorem mulNComputable (A : Type) [Fintype A] :
    Nonempty (TM2ComputableInPolyTime (id : List (Option A) → List (Option A))
      (id : List (Option A) → List (Option A)) mulNFun) := by
  refine ⟨{
    tm := mulNMachine A
    inputAlphabet := Equiv.refl (Option A)
    outputAlphabet := Equiv.refl (Option A)
    time := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun y => ?_ }⟩
  have h : Nonempty (TM2OutputsInTime (mulNMachine A) y (some (mulNFun y))
      (3 * (y.length * y.length) + 4 * y.length + 5)) := by
    obtain ⟨m, hm, hm'⟩ := mulN_run y
    exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
  have e1 : List.map (Equiv.refl (Option A)).invFun (id y) = y := by simp
  have e2 : List.map (Equiv.refl (Option A)).invFun (id (mulNFun y)) = mulNFun y := by simp
  rw [mulN_time_eval]
  exact e1.symm ▸ e2.symm ▸ h.some

/-! ### Transducers for `map some` and for prepending marks -/

theorem pad_trRun_some (x : List A) :
    trRun (fun (s : Unit) (a : A) => (s, [some a])) (fun _ => []) () x = x.map some := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    show [some a] ++ trRun _ _ () l = _
    rw [ih]
    rfl

/-- Transducer prepending `a` marks: the state says whether they were emitted. -/
def padPre (a : ℕ) (s : Bool) (b : Option A) : Bool × List (Option A) :=
  (true, if s then [b] else List.replicate a none ++ [b])

/-- End-of-input output of `padPre`. -/
def padPreFin (a : ℕ) (s : Bool) : List (Option A) :=
  if s then [] else List.replicate a none

theorem pad_trRun_pre_true (a : ℕ) (y : List (Option A)) :
    trRun (padPre a) (padPreFin a) true y = y := by
  induction y with
  | nil => rfl
  | cons b l ih =>
    show [b] ++ trRun (padPre a) (padPreFin a) true l = _
    rw [ih]
    rfl

theorem pad_trRun_pre (a : ℕ) (y : List (Option A)) :
    trRun (padPre a) (padPreFin a) false y = List.replicate a none ++ y := by
  cases y with
  | nil => simp [trRun, padPreFin]
  | cons b l =>
    show (List.replicate a none ++ [b]) ++ trRun (padPre a) (padPreFin a) true l = _
    rw [pad_trRun_pre_true]
    simp

/-! ### Padding by a polynomial -/

/-- The polynomial padding: `none ^ p(|x|)` followed by the tagged input. -/
def padF (p : Polynomial ℕ) (x : List Bool) : List (Option Bool) :=
  List.replicate (p.eval x.length) none ++ x.map some

theorem padF_length (p : Polynomial ℕ) (x : List Bool) :
    (padF p x).length = p.eval x.length + x.length := by
  simp [padF]

theorem expComputes_of_lin {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    {c d : ℕ} (h : ComputesWithin ea eb f (fun n => c * n + d)) : ExpComputes ea eb f :=
  ⟨_, expLin_add (expLin_mul (expLin_const c) expLin_id) (expLin_const d), h⟩

/-- For every polynomial `P`, the map `x ↦ none ^ P(|x|) ++ x` (with the
letters of `x` tagged `some`) is computable within `2 ^ (C n + C)` steps. -/
theorem padPoly (P : Polynomial ℕ) :
    ExpComputes (id : List Bool → List Bool) (id : List (Option Bool) → List (Option Bool))
      (padF P) := by
  induction P using Polynomial.recOnHorner with
  | M0 =>
    have h := trComputes (id : List Bool → List Bool)
      (fun (s : Unit) (a : Bool) => (s, [some a])) (fun _ => []) ()
    refine expComputes_of_lin (h.congr (fun x => ?_))
    simp [padF, pad_trRun_some]
  | MC p a _ _ ih =>
    have hP : ExpLin (fun n => p.eval n + n) :=
      expLin_add (expLin_eval p expLin_id) expLin_id
    obtain ⟨T, hT, hc⟩ := expComputes_comp ih
      (trComputes (id : List (Option Bool) → List (Option Bool)) (padPre a) (padPreFin a) false)
      (lin_time_mono _ _) (fun n => p.eval n + n) (fun x => le_of_eq (padF_length p x)) hP
      (expLin_add (expLin_mul (expLin_const _) hP) (expLin_const _))
    refine ⟨T, hT, hc.congr (fun x => ?_)⟩
    simp only [Function.comp, id, pad_trRun_pre, padF, Polynomial.eval_add, Polynomial.eval_C]
    rw [Nat.add_comm, List.replicate_add, List.append_assoc]
  | MX p _ ih =>
    have hP : ExpLin (fun n => p.eval n + n) :=
      expLin_add (expLin_eval p expLin_id) expLin_id
    obtain ⟨h⟩ := mulNComputable Bool
    obtain ⟨T, hT, hc⟩ := expComputes_comp ih (ComputesWithin.of_poly h)
      (fun _ _ hmn => eval_mono h.time hmn) (fun n => p.eval n + n)
      (fun x => le_of_eq (padF_length p x)) hP (expLin_eval h.time hP)
    refine ⟨T, hT, hc.congr (fun x => ?_)⟩
    simp [padF, mulNFun_pad]


end Pad

section Doubling

/-! ## The selective doubling machine -/

/-- The five stacks of the machine. -/
inductive PdK
  | inp | xs | a | b | out
  deriving DecidableEq

instance : Fintype PdK :=
  ⟨{.inp, .xs, .a, .b, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the machine. -/
inductive PdL
  | init | rd | dbl | mv | tk | fl
  deriving DecidableEq

instance : Fintype PdL :=
  ⟨{.init, .rd, .dbl, .mv, .tk, .fl}, fun k => by cases k <;> simp⟩

variable {G : Type}

/-- The function computed by the machine: the symbols of the input on which
`d` is false, in order, followed by `2 ^ k` ticks `t`, where `k` is the number
of input symbols on which `d` is true. -/
def pdFun (t : G) (d : G → Bool) (y : List G) : List G :=
  y.filter (fun g => !d g) ++ List.replicate (2 ^ y.countP d) t

/-- The program. Stack `a` holds a unary counter, starting at one and doubled
(through stack `b`) for every input symbol on which `d` is true; the other
input symbols are moved to `xs`. At the end of the input the counter is moved
to `out` and then `xs` is moved on top of it. The internal state is the last
symbol read. -/
def pdProg (t : G) (d : G → Bool) : PdL → TM2.Stmt (fun _ : PdK => G) PdL (Option G)
  | .init => .push .a (fun _ => t) (.goto fun _ => .rd)
  | .rd =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .tk)
        (.branch (fun s => d (s.getD t)) (.goto fun _ => .dbl)
          (.push .xs (fun s => s.getD t) (.goto fun _ => .rd))))
  | .dbl =>
    .pop .a (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .mv)
        (.push .b (fun _ => t) (.push .b (fun _ => t) (.goto fun _ => .dbl))))
  | .mv =>
    .pop .b (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .rd)
        (.push .a (fun _ => t) (.goto fun _ => .mv)))
  | .tk =>
    .pop .a (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .fl)
        (.push .out (fun _ => t) (.goto fun _ => .tk)))
  | .fl =>
    .pop .xs (fun _ o => o)
      (.branch (fun s => s.isNone) (.load (fun _ => none) .halt)
        (.push .out (fun s => s.getD t) (.goto fun _ => .fl)))

/-- The selective doubling machine. -/
noncomputable def pdMachine [Fintype G] (t : G) (d : G → Bool) : FinTM2 where
  K := PdK
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => G
  Λ := PdL
  main := .init
  σ := Option G
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype G)
  m := pdProg t d

/-- The five stacks, given their contents. -/
def pdStk (i x a b o : List G) : PdK → List G
  | .inp => i
  | .xs => x
  | .a => a
  | .b => b
  | .out => o

theorem pd_upd_inp (i i' x a b o : List G) :
    update (pdStk i x a b o) .inp i' = pdStk i' x a b o := by
  funext k; cases k <;> simp [pdStk]

theorem pd_upd_xs (i x x' a b o : List G) :
    update (pdStk i x a b o) .xs x' = pdStk i x' a b o := by
  funext k; cases k <;> simp [pdStk]

theorem pd_upd_a (i x a a' b o : List G) :
    update (pdStk i x a b o) .a a' = pdStk i x a' b o := by
  funext k; cases k <;> simp [pdStk]

theorem pd_upd_b (i x a b b' o : List G) :
    update (pdStk i x a b o) .b b' = pdStk i x a b' o := by
  funext k; cases k <;> simp [pdStk]

theorem pd_upd_out (i x a b o o' : List G) :
    update (pdStk i x a b o) .out o' = pdStk i x a b o' := by
  funext k; cases k <;> simp [pdStk]

section Steps

variable (t : G) (d : G → Bool)

theorem pd_step_init (s : Option G) (i x a b o : List G) :
    TM2.step (pdProg t d) ⟨some .init, s, pdStk i x a b o⟩ =
      some ⟨some .rd, s, pdStk i x (t :: a) b o⟩ := by
  simp [pdProg, pdStk, pd_upd_a]

theorem pd_step_rd_nil (s : Option G) (x a b o : List G) :
    TM2.step (pdProg t d) ⟨some .rd, s, pdStk [] x a b o⟩ =
      some ⟨some .tk, none, pdStk [] x a b o⟩ := by
  simp [pdProg, pdStk, pd_upd_inp]

theorem pd_step_rd_dbl (s : Option G) (i x a b o : List G) (c : G) (h : d c = true) :
    TM2.step (pdProg t d) ⟨some .rd, s, pdStk (c :: i) x a b o⟩ =
      some ⟨some .dbl, some c, pdStk i x a b o⟩ := by
  simp [pdProg, pdStk, pd_upd_inp, h]

theorem pd_step_rd_keep (s : Option G) (i x a b o : List G) (c : G) (h : d c = false) :
    TM2.step (pdProg t d) ⟨some .rd, s, pdStk (c :: i) x a b o⟩ =
      some ⟨some .rd, some c, pdStk i (c :: x) a b o⟩ := by
  simp [pdProg, pdStk, pd_upd_inp, pd_upd_xs, h]

theorem pd_step_dbl_cons (s : Option G) (i x a b o : List G) (c : G) :
    TM2.step (pdProg t d) ⟨some .dbl, s, pdStk i x (c :: a) b o⟩ =
      some ⟨some .dbl, some c, pdStk i x a (t :: t :: b) o⟩ := by
  simp [pdProg, pdStk, pd_upd_a, pd_upd_b]

theorem pd_step_dbl_nil (s : Option G) (i x b o : List G) :
    TM2.step (pdProg t d) ⟨some .dbl, s, pdStk i x [] b o⟩ =
      some ⟨some .mv, none, pdStk i x [] b o⟩ := by
  simp [pdProg, pdStk, pd_upd_a]

theorem pd_step_mv_cons (s : Option G) (i x a b o : List G) (c : G) :
    TM2.step (pdProg t d) ⟨some .mv, s, pdStk i x a (c :: b) o⟩ =
      some ⟨some .mv, some c, pdStk i x (t :: a) b o⟩ := by
  simp [pdProg, pdStk, pd_upd_a, pd_upd_b]

theorem pd_step_mv_nil (s : Option G) (i x a o : List G) :
    TM2.step (pdProg t d) ⟨some .mv, s, pdStk i x a [] o⟩ =
      some ⟨some .rd, none, pdStk i x a [] o⟩ := by
  simp [pdProg, pdStk, pd_upd_b]

theorem pd_step_tk_cons (s : Option G) (i x a b o : List G) (c : G) :
    TM2.step (pdProg t d) ⟨some .tk, s, pdStk i x (c :: a) b o⟩ =
      some ⟨some .tk, some c, pdStk i x a b (t :: o)⟩ := by
  simp [pdProg, pdStk, pd_upd_a, pd_upd_out]

theorem pd_step_tk_nil (s : Option G) (i x b o : List G) :
    TM2.step (pdProg t d) ⟨some .tk, s, pdStk i x [] b o⟩ =
      some ⟨some .fl, none, pdStk i x [] b o⟩ := by
  simp [pdProg, pdStk, pd_upd_a]

theorem pd_step_fl_cons (s : Option G) (i x a b o : List G) (c : G) :
    TM2.step (pdProg t d) ⟨some .fl, s, pdStk i (c :: x) a b o⟩ =
      some ⟨some .fl, some c, pdStk i x a b (c :: o)⟩ := by
  simp [pdProg, pdStk, pd_upd_xs, pd_upd_out]

theorem pd_step_fl_nil (s : Option G) (i a b o : List G) :
    TM2.step (pdProg t d) ⟨some .fl, s, pdStk i [] a b o⟩ =
      some ⟨none, none, pdStk i [] a b o⟩ := by
  simp [pdProg, pdStk, pd_upd_xs]

/-! ### Loops -/

theorem pd_dbl_loop (i x o : List G) (al : List G) :
    ∀ (s : Option G) (b : List G), ∃ s',
      Reach (TM2.step (pdProg t d)) al.length
        ⟨some .dbl, s, pdStk i x al b o⟩
        ⟨some .dbl, s', pdStk i x [] (List.replicate (2 * al.length) t ++ b) o⟩ := by
  induction al with
  | nil => exact fun s b => ⟨s, Reach.refl _ _⟩
  | cons c al ih =>
    intro s b
    obtain ⟨s', h⟩ := ih (some c) (t :: t :: b)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pd_step_dbl_cons t d s i x al b o c) h
    have e : List.replicate (2 * al.length) t ++ t :: t :: b =
        List.replicate (2 * (c :: al).length) t ++ b := by
      rw [List.length_cons, Nat.mul_succ, List.replicate_add, List.append_assoc]
      rfl
    rw [e] at h'
    exact h'

theorem pd_mv_loop (i x o : List G) (bl : List G) :
    ∀ (s : Option G) (a : List G), ∃ s',
      Reach (TM2.step (pdProg t d)) bl.length
        ⟨some .mv, s, pdStk i x a bl o⟩
        ⟨some .mv, s', pdStk i x (List.replicate bl.length t ++ a) [] o⟩ := by
  induction bl with
  | nil => exact fun s a => ⟨s, Reach.refl _ _⟩
  | cons c bl ih =>
    intro s a
    obtain ⟨s', h⟩ := ih (some c) (t :: a)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pd_step_mv_cons t d s i x a bl o c) h
    have e : List.replicate bl.length t ++ t :: a =
        List.replicate (c :: bl).length t ++ a := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]
      rfl
    rw [e] at h'
    exact h'

/-- One doubling round: read a symbol on which `d` is true and double the counter. -/
theorem pd_round (s : Option G) (i x o : List G) (c : G) (hc : d c = true) (v : ℕ) :
    ∃ s', Reach (TM2.step (pdProg t d)) (3 * v + 3)
      ⟨some .rd, s, pdStk (c :: i) x (List.replicate v t) [] o⟩
      ⟨some .rd, s', pdStk i x (List.replicate (2 * v) t) [] o⟩ := by
  have s₁ := pd_step_rd_dbl t d s i x (List.replicate v t) [] o c hc
  obtain ⟨s₂, h₂⟩ := pd_dbl_loop t d i x o (List.replicate v t) (some c) []
  rw [List.length_replicate, List.append_nil] at h₂
  have s₃ := pd_step_dbl_nil t d s₂ i x (List.replicate (2 * v) t) o
  obtain ⟨s₄, h₄⟩ := pd_mv_loop t d i x o (List.replicate (2 * v) t) none []
  rw [List.length_replicate, List.append_nil] at h₄
  have s₅ := pd_step_mv_nil t d s₄ i x (List.replicate (2 * v) t) o
  have key := ((((Reach.single s₁).trans h₂).trans (Reach.single s₃)).trans h₄).trans
    (Reach.single s₅)
  have e : 1 + v + 1 + 2 * v + 1 = 3 * v + 3 := by omega
  rw [e] at key
  exact ⟨none, key⟩

theorem pd_rd_loop (o : List G) (r : List G) :
    ∀ (s : Option G) (x : List G) (v : ℕ), ∃ s' m,
      m + 3 * v ≤ 3 * (v * 2 ^ r.countP d) + 3 * r.length ∧
      Reach (TM2.step (pdProg t d)) m
        ⟨some .rd, s, pdStk r x (List.replicate v t) [] o⟩
        ⟨some .rd, s', pdStk [] ((r.filter (fun g => !d g)).reverse ++ x)
          (List.replicate (v * 2 ^ r.countP d) t) [] o⟩ := by
  induction r with
  | nil =>
    intro s x v
    refine ⟨s, 0, by simp, ?_⟩
    simpa using Reach.refl (TM2.step (pdProg t d))
      (⟨some .rd, s, pdStk [] x (List.replicate v t) [] o⟩ : TM2.Cfg _ _ _)
  | cons c r ih =>
    intro s x v
    cases hc : d c with
    | true =>
      obtain ⟨s₁, h₁⟩ := pd_round t d s r x o c hc v
      obtain ⟨s₂, m, hm, h₂⟩ := ih s₁ x (2 * v)
      have e₁ : ((c :: r).filter (fun g => !d g)) = r.filter (fun g => !d g) := by
        simp [hc]
      have e₂ : (c :: r).countP d = r.countP d + 1 := by simp [hc]
      have e₃ : 2 * v * 2 ^ r.countP d = v * 2 ^ (r.countP d + 1) := by
        rw [pow_succ]
        ring
      rw [e₁, e₂]
      refine ⟨s₂, 3 * v + 3 + m, ?_, ?_⟩
      · rw [e₃] at hm
        rw [List.length_cons]
        omega
      · have key := h₁.trans h₂
        rw [e₃] at key
        exact key
    | false =>
      have h₁ := pd_step_rd_keep t d s r x (List.replicate v t) [] o c hc
      obtain ⟨s₂, m, hm, h₂⟩ := ih (some c) (c :: x) v
      have e₁ : ((c :: r).filter (fun g => !d g)).reverse ++ x =
          (r.filter (fun g => !d g)).reverse ++ c :: x := by
        simp [hc]
      have e₂ : (c :: r).countP d = r.countP d := by simp [hc]
      rw [e₁, e₂]
      refine ⟨s₂, m + 1, ?_, Reach.head h₁ h₂⟩
      rw [List.length_cons]
      omega

theorem pd_tk_loop (i x b : List G) (al : List G) :
    ∀ (s : Option G) (o : List G), ∃ s',
      Reach (TM2.step (pdProg t d)) al.length
        ⟨some .tk, s, pdStk i x al b o⟩
        ⟨some .tk, s', pdStk i x [] b (List.replicate al.length t ++ o)⟩ := by
  induction al with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c al ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (t :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pd_step_tk_cons t d s i x al b o c) h
    have e : List.replicate al.length t ++ t :: o =
        List.replicate (c :: al).length t ++ o := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]
      rfl
    rw [e] at h'
    exact h'

theorem pd_fl_loop (i a b : List G) (xl : List G) :
    ∀ (s : Option G) (o : List G), ∃ s',
      Reach (TM2.step (pdProg t d)) xl.length
        ⟨some .fl, s, pdStk i xl a b o⟩
        ⟨some .fl, s', pdStk i [] a b (xl.reverse ++ o)⟩ := by
  induction xl with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c xl ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (c :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pd_step_fl_cons t d s i xl a b o c) h
    simpa using h'

/-! ### The whole run -/

theorem pd_initList [Fintype G] (l : List G) :
    initList (pdMachine t d) l = ⟨some PdL.init, none, pdStk l [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem pd_haltList [Fintype G] (out : List G) :
    haltList (pdMachine t d) out = ⟨none, none, pdStk [] [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- The machine computes `pdFun` within `4 * 2 ^ n + 4 n + 4` steps on inputs
of length `n`. -/
theorem pd_run [Fintype G] (y : List G) :
    ∃ m ≤ 4 * 2 ^ y.length + 4 * y.length + 4,
      (flip bind (pdMachine t d).step)^[m] (some (initList (pdMachine t d) y)) =
        some (haltList (pdMachine t d) (pdFun t d y)) := by
  rw [pd_initList]
  have t₀ : TM2.step (pdProg t d) ⟨some .init, none, pdStk y [] [] [] []⟩ =
      some ⟨some .rd, none, pdStk y [] (List.replicate 1 t) [] []⟩ :=
    pd_step_init t d none y [] [] [] []
  obtain ⟨s₁, m, hm, h₁⟩ := pd_rd_loop t d [] y none [] 1
  rw [List.append_nil, Nat.one_mul] at h₁
  rw [Nat.one_mul] at hm
  have hE : 2 ^ y.countP d ≤ 2 ^ y.length :=
    Nat.pow_le_pow_right (by norm_num) List.countP_le_length
  have hF : (y.filter (fun g => !d g)).length ≤ y.length := List.length_filter_le _ _
  generalize hEd : 2 ^ y.countP d = E at h₁ hm hE
  generalize hFd : y.filter (fun g => !d g) = F at h₁ hF
  have t₁ := pd_step_rd_nil t d s₁ F.reverse (List.replicate E t) [] []
  obtain ⟨s₂, h₂⟩ := pd_tk_loop t d [] F.reverse [] (List.replicate E t) none []
  rw [List.length_replicate, List.append_nil] at h₂
  have t₂ := pd_step_tk_nil t d s₂ [] F.reverse [] (List.replicate E t)
  obtain ⟨s₃, h₃⟩ := pd_fl_loop t d [] [] [] F.reverse none (List.replicate E t)
  rw [List.reverse_reverse, List.length_reverse] at h₃
  have t₃ := pd_step_fl_nil t d s₃ [] [] [] (F ++ List.replicate E t)
  have key := ((((((Reach.single t₀).trans h₁).trans (Reach.single t₁)).trans h₂).trans
    (Reach.single t₂)).trans h₃).trans (Reach.single t₃)
  have eF : F ++ List.replicate E t = pdFun t d y := by
    rw [← hFd, ← hEd]
    rfl
  rw [eF] at key
  have key' : (flip bind (TM2.step (pdProg t d)))^[_] (some _) = some _ := key
  refine ⟨_, ?_, key'.trans (congrArg some (pd_haltList t d (pdFun t d y)).symm)⟩
  omega

end Steps

/-- `pdFun` is computed within `4 * 2 ^ n + 4 n + 4` steps. -/
theorem pdComputes [Fintype G] (t : G) (d : G → Bool) :
    ComputesWithin (id : List G → List G) (id : List G → List G) (pdFun t d)
      (fun n => 4 * 2 ^ n + 4 * n + 4) := by
  refine ⟨{ tm := pdMachine t d
            inputAlphabet := Equiv.refl G
            outputAlphabet := Equiv.refl G
            time := fun n => 4 * 2 ^ n + 4 * n + 4
            outputsFun := fun y => ?_ }, fun _ => le_rfl⟩
  have h : Nonempty (TM2OutputsInTime (pdMachine t d) y (some (pdFun t d y))
      (4 * 2 ^ y.length + 4 * y.length + 4)) := by
    obtain ⟨m, hm, hm'⟩ := pd_run t d y
    exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
  have e1 : List.map (Equiv.refl G).invFun (id y) = y := by simp
  have e2 : List.map (Equiv.refl G).invFun (id (pdFun t d y)) = pdFun t d y := by simp
  show TM2OutputsInTime (pdMachine t d) (List.map (Equiv.refl G).invFun (id y))
    (some (List.map (Equiv.refl G).invFun (id (pdFun t d y))))
    (4 * 2 ^ y.length + 4 * y.length + 4)
  exact e1.symm ▸ e2.symm ▸ h.some

theorem pd_time_mono : Monotone (fun n : ℕ => 4 * 2 ^ n + 4 * n + 4) := by
  intro a b h
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  show 4 * 2 ^ a + 4 * a + 4 ≤ 4 * 2 ^ b + 4 * b + 4
  omega

end Doubling

/-! ## The padded input -/

theorem pdFun_padF (p : Polynomial ℕ) (x : List Bool) :
    pdFun (none : Option Bool) Option.isNone (padF p x) =
      x.map some ++ List.replicate (2 ^ p.eval x.length) none := by
  have h₁ : ∀ N : ℕ, (List.replicate N (none : Option Bool) ++ x.map some).filter
      (fun g => !Option.isNone g) = x.map some := by
    intro N
    induction N with
    | zero =>
      induction x with
      | nil => rfl
      | cons b x ih => simpa using ih
    | succ N ih => simpa [List.replicate_succ] using ih
  have h₂ : ∀ N : ℕ, (List.replicate N (none : Option Bool) ++ x.map some).countP
      Option.isNone = N := by
    intro N
    induction N with
    | zero =>
      induction x with
      | nil => rfl
      | cons b x ih => simp
    | succ N ih => simpa [List.replicate_succ] using ih
  unfold pdFun padF
  rw [h₁, h₂]

/-- The final transducer: a tagged bit `some b` is written `true, b`; the
first tick closes the self-delimiting code with `false` and is written `true`;
every later tick is written `true`. The state records whether a tick was seen. -/
def finδ (s : Bool) : Option Bool → Bool × List Bool
  | some b => (s, [true, b])
  | none => (true, if s then [true] else [false, true])

/-- End-of-input output of the final transducer. -/
def finFin (s : Bool) : List Bool := if s then [] else [false]

theorem fin_ticks (N : ℕ) :
    trRun finδ finFin true (List.replicate N none) = List.replicate N true := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show [true] ++ trRun finδ finFin true (List.replicate N none) = _
    rw [ih]
    rfl

theorem fin_eq (N : ℕ) (x : List Bool) :
    trRun finδ finFin false (x.map some ++ List.replicate N none) =
      encodeBitsWithEnd x ++ List.replicate N true := by
  induction x with
  | nil =>
    cases N with
    | zero => rfl
    | succ N =>
      show [false, true] ++ trRun finδ finFin true (List.replicate N none) = _
      rw [fin_ticks]
      rfl
  | cons b x ih =>
    show [true, b] ++ trRun finδ finFin false (x.map some ++ List.replicate N none) = _
    rw [ih]
    rfl

/-- The padded input of the step. -/
def padG (p : Polynomial ℕ) (x : List Bool) : List Bool :=
  encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true

theorem encodeBitsWithEnd_length (x : List Bool) :
    (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    show (encodeBitsWithEnd x).length + 1 + 1 = 2 * (x.length + 1) + 1
    omega

theorem padG_eq (p : Polynomial ℕ) (x : List Bool) :
    ((fun a : List (Option Bool) => trRun finδ finFin false (id a)) ∘
      (pdFun (none : Option Bool) Option.isNone ∘ padF p)) x = padG p x := by
  show trRun finδ finFin false (pdFun (none : Option Bool) Option.isNone (padF p x)) = _
  rw [pdFun_padF, fin_eq]
  rfl

/-- The padded input is computed within `2 ^ (C n + C)` steps, when `2 ^ p(n)` is so bounded. -/
theorem padG_computes (p : Polynomial ℕ) (hp : ExpLin (fun n => 2 ^ p.eval n)) :
    ExpComputes (id : List Bool → List Bool) (id : List Bool → List Bool) (padG p) := by
  have hP : ExpLin (fun n => p.eval n) := expLin_eval p expLin_id
  have h₀ := padPoly p
  have hA := expComputes_comp h₀ (pdComputes (none : Option Bool) Option.isNone) pd_time_mono
    (fun n => p.eval n + n) (fun x => by simp [padF]) (expLin_add hP expLin_id)
    (expLin_of_le (expLin_add (expLin_add (expLin_mul (expLin_const 4)
      (expLin_mul hp (expLin_two_pow_lin 1 0)))
      (expLin_mul (expLin_const 4) (expLin_add hP expLin_id))) (expLin_const 4))
      (fun n => by simp [pow_add]))
  have hB := expComputes_comp hA
    (trComputes (id : List (Option Bool) → List (Option Bool)) finδ finFin false)
    (lin_time_mono _ _) (fun n => n + 2 ^ p.eval n)
    (fun x => by
      show (pdFun (none : Option Bool) Option.isNone (padF p x)).length ≤ _
      rw [pdFun_padF]
      simp)
    (expLin_add expLin_id hp)
    (expLin_add (expLin_mul (expLin_const _) (expLin_add expLin_id hp))
      (expLin_const _))
  obtain ⟨T, hT, hc⟩ := hB
  exact ⟨T, hT, hc.congr (padG_eq p)⟩

end R8H2

open R8H2 in
theorem OMA.solution : OMA.R_opg_p_vs_np_R8.H2 := by
  rintro c D ⟨hD⟩
  obtain ⟨p, hpe⟩ : ∃ p : Polynomial ℕ, ∀ n, p.eval n = c * n + c :=
    ⟨Polynomial.C c * Polynomial.X + Polynomial.C c, fun n => by simp⟩
  have hp : ExpLin (fun n => 2 ^ p.eval n) :=
    expLin_of_le (expLin_two_pow_lin c c) (fun n => by rw [hpe])
  have hC := expComputes_comp (padG_computes p hp) (ComputesWithin.of_poly hD)
    (fun _ _ h => eval_mono hD.time h) (fun n => 2 * n + 1 + 2 ^ p.eval n)
    (fun x => by
      show (padG p x).length ≤ _
      simp [padG, encodeBitsWithEnd_length])
    (expLin_add (expLin_add (expLin_mul (expLin_const 2) expLin_id) (expLin_const 1)) hp)
    (expLin_eval hD.time (expLin_add (expLin_add (expLin_mul (expLin_const 2) expLin_id)
      (expLin_const 1)) hp))
  obtain ⟨T, ⟨C, hC'⟩, hW⟩ := hC
  obtain ⟨M, hM⟩ := hW.congr (f' := fun x : List Bool =>
      D (encodeBitsWithEnd x ++ List.replicate (2 ^ (c * x.length + c)) true)) (fun x => by
    show D (padG p x) = _
    unfold padG
    rw [hpe])
  exact ⟨C, M, fun n => le_trans (hM n) (hC' n)⟩
