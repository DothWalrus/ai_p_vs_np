module

public import PvsNpCertificates.Statement
public import PvsNpCertificates.Determinism
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Countable
public import Mathlib.Tactic.DeriveCountable
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
Not every language is in P (or NP) for the definitions in `Statement.lean`.

The argument is by counting. Every machine deciding a Boolean function is
simulated step for step by a *normalised* machine whose stack index type,
label type and state type are `Fin _` and whose stacks all share one finite
alphabet `Fin a`. Normalised machines (`Code`) form a countable type, so only
countably many languages are decided by machines, while `Set (List Bool)` is
uncountable (Cantor).

The normalisation has to cope with the fact that Mathlib's `FinTM2` allows
infinite work-stack alphabets: only the finitely many symbols that can ever
be on a stack (input symbols, output symbols, and symbols pushed by some
`push` statement) are encoded injectively.

No time bound is used: the languages missed are not decided by any machine of
the model in any amount of time. Nothing here bears on whether `PEqNP` or
`PNeNP` holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability StateTransition Function

namespace NotAllInP

/-! ### Generic facts -/

/-- If `emb` commutes with one step on configurations satisfying an invariant
preserved by steps, it commutes with any number of steps from such a
configuration. -/
theorem iterate_map_of_inv {α β : Type} (f : α → Option α) (g : β → Option β) (emb : α → β)
    (Inv : α → Prop) (h : ∀ a, Inv a → g (emb a) = (f a).map emb)
    (hInv : ∀ a b, Inv a → f a = some b → Inv b) (n : ℕ) (a : α) (ha : Inv a) :
    (flip bind g)^[n] (some (emb a)) = ((flip bind f)^[n] (some a)).map emb := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply]
    have h1 : flip bind g (some (emb a)) = (f a).map emb := h a ha
    have h2 : flip bind f (some a) = f a := rfl
    rw [h1, h2]
    cases hfa : f a with
    | none =>
      show (flip bind g)^[n] none = Option.map emb ((flip bind f)^[n] none)
      rw [iter_none, iter_none]
      rfl
    | some b => exact ih b (hInv a b ha hfa)

/-- A finite set can be mapped injectively into some `Fin a` by a function
defined on the whole type. -/
theorem exists_injOn_fin {α : Type} (S : Set α) (hS : S.Finite) :
    ∃ (a : ℕ) (enc : α → Fin a), Set.InjOn enc S := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.mp hS.countable
  obtain ⟨b, hb⟩ := (hS.image f).bddAbove
  refine ⟨b + 1, fun x => ⟨min (f x) b, by omega⟩, ?_⟩
  intro x hx y hy hxy
  have h1 : f x ≤ b := hb ⟨x, hx, rfl⟩
  have h2 : f y ≤ b := hb ⟨y, hy, rfl⟩
  have h3 : min (f x) b = min (f y) b := congrArg Fin.val hxy
  apply hf hx hy
  omega

/-- Cantor: a countable family of sets of bitstrings misses some set. -/
theorem exists_not_mem_range {T : Type} [Countable T] (F : T → Set (List Bool)) :
    ∃ L : Set (List Bool), L ∉ Set.range F := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he⟩ := exists_injective_nat T
  classical
  let h : List Bool → Set (List Bool) := fun w =>
    if hw : ∃ c, e c = w.length then F hw.choose else ∅
  apply Function.cantor_surjective h
  intro L
  obtain ⟨c, rfl⟩ := hcon L
  refine ⟨List.replicate (e c) true, ?_⟩
  have hw : ∃ c', e c' = (List.replicate (e c) true).length := ⟨c, by simp⟩
  show (if hw : ∃ c', e c' = (List.replicate (e c) true).length then F hw.choose else ∅) = F c
  rw [dite_eq_left hw]
  have hc : hw.choose = c := he (hw.choose_spec.trans (by simp))
  rw [hc]

/-! ### Normalised machines form a countable type -/

/-- A mirror of `TM2.Stmt` over `Fin` types, used only to derive
countability. -/
inductive NStmt (k a n m : ℕ) : Type
  | push : Fin k → (Fin m → Fin a) → NStmt k a n m → NStmt k a n m
  | peek : Fin k → (Fin m → Option (Fin a) → Fin m) → NStmt k a n m → NStmt k a n m
  | pop : Fin k → (Fin m → Option (Fin a) → Fin m) → NStmt k a n m → NStmt k a n m
  | load : (Fin m → Fin m) → NStmt k a n m → NStmt k a n m
  | branch : (Fin m → Bool) → NStmt k a n m → NStmt k a n m → NStmt k a n m
  | goto : (Fin m → Fin n) → NStmt k a n m
  | halt : NStmt k a n m
  deriving Countable

/-- The stack alphabets of a normalised machine: every stack uses `Fin a`. -/
abbrev NΓ (k a : ℕ) : Fin k → Type := fun _ => Fin a

/-- A mirror statement as a genuine `TM2` statement. -/
def NStmt.toStmt {k a n m : ℕ} : NStmt k a n m → TM2.Stmt (NΓ k a) (Fin n) (Fin m)
  | .push i f q => .push i f q.toStmt
  | .peek i f q => .peek i f q.toStmt
  | .pop i f q => .pop i f q.toStmt
  | .load f q => .load f q.toStmt
  | .branch f q₁ q₂ => .branch f q₁.toStmt q₂.toStmt
  | .goto f => .goto f
  | .halt => .halt

theorem NStmt.toStmt_surjective {k a n m : ℕ} :
    Surjective (NStmt.toStmt : NStmt k a n m → TM2.Stmt (NΓ k a) (Fin n) (Fin m)) := by
  intro q
  induction q with
  | push i f q ih => obtain ⟨q', rfl⟩ := ih; exact ⟨.push i f q', rfl⟩
  | peek i f q ih => obtain ⟨q', rfl⟩ := ih; exact ⟨.peek i f q', rfl⟩
  | pop i f q ih => obtain ⟨q', rfl⟩ := ih; exact ⟨.pop i f q', rfl⟩
  | load f q ih => obtain ⟨q', rfl⟩ := ih; exact ⟨.load f q', rfl⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
    obtain ⟨q₁', rfl⟩ := ih₁
    obtain ⟨q₂', rfl⟩ := ih₂
    exact ⟨.branch f q₁' q₂', rfl⟩
  | goto f => exact ⟨.goto f, rfl⟩
  | halt => exact ⟨.halt, rfl⟩

theorem countable_stmt (k a n m : ℕ) : Countable (TM2.Stmt (NΓ k a) (Fin n) (Fin m)) :=
  NStmt.toStmt_surjective.countable

/-- A normalised machine with input alphabet `I`: numbers of stacks `k`,
symbols `a`, labels `n` and states `m`; input and output stack; main label;
initial state; the encoding of input symbols; the symbol meaning "accept";
and the program. -/
def Code (I : Type) : Type :=
  Σ k a n m : ℕ, Fin k × Fin k × Fin n × Fin m × (I → Fin a) × Fin a ×
    (Fin n → TM2.Stmt (NΓ k a) (Fin n) (Fin m))

theorem countable_code (I : Type) [Finite I] : Countable (Code I) := by
  have := countable_stmt
  unfold Code
  infer_instance

/-- The normalised machine halts on input `w` in a clean halting configuration
whose output stack holds exactly the accepting symbol. -/
def Accepts {I : Type} {k a n m : ℕ} (k₀ k₁ : Fin k) (main : Fin n) (init : Fin m)
    (inp : I → Fin a) (out : Fin a) (prog : Fin n → TM2.Stmt (NΓ k a) (Fin n) (Fin m))
    (w : List I) : Prop :=
  ∃ t : ℕ, (flip bind (TM2.step prog))^[t]
      (some ⟨some main, init, update (fun _ => []) k₀ (w.map inp)⟩) =
    some ⟨none, init, update (fun _ => []) k₁ [out]⟩

/-- Acceptance by a code. -/
def Code.Accepts {I : Type} : Code I → List I → Prop
  | ⟨_, _, _, _, k₀, k₁, main, init, inp, out, prog⟩, w =>
    NotAllInP.Accepts k₀ k₁ main init inp out prog w

/-! ### Simulation of an arbitrary machine by a normalised one -/

section Sim

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {k a n m : ℕ}

/-- The symbols a statement can push, tagged with their stack. -/
def pushSyms : TM2.Stmt Γ Λ σ → Set (Σ κ, Γ κ)
  | .push κ f q => Set.range (fun v => (⟨κ, f v⟩ : Σ κ, Γ κ)) ∪ pushSyms q
  | .peek _ _ q => pushSyms q
  | .pop _ _ q => pushSyms q
  | .load _ q => pushSyms q
  | .branch _ q₁ q₂ => pushSyms q₁ ∪ pushSyms q₂
  | .goto _ => ∅
  | .halt => ∅

omit [DecidableEq K] in
theorem pushSyms_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushSyms q).Finite := by
  induction q with
  | push κ f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

/-- A partial inverse of the symbol encoding on stack `κ`. -/
noncomputable def decOf (S : Set (Σ κ, Γ κ)) (enc : (Σ κ, Γ κ) → Fin a) (κ : K) (j : Fin a) :
    Option (Γ κ) :=
  open Classical in
  if h : ∃ g : Γ κ, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S ∧ enc ⟨κ, g⟩ = j then some (Classical.choose h)
  else none

omit [DecidableEq K] in
theorem decOf_enc (S : Set (Σ κ, Γ κ)) (enc : (Σ κ, Γ κ) → Fin a) (henc : Set.InjOn enc S)
    (κ : K) (g : Γ κ) (hg : (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S) : decOf S enc κ (enc ⟨κ, g⟩) = some g := by
  have h : ∃ g' : Γ κ, (⟨κ, g'⟩ : Σ κ, Γ κ) ∈ S ∧ enc ⟨κ, g'⟩ = enc ⟨κ, g⟩ := ⟨g, hg, rfl⟩
  unfold decOf
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  have h3 := henc h1 hg h2
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h3
  rw [h3]

variable (eK : K ≃ Fin k) (eΛ : Λ ≃ Fin n) (eσ : σ ≃ Fin m) (enc : (Σ κ, Γ κ) → Fin a)
  (dec : ∀ κ, Fin a → Option (Γ κ))

/-- Translation of a statement to the normalised types. -/
def tr : TM2.Stmt Γ Λ σ → TM2.Stmt (NΓ k a) (Fin n) (Fin m)
  | .push κ f q => .push (eK κ) (fun s => enc ⟨κ, f (eσ.symm s)⟩) (tr q)
  | .peek κ f q =>
    .peek (eK κ) (fun s (o : Option (Fin a)) => eσ (f (eσ.symm s) (o.bind (dec κ)))) (tr q)
  | .pop κ f q =>
    .pop (eK κ) (fun s (o : Option (Fin a)) => eσ (f (eσ.symm s) (o.bind (dec κ)))) (tr q)
  | .load f q => .load (fun s => eσ (f (eσ.symm s))) (tr q)
  | .branch f q₁ q₂ => .branch (fun s => f (eσ.symm s)) (tr q₁) (tr q₂)
  | .goto f => .goto (fun s => eΛ (f (eσ.symm s)))
  | .halt => .halt

/-- Translation of the stacks. -/
def embStk (T : ∀ κ, List (Γ κ)) : ∀ i : Fin k, List (NΓ k a i) :=
  fun i => (T (eK.symm i)).map (fun g => enc ⟨eK.symm i, g⟩)

/-- Translation of a configuration. -/
def embCfg (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (NΓ k a) (Fin n) (Fin m) :=
  ⟨c.l.map eΛ, eσ c.var, embStk eK enc c.stk⟩

/-- Every symbol on every stack belongs to `S`. -/
def StkOK (S : Set (Σ κ, Γ κ)) (T : ∀ κ, List (Γ κ)) : Prop :=
  ∀ κ, ∀ g ∈ T κ, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S

omit [DecidableEq K] in
theorem embStk_apply (T : ∀ κ, List (Γ κ)) (κ : K) :
    embStk eK enc T (eK κ) = (T κ).map (fun g => enc ⟨κ, g⟩) := by
  have key : ∀ κ' (_ : κ' = κ),
      (T κ').map (fun g => enc ⟨κ', g⟩) = (T κ).map (fun g => enc ⟨κ, g⟩) := by
    rintro _ rfl
    rfl
  exact key _ (eK.symm_apply_apply κ)

omit [DecidableEq K] in
theorem embStk_nil : embStk (Γ := Γ) eK enc (fun _ => []) = fun _ => [] := by
  funext i
  rfl

theorem embStk_update (T : ∀ κ, List (Γ κ)) (κ : K) (L : List (Γ κ)) :
    embStk eK enc (update T κ L) =
      update (embStk eK enc T) (eK κ) (L.map (fun g => enc ⟨κ, g⟩)) := by
  funext i
  by_cases hi : i = eK κ
  · subst hi
    rw [embStk_apply, update_self, update_self]
  · have hne : eK.symm i ≠ κ := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
    rw [update_of_ne hi]
    unfold embStk
    rw [update_of_ne hne]

theorem stkOK_update (S : Set (Σ κ, Γ κ)) (T : ∀ κ, List (Γ κ)) (hT : StkOK S T) (κ : K)
    (L : List (Γ κ)) (hL : ∀ g ∈ L, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S) : StkOK S (update T κ L) := by
  intro κ' g hg
  by_cases h : κ' = κ
  · subst h
    rw [update_self] at hg
    exact hL g hg
  · rw [update_of_ne h] at hg
    exact hT κ' g hg

omit [DecidableEq K] in
theorem head?_dec (S : Set (Σ κ, Γ κ))
    (hdec : ∀ κ g, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S → dec κ (enc ⟨κ, g⟩) = some g)
    (κ : K) (L : List (Γ κ)) (hL : ∀ g ∈ L, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S) :
    ((L.map (fun g => enc ⟨κ, g⟩)).head?).bind (dec κ) = L.head? := by
  cases L with
  | nil => rfl
  | cons g t => exact hdec κ g (hL g List.mem_cons_self)

variable {eK eΛ eσ enc dec}

/-- One statement of the original machine, run on a configuration whose stack
symbols lie in `S`, is matched by its translation; and the stack symbols stay
in `S`. -/
theorem stepAux_tr (S : Set (Σ κ, Γ κ))
    (hdec : ∀ κ g, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S → dec κ (enc ⟨κ, g⟩) = some g)
    (q : TM2.Stmt Γ Λ σ) (hq : pushSyms q ⊆ S) (v : σ) (T : ∀ κ, List (Γ κ))
    (hT : StkOK S T) :
    TM2.stepAux (tr eK eΛ eσ enc dec q) (eσ v) (embStk eK enc T) =
        embCfg eK eΛ eσ enc (TM2.stepAux q v T) ∧
      StkOK S (TM2.stepAux q v T).stk := by
  induction q generalizing v T with
  | push κ f q ih =>
    have hq' : pushSyms q ⊆ S := fun p hp => hq (Or.inr hp)
    have hmem : (⟨κ, f v⟩ : Σ κ, Γ κ) ∈ S := hq (Or.inl ⟨v, rfl⟩)
    have hL : ∀ g ∈ f v :: T κ, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hmem
      · exact hT κ g hg
    have := ih hq' v (update T κ (f v :: T κ)) (stkOK_update S T hT κ _ hL)
    rw [embStk_update] at this
    simp only [tr, TM2.stepAux]
    rw [embStk_apply, Equiv.symm_apply_apply]
    exact this
  | peek κ f q ih =>
    simp only [tr, TM2.stepAux]
    rw [embStk_apply, Equiv.symm_apply_apply, head?_dec enc dec S hdec κ (T κ) (hT κ)]
    exact ih hq _ T hT
  | pop κ f q ih =>
    have hL : ∀ g ∈ (T κ).tail, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S :=
      fun g hg => hT κ g (List.mem_of_mem_tail hg)
    have := ih hq (f v (T κ).head?) (update T κ (T κ).tail) (stkOK_update S T hT κ _ hL)
    rw [embStk_update, List.map_tail] at this
    simp only [tr, TM2.stepAux]
    rw [embStk_apply, Equiv.symm_apply_apply, head?_dec enc dec S hdec κ (T κ) (hT κ)]
    exact this
  | load f q ih =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply]
    exact ih hq _ T hT
  | branch f q₁ q₂ ih₁ ih₂ =>
    have hq₁ : pushSyms q₁ ⊆ S := fun p hp => hq (Or.inl hp)
    have hq₂ : pushSyms q₂ ⊆ S := fun p hp => hq (Or.inr hp)
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply]
    cases f v
    · exact ih₂ hq₂ v T hT
    · exact ih₁ hq₁ v T hT
  | goto f =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply]
    exact ⟨rfl, hT⟩
  | halt => exact ⟨rfl, hT⟩

variable (eK eΛ eσ enc dec)

/-- The program of the normalised machine. -/
def trProg (M : Λ → TM2.Stmt Γ Λ σ) : Fin n → TM2.Stmt (NΓ k a) (Fin n) (Fin m) :=
  fun j => tr eK eΛ eσ enc dec (M (eΛ.symm j))

variable {eK eΛ eσ enc dec}

theorem step_sim (S : Set (Σ κ, Γ κ))
    (hdec : ∀ κ g, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S → dec κ (enc ⟨κ, g⟩) = some g)
    (M : Λ → TM2.Stmt Γ Λ σ) (hM : ∀ l, pushSyms (M l) ⊆ S) (c : TM2.Cfg Γ Λ σ)
    (hc : StkOK S c.stk) :
    TM2.step (trProg eK eΛ eσ enc dec M) (embCfg eK eΛ eσ enc c) =
      (TM2.step M c).map (embCfg eK eΛ eσ enc) := by
  obtain ⟨l, v, T⟩ := c
  cases l with
  | none => rfl
  | some l =>
    show some (TM2.stepAux (tr eK eΛ eσ enc dec (M (eΛ.symm (eΛ l)))) (eσ v) (embStk eK enc T)) =
      some (embCfg eK eΛ eσ enc (TM2.stepAux (M l) v T))
    rw [Equiv.symm_apply_apply]
    exact congrArg some (stepAux_tr (eK := eK) (eΛ := eΛ) S hdec (M l) (hM l) v T hc).1

theorem step_inv (eK : K ≃ Fin k) (eΛ : Λ ≃ Fin n) (eσ : σ ≃ Fin m) (S : Set (Σ κ, Γ κ))
    (hdec : ∀ κ g, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S → dec κ (enc ⟨κ, g⟩) = some g)
    (M : Λ → TM2.Stmt Γ Λ σ) (hM : ∀ l, pushSyms (M l) ⊆ S) (c b : TM2.Cfg Γ Λ σ)
    (hc : StkOK S c.stk) (hb : TM2.step M c = some b) : StkOK S b.stk := by
  obtain ⟨l, v, T⟩ := c
  cases l with
  | none => cases hb
  | some l =>
    have hb' : some (TM2.stepAux (M l) v T) = some b := hb
    cases hb'
    exact (stepAux_tr (eK := eK) (eΛ := eΛ) (eσ := eσ) S hdec (M l) (hM l) v T hc).2

/-- A halting run of the original machine from an input configuration is
matched by a run of the normalised machine of the same length. -/
theorem run_sim (S : Set (Σ κ, Γ κ))
    (hdec : ∀ κ g, (⟨κ, g⟩ : Σ κ, Γ κ) ∈ S → dec κ (enc ⟨κ, g⟩) = some g)
    (M : Λ → TM2.Stmt Γ Λ σ) (hM : ∀ l, pushSyms (M l) ⊆ S) (k₀ k₁ : K) (main : Λ) (init : σ)
    (l : List (Γ k₀)) (hl : ∀ g ∈ l, (⟨k₀, g⟩ : Σ κ, Γ κ) ∈ S) (o : List (Γ k₁)) (t : ℕ)
    (h : (flip bind (TM2.step M))^[t] (some ⟨some main, init, update (fun _ => []) k₀ l⟩) =
      some ⟨none, init, update (fun _ => []) k₁ o⟩) :
    (flip bind (TM2.step (trProg eK eΛ eσ enc dec M)))^[t]
        (some ⟨some (eΛ main), eσ init,
          update (fun _ => []) (eK k₀) (l.map (fun g => enc ⟨k₀, g⟩))⟩) =
      some ⟨none, eσ init, update (fun _ => []) (eK k₁) (o.map (fun g => enc ⟨k₁, g⟩))⟩ := by
  have h0 : StkOK S (update (fun _ => []) k₀ l : ∀ κ, List (Γ κ)) :=
    stkOK_update S _ (fun κ g hg => absurd hg List.not_mem_nil) k₀ l hl
  have key := iterate_map_of_inv (TM2.step M) (TM2.step (trProg eK eΛ eσ enc dec M))
    (embCfg eK eΛ eσ enc) (fun c => StkOK S c.stk) (step_sim S hdec M hM)
    (step_inv eK eΛ eσ S hdec M hM) t ⟨some main, init, update (fun _ => []) k₀ l⟩ h0
  rw [h] at key
  have e1 : embCfg eK eΛ eσ enc ⟨some main, init, update (fun _ => []) k₀ l⟩ =
      ⟨some (eΛ main), eσ init, update (fun _ => []) (eK k₀) (l.map (fun g => enc ⟨k₀, g⟩))⟩ := by
    unfold embCfg
    rw [embStk_update, embStk_nil]
    rfl
  have e2 : embCfg eK eΛ eσ enc ⟨none, init, update (fun _ => []) k₁ o⟩ =
      ⟨none, eσ init, update (fun _ => []) (eK k₁) (o.map (fun g => enc ⟨k₁, g⟩))⟩ := by
    unfold embCfg
    rw [embStk_update, embStk_nil]
    rfl
  rw [e1] at key
  rw [key, Option.map_some, e2]

end Sim

/-! ### Initial and halting configurations in explicit form -/

theorem initList_eq' (M : FinTM2) (l : List (M.Γ M.k₀)) :
    initList M l = ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ l⟩ := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp
  · simp [h]

theorem haltList_eq' (M : FinTM2) (l : List (M.Γ M.k₁)) :
    haltList M l = ⟨none, M.initialState, update (fun _ => []) M.k₁ l⟩ := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [h]

/-! ### Every machine-decided Boolean function is decided by a code -/

/-- Any Boolean function computed by a machine of the model (in any time) on
inputs over a finite alphabet `I` is computed by a normalised machine. -/
theorem exists_code {I α : Type} [Finite I] (ea : α → List I) (f : α → Bool)
    (C : TM2Computable ea encodeBool f) :
    ∃ c : Code I, ∀ x, c.Accepts (ea x) ↔ f x = true := by
  obtain ⟨⟨M, ia, oa⟩, hout⟩ := C
  let _ := M.kFin
  let _ := M.ΛFin
  let _ := M.σFin
  have : Finite (M.Γ M.k₀) := Finite.of_equiv I ia.symm
  have : Finite (M.Γ M.k₁) := Finite.of_equiv Bool oa.symm
  let S : Set (Σ κ, M.Γ κ) :=
    (Set.range (Sigma.mk M.k₀) ∪ Set.range (Sigma.mk M.k₁)) ∪ ⋃ l, pushSyms (M.m l)
  have hS : S.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_iUnion fun l => pushSyms_finite (M.m l))
  have hS₀ : ∀ g : M.Γ M.k₀, (⟨M.k₀, g⟩ : Σ κ, M.Γ κ) ∈ S := fun g => Or.inl (Or.inl ⟨g, rfl⟩)
  have hS₁ : ∀ g : M.Γ M.k₁, (⟨M.k₁, g⟩ : Σ κ, M.Γ κ) ∈ S := fun g => Or.inl (Or.inr ⟨g, rfl⟩)
  have hSm : ∀ l, pushSyms (M.m l) ⊆ S := fun l p hp => Or.inr (Set.mem_iUnion.mpr ⟨l, hp⟩)
  obtain ⟨a, enc, henc⟩ := exists_injOn_fin S hS
  have hdec := decOf_enc S enc henc
  let eK := Fintype.equivFin M.K
  let eΛ := Fintype.equivFin M.Λ
  let eσ := Fintype.equivFin M.σ
  refine ⟨⟨Fintype.card M.K, a, Fintype.card M.Λ, Fintype.card M.σ, eK M.k₀, eK M.k₁,
    eΛ M.main, eσ M.initialState, fun i => enc ⟨M.k₀, ia.invFun i⟩, enc ⟨M.k₁, oa.invFun true⟩,
    trProg eK eΛ eσ enc (decOf S enc) M.m⟩, fun x => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, f x = b := ⟨_, rfl⟩
  obtain ⟨t₀, hx'⟩ : ∃ t₀, (flip bind (TM2.step M.m))^[t₀]
      (some ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ ((ea x).map ia.invFun)⟩) =
      some ⟨none, M.initialState, update (fun _ => []) M.k₁ [oa.invFun b]⟩ := by
    refine ⟨(hout x).steps, ?_⟩
    rw [← initList_eq', ← haltList_eq', ← hb]
    exact (hout x).evals_in_steps
  rw [hb]
  have hrun := run_sim (eK := eK) (eΛ := eΛ) (eσ := eσ) S hdec M.m hSm M.k₀ M.k₁ M.main
    M.initialState _ (fun g _ => hS₀ g) _ _ hx'
  rw [List.map_map] at hrun
  constructor
  · rintro ⟨t, ht⟩
    have hu := halting_unique (TM2.step (trProg eK eΛ eσ enc (decOf S enc) M.m)) _ _ _ rfl rfl
      _ _ hrun ht
    have h2 := congrArg (fun c : TM2.Cfg (NΓ (Fintype.card M.K) a) _ _ => c.stk (eK M.k₁)) hu.2
    simp only [update_self, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
    have h3 := henc (hS₁ _) (hS₁ _) h2
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h3
    exact oa.symm.injective h3
  · intro hfx
    subst hfx
    exact ⟨_, hrun⟩

/-! ### Countability of P and NP -/

/-- The language accepted by a code over the alphabet `Bool`. -/
def langP (c : Code Bool) : Language Bool := {x | c.Accepts x}

/-- The language defined by a verifier code and a certificate-length bound. -/
def langNP (cp : Code (Bool ⊕ Bool) × Polynomial ℕ) : Language Bool :=
  {x | ∃ c : List Bool, c.length ≤ cp.2.eval x.length ∧ cp.1.Accepts (encodePair (x, c))}

theorem inP_subset_range : {L : Language Bool | InP L} ⊆ Set.range langP := by
  rintro L ⟨decide, hdec, ⟨C⟩⟩
  obtain ⟨c, hc⟩ := exists_code encodeBits decide C.toTM2ComputableInTime.toTM2Computable
  refine ⟨c, ?_⟩
  ext x
  exact (hc x).trans (hdec x).symm

theorem inNP_subset_range : {L : Language Bool | InNP L} ⊆ Set.range langNP := by
  rintro L ⟨verify, p, ⟨C⟩, hL⟩
  obtain ⟨c, hc⟩ := exists_code encodePair verify C.toTM2ComputableInTime.toTM2Computable
  refine ⟨(c, p), ?_⟩
  ext x
  refine Iff.trans ?_ (hL x).symm
  exact exists_congr fun w => and_congr_right fun _ => hc (x, w)

theorem countable_polynomial_nat : Countable (Polynomial ℕ) := by
  have hinj : Injective (fun p : Polynomial ℕ => p.toFinsupp.coeff) := by
    intro p q h
    apply Polynomial.toFinsupp_injective
    rcases hp : p.toFinsupp with ⟨cp⟩
    rcases hq : q.toFinsupp with ⟨cq⟩
    simp only [hp, hq] at h
    rw [h]
  exact hinj.countable

end NotAllInP

open NotAllInP

/-- Only countably many languages are in P. -/
theorem countable_inP : Set.Countable {L : Language Bool | InP L} := by
  have := countable_code Bool
  exact (Set.countable_range langP).mono inP_subset_range

/-- Only countably many languages are in NP. -/
theorem countable_inNP : Set.Countable {L : Language Bool | InNP L} := by
  have := countable_code (Bool ⊕ Bool)
  have := countable_polynomial_nat
  exact (Set.countable_range langNP).mono inNP_subset_range

/-- Some language is not in NP. -/
theorem exists_not_inNP : ∃ L : Language Bool, ¬ InNP L := by
  have := countable_code (Bool ⊕ Bool)
  have := countable_polynomial_nat
  obtain ⟨L, hL⟩ := exists_not_mem_range langNP
  exact ⟨L, fun h => hL (inNP_subset_range h)⟩

/-- Some language is not in P: the definition of P is not trivial from above. -/
theorem exists_not_inP : ∃ L : Language Bool, ¬ InP L := by
  have := countable_code Bool
  obtain ⟨L, hL⟩ := exists_not_mem_range langP
  exact ⟨L, fun h => hL (inP_subset_range h)⟩

/-- Some language is not decided by any machine of the model, in any amount
of time. -/
theorem exists_not_tm2Decidable : ∃ L : Language Bool, ¬ ∃ decide : List Bool → Bool,
    (∀ x, x ∈ L ↔ decide x = true) ∧ Nonempty (TM2Computable encodeBits encodeBool decide) := by
  have := countable_code Bool
  obtain ⟨L, hL⟩ := exists_not_mem_range langP
  refine ⟨L, ?_⟩
  rintro ⟨decide, hdec, ⟨C⟩⟩
  obtain ⟨c, hc⟩ := exists_code encodeBits decide C
  exact hL ⟨c, Set.ext fun x => (hc x).trans (hdec x).symm⟩

#print axioms NotAllInP.exists_code
#print axioms exists_not_tm2Decidable
#print axioms countable_inP
#print axioms countable_inNP
#print axioms exists_not_inP
#print axioms exists_not_inNP

end PvsNpCertificates
