module

public import PvsNpCertificates.Statement
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic

/-!
`P ⊆ NP` for the definitions in `Statement.lean`.

Given a polynomial-time decider `M` for `L` we build a verifier that ignores
the certificate. The verifier has two stacks in addition to those of `M`:

* its own input stack, with alphabet `Bool ⊕ Bool`;
* a scratch stack, with the alphabet of `M`'s input stack.

It runs in three phases.

1. Pop the whole input stack. `Sum.inl b` symbols are translated to `M`'s
   input alphabet and pushed onto the scratch stack; `Sum.inr _` symbols
   (the certificate) are dropped. The scratch stack then holds the instance
   reversed.
2. Pop the whole scratch stack onto `M`'s input stack. This reverses again,
   so `M`'s input stack holds the instance in its original order.
3. Run `M`'s program, relabelled to the new stacks, labels and state.

Phases 1 and 2 take `(input length) + 1` and `(instance length) + 1` steps.
The certificate bound is the zero polynomial.

Nothing here bears on whether `PEqNP` or `PNeNP` holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability StateTransition Function

namespace PSubsetNP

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

/-! ### The verifier -/

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

/-- Stack alphabets of the verifier. `none` is the verifier's input stack,
`some none` is the scratch stack, `some (some k)` is stack `k` of `M`. -/
abbrev Γ' : Option (Option M.K) → Type
  | none => Bool ⊕ Bool
  | some none => M.Γ M.k₀
  | some (some k) => M.Γ k

/-- Labels of the verifier: `Sum.inl false` is the phase 1 loop, `Sum.inl true`
is the phase 2 loop, `Sum.inr l` is label `l` of `M`. -/
abbrev Λ' : Type := Bool ⊕ M.Λ

/-- Internal states of the verifier: a state of `M` and a register holding the
result of the last pop in phases 1 and 2. -/
abbrev σ' : Type := M.σ × Option (Option (M.Γ M.k₀))

/-- What phase 1 does with one input symbol: keep an instance bit (translated
to `M`'s input alphabet), drop a certificate bit. -/
def cls : Bool ⊕ Bool → Option (M.Γ M.k₀) :=
  Sum.elim (fun b => some (e.symm b)) (fun _ => none)

/-- The symbol held in the register (with an irrelevant default). -/
def reg (r : Option (Option (M.Γ M.k₀))) : M.Γ M.k₀ :=
  r.join.getD (e.symm false)

/-- A statement of `M`, relabelled for the verifier. -/
def tr : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Γ' M) (Λ' M) (σ' M)
  | .push k f q => .push (some (some k)) (fun s => f s.1) (tr q)
  | .peek k f q => .peek (some (some k)) (fun s o => (f s.1 o, s.2)) (tr q)
  | .pop k f q => .pop (some (some k)) (fun s o => (f s.1 o, s.2)) (tr q)
  | .load f q => .load (fun s => (f s.1, s.2)) (tr q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr q₁) (tr q₂)
  | .goto f => .goto (fun s => Sum.inr (f s.1))
  | .halt => .halt

/-- The program of the verifier. -/
def prog : Λ' M → TM2.Stmt (Γ' M) (Λ' M) (σ' M)
  | Sum.inl false =>
    .pop none (fun s (o : Option (Bool ⊕ Bool)) => (s.1, o.map (cls M e)))
      (.branch (fun s => s.2.isNone) (.goto fun _ => Sum.inl true)
        (.branch (fun s => s.2.join.isSome)
          (.push (some none) (fun s => reg M e s.2) (.goto fun _ => Sum.inl false))
          (.goto fun _ => Sum.inl false)))
  | Sum.inl true =>
    .pop (some none) (fun s (o : Option (M.Γ M.k₀)) => (s.1, o.map some))
      (.branch (fun s => s.2.isNone) (.goto fun _ => Sum.inr M.main)
        (.push (some (some M.k₀)) (fun s => reg M e s.2) (.goto fun _ => Sum.inl true)))
  | Sum.inr l => tr M (M.m l)

/-- The verifier as a bundled machine. -/
def verifier : FinTM2 where
  K := Option (Option M.K)
  kDecidableEq := inferInstance
  kFin := by
    letI := M.kFin
    exact inferInstance
  k₀ := none
  k₁ := some (some M.k₁)
  Γ := Γ' M
  Λ := Λ' M
  main := Sum.inl false
  ΛFin := by
    letI := M.ΛFin
    exact inferInstance
  σ := σ' M
  initialState := (M.initialState, none)
  σFin := by
    letI := M.σFin
    letI := M.Γk₀Fin
    exact inferInstance
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := prog M e

/-! ### Stacks of the verifier -/

/-- The stacks of the verifier, given its input stack, its scratch stack and
the stacks of `M`. -/
def mkStk (inp : List (Bool ⊕ Bool)) (scr : List (M.Γ M.k₀)) (S : ∀ k, List (M.Γ k)) :
    ∀ k, List (Γ' M k)
  | none => inp
  | some none => scr
  | some (some k) => S k

variable {M}

@[simp] theorem mkStk_inp (inp : List (Bool ⊕ Bool)) (scr : List (M.Γ M.k₀))
    (S : ∀ k, List (M.Γ k)) : mkStk M inp scr S none = inp := rfl

@[simp] theorem mkStk_scr (inp : List (Bool ⊕ Bool)) (scr : List (M.Γ M.k₀))
    (S : ∀ k, List (M.Γ k)) : mkStk M inp scr S (some none) = scr := rfl

@[simp] theorem mkStk_main (inp : List (Bool ⊕ Bool)) (scr : List (M.Γ M.k₀))
    (S : ∀ k, List (M.Γ k)) (k : M.K) : mkStk M inp scr S (some (some k)) = S k := rfl

theorem update_mkStk_inp (inp inp' : List (Bool ⊕ Bool)) (scr : List (M.Γ M.k₀))
    (S : ∀ k, List (M.Γ k)) :
    update (mkStk M inp scr S) none inp' = mkStk M inp' scr S := by
  funext k
  rcases k with _ | _ | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem update_mkStk_scr (inp : List (Bool ⊕ Bool)) (scr scr' : List (M.Γ M.k₀))
    (S : ∀ k, List (M.Γ k)) :
    update (mkStk M inp scr S) (some none) scr' = mkStk M inp scr' S := by
  funext k
  rcases k with _ | _ | k
  · exact update_of_ne (by simp) ..
  · exact update_self ..
  · exact update_of_ne (by simp) ..

theorem update_mkStk_main (inp : List (Bool ⊕ Bool)) (scr : List (M.Γ M.k₀))
    (S : ∀ k, List (M.Γ k)) (k : M.K) (x : List (M.Γ k)) :
    update (mkStk M inp scr S) (some (some k)) x = mkStk M inp scr (update S k x) := by
  funext k'
  rcases k' with _ | _ | k'
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (mkStk M inp scr S) (some (some k')) x (some (some k')) = update S k' x k'
      rw [update_self, update_self]
    · have h' : (some (some k') : Option (Option M.K)) ≠ some (some k) := by simpa using h
      show update (mkStk M inp scr S) (some (some k)) x (some (some k')) = update S k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl

/-! ### Phase 3: simulation of `M` -/

/-- A configuration of `M`, as a configuration of the verifier with the given
register, input stack and scratch stack. -/
def embCfg (r : Option (Option (M.Γ M.k₀))) (inp : List (Bool ⊕ Bool))
    (scr : List (M.Γ M.k₀)) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (Γ' M) (Λ' M) (σ' M) :=
  ⟨c.l.map Sum.inr, (c.var, r), mkStk M inp scr c.stk⟩

theorem stepAux_tr (r : Option (Option (M.Γ M.k₀))) (inp : List (Bool ⊕ Bool))
    (scr : List (M.Γ M.k₀)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (tr M q) (v, r) (mkStk M inp scr S) = embCfg r inp scr (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [tr, update_mkStk_main] using ih _ _
  | peek k f q ih => simpa [tr] using ih _ _
  | pop k f q ih => simpa [tr, update_mkStk_main] using ih _ _
  | load f q ih => simpa [tr] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem step_embCfg (r : Option (Option (M.Γ M.k₀))) (inp : List (Bool ⊕ Bool))
    (scr : List (M.Γ M.k₀)) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.step (prog M e) (embCfg r inp scr c) = (TM2.step M.m c).map (embCfg r inp scr) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l => exact congrArg some (stepAux_tr r inp scr (M.m l) v S)

/-! ### Phase 1: filter the input onto the scratch stack -/

/-- The scratch stack after phase 1 has consumed `w`. -/
def p1out (w : List (Bool ⊕ Bool)) (scr : List (M.Γ M.k₀)) : List (M.Γ M.k₀) :=
  w.foldl (fun s a => (cls M e a).toList ++ s) scr

theorem step_p1_cons (v : M.σ) (r : Option (Option (M.Γ M.k₀))) (a : Bool ⊕ Bool)
    (inp : List (Bool ⊕ Bool)) (scr : List (M.Γ M.k₀)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (prog M e) ⟨some (Sum.inl false), (v, r), mkStk M (a :: inp) scr S⟩ =
      some ⟨some (Sum.inl false), (v, some (cls M e a)),
        mkStk M inp ((cls M e a).toList ++ scr) S⟩ := by
  cases a <;>
    simp [prog, mkStk, update_mkStk_inp, update_mkStk_scr, cls, reg]

theorem step_p1_nil (v : M.σ) (r : Option (Option (M.Γ M.k₀)))
    (scr : List (M.Γ M.k₀)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (prog M e) ⟨some (Sum.inl false), (v, r), mkStk M [] scr S⟩ =
      some ⟨some (Sum.inl true), (v, none), mkStk M [] scr S⟩ := by
  simp [prog, mkStk, update_mkStk_inp]

theorem p1_loop (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List (Bool ⊕ Bool)) :
    ∀ (r : Option (Option (M.Γ M.k₀))) (scr : List (M.Γ M.k₀)),
      ∃ r', (flip bind (TM2.step (prog M e)))^[w.length]
          (some ⟨some (Sum.inl false), (v, r), mkStk M w scr S⟩) =
        some ⟨some (Sum.inl false), (v, r'), mkStk M [] (p1out e w scr) S⟩ := by
  induction w with
  | nil => exact fun r scr => ⟨r, rfl⟩
  | cons a w ih =>
    intro r scr
    obtain ⟨r', hr'⟩ := ih (some (cls M e a)) ((cls M e a).toList ++ scr)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (prog M e))
        (some ⟨some (Sum.inl false), (v, r), mkStk M (a :: w) scr S⟩) =
        some ⟨some (Sum.inl false), (v, some (cls M e a)),
          mkStk M w ((cls M e a).toList ++ scr) S⟩ := step_p1_cons e v r a w scr S
    rw [this, hr']
    rfl

theorem p1out_inl (x : List Bool) (scr : List (M.Γ M.k₀)) :
    p1out e (x.map Sum.inl) scr = (x.map e.symm).reverse ++ scr := by
  induction x generalizing scr with
  | nil => rfl
  | cons b x ih =>
    simp only [List.map_cons, List.reverse_cons, List.append_assoc]
    exact ih _

theorem p1out_inr (c : List Bool) (scr : List (M.Γ M.k₀)) :
    p1out e (c.map Sum.inr) scr = scr := by
  induction c generalizing scr with
  | nil => rfl
  | cons b c ih => exact ih _

theorem p1out_encodePair (x c : List Bool) :
    p1out e (encodePair (x, c)) [] = (x.map e.symm).reverse := by
  unfold encodePair p1out
  rw [List.foldl_append]
  exact (p1out_inr e c _).trans ((p1out_inl e x []).trans (List.append_nil _))

/-! ### Phase 2: move the scratch stack onto `M`'s input stack -/

theorem step_p2_cons (v : M.σ) (r : Option (Option (M.Γ M.k₀))) (g : M.Γ M.k₀)
    (inp : List (Bool ⊕ Bool)) (scr : List (M.Γ M.k₀)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (prog M e) ⟨some (Sum.inl true), (v, r), mkStk M inp (g :: scr) S⟩ =
      some ⟨some (Sum.inl true), (v, some (some g)),
        mkStk M inp scr (update S M.k₀ (g :: S M.k₀))⟩ := by
  simp [prog, mkStk, update_mkStk_scr, update_mkStk_main, reg]

theorem step_p2_nil (v : M.σ) (r : Option (Option (M.Γ M.k₀)))
    (inp : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (prog M e) ⟨some (Sum.inl true), (v, r), mkStk M inp [] S⟩ =
      some ⟨some (Sum.inr M.main), (v, none), mkStk M inp [] S⟩ := by
  simp [prog, mkStk, update_mkStk_scr]

theorem p2_loop (v : M.σ) (inp : List (Bool ⊕ Bool)) (t : List (M.Γ M.k₀)) :
    ∀ (r : Option (Option (M.Γ M.k₀))) (S : ∀ k, List (M.Γ k)),
      ∃ r', (flip bind (TM2.step (prog M e)))^[t.length]
          (some ⟨some (Sum.inl true), (v, r), mkStk M inp t S⟩) =
        some ⟨some (Sum.inl true), (v, r'),
          mkStk M inp [] (update S M.k₀ (t.reverse ++ S M.k₀))⟩ := by
  induction t with
  | nil =>
    intro r S
    refine ⟨r, ?_⟩
    simp [update_eq_self]
  | cons g t ih =>
    intro r S
    obtain ⟨r', hr'⟩ := ih (some (some g)) (update S M.k₀ (g :: S M.k₀))
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (prog M e))
        (some ⟨some (Sum.inl true), (v, r), mkStk M inp (g :: t) S⟩) =
        some ⟨some (Sum.inl true), (v, some (some g)),
          mkStk M inp t (update S M.k₀ (g :: S M.k₀))⟩ := step_p2_cons e v r g inp t S
    rw [this, hr']
    simp [update_idem, update_self]

/-! ### Initial and halting configurations of the verifier -/

theorem initList_verifier (w : List (Bool ⊕ Bool)) :
    initList (verifier M e) w =
      ⟨some (Sum.inl false), (M.initialState, none), mkStk M w [] (fun _ => [])⟩ := by
  unfold initList
  congr 1
  funext k
  rcases k with _ | _ | k <;> rfl

theorem haltList_verifier (out : List (M.Γ M.k₁)) :
    haltList (verifier M e) out = embCfg none [] [] (haltList M out) := by
  unfold haltList embCfg
  congr 1
  funext k
  rcases k with _ | _ | k
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst h
      simp [verifier, mkStk]
      rfl
    · simp [verifier, mkStk, h]

/-! ### The whole run -/

/-- If `M` maps the instance `x` to `out` in `n` steps, the verifier maps the
pair `(x, c)` to `out` in `n + (1 + (|x| + (1 + |(x, c)|)))` steps. -/
theorem verifier_run (x c : List Bool) (out : List (M.Γ M.k₁)) (n : ℕ)
    (hM : (flip bind M.step)^[n] (some (initList M (x.map e.symm))) = some (haltList M out))
    (w : List (Bool ⊕ Bool)) (hw : w = encodePair (x, c)) :
    (flip bind (verifier M e).step)^[n + (1 + (x.length + (1 + (encodePair (x, c)).length)))]
        (some (initList (verifier M e) w)) =
      some (haltList (verifier M e) out) := by
  subst hw
  rw [initList_verifier, haltList_verifier]
  show (flip bind (TM2.step (prog M e)))^[n + (1 + (x.length + (1 + (encodePair (x, c)).length)))]
      (some ⟨some (Sum.inl false), (M.initialState, none),
        mkStk M (encodePair (x, c)) [] (fun _ => [])⟩) =
    some (embCfg none [] [] (haltList M out))
  obtain ⟨r₁, h₁⟩ := p1_loop e M.initialState (fun _ => []) (encodePair (x, c)) none []
  rw [p1out_encodePair] at h₁
  obtain ⟨r₂, h₂⟩ := p2_loop e M.initialState [] (x.map e.symm).reverse none (fun _ => [])
  rw [List.length_reverse, List.length_map, List.reverse_reverse, List.append_nil] at h₂
  have h₃ := iterate_map M.step (TM2.step (prog M e)) (embCfg none [] [])
    (step_embCfg e none [] []) n (some (initList M (x.map e.symm)))
  rw [hM, initList_eq] at h₃
  rw [iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply, h₁,
    iterate_one]
  have s₁ : flip bind (TM2.step (prog M e))
      (some ⟨some (Sum.inl false), (M.initialState, r₁),
        mkStk M [] (x.map e.symm).reverse (fun _ => [])⟩) = _ :=
    step_p1_nil e M.initialState r₁ _ _
  rw [s₁, h₂]
  have s₂ : flip bind (TM2.step (prog M e))
      (some ⟨some (Sum.inl true), (M.initialState, r₂),
        mkStk M [] [] (update (fun _ => []) M.k₀ (x.map e.symm))⟩) = _ :=
    step_p2_nil e M.initialState r₂ _ _
  rw [s₂]
  exact h₃

/-- The step count of `verifier_run` is bounded by a polynomial in the length
of the encoded pair. -/
theorem verifier_time (p : Polynomial ℕ) (x c : List Bool) (k : ℕ) (h : k ≤ p.eval x.length) :
    k + (1 + (x.length + (1 + (encodePair (x, c)).length))) ≤
      (p + (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)).eval (encodePair (x, c)).length := by
  have hlen : (encodePair (x, c)).length = x.length + c.length := by
    simp [encodePair]
  have h₂ : p.eval x.length ≤ p.eval (encodePair (x, c)).length :=
    eval_mono _ (by rw [hlen]; exact Nat.le_add_right _ _)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  omega

end PSubsetNP

open PSubsetNP in
/-- A polynomial-time decider yields a polynomial-time verifier that ignores
its certificate. -/
noncomputable def verifierOfDecider {decide : List Bool → Bool}
    (C : TM2ComputableInPolyTime encodeBits encodeBool decide) :
    TM2ComputableInPolyTime encodePair encodeBool (fun xc : List Bool × List Bool => decide xc.1)
    where
  tm := verifier C.tm C.inputAlphabet
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := C.outputAlphabet
  time := C.time + (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)
  outputsFun := fun xc =>
    { steps := (C.outputsFun xc.1).steps + (1 + (xc.1.length + (1 + (encodePair xc).length)))
      evals_in_steps := verifier_run C.inputAlphabet xc.1 xc.2 _ _
        (C.outputsFun xc.1).evals_in_steps _ (List.map_id _)
      steps_le_m := verifier_time C.time xc.1 xc.2 _ (C.outputsFun xc.1).steps_le_m }

/-- P ⊆ NP: every language decided in polynomial time has a polynomial-time
verifier. The verifier ignores its certificate, and the empty certificate
always suffices. -/
theorem inP_imp_inNP (L : Language Bool) : InP L → InNP L := by
  rintro ⟨decide, hdec, ⟨C⟩⟩
  refine ⟨fun xc => decide xc.1, 0, ⟨verifierOfDecider C⟩, fun x => ?_⟩
  rw [hdec x]
  constructor
  · intro h
    exact ⟨[], by simp, h⟩
  · rintro ⟨c, -, h⟩
    exact h

/-- With P ⊆ NP available, `PEqNP` (stated as NP ⊆ P) is the same as equality
of the two classes. -/
theorem pEqNP_iff_classes_eq : PEqNP ↔ ∀ L : Language Bool, InP L ↔ InNP L :=
  ⟨fun h L => ⟨inP_imp_inNP L, h L⟩, fun h L hL => (h L).mpr hL⟩

#print axioms verifierOfDecider
#print axioms pEqNP_iff_classes_eq
#print axioms inP_imp_inNP

end PvsNpCertificates
