import OMAReductions.R_opg_p_vs_np_R3

/-!
# Scratch check for step `opg-p-vs-np.R3.H1` (never submitted): the conventions are satisfiable

A two-stack machine that runs a finite automaton over its input stack and writes the
automaton's verdict.  It meets the halting convention of `TM2ComputableInTime` (no label,
initial internal state, one letter on the output stack, every other stack empty) after exactly
`|input| + 1` steps.  Consequences, all proved here:

* every regular language is in `PClass`, hence in the excluded class of `H1` (`dfa_mem_EXP`);
* every regular predicate of the encoded pair `encodeBitsWithEnd x ++ w` is a polynomial-time
  verifier (`dfa_verifier`);
* both classes of `H1` contain a common language that is not constant (`nonconstant_in_both`).

So neither class of `H1` is empty or reduced to constants for a reason of convention.
Nothing here proves or refutes `H1`.
-/

open Turing Computability StateTransition Function OMA.S_opg_p_vs_np

namespace R3H1Regular

theorem cfg_ext {K : Type} {Γ : K → Type} {Λ σ : Type} {c c' : TM2.Cfg Γ Λ σ}
    (h1 : c.l = c'.l) (h2 : c.var = c'.var) (h3 : ∀ k, c.stk k = c'.stk k) : c = c' := by
  cases c
  cases c'
  simp only [TM2.Cfg.mk.injEq]
  exact ⟨h1, h2, funext h3⟩

/-- The stacks of the machine below: input `l` on stack `false`, output `o` on stack `true`. -/
def stk (l o : List Bool) : Bool → List Bool :=
  fun k => bif k then o else l

section DFA

variable {S : Type} [Fintype S] (δ : S → Bool → S) (s₀ : S) (out : S → Bool)

/-- Stack `false` is the input, stack `true` the output.  The internal state is the state of the
automaton and a flag "the input stack was found empty".  One statement: pop a letter; if there
was one, update the automaton and loop; otherwise push the verdict, restore the initial internal
state and halt. -/
abbrev dfaTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := S × Bool
  initialState := (s₀, false)
  m := fun _ =>
    TM2.Stmt.pop false
      (fun v o => match o with
        | some b => (δ v.1 b, false)
        | none => (v.1, true))
      (TM2.Stmt.branch (fun v => v.2)
        (TM2.Stmt.push true (fun v => out v.1)
          (TM2.Stmt.load (fun _ => (s₀, false)) TM2.Stmt.halt))
        (TM2.Stmt.goto fun _ => ()))

theorem dfa_step_nil (v : S × Bool) :
    (dfaTM δ s₀ out).step ⟨some (), v, stk [] []⟩ =
      some ⟨none, (s₀, false), stk [] [out v.1]⟩ := by
  refine congrArg some (cfg_ext rfl rfl fun k => ?_)
  cases k <;> rfl

theorem dfa_step_cons (v : S × Bool) (b : Bool) (l : List Bool) :
    (dfaTM δ s₀ out).step ⟨some (), v, stk (b :: l) []⟩ =
      some ⟨some (), (δ v.1 b, false), stk l []⟩ := by
  refine congrArg some (cfg_ext rfl rfl fun k => ?_)
  cases k <;> rfl

theorem dfa_run (l : List Bool) : ∀ v : S × Bool,
    (flip bind (dfaTM δ s₀ out).step)^[l.length + 1] (some ⟨some (), v, stk l []⟩) =
      some ⟨none, (s₀, false), stk [] [out (l.foldl δ v.1)]⟩ := by
  induction l with
  | nil =>
    intro v
    exact dfa_step_nil δ s₀ out v
  | cons b l ih =>
    intro v
    rw [List.length_cons, iterate_succ_apply]
    have h : flip bind (dfaTM δ s₀ out).step (some ⟨some (), v, stk (b :: l) []⟩) =
        some ⟨some (), (δ v.1 b, false), stk l []⟩ := dfa_step_cons δ s₀ out v b l
    rw [h]
    exact ih (δ v.1 b, false)

theorem initList_dfaTM (l : List Bool) :
    initList (dfaTM δ s₀ out) l = ⟨some (), (s₀, false), stk l []⟩ := by
  unfold initList
  refine cfg_ext rfl rfl fun k => ?_
  cases k <;> rfl

theorem haltList_dfaTM (o : List Bool) :
    haltList (dfaTM δ s₀ out) o = ⟨none, (s₀, false), stk [] o⟩ := by
  unfold haltList
  refine cfg_ext rfl rfl fun k => ?_
  cases k <;> rfl

theorem dfa_run' (l : List Bool) (b : Bool) (hb : b = out (l.foldl δ s₀)) :
    (flip bind (dfaTM δ s₀ out).step)^[l.length + 1] (some (initList (dfaTM δ s₀ out) l)) =
      some (haltList (dfaTM δ s₀ out) [b]) := by
  rw [initList_dfaTM, haltList_dfaTM, hb]
  exact dfa_run δ s₀ out l (s₀, false)

/-- The automaton's verdict on the encoded input is computed in `n + 1` steps, whatever the
input encoding. -/
noncomputable def dfaComputable {α : Type} (ea : α → List Bool) :
    TM2ComputableInPolyTime ea encodeBool (fun a : α => out ((ea a).foldl δ s₀)) where
  tm := dfaTM δ s₀ out
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun a :=
    { steps := (ea a).length + 1
      evals_in_steps := by
        have key := dfa_run' δ s₀ out (List.map (Equiv.refl Bool).invFun (ea a))
          (out ((ea a).foldl δ s₀))
          (congrArg (fun l => out (List.foldl δ s₀ l)) (List.map_id (ea a)).symm)
        rw [List.length_map] at key
        exact key
      steps_le_m := by simp }

/-- Every regular language is polynomial-time decidable in the sense of the statement. -/
theorem dfa_mem_PClass : (fun x : List Bool => out (x.foldl δ s₀)) ∈ PClass :=
  ⟨dfaComputable δ s₀ out id⟩

/-- Every regular language is in the excluded class of `H1`. -/
theorem dfa_mem_EXP : (fun x : List Bool => out (x.foldl δ s₀)) ∈
    {L : List Bool → Bool | ∃ (q : Polynomial ℕ)
      (c : Turing.TM2ComputableInTime id encodeBool L), ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n} := by
  refine ⟨Polynomial.X + 1, (dfaComputable δ s₀ out id).toTM2ComputableInTime, fun n => ?_⟩
  show (Polynomial.X + 1 : Polynomial ℕ).eval n ≤ 2 ^ (Polynomial.X + 1 : Polynomial ℕ).eval n
  exact Nat.lt_two_pow_self.le

/-- Every regular predicate of the encoded pair is a polynomial-time verifier. -/
theorem dfa_verifier :
    IsPolyTimeVerifier (fun a : List Bool × List Bool => out ((encodeBitPair a).foldl δ s₀)) :=
  ⟨dfaComputable δ s₀ out encodeBitPair⟩

end DFA

/-! ## A language that is not constant, in both classes of `H1` -/

theorem foldl_const_true (l : List Bool) :
    l.foldl (fun (_ : Bool) (_ : Bool) => true) true = true := by
  induction l with
  | nil => rfl
  | cons c l ih => exact ih

/-- "The input is not empty", as an automaton: the state records that a letter was read. -/
theorem nonempty_mem_EXP : (fun x : List Bool => !x.isEmpty) ∈
    {L : List Bool → Bool | ∃ (q : Polynomial ℕ)
      (c : Turing.TM2ComputableInTime id encodeBool L), ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n} := by
  have h := dfa_mem_EXP (fun (_ : Bool) (_ : Bool) => true) false id
  have e : (fun x : List Bool => id (x.foldl (fun (_ : Bool) (_ : Bool) => true) false)) =
      fun x : List Bool => !x.isEmpty := by
    funext x
    cases x with
    | nil => rfl
    | cons b l => exact foldl_const_true l
  rw [e] at h
  exact h

/-- The first letter of `encodeBitsWithEnd x ++ w` is `true` exactly when `x` is not empty. -/
theorem first_letter (x w : List Bool) :
    (encodeBitPair (x, w)).foldl (fun (s : Option Bool) (b : Bool) => s.orElse fun _ => some b)
      none = some (!x.isEmpty) := by
  have aux : ∀ (l : List Bool) (c : Bool),
      l.foldl (fun (s : Option Bool) (b : Bool) => s.orElse fun _ => some b) (some c) =
        some c := by
    intro l
    induction l with
    | nil =>
      intro c
      rfl
    | cons b l ih =>
      intro c
      exact ih c
  cases x with
  | nil => exact aux _ false
  | cons b l => exact aux _ true

/-- The same language satisfies the "NEXP" clause of `H1`, for every certificate bound `p`:
the verifier looks at the first letter of the encoded pair. -/
theorem nonempty_mem_NEXP (p : Polynomial ℕ) :
    ∃ R : List Bool × List Bool → Bool, IsPolyTimeVerifier R ∧
      ∀ x : List Bool, (fun x : List Bool => !x.isEmpty) x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true := by
  refine ⟨_, dfa_verifier (fun (s : Option Bool) (b : Bool) => s.orElse fun _ => some b) none
    (fun s => s == some true), fun x => ?_⟩
  simp only [first_letter]
  constructor
  · intro h
    exact ⟨[], Nat.zero_le _, by simpa using h⟩
  · rintro ⟨w, -, h⟩
    simpa using h

/-- Both classes of `H1` contain a language that is not constant. -/
theorem nonconstant_in_both :
    ∃ L : List Bool → Bool, L [] = false ∧ L [true] = true ∧
      (∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTimeVerifier R ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) ∧
      L ∈ {L : List Bool → Bool | ∃ (q : Polynomial ℕ)
        (c : Turing.TM2ComputableInTime id encodeBool L), ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n} := by
  refine ⟨fun x => !x.isEmpty, rfl, rfl, ⟨0, ?_⟩, nonempty_mem_EXP⟩
  exact nonempty_mem_NEXP 0

end R3H1Regular

#print axioms R3H1Regular.dfa_mem_PClass
#print axioms R3H1Regular.dfa_mem_EXP
#print axioms R3H1Regular.dfa_verifier
#print axioms R3H1Regular.nonconstant_in_both
