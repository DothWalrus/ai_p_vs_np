import OMAReductions.R_opg_p_vs_np_R3

/-!
# Scratch checks for step `opg-p-vs-np.R3.H1` (never submitted)

Nothing here proves or refutes `H1`.  The file only

* unfolds `H1` down to runs of `FinTM2` machines (`H1_unfolded`), so that the two classes can be
  read off without the bundled structures;
* settles, by proof, the degenerate cases a reader would worry about: a run has at least one
  step, every machine needs linear time, the slices of the excluded class with a constant
  exponent polynomial (in particular `q = 0`, "one step") are empty, the excluded class contains
  `PClass` and is closed under complement.
-/

open Turing Computability StateTransition Function OMA.S_opg_p_vs_np

namespace R3H1Checks

/-! ## The two classes of `H1`, named -/

/-- The excluded class of `H1` ("EXP"). -/
def EXPc : Set (List Bool → Bool) :=
  {L | ∃ (q : Polynomial ℕ) (c : TM2ComputableInTime id encodeBool L),
    ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}

/-- The class `H1` draws its language from ("NEXP", certificate form). -/
def NEXPc : Set (List Bool → Bool) :=
  {L | ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTimeVerifier R ∧
    ∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true}

/-- `H1` says exactly: some language of `NEXPc` is not in `EXPc`. -/
theorem H1_iff : OMA.R_opg_p_vs_np_R3.H1 ↔ ∃ L, L ∈ NEXPc ∧ L ∉ EXPc := by
  constructor
  · rintro ⟨L, p, R, hR, hL, hn⟩
    exact ⟨L, ⟨p, R, hR, hL⟩, hn⟩
  · rintro ⟨L, ⟨p, R, hR, hL⟩, hn⟩
    exact ⟨L, p, R, hR, hL, hn⟩

/-- The exponent is the value of the polynomial at the length (no parsing surprise). -/
example (p : Polynomial ℕ) (x : List Bool) :
    (2 ^ p.eval x.length : ℕ) = 2 ^ (Polynomial.eval (List.length x) p) := rfl

example (b : Bool) : encodeBool b = [b] := rfl

theorem length_encodeBitsWithEnd (x : List Bool) :
    (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b l ih =>
    simp only [encodeBitsWithEnd, List.length_cons, ih]
    omega

theorem length_encodeBitPair (x w : List Bool) :
    (encodeBitPair (x, w)).length = 2 * x.length + 1 + w.length := by
  simp [encodeBitPair, length_encodeBitsWithEnd]

/-! ## Unfolding to runs of machines -/

/-- `tm` (with the two alphabet identifications) turns the input word `inp` into the output
word `out` in at most `T` steps: after exactly `s ≤ T` steps the configuration is the canonical
halting configuration (no label, initial internal state, `out` on the output stack, every other
stack empty). -/
def RunsTo (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁)) (T : ℕ) : Prop :=
  ∃ s : ℕ, s ≤ T ∧ (flip bind tm.step)^[s] (some (initList tm inp)) = some (haltList tm out)

theorem nonempty_outputsInTime_iff (tm : FinTM2) (inp : List (tm.Γ tm.k₀))
    (out : List (tm.Γ tm.k₁)) (T : ℕ) :
    Nonempty (TM2OutputsInTime tm inp (some out) T) ↔ RunsTo tm inp out T := by
  constructor
  · rintro ⟨⟨⟨s, hs⟩, hle⟩⟩
    exact ⟨s, hle, hs⟩
  · rintro ⟨s, hle, hs⟩
    exact ⟨⟨⟨s, hs⟩, hle⟩⟩

/-- Membership in the excluded class, without the bundled structure: a machine and a
polynomial `q` such that every input `x` is decided within `2 ^ q(|x|)` steps. -/
theorem mem_EXPc_iff (L : List Bool → Bool) :
    L ∈ EXPc ↔ ∃ (q : Polynomial ℕ) (tm : FinTM2) (ei : tm.Γ tm.k₀ ≃ Bool)
      (eo : tm.Γ tm.k₁ ≃ Bool), ∀ x : List Bool,
        RunsTo tm (x.map ei.invFun) [eo.invFun (L x)] (2 ^ q.eval x.length) := by
  constructor
  · rintro ⟨q, c, hc⟩
    refine ⟨q, c.tm, c.inputAlphabet, c.outputAlphabet, fun x => ?_⟩
    obtain ⟨⟨s, hs⟩, hle⟩ := c.outputsFun x
    exact ⟨s, le_trans hle (hc x.length), hs⟩
  · rintro ⟨q, tm, ei, eo, h⟩
    refine ⟨q, ⟨⟨tm, ei, eo⟩, fun n => 2 ^ q.eval n, fun x => ?_⟩, fun n => le_rfl⟩
    exact ⟨⟨Classical.choose (h x), (Classical.choose_spec (h x)).2⟩,
      (Classical.choose_spec (h x)).1⟩

/-- A polynomial-time verifier, without the bundled structure: the machine reads
`encodeBitsWithEnd x ++ w` and answers within `t(2|x| + 1 + |w|)` steps. -/
theorem isPolyTimeVerifier_iff (R : List Bool × List Bool → Bool) :
    IsPolyTimeVerifier R ↔ ∃ (t : Polynomial ℕ) (tm : FinTM2) (ei : tm.Γ tm.k₀ ≃ Bool)
      (eo : tm.Γ tm.k₁ ≃ Bool), ∀ x w : List Bool,
        RunsTo tm ((encodeBitsWithEnd x ++ w).map ei.invFun) [eo.invFun (R (x, w))]
          (t.eval (2 * x.length + 1 + w.length)) := by
  constructor
  · rintro ⟨c⟩
    refine ⟨c.time, c.tm, c.inputAlphabet, c.outputAlphabet, fun x w => ?_⟩
    obtain ⟨⟨s, hs⟩, hle⟩ := c.outputsFun (x, w)
    rw [length_encodeBitPair] at hle
    exact ⟨s, hle, hs⟩
  · rintro ⟨t, tm, ei, eo, h⟩
    refine ⟨⟨⟨tm, ei, eo⟩, t, fun a => ?_⟩⟩
    obtain ⟨x, w⟩ := a
    refine ⟨⟨Classical.choose (h x w), (Classical.choose_spec (h x w)).2⟩, ?_⟩
    rw [length_encodeBitPair]
    exact (Classical.choose_spec (h x w)).1

/-- `H1` with every bundled notion unfolded. -/
theorem H1_unfolded : OMA.R_opg_p_vs_np_R3.H1 ↔
    ∃ (L : List Bool → Bool) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      (∃ (t : Polynomial ℕ) (tm : FinTM2) (ei : tm.Γ tm.k₀ ≃ Bool) (eo : tm.Γ tm.k₁ ≃ Bool),
        ∀ x w : List Bool,
          RunsTo tm ((encodeBitsWithEnd x ++ w).map ei.invFun) [eo.invFun (R (x, w))]
            (t.eval (2 * x.length + 1 + w.length))) ∧
      (∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) ∧
      ¬ ∃ (q : Polynomial ℕ) (tm : FinTM2) (ei : tm.Γ tm.k₀ ≃ Bool) (eo : tm.Γ tm.k₁ ≃ Bool),
        ∀ x : List Bool,
          RunsTo tm (x.map ei.invFun) [eo.invFun (L x)] (2 ^ q.eval x.length) := by
  constructor
  · rintro ⟨L, p, R, hR, hL, hn⟩
    exact ⟨L, p, R, (isPolyTimeVerifier_iff R).mp hR, hL, fun h => hn ((mem_EXPc_iff L).mpr h)⟩
  · rintro ⟨L, p, R, hR, hL, hn⟩
    exact ⟨L, p, R, (isPolyTimeVerifier_iff R).mpr hR, hL, fun h => hn ((mem_EXPc_iff L).mp h)⟩

/-! ## Degenerate cases -/

theorem initList_eq (M : FinTM2) (l : List (M.Γ M.k₀)) :
    initList M l = ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ l⟩ := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp
  · simp [h]

theorem haltList_eq (M : FinTM2) (l : List (M.Γ M.k₁)) :
    haltList M l = ⟨none, M.initialState, update (fun _ => []) M.k₁ l⟩ := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [h]

/-- No run has zero steps: the initial configuration carries a label, the halting one none. -/
theorem runsTo_pos (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁)) (T : ℕ)
    (h : RunsTo tm inp out T) : 1 ≤ T := by
  obtain ⟨s, hle, hs⟩ := h
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · rw [initList_eq, haltList_eq] at hs
    have h1 := congrArg TM2.Cfg.l (Option.some.inj hs)
    simp at h1
  · omega

/-- The time function of a decider is at least one everywhere. -/
theorem one_le_time {L : List Bool → Bool} (c : TM2ComputableInTime id encodeBool L) (n : ℕ) :
    1 ≤ c.time n := by
  obtain ⟨⟨s, hs⟩, hle⟩ := c.outputsFun (List.replicate n false)
  have h := runsTo_pos c.tm _ _ (c.time n) ⟨s, by simpa using hle, hs⟩
  exact h

/-- Number of `pop`s in a statement (both branches counted). -/
def popCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | TM2.Stmt.push _ _ q => popCount q
  | TM2.Stmt.peek _ _ q => popCount q
  | TM2.Stmt.pop _ _ q => popCount q + 1
  | TM2.Stmt.load _ q => popCount q
  | TM2.Stmt.branch _ q₁ q₂ => popCount q₁ + popCount q₂
  | TM2.Stmt.goto _ => 0
  | TM2.Stmt.halt => 0

/-- One statement shortens a stack by at most its number of `pop`s. -/
theorem stepAux_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    (S k).length ≤ ((TM2.stepAux s v S).stk k).length + popCount s := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, popCount]
    refine le_trans ?_ (ih v _)
    by_cases h : k = k'
    · subst h
      simp
    · simp [h]
  | peek k' f q ih =>
    simp only [TM2.stepAux, popCount]
    exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, popCount]
    have h1 := ih (f v (S k').head?) (update S k' (S k').tail)
    by_cases h : k = k'
    · subst h
      simp only [update_self, List.length_tail] at h1
      omega
    · simp only [ne_eq, h, not_false_eq_true, update_of_ne] at h1
      omega
  | load a q ih =>
    simp only [TM2.stepAux, popCount]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, popCount]
    cases f v
    · have h2 := ih₂ v S
      simp only [cond_false]
      omega
    · have h1 := ih₁ v S
      simp only [cond_true]
      omega
  | goto f => simp [TM2.stepAux, popCount]
  | halt => simp [TM2.stepAux, popCount]

/-- The largest number of `pop`s in one statement of the machine. -/
noncomputable def maxPop (tm : FinTM2) : ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup (fun l : tm.Λ => popCount (tm.m l))

theorem step_length (tm : FinTM2) (c c' : tm.Cfg) (h : tm.step c = some c') (k : tm.K) :
    (c.stk k).length ≤ (c'.stk k).length + maxPop tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    have h' : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
    subst h'
    refine le_trans (stepAux_length (tm.m l) v S k) (Nat.add_le_add_left ?_ _)
    exact Finset.le_sup (f := fun l : tm.Λ => popCount (tm.m l))
      (@Finset.mem_univ tm.Λ tm.ΛFin l)

theorem iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih

/-- `t` steps shorten a stack by at most `maxPop tm * t`. -/
theorem iterate_length (tm : FinTM2) (k : tm.K) : ∀ (t : ℕ) (c c' : tm.Cfg),
    (flip bind tm.step)^[t] (some c) = some c' →
      (c.stk k).length ≤ (c'.stk k).length + maxPop tm * t := by
  intro t
  induction t with
  | zero =>
    intro c c' h
    simp only [iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    intro c c' h
    rw [iterate_succ_apply'] at h
    cases hmid : (flip bind tm.step)^[t] (some c) with
    | none =>
      rw [hmid] at h
      cases h
    | some c'' =>
      rw [hmid] at h
      have h' : tm.step c'' = some c' := h
      have h1 := ih c c'' hmid
      have h2 := step_length tm c'' c' h' k
      rw [Nat.mul_succ]
      omega

/-- **Linear floor.** A machine that leaves the canonical halting configuration must take its
input off the input stack, a bounded number of letters per step. -/
theorem runsTo_linear (tm : FinTM2) (inp : List (tm.Γ tm.k₀)) (b : tm.Γ tm.k₁) (T : ℕ)
    (h : RunsTo tm inp [b] T) : inp.length ≤ maxPop tm * T + 1 := by
  obtain ⟨s, hle, hs⟩ := h
  have h1 := iterate_length tm tm.k₀ s _ _ hs
  rw [initList_eq, haltList_eq] at h1
  simp only [update_self] at h1
  have h2 : ((update (fun _ => []) tm.k₁ [b] : ∀ k, List (tm.Γ k)) tm.k₀).length ≤ 1 := by
    by_cases hk : tm.k₀ = tm.k₁
    · rw [hk]
      simp
    · simp [hk]
  have h3 : maxPop tm * s ≤ maxPop tm * T := Nat.mul_le_mul_left _ hle
  omega

/-- Every decider in the sense of `H1` needs linear time: `n ≤ d * time n + 1`. -/
theorem linear_floor {L : List Bool → Bool} (c : TM2ComputableInTime id encodeBool L) (n : ℕ) :
    n ≤ maxPop c.tm * c.time n + 1 := by
  obtain ⟨⟨s, hs⟩, hle⟩ := c.outputsFun (List.replicate n false)
  have h := runsTo_linear c.tm _ (c.outputAlphabet.invFun (L (List.replicate n false)))
    (c.time n) ⟨s, by simpa using hle, hs⟩
  simpa using h

/-- No decider has a bounded time function. -/
theorem no_bounded_time {L : List Bool → Bool} (c : TM2ComputableInTime id encodeBool L)
    (B : ℕ) : ¬ ∀ n : ℕ, c.time n ≤ B := by
  intro h
  have h1 := linear_floor c (maxPop c.tm * B + 2)
  have h2 : maxPop c.tm * c.time (maxPop c.tm * B + 2) ≤ maxPop c.tm * B :=
    Nat.mul_le_mul_left _ (h _)
  omega

/-- The slice of the excluded class with a constant exponent polynomial is empty.  With
`a = 0` this is the zero polynomial of the question "can anything be decided in one step?". -/
theorem const_slice_empty (a : ℕ) (L : List Bool → Bool) :
    ¬ ∃ c : TM2ComputableInTime id encodeBool L,
      ∀ n : ℕ, c.time n ≤ 2 ^ (Polynomial.C a : Polynomial ℕ).eval n := by
  rintro ⟨c, hc⟩
  exact no_bounded_time c (2 ^ a) (fun n => by simpa using hc n)

theorem zero_slice_empty (L : List Bool → Bool) :
    ¬ ∃ c : TM2ComputableInTime id encodeBool L,
      ∀ n : ℕ, c.time n ≤ 2 ^ (0 : Polynomial ℕ).eval n := by
  rintro ⟨c, hc⟩
  exact no_bounded_time c 1 (fun n => by simpa using hc n)

/-! ## The excluded class is not artificially small -/

/-- A polynomial with natural coefficients is below `2 ^ q` for a polynomial `q`. -/
theorem poly_le_two_pow (t : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ n : ℕ, t.eval n ≤ 2 ^ q.eval n := by
  induction t using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun n => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_one]
    calc p.eval n + q.eval n ≤ 2 ^ a.eval n + 2 ^ b.eval n := Nat.add_le_add (ha n) (hb n)
      _ ≤ 2 ^ (a.eval n + b.eval n) + 2 ^ (a.eval n + b.eval n) := by
        apply Nat.add_le_add <;> apply Nat.pow_le_pow_right <;> omega
      _ = 2 ^ (a.eval n + b.eval n + 1) := by ring
  | monomial k a =>
    refine ⟨Polynomial.C a + Polynomial.C k * Polynomial.X, fun n => ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    calc a * n ^ k ≤ 2 ^ a * (2 ^ n) ^ k :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)
      _ = 2 ^ (a + k * n) := by rw [pow_add, ← pow_mul, mul_comm n k]

/-- `P ⊆ EXP` for the formal classes. -/
theorem PClass_subset_EXPc : PClass ⊆ EXPc := by
  rintro L ⟨c⟩
  obtain ⟨q, hq⟩ := poly_le_two_pow c.time
  exact ⟨q, c.toTM2ComputableInTime, fun n => hq n⟩

/-- The excluded class is closed under complement: relabel the output alphabet. -/
theorem EXPc_compl {L : List Bool → Bool} (h : L ∈ EXPc) : (fun x => !L x) ∈ EXPc := by
  obtain ⟨q, c, hc⟩ := h
  refine ⟨q, ⟨⟨c.tm, c.inputAlphabet, c.outputAlphabet.trans Equiv.boolNot⟩, c.time,
    fun x => ?_⟩, hc⟩
  have e : List.map (c.outputAlphabet.trans Equiv.boolNot).invFun (encodeBool (!L x)) =
      List.map c.outputAlphabet.invFun (encodeBool (L x)) := by
    simp [encodeBool]
  rw [e]
  exact c.outputsFun x

/-! ## What a reduction through `NEXP ≠ coNEXP` would look like

Not a recommendation: the second hypothesis is an open problem at least as strong as `H1`. -/

theorem H1_of_NEXP_ne_coNEXP (hsub : EXPc ⊆ NEXPc)
    (hsep : ∃ L, L ∈ NEXPc ∧ (fun x => !L x) ∉ NEXPc) : OMA.R_opg_p_vs_np_R3.H1 := by
  obtain ⟨L, hL, hco⟩ := hsep
  exact H1_iff.mpr ⟨L, hL, fun hE => hco (hsub (EXPc_compl hE))⟩

/-! ## Restatements that pin the existential (same open core, nothing gained) -/

/-- `H1` says exactly that the first class is not contained in the second. -/
theorem H1_iff_not_subset : OMA.R_opg_p_vs_np_R3.H1 ↔ ¬ NEXPc ⊆ EXPc := by
  rw [H1_iff, Set.not_subset]

/-- Certificates of length at most `2 ^ |x|` ("NE ⊄ EXP"): formally stronger than `H1`
(take `p = X`); equivalent to it by padding, which is not formalized here. -/
theorem H1_of_linear_exponent
    (h : ∃ (L : List Bool → Bool) (R : List Bool × List Bool → Bool), IsPolyTimeVerifier R ∧
      (∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ x.length ∧ R (x, w) = true) ∧ L ∉ EXPc) :
    OMA.R_opg_p_vs_np_R3.H1 := by
  obtain ⟨L, R, hR, hL, hn⟩ := h
  exact ⟨L, Polynomial.X, R, hR, by simpa using hL, hn⟩

open Classical in
/-- One explicit verifier and bound (for example a NEXP-complete problem): `H1` follows from
"its verifier is polynomial-time" and "its language is not in the excluded class". -/
theorem H1_of_instance (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (hR : IsPolyTimeVerifier R)
    (hn : (fun x : List Bool =>
      decide (∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true)) ∉ EXPc) :
    OMA.R_opg_p_vs_np_R3.H1 :=
  ⟨_, p, R, hR, fun x => by simp, hn⟩

/-- With `H2` and `H3` proved (both are merged), `H1` alone gives the root statement. -/
example (h1 : OMA.R_opg_p_vs_np_R3.H1) (h2 : OMA.R_opg_p_vs_np_R3.H2)
    (h3 : OMA.R_opg_p_vs_np_R3.H3) : PClass ≠ NPClass :=
  OMA.R_opg_p_vs_np_R3.main h1 h2 h3

end R3H1Checks

#print axioms R3H1Checks.H1_unfolded
#print axioms R3H1Checks.one_le_time
#print axioms R3H1Checks.linear_floor
#print axioms R3H1Checks.const_slice_empty
#print axioms R3H1Checks.zero_slice_empty
#print axioms R3H1Checks.PClass_subset_EXPc
#print axioms R3H1Checks.EXPc_compl
#print axioms R3H1Checks.H1_of_NEXP_ne_coNEXP
#print axioms R3H1Checks.H1_iff_not_subset
#print axioms R3H1Checks.H1_of_linear_exponent
#print axioms R3H1Checks.H1_of_instance
#print axioms R3H1Checks.H1_iff
#print axioms R3H1Checks.mem_EXPc_iff
#print axioms R3H1Checks.isPolyTimeVerifier_iff
#print axioms R3H1Checks.stepAux_length
#print axioms R3H1Checks.runsTo_linear
#print axioms R3H1Checks.no_bounded_time
