module

public import PvsNpCertificates.DiagonalUpper
public import PvsNpCertificates.Closure
import Mathlib.Tactic

/-!
Exponential time, and NP ⊆ EXP, for the machine model of `Statement.lean`.

    def InEXP (L : Language Bool) : Prop :=
      ∃ p : Polynomial ℕ, DecidableInTime L (fun n => 2 ^ p.eval n)
    theorem DecidableInTime.mono : DecidableInTime L T → (∀ n, T n ≤ T' n) → DecidableInTime L T'
    theorem inEXP_of_inP : InP L → InEXP L
    theorem inEXP_complement : InEXP L → InEXP (complement L)
    theorem exists_inEXP_not_inP : ∃ L, InEXP L ∧ ¬ InP L
    theorem pNeNP_or_np_ne_exp : PNeNP ∨ ∃ L, InEXP L ∧ ¬ InNP L
    theorem inEXP_of_inNP : InNP L → InEXP L
    theorem inEXP_of_inCoNP : InCoNP L → InEXP L
    theorem pNeNP_or_np_ssubset_exp :
        (∀ L, InNP L → InEXP L) ∧ (PNeNP ∨ ∃ L, InEXP L ∧ ¬ InNP L)

Here `DecidableInTime L T` (from `DiagonalUpper.lean`) says that a machine
deciding `L` halts within `T n` steps on every input of length `n`.

## Status

All stages are complete and nothing in this file is conditional: every
statement above is proved, with no hypotheses beyond those displayed.

* Stage S0 (Part 1): `InEXP`, monotonicity in the time bound, P ⊆ EXP,
  closure under complement, EXP ⊄ P and the disjunction
  `pNeNP_or_np_ne_exp`. The disjunction does not use NP ⊆ EXP: if `PEqNP`
  holds, the diagonal language of `Diagonal.lean` is in EXP and not in P = NP.
* Stage S1 (Part 2): the enumeration machine `ExpTime.enTM` and the
  combinator `ExpTime.enum_computes`, with correctness and a time bound.
* Stage S2 (Parts 3 to 6): `inEXP_of_inNP`.
* Stage S3: `pNeNP_or_np_ssubset_exp`, which adds the inclusion NP ⊆ EXP to
  the disjunction, so that its second alternative says NP is a proper
  subclass of EXP.

## The construction

Let `V` be a verifier for `L` with certificate bound `p`, and `P = p + 1`.
A state of the search is a string

    fuel marks (used, then unused) ++ instance bits ++ counter bits ++ [flag]

(`ExpTime.EState`, `ExpTime.encSt`). The counter has the fixed length
`P(n)` and is read least significant bit first; it denotes the certificate
`dec c`, obtained by dropping leading `false`s and one `true`, so the
counters of length `p(n) + 1` denote exactly the certificates of length at
most `p(n)`. The decider is a composition of five machines.

1. `padPoly` of `Universal.lean` pads the instance with `P(n)` blanks.
2. The doubling machine `expMachine` of `DiagonalUpper.lean` writes
   `2 ^ (P(n) + n)` ticks and three copies of the padded instance.
3. A transducer lays out the initial state `ExpTime.npStart`: the ticks
   become unused fuel, the instance bits of the first copy stay, the blanks of
   the second copy become the counter zero (`ExpTime.front_eq`).
4. The enumeration machine `ExpTime.enTM`, the one machine written by hand
   in this file. It embeds a machine `M` computing a Boolean function `g` of
   states and repeats a round: copy the state to `M`'s input stack, keeping
   it; run `M`; then make one pass of a length-preserving finite-state map
   over the state, started in a state given by `M`'s answer. It stops after
   the first round whose pass ends in a state satisfying `fin`
   (`ExpTime.en_run`, `ExpTime.enum_computes`). Here `g` runs `V` on the
   instance and the current certificate (a transducer composed with `V`,
   `ExpTime.check_computes`), and the pass uses one fuel mark, increments the
   counter and ors `V`'s answer into the flag (`ExpTime.upδ`,
   `ExpTime.np_pass`); the last round is the one that finds no unused fuel.
5. A transducer outputs the flag.

After `2 ^ (P(n) + n) + 1` rounds the flag is the disjunction of `V` over
the counters `inc^[i] 0`, and these include every counter of length `P(n)`
(`ExpTime.inc_cover`). Each round costs the polynomial time of `g` on a state
of length about `2 ^ (P(n) + n)`, so the total is `2 ^ poly(n)`; the
bookkeeping is done with the predicates `ExpTime.PB` and `ExpTime.EP`. No
attempt is made to keep the exponent small.

## What this is and is not

This is classical material: exhaustive search over certificates, together
with the diagonal language of the deterministic time hierarchy. It has no
bearing on whether P = NP beyond the stated disjunction: it does not say
which of `PNeNP` and "some EXP language is not in NP" holds, and it proves
neither `PEqNP` nor `PNeNP`.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability StateTransition Function

/-! ## Part 1. Exponential time -/

/-- `L` is in EXP: decided by a machine within `2 ^ p(n)` steps for some
polynomial `p`. -/
def InEXP (L : Language Bool) : Prop :=
  ∃ p : Polynomial ℕ, DecidableInTime L (fun n => 2 ^ p.eval n)

/-- A time bound may be increased. -/
theorem DecidableInTime.mono {L : Language Bool} {T T' : ℕ → ℕ} (h : DecidableInTime L T)
    (hT : ∀ n, T n ≤ T' n) : DecidableInTime L T' := by
  obtain ⟨d, hd, M, hM⟩ := h
  exact ⟨d, hd, (DiagonalUpper.ComputesWithin.mono ⟨M, fun n => le_of_eq (congrFun hM n)⟩ hT).exact⟩

/-- `DecidableInTime` in terms of `ComputesWithin`. -/
theorem decidableInTime_iff_computesWithin (L : Language Bool) (T : ℕ → ℕ) :
    DecidableInTime L T ↔ ∃ d : List Bool → Bool, (∀ x, x ∈ L ↔ d x = true) ∧
      DiagonalUpper.ComputesWithin encodeBits encodeBool d T := by
  constructor
  · rintro ⟨d, hd, M, hM⟩
    exact ⟨d, hd, M, fun n => le_of_eq (congrFun hM n)⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, h.exact⟩

/-- P is contained in EXP. -/
theorem inEXP_of_inP {L : Language Bool} (h : InP L) : InEXP L := by
  obtain ⟨p, hp⟩ := (inP_iff_decidableInTime L).mp h
  exact ⟨p, hp.mono fun n => le_of_lt Nat.lt_two_pow_self⟩

/-- EXP is closed under complement. -/
theorem inEXP_complement {L : Language Bool} (h : InEXP L) : InEXP (complement L) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨d, hd, hc⟩ := (decidableInTime_iff_computesWithin L _).mp hp
  refine ⟨p, (decidableInTime_iff_computesWithin _ _).mpr ⟨fun x => !d x, fun x => ?_, hc.not⟩⟩
  change x ∉ L ↔ (!d x) = true
  rw [hd x]
  cases d x <;> decide

/-- A language in EXP that is not in P (the diagonal language). -/
theorem exists_inEXP_not_inP : ∃ L : Language Bool, InEXP L ∧ ¬ InP L := by
  obtain ⟨L, C, hC, hn⟩ := exists_expTime_not_polyTime
  refine ⟨L, ⟨Polynomial.C C + Polynomial.C 3 * Polynomial.X, hC.mono fun n => ?_⟩, fun h => ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (le_of_lt Nat.lt_two_pow_self)
  · obtain ⟨p, hp⟩ := (inP_iff_decidableInTime L).mp h
    exact hn p hp

/-- "P ≠ NP or NP ≠ EXP", in the form: either some NP language is not in P,
or some EXP language is not in NP. -/
theorem pNeNP_or_np_ne_exp : PNeNP ∨ ∃ L : Language Bool, InEXP L ∧ ¬ InNP L := by
  by_cases h : PEqNP
  · obtain ⟨L, hL, hn⟩ := exists_inEXP_not_inP
    exact Or.inr ⟨L, hL, fun hNP => hn (h L hNP)⟩
  · exact Or.inl (pNeNP_iff_not_pEqNP.mpr h)

namespace ExpTime

open PSubsetNP _root_.PvsNpCertificates.Composition SingleTapeToStack DiagonalUpper

/-! ## Part 2. The enumeration machine

Given a machine `M` we build a machine with an io stack (input and output),
a scratch stack and the stacks of `M`. After moving the input to the scratch
stack (phase 1) it repeats a round:

2. pop the scratch stack onto the io stack and, translated, onto `M`'s input
   stack;
3. run `M`, relabelled; `halt` becomes a jump to phase 4;
4. pop `M`'s one-symbol output and start the update pass in the state it
   determines;
5. pop the io stack onto the scratch stack through the finite-state map `δ`.

If the final state of the pass satisfies `fin` the scratch stack is moved to
the io stack and the machine halts (phase 7); otherwise the next round starts
at phase 2. -/

/-- The loops of the enumeration machine other than the embedded machine. -/
inductive EnPh
  | p1 | p2 | p4 | p5 | p7
  deriving DecidableEq

instance : Fintype EnPh :=
  ⟨{.p1, .p2, .p4, .p5, .p7}, fun k => by cases k <;> simp⟩

/-- One pass of a length-preserving finite-state map over a string: the final
state and the output. -/
def passRun {A S : Type} (δ : S → A → S × A) : S → List A → S × List A
  | s, [] => (s, [])
  | s, a :: l => ((passRun δ (δ s a).1 l).1, (δ s a).2 :: (passRun δ (δ s a).1 l).2)

theorem passRun_length {A S : Type} (δ : S → A → S × A) (l : List A) :
    ∀ s, (passRun δ s l).2.length = l.length := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih =>
    intro s
    show ((passRun δ (δ s a).1 l).2).length + 1 = l.length + 1
    rw [ih]

section Machine

variable (M : FinTM2) (A S : Type)

/-- Stack alphabets. `none` is the io stack, `some none` is the scratch
stack, `some (some k)` is stack `k` of `M`. -/
abbrev enΓ : Option (Option M.K) → Type
  | none => A
  | some none => A
  | some (some k) => M.Γ k

/-- Labels: the five loops and the labels of `M`. -/
abbrev enΛ : Type := EnPh ⊕ M.Λ

/-- Internal states: a state of `M`, a register for the symbol in transit and
the state of the update pass. -/
abbrev enσ : Type := M.σ × Option A × S

/-- A statement of `M`, relabelled; `halt` jumps to phase 4. -/
def enTr : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (enΓ M A) (enΛ M) (enσ M A S)
  | .push k f q => .push (some (some k)) (fun s => f s.1) (enTr q)
  | .peek k f q => .peek (some (some k)) (fun s o => (f s.1 o, s.2)) (enTr q)
  | .pop k f q => .pop (some (some k)) (fun s o => (f s.1 o, s.2)) (enTr q)
  | .load f q => .load (fun s => (f s.1, s.2)) (enTr q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (enTr q₁) (enTr q₂)
  | .goto f => .goto (fun s => Sum.inr (f s.1))
  | .halt => .goto (fun _ => Sum.inl .p4)

variable (e : A → M.Γ M.k₀) (a₀ : A) (s₀ : S) (ini : M.Γ M.k₁ → S) (δ : S → A → S × A)
  (fin : S → Bool)

/-- The program. -/
def enProg : enΛ M → TM2.Stmt (enΓ M A) (enΛ M) (enσ M A S)
  | Sum.inl .p1 =>
    .pop none (fun s (o : Option A) => (s.1, o, s.2.2))
      (.branch (fun s => s.2.1.isNone) (.goto fun _ => Sum.inl .p2)
        (.push (some none) (fun s => s.2.1.getD a₀) (.goto fun _ => Sum.inl .p1)))
  | Sum.inl .p2 =>
    .pop (some none) (fun s (o : Option A) => (s.1, o, s.2.2))
      (.branch (fun s => s.2.1.isNone) (.goto fun _ => Sum.inr M.main)
        (.push none (fun s => s.2.1.getD a₀)
          (.push (some (some M.k₀)) (fun s => e (s.2.1.getD a₀)) (.goto fun _ => Sum.inl .p2))))
  | Sum.inl .p4 =>
    .pop (some (some M.k₁))
      (fun s (o : Option (M.Γ M.k₁)) => (s.1, none, (o.map ini).getD s₀))
      (.goto fun _ => Sum.inl .p5)
  | Sum.inl .p5 =>
    .pop none (fun s (o : Option A) =>
        (s.1, o.map (fun a => (δ s.2.2 a).2), (o.map (fun a => (δ s.2.2 a).1)).getD s.2.2))
      (.branch (fun s => s.2.1.isNone)
        (.branch (fun s => fin s.2.2) (.goto fun _ => Sum.inl .p7) (.goto fun _ => Sum.inl .p2))
        (.push (some none) (fun s => s.2.1.getD a₀) (.goto fun _ => Sum.inl .p5)))
  | Sum.inl .p7 =>
    .pop (some none) (fun s (o : Option A) => (s.1, o, s.2.2))
      (.branch (fun s => s.2.1.isNone) (.load (fun s => (s.1, none, s₀)) .halt)
        (.push none (fun s => s.2.1.getD a₀) (.goto fun _ => Sum.inl .p7)))
  | Sum.inr l => enTr M A S (M.m l)

/-- The enumeration machine. -/
def enTM [Fintype A] [Fintype S] : FinTM2 where
  K := Option (Option M.K)
  kDecidableEq := inferInstance
  kFin := by
    letI := M.kFin
    exact inferInstance
  k₀ := none
  k₁ := none
  Γ := enΓ M A
  Λ := enΛ M
  main := Sum.inl .p1
  ΛFin := by
    letI := M.ΛFin
    exact inferInstance
  σ := enσ M A S
  initialState := (M.initialState, none, s₀)
  σFin := by
    letI := M.σFin
    exact inferInstance
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := enProg M A S e a₀ s₀ ini δ fin

/-- The stacks of the machine. -/
def enStk (io scr : List A) (St : ∀ k, List (M.Γ k)) : ∀ k, List (enΓ M A k)
  | none => io
  | some none => scr
  | some (some k) => St k

variable {M A S}

@[simp] theorem enStk_io (io scr : List A) (St : ∀ k, List (M.Γ k)) :
    enStk M A io scr St none = io := rfl

@[simp] theorem enStk_scr (io scr : List A) (St : ∀ k, List (M.Γ k)) :
    enStk M A io scr St (some none) = scr := rfl

@[simp] theorem enStk_main (io scr : List A) (St : ∀ k, List (M.Γ k)) (k : M.K) :
    enStk M A io scr St (some (some k)) = St k := rfl

theorem en_update_io (io io' scr : List A) (St : ∀ k, List (M.Γ k)) :
    update (enStk M A io scr St) none io' = enStk M A io' scr St := by
  funext k
  rcases k with _ | _ | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem en_update_scr (io scr scr' : List A) (St : ∀ k, List (M.Γ k)) :
    update (enStk M A io scr St) (some none) scr' = enStk M A io scr' St := by
  funext k
  rcases k with _ | _ | k
  · exact update_of_ne (by simp) ..
  · exact update_self ..
  · exact update_of_ne (by simp) ..

theorem en_update_main (io scr : List A) (St : ∀ k, List (M.Γ k)) (k : M.K)
    (x : List (M.Γ k)) :
    update (enStk M A io scr St) (some (some k)) x = enStk M A io scr (update St k x) := by
  funext k'
  rcases k' with _ | _ | k'
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (enStk M A io scr St) (some (some k')) x (some (some k')) = update St k' x k'
      rw [update_self, update_self]
    · have h' : (some (some k') : Option (Option M.K)) ≠ some (some k) := by simpa using h
      show update (enStk M A io scr St) (some (some k)) x (some (some k')) = update St k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl

theorem enStk_nil : enStk M A [] [] (fun _ => []) = fun _ => [] := by
  funext k
  rcases k with _ | _ | k <;> rfl

/-- A configuration of `M` as a configuration of the machine. A halted
configuration of `M` becomes the entry point of phase 4. -/
def enEmb (r : Option A) (a : S) (io scr : List A) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (enΓ M A) (enΛ M) (enσ M A S) :=
  ⟨some (c.l.elim (Sum.inl .p4) Sum.inr), (c.var, r, a), enStk M A io scr c.stk⟩

theorem en_stepAux_tr (r : Option A) (a : S) (io scr : List A)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (St : ∀ k, List (M.Γ k)) :
    TM2.stepAux (enTr M A S q) (v, r, a) (enStk M A io scr St) =
      enEmb r a io scr (TM2.stepAux q v St) := by
  induction q generalizing v St with
  | push k f q ih => simpa [enTr, en_update_main] using ih _ _
  | peek k f q ih => simpa [enTr] using ih _ _
  | pop k f q ih => simpa [enTr, en_update_main] using ih _ _
  | load f q ih => simpa [enTr] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [enTr, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem en_step_emb (r : Option A) (a : S) (io scr : List A)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin) (enEmb r a io scr c) =
      some (enEmb r a io scr c') := by
  obtain ⟨l, v, St⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M.m l) v St) = some c' := h
    cases h'
    exact congrArg some (en_stepAux_tr r a io scr (M.m l) v St)

/-! ### Single steps of the loops -/

theorem en_step_1_cons (v : M.σ) (r : Option A) (a : S) (s : A) (io scr : List A)
    (St : ∀ k, List (M.Γ k)) :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin)
        ⟨some (Sum.inl .p1), (v, r, a), enStk M A (s :: io) scr St⟩ =
      some ⟨some (Sum.inl .p1), (v, some s, a), enStk M A io (s :: scr) St⟩ := by
  simp [TM2.step, enProg, TM2.stepAux, en_update_io, en_update_scr]

theorem en_step_1_nil (v : M.σ) (r : Option A) (a : S) (scr : List A)
    (St : ∀ k, List (M.Γ k)) :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin)
        ⟨some (Sum.inl .p1), (v, r, a), enStk M A [] scr St⟩ =
      some ⟨some (Sum.inl .p2), (v, none, a), enStk M A [] scr St⟩ := by
  simp [TM2.step, enProg, TM2.stepAux, en_update_io]

theorem en_step_2_cons (v : M.σ) (r : Option A) (a : S) (s : A) (io scr : List A)
    (St : ∀ k, List (M.Γ k)) :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin)
        ⟨some (Sum.inl .p2), (v, r, a), enStk M A io (s :: scr) St⟩ =
      some ⟨some (Sum.inl .p2), (v, some s, a),
        enStk M A (s :: io) scr (update St M.k₀ (e s :: St M.k₀))⟩ := by
  simp [TM2.step, enProg, TM2.stepAux, en_update_io, en_update_scr, en_update_main]

theorem en_step_2_nil (v : M.σ) (r : Option A) (a : S) (io : List A)
    (St : ∀ k, List (M.Γ k)) :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin)
        ⟨some (Sum.inl .p2), (v, r, a), enStk M A io [] St⟩ =
      some ⟨some (Sum.inr M.main), (v, none, a), enStk M A io [] St⟩ := by
  simp [TM2.step, enProg, TM2.stepAux, en_update_scr]

theorem en_step_4 (v : M.σ) (r : Option A) (a : S) (y : M.Γ M.k₁) (io scr : List A)
    (St : ∀ k, List (M.Γ k)) :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin)
        ⟨some (Sum.inl .p4), (v, r, a), enStk M A io scr (update St M.k₁ [y])⟩ =
      some ⟨some (Sum.inl .p5), (v, none, ini y), enStk M A io scr (update St M.k₁ [])⟩ := by
  simp [TM2.step, enProg, TM2.stepAux, en_update_main]

theorem en_step_5_cons (v : M.σ) (r : Option A) (a : S) (s : A) (io scr : List A)
    (St : ∀ k, List (M.Γ k)) :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin)
        ⟨some (Sum.inl .p5), (v, r, a), enStk M A (s :: io) scr St⟩ =
      some ⟨some (Sum.inl .p5), (v, some (δ a s).2, (δ a s).1),
        enStk M A io ((δ a s).2 :: scr) St⟩ := by
  simp [TM2.step, enProg, TM2.stepAux, en_update_io, en_update_scr]

theorem en_step_5_done (v : M.σ) (r : Option A) (a : S) (scr : List A)
    (St : ∀ k, List (M.Γ k)) (h : fin a = true) :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin)
        ⟨some (Sum.inl .p5), (v, r, a), enStk M A [] scr St⟩ =
      some ⟨some (Sum.inl .p7), (v, none, a), enStk M A [] scr St⟩ := by
  simp [TM2.step, enProg, TM2.stepAux, en_update_io, h]

theorem en_step_5_more (v : M.σ) (r : Option A) (a : S) (scr : List A)
    (St : ∀ k, List (M.Γ k)) (h : fin a = false) :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin)
        ⟨some (Sum.inl .p5), (v, r, a), enStk M A [] scr St⟩ =
      some ⟨some (Sum.inl .p2), (v, none, a), enStk M A [] scr St⟩ := by
  simp [TM2.step, enProg, TM2.stepAux, en_update_io, h]

theorem en_step_7_cons (v : M.σ) (r : Option A) (a : S) (s : A) (io scr : List A)
    (St : ∀ k, List (M.Γ k)) :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin)
        ⟨some (Sum.inl .p7), (v, r, a), enStk M A io (s :: scr) St⟩ =
      some ⟨some (Sum.inl .p7), (v, some s, a), enStk M A (s :: io) scr St⟩ := by
  simp [TM2.step, enProg, TM2.stepAux, en_update_io, en_update_scr]

theorem en_step_7_nil (v : M.σ) (r : Option A) (a : S) (io : List A)
    (St : ∀ k, List (M.Γ k)) :
    TM2.step (enProg M A S e a₀ s₀ ini δ fin)
        ⟨some (Sum.inl .p7), (v, r, a), enStk M A io [] St⟩ =
      some ⟨none, (v, none, s₀), enStk M A io [] St⟩ := by
  simp [TM2.step, enProg, TM2.stepAux, en_update_scr]

/-! ### The loops -/

theorem en_loop_1 (v : M.σ) (a : S) (St : ∀ k, List (M.Γ k)) (w : List A) :
    ∀ (r : Option A) (scr : List A), ∃ r',
      Reach (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) w.length
        ⟨some (Sum.inl .p1), (v, r, a), enStk M A w scr St⟩
        ⟨some (Sum.inl .p1), (v, r', a), enStk M A [] (w.reverse ++ scr) St⟩ := by
  induction w with
  | nil => exact fun r scr => ⟨r, Reach.refl _ _⟩
  | cons s w ih =>
    intro r scr
    obtain ⟨r', h⟩ := ih (some s) (s :: scr)
    refine ⟨r', ?_⟩
    have h' := Reach.head (en_step_1_cons e a₀ s₀ ini δ fin v r a s w scr St) h
    simpa using h'

theorem en_loop_2 (v : M.σ) (a : S) (u : List A) :
    ∀ (r : Option A) (io : List A) (St : ∀ k, List (M.Γ k)), ∃ r',
      Reach (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) u.length
        ⟨some (Sum.inl .p2), (v, r, a), enStk M A io u St⟩
        ⟨some (Sum.inl .p2), (v, r', a), enStk M A (u.reverse ++ io) []
          (update St M.k₀ ((u.map e).reverse ++ St M.k₀))⟩ := by
  induction u with
  | nil =>
    intro r io St
    refine ⟨r, ?_⟩
    have := Reach.refl (TM2.step (enProg M A S e a₀ s₀ ini δ fin))
      (⟨some (Sum.inl .p2), (v, r, a), enStk M A io [] St⟩ : TM2.Cfg _ _ _)
    simpa [update_eq_self] using this
  | cons s u ih =>
    intro r io St
    obtain ⟨r', h⟩ := ih (some s) (s :: io) (update St M.k₀ (e s :: St M.k₀))
    refine ⟨r', ?_⟩
    have h' := Reach.head (en_step_2_cons e a₀ s₀ ini δ fin v r a s io u St) h
    simpa [update_idem, update_self] using h'

theorem en_loop_5 (v : M.σ) (St : ∀ k, List (M.Γ k)) (w : List A) :
    ∀ (r : Option A) (a : S) (scr : List A), ∃ r',
      Reach (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) w.length
        ⟨some (Sum.inl .p5), (v, r, a), enStk M A w scr St⟩
        ⟨some (Sum.inl .p5), (v, r', (passRun δ a w).1),
          enStk M A [] ((passRun δ a w).2.reverse ++ scr) St⟩ := by
  induction w with
  | nil => exact fun r a scr => ⟨r, Reach.refl _ _⟩
  | cons s w ih =>
    intro r a scr
    obtain ⟨r', h⟩ := ih (some (δ a s).2) (δ a s).1 ((δ a s).2 :: scr)
    refine ⟨r', ?_⟩
    have h' := Reach.head (en_step_5_cons e a₀ s₀ ini δ fin v r a s w scr St) h
    simpa [passRun] using h'

theorem en_loop_7 (v : M.σ) (a : S) (St : ∀ k, List (M.Γ k)) (u : List A) :
    ∀ (r : Option A) (io : List A), ∃ r',
      Reach (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) u.length
        ⟨some (Sum.inl .p7), (v, r, a), enStk M A io u St⟩
        ⟨some (Sum.inl .p7), (v, r', a), enStk M A (u.reverse ++ io) [] St⟩ := by
  induction u with
  | nil => exact fun r io => ⟨r, Reach.refl _ _⟩
  | cons s u ih =>
    intro r io
    obtain ⟨r', h⟩ := ih (some s) (s :: io)
    refine ⟨r', ?_⟩
    have h' := Reach.head (en_step_7_cons e a₀ s₀ ini δ fin v r a s io u St) h
    simpa using h'


/-! ### Initial and halting configurations -/

theorem en_initList [Fintype A] [Fintype S] (w : List A) :
    initList (enTM M A S e a₀ s₀ ini δ fin) w =
      ⟨some (Sum.inl .p1), (M.initialState, none, s₀), enStk M A w [] (fun _ => [])⟩ := by
  refine (initList_eq (enTM M A S e a₀ s₀ ini δ fin) w).trans ?_
  show (⟨some (Sum.inl .p1), (M.initialState, none, s₀), update (fun _ => []) none w⟩ :
      TM2.Cfg (enΓ M A) (enΛ M) (enσ M A S)) = _
  rw [← en_update_io [] w [] (fun _ => []), enStk_nil]
  rfl

theorem en_haltList [Fintype A] [Fintype S] (out : List A) :
    haltList (enTM M A S e a₀ s₀ ini δ fin) out =
      ⟨none, (M.initialState, none, s₀), enStk M A out [] (fun _ => [])⟩ := by
  refine (haltList_eq (enTM M A S e a₀ s₀ ini δ fin) out).trans ?_
  show (⟨none, (M.initialState, none, s₀), update (fun _ => []) none out⟩ :
      TM2.Cfg (enΓ M A) (enΛ M) (enσ M A S)) = _
  rw [← en_update_io [] out [] (fun _ => []), enStk_nil]
  rfl

/-! ### Rounds -/

/-- One round, from the entry of phase 2 to the end of the update pass. -/
theorem en_round (s : List A) (y : M.Γ M.k₁) (n : ℕ)
    (hM : Reach (TM2.step M.m) n
      ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ (s.map e)⟩
      ⟨none, M.initialState, update (fun _ => []) M.k₁ [y]⟩) (r : Option A) (a : S) :
    ∃ r', Reach (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) (s.length + 1 + n + 1 + s.length)
      ⟨some (Sum.inl .p2), (M.initialState, r, a), enStk M A [] s.reverse (fun _ => [])⟩
      ⟨some (Sum.inl .p5), (M.initialState, r', (passRun δ (ini y) s).1),
        enStk M A [] (passRun δ (ini y) s).2.reverse (fun _ => [])⟩ := by
  obtain ⟨r₁, h₁⟩ := en_loop_2 e a₀ s₀ ini δ fin M.initialState a s.reverse r []
    (fun _ => [])
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_reverse]
    at h₁
  have t₁ := en_step_2_nil e a₀ s₀ ini δ fin M.initialState r₁ a s
    (update (fun _ => []) M.k₀ (s.map e))
  have h₂ : Reach (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) n
      ⟨some (Sum.inr M.main), (M.initialState, none, a),
        enStk M A s [] (update (fun _ => []) M.k₀ (s.map e))⟩
      ⟨some (Sum.inl .p4), (M.initialState, none, a),
        enStk M A s [] (update (fun _ => []) M.k₁ [y])⟩ :=
    iterate_emb (TM2.step M.m) (TM2.step (enProg M A S e a₀ s₀ ini δ fin))
      (enEmb none a s []) (en_step_emb e a₀ s₀ ini δ fin none a s []) n _ _ hM
  have t₂ := en_step_4 e a₀ s₀ ini δ fin M.initialState none a y s [] (fun _ => [])
  rw [update_nil_nil] at t₂
  obtain ⟨r₃, h₃⟩ := en_loop_5 e a₀ s₀ ini δ fin M.initialState (fun _ => []) s none (ini y) []
  rw [List.append_nil] at h₃
  exact ⟨r₃, (((h₁.trans (Reach.single t₁)).trans h₂).trans (Reach.single t₂)).trans h₃⟩

/-- From the entry of phase 2: `k` rounds that are not the last, one that is,
and the final copy to the io stack. -/
theorem en_main {β : Type} (ea : β → List A) (gM : β → M.Γ M.k₁) (q : β → S)
    (hq : ∀ b, ini (gM b) = q b) (τ : ℕ → ℕ)
    (hM : ∀ b, ∃ n ≤ τ (ea b).length, Reach (TM2.step M.m) n
      ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ ((ea b).map e)⟩
      ⟨none, M.initialState, update (fun _ => []) M.k₁ [gM b]⟩)
    (R : β → β) (hR : ∀ b, (passRun δ (q b) (ea b)).2 = ea (R b)) :
    ∀ (k : ℕ) (b : β) (r : Option A) (a : S),
      (∀ j < k, fin (passRun δ (q (R^[j] b)) (ea (R^[j] b))).1 = false) →
      fin (passRun δ (q (R^[k] b)) (ea (R^[k] b))).1 = true →
      ∃ m ≤ (k + 1) * (2 * (ea b).length + τ (ea b).length + 3) + (ea b).length + 1,
        Reach (TM2.step (enProg M A S e a₀ s₀ ini δ fin)) m
          ⟨some (Sum.inl .p2), (M.initialState, r, a),
            enStk M A [] (ea b).reverse (fun _ => [])⟩
          ⟨none, (M.initialState, none, s₀),
            enStk M A (ea (R^[k + 1] b)) [] (fun _ => [])⟩ := by
  have hlen : ∀ b, (ea (R b)).length = (ea b).length := fun b => by
    rw [← hR, passRun_length]
  intro k
  induction k with
  | zero =>
    intro b r a _ hd
    obtain ⟨n, hn, hrun⟩ := hM b
    obtain ⟨r₁, h₁⟩ := en_round e a₀ s₀ ini δ fin (ea b) (gM b) n hrun r a
    rw [hq, hR] at h₁
    have t₁ := en_step_5_done e a₀ s₀ ini δ fin M.initialState r₁ (passRun δ (q b) (ea b)).1
      (ea (R b)).reverse (fun _ => []) hd
    obtain ⟨r₂, h₂⟩ := en_loop_7 e a₀ s₀ ini δ fin M.initialState
      (passRun δ (q b) (ea b)).1 (fun _ => []) (ea (R b)).reverse none []
    rw [List.reverse_reverse, List.append_nil, List.length_reverse, hlen] at h₂
    have t₂ := en_step_7_nil e a₀ s₀ ini δ fin M.initialState r₂
      (passRun δ (q b) (ea b)).1 (ea (R b)) (fun _ => [])
    refine ⟨_, ?_, (((h₁.trans (Reach.single t₁)).trans h₂).trans (Reach.single t₂))⟩
    simp only [Nat.zero_add, Nat.one_mul]
    omega
  | succ k ih =>
    intro b r a hnd hd
    obtain ⟨n, hn, hrun⟩ := hM b
    obtain ⟨r₁, h₁⟩ := en_round e a₀ s₀ ini δ fin (ea b) (gM b) n hrun r a
    rw [hq, hR] at h₁
    have hnd0 : fin (passRun δ (q b) (ea b)).1 = false := hnd 0 (Nat.succ_pos k)
    have t₁ := en_step_5_more e a₀ s₀ ini δ fin M.initialState r₁ (passRun δ (q b) (ea b)).1
      (ea (R b)).reverse (fun _ => []) hnd0
    obtain ⟨m, hm, h₂⟩ := ih (R b) none (passRun δ (q b) (ea b)).1
      (fun j hj => hnd (j + 1) (Nat.succ_lt_succ hj)) hd
    rw [hlen] at hm
    refine ⟨(ea b).length + 1 + n + 1 + (ea b).length + 1 + m, ?_,
      (h₁.trans (Reach.single t₁)).trans h₂⟩
    have e' : (k + 1 + 1) * (2 * (ea b).length + τ (ea b).length + 3) =
        (k + 1) * (2 * (ea b).length + τ (ea b).length + 3) +
          (2 * (ea b).length + τ (ea b).length + 3) := by ring
    rw [e']
    generalize (k + 1) * (2 * (ea b).length + τ (ea b).length + 3) = Z at hm ⊢
    omega

/-- The whole run of the enumeration machine. -/
theorem en_run [Fintype A] [Fintype S] {β : Type} (ea : β → List A) (gM : β → M.Γ M.k₁)
    (q : β → S) (hq : ∀ b, ini (gM b) = q b) (τ : ℕ → ℕ)
    (hM : ∀ b, ∃ n ≤ τ (ea b).length, Reach (TM2.step M.m) n
      ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ ((ea b).map e)⟩
      ⟨none, M.initialState, update (fun _ => []) M.k₁ [gM b]⟩)
    (R : β → β) (hR : ∀ b, (passRun δ (q b) (ea b)).2 = ea (R b)) (k : ℕ) (b : β)
    (hnd : ∀ j < k, fin (passRun δ (q (R^[j] b)) (ea (R^[j] b))).1 = false)
    (hd : fin (passRun δ (q (R^[k] b)) (ea (R^[k] b))).1 = true) :
    ∃ m ≤ (k + 1) * (2 * (ea b).length + τ (ea b).length + 3) + 2 * (ea b).length + 2,
      (flip bind (enTM M A S e a₀ s₀ ini δ fin).step)^[m]
          (some (initList (enTM M A S e a₀ s₀ ini δ fin) (ea b))) =
        some (haltList (enTM M A S e a₀ s₀ ini δ fin) (ea (R^[k + 1] b))) := by
  rw [en_initList, en_haltList]
  obtain ⟨r₁, h₁⟩ := en_loop_1 e a₀ s₀ ini δ fin M.initialState s₀ (fun _ => []) (ea b) none []
  rw [List.append_nil] at h₁
  have t₁ := en_step_1_nil e a₀ s₀ ini δ fin M.initialState r₁ s₀ (ea b).reverse (fun _ => [])
  obtain ⟨m, hm, h₂⟩ := en_main e a₀ s₀ ini δ fin ea gM q hq τ hM R hR k b none s₀ hnd hd
  have key := (h₁.trans (Reach.single t₁)).trans h₂
  have key' : (flip bind (TM2.step (enProg M A S e a₀ s₀ ini δ fin)))^[_] (some _) = some _ :=
    key
  refine ⟨_, ?_, key'⟩
  generalize (k + 1) * (2 * (ea b).length + τ (ea b).length + 3) = Z at hm ⊢
  omega

end Machine

/-- The enumeration combinator. Let `g` be a Boolean function of states,
computed within `τ`, and let `R` be the round map: one pass of the
length-preserving finite-state map `δ`, started in state `ini (g b)`, over
the encoding of `b` gives the encoding of `R b`. A round is the last one when
`fin` holds of the final state of the pass. If from `start a` the `k`-th
round is the first last one, with `k < N n`, then `a ↦ R^[k + 1] (start a)`
is computed within `N n * (2 n + τ n + 3) + 2 n + 2` steps. -/
theorem enum_computes {α β A S : Type} [Fintype A] [Fintype S] {ea : β → List A}
    {g : β → Bool} {τ : ℕ → ℕ} (hg : ComputesWithin ea encodeBool g τ) (a₀ : A) (s₀ : S)
    (ini : Bool → S) (δ : S → A → S × A) (fin : S → Bool)
    (R : β → β) (hR : ∀ b, (passRun δ (ini (g b)) (ea b)).2 = ea (R b))
    (start w : α → β) (N : ℕ → ℕ)
    (h : ∀ a, ∃ k, k + 1 ≤ N (ea (start a)).length ∧
      (∀ j < k, fin (passRun δ (ini (g (R^[j] (start a)))) (ea (R^[j] (start a)))).1 = false) ∧
      fin (passRun δ (ini (g (R^[k] (start a)))) (ea (R^[k] (start a)))).1 = true ∧
      w a = R^[k + 1] (start a)) :
    ComputesWithin (fun a => ea (start a)) ea w
      (fun n => N n * (2 * n + τ n + 3) + 2 * n + 2) := by
  obtain ⟨Mg, hMg⟩ := hg
  have hM : ∀ b, ∃ n ≤ τ (ea b).length, Reach (TM2.step Mg.tm.m) n
      ⟨some Mg.tm.main, Mg.tm.initialState,
        update (fun _ => []) Mg.tm.k₀ ((ea b).map Mg.inputAlphabet.invFun)⟩
      ⟨none, Mg.tm.initialState,
        update (fun _ => []) Mg.tm.k₁ [Mg.outputAlphabet.invFun (g b)]⟩ := by
    intro b
    have h₁ : (flip bind Mg.tm.step)^[(Mg.outputsFun b).steps]
        (some (initList Mg.tm (List.map Mg.inputAlphabet.invFun (ea b)))) =
        some (haltList Mg.tm [Mg.outputAlphabet.invFun (g b)]) :=
      (Mg.outputsFun b).evals_in_steps
    have h₂ := le_trans (Mg.outputsFun b).steps_le_m (hMg _)
    generalize (Mg.outputsFun b).steps = n at h₁ h₂
    rw [initList_eq, haltList_eq] at h₁
    exact ⟨n, h₂, h₁⟩
  have hrun : ∀ a, Nonempty (TM2OutputsInTime
      (enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀ (fun y => ini (Mg.outputAlphabet y)) δ fin)
      (ea (start a)) (some (ea (w a)))
      (N (ea (start a)).length * (2 * (ea (start a)).length + τ (ea (start a)).length + 3) +
        2 * (ea (start a)).length + 2)) := by
    intro a
    obtain ⟨k, hk, hnd, hd, hw⟩ := h a
    obtain ⟨m, hm, hreach⟩ := en_run Mg.inputAlphabet.invFun a₀ s₀
      (fun y => ini (Mg.outputAlphabet y)) δ fin ea (fun b => Mg.outputAlphabet.invFun (g b))
      (fun b => ini (g b)) (fun b => by simp) τ hM R hR k (start a) hnd hd
    rw [hw]
    exact ⟨⟨⟨m, hreach⟩, le_trans hm (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ hk) _) _)⟩⟩
  refine ⟨{ tm := enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
              (fun y => ini (Mg.outputAlphabet y)) δ fin
            inputAlphabet := Equiv.refl A
            outputAlphabet := Equiv.refl A
            time := fun n => N n * (2 * n + τ n + 3) + 2 * n + 2
            outputsFun := fun a => ?_ }, fun _ => le_rfl⟩
  have e1 : List.map (Equiv.refl A).invFun (ea (start a)) = ea (start a) := by simp
  have e2 : List.map (Equiv.refl A).invFun (ea (w a)) = ea (w a) := by simp
  show TM2OutputsInTime (enTM Mg.tm A S Mg.inputAlphabet.invFun a₀ s₀
      (fun y => ini (Mg.outputAlphabet y)) δ fin)
    (List.map (Equiv.refl A).invFun (ea (start a)))
    (some (List.map (Equiv.refl A).invFun (ea (w a)))) _
  exact e1.symm ▸ e2.symm ▸ (hrun a).some

/-! ## Part 3. Bounds of the form `2 ^ poly` -/

/-- Bounded by a polynomial. -/
def PB (ℓ : ℕ → ℕ) : Prop := ∃ r : Polynomial ℕ, ∀ n, ℓ n ≤ r.eval n

theorem PB.const (c : ℕ) : PB (fun _ => c) := ⟨Polynomial.C c, fun n => by simp⟩

theorem PB.id : PB (fun n => n) := ⟨Polynomial.X, fun n => by simp⟩

theorem PB.poly (p : Polynomial ℕ) : PB (fun n => p.eval n) := ⟨p, fun _ => le_rfl⟩

theorem PB.add {ℓ ℓ' : ℕ → ℕ} (h : PB ℓ) (h' : PB ℓ') : PB (fun n => ℓ n + ℓ' n) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  exact ⟨r + r', fun n => by rw [Polynomial.eval_add]; exact Nat.add_le_add (hr n) (hr' n)⟩

theorem PB.mul {ℓ ℓ' : ℕ → ℕ} (h : PB ℓ) (h' : PB ℓ') : PB (fun n => ℓ n * ℓ' n) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  exact ⟨r * r', fun n => by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul (hr n) (hr' n)⟩

/-- Bounded by `2 ^ p(n)` for a polynomial `p`. -/
def EP (T : ℕ → ℕ) : Prop := ∃ q : Polynomial ℕ, ∀ n, T n ≤ 2 ^ q.eval n

theorem EP.exp {ℓ : ℕ → ℕ} (h : PB ℓ) : EP (fun n => 2 ^ ℓ n) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, fun n => Nat.pow_le_pow_right (by norm_num) (hr n)⟩

theorem EP.of_pb {ℓ : ℕ → ℕ} (h : PB ℓ) : EP ℓ := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, fun n => le_trans (hr n) (le_of_lt Nat.lt_two_pow_self)⟩

theorem EP.const (c : ℕ) : EP (fun _ => c) := EP.of_pb (PB.const c)

theorem EP.id : EP (fun n => n) := EP.of_pb PB.id

theorem EP.add {T T' : ℕ → ℕ} (h : EP T) (h' : EP T') : EP (fun n => T n + T' n) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  refine ⟨q + q' + 1, fun n => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  have a := hq n
  have b := hq' n
  have c : 2 ^ q.eval n ≤ 2 ^ (q.eval n + q'.eval n) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have d : 2 ^ q'.eval n ≤ 2 ^ (q.eval n + q'.eval n) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

theorem EP.mul {T T' : ℕ → ℕ} (h : EP T) (h' : EP T') : EP (fun n => T n * T' n) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  exact ⟨q + q', fun n => by
    rw [Polynomial.eval_add, pow_add]
    exact Nat.mul_le_mul (hq n) (hq' n)⟩

theorem EP.pow {T : ℕ → ℕ} (h : EP T) (k : ℕ) : EP (fun n => T n ^ k) := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q * Polynomial.C k, fun n => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, pow_mul]
    exact Nat.pow_le_pow_left (hq n) k⟩

/-- A polynomial of a `2 ^ poly` quantity is `2 ^ poly`. -/
theorem EP.eval (p : Polynomial ℕ) {ℓ : ℕ → ℕ} (h : EP ℓ) : EP (fun n => p.eval (ℓ n)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial k a => simpa only [Polynomial.eval_monomial] using (EP.const a).mul (h.pow k)

section Reenc

variable {α β β' αΓ βΓ γΓ γ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ} {T T₁ T₂ : ℕ → ℕ}

/-- The output may be read through another encoding with the same strings. -/
theorem reenc {eb' : β' → List βΓ} {f' : α → β'} (h : ComputesWithin ea eb f T)
    (he : ∀ a, eb (f a) = eb' (f' a)) : ComputesWithin ea eb' f' T := by
  obtain ⟨M, hM⟩ := h
  refine ⟨{ tm := M.tm
            inputAlphabet := M.inputAlphabet
            outputAlphabet := M.outputAlphabet
            time := M.time
            outputsFun := fun a => ?_ }, hM⟩
  rw [← he a]
  exact M.outputsFun a

/-- Composition, keeping only that the time is `2 ^ poly`. -/
theorem ep_comp (hf : ComputesWithin ea eb f T₁) (h₁ : EP T₁) (hg : ComputesWithin eb ec g T₂)
    (hm : Monotone T₂) (ℓ : ℕ → ℕ) (hℓ : ∀ a, (eb (f a)).length ≤ ℓ (ea a).length)
    (hEℓ : EP ℓ) (h₂ : EP (fun n => T₂ (ℓ n))) :
    ∃ T, EP T ∧ ComputesWithin ea ec (g ∘ f) T :=
  ⟨_, h₂.add ((EP.const 1).add (hEℓ.add ((EP.const 1).add (hEℓ.add h₁)))),
    hf.comp hg hm ℓ hℓ⟩

end Reenc

/-! ## Part 4. States of the certificate search -/

/-- The alphabet of states: fuel marks (used or not), instance bits, bits of
the certificate counter, and the flag. -/
inductive Sym
  | fuel (used : Bool) | x (b : Bool) | c (b : Bool) | flag (b : Bool)
  deriving DecidableEq

instance : Fintype Sym :=
  ⟨{.fuel false, .fuel true, .x false, .x true, .c false, .c true, .flag false, .flag true},
    fun k => by rcases k with b | b | b | b <;> cases b <;> simp⟩

/-- A state of the search: used and unused fuel, the instance, the counter
and whether a certificate has been accepted. -/
structure EState where
  used : ℕ
  rest : ℕ
  x : List Bool
  c : List Bool
  flag : Bool

/-- A state as a string. -/
def encSt (b : EState) : List Sym :=
  List.replicate b.used (Sym.fuel true) ++ (List.replicate b.rest (Sym.fuel false) ++
    (b.x.map Sym.x ++ (b.c.map Sym.c ++ [Sym.flag b.flag])))

/-- The certificate denoted by a counter: drop leading `false`s and one `true`. -/
def dec : List Bool → List Bool
  | [] => []
  | true :: c => c
  | false :: c => dec c

/-- Binary successor, least significant bit first, wrapping around. -/
def inc : List Bool → List Bool
  | [] => []
  | false :: c => true :: c
  | true :: c => false :: inc c

/-- The transducer extracting the verifier's input from a state. Its state
records whether the leading `true` of the counter has been seen. -/
def exδ (s : Bool) : Sym → Bool × List (Bool ⊕ Bool)
  | .fuel _ => (s, [])
  | .x b => (s, [Sum.inl b])
  | .c b => if s then (s, [Sum.inr b]) else (b, [])
  | .flag _ => (s, [])

/-- End-of-input output of the extracting transducer. -/
def exFin (_ : Bool) : List (Bool ⊕ Bool) := []

open Universal in
theorem ex_fuel (s u : Bool) (rest : List Sym) (n : ℕ) :
    trRun exδ exFin s (List.replicate n (Sym.fuel u) ++ rest) = trRun exδ exFin s rest := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, trRun, exδ] using ih

open Universal in
theorem ex_x (s : Bool) (rest : List Sym) (x : List Bool) :
    trRun exδ exFin s (x.map Sym.x ++ rest) = x.map Sum.inl ++ trRun exδ exFin s rest := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [trRun, exδ, ih]

open Universal in
theorem ex_c_true (f : Bool) (c : List Bool) :
    trRun exδ exFin true (c.map Sym.c ++ [Sym.flag f]) = c.map Sum.inr := by
  induction c with
  | nil => simp [trRun, exδ, exFin]
  | cons b c ih => simp [trRun, exδ, ih]

open Universal in
theorem ex_c_false (f : Bool) (c : List Bool) :
    trRun exδ exFin false (c.map Sym.c ++ [Sym.flag f]) = (dec c).map Sum.inr := by
  induction c with
  | nil => simp [trRun, exδ, exFin, dec]
  | cons b c ih => cases b <;> simp [trRun, exδ, dec, ih, ex_c_true]

open Universal in
/-- The extracting transducer writes the encoded pair of the instance and
the current certificate. -/
theorem ex_run (b : EState) :
    trRun exδ exFin false (encSt b) = encodePair (b.x, dec b.c) := by
  unfold encSt encodePair
  rw [ex_fuel, ex_fuel, ex_x, ex_c_false]

/-- The update pass. Its state is the verifier's answer, the carry of the
counter and whether a fuel mark has been used in this pass. -/
def upδ (s : Bool × Bool × Bool) : Sym → (Bool × Bool × Bool) × Sym
  | .fuel true => (s, .fuel true)
  | .fuel false => ((s.1, s.2.1, true), .fuel (!s.2.2))
  | .x b => (s, .x b)
  | .c b => ((s.1, s.2.1 && b, s.2.2), .c (xor b s.2.1))
  | .flag b => (s, .flag (b || s.1))

/-- The initial state of the update pass. -/
def upIni (v : Bool) : Bool × Bool × Bool := (v, true, false)

/-- The round was the last one if no fuel mark was used. -/
def upFin (s : Bool × Bool × Bool) : Bool := !s.2.2

theorem passRun_append {A S : Type} (δ : S → A → S × A) (l₁ l₂ : List A) :
    ∀ s, passRun δ s (l₁ ++ l₂) =
      ((passRun δ (passRun δ s l₁).1 l₂).1,
        (passRun δ s l₁).2 ++ (passRun δ (passRun δ s l₁).1 l₂).2) := by
  induction l₁ with
  | nil => intro s; rfl
  | cons a l ih => intro s; simp [passRun, ih]

theorem up_used (s : Bool × Bool × Bool) (n : ℕ) :
    passRun upδ s (List.replicate n (Sym.fuel true)) = (s, List.replicate n (Sym.fuel true)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, passRun, upδ, ih]

theorem up_rest_done (v cy : Bool) (n : ℕ) :
    passRun upδ (v, cy, true) (List.replicate n (Sym.fuel false)) =
      ((v, cy, true), List.replicate n (Sym.fuel false)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, passRun, upδ, ih]

theorem up_x (s : Bool × Bool × Bool) (x : List Bool) :
    passRun upδ s (x.map Sym.x) = (s, x.map Sym.x) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [passRun, upδ, ih]

theorem up_c_nocarry (v cs : Bool) (c : List Bool) :
    passRun upδ (v, false, cs) (c.map Sym.c) = ((v, false, cs), c.map Sym.c) := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [passRun, upδ, ih]

theorem up_c_carry (v cs : Bool) (c : List Bool) :
    passRun upδ (v, true, cs) (c.map Sym.c) = ((v, c.all id, cs), (inc c).map Sym.c) := by
  induction c with
  | nil => rfl
  | cons b c ih => cases b <;> simp [passRun, upδ, inc, ih, up_c_nocarry]

theorem up_tail (v cs f : Bool) (x c : List Bool) :
    passRun upδ (v, true, cs) (x.map Sym.x ++ (c.map Sym.c ++ [Sym.flag f])) =
      ((v, c.all id, cs), x.map Sym.x ++ ((inc c).map Sym.c ++ [Sym.flag (f || v)])) := by
  rw [passRun_append, up_x, passRun_append, up_c_carry]
  rfl

/-- One round of the search. -/
def npRound (V : List Bool × List Bool → Bool) (b : EState) : EState :=
  ⟨if b.rest = 0 then b.used else b.used + 1, b.rest - 1, b.x, inc b.c,
    b.flag || V (b.x, dec b.c)⟩

theorem np_pass (V : List Bool × List Bool → Bool) (b : EState) :
    passRun upδ (upIni (V (b.x, dec b.c))) (encSt b) =
      ((V (b.x, dec b.c), b.c.all id, decide (b.rest ≠ 0)), encSt (npRound V b)) := by
  obtain ⟨u, r, x, c, f⟩ := b
  cases r with
  | zero =>
    simp only [encSt, npRound, upIni]
    rw [passRun_append, up_used]
    simp [up_tail]
  | succ r =>
    simp only [encSt, npRound, upIni]
    rw [passRun_append, up_used]
    have e : passRun upδ (V (x, dec c), true, false)
        (List.replicate (r + 1) (Sym.fuel false) ++
          (x.map Sym.x ++ (c.map Sym.c ++ [Sym.flag f]))) =
        ((V (x, dec c), c.all id, true), Sym.fuel true :: (List.replicate r (Sym.fuel false) ++
          (x.map Sym.x ++ ((inc c).map Sym.c ++ [Sym.flag (f || V (x, dec c))])))) := by
      show ((passRun upδ (V (x, dec c), true, true) (List.replicate r (Sym.fuel false) ++
          (x.map Sym.x ++ (c.map Sym.c ++ [Sym.flag f])))).1,
        Sym.fuel true :: (passRun upδ (V (x, dec c), true, true)
          (List.replicate r (Sym.fuel false) ++
            (x.map Sym.x ++ (c.map Sym.c ++ [Sym.flag f])))).2) = _
      rw [passRun_append, up_rest_done, up_tail]
    rw [e]
    simp [List.replicate_succ']

/-- The accumulated answer after `j` rounds. -/
def npAcc (V : List Bool × List Bool → Bool) (x c₀ : List Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => npAcc V x c₀ j || V (x, dec (inc^[j] c₀))

theorem npAcc_iff (V : List Bool × List Bool → Bool) (x c₀ : List Bool) (j : ℕ) :
    npAcc V x c₀ j = true ↔ ∃ i < j, V (x, dec (inc^[i] c₀)) = true := by
  induction j with
  | zero => simp [npAcc]
  | succ j ih =>
    simp only [npAcc, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · exact ⟨j, Nat.lt_succ_self j, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact Or.inl ⟨i, hi', h⟩
      · exact Or.inr h

theorem np_iter (V : List Bool × List Bool → Bool) (K : ℕ) (x c₀ : List Bool) (j : ℕ) :
    ∃ u, (npRound V)^[j] ⟨0, K, x, c₀, false⟩ = ⟨u, K - j, x, inc^[j] c₀, npAcc V x c₀ j⟩ := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    rw [Function.iterate_succ_apply', hu]
    refine ⟨if K - j = 0 then u else u + 1, ?_⟩
    simp only [npRound, npAcc, Function.iterate_succ_apply']
    rfl

theorem inc_length (c : List Bool) : (inc c).length = c.length := by
  induction c with
  | nil => rfl
  | cons b c ih => cases b <;> simp [inc, ih]

theorem inc_iter_length (c : List Bool) (j : ℕ) : (inc^[j] c).length = c.length := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', inc_length, ih]

theorem dec_length (c : List Bool) : (dec c).length ≤ c.length - 1 := by
  induction c with
  | nil => simp [dec]
  | cons b c ih =>
    cases b
    · simp only [dec, List.length_cons]
      omega
    · simp [dec]

theorem dec_pad (k : ℕ) (c : List Bool) : dec (List.replicate k false ++ true :: c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, dec] using ih

theorem inc_double (i : ℕ) : ∀ z : List Bool, inc^[2 * i] (false :: z) = false :: inc^[i] z := by
  induction i with
  | zero => intro z; rfl
  | succ i ih =>
    intro z
    have e : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
    rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (inc z)

/-- Every counter value is reached from zero. -/
theorem inc_cover (c : List Bool) :
    ∃ i < 2 ^ c.length, inc^[i] (List.replicate c.length false) = c := by
  induction c with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons b c ih =>
    obtain ⟨i, hi, h⟩ := ih
    cases b
    · refine ⟨2 * i, ?_, ?_⟩
      · rw [List.length_cons, pow_succ]; omega
      · rw [List.length_cons, List.replicate_succ, inc_double, h]
    · refine ⟨2 * i + 1, ?_, ?_⟩
      · rw [List.length_cons, pow_succ]; omega
      · rw [List.length_cons, List.replicate_succ, Function.iterate_succ_apply', inc_double, h]
        rfl

theorem np_round_length (V : List Bool × List Bool → Bool) (b : EState) :
    (encSt (npRound V b)).length = (encSt b).length := by
  have h := congrArg (fun p => p.2.length) (np_pass V b)
  simp only [passRun_length] at h
  exact h.symm

theorem np_iter_length (V : List Bool × List Bool → Bool) (b : EState) (j : ℕ) :
    (encSt ((npRound V)^[j] b)).length = (encSt b).length := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', np_round_length, ih]

/-! ## Part 5. The machines around the search -/

section Flat

variable {A B C : Type} (h : A → List B)

open Universal in
/-- A transducer without memory is a `flatMap`. -/
theorem tr_flat (o : List B) (l : List A) :
    trRun (fun (s : Unit) (a : A) => (s, h a)) (fun _ => o) () l = l.flatMap h ++ o := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show h a ++ trRun (fun (s : Unit) (a : A) => (s, h a)) (fun _ => o) () l = _
    rw [ih, List.flatMap_cons, List.append_assoc]

theorem fm_rep_nil (a : A) (n : ℕ) (ha : h a = []) : (List.replicate n a).flatMap h = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ha, ih]

theorem fm_rep_one (a : A) (s : B) (n : ℕ) (ha : h a = [s]) :
    (List.replicate n a).flatMap h = List.replicate n s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ha, ih]

theorem fm_map_nil (k : C → A) (hk : ∀ b, h (k b) = []) (l : List C) :
    (l.map k).flatMap h = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [hk, ih]

theorem fm_map_one (k : C → A) (k' : C → B) (hk : ∀ b, h (k b) = [k' b]) (l : List C) :
    (l.map k).flatMap h = l.map k' := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [hk, ih]

end Flat

/-- The output of the final transducer: the flag. -/
def postOut : Sym → List Bool
  | .flag b => [b]
  | _ => []

theorem post_run (b : EState) : (encSt b).flatMap postOut ++ [] = encodeBool b.flag := by
  unfold encSt
  rw [List.append_nil, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    List.flatMap_append, fm_rep_nil postOut _ _ rfl, fm_rep_nil postOut _ _ rfl,
    fm_map_nil postOut Sym.x (fun _ => rfl), fm_map_nil postOut Sym.c (fun _ => rfl)]
  rfl

/-- The alphabet of the padding machine: a tick, or a letter of the padded
instance in one of three copies. -/
abbrev EG : Type := Option (Cp × Option Bool)

/-- Move a letter to copy `j`. -/
def eRelab (j : Cp) (g : EG) : EG := g.map fun p => (j, p.2)

/-- The layout: ticks become unused fuel, the instance bits of the first copy
stay, the padding of the second copy becomes the counter. -/
def layOut : EG → List Sym
  | none => [Sym.fuel false]
  | some (.c1, some b) => [Sym.x b]
  | some (.c1, none) => []
  | some (.c2, none) => [Sym.c false]
  | some (.c2, some _) => []
  | some (.c3, _) => []

/-- The padded instance. -/
def padF (P : Polynomial ℕ) (x : List Bool) : List (Option Bool) :=
  List.replicate (P.eval x.length) none ++ x.map some

/-- The padded instance, as the first copy. -/
def tagY (y : List (Option Bool)) : List EG := y.map fun o => some (Cp.c1, o)

/-- The string written before the search. -/
def frontF (P : Polynomial ℕ) (x : List Bool) : List Sym :=
  (expFun none eRelab (tagY (padF P x))).flatMap layOut ++ [Sym.flag false]

/-- The initial state of the search: `2 ^ (P(n) + n)` fuel marks and the
counter zero of length `P(n)`. -/
def npStart (P : Polynomial ℕ) (x : List Bool) : EState :=
  ⟨0, 2 ^ (P.eval x.length + x.length), x, List.replicate (P.eval x.length) false, false⟩

theorem front_eq (P : Polynomial ℕ) (x : List Bool) : frontF P x = encSt (npStart P x) := by
  have r : ∀ j : Cp, (tagY (padF P x)).map (eRelab j) =
      List.replicate (P.eval x.length) (some (j, none)) ++ x.map (fun b => some (j, some b)) := by
    intro j
    simp [tagY, padF, eRelab, Function.comp_def]
  have len : (tagY (padF P x)).length = P.eval x.length + x.length := by simp [tagY, padF]
  unfold frontF expFun
  rw [r, r, r, len]
  simp only [List.flatMap_append]
  rw [fm_rep_one layOut none (Sym.fuel false) _ rfl,
    fm_rep_nil layOut (some (Cp.c1, none)) _ rfl,
    fm_map_one layOut (fun b => some (Cp.c1, some b)) Sym.x (fun _ => rfl),
    fm_rep_one layOut (some (Cp.c2, none)) (Sym.c false) _ rfl,
    fm_map_nil layOut (fun b => some (Cp.c2, some b)) (fun _ => rfl),
    fm_rep_nil layOut (some (Cp.c3, none)) _ rfl,
    fm_map_nil layOut (fun b => some (Cp.c3, some b)) (fun _ => rfl)]
  simp [npStart, encSt]

theorem front_computes (P : Polynomial ℕ) :
    ∃ T, EP T ∧ ComputesWithin (id : List Bool → List Bool) (id : List Sym → List Sym)
      (frontF P) T := by
  obtain ⟨hpad⟩ := Universal.padPoly Bool P
  have pbℓ : PB (fun n => P.eval n + n) := (PB.poly P).add PB.id
  have hA : ComputesWithin (id : List Bool → List Bool)
      (id : List (Option Bool) → List (Option Bool)) (padF P) (fun n => hpad.time.eval n) :=
    ComputesWithin.of_poly hpad
  have hB : ComputesWithin (id : List (Option Bool) → List (Option Bool))
      (id : List EG → List EG) tagY _ :=
    (trComputes (id : List (Option Bool) → List (Option Bool))
      (fun (s : Unit) (o : Option Bool) => (s, [(some (Cp.c1, o) : EG)]))
      (fun _ => []) ()).congr (fun y => tr_map _ y)
  obtain ⟨T₁, e₁, h₁⟩ := ep_comp hA (EP.of_pb (PB.poly _)) hB (lin_time_mono _ _)
    (fun n => P.eval n + n) (fun x => by simp [padF]) (EP.of_pb pbℓ)
    (EP.of_pb (((PB.const _).mul pbℓ).add (PB.const _)))
  have hC := expComputes (none : EG) eRelab
  obtain ⟨T₂, e₂, h₂⟩ := ep_comp h₁ e₁ hC exp_time_mono
    (fun n => P.eval n + n) (fun x => by simp [tagY, padF]) (EP.of_pb pbℓ)
    ((((EP.const 4).mul (EP.exp pbℓ)).add ((EP.const 10).mul (EP.of_pb pbℓ))).add (EP.const 7))
  have hD := trComputes (id : List EG → List EG) (fun (s : Unit) (g : EG) => (s, layOut g))
    (fun _ => [Sym.flag false]) ()
  have eℓ : EP (fun n => 2 ^ (P.eval n + n) + 3 * (P.eval n + n)) :=
    (EP.exp pbℓ).add ((EP.const 3).mul (EP.of_pb pbℓ))
  obtain ⟨T₃, e₃, h₃⟩ := ep_comp h₂ e₂ hD (lin_time_mono _ _)
    (fun n => 2 ^ (P.eval n + n) + 3 * (P.eval n + n))
    (fun x => by simp [expFun, tagY, padF]; omega) eℓ
    (((EP.const _).mul eℓ).add (EP.const _))
  exact ⟨T₃, e₃, h₃.congr (fun x => tr_flat layOut [Sym.flag false] _)⟩

/-- The verifier, applied to the instance and the current certificate of a
state, is computed in polynomial time. -/
theorem check_computes {V : List Bool × List Bool → Bool}
    (hV : TM2ComputableInPolyTime encodePair encodeBool V) :
    ∃ q : Polynomial ℕ, ComputesWithin encSt encodeBool (fun b : EState => V (b.x, dec b.c))
      (fun n => q.eval n) := by
  have h := Universal.transducerComputable encSt exδ exFin false
  have h' : Nonempty (TM2ComputableInPolyTime encSt encodePair
      (fun b : EState => (b.x, dec b.c))) := by
    refine ⟨{ tm := h.tm
              inputAlphabet := h.inputAlphabet
              outputAlphabet := h.outputAlphabet
              time := h.time
              outputsFun := fun b => ?_ }⟩
    have k := h.outputsFun b
    rw [ex_run] at k
    exact k
  obtain ⟨h'⟩ := h'
  exact ⟨_, ComputesWithin.of_poly (compComputableInPolyTime h' hV)⟩

/-- The state after all rounds. -/
def npEnd (V : List Bool × List Bool → Bool) (P : Polynomial ℕ) (x : List Bool) : EState :=
  (npRound V)^[2 ^ (P.eval x.length + x.length) + 1] (npStart P x)

/-- The search, by the enumeration machine. -/
theorem search_computes (V : List Bool × List Bool → Bool) (P q : Polynomial ℕ)
    (hg : ComputesWithin encSt encodeBool (fun b : EState => V (b.x, dec b.c))
      (fun n => q.eval n)) :
    ComputesWithin (fun x => encSt (npStart P x)) encSt (npEnd V P)
      (fun n => n * (2 * n + q.eval n + 3) + 2 * n + 2) := by
  refine enum_computes hg (Sym.flag false) (false, true, false) upIni upδ upFin (npRound V)
    (fun b => by simp only [np_pass]) (npStart P) (npEnd V P) (fun n => n) (fun x => ?_)
  refine ⟨2 ^ (P.eval x.length + x.length), ?_, ?_, ?_, rfl⟩
  · simp [encSt, npStart]
    omega
  · intro j hj
    have hrest : ((npRound V)^[j] (npStart P x)).rest = 2 ^ (P.eval x.length + x.length) - j := by
      obtain ⟨u, hu⟩ := np_iter V (2 ^ (P.eval x.length + x.length)) x
        (List.replicate (P.eval x.length) false) j
      unfold npStart
      rw [hu]
    simp only [np_pass, upFin, hrest]
    simp
    omega
  · have hrest : ((npRound V)^[2 ^ (P.eval x.length + x.length)] (npStart P x)).rest = 0 := by
      obtain ⟨u, hu⟩ := np_iter V (2 ^ (P.eval x.length + x.length)) x
        (List.replicate (P.eval x.length) false) (2 ^ (P.eval x.length + x.length))
      unfold npStart
      rw [hu]
      simp
    simp only [np_pass, upFin, hrest]
    simp

theorem search_time_mono (q : Polynomial ℕ) :
    Monotone (fun n : ℕ => n * (2 * n + q.eval n + 3) + 2 * n + 2) := by
  intro a b h
  have h₁ := PSubsetNP.eval_mono q h
  have h₂ := Nat.mul_le_mul h (show 2 * a + q.eval a + 3 ≤ 2 * b + q.eval b + 3 by omega)
  show a * (2 * a + q.eval a + 3) + 2 * a + 2 ≤ b * (2 * b + q.eval b + 3) + 2 * b + 2
  omega

end ExpTime

/-! ## Part 6. NP is contained in EXP -/

open ExpTime DiagonalUpper in
/-- NP is contained in EXP: try all certificates. -/
theorem inEXP_of_inNP {L : Language Bool} (h : InNP L) : InEXP L := by
  obtain ⟨V, p, ⟨hV⟩, hL⟩ := h
  obtain ⟨q, hg⟩ := check_computes hV
  obtain ⟨T₀, e₀, h₀⟩ := front_computes (p + 1)
  have hP1 : ∀ n, (p + 1).eval n = p.eval n + 1 := fun n => by simp
  generalize p + 1 = P at *
  have hF : ComputesWithin encodeBits (fun x => encSt (npStart P x))
      (id : List Bool → List Bool) T₀ := reenc h₀ (fun x => front_eq P x)
  have pbℓ : PB (fun n => P.eval n + n) := (PB.poly P).add PB.id
  have eℓ : EP (fun n => 2 ^ (P.eval n + n) + n + P.eval n + 1) :=
    (((EP.exp pbℓ).add EP.id).add (EP.of_pb (PB.poly P))).add (EP.const 1)
  obtain ⟨T₁, e₁, h₁⟩ := ep_comp hF e₀ (search_computes V P q hg) (search_time_mono q)
    (fun n => 2 ^ (P.eval n + n) + n + P.eval n + 1)
    (fun x => by simp [encSt, npStart, encodeBits]; omega) eℓ
    (((eℓ.mul ((((EP.const 2).mul eℓ).add (EP.eval q eℓ)).add (EP.const 3))).add
      ((EP.const 2).mul eℓ)).add (EP.const 2))
  have hP : ComputesWithin encSt encodeBool (fun b : EState => b.flag) _ :=
    reenc (trComputes encSt (fun (s : Unit) (a : Sym) => (s, postOut a)) (fun _ => []) ())
      (fun b => (tr_flat postOut [] (encSt b)).trans (post_run b))
  obtain ⟨T₂, e₂, h₂⟩ := ep_comp h₁ e₁ hP (lin_time_mono _ _)
    (fun n => 2 ^ (P.eval n + n) + n + P.eval n + 1)
    (fun x => by
      show (encSt (npEnd V P x)).length ≤ _
      unfold npEnd
      rw [np_iter_length]
      simp [encSt, npStart, encodeBits]
      omega) eℓ
    (((EP.const _).mul eℓ).add (EP.const _))
  obtain ⟨Q, hQ⟩ := e₂
  refine ⟨Q, (decidableInTime_iff_computesWithin L _).mpr
    ⟨fun x => (npEnd V P x).flag, fun x => ?_, h₂.mono hQ⟩⟩
  have hflag : (npEnd V P x).flag = npAcc V x (List.replicate (P.eval x.length) false)
      (2 ^ (P.eval x.length + x.length) + 1) := by
    obtain ⟨u, hu⟩ := np_iter V (2 ^ (P.eval x.length + x.length)) x
      (List.replicate (P.eval x.length) false) (2 ^ (P.eval x.length + x.length) + 1)
    unfold npEnd npStart
    rw [hu]
  show x ∈ L ↔ (npEnd V P x).flag = true
  rw [hL x, hflag, npAcc_iff]
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨i, hi, hci⟩ := inc_cover (List.replicate (p.eval x.length - c.length) false ++ true :: c)
    have hlen : (List.replicate (p.eval x.length - c.length) false ++ true :: c).length =
        P.eval x.length := by
      rw [hP1]
      simp
      omega
    rw [hlen] at hi hci
    have hpow : 2 ^ P.eval x.length ≤ 2 ^ (P.eval x.length + x.length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨i, by omega, ?_⟩
    rw [hci, dec_pad]
    exact hv
  · rintro ⟨i, -, hv⟩
    refine ⟨_, ?_, hv⟩
    have h₁ := dec_length (inc^[i] (List.replicate (P.eval x.length) false))
    rw [inc_iter_length, List.length_replicate] at h₁
    have h₂ := hP1 x.length
    omega

/-- coNP is contained in EXP. -/
theorem inEXP_of_inCoNP {L : Language Bool} (h : InCoNP L) : InEXP L := by
  have h₁ := inEXP_complement (inEXP_of_inNP h)
  rwa [complement_complement] at h₁

/-- "P ≠ NP or NP ≠ EXP", with the inclusion made explicit: NP is contained
in EXP, and either some NP language is not in P or some EXP language is not
in NP. -/
theorem pNeNP_or_np_ssubset_exp :
    (∀ L : Language Bool, InNP L → InEXP L) ∧
      (PNeNP ∨ ∃ L : Language Bool, InEXP L ∧ ¬ InNP L) :=
  ⟨fun _ => inEXP_of_inNP, pNeNP_or_np_ne_exp⟩

#print axioms DecidableInTime.mono
#print axioms inEXP_of_inP
#print axioms inEXP_complement
#print axioms exists_inEXP_not_inP
#print axioms pNeNP_or_np_ne_exp
#print axioms ExpTime.en_run
#print axioms ExpTime.enum_computes
#print axioms ExpTime.front_computes
#print axioms ExpTime.search_computes
#print axioms inEXP_of_inNP
#print axioms inEXP_of_inCoNP
#print axioms pNeNP_or_np_ssubset_exp

end PvsNpCertificates
