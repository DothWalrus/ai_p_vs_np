module

public import PvsNpCertificates.SingleTape
public import PvsNpCertificates.Composition
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Basic

/-!
A single-tape machine can be simulated by a multi-stack machine with linear
overhead: `SingleTapePolyTime ea g` implies
`Nonempty (TM2ComputableInPolyTime ea encodeBool g)`.

The stack machine has four stacks: its input stack, a stack `left` holding the
tape cells to the left of the head (nearest cell on top), a stack `right`
holding the cell under the head and the cells to its right (head cell on top),
and the output stack. An empty stack stands for an all-blank half tape. It
runs in five phases.

* `init1`: pop the input, pushing the translated symbols on `left` (reversed).
* `init2`: pop `left` onto `right`; `right` now holds the input, head on top.
* `sim`: one step per step of the single-tape machine.
* `cleanL`, `cleanR`: after the single-tape machine has halted, empty `left`
  and `right`, then push the answer, restore the internal state and halt.

If the single-tape machine halts after `n` steps on an input of length `N`,
the stack machine halts after at most `3 * N + 3 * n + 5` steps.

The hypotheses of `SingleTapePolyTime` that `embed` is injective and avoids
the blank are not used in this direction.

Nothing here bears on whether `PEqNP` or `PNeNP` holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability StateTransition Function

namespace SingleTapeToStack

open PSubsetNP Composition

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

/-! ### The stack machine -/

/-- The four stacks. -/
inductive Stk
  | inp | left | right | out
  deriving DecidableEq

instance : Fintype Stk :=
  ⟨{.inp, .left, .right, .out}, fun k => by cases k <;> simp⟩

/-- The five phases. -/
inductive Lbl
  | init1 | init2 | sim | cleanL | cleanR
  deriving DecidableEq

instance : Fintype Lbl :=
  ⟨{.init1, .init2, .sim, .cleanL, .cleanR}, fun k => by cases k <;> simp⟩

/-- Stack alphabets. -/
abbrev stkΓ (αΓ Γ : Type) : Stk → Type
  | .inp => αΓ
  | .left => Γ
  | .right => Γ
  | .out => Bool

variable {αΓ Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- The symbol in the register of an internal state (blank if empty). -/
def hd (s : Λ × Option Γ) : Γ := s.2.getD default

/-- Does this transition write? -/
def isWrite : Option (Λ × TM0.Stmt Γ) → Bool
  | some (_, .write _) => true
  | _ => false

/-- The symbol written by this transition. -/
def wsym : Option (Λ × TM0.Stmt Γ) → Γ
  | some (_, .write b) => b
  | _ => default

/-- Does this transition move right? -/
def isRight : Option (Λ × TM0.Stmt Γ) → Bool
  | some (_, .move .right) => true
  | _ => false

variable (M : TM0.Machine Γ Λ) (embed : αΓ → Γ) (accept : Λ → Bool)

/-- The transition of `M` selected by an internal state. -/
def act (s : Λ × Option Γ) : Option (Λ × TM0.Stmt Γ) := M s.1 (hd s)

/-- The next state of `M` selected by an internal state. -/
def nq (s : Λ × Option Γ) : Λ :=
  match act M s with
  | some (q', _) => q'
  | none => s.1

/-- The program. The internal state is a state of `M` and a one-symbol
register. -/
def prog : Lbl → TM2.Stmt (stkΓ αΓ Γ) Lbl (Λ × Option Γ)
  | .init1 =>
    .pop .inp (fun s (o : Option αΓ) => (s.1, o.map embed))
      (.branch (fun s => s.2.isNone) (.goto fun _ => .init2)
        (.push .left (fun s => hd s) (.goto fun _ => .init1)))
  | .init2 =>
    .pop .left (fun s (o : Option Γ) => (s.1, o))
      (.branch (fun s => s.2.isNone) (.goto fun _ => .sim)
        (.push .right (fun s => hd s) (.goto fun _ => .init2)))
  | .sim =>
    .peek .right (fun s (o : Option Γ) => (s.1, some (o.getD default)))
      (.branch (fun s => (act M s).isNone) (.goto fun _ => .cleanL)
        (.branch (fun s => isWrite (act M s))
          (.pop .right (fun s _ => s)
            (.push .right (fun s => wsym (act M s))
              (.load (fun s => (nq M s, s.2)) (.goto fun _ => .sim))))
          (.branch (fun s => isRight (act M s))
            (.pop .right (fun s _ => s)
              (.push .left (fun s => hd s)
                (.load (fun s => (nq M s, s.2)) (.goto fun _ => .sim))))
            (.pop .left (fun s (o : Option Γ) => (nq M s, some (o.getD default)))
              (.push .right (fun s => hd s) (.goto fun _ => .sim))))))
  | .cleanL =>
    .pop .left (fun s (o : Option Γ) => (s.1, o))
      (.branch (fun s => s.2.isNone) (.goto fun _ => .cleanR) (.goto fun _ => .cleanL))
  | .cleanR =>
    .pop .right (fun s (o : Option Γ) => (s.1, o))
      (.branch (fun s => s.2.isNone)
        (.push .out (fun s => accept s.1) (.load (fun _ => (default, none)) .halt))
        (.goto fun _ => .cleanR))

/-- The stack machine simulating `M`. -/
noncomputable def machine [Fintype αΓ] [Fintype Γ] [Fintype Λ] : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := stkΓ αΓ Γ
  Λ := Lbl
  main := .init1
  σ := Λ × Option Γ
  initialState := (default, none)
  Γk₀Fin := inferInstanceAs (Fintype αΓ)
  m := prog M embed accept

/-! ### Stacks -/

/-- The four stacks, given their contents. -/
def mkStk (i : List αΓ) (L R : List Γ) (o : List Bool) : ∀ k, List (stkΓ αΓ Γ k)
  | .inp => i
  | .left => L
  | .right => R
  | .out => o

omit [Inhabited Γ] in
theorem update_mkStk_inp (i i' : List αΓ) (L R : List Γ) (o : List Bool) :
    update (mkStk i L R o) .inp i' = mkStk i' L R o := by
  funext k
  cases k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

omit [Inhabited Γ] in
theorem update_mkStk_left (i : List αΓ) (L L' R : List Γ) (o : List Bool) :
    update (mkStk i L R o) .left L' = mkStk i L' R o := by
  funext k
  cases k
  · exact update_of_ne (by simp) ..
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

omit [Inhabited Γ] in
theorem update_mkStk_right (i : List αΓ) (L R R' : List Γ) (o : List Bool) :
    update (mkStk i L R o) .right R' = mkStk i L R' o := by
  funext k
  cases k
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · exact update_self ..
  · exact update_of_ne (by simp) ..

omit [Inhabited Γ] in
theorem update_mkStk_out (i : List αΓ) (L R : List Γ) (o o' : List Bool) :
    update (mkStk i L R o) .out o' = mkStk i L R o' := by
  funext k
  cases k
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · exact update_self ..

theorem headI_eq (R : List Γ) : R.head?.getD default = R.headI := by
  cases R <;> rfl

/-! ### Single steps of the stack machine -/

section Steps

variable (q : Λ) (r : Option Γ) (i : List αΓ) (L R : List Γ) (o : List Bool)

theorem step_init1_cons (a : αΓ) :
    TM2.step (prog M embed accept) ⟨some .init1, (q, r), mkStk (a :: i) L R o⟩ =
      some ⟨some .init1, (q, some (embed a)), mkStk i (embed a :: L) R o⟩ := by
  simp [prog, mkStk, update_mkStk_inp, update_mkStk_left, hd]

theorem step_init1_nil :
    TM2.step (prog M embed accept) ⟨some .init1, (q, r), mkStk [] L R o⟩ =
      some ⟨some .init2, (q, none), mkStk [] L R o⟩ := by
  simp [prog, mkStk, update_mkStk_inp]

theorem step_init2_cons (x : Γ) :
    TM2.step (prog M embed accept) ⟨some .init2, (q, r), mkStk i (x :: L) R o⟩ =
      some ⟨some .init2, (q, some x), mkStk i L (x :: R) o⟩ := by
  simp [prog, mkStk, update_mkStk_left, update_mkStk_right, hd]

theorem step_init2_nil :
    TM2.step (prog M embed accept) ⟨some .init2, (q, r), mkStk i [] R o⟩ =
      some ⟨some .sim, (q, none), mkStk i [] R o⟩ := by
  simp [prog, mkStk, update_mkStk_left]

theorem step_sim_none (h : M q R.headI = none) :
    TM2.step (prog M embed accept) ⟨some .sim, (q, r), mkStk i L R o⟩ =
      some ⟨some .cleanL, (q, some R.headI), mkStk i L R o⟩ := by
  simp [prog, mkStk, headI_eq, act, hd, h]

theorem step_sim_write (q' : Λ) (b : Γ) (h : M q R.headI = some (q', .write b)) :
    TM2.step (prog M embed accept) ⟨some .sim, (q, r), mkStk i L R o⟩ =
      some ⟨some .sim, (q', some R.headI), mkStk i L (b :: R.tail) o⟩ := by
  simp [prog, mkStk, update_mkStk_right, headI_eq, act, hd, h, isWrite, wsym, nq]

theorem step_sim_right (q' : Λ) (h : M q R.headI = some (q', .move .right)) :
    TM2.step (prog M embed accept) ⟨some .sim, (q, r), mkStk i L R o⟩ =
      some ⟨some .sim, (q', some R.headI), mkStk i (R.headI :: L) R.tail o⟩ := by
  simp [prog, mkStk, update_mkStk_right, update_mkStk_left, headI_eq, act, hd, h, isWrite,
    isRight, nq]

theorem step_sim_left (q' : Λ) (h : M q R.headI = some (q', .move .left)) :
    TM2.step (prog M embed accept) ⟨some .sim, (q, r), mkStk i L R o⟩ =
      some ⟨some .sim, (q', some L.headI), mkStk i L.tail (L.headI :: R) o⟩ := by
  simp [prog, mkStk, update_mkStk_right, update_mkStk_left, headI_eq, act, hd, h, isWrite,
    isRight, nq]

theorem step_cleanL_cons (x : Γ) :
    TM2.step (prog M embed accept) ⟨some .cleanL, (q, r), mkStk i (x :: L) R o⟩ =
      some ⟨some .cleanL, (q, some x), mkStk i L R o⟩ := by
  simp [prog, mkStk, update_mkStk_left]

theorem step_cleanL_nil :
    TM2.step (prog M embed accept) ⟨some .cleanL, (q, r), mkStk i [] R o⟩ =
      some ⟨some .cleanR, (q, none), mkStk i [] R o⟩ := by
  simp [prog, mkStk, update_mkStk_left]

theorem step_cleanR_cons (x : Γ) :
    TM2.step (prog M embed accept) ⟨some .cleanR, (q, r), mkStk i L (x :: R) o⟩ =
      some ⟨some .cleanR, (q, some x), mkStk i L R o⟩ := by
  simp [prog, mkStk, update_mkStk_right]

theorem step_cleanR_nil :
    TM2.step (prog M embed accept) ⟨some .cleanR, (q, r), mkStk i L [] o⟩ =
      some ⟨none, (default, none), mkStk i L [] (accept q :: o)⟩ := by
  simp [prog, mkStk, update_mkStk_right, update_mkStk_out]

end Steps

/-! ### Loops -/

theorem init1_loop (q : Λ) (R : List Γ) (o : List Bool) (l : List αΓ) :
    ∀ (r : Option Γ) (L : List Γ), ∃ r',
      Reach (TM2.step (prog M embed accept)) l.length
        ⟨some .init1, (q, r), mkStk l L R o⟩
        ⟨some .init1, (q, r'), mkStk [] ((l.map embed).reverse ++ L) R o⟩ := by
  induction l with
  | nil => exact fun r L => ⟨r, Reach.refl _ _⟩
  | cons a l ih =>
    intro r L
    obtain ⟨r', hr'⟩ := ih (some (embed a)) (embed a :: L)
    refine ⟨r', ?_⟩
    have h := Reach.head (step_init1_cons M embed accept q r l L R o a) hr'
    simpa using h

theorem init2_loop (q : Λ) (i : List αΓ) (o : List Bool) (t : List Γ) :
    ∀ (r : Option Γ) (R : List Γ), ∃ r',
      Reach (TM2.step (prog M embed accept)) t.length
        ⟨some .init2, (q, r), mkStk i t R o⟩
        ⟨some .init2, (q, r'), mkStk i [] (t.reverse ++ R) o⟩ := by
  induction t with
  | nil => exact fun r R => ⟨r, Reach.refl _ _⟩
  | cons x t ih =>
    intro r R
    obtain ⟨r', hr'⟩ := ih (some x) (x :: R)
    refine ⟨r', ?_⟩
    have h := Reach.head (step_init2_cons M embed accept q r i t R o x) hr'
    simpa using h

theorem cleanL_loop (q : Λ) (i : List αΓ) (R : List Γ) (o : List Bool) (t : List Γ) :
    ∀ (r : Option Γ), ∃ r',
      Reach (TM2.step (prog M embed accept)) t.length
        ⟨some .cleanL, (q, r), mkStk i t R o⟩
        ⟨some .cleanL, (q, r'), mkStk i [] R o⟩ := by
  induction t with
  | nil => exact fun r => ⟨r, Reach.refl _ _⟩
  | cons x t ih =>
    intro r
    obtain ⟨r', hr'⟩ := ih (some x)
    exact ⟨r', Reach.head (step_cleanL_cons M embed accept q r i t R o x) hr'⟩

theorem cleanR_loop (q : Λ) (i : List αΓ) (L : List Γ) (o : List Bool) (t : List Γ) :
    ∀ (r : Option Γ), ∃ r',
      Reach (TM2.step (prog M embed accept)) t.length
        ⟨some .cleanR, (q, r), mkStk i L t o⟩
        ⟨some .cleanR, (q, r'), mkStk i L [] o⟩ := by
  induction t with
  | nil => exact fun r => ⟨r, Reach.refl _ _⟩
  | cons x t ih =>
    intro r
    obtain ⟨r', hr'⟩ := ih (some x)
    exact ⟨r', Reach.head (step_cleanR_cons M embed accept q r i L t o x) hr'⟩

/-! ### The simulation invariant -/

theorem mk₂_head (L R : List Γ) : (Tape.mk₂ L R).head = R.headI := rfl

theorem mk₂_write (L R : List Γ) (b : Γ) :
    (Tape.mk₂ L R).write b = Tape.mk₂ L (b :: R.tail) := by
  simp [Tape.mk₂]

theorem mk₂_move_right (L R : List Γ) :
    (Tape.mk₂ L R).move Dir.right = Tape.mk₂ (R.headI :: L) R.tail := by
  simp [Tape.mk₂]

theorem mk₂_move_left (L R : List Γ) :
    (Tape.mk₂ L R).move Dir.left = Tape.mk₂ L.tail (L.headI :: R) := by
  simp [Tape.mk₂]

/-- A halting configuration of `M` is detected by the stack machine. -/
theorem tm0_halt (q : Λ) (L R : List Γ) (h : TM0.step M ⟨q, Tape.mk₂ L R⟩ = none) :
    M q R.headI = none := by
  simpa [TM0.step, mk₂_head] using h

/-- One step of `M` is one step of the stack machine. The tape `Tape.mk₂ L R`
is represented by the stacks `L` and `R`; each stack grows by at most one. -/
theorem sim_step (q : Λ) (r : Option Γ) (i : List αΓ) (o : List Bool) (L R : List Γ)
    (c' : TM0.Cfg Γ Λ) (h : TM0.step M ⟨q, Tape.mk₂ L R⟩ = some c') :
    ∃ r' L' R',
      TM2.step (prog M embed accept) ⟨some .sim, (q, r), mkStk i L R o⟩ =
        some ⟨some .sim, (c'.q, r'), mkStk i L' R' o⟩ ∧
      c'.Tape = Tape.mk₂ L' R' ∧ L'.length ≤ L.length + 1 ∧ R'.length ≤ R.length + 1 := by
  rcases hm : M q R.headI with _ | ⟨q', d | b⟩
  · simp [TM0.step, mk₂_head, hm] at h
  · cases d
    · simp only [TM0.step, mk₂_head, hm, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨_, _, _, step_sim_left M embed accept q r i L R o q' hm, mk₂_move_left L R,
        by simp; omega, by simp⟩
    · simp only [TM0.step, mk₂_head, hm, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨_, _, _, step_sim_right M embed accept q r i L R o q' hm, mk₂_move_right L R,
        by simp, by simp; omega⟩
  · simp only [TM0.step, mk₂_head, hm, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨_, _, _, step_sim_write M embed accept q r i L R o q' b hm, mk₂_write L R b,
      by simp, by simp⟩

/-- `n` steps of `M` are `n` steps of the stack machine, and each stack grows
by at most `n`. -/
theorem sim_run (i : List αΓ) (o : List Bool) (n : ℕ) :
    ∀ (q : Λ) (r : Option Γ) (L R : List Γ) (c : TM0.Cfg Γ Λ),
      (flip bind (TM0.step M))^[n] (some ⟨q, Tape.mk₂ L R⟩) = some c →
      ∃ r' L' R',
        Reach (TM2.step (prog M embed accept)) n
          ⟨some .sim, (q, r), mkStk i L R o⟩ ⟨some .sim, (c.q, r'), mkStk i L' R' o⟩ ∧
        c.Tape = Tape.mk₂ L' R' ∧ L'.length ≤ L.length + n ∧ R'.length ≤ R.length + n := by
  induction n with
  | zero =>
    intro q r L R c h
    cases h
    exact ⟨r, L, R, Reach.refl _ _, rfl, le_refl _, le_refl _⟩
  | succ n ih =>
    intro q r L R c h
    rw [iterate_succ_apply] at h
    cases hc : TM0.step M ⟨q, Tape.mk₂ L R⟩ with
    | none =>
      have : flip bind (TM0.step M) (some ⟨q, Tape.mk₂ L R⟩) = none := hc
      rw [this, iterate_none] at h
      cases h
    | some c₁ =>
      have h₁ : flip bind (TM0.step M) (some ⟨q, Tape.mk₂ L R⟩) = some c₁ := hc
      rw [h₁] at h
      obtain ⟨r₁, L₁, R₁, hs, hT, hL, hR⟩ := sim_step M embed accept q r i o L R c₁ hc
      obtain ⟨q₁, T₁⟩ := c₁
      cases hT
      obtain ⟨r', L', R', hs', hT', hL', hR'⟩ := ih q₁ r₁ L₁ R₁ c h
      exact ⟨r', L', R', Reach.head hs hs', hT', by omega, by omega⟩

/-! ### The whole run -/

theorem initList_machine [Fintype αΓ] [Fintype Γ] [Fintype Λ] (l : List αΓ) :
    initList (machine M embed accept) l =
      ⟨some Lbl.init1, (default, none), mkStk l [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem haltList_machine [Fintype αΓ] [Fintype Γ] [Fintype Λ] (out : List Bool) :
    haltList (machine (αΓ := αΓ) M embed accept) out =
      ⟨none, (default, none), mkStk [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- If `M`, started on the translated input `l`, reaches in `n` steps a
configuration `c` without successor, then the stack machine started on `l`
halts with output `[accept c.q]` after at most `3 * l.length + 3 * n + 5`
steps. -/
theorem machine_run [Fintype αΓ] [Fintype Γ] [Fintype Λ] (l : List αΓ) (n : ℕ)
    (c : TM0.Cfg Γ Λ)
    (hrun : (flip bind (TM0.step M))^[n] (some (TM0.init (l.map embed))) = some c)
    (hhalt : TM0.step M c = none) :
    ∃ m ≤ 3 * l.length + 3 * n + 5,
      (flip bind (machine M embed accept).step)^[m]
          (some (initList (machine M embed accept) l)) =
        some (haltList (machine M embed accept) [accept c.q]) := by
  have hh := haltList_machine (αΓ := αΓ) M embed accept [accept c.q]
  rw [initList_machine]
  obtain ⟨r₁, h₁⟩ := init1_loop M embed accept default [] [] l none []
  rw [List.append_nil] at h₁
  have s₁ := step_init1_nil M embed accept default r₁ (l.map embed).reverse [] []
  obtain ⟨r₂, h₂⟩ := init2_loop M embed accept default ([] : List αΓ) [] (l.map embed).reverse
    none []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_map] at h₂
  have s₂ := step_init2_nil M embed accept default r₂ ([] : List αΓ) (l.map embed) []
  obtain ⟨r₃, L, R, h₃, hT, hL, hR⟩ :=
    sim_run M embed accept ([] : List αΓ) [] n default none [] (l.map embed) c hrun
  obtain ⟨q, T⟩ := c
  cases hT
  replace hh : haltList (machine (αΓ := αΓ) M embed accept) [accept q] = _ := hh
  have s₃ := step_sim_none M embed accept q r₃ ([] : List αΓ) L R [] (tm0_halt M q L R hhalt)
  obtain ⟨r₄, h₄⟩ := cleanL_loop M embed accept q ([] : List αΓ) R [] L (some R.headI)
  have s₄ := step_cleanL_nil M embed accept q r₄ ([] : List αΓ) R []
  obtain ⟨r₅, h₅⟩ := cleanR_loop M embed accept q ([] : List αΓ) [] [] R none
  have s₅ := step_cleanR_nil M embed accept q r₅ ([] : List αΓ) [] []
  have key := (((((((((h₁.trans (Reach.single s₁)).trans h₂).trans (Reach.single s₂)).trans
    h₃).trans (Reach.single s₃)).trans h₄).trans (Reach.single s₄)).trans h₅).trans
    (Reach.single s₅))
  simp only [List.length_nil, List.length_map] at hL hR
  have key' : (flip bind (TM2.step (prog M embed accept)))^[_] (some _) = some _ := key
  exact ⟨_, by omega, key'.trans (congrArg some hh.symm)⟩

/-- `machine_run` as a bounded evaluation. -/
theorem machine_outputs [Fintype αΓ] [Fintype Γ] [Fintype Λ] (l : List αΓ) (N : ℕ) (b : Bool)
    (h : ∃ n ≤ N, ∃ c : TM0.Cfg Γ Λ,
      (flip bind (TM0.step M))^[n] (some (TM0.init (l.map embed))) = some c ∧
      TM0.step M c = none ∧ accept c.q = b) :
    Nonempty (TM2OutputsInTime (machine M embed accept) l (some [b])
      (3 * l.length + 3 * N + 5)) := by
  obtain ⟨n, hn, c, hrun, hhalt, rfl⟩ := h
  obtain ⟨m, hm, hm'⟩ := machine_run M embed accept l n c hrun hhalt
  exact ⟨⟨⟨m, hm'⟩, le_trans hm (by omega)⟩⟩

theorem time_eval (p : Polynomial ℕ) (N : ℕ) :
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 3 * p + Polynomial.C 5).eval N =
      3 * N + 3 * p.eval N + 5 := by
  simp

end SingleTapeToStack

open SingleTapeToStack in
/-- A function decided in polynomial time by a single-tape machine is computed
in polynomial time by a multi-stack machine. -/
theorem tm2_of_singleTape {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) (g : α → Bool) :
    SingleTapePolyTime ea g → Nonempty (TM2ComputableInPolyTime ea encodeBool g) := by
  rintro ⟨Γ, Λ, _, _, _, _, M, embed, accept, p, -, -, hrun⟩
  refine ⟨{
    tm := machine M embed accept
    inputAlphabet := Equiv.refl αΓ
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3 * p + Polynomial.C 5
    outputsFun := fun a => ?_ }⟩
  have h := (machine_outputs M embed accept (ea a) _ (g a) (hrun a)).some
  have e1 : List.map (Equiv.refl αΓ).invFun (ea a) = ea a := by simp
  have e2 : List.map (Equiv.refl Bool).invFun (encodeBool (g a)) = [g a] := by
    simp [encodeBool, pure]
  rw [time_eval]
  exact e1.symm ▸ e2.symm ▸ h

/-- The single-tape class P is contained in `InP`. -/
theorem inP_of_singleTapeInP (L : Language Bool) : SingleTapeInP L → InP L := by
  rintro ⟨d, hd, hm⟩
  exact ⟨d, hd, tm2_of_singleTape encodeBits d hm⟩

/-- The single-tape class NP is contained in `InNP`. -/
theorem inNP_of_singleTapeInNP (L : Language Bool) : SingleTapeInNP L → InNP L := by
  rintro ⟨v, p, hm, hv⟩
  exact ⟨v, p, tm2_of_singleTape encodePair v hm, hv⟩

#print axioms tm2_of_singleTape
#print axioms inP_of_singleTapeInP
#print axioms inNP_of_singleTapeInNP

end PvsNpCertificates
