module

public import PvsNpCertificates.Equivalence
public import PvsNpCertificates.Determinism
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic

/-!
An NP-complete language exists for the classes of `Statement.lean`:

    theorem exists_npComplete : ∃ B : Language Bool, NPComplete B

The witness is a universal language `Universal.U` ("bounded halting" for
single-tape machines, in a concrete encoding). Everything in this file is
proved; nothing is conditional. Consequently `pEqNP_iff_npComplete_inP` holds
for a concrete language (`exists_npComplete_pEqNP_iff`). This does not bear on
whether `PEqNP` or `PNeNP` holds.

## Design

The proof never programs a machine that inspects well-formedness. Instead the
universal language is *defined* by a total functional interpreter `simF` on
strings over a ten-letter working alphabet `W`, and three independent facts
are proved about it.

* `U = {w | ∃ c, |c| ≤ |w| ∧ verifyU (w, c) = true}` where
  `verifyU (w, c) = simF (decode (encodePair (w, c)))`. The decoder is a
  finite-state transducer: instance bits are read in the unary code
  `codeW` (letter number `i` is `true^i false`), and every certificate bit
  becomes one tape cell.
* `simF` reads, from one `W`-string: a clock `mark^t sep`, a cell budget
  `mark^m sep`, a transition table closed by `tend`, and a tape. It rejects if
  the tape has more than `m` cells; otherwise it performs at most `t`
  simulated steps (`runSim`, `macroStep`) and accepts exactly when a halting
  entry marked accepting is looked up.
* Encoding of a single-tape machine (`TM0.Machine Γ Λ`, accept set, injective
  numberings `sc` of states and `code` of symbols with the start state and
  the blank numbered `0`): a tape cell is `mark^(code a) sep`; the current
  state is `mark^(sc q)`; the table (`tableOf`, `entOf`, `entry`) has one row
  per state number, closed by `rsep`, and in each row one entry per symbol
  number, closed by `esep`. An entry is `mark^(sc q')` followed by a kind
  letter (`kL`, `kR`: move; `kW mark^(code b)`: write; `kY`/`kN`: no
  transition, accepting or not). Lookup skips one row per state mark and one
  entry per mark of the head cell. The tape is kept on two stacks of cells.
  Ill-formed strings need no special treatment: `simF` is total, and whatever
  it returns on them is by definition membership in `U`.

## Results, all proved here

1. `simF_correct` (pure): on `header t m table ++ cells R` the interpreter
   accepts iff `R` has at most `m` cells and the machine, started on tape `R`,
   reaches within fewer than `t` steps a configuration without successor
   whose state is accepting.
2. `simComputable` (machine): a hand-written eight-stack machine computes
   `simF` on every `W`-string within a cubic number of steps
   (`macroStep_size`, `ld_size` bound the stack sizes).
3. `transducerComputable` (machine): every finite-state transducer `trRun` is
   computed in linear time.
4. `mulNComputable`, `padPoly` (machine): for every polynomial `P` the map
   `x ↦ none^(P |x|) ++ x.map some` is computable in polynomial time
   (Horner's rule; one machine multiplies a unary counter by the length).
5. `inNP_U`: compose the decoder (3) with the simulator (2).
6. `npHard_U`: for `A` in NP take a single-tape verifier
   (`inNP_iff_singleTapeInNP`) with time polynomial `q` and certificate bound
   `p`. The reduction `redFun` pads `x` with a budget of `p(|x|) + |x|` cells
   and a clock of `q(p(|x|) + 2|x|) + 1` steps (4) and writes the header, the
   machine's table and the cells of `x` in bits by one transducer (3). The
   budget makes the simulator reject certificates longer than `p(|x|)`, and
   the clock suffices for every shorter one because polynomials over `ℕ` are
   monotone; (1) and determinism of the machine give the equivalence.
7. `npComplete_U`, `exists_npComplete`, `exists_npComplete_pEqNP_iff`.

The cell budget is needed because the definition of `InNP` constrains the
verifier only on certificates within the bound; without it a long
certificate could be accepted spuriously.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

namespace Universal

/-! ## Part 1. Shared definitions: alphabet, transducers, the functional model, encodings -/

/-- The working alphabet of the universal simulator. -/
inductive W
  | mark | sep | esep | rsep | kL | kR | kW | kY | kN | tend
  deriving DecidableEq

instance : Fintype W :=
  ⟨{.mark, .sep, .esep, .rsep, .kL, .kR, .kW, .kY, .kN, .tend}, fun k => by cases k <;> simp⟩

/-! ### Finite-state transducers -/

/-- Output of a deterministic finite-state transducer with transition/output
function `δ` and end-of-input output `fin`, started in state `s`. -/
def trRun {A B S : Type} (δ : S → A → S × List B) (fin : S → List B) : S → List A → List B
  | s, [] => fin s
  | s, a :: l => (δ s a).2 ++ trRun δ fin (δ s a).1 l

/-! ### The functional model of the simulator

Stacks: `clk` (clock), `q` (state, unary), `tb` (table still ahead), `tb'`
(table already passed, reversed), `tl` (tape left of the head, nearest cell on
top), `tr` (head cell and tape to its right). -/

/-- Move letters from `tb` to `tb'` up to and including the first `d`. -/
def skipTo (d : W) : List W → List W → List W × List W
  | [], acc => ([], acc)
  | a :: l, acc => if a = d then (l, a :: acc) else skipTo d l (a :: acc)

/-- For every letter of `q`, skip one row. Returns `(tb, tb')`. -/
def rowSel : List W → List W → List W → List W × List W
  | [], tb, tb' => (tb, tb')
  | _ :: q, tb, tb' => rowSel q (skipTo .rsep tb tb').1 (skipTo .rsep tb tb').2

/-- Pop the marks of the head cell from `tr` onto `tl`, skipping one entry per
mark; the first non-mark letter of `tr` is discarded. Arguments and result are
`(tr, tl, tb, tb')`. -/
def readSel : List W → List W → List W → List W → List W × List W × List W × List W
  | [], tl, tb, tb' => ([], tl, tb, tb')
  | a :: tr, tl, tb, tb' =>
    if a = .mark then readSel tr (.mark :: tl) (skipTo .esep tb tb').1 (skipTo .esep tb tb').2
    else (tr, tl, tb, tb')

/-- Copy the leading marks of `tb` to `q` (and `tb'`); the first non-mark
letter is the kind of the entry. Arguments `(tb, tb', q)`, result
`(kind, tb, tb', q)`. -/
def copyQ : List W → List W → List W → Option W × List W × List W × List W
  | [], tb', q => (none, [], tb', q)
  | a :: tb, tb', q =>
    if a = .mark then copyQ tb (a :: tb') (.mark :: q) else (some a, tb, a :: tb', q)

/-- Pop the leading marks of `tl`, pushing them on `tr` if `keep`; the first
non-mark letter of `tl` is discarded. Arguments and result `(tl, tr)`. -/
def backMv (keep : Bool) : List W → List W → List W × List W
  | [], tr => ([], tr)
  | a :: tl, tr =>
    if a = .mark then backMv keep tl (if keep then .mark :: tr else tr) else (tl, tr)

/-- Copy the leading marks of `tb` to `tr` (and `tb'`); the first non-mark
letter is moved to `tb'`. Arguments and result `(tb, tb', tr)`. -/
def copyW : List W → List W → List W → List W × List W × List W
  | [], tb', tr => ([], tb', tr)
  | a :: tb, tb', tr =>
    if a = .mark then copyW tb (a :: tb') (.mark :: tr) else (tb, a :: tb', tr)

/-- Result of one simulated step. -/
inductive MRes
  | cont (q tb tl tr : List W)
  | halt (b : Bool)

/-- One simulated step, started with `tb' = []`. -/
def macroStep (q tb tl tr : List W) : MRes :=
  let r₁ := rowSel q tb []
  let r₂ := readSel tr (.sep :: tl) r₁.1 r₁.2
  let r₃ := copyQ r₂.2.2.1 r₂.2.2.2 []
  match r₃.1 with
  | some .kR => .cont r₃.2.2.2 (r₃.2.2.1.reverse ++ r₃.2.1) r₂.2.1 r₂.1
  | some .kL =>
    let b₁ := backMv true r₂.2.1 (.sep :: r₂.1)
    let b₂ := backMv true b₁.1 (.sep :: b₁.2)
    .cont r₃.2.2.2 (r₃.2.2.1.reverse ++ r₃.2.1) b₂.1 b₂.2
  | some .kW =>
    let b₁ := backMv false r₂.2.1 (.sep :: r₂.1)
    let w := copyW r₃.2.1 r₃.2.2.1 b₁.2
    .cont r₃.2.2.2 (w.2.1.reverse ++ w.1) b₁.1 w.2.2
  | some .kY => .halt true
  | _ => .halt false

/-- Run with clock `clk`: one simulated step per clock letter. -/
def runSim : List W → List W → List W → List W → List W → Bool
  | [], _, _, _, _ => false
  | _ :: clk, q, tb, tl, tr =>
    match macroStep q tb tl tr with
    | .cont q' tb' tl' tr' => runSim clk q' tb' tl' tr'
    | .halt b => b

/-- Move leading marks of the input to `acc`; the first non-mark letter is
discarded. Result `(rest, acc)`. -/
def ldMarks : List W → List W → List W × List W
  | [], acc => ([], acc)
  | a :: l, acc => if a = .mark then ldMarks l (.mark :: acc) else (l, acc)

/-- Move letters of the input to `acc` up to the first `tend`, which is
discarded. Result `(rest, acc)`. -/
def ldTab : List W → List W → List W × List W
  | [], acc => ([], acc)
  | a :: l, acc => if a = .tend then (l, acc) else ldTab l (a :: acc)

/-- The function computed by the universal simulator on an arbitrary
`W`-string: read a clock, a cell budget, a table and a tape; reject if the tape
has more cells than the budget; otherwise run. -/
def simF (l : List W) : Bool :=
  let c := ldMarks l []
  let m := ldMarks c.1 []
  let t := ldTab m.1 []
  if m.2.length < t.1.count .sep then false
  else runSim c.2 [] t.2.reverse [] t.1

/-! ### Encoding single-tape machines -/

/-- `n` marks. -/
def marks (n : ℕ) : List W := List.replicate n .mark

/-- A tape cell holding the symbol with code `n`. -/
def encCell (n : ℕ) : List W := marks n ++ [.sep]

/-- A list of tape cells. -/
def encCells {Γ : Type} (code : Γ → ℕ) (l : List Γ) : List W :=
  l.flatMap fun a => encCell (code a)

/-- The table entry for one transition (`acc` says whether the state accepts). -/
def entry {Γ Λ : Type} (sc : Λ → ℕ) (code : Γ → ℕ) (acc : Bool) :
    Option (Λ × TM0.Stmt Γ) → List W
  | none => [if acc then .kY else .kN, .esep]
  | some (q', .move .left) => marks (sc q') ++ [.kL, .esep]
  | some (q', .move .right) => marks (sc q') ++ [.kR, .esep]
  | some (q', .write b) => marks (sc q') ++ .kW :: (marks (code b) ++ [.esep])

open Classical in
/-- The table entry at row `i`, column `j`: the transition of the state with
code `i` on the symbol with code `j`, or a rejecting dummy. -/
noncomputable def entOf {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ) (accept : Λ → Bool) (code : Γ → ℕ)
    (sc : Λ → ℕ) (i j : ℕ) : List W :=
  if h : ∃ q a, sc q = i ∧ code a = j then
    entry sc code (accept h.choose) (M h.choose h.choose_spec.choose)
  else [.kN, .esep]

/-- A table with `ns` rows of `ng` entries, each row terminated by `rsep`. -/
def tableOf (ns ng : ℕ) (ent : ℕ → ℕ → List W) : List W :=
  (List.range ns).flatMap fun i => (List.range ng).flatMap (ent i) ++ [.rsep]

/-- Clock `t`, cell budget `m`, table; to be followed by the tape cells. -/
def header (t m : ℕ) (table : List W) : List W :=
  marks t ++ .sep :: (marks m ++ .sep :: (table ++ [.tend]))

/-! ## Part 2. Size bounds for the functional model -/

section Size

theorem sz_skipTo (d : W) (l acc : List W) :
    (skipTo d l acc).1.length + (skipTo d l acc).2.length = l.length + acc.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    unfold skipTo
    split
    · simp only [List.length_cons]; omega
    · rw [ih]; simp only [List.length_cons]; omega

theorem sz_rowSel (q tb tb' : List W) :
    (rowSel q tb tb').1.length + (rowSel q tb tb').2.length = tb.length + tb'.length := by
  induction q generalizing tb tb' with
  | nil => rfl
  | cons a q ih =>
    unfold rowSel
    rw [ih, sz_skipTo]

theorem sz_readSel (tr tl tb tb' : List W) :
    (readSel tr tl tb tb').2.2.1.length + (readSel tr tl tb tb').2.2.2.length =
        tb.length + tb'.length ∧
      (readSel tr tl tb tb').1.length + (readSel tr tl tb tb').2.1.length ≤
        tr.length + tl.length := by
  induction tr generalizing tl tb tb' with
  | nil => exact ⟨rfl, le_refl _⟩
  | cons a tr ih =>
    unfold readSel
    split
    · obtain ⟨h₁, h₂⟩ := ih (.mark :: tl) (skipTo .esep tb tb').1 (skipTo .esep tb tb').2
      rw [sz_skipTo] at h₁
      simp only [List.length_cons] at h₂ ⊢
      exact ⟨h₁, by omega⟩
    · simp only [List.length_cons]
      exact ⟨trivial, by omega⟩

theorem sz_copyQ (tb tb' q : List W) :
    (copyQ tb tb' q).2.1.length + (copyQ tb tb' q).2.2.1.length = tb.length + tb'.length ∧
      (copyQ tb tb' q).2.2.2.length + (copyQ tb tb' q).2.1.length ≤ q.length + tb.length := by
  induction tb generalizing tb' q with
  | nil => exact ⟨rfl, le_refl _⟩
  | cons a tb ih =>
    unfold copyQ
    split
    · obtain ⟨h₁, h₂⟩ := ih (a :: tb') (.mark :: q)
      simp only [List.length_cons] at h₁ h₂ ⊢
      exact ⟨by omega, by omega⟩
    · simp only [List.length_cons]
      exact ⟨by omega, by omega⟩

theorem sz_backMv (keep : Bool) (tl tr : List W) :
    (backMv keep tl tr).1.length + (backMv keep tl tr).2.length ≤ tl.length + tr.length := by
  induction tl generalizing tr with
  | nil => exact le_refl _
  | cons a tl ih =>
    unfold backMv
    split
    · have h := ih (if keep then .mark :: tr else tr)
      cases keep
      · simp only [List.length_cons, Bool.false_eq_true, ite_false] at h ⊢
        omega
      · simp only [List.length_cons, ite_true] at h ⊢
        omega
    · simp only [List.length_cons]
      omega

theorem sz_copyW (tb tb' tr : List W) :
    (copyW tb tb' tr).1.length + (copyW tb tb' tr).2.1.length = tb.length + tb'.length ∧
      (copyW tb tb' tr).2.2.length + (copyW tb tb' tr).1.length ≤ tr.length + tb.length := by
  induction tb generalizing tb' tr with
  | nil => exact ⟨rfl, le_refl _⟩
  | cons a tb ih =>
    unfold copyW
    split
    · obtain ⟨h₁, h₂⟩ := ih (a :: tb') (.mark :: tr)
      simp only [List.length_cons] at h₁ h₂ ⊢
      exact ⟨by omega, by omega⟩
    · simp only [List.length_cons]
      exact ⟨by omega, by omega⟩

theorem macroStep_size {q tb tl tr q' tb' tl' tr' : List W}
    (h : macroStep q tb tl tr = .cont q' tb' tl' tr') :
    tb'.length = tb.length ∧ q'.length ≤ tb.length ∧
      tl'.length + tr'.length ≤ tl.length + tr.length + tb.length + 3 := by
  unfold macroStep at h
  dsimp only at h
  have e₁ := sz_rowSel q tb []
  obtain ⟨e₂, e₂'⟩ := sz_readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2
  generalize readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2 = r₂ at h e₂ e₂'
  obtain ⟨e₃, e₃'⟩ := sz_copyQ r₂.2.2.1 r₂.2.2.2 []
  generalize copyQ r₂.2.2.1 r₂.2.2.2 [] = r₃ at h e₃ e₃'
  simp only [List.length_cons, List.length_nil] at e₁ e₂ e₂' e₃ e₃'
  split at h
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := MRes.cont.inj h
    simp only [List.length_append, List.length_reverse]
    omega
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := MRes.cont.inj h
    have b₁ := sz_backMv true r₂.2.1 (.sep :: r₂.1)
    have b₂ := sz_backMv true (backMv true r₂.2.1 (.sep :: r₂.1)).1
      (.sep :: (backMv true r₂.2.1 (.sep :: r₂.1)).2)
    simp only [List.length_append, List.length_reverse, List.length_cons] at b₁ b₂ ⊢
    omega
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := MRes.cont.inj h
    have b₁ := sz_backMv false r₂.2.1 (.sep :: r₂.1)
    obtain ⟨w₁, w₂⟩ := sz_copyW r₃.2.1 r₃.2.2.1 (backMv false r₂.2.1 (.sep :: r₂.1)).2
    simp only [List.length_append, List.length_reverse, List.length_cons] at b₁ w₁ w₂ ⊢
    omega
  · cases h
  · cases h

theorem sz_ldMarks (l acc : List W) :
    (ldMarks l acc).1.length + (ldMarks l acc).2.length ≤ l.length + acc.length := by
  induction l generalizing acc with
  | nil => exact le_refl _
  | cons a l ih =>
    unfold ldMarks
    split
    · have h := ih (.mark :: acc)
      simp only [List.length_cons] at h ⊢
      omega
    · simp only [List.length_cons]
      omega

theorem sz_ldTab (l acc : List W) :
    (ldTab l acc).1.length + (ldTab l acc).2.length ≤ l.length + acc.length := by
  induction l generalizing acc with
  | nil => exact le_refl _
  | cons a l ih =>
    unfold ldTab
    split
    · simp only [List.length_cons]
      omega
    · have h := ih (a :: acc)
      simp only [List.length_cons] at h ⊢
      omega

theorem ld_size (l : List W) :
    (ldMarks l []).2.length + (ldMarks (ldMarks l []).1 []).2.length +
      (ldTab (ldMarks (ldMarks l []).1 []).1 []).2.length +
      (ldTab (ldMarks (ldMarks l []).1 []).1 []).1.length ≤ l.length := by
  have h₁ := sz_ldMarks l []
  have h₂ := sz_ldMarks (ldMarks l []).1 []
  have h₃ := sz_ldTab (ldMarks (ldMarks l []).1 []).1 []
  simp only [List.length_nil] at h₁ h₂ h₃
  omega

end Size

#print axioms Universal.macroStep_size
#print axioms Universal.ld_size

/-! ## Part 3. Finite-state transducers are computable in linear time -/

section Transducer

open StateTransition Function SingleTapeToStack PSubsetNP Composition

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

/-- Scratch symbols: "letter number `i` of the emission of state `s` on `o`". -/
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

#print axioms Universal.transducerComputable

/-! ## Part 4. Unary polynomial padding -/

section Pad

open StateTransition Function SingleTapeToStack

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

/-- For every polynomial `P`, the map `x ↦ none ^ P(|x|) ++ x` (with the
letters of `x` tagged `some`) is computable in polynomial time. -/
theorem padPoly (A : Type) [Fintype A] (P : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime (id : List A → List A)
      (id : List (Option A) → List (Option A))
      (fun x => List.replicate (P.eval x.length) none ++ x.map some)) := by
  induction P using Polynomial.recOnHorner with
  | M0 =>
    have h := transducerComputable (id : List A → List A)
      (fun (s : Unit) (a : A) => (s, [some a])) (fun _ => []) ()
    have e : (fun a : List A => trRun (fun (s : Unit) (a : A) => (s, [some a]))
        (fun _ => []) () (id a)) =
        fun x => List.replicate ((0 : Polynomial ℕ).eval x.length) none ++ x.map some := by
      funext x
      simp [pad_trRun_some]
    exact ⟨e ▸ h⟩
  | MC p a _ _ ih =>
    obtain ⟨hp⟩ := ih
    have h := transducerComputable (id : List (Option A) → List (Option A))
      (padPre a) (padPreFin a) false
    have e : (fun y : List (Option A) => trRun (padPre a) (padPreFin a) false (id y)) ∘
        (fun x : List A => List.replicate (p.eval x.length) none ++ x.map some) =
        fun x => List.replicate ((p + Polynomial.C a).eval x.length) none ++ x.map some := by
      funext x
      simp only [Function.comp, id, pad_trRun_pre, Polynomial.eval_add, Polynomial.eval_C]
      rw [Nat.add_comm, List.replicate_add, List.append_assoc]
    exact ⟨e ▸ compComputableInPolyTime hp h⟩
  | MX p _ ih =>
    obtain ⟨hp⟩ := ih
    obtain ⟨h⟩ := mulNComputable A
    have e : mulNFun ∘
        (fun x : List A => List.replicate (p.eval x.length) none ++ x.map some) =
        fun x => List.replicate ((p * Polynomial.X).eval x.length) none ++ x.map some := by
      funext x
      simp [mulNFun_pad]
    exact ⟨e ▸ compComputableInPolyTime hp h⟩

#print axioms Universal.mulNComputable
#print axioms Universal.padPoly

end Pad

/-! ## Part 5. The simulator machine computes the functional model in polynomial time -/

section SimMachine

open Turing Computability Function
open SingleTapeToStack (Reach)

/-! ### The universal simulator as a multi-stack machine -/

/-- The stacks of the simulator. -/
inductive SimK
  | clk | cnt | q | tb | tb2 | tl | tr | out
  deriving DecidableEq

instance : Fintype SimK :=
  ⟨{.clk, .cnt, .q, .tb, .tb2, .tl, .tr, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the simulator. -/
inductive SimL
  | ldClk | ldCnt | ldTab | chk | unchk | rewind | tick | rowLoop | rowSkip | readLoop
  | entSkip | copyQ | backStart | backLoop | copyW | clr
  deriving DecidableEq

instance : Fintype SimL :=
  ⟨{.ldClk, .ldCnt, .ldTab, .chk, .unchk, .rewind, .tick, .rowLoop, .rowSkip, .readLoop,
    .entSkip, .copyQ, .backStart, .backLoop, .copyW, .clr}, fun k => by cases k <;> simp⟩

/-- Stack alphabets: every stack holds letters of `W` except the output. -/
abbrev simΓ : SimK → Type
  | .clk => W
  | .cnt => W
  | .q => W
  | .tb => W
  | .tb2 => W
  | .tl => W
  | .tr => W
  | .out => Bool

/-- Internal state: a one-letter register, the answer, and two flags used
while moving cells back (`keep` the marks, do it `again`). -/
abbrev Simσ : Type := Option W × Bool × Bool × Bool

/-- Clear the register. -/
def simRst (v : Simσ) : Simσ := (none, v.2)

/-- Next label after reading the kind letter of an entry. -/
def simKL : W → SimL
  | .kR => .rewind
  | .kL => .backStart
  | .kW => .backStart
  | _ => .clr

/-- Internal state after reading the kind letter of an entry. -/
def simKV : W → Simσ
  | .kL => (none, false, true, true)
  | .kY => (none, true, false, false)
  | _ => (none, false, false, false)

/-- The program of the simulator. -/
def simProg : SimL → TM2.Stmt simΓ SimL Simσ
  | .ldClk =>
    .pop .tr (fun v o => (o, v.2))
      (.branch (fun v => decide (v.1 = some W.mark))
        (.push .clk (fun _ => W.mark) (.load simRst (.goto fun _ => .ldClk)))
        (.load simRst (.goto fun _ => .ldCnt)))
  | .ldCnt =>
    .pop .tr (fun v o => (o, v.2))
      (.branch (fun v => decide (v.1 = some W.mark))
        (.push .cnt (fun _ => W.mark) (.load simRst (.goto fun _ => .ldCnt)))
        (.load simRst (.goto fun _ => .ldTab)))
  | .ldTab =>
    .pop .tr (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone || decide (v.1 = some W.tend))
        (.load simRst (.goto fun _ => .chk))
        (.push .tb2 (fun v => v.1.getD W.mark) (.load simRst (.goto fun _ => .ldTab))))
  | .chk =>
    .pop .tr (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone)
        (.load simRst (.goto fun _ => .unchk))
        (.push .tl (fun v => v.1.getD W.mark)
          (.branch (fun v => decide (v.1 = some W.sep))
            (.pop .cnt (fun v o => (o, v.2))
              (.branch (fun v => v.1.isNone)
                (.load simRst (.goto fun _ => .clr))
                (.load simRst (.goto fun _ => .chk))))
            (.load simRst (.goto fun _ => .chk)))))
  | .unchk =>
    .pop .tl (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone)
        (.load simRst (.goto fun _ => .rewind))
        (.push .tr (fun v => v.1.getD W.mark) (.load simRst (.goto fun _ => .unchk))))
  | .rewind =>
    .pop .tb2 (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone)
        (.load simRst (.goto fun _ => .tick))
        (.push .tb (fun v => v.1.getD W.mark) (.load simRst (.goto fun _ => .rewind))))
  | .tick =>
    .pop .clk (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone)
        (.load simRst (.goto fun _ => .clr))
        (.push .tl (fun _ => W.sep) (.load simRst (.goto fun _ => .rowLoop))))
  | .rowLoop =>
    .pop .q (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone)
        (.load simRst (.goto fun _ => .readLoop))
        (.load simRst (.goto fun _ => .rowSkip)))
  | .rowSkip =>
    .pop .tb (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone)
        (.load simRst (.goto fun _ => .rowLoop))
        (.push .tb2 (fun v => v.1.getD W.mark)
          (.branch (fun v => decide (v.1 = some W.rsep))
            (.load simRst (.goto fun _ => .rowLoop))
            (.load simRst (.goto fun _ => .rowSkip)))))
  | .readLoop =>
    .pop .tr (fun v o => (o, v.2))
      (.branch (fun v => decide (v.1 = some W.mark))
        (.push .tl (fun _ => W.mark) (.load simRst (.goto fun _ => .entSkip)))
        (.load simRst (.goto fun _ => .copyQ)))
  | .entSkip =>
    .pop .tb (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone)
        (.load simRst (.goto fun _ => .readLoop))
        (.push .tb2 (fun v => v.1.getD W.mark)
          (.branch (fun v => decide (v.1 = some W.esep))
            (.load simRst (.goto fun _ => .readLoop))
            (.load simRst (.goto fun _ => .entSkip)))))
  | .copyQ =>
    .pop .tb (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone)
        (.load simRst (.goto fun _ => .clr))
        (.push .tb2 (fun v => v.1.getD W.mark)
          (.branch (fun v => decide (v.1 = some W.mark))
            (.push .q (fun _ => W.mark) (.load simRst (.goto fun _ => .copyQ)))
            (.branch (fun v => decide (v.1 = some W.kR))
              (.load simRst (.goto fun _ => .rewind))
              (.branch (fun v => decide (v.1 = some W.kL))
                (.load (fun _ => (none, false, true, true)) (.goto fun _ => .backStart))
                (.branch (fun v => decide (v.1 = some W.kW))
                  (.load simRst (.goto fun _ => .backStart))
                  (.branch (fun v => decide (v.1 = some W.kY))
                    (.load (fun _ => (none, true, false, false)) (.goto fun _ => .clr))
                    (.load simRst (.goto fun _ => .clr)))))))))
  | .backStart =>
    .push .tr (fun _ => W.sep) (.load simRst (.goto fun _ => .backLoop))
  | .backLoop =>
    .pop .tl (fun v o => (o, v.2))
      (.branch (fun v => decide (v.1 = some W.mark))
        (.branch (fun v => v.2.2.1)
          (.push .tr (fun _ => W.mark) (.load simRst (.goto fun _ => .backLoop)))
          (.load simRst (.goto fun _ => .backLoop)))
        (.branch (fun v => v.2.2.2)
          (.load (fun v => (none, v.2.1, v.2.2.1, false)) (.goto fun _ => .backStart))
          (.branch (fun v => v.2.2.1)
            (.load (fun v => (none, v.2.1, false, false)) (.goto fun _ => .rewind))
            (.load (fun v => (none, v.2.1, false, false)) (.goto fun _ => .copyW)))))
  | .copyW =>
    .pop .tb (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone)
        (.load simRst (.goto fun _ => .rewind))
        (.push .tb2 (fun v => v.1.getD W.mark)
          (.branch (fun v => decide (v.1 = some W.mark))
            (.push .tr (fun _ => W.mark) (.load simRst (.goto fun _ => .copyW)))
            (.load simRst (.goto fun _ => .rewind)))))
  | .clr =>
    .pop .clk (fun v o => (o, v.2))
      (.pop .cnt (fun v o => (v.1.or o, v.2))
        (.pop .q (fun v o => (v.1.or o, v.2))
          (.pop .tb (fun v o => (v.1.or o, v.2))
            (.pop .tb2 (fun v o => (v.1.or o, v.2))
              (.pop .tl (fun v o => (v.1.or o, v.2))
                (.pop .tr (fun v o => (v.1.or o, v.2))
                  (.branch (fun v => v.1.isNone)
                    (.push .out (fun v => v.2.1)
                      (.load (fun _ => (none, false, false, false)) .halt))
                    (.load simRst (.goto fun _ => .clr)))))))))

/-- The simulator. -/
def simTM : FinTM2 where
  K := SimK
  k₀ := .tr
  k₁ := .out
  Γ := simΓ
  Λ := SimL
  main := .ldClk
  σ := Simσ
  initialState := (none, false, false, false)
  Γk₀Fin := inferInstanceAs (Fintype W)
  m := simProg

/-- The stacks, given their contents. -/
def simStk (clk cnt q tb tb2 tl tr : List W) (o : List Bool) : ∀ k, List (simΓ k)
  | .clk => clk
  | .cnt => cnt
  | .q => q
  | .tb => tb
  | .tb2 => tb2
  | .tl => tl
  | .tr => tr
  | .out => o

/-- A running configuration. -/
abbrev simC (l : SimL) (v : Simσ) (clk cnt q tb tb2 tl tr : List W) (o : List Bool) :
    TM2.Cfg simΓ SimL Simσ :=
  ⟨some l, v, simStk clk cnt q tb tb2 tl tr o⟩

variable (clk cnt q tb tb2 tl tr : List W) (o : List Bool)

@[simp] theorem simStk_upd_clk (x : List W) :
    update (simStk clk cnt q tb tb2 tl tr o) .clk x = simStk x cnt q tb tb2 tl tr o := by
  funext k; cases k <;> rfl

@[simp] theorem simStk_upd_cnt (x : List W) :
    update (simStk clk cnt q tb tb2 tl tr o) .cnt x = simStk clk x q tb tb2 tl tr o := by
  funext k; cases k <;> rfl

@[simp] theorem simStk_upd_q (x : List W) :
    update (simStk clk cnt q tb tb2 tl tr o) .q x = simStk clk cnt x tb tb2 tl tr o := by
  funext k; cases k <;> rfl

@[simp] theorem simStk_upd_tb (x : List W) :
    update (simStk clk cnt q tb tb2 tl tr o) .tb x = simStk clk cnt q x tb2 tl tr o := by
  funext k; cases k <;> rfl

@[simp] theorem simStk_upd_tb2 (x : List W) :
    update (simStk clk cnt q tb tb2 tl tr o) .tb2 x = simStk clk cnt q tb x tl tr o := by
  funext k; cases k <;> rfl

@[simp] theorem simStk_upd_tl (x : List W) :
    update (simStk clk cnt q tb tb2 tl tr o) .tl x = simStk clk cnt q tb tb2 x tr o := by
  funext k; cases k <;> rfl

@[simp] theorem simStk_upd_tr (x : List W) :
    update (simStk clk cnt q tb tb2 tl tr o) .tr x = simStk clk cnt q tb tb2 tl x o := by
  funext k; cases k <;> rfl

@[simp] theorem simStk_upd_out (x : List Bool) :
    update (simStk clk cnt q tb tb2 tl tr o) .out x = simStk clk cnt q tb tb2 tl tr x := by
  funext k; cases k <;> rfl

/-! ### Single steps -/

theorem sim_ldClk_nil :
    TM2.step simProg (simC .ldClk (none, false, false, false) clk cnt q tb tb2 tl [] o) =
      some (simC .ldCnt (none, false, false, false) clk cnt q tb tb2 tl [] o) := by
  simp [simProg, simStk, simRst]

theorem sim_ldClk_cons (a : W) :
    TM2.step simProg (simC .ldClk (none, false, false, false) clk cnt q tb tb2 tl (a :: tr) o) =
      some (if a = .mark then
        simC .ldClk (none, false, false, false) (.mark :: clk) cnt q tb tb2 tl tr o
      else simC .ldCnt (none, false, false, false) clk cnt q tb tb2 tl tr o) := by
  by_cases h : a = .mark <;> simp [simProg, simStk, simRst, h]

theorem sim_ldCnt_nil :
    TM2.step simProg (simC .ldCnt (none, false, false, false) clk cnt q tb tb2 tl [] o) =
      some (simC .ldTab (none, false, false, false) clk cnt q tb tb2 tl [] o) := by
  simp [simProg, simStk, simRst]

theorem sim_ldCnt_cons (a : W) :
    TM2.step simProg (simC .ldCnt (none, false, false, false) clk cnt q tb tb2 tl (a :: tr) o) =
      some (if a = .mark then
        simC .ldCnt (none, false, false, false) clk (.mark :: cnt) q tb tb2 tl tr o
      else simC .ldTab (none, false, false, false) clk cnt q tb tb2 tl tr o) := by
  by_cases h : a = .mark <;> simp [simProg, simStk, simRst, h]

theorem sim_ldTab_nil :
    TM2.step simProg (simC .ldTab (none, false, false, false) clk cnt q tb tb2 tl [] o) =
      some (simC .chk (none, false, false, false) clk cnt q tb tb2 tl [] o) := by
  simp [simProg, simStk, simRst]

theorem sim_ldTab_cons (a : W) :
    TM2.step simProg (simC .ldTab (none, false, false, false) clk cnt q tb tb2 tl (a :: tr) o) =
      some (if a = .tend then
        simC .chk (none, false, false, false) clk cnt q tb tb2 tl tr o
      else simC .ldTab (none, false, false, false) clk cnt q tb (a :: tb2) tl tr o) := by
  by_cases h : a = .tend <;> simp [simProg, simStk, simRst, h]

theorem sim_chk_nil :
    TM2.step simProg (simC .chk (none, false, false, false) clk cnt q tb tb2 tl [] o) =
      some (simC .unchk (none, false, false, false) clk cnt q tb tb2 tl [] o) := by
  simp [simProg, simStk, simRst]

theorem sim_chk_cons (a : W) (h : a ≠ .sep) :
    TM2.step simProg (simC .chk (none, false, false, false) clk cnt q tb tb2 tl (a :: tr) o) =
      some (simC .chk (none, false, false, false) clk cnt q tb tb2 (a :: tl) tr o) := by
  simp [simProg, simStk, simRst, h]

theorem sim_chk_sep_nil :
    TM2.step simProg (simC .chk (none, false, false, false) clk [] q tb tb2 tl (.sep :: tr) o) =
      some (simC .clr (none, false, false, false) clk [] q tb tb2 (.sep :: tl) tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_chk_sep_cons (c : W) :
    TM2.step simProg (simC .chk (none, false, false, false) clk (c :: cnt) q tb tb2 tl (.sep :: tr) o) =
      some (simC .chk (none, false, false, false) clk cnt q tb tb2 (.sep :: tl) tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_unchk_nil :
    TM2.step simProg (simC .unchk (none, false, false, false) clk cnt q tb tb2 [] tr o) =
      some (simC .rewind (none, false, false, false) clk cnt q tb tb2 [] tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_unchk_cons (a : W) :
    TM2.step simProg (simC .unchk (none, false, false, false) clk cnt q tb tb2 (a :: tl) tr o) =
      some (simC .unchk (none, false, false, false) clk cnt q tb tb2 tl (a :: tr) o) := by
  simp [simProg, simStk, simRst]

theorem sim_rewind_nil :
    TM2.step simProg (simC .rewind (none, false, false, false) clk cnt q tb [] tl tr o) =
      some (simC .tick (none, false, false, false) clk cnt q tb [] tl tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_rewind_cons (a : W) :
    TM2.step simProg (simC .rewind (none, false, false, false) clk cnt q tb (a :: tb2) tl tr o) =
      some (simC .rewind (none, false, false, false) clk cnt q (a :: tb) tb2 tl tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_tick_nil :
    TM2.step simProg (simC .tick (none, false, false, false) [] cnt q tb tb2 tl tr o) =
      some (simC .clr (none, false, false, false) [] cnt q tb tb2 tl tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_tick_cons (a : W) :
    TM2.step simProg (simC .tick (none, false, false, false) (a :: clk) cnt q tb tb2 tl tr o) =
      some (simC .rowLoop (none, false, false, false) clk cnt q tb tb2 (.sep :: tl) tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_rowLoop_nil :
    TM2.step simProg (simC .rowLoop (none, false, false, false) clk cnt [] tb tb2 tl tr o) =
      some (simC .readLoop (none, false, false, false) clk cnt [] tb tb2 tl tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_rowLoop_cons (a : W) :
    TM2.step simProg (simC .rowLoop (none, false, false, false) clk cnt (a :: q) tb tb2 tl tr o) =
      some (simC .rowSkip (none, false, false, false) clk cnt q tb tb2 tl tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_rowSkip_nil :
    TM2.step simProg (simC .rowSkip (none, false, false, false) clk cnt q [] tb2 tl tr o) =
      some (simC .rowLoop (none, false, false, false) clk cnt q [] tb2 tl tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_rowSkip_cons (a : W) :
    TM2.step simProg (simC .rowSkip (none, false, false, false) clk cnt q (a :: tb) tb2 tl tr o) =
      some (if a = .rsep then
        simC .rowLoop (none, false, false, false) clk cnt q tb (a :: tb2) tl tr o
      else simC .rowSkip (none, false, false, false) clk cnt q tb (a :: tb2) tl tr o) := by
  by_cases h : a = .rsep <;> simp [simProg, simStk, simRst, h]

theorem sim_readLoop_nil :
    TM2.step simProg (simC .readLoop (none, false, false, false) clk cnt q tb tb2 tl [] o) =
      some (simC .copyQ (none, false, false, false) clk cnt q tb tb2 tl [] o) := by
  simp [simProg, simStk, simRst]

theorem sim_readLoop_cons (a : W) :
    TM2.step simProg (simC .readLoop (none, false, false, false) clk cnt q tb tb2 tl (a :: tr) o) =
      some (if a = .mark then
        simC .entSkip (none, false, false, false) clk cnt q tb tb2 (.mark :: tl) tr o
      else simC .copyQ (none, false, false, false) clk cnt q tb tb2 tl tr o) := by
  by_cases h : a = .mark <;> simp [simProg, simStk, simRst, h]

theorem sim_entSkip_nil :
    TM2.step simProg (simC .entSkip (none, false, false, false) clk cnt q [] tb2 tl tr o) =
      some (simC .readLoop (none, false, false, false) clk cnt q [] tb2 tl tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_entSkip_cons (a : W) :
    TM2.step simProg (simC .entSkip (none, false, false, false) clk cnt q (a :: tb) tb2 tl tr o) =
      some (if a = .esep then
        simC .readLoop (none, false, false, false) clk cnt q tb (a :: tb2) tl tr o
      else simC .entSkip (none, false, false, false) clk cnt q tb (a :: tb2) tl tr o) := by
  by_cases h : a = .esep <;> simp [simProg, simStk, simRst, h]

theorem sim_copyQ_nil :
    TM2.step simProg (simC .copyQ (none, false, false, false) clk cnt q [] tb2 tl tr o) =
      some (simC .clr (none, false, false, false) clk cnt q [] tb2 tl tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_copyQ_mark :
    TM2.step simProg (simC .copyQ (none, false, false, false) clk cnt q (.mark :: tb) tb2 tl tr o) =
      some (simC .copyQ (none, false, false, false) clk cnt (.mark :: q) tb (.mark :: tb2) tl tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_copyQ_kind (a : W) (h : a ≠ .mark) :
    TM2.step simProg (simC .copyQ (none, false, false, false) clk cnt q (a :: tb) tb2 tl tr o) =
      some (simC (simKL a) (simKV a) clk cnt q tb (a :: tb2) tl tr o) := by
  cases a <;> simp [simProg, simStk, simRst, simKL, simKV] at h ⊢

theorem sim_backStart (f k g : Bool) :
    TM2.step simProg (simC .backStart (none, f, k, g) clk cnt q tb tb2 tl tr o) =
      some (simC .backLoop (none, f, k, g) clk cnt q tb tb2 tl (.sep :: tr) o) := by
  simp [simProg, simStk, simRst]

theorem sim_backLoop_mark (f k g : Bool) :
    TM2.step simProg (simC .backLoop (none, f, k, g) clk cnt q tb tb2 (.mark :: tl) tr o) =
      some (simC .backLoop (none, f, k, g) clk cnt q tb tb2 tl (if k then .mark :: tr else tr) o) := by
  cases k <;> simp [simProg, simStk, simRst]

theorem sim_backLoop_nil (f k g : Bool) :
    TM2.step simProg (simC .backLoop (none, f, k, g) clk cnt q tb tb2 [] tr o) =
      some (if g then simC .backStart (none, f, k, false) clk cnt q tb tb2 [] tr o
      else if k then simC .rewind (none, f, false, false) clk cnt q tb tb2 [] tr o
      else simC .copyW (none, f, false, false) clk cnt q tb tb2 [] tr o) := by
  cases g <;> cases k <;> simp [simProg, simStk, simRst]

theorem sim_backLoop_cons (f k g : Bool) (a : W) (h : a ≠ .mark) :
    TM2.step simProg (simC .backLoop (none, f, k, g) clk cnt q tb tb2 (a :: tl) tr o) =
      some (if g then simC .backStart (none, f, k, false) clk cnt q tb tb2 tl tr o
      else if k then simC .rewind (none, f, false, false) clk cnt q tb tb2 tl tr o
      else simC .copyW (none, f, false, false) clk cnt q tb tb2 tl tr o) := by
  cases g <;> cases k <;> simp [simProg, simStk, simRst, h]

theorem sim_copyW_nil :
    TM2.step simProg (simC .copyW (none, false, false, false) clk cnt q [] tb2 tl tr o) =
      some (simC .rewind (none, false, false, false) clk cnt q [] tb2 tl tr o) := by
  simp [simProg, simStk, simRst]

theorem sim_copyW_cons (a : W) :
    TM2.step simProg (simC .copyW (none, false, false, false) clk cnt q (a :: tb) tb2 tl tr o) =
      some (if a = .mark then
        simC .copyW (none, false, false, false) clk cnt q tb (a :: tb2) tl (.mark :: tr) o
      else simC .rewind (none, false, false, false) clk cnt q tb (a :: tb2) tl tr o) := by
  by_cases h : a = .mark <;> simp [simProg, simStk, simRst, h]

theorem sim_clr_nil (f : Bool) :
    TM2.step simProg (simC .clr (none, f, false, false) [] [] [] [] [] [] [] o) =
      some ⟨none, (none, false, false, false), simStk [] [] [] [] [] [] [] (f :: o)⟩ := by
  simp [simProg, simStk]

theorem sim_clr_cons (f : Bool)
    (h : ¬(clk = [] ∧ cnt = [] ∧ q = [] ∧ tb = [] ∧ tb2 = [] ∧ tl = [] ∧ tr = [])) :
    TM2.step simProg (simC .clr (none, f, false, false) clk cnt q tb tb2 tl tr o) =
      some (simC .clr (none, f, false, false) clk.tail cnt.tail q.tail tb.tail tb2.tail tl.tail
        tr.tail o) := by
  simp only [not_and] at h
  simp [simProg, simStk, simRst]
  exact h

/-! ### Bounded reachability -/

/-- `b` is reached from `a` in at most `n` steps of the simulator. -/
def SimR (n : ℕ) (a b : TM2.Cfg simΓ SimL Simσ) : Prop :=
  ∃ m ≤ n, Reach (TM2.step simProg) m a b

theorem SimR.refl (a : TM2.Cfg simΓ SimL Simσ) : SimR 0 a a := ⟨0, le_refl _, Reach.refl _ _⟩

theorem SimR.head {n : ℕ} {a b c : TM2.Cfg simΓ SimL Simσ}
    (h₁ : TM2.step simProg a = some b) (h₂ : SimR n b c) : SimR (n + 1) a c := by
  obtain ⟨m, hm, h⟩ := h₂
  exact ⟨m + 1, by omega, Reach.head h₁ h⟩

theorem SimR.trans {n m : ℕ} {a b c : TM2.Cfg simΓ SimL Simσ}
    (h₁ : SimR n a b) (h₂ : SimR m b c) : SimR (n + m) a c := by
  obtain ⟨n', hn, h⟩ := h₁
  obtain ⟨m', hm, h'⟩ := h₂
  exact ⟨n' + m', by omega, h.trans h'⟩

theorem SimR.mono {n m : ℕ} {a b : TM2.Cfg simΓ SimL Simσ}
    (h : SimR n a b) (hnm : n ≤ m) : SimR m a b := by
  obtain ⟨n', hn, h⟩ := h
  exact ⟨n', by omega, h⟩

theorem SimR.single {a b : TM2.Cfg simΓ SimL Simσ}
    (h : TM2.step simProg a = some b) : SimR 1 a b := SimR.head h (SimR.refl b)

/-! ### Sizes in the functional model -/

theorem simsz_skipTo (d : W) (l acc : List W) :
    (skipTo d l acc).1.length + (skipTo d l acc).2.length = l.length + acc.length := by
  induction l generalizing acc with
  | nil => simp [skipTo]
  | cons a l ih =>
    by_cases h : a = d
    · simp [skipTo, h]; omega
    · simp only [skipTo, h, ↓reduceIte, ih, List.length_cons]; omega

theorem simsz_skipTo_le (d : W) (l acc : List W) : (skipTo d l acc).1.length ≤ l.length := by
  induction l generalizing acc with
  | nil => simp [skipTo]
  | cons a l ih =>
    by_cases h : a = d
    · simp [skipTo, h]
    · simp only [skipTo, h, ↓reduceIte, List.length_cons]
      exact le_trans (ih _) (Nat.le_succ _)

theorem simsz_rowSel_le (q tb tb2 : List W) : (rowSel q tb tb2).1.length ≤ tb.length := by
  induction q generalizing tb tb2 with
  | nil => simp [rowSel]
  | cons a q ih => exact le_trans (ih _ _) (simsz_skipTo_le _ _ _)

theorem simsz_rowSel (q tb tb2 : List W) :
    (rowSel q tb tb2).1.length + (rowSel q tb tb2).2.length = tb.length + tb2.length := by
  induction q generalizing tb tb2 with
  | nil => simp [rowSel]
  | cons a q ih => simp only [rowSel, ih, simsz_skipTo]

theorem simsz_readSel (tr tl tb tb2 : List W) :
    (readSel tr tl tb tb2).2.2.1.length + (readSel tr tl tb tb2).2.2.2.length =
        tb.length + tb2.length ∧
      (readSel tr tl tb tb2).1.length + (readSel tr tl tb tb2).2.1.length ≤
        tr.length + tl.length := by
  induction tr generalizing tl tb tb2 with
  | nil => simp [readSel]
  | cons a tr ih =>
    by_cases h : a = .mark
    · subst h
      simp only [readSel, ↓reduceIte]
      obtain ⟨h₁, h₂⟩ := ih (.mark :: tl) (skipTo .esep tb tb2).1 (skipTo .esep tb tb2).2
      refine ⟨by rw [h₁, simsz_skipTo], ?_⟩
      simp only [List.length_cons] at h₂ ⊢
      omega
    · simp only [readSel, h, ↓reduceIte, List.length_cons]
      exact ⟨trivial, by omega⟩

theorem simsz_copyQ (tb tb2 q : List W) :
    (copyQ tb tb2 q).2.1.length + (copyQ tb tb2 q).2.2.1.length = tb.length + tb2.length ∧
      (copyQ tb tb2 q).2.2.2.length ≤ tb.length + q.length := by
  induction tb generalizing tb2 q with
  | nil => simp [copyQ]
  | cons a tb ih =>
    by_cases h : a = .mark
    · subst h
      simp only [copyQ, ↓reduceIte]
      obtain ⟨h₁, h₂⟩ := ih (.mark :: tb2) (.mark :: q)
      simp only [List.length_cons] at h₁ h₂ ⊢
      omega
    · simp only [copyQ, h, ↓reduceIte, List.length_cons]
      exact ⟨by omega, by omega⟩

theorem simsz_backMv (k : Bool) (tl tr : List W) :
    (backMv k tl tr).1.length + (backMv k tl tr).2.length ≤ tl.length + tr.length := by
  induction tl generalizing tr with
  | nil => simp [backMv]
  | cons a tl ih =>
    by_cases h : a = .mark
    · subst h
      have := ih (if k = true then W.mark :: tr else tr)
      cases k <;>
        simp only [backMv, ↓reduceIte, Bool.false_eq_true, List.length_cons] at this ⊢ <;>
        omega
    · simp only [backMv, h, ↓reduceIte, List.length_cons]
      omega

theorem simsz_copyW (tb tb2 tr : List W) :
    (copyW tb tb2 tr).1.length + (copyW tb tb2 tr).2.1.length = tb.length + tb2.length ∧
      (copyW tb tb2 tr).2.2.length ≤ tb.length + tr.length := by
  induction tb generalizing tb2 tr with
  | nil => simp [copyW]
  | cons a tb ih =>
    by_cases h : a = .mark
    · subst h
      simp only [copyW, ↓reduceIte]
      obtain ⟨h₁, h₂⟩ := ih (.mark :: tb2) (.mark :: tr)
      simp only [List.length_cons] at h₁ h₂ ⊢
      omega
    · simp only [copyW, h, ↓reduceIte, List.length_cons]
      exact ⟨by omega, by omega⟩

/-! ### Loops -/

theorem sim_ldClk_loop : ∀ (tr clk : List W),
    SimR (tr.length + 1) (simC .ldClk (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .ldCnt (none, false, false, false) (ldMarks tr clk).2 cnt q tb tb2 tl (ldMarks tr clk).1 o) := by
  intro tr
  induction tr with
  | nil => exact fun clk => SimR.single (sim_ldClk_nil ..)
  | cons a tr ih =>
    intro clk
    have h := sim_ldClk_cons clk cnt q tb tb2 tl tr o a
    by_cases ha : a = .mark
    · subst ha
      simp only [↓reduceIte] at h
      simp only [ldMarks, ↓reduceIte]
      exact SimR.head h (ih _)
    · simp only [ha, ↓reduceIte] at h
      simp only [ldMarks, ha, ↓reduceIte]
      exact (SimR.single h).mono (by simp only [List.length_cons]; omega)

theorem sim_ldCnt_loop : ∀ (tr cnt : List W),
    SimR (tr.length + 1) (simC .ldCnt (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .ldTab (none, false, false, false) clk (ldMarks tr cnt).2 q tb tb2 tl (ldMarks tr cnt).1 o) := by
  intro tr
  induction tr with
  | nil => exact fun cnt => SimR.single (sim_ldCnt_nil ..)
  | cons a tr ih =>
    intro cnt
    have h := sim_ldCnt_cons clk cnt q tb tb2 tl tr o a
    by_cases ha : a = .mark
    · subst ha
      simp only [↓reduceIte] at h
      simp only [ldMarks, ↓reduceIte]
      exact SimR.head h (ih _)
    · simp only [ha, ↓reduceIte] at h
      simp only [ldMarks, ha, ↓reduceIte]
      exact (SimR.single h).mono (by simp only [List.length_cons]; omega)

theorem sim_ldTab_loop : ∀ (tr tb2 : List W),
    SimR (tr.length + 1) (simC .ldTab (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .chk (none, false, false, false) clk cnt q tb (ldTab tr tb2).2 tl (ldTab tr tb2).1 o) := by
  intro tr
  induction tr with
  | nil => exact fun tb2 => SimR.single (sim_ldTab_nil ..)
  | cons a tr ih =>
    intro tb2
    have h := sim_ldTab_cons clk cnt q tb tb2 tl tr o a
    by_cases ha : a = .tend
    · subst ha
      simp only [↓reduceIte] at h
      simp only [ldTab, ↓reduceIte]
      exact (SimR.single h).mono (by simp only [List.length_cons]; omega)
    · simp only [ha, ↓reduceIte] at h
      simp only [ldTab, ha, ↓reduceIte]
      exact SimR.head h (ih _)

theorem sim_unchk_loop : ∀ (tl tr : List W),
    SimR (tl.length + 1) (simC .unchk (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .rewind (none, false, false, false) clk cnt q tb tb2 [] (tl.reverse ++ tr) o) := by
  intro tl
  induction tl with
  | nil => exact fun tr => SimR.single (sim_unchk_nil ..)
  | cons a tl ih =>
    intro tr
    have h := SimR.head (sim_unchk_cons clk cnt q tb tb2 tl tr o a) (ih (a :: tr))
    simpa using h

theorem sim_rewind_loop : ∀ (tb2 tb : List W),
    SimR (tb2.length + 1) (simC .rewind (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .tick (none, false, false, false) clk cnt q (tb2.reverse ++ tb) [] tl tr o) := by
  intro tb2
  induction tb2 with
  | nil => exact fun tb => SimR.single (sim_rewind_nil ..)
  | cons a tb2 ih =>
    intro tb
    have h := SimR.head (sim_rewind_cons clk cnt q tb tb2 tl tr o a) (ih (a :: tb))
    simpa using h

theorem sim_rowSkip_loop : ∀ (tb tb2 : List W),
    SimR (tb.length + 1 - (skipTo .rsep tb tb2).1.length) (simC .rowSkip (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .rowLoop (none, false, false, false) clk cnt q (skipTo .rsep tb tb2).1 (skipTo .rsep tb tb2).2 tl tr o) := by
  intro tb
  induction tb with
  | nil => exact fun tb2 => SimR.single (sim_rowSkip_nil ..)
  | cons a tb ih =>
    intro tb2
    have h := sim_rowSkip_cons clk cnt q tb tb2 tl tr o a
    have hs := simsz_skipTo_le .rsep tb (a :: tb2)
    by_cases ha : a = .rsep
    · subst ha
      simp only [↓reduceIte] at h
      simp only [skipTo, ↓reduceIte]
      exact (SimR.single h).mono (by simp only [List.length_cons]; omega)
    · simp only [ha, ↓reduceIte] at h
      simp only [skipTo, ha, ↓reduceIte]
      exact (SimR.head h (ih _)).mono (by simp only [List.length_cons] at hs ⊢; omega)

theorem sim_entSkip_loop : ∀ (tb tb2 : List W),
    SimR (tb.length + 1 - (skipTo .esep tb tb2).1.length) (simC .entSkip (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .readLoop (none, false, false, false) clk cnt q (skipTo .esep tb tb2).1 (skipTo .esep tb tb2).2 tl tr o) := by
  intro tb
  induction tb with
  | nil => exact fun tb2 => SimR.single (sim_entSkip_nil ..)
  | cons a tb ih =>
    intro tb2
    have h := sim_entSkip_cons clk cnt q tb tb2 tl tr o a
    have hs := simsz_skipTo_le .esep tb (a :: tb2)
    by_cases ha : a = .esep
    · subst ha
      simp only [↓reduceIte] at h
      simp only [skipTo, ↓reduceIte]
      exact (SimR.single h).mono (by simp only [List.length_cons]; omega)
    · simp only [ha, ↓reduceIte] at h
      simp only [skipTo, ha, ↓reduceIte]
      exact (SimR.head h (ih _)).mono (by simp only [List.length_cons] at hs ⊢; omega)

theorem sim_rowLoop_loop : ∀ (q tb tb2 : List W),
    SimR (3 * q.length + tb.length + 1 - (rowSel q tb tb2).1.length) (simC .rowLoop (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .readLoop (none, false, false, false) clk cnt [] (rowSel q tb tb2).1 (rowSel q tb tb2).2 tl tr o) := by
  intro q
  induction q with
  | nil => exact fun tb tb2 => (SimR.single (sim_rowLoop_nil ..)).mono (by simp [rowSel])
  | cons a q ih =>
    intro tb tb2
    have h₁ := sim_rowLoop_cons clk cnt q tb tb2 tl tr o a
    have h₂ := sim_rowSkip_loop clk cnt q tl tr o tb tb2
    have h₃ := ih (skipTo .rsep tb tb2).1 (skipTo .rsep tb tb2).2
    have hs := simsz_skipTo_le .rsep tb tb2
    have hr := simsz_rowSel_le q (skipTo .rsep tb tb2).1 (skipTo .rsep tb tb2).2
    simp only [rowSel]
    exact (SimR.head h₁ (h₂.trans h₃)).mono (by simp only [List.length_cons]; omega)

theorem sim_readLoop_loop : ∀ (tr tl tb tb2 : List W),
    SimR (3 * tr.length + tb.length + 1) (simC .readLoop (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .copyQ (none, false, false, false) clk cnt q (readSel tr tl tb tb2).2.2.1 (readSel tr tl tb tb2).2.2.2 (readSel tr tl tb tb2).2.1 (readSel tr tl tb tb2).1 o) := by
  intro tr
  induction tr with
  | nil => exact fun tl tb tb2 => (SimR.single (sim_readLoop_nil ..)).mono (by simp)
  | cons a tr ih =>
    intro tl tb tb2
    have h₁ := sim_readLoop_cons clk cnt q tb tb2 tl tr o a
    by_cases ha : a = .mark
    · subst ha
      simp only [↓reduceIte] at h₁
      have h₂ := sim_entSkip_loop clk cnt q (.mark :: tl) tr o tb tb2
      have h₃ := ih (.mark :: tl) (skipTo .esep tb tb2).1 (skipTo .esep tb tb2).2
      have hs := simsz_skipTo_le .esep tb tb2
      simp only [readSel, ↓reduceIte]
      exact (SimR.head h₁ (h₂.trans h₃)).mono (by simp only [List.length_cons]; omega)
    · simp only [ha, ↓reduceIte] at h₁
      simp only [readSel, ha, ↓reduceIte]
      exact (SimR.single h₁).mono (by simp only [List.length_cons]; omega)

/-- Label reached after reading the kind of an entry (`none`: table exhausted). -/
def simKLo : Option W → SimL
  | none => .clr
  | some a => simKL a

/-- Internal state after reading the kind of an entry. -/
def simKVo : Option W → Simσ
  | none => (none, false, false, false)
  | some a => simKV a

theorem sim_copyQ_loop : ∀ (tb tb2 q : List W),
    SimR (tb.length + 1) (simC .copyQ (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC (simKLo (copyQ tb tb2 q).1) (simKVo (copyQ tb tb2 q).1) clk cnt (copyQ tb tb2 q).2.2.2
        (copyQ tb tb2 q).2.1 (copyQ tb tb2 q).2.2.1 tl tr o) := by
  intro tb
  induction tb with
  | nil => exact fun tb2 q => SimR.single (sim_copyQ_nil ..)
  | cons a tb ih =>
    intro tb2 q
    by_cases ha : a = .mark
    · subst ha
      simp only [copyQ, ↓reduceIte]
      exact SimR.head (sim_copyQ_mark clk cnt q tb tb2 tl tr o) (ih _ _)
    · simp only [copyQ, ha, ↓reduceIte]
      exact (SimR.single (sim_copyQ_kind clk cnt q tb tb2 tl tr o a ha)).mono
        (by simp only [List.length_cons]; omega)

theorem sim_backLoop_loop (f k g : Bool) : ∀ (tl tr : List W),
    SimR (tl.length + 1) (simC .backLoop (none, f, k, g) clk cnt q tb tb2 tl tr o)
      (if g then simC .backStart (none, f, k, false) clk cnt q tb tb2 (backMv k tl tr).1 (backMv k tl tr).2 o
      else if k then simC .rewind (none, f, false, false) clk cnt q tb tb2 (backMv k tl tr).1 (backMv k tl tr).2 o
      else simC .copyW (none, f, false, false) clk cnt q tb tb2 (backMv k tl tr).1 (backMv k tl tr).2 o) := by
  intro tl
  induction tl with
  | nil => exact fun tr => SimR.single (sim_backLoop_nil ..)
  | cons a tl ih =>
    intro tr
    by_cases ha : a = .mark
    · subst ha
      simp only [backMv, ↓reduceIte]
      exact SimR.head (sim_backLoop_mark clk cnt q tb tb2 tl tr o f k g) (ih _)
    · simp only [backMv, ha, ↓reduceIte]
      exact (SimR.single (sim_backLoop_cons clk cnt q tb tb2 tl tr o f k g a ha)).mono
        (by simp only [List.length_cons]; omega)

theorem sim_copyW_loop : ∀ (tb tb2 tr : List W),
    SimR (tb.length + 1) (simC .copyW (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .rewind (none, false, false, false) clk cnt q (copyW tb tb2 tr).1 (copyW tb tb2 tr).2.1 tl (copyW tb tb2 tr).2.2 o) := by
  intro tb
  induction tb with
  | nil => exact fun tb2 tr => SimR.single (sim_copyW_nil ..)
  | cons a tb ih =>
    intro tb2 tr
    have h := sim_copyW_cons clk cnt q tb tb2 tl tr o a
    by_cases ha : a = .mark
    · subst ha
      simp only [↓reduceIte] at h
      simp only [copyW, ↓reduceIte]
      exact SimR.head h (ih _ _)
    · simp only [ha, ↓reduceIte] at h
      simp only [copyW, ha, ↓reduceIte]
      exact (SimR.single h).mono (by simp only [List.length_cons]; omega)

theorem sim_chk_loop : ∀ (tr tl cnt : List W),
    (cnt.length < tr.count .sep → ∃ cnt' tl' tr' : List W,
      cnt'.length + tl'.length + tr'.length ≤ cnt.length + tl.length + tr.length ∧
      SimR (tr.length + 1) (simC .chk (none, false, false, false) clk cnt q tb tb2 tl tr o)
        (simC .clr (none, false, false, false) clk cnt' q tb tb2 tl' tr' o)) ∧
    (¬ cnt.length < tr.count .sep → ∃ cnt' : List W, cnt'.length ≤ cnt.length ∧
      SimR (tr.length + 1) (simC .chk (none, false, false, false) clk cnt q tb tb2 tl tr o)
        (simC .unchk (none, false, false, false) clk cnt' q tb tb2 (tr.reverse ++ tl) [] o)) := by
  intro tr
  induction tr with
  | nil =>
    intro tl cnt
    exact ⟨fun h => by simp at h, fun _ => ⟨cnt, le_refl _, SimR.single (sim_chk_nil ..)⟩⟩
  | cons a tr ih =>
    intro tl cnt
    by_cases ha : a = .sep
    · subst ha
      cases cnt with
      | nil =>
        refine ⟨fun _ => ⟨[], .sep :: tl, tr,
          by simp only [List.length_cons, List.length_nil]; omega, ?_⟩, fun h => by simp at h⟩
        exact (SimR.single (sim_chk_sep_nil clk q tb tb2 tl tr o)).mono
          (by simp only [List.length_cons]; omega)
      | cons c cnt =>
        have hs := sim_chk_sep_cons clk cnt q tb tb2 tl tr o c
        obtain ⟨ih₁, ih₂⟩ := ih (.sep :: tl) cnt
        constructor
        · intro h
          obtain ⟨cnt', tl', tr', hsz, hr⟩ := ih₁ (by simpa using h)
          exact ⟨cnt', tl', tr', by simp only [List.length_cons] at hsz ⊢; omega,
            SimR.head hs hr⟩
        · intro h
          obtain ⟨cnt', hsz, hr⟩ := ih₂ (by simpa using h)
          refine ⟨cnt', by simp only [List.length_cons]; omega, ?_⟩
          have := SimR.head hs hr
          simpa using this
    · have hs := sim_chk_cons clk cnt q tb tb2 tl tr o a ha
      have hc : (a :: tr).count .sep = tr.count .sep := by simp [ha]
      obtain ⟨ih₁, ih₂⟩ := ih (a :: tl) cnt
      constructor
      · intro h
        obtain ⟨cnt', tl', tr', hsz, hr⟩ := ih₁ (by rwa [hc] at h)
        exact ⟨cnt', tl', tr', by simp only [List.length_cons] at hsz ⊢; omega,
          SimR.head hs hr⟩
      · intro h
        obtain ⟨cnt', hsz, hr⟩ := ih₂ (by rwa [hc] at h)
        refine ⟨cnt', hsz, ?_⟩
        have := SimR.head hs hr
        simpa using this

theorem sim_clr_loop (f : Bool) : ∀ (n : ℕ) (clk cnt q tb tb2 tl tr : List W),
    clk.length + cnt.length + q.length + tb.length + tb2.length + tl.length + tr.length ≤ n →
    SimR (n + 1) (simC .clr (none, f, false, false) clk cnt q tb tb2 tl tr [])
      ⟨none, (none, false, false, false), simStk [] [] [] [] [] [] [] [f]⟩ := by
  intro n
  induction n with
  | zero =>
    intro clk cnt q tb tb2 tl tr h
    obtain rfl : clk = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : cnt = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : q = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : tb = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : tb2 = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : tl = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : tr = [] := List.length_eq_zero_iff.mp (by omega)
    exact SimR.single (sim_clr_nil [] f)
  | succ n ih =>
    intro clk cnt q tb tb2 tl tr h
    by_cases hn : clk = [] ∧ cnt = [] ∧ q = [] ∧ tb = [] ∧ tb2 = [] ∧ tl = [] ∧ tr = []
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hn
      exact (SimR.single (sim_clr_nil [] f)).mono (by omega)
    · have ht : clk.tail.length + cnt.tail.length + q.tail.length + tb.tail.length +
          tb2.tail.length + tl.tail.length + tr.tail.length ≤ n := by
        simp only [List.length_tail]
        by_contra hc
        exact hn ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega),
          List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega),
          List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega),
          List.length_eq_zero_iff.mp (by omega)⟩
      exact SimR.head (sim_clr_cons clk cnt q tb tb2 tl tr [] f hn) (ih _ _ _ _ _ _ _ ht)

/-! ### One simulated step -/

theorem simsz_backMv_le (k : Bool) (tl tr : List W) : (backMv k tl tr).1.length ≤ tl.length := by
  induction tl generalizing tr with
  | nil => simp [backMv]
  | cons a tl ih =>
    by_cases h : a = .mark
    · subst h
      simp only [backMv, ↓reduceIte, List.length_cons]
      exact le_trans (ih _) (Nat.le_succ _)
    · simp only [backMv, h, ↓reduceIte, List.length_cons]
      omega

/-- The second half of `macroStep`, as a function of the stacks after the
kind `k` of the selected entry has been read. -/
def simMS (tl tr : List W) (k : Option W) (tb tb2 q : List W) : MRes :=
  match k with
  | some .kR => .cont q (tb2.reverse ++ tb) tl tr
  | some .kL =>
    .cont q (tb2.reverse ++ tb)
      (backMv true (backMv true tl (.sep :: tr)).1 (.sep :: (backMv true tl (.sep :: tr)).2)).1
      (backMv true (backMv true tl (.sep :: tr)).1 (.sep :: (backMv true tl (.sep :: tr)).2)).2
  | some .kW =>
    .cont q
      ((copyW tb tb2 (backMv false tl (.sep :: tr)).2).2.1.reverse ++
        (copyW tb tb2 (backMv false tl (.sep :: tr)).2).1)
      (backMv false tl (.sep :: tr)).1 (copyW tb tb2 (backMv false tl (.sep :: tr)).2).2.2
  | some .kY => .halt true
  | _ => .halt false

theorem simMS_eq :
    macroStep q tb tl tr =
      simMS (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.1
        (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).1
        (copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
          (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []).1
        (copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
          (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []).2.1
        (copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
          (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []).2.2.1
        (copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
          (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []).2.2.2 := by
  rfl

/-- From the start of a simulated step to the point where the kind of the
selected entry has been read. -/
theorem sim_macro_pre (a : W) :
    SimR (3 * q.length + 3 * tr.length + 3 * tb.length + 4)
      (simC .tick (none, false, false, false) (a :: clk) cnt q tb [] tl tr o)
      (simC
        (simKLo (copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
          (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []).1)
        (simKVo (copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
          (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []).1)
        clk cnt
        (copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
          (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []).2.2.2
        (copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
          (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []).2.1
        (copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
          (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []).2.2.1
        (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.1
        (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).1 o) := by
  have h₀ := sim_tick_cons clk cnt q tb [] tl tr o a
  have h₁ := sim_rowLoop_loop clk cnt (.sep :: tl) tr o q tb []
  have h₂ := sim_readLoop_loop clk cnt [] o tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2
  have h₃ := sim_copyQ_loop clk cnt
    (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.1
    (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).1 o
    (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
    (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []
  have s₁ := simsz_rowSel q tb []
  have s₂ := (simsz_readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).1
  simp only [List.length_nil] at s₁
  exact (SimR.head h₀ (h₁.trans (h₂.trans h₃))).mono (by omega)

theorem sim_post_kL : ∀ (tl tr : List W),
    SimR (2 * tl.length + tb2.length + 5)
      (simC .backStart (none, false, true, true) clk cnt q tb tb2 tl tr o)
      (simC .tick (none, false, false, false) clk cnt q (tb2.reverse ++ tb) []
        (backMv true (backMv true tl (.sep :: tr)).1 (.sep :: (backMv true tl (.sep :: tr)).2)).1
        (backMv true (backMv true tl (.sep :: tr)).1 (.sep :: (backMv true tl (.sep :: tr)).2)).2
        o) := by
  intro tl tr
  have h₁ := sim_backStart clk cnt q tb tb2 tl tr o false true true
  have h₂ := sim_backLoop_loop clk cnt q tb tb2 o false true true tl (.sep :: tr)
  simp only [↓reduceIte] at h₂
  have h₃ := sim_backStart clk cnt q tb tb2 (backMv true tl (.sep :: tr)).1
    (backMv true tl (.sep :: tr)).2 o false true false
  have h₄ := sim_backLoop_loop clk cnt q tb tb2 o false true false
    (backMv true tl (.sep :: tr)).1 (.sep :: (backMv true tl (.sep :: tr)).2)
  simp only [↓reduceIte, Bool.false_eq_true] at h₄
  have h₅ := sim_rewind_loop clk cnt q
    (backMv true (backMv true tl (.sep :: tr)).1 (.sep :: (backMv true tl (.sep :: tr)).2)).1
    (backMv true (backMv true tl (.sep :: tr)).1 (.sep :: (backMv true tl (.sep :: tr)).2)).2
    o tb2 tb
  have s := simsz_backMv_le true tl (.sep :: tr)
  exact (SimR.head h₁ (h₂.trans (SimR.head h₃ (h₄.trans h₅)))).mono (by omega)

theorem sim_post_kW : ∀ (tl tr : List W),
    SimR (tl.length + 2 * tb.length + tb2.length + 4)
      (simC .backStart (none, false, false, false) clk cnt q tb tb2 tl tr o)
      (simC .tick (none, false, false, false) clk cnt q
        ((copyW tb tb2 (backMv false tl (.sep :: tr)).2).2.1.reverse ++
          (copyW tb tb2 (backMv false tl (.sep :: tr)).2).1) []
        (backMv false tl (.sep :: tr)).1 (copyW tb tb2 (backMv false tl (.sep :: tr)).2).2.2
        o) := by
  intro tl tr
  have h₁ := sim_backStart clk cnt q tb tb2 tl tr o false false false
  have h₂ := sim_backLoop_loop clk cnt q tb tb2 o false false false tl (.sep :: tr)
  simp only [↓reduceIte, Bool.false_eq_true] at h₂
  have h₃ := sim_copyW_loop clk cnt q (backMv false tl (.sep :: tr)).1 o tb tb2
    (backMv false tl (.sep :: tr)).2
  have h₄ := sim_rewind_loop clk cnt q (backMv false tl (.sep :: tr)).1
    (copyW tb tb2 (backMv false tl (.sep :: tr)).2).2.2 o
    (copyW tb tb2 (backMv false tl (.sep :: tr)).2).2.1
    (copyW tb tb2 (backMv false tl (.sep :: tr)).2).1
  have s := (simsz_copyW tb tb2 (backMv false tl (.sep :: tr)).2).1
  exact (SimR.head h₁ (h₂.trans (h₃.trans h₄))).mono (by omega)

/-- From the point where the kind `k` has been read to the end of the
simulated step. -/
theorem sim_macro_post (k : Option W) :
    (∀ q' tb' tl' tr', simMS tl tr k tb tb2 q = .cont q' tb' tl' tr' →
      SimR (2 * tl.length + 2 * tb.length + 2 * tb2.length + 5)
        (simC (simKLo k) (simKVo k) clk cnt q tb tb2 tl tr o)
        (simC .tick (none, false, false, false) clk cnt q' tb' [] tl' tr' o)) ∧
    (∀ b, simMS tl tr k tb tb2 q = .halt b →
      simKLo k = .clr ∧ simKVo k = (none, b, false, false)) := by
  rcases k with _ | k
  · exact ⟨fun _ _ _ _ h => by simp [simMS] at h, fun b h => by
      simp only [simMS, MRes.halt.injEq] at h; subst h; exact ⟨rfl, rfl⟩⟩
  · cases k
    case kR =>
      refine ⟨fun q' tb' tl' tr' h => ?_, fun b h => by simp [simMS] at h⟩
      simp only [simMS, MRes.cont.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact (sim_rewind_loop clk cnt q tl tr o tb2 tb).mono (by omega)
    case kL =>
      refine ⟨fun q' tb' tl' tr' h => ?_, fun b h => by simp [simMS] at h⟩
      simp only [simMS, MRes.cont.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact (sim_post_kL clk cnt q tb tb2 o tl tr).mono (by omega)
    case kW =>
      refine ⟨fun q' tb' tl' tr' h => ?_, fun b h => by simp [simMS] at h⟩
      simp only [simMS, MRes.cont.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact (sim_post_kW clk cnt q tb tb2 o tl tr).mono (by omega)
    all_goals
      exact ⟨fun _ _ _ _ h => by simp [simMS] at h, fun b h => by
        simp only [simMS, MRes.halt.injEq] at h; subst h; exact ⟨rfl, rfl⟩⟩

theorem sim_macro_cont (a : W) (q' tb' tl' tr' : List W)
    (h : macroStep q tb tl tr = .cont q' tb' tl' tr') :
    SimR (5 * (q.length + tb.length + tl.length + tr.length) + 20)
      (simC .tick (none, false, false, false) (a :: clk) cnt q tb [] tl tr o)
      (simC .tick (none, false, false, false) clk cnt q' tb' [] tl' tr' o) := by
  rw [simMS_eq] at h
  have hpre := sim_macro_pre clk cnt q tb tl tr o a
  have hpost := (sim_macro_post clk cnt _ _ _ _ _ o _).1 q' tb' tl' tr' h
  have s₁ := simsz_rowSel q tb []
  have s₂ := simsz_readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2
  have s₃ := simsz_copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
    (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []
  simp only [List.length_nil, List.length_cons] at s₁ s₂ s₃
  exact (hpre.trans hpost).mono (by omega)

theorem sim_macro_halt (a : W) (b : Bool) (h : macroStep q tb tl tr = .halt b) :
    ∃ q' tb' tb2' tl' tr' : List W,
      q'.length + tb'.length + tb2'.length + tl'.length + tr'.length ≤
        2 * (q.length + tb.length + tl.length + tr.length) + 2 ∧
      SimR (5 * (q.length + tb.length + tl.length + tr.length) + 20)
        (simC .tick (none, false, false, false) (a :: clk) cnt q tb [] tl tr o)
        (simC .clr (none, b, false, false) clk cnt q' tb' tb2' tl' tr' o) := by
  rw [simMS_eq] at h
  have hpre := sim_macro_pre clk cnt q tb tl tr o a
  obtain ⟨hl, hv⟩ := (sim_macro_post clk cnt _ _ _ _ _ o _).2 b h
  rw [hl, hv] at hpre
  have s₁ := simsz_rowSel q tb []
  have s₂ := simsz_readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2
  have s₃ := simsz_copyQ (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.1
    (readSel tr (.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2).2.2.2 []
  simp only [List.length_nil, List.length_cons] at s₁ s₂ s₃
  exact ⟨_, _, _, _, _, by omega, hpre.mono (by omega)⟩

/-! ### The run -/

theorem sim_run : ∀ (clk cnt q tb tl tr : List W) (Z : ℕ),
    q.length + tb.length + tl.length + tr.length + clk.length * (2 * tb.length + 3) ≤ Z →
    SimR (clk.length * (5 * Z + 20) + (cnt.length + clk.length + 2 * Z + 5))
      (simC .tick (none, false, false, false) clk cnt q tb [] tl tr [])
      ⟨none, (none, false, false, false), simStk [] [] [] [] [] [] [] [runSim clk q tb tl tr]⟩ := by
  intro clk
  induction clk with
  | nil =>
    intro cnt q tb tl tr Z hZ
    have h₁ := sim_tick_nil cnt q tb [] tl tr []
    have h₂ := sim_clr_loop false _ [] cnt q tb [] tl tr (le_refl _)
    simp only [List.length_nil] at hZ h₂ ⊢
    exact (SimR.head h₁ h₂).mono (by omega)
  | cons a clk ih =>
    intro cnt q tb tl tr Z hZ
    rw [List.length_cons, Nat.succ_mul clk.length (2 * tb.length + 3)] at hZ
    rw [List.length_cons, Nat.succ_mul clk.length (5 * Z + 20)]
    cases hm : macroStep q tb tl tr with
    | cont q' tb' tl' tr' =>
      simp only [runSim, hm]
      obtain ⟨e₁, e₂, e₃⟩ := macroStep_size hm
      have h₁ := sim_macro_cont clk cnt q tb tl tr [] a q' tb' tl' tr' hm
      have h₂ := ih cnt q' tb' tl' tr' Z (by rw [e₁]; omega)
      exact (h₁.trans h₂).mono (by omega)
    | halt b =>
      simp only [runSim, hm]
      obtain ⟨q', tb', tb2', tl', tr', hsz, h₁⟩ := sim_macro_halt clk cnt q tb tl tr [] a b hm
      have h₂ := sim_clr_loop b _ clk cnt q' tb' tb2' tl' tr' (le_refl _)
      exact (h₁.trans h₂).mono (by omega)

/-! ### The whole computation -/

theorem simsz_ldMarks_le (l acc : List W) : (ldMarks l acc).1.length ≤ l.length := by
  induction l generalizing acc with
  | nil => simp [ldMarks]
  | cons a l ih =>
    by_cases h : a = .mark
    · subst h
      simp only [ldMarks, ↓reduceIte, List.length_cons]
      exact le_trans (ih _) (Nat.le_succ _)
    · simp only [ldMarks, h, ↓reduceIte, List.length_cons]
      omega

theorem simsz_ldTab_le (l acc : List W) : (ldTab l acc).1.length ≤ l.length := by
  induction l generalizing acc with
  | nil => simp [ldTab]
  | cons a l ih =>
    by_cases h : a = .tend
    · simp [ldTab, h]
    · simp only [ldTab, h, ↓reduceIte, List.length_cons]
      exact le_trans (ih _) (Nat.le_succ _)

/-- The step bound of the simulator as a function of the input length. -/
def simTime (N : ℕ) : ℕ :=
  6 * (N + 1) + (N * (5 * (N + N * (2 * N + 3)) + 20) + (N + N + 2 * (N + N * (2 * N + 3)) + 5))

theorem sim_whole (l : List W) :
    SimR (simTime l.length)
      (simC .ldClk (none, false, false, false) [] [] [] [] [] [] l [])
      ⟨none, (none, false, false, false), simStk [] [] [] [] [] [] [] [simF l]⟩ := by
  have h₁ := sim_ldClk_loop [] [] [] [] [] [] l []
  have h₂ := sim_ldCnt_loop (ldMarks l []).2 [] [] [] [] [] (ldMarks l []).1 []
  have h₃ := sim_ldTab_loop (ldMarks l []).2 (ldMarks (ldMarks l []).1 []).2 [] [] [] []
    (ldMarks (ldMarks l []).1 []).1 []
  have z₁ := simsz_ldMarks_le l []
  have z₂ := simsz_ldMarks_le (ldMarks l []).1 []
  have z₃ := simsz_ldTab_le (ldMarks (ldMarks l []).1 []).1 []
  have z := ld_size l
  obtain ⟨c₁, c₂⟩ := sim_chk_loop (ldMarks l []).2 [] []
    (ldTab (ldMarks (ldMarks l []).1 []).1 []).2 []
    (ldTab (ldMarks (ldMarks l []).1 []).1 []).1 [] (ldMarks (ldMarks l []).1 []).2
  by_cases hc : (ldMarks (ldMarks l []).1 []).2.length <
      (ldTab (ldMarks (ldMarks l []).1 []).1 []).1.count .sep
  · obtain ⟨cnt', tl', tr', hsz, h₄⟩ := c₁ hc
    have h₅ := sim_clr_loop false l.length (ldMarks l []).2 cnt' [] []
      (ldTab (ldMarks (ldMarks l []).1 []).1 []).2 tl' tr'
      (by simp only [List.length_nil] at hsz ⊢; omega)
    have e : simF l = false := by simp only [simF, hc, ↓reduceIte]
    rw [e]
    exact (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))).mono (by unfold simTime; omega)
  · obtain ⟨cnt', hsz, h₄⟩ := c₂ hc
    have h₅ := sim_unchk_loop (ldMarks l []).2 cnt' [] []
      (ldTab (ldMarks (ldMarks l []).1 []).1 []).2 []
      ((ldTab (ldMarks (ldMarks l []).1 []).1 []).1.reverse ++ []) []
    have h₆ := sim_rewind_loop (ldMarks l []).2 cnt' [] []
      (ldTab (ldMarks (ldMarks l []).1 []).1 []).1 []
      (ldTab (ldMarks (ldMarks l []).1 []).1 []).2 []
    have e5 : ((ldTab (ldMarks (ldMarks l []).1 []).1 []).1.reverse ++ []).reverse ++ [] =
        (ldTab (ldMarks (ldMarks l []).1 []).1 []).1 := by simp
    rw [e5] at h₅
    rw [List.append_nil] at h₆
    simp only [List.length_append, List.length_reverse, List.length_nil] at h₅
    have hmul : (ldMarks l []).2.length *
        (2 * (ldTab (ldMarks (ldMarks l []).1 []).1 []).2.length + 3) ≤
        l.length * (2 * l.length + 3) := Nat.mul_le_mul (by omega) (by omega)
    have h₇ := sim_run (ldMarks l []).2 cnt' []
      (ldTab (ldMarks (ldMarks l []).1 []).1 []).2.reverse []
      (ldTab (ldMarks (ldMarks l []).1 []).1 []).1 (l.length + l.length * (2 * l.length + 3))
      (by simp only [List.length_nil, List.length_reverse]; omega)
    have hmul₂ : (ldMarks l []).2.length * (5 * (l.length + l.length * (2 * l.length + 3)) + 20) ≤
        l.length * (5 * (l.length + l.length * (2 * l.length + 3)) + 20) :=
      Nat.mul_le_mul (by omega) (le_refl _)
    have e : simF l = runSim (ldMarks l []).2 []
        (ldTab (ldMarks (ldMarks l []).1 []).1 []).2.reverse []
        (ldTab (ldMarks (ldMarks l []).1 []).1 []).1 := by
      simp only [simF, hc, ↓reduceIte]
    rw [e]
    exact (h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))).mono
      (by unfold simTime; omega)

theorem sim_initList (l : List W) :
    initList simTM l = simC .ldClk (none, false, false, false) [] [] [] [] [] [] l [] := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem sim_haltList (b : List Bool) :
    haltList simTM b = ⟨none, (none, false, false, false), simStk [] [] [] [] [] [] [] b⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- The time bound as a polynomial. -/
noncomputable def simPoly : Polynomial ℕ :=
  Polynomial.C 6 * (Polynomial.X + Polynomial.C 1) +
    (Polynomial.X * (Polynomial.C 5 * (Polynomial.X + Polynomial.X *
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)) + Polynomial.C 20) +
      (Polynomial.X + Polynomial.X + Polynomial.C 2 * (Polynomial.X + Polynomial.X *
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)) + Polynomial.C 5))

theorem simPoly_eval (N : ℕ) : simPoly.eval N = simTime N := by
  simp [simPoly, simTime]

theorem sim_outputs (l : List W) :
    Nonempty (TM2OutputsInTime simTM (List.map (Equiv.refl W).invFun (id l))
      (some (List.map (Equiv.refl Bool).invFun (encodeBool (simF l))))
      (simPoly.eval (id l).length)) := by
  obtain ⟨m, hm, hr⟩ := sim_whole l
  have e1 : List.map (Equiv.refl W).invFun (id l) = l := by simp
  have e2 : List.map (Equiv.refl Bool).invFun (encodeBool (simF l)) = [simF l] := by
    simp [encodeBool, pure]
  have e3 : simPoly.eval (id l).length = simTime l.length := simPoly_eval _
  have hr' : (flip bind simTM.step)^[m] (some (initList simTM l)) =
      some (haltList simTM [simF l]) := by
    rw [sim_initList]
    exact Eq.trans hr (congrArg some (sim_haltList [simF l]).symm)
  have h : Nonempty (TM2OutputsInTime simTM l (some [simF l]) (simTime l.length)) :=
    ⟨⟨⟨m, hr'⟩, hm⟩⟩
  exact e1.symm ▸ e2.symm ▸ e3.symm ▸ h

/-- The universal simulator computes `simF` in polynomial time. -/
theorem simComputable :
    Nonempty (TM2ComputableInPolyTime (id : List W → List W) encodeBool simF) :=
  ⟨{ tm := simTM
     inputAlphabet := Equiv.refl W
     outputAlphabet := Equiv.refl Bool
     time := simPoly
     outputsFun := fun l => (sim_outputs l).some }⟩

end SimMachine

#print axioms Universal.simComputable

/-! ## Part 6. The functional model simulates single-tape machines -/

section Correct

open Function

/-! ### Marks -/

theorem corMarks_succ (n : ℕ) (l : List W) : marks (n + 1) ++ l = .mark :: (marks n ++ l) := rfl

theorem corMarks_comm (n : ℕ) (l : List W) : marks n ++ .mark :: l = .mark :: (marks n ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [corMarks_succ, corMarks_succ, ih]

theorem corMarks_reverse (n : ℕ) : (marks n).reverse = marks n := List.reverse_replicate ..

theorem corMem_marks {n : ℕ} {x : W} (h : x ∈ marks n) : x = .mark := List.eq_of_mem_replicate h

/-! ### The model functions on well-formed data -/

theorem corSkipTo (d : W) (u : List W) (hu : d ∉ u) (r acc : List W) :
    skipTo d (u ++ d :: r) acc = (r, d :: (u.reverse ++ acc)) := by
  induction u generalizing acc with
  | nil => simp [skipTo]
  | cons a u ih =>
    have ha : a ≠ d := fun h => hu (h ▸ List.mem_cons_self)
    have hu' : d ∉ u := fun h => hu (List.mem_cons_of_mem _ h)
    rw [List.cons_append, skipTo]
    simp only [ha, ↓reduceIte]
    rw [ih hu']
    simp

theorem corRowSel (bs : List (List W)) (hbs : ∀ b ∈ bs, W.rsep ∉ b) :
    ∀ (q rest acc : List W), q.length = bs.length →
      rowSel q (bs.flatMap (· ++ [W.rsep]) ++ rest) acc =
        (rest, (bs.flatMap (· ++ [W.rsep])).reverse ++ acc) := by
  induction bs with
  | nil =>
    intro q rest acc hq
    cases q with
    | nil => simp [rowSel]
    | cons x q => simp at hq
  | cons b bs ih =>
    intro q rest acc hq
    cases q with
    | nil => simp at hq
    | cons x q =>
      have hb : W.rsep ∉ b := hbs b List.mem_cons_self
      have e : (b :: bs).flatMap (· ++ [W.rsep]) ++ rest =
          b ++ W.rsep :: (bs.flatMap (· ++ [W.rsep]) ++ rest) := by simp
      rw [e, rowSel, corSkipTo _ _ hb,
        ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')) q rest _ (by simpa using hq)]
      simp

theorem corReadSel (bs : List (List W)) (hbs : ∀ b ∈ bs, W.esep ∉ b) (r : List W)
    (hr : r.head? ≠ some W.mark) :
    ∀ (tl rest acc : List W),
      readSel (marks bs.length ++ r) tl (bs.flatMap (· ++ [W.esep]) ++ rest) acc =
        (r.tail, marks bs.length ++ tl, rest, (bs.flatMap (· ++ [W.esep])).reverse ++ acc) := by
  induction bs with
  | nil =>
    intro tl rest acc
    cases r with
    | nil => simp [readSel, marks]
    | cons a r =>
      have ha : a ≠ W.mark := fun h => hr (by simp [h])
      simp [readSel, marks, ha]
  | cons b bs ih =>
    intro tl rest acc
    have hb : W.esep ∉ b := hbs b List.mem_cons_self
    have e : (b :: bs).flatMap (· ++ [W.esep]) ++ rest =
        b ++ W.esep :: (bs.flatMap (· ++ [W.esep]) ++ rest) := by simp
    rw [e, List.length_cons, corMarks_succ, readSel]
    simp only [↓reduceIte]
    rw [corSkipTo _ _ hb, ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')), corMarks_comm]
    simp [corMarks_succ]

theorem corCopyQ (s : ℕ) (a : W) (ha : a ≠ .mark) (r : List W) :
    ∀ acc q : List W, copyQ (marks s ++ a :: r) acc q =
      (some a, r, a :: (marks s ++ acc), marks s ++ q) := by
  induction s with
  | zero =>
    intro acc q
    simp [copyQ, marks, ha]
  | succ s ih =>
    intro acc q
    rw [corMarks_succ, copyQ]
    simp only [↓reduceIte]
    rw [ih, corMarks_comm, corMarks_comm]
    rfl

theorem corCopyW (s : ℕ) (a : W) (ha : a ≠ .mark) (r : List W) :
    ∀ acc tr : List W, copyW (marks s ++ a :: r) acc tr =
      (r, a :: (marks s ++ acc), marks s ++ tr) := by
  induction s with
  | zero =>
    intro acc tr
    simp [copyW, marks, ha]
  | succ s ih =>
    intro acc tr
    rw [corMarks_succ, copyW]
    simp only [↓reduceIte]
    rw [ih, corMarks_comm, corMarks_comm]
    rfl

theorem corBackMv (keep : Bool) (s : ℕ) (r : List W) (hr : r.head? ≠ some W.mark) :
    ∀ tr : List W, backMv keep (marks s ++ r) tr =
      (r.tail, if keep then marks s ++ tr else tr) := by
  induction s with
  | zero =>
    intro tr
    cases r with
    | nil => cases keep <;> simp [backMv, marks]
    | cons a r =>
      have ha : a ≠ W.mark := fun h => hr (by simp [h])
      cases keep <;> simp [backMv, marks, ha]
  | succ s ih =>
    intro tr
    rw [corMarks_succ, backMv]
    simp only [↓reduceIte]
    rw [ih]
    cases keep
    · rfl
    · simp [corMarks_comm, corMarks_succ]

theorem corLdMarks (s : ℕ) (a : W) (ha : a ≠ .mark) (r : List W) :
    ∀ acc : List W, ldMarks (marks s ++ a :: r) acc = (r, marks s ++ acc) := by
  induction s with
  | zero =>
    intro acc
    simp [ldMarks, marks, ha]
  | succ s ih =>
    intro acc
    rw [corMarks_succ, ldMarks]
    simp only [↓reduceIte]
    rw [ih, corMarks_comm]
    rfl

theorem corLdTab (u : List W) (hu : W.tend ∉ u) (r : List W) :
    ∀ acc : List W, ldTab (u ++ W.tend :: r) acc = (r, u.reverse ++ acc) := by
  induction u with
  | nil =>
    intro acc
    simp [ldTab]
  | cons a u ih =>
    intro acc
    have ha : a ≠ W.tend := fun h => hu (h ▸ List.mem_cons_self)
    rw [List.cons_append, ldTab]
    simp only [ha, ↓reduceIte]
    rw [ih (fun h => hu (List.mem_cons_of_mem _ h))]
    simp

/-! ### Cells -/

theorem corCells_cons {Γ : Type} (code : Γ → ℕ) (a : Γ) (l : List Γ) :
    encCells code (a :: l) = marks (code a) ++ W.sep :: encCells code l := by
  simp [encCells, encCell]

theorem corCells_split {Γ : Type} [Inhabited Γ] (code : Γ → ℕ) (hc0 : code default = 0)
    (R : List Γ) :
    ∃ r, encCells code R = marks (code R.headI) ++ r ∧ r.head? ≠ some W.mark ∧
      r.tail = encCells code R.tail := by
  cases R with
  | nil =>
    refine ⟨[], ?_, by simp, rfl⟩
    show ([] : List W) = marks (code default) ++ []
    rw [hc0]
    rfl
  | cons a R => exact ⟨W.sep :: encCells code R, corCells_cons code a R, by simp, rfl⟩

theorem corCells_count {Γ : Type} (code : Γ → ℕ) (R : List Γ) :
    (encCells code R).count W.sep = R.length := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    rw [corCells_cons, List.count_append, List.count_cons, ih]
    simp [marks, List.count_replicate]

/-! ### Entries and the table -/

/-- An entry is a block without separators followed by `esep`. -/
def corShape (e : List W) : Prop :=
  ∃ body, e = body ++ [W.esep] ∧ ∀ x ∈ body, x ≠ W.esep ∧ x ≠ W.rsep ∧ x ≠ W.tend

theorem corEntry_shape {Γ Λ : Type} (sc : Λ → ℕ) (code : Γ → ℕ) (acc : Bool)
    (o : Option (Λ × TM0.Stmt Γ)) : corShape (entry sc code acc o) := by
  rcases o with _ | ⟨q', d | b⟩
  · refine ⟨[if acc then .kY else .kN], rfl, ?_⟩
    cases acc <;> simp
  · cases d
    · refine ⟨marks (sc q') ++ [.kL], by simp [entry], ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · rw [corMem_marks h]; simp
      · rw [List.mem_singleton.mp h]; simp
    · refine ⟨marks (sc q') ++ [.kR], by simp [entry], ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · rw [corMem_marks h]; simp
      · rw [List.mem_singleton.mp h]; simp
  · refine ⟨marks (sc q') ++ .kW :: marks (code b), by simp [entry], ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · rw [corMem_marks h]; simp
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; simp
      · rw [corMem_marks h]; simp

theorem corEntOf_shape {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ) (accept : Λ → Bool)
    (code : Γ → ℕ) (sc : Λ → ℕ) (i j : ℕ) : corShape (entOf M accept code sc i j) := by
  unfold entOf
  split
  · exact corEntry_shape ..
  · exact ⟨[.kN], rfl, by simp⟩

theorem corEntOf_eq {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ) (accept : Λ → Bool)
    (code : Γ → ℕ) (sc : Λ → ℕ) (hcode : Injective code) (hsc : Injective sc) (q : Λ) (a : Γ) :
    entOf M accept code sc (sc q) (code a) = entry sc code (accept q) (M q a) := by
  have h : ∃ q' a', sc q' = sc q ∧ code a' = code a := ⟨q, a, rfl, rfl⟩
  unfold entOf
  split
  next h' =>
    have h₁ : h'.choose = q := hsc h'.choose_spec.choose_spec.1
    have h₂ : h'.choose_spec.choose = a := hcode h'.choose_spec.choose_spec.2
    rw [h₂, h₁]
  next h' => exact absurd h h'

theorem corFlatMap_split {ι : Type} (l : List ι) (f : ι → List W) (k : ℕ) (hk : k < l.length) :
    l.flatMap f = (l.take k).flatMap f ++ (f l[k] ++ (l.drop (k + 1)).flatMap f) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [List.flatMap_append, List.drop_eq_getElem_cons hk, List.flatMap_cons]

/-- Decomposition of the table around the entry at row `k`, column `j`. -/
theorem corTable_split (ns ng : ℕ) (ent : ℕ → ℕ → List W) (hE : ∀ i j, corShape (ent i j))
    (k j : ℕ) (hk : k < ns) (hj : j < ng) :
    ∃ (B₁ B₂ : List (List W)) (Y : List W), B₁.length = k ∧ (∀ b ∈ B₁, W.rsep ∉ b) ∧
      B₂.length = j ∧ (∀ b ∈ B₂, W.esep ∉ b) ∧
      tableOf ns ng ent =
        B₁.flatMap (· ++ [W.rsep]) ++ (B₂.flatMap (· ++ [W.esep]) ++ (ent k j ++ Y)) := by
  choose body hb₁ hb₂ using hE
  have hrow : ∀ i, W.rsep ∉ (List.range ng).flatMap (ent i) := by
    intro i hmem
    obtain ⟨j', -, hj'⟩ := List.mem_flatMap.mp hmem
    rw [hb₁] at hj'
    rcases List.mem_append.mp hj' with h | h
    · exact (hb₂ i j' _ h).2.1 rfl
    · simp at h
  have hk' : k < (List.range ns).length := by simpa using hk
  have hj' : j < (List.range ng).length := by simpa using hj
  refine ⟨((List.range ns).take k).map fun i => (List.range ng).flatMap (ent i),
    ((List.range ng).take j).map (body k),
    ((List.range ng).drop (j + 1)).flatMap (ent k) ++ W.rsep ::
      ((List.range ns).drop (k + 1)).flatMap
        (fun i => (List.range ng).flatMap (ent i) ++ [W.rsep]), ?_, ?_, ?_, ?_, ?_⟩
  · simp [Nat.min_eq_left hk.le]
  · intro b hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    exact hrow i
  · simp [Nat.min_eq_left hj.le]
  · intro b hb
    obtain ⟨j', -, rfl⟩ := List.mem_map.mp hb
    exact fun h => (hb₂ k j' _ h).1 rfl
  · have e₁ : ((List.range ng).take j).flatMap (ent k) =
        (((List.range ng).take j).map (body k)).flatMap (· ++ [W.esep]) := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun x _ => hb₁ k x
    unfold tableOf
    rw [corFlatMap_split (List.range ns) _ k hk', List.getElem_range,
      corFlatMap_split (List.range ng) (ent k) j hj', List.getElem_range, e₁]
    simp [List.flatMap_map]

theorem corTable_tend (ns ng : ℕ) (ent : ℕ → ℕ → List W) (hE : ∀ i j, corShape (ent i j)) :
    W.tend ∉ tableOf ns ng ent := by
  intro hmem
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hmem
  rcases List.mem_append.mp hi with h | h
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
    obtain ⟨body, hb₁, hb₂⟩ := hE i j
    rw [hb₁] at hj
    rcases List.mem_append.mp hj with h' | h'
    · exact (hb₂ _ h').2.2 rfl
    · simp at h'
  · simp at h

/-! ### One simulated step -/

/-- Table lookup: after selecting the row of `q` and the entry of the scanned
symbol, the table stack starts with the entry of `M q R.headI`. -/
theorem corLookup {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool) (code : Γ → ℕ) (sc : Λ → ℕ)
    (hcode : Injective code) (hc0 : code default = 0) (hsc : Injective sc)
    (ns ng : ℕ) (hns : ∀ q, sc q < ns) (hng : ∀ a, code a < ng) (q : Λ) (L R : List Γ) :
    ∃ P S, tableOf ns ng (entOf M accept code sc) =
        P ++ (entry sc code (accept q) (M q R.headI) ++ S) ∧
      readSel (encCells code R) (W.sep :: encCells code L)
        (rowSel (marks (sc q)) (tableOf ns ng (entOf M accept code sc)) []).1
        (rowSel (marks (sc q)) (tableOf ns ng (entOf M accept code sc)) []).2 =
      (encCells code R.tail, marks (code R.headI) ++ W.sep :: encCells code L,
        entry sc code (accept q) (M q R.headI) ++ S, P.reverse) := by
  obtain ⟨B₁, B₂, Y, h1, h2, h3, h4, hT⟩ := corTable_split ns ng _
    (corEntOf_shape M accept code sc) (sc q) (code R.headI) (hns q) (hng _)
  rw [corEntOf_eq M accept code sc hcode hsc] at hT
  obtain ⟨r, hr1, hr2, hr3⟩ := corCells_split code hc0 R
  refine ⟨B₁.flatMap (· ++ [W.rsep]) ++ B₂.flatMap (· ++ [W.esep]), Y, by rw [hT]; simp, ?_⟩
  rw [hT, corRowSel B₁ h2 _ _ _ (by simp [marks, h1])]
  dsimp only
  rw [hr1, ← h3, corReadSel B₂ h4 r hr2, hr3]
  simp

/-- `macroStep` in terms of the results of its lookup and of `copyQ`. -/
theorem corMacro_eq {q tb tl tr tr₂ tl₂ tb₂ tb₂' tb₃ tb₃' q₃ : List W} {k : Option W}
    (h : readSel tr (W.sep :: tl) (rowSel q tb []).1 (rowSel q tb []).2 = (tr₂, tl₂, tb₂, tb₂'))
    (h3 : copyQ tb₂ tb₂' [] = (k, tb₃, tb₃', q₃)) :
    macroStep q tb tl tr =
      match k with
      | some .kR => .cont q₃ (tb₃'.reverse ++ tb₃) tl₂ tr₂
      | some .kL =>
        .cont q₃ (tb₃'.reverse ++ tb₃)
          (backMv true (backMv true tl₂ (.sep :: tr₂)).1 (.sep :: (backMv true tl₂ (.sep :: tr₂)).2)).1
          (backMv true (backMv true tl₂ (.sep :: tr₂)).1 (.sep :: (backMv true tl₂ (.sep :: tr₂)).2)).2
      | some .kW =>
        .cont q₃
          ((copyW tb₃ tb₃' (backMv false tl₂ (.sep :: tr₂)).2).2.1.reverse ++
            (copyW tb₃ tb₃' (backMv false tl₂ (.sep :: tr₂)).2).1)
          (backMv false tl₂ (.sep :: tr₂)).1
          (copyW tb₃ tb₃' (backMv false tl₂ (.sep :: tr₂)).2).2.2
      | some .kY => .halt true
      | _ => .halt false := by
  cases k with
  | none => simp only [macroStep, h, h3]
  | some a => cases a <;> simp only [macroStep, h, h3]

theorem corMacro_halt {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool) (code : Γ → ℕ) (sc : Λ → ℕ)
    (hcode : Injective code) (hc0 : code default = 0) (hsc : Injective sc)
    (ns ng : ℕ) (hns : ∀ q, sc q < ns) (hng : ∀ a, code a < ng) (q : Λ) (L R : List Γ)
    (hm : M q R.headI = none) :
    macroStep (marks (sc q)) (tableOf ns ng (entOf M accept code sc)) (encCells code L)
      (encCells code R) = .halt (accept q) := by
  obtain ⟨P, S, -, hread⟩ := corLookup M accept code sc hcode hc0 hsc ns ng hns hng q L R
  rw [hm] at hread
  cases ha : accept q
  · rw [ha] at hread
    have h3 : copyQ (entry sc code false (none : Option (Λ × TM0.Stmt Γ)) ++ S) P.reverse [] =
        (some .kN, .esep :: S, .kN :: P.reverse, []) := by simp [entry, copyQ]
    rw [corMacro_eq hread h3]
  · rw [ha] at hread
    have h3 : copyQ (entry sc code true (none : Option (Λ × TM0.Stmt Γ)) ++ S) P.reverse [] =
        (some .kY, .esep :: S, .kY :: P.reverse, []) := by simp [entry, copyQ]
    rw [corMacro_eq hread h3]

theorem corMacro_right {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool) (code : Γ → ℕ) (sc : Λ → ℕ)
    (hcode : Injective code) (hc0 : code default = 0) (hsc : Injective sc)
    (ns ng : ℕ) (hns : ∀ q, sc q < ns) (hng : ∀ a, code a < ng) (q q' : Λ) (L R : List Γ)
    (hm : M q R.headI = some (q', .move .right)) :
    macroStep (marks (sc q)) (tableOf ns ng (entOf M accept code sc)) (encCells code L)
      (encCells code R) =
      .cont (marks (sc q')) (tableOf ns ng (entOf M accept code sc))
        (encCells code (R.headI :: L)) (encCells code R.tail) := by
  obtain ⟨P, S, hT, hread⟩ := corLookup M accept code sc hcode hc0 hsc ns ng hns hng q L R
  have e : entry sc code (accept q) (some (q', TM0.Stmt.move Dir.right)) ++ S =
      marks (sc q') ++ W.kR :: (W.esep :: S) := by simp [entry]
  rw [hm, e] at hread hT
  have h3 := corCopyQ (sc q') .kR (by simp) (W.esep :: S) P.reverse []
  rw [corMacro_eq hread h3]
  simp [hT, corCells_cons, marks]

theorem corMacro_write {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool) (code : Γ → ℕ) (sc : Λ → ℕ)
    (hcode : Injective code) (hc0 : code default = 0) (hsc : Injective sc)
    (ns ng : ℕ) (hns : ∀ q, sc q < ns) (hng : ∀ a, code a < ng) (q q' : Λ) (b : Γ)
    (L R : List Γ) (hm : M q R.headI = some (q', .write b)) :
    macroStep (marks (sc q)) (tableOf ns ng (entOf M accept code sc)) (encCells code L)
      (encCells code R) =
      .cont (marks (sc q')) (tableOf ns ng (entOf M accept code sc))
        (encCells code L) (encCells code (b :: R.tail)) := by
  obtain ⟨P, S, hT, hread⟩ := corLookup M accept code sc hcode hc0 hsc ns ng hns hng q L R
  have e : entry sc code (accept q) (some (q', TM0.Stmt.write b)) ++ S =
      marks (sc q') ++ W.kW :: (marks (code b) ++ W.esep :: S) := by simp [entry]
  rw [hm, e] at hread hT
  have h3 := corCopyQ (sc q') .kW (by simp) (marks (code b) ++ W.esep :: S) P.reverse []
  have hb : backMv false (marks (code R.headI) ++ W.sep :: encCells code L)
      (W.sep :: encCells code R.tail) = (encCells code L, W.sep :: encCells code R.tail) := by
    rw [corBackMv false _ _ (by simp)]
    rfl
  have hw := corCopyW (code b) .esep (by simp) S (W.kW :: (marks (sc q') ++ P.reverse))
    (W.sep :: encCells code R.tail)
  rw [corMacro_eq hread h3]
  simp only [hb, hw]
  simp [hT, corCells_cons, marks]

theorem corMacro_left {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool) (code : Γ → ℕ) (sc : Λ → ℕ)
    (hcode : Injective code) (hc0 : code default = 0) (hsc : Injective sc)
    (ns ng : ℕ) (hns : ∀ q, sc q < ns) (hng : ∀ a, code a < ng) (q q' : Λ) (L R : List Γ)
    (hm : M q R.headI = some (q', .move .left)) :
    macroStep (marks (sc q)) (tableOf ns ng (entOf M accept code sc)) (encCells code L)
      (encCells code R) =
      .cont (marks (sc q')) (tableOf ns ng (entOf M accept code sc))
        (encCells code L.tail) (encCells code (L.headI :: R.headI :: R.tail)) := by
  obtain ⟨P, S, hT, hread⟩ := corLookup M accept code sc hcode hc0 hsc ns ng hns hng q L R
  have e : entry sc code (accept q) (some (q', TM0.Stmt.move Dir.left)) ++ S =
      marks (sc q') ++ W.kL :: (W.esep :: S) := by simp [entry]
  rw [hm, e] at hread hT
  have h3 := corCopyQ (sc q') .kL (by simp) (W.esep :: S) P.reverse []
  have hb1 : backMv true (marks (code R.headI) ++ W.sep :: encCells code L)
      (W.sep :: encCells code R.tail) =
      (encCells code L, marks (code R.headI) ++ W.sep :: encCells code R.tail) := by
    rw [corBackMv true _ _ (by simp)]
    rfl
  obtain ⟨r, hr1, hr2, hr3⟩ := corCells_split code hc0 L
  have hb2 : backMv true (encCells code L)
      (W.sep :: (marks (code R.headI) ++ W.sep :: encCells code R.tail)) =
      (encCells code L.tail,
        marks (code L.headI) ++ W.sep :: (marks (code R.headI) ++ W.sep :: encCells code R.tail)) := by
    rw [hr1, corBackMv true _ _ hr2, hr3]
    rfl
  rw [corMacro_eq hread h3]
  simp only [hb1, hb2]
  simp [hT, corCells_cons, marks]

/-! ### The clock -/

theorem corMk₂_headI_tail {Γ : Type} [Inhabited Γ] (L R : List Γ) (x : Γ) :
    Tape.mk₂ L (x :: R.headI :: R.tail) = Tape.mk₂ L (x :: R) := by
  have h : ListBlank.mk (R.headI :: R.tail) = ListBlank.mk R := by
    have := ListBlank.cons_head_tail (ListBlank.mk R)
    rwa [ListBlank.head_mk, ListBlank.tail_mk, ListBlank.cons_mk] at this
  unfold Tape.mk₂
  rw [← ListBlank.cons_mk x, ← ListBlank.cons_mk x, h]

theorem corRun_halt {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool) (c₀ : TM0.Cfg Γ Λ) (hstep : TM0.step M c₀ = none) (N : ℕ) :
    (∃ n < N + 1, ∃ c : TM0.Cfg Γ Λ, (flip bind (TM0.step M))^[n] (some c₀) = some c ∧
      TM0.step M c = none ∧ accept c.q = true) ↔ accept c₀.q = true := by
  constructor
  · rintro ⟨n, -, c, hit, -, ha⟩
    cases n with
    | zero =>
      cases hit
      exact ha
    | succ n =>
      rw [iterate_succ_apply] at hit
      have : flip bind (TM0.step M) (some c₀) = none := hstep
      rw [this, Composition.iterate_none] at hit
      cases hit
  · intro h
    exact ⟨0, by omega, c₀, rfl, hstep, h⟩

theorem corRun_step {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool) (c₀ c₁ : TM0.Cfg Γ Λ) (hstep : TM0.step M c₀ = some c₁) (N : ℕ) :
    (∃ n < N + 1, ∃ c : TM0.Cfg Γ Λ, (flip bind (TM0.step M))^[n] (some c₀) = some c ∧
      TM0.step M c = none ∧ accept c.q = true) ↔
    (∃ n < N, ∃ c : TM0.Cfg Γ Λ, (flip bind (TM0.step M))^[n] (some c₁) = some c ∧
      TM0.step M c = none ∧ accept c.q = true) := by
  have h₁ : flip bind (TM0.step M) (some c₀) = some c₁ := hstep
  constructor
  · rintro ⟨n, hn, c, hit, hs, ha⟩
    cases n with
    | zero =>
      cases hit
      rw [hstep] at hs
      cases hs
    | succ n =>
      rw [iterate_succ_apply, h₁] at hit
      exact ⟨n, by omega, c, hit, hs, ha⟩
  · rintro ⟨n, hn, c, hit, hs, ha⟩
    refine ⟨n + 1, by omega, c, ?_, hs, ha⟩
    rw [iterate_succ_apply, h₁]
    exact hit

/-- The clocked run of the model decides accepting halting within the clock. -/
theorem corRunSim {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool) (code : Γ → ℕ) (sc : Λ → ℕ)
    (hcode : Injective code) (hc0 : code default = 0) (hsc : Injective sc)
    (ns ng : ℕ) (hns : ∀ q, sc q < ns) (hng : ∀ a, code a < ng) (clk : List W) :
    ∀ (q : Λ) (L R : List Γ),
      runSim clk (marks (sc q)) (tableOf ns ng (entOf M accept code sc)) (encCells code L)
        (encCells code R) = true ↔
      ∃ n < clk.length, ∃ c : TM0.Cfg Γ Λ,
        (flip bind (TM0.step M))^[n] (some ⟨q, Tape.mk₂ L R⟩) = some c ∧
        TM0.step M c = none ∧ accept c.q = true := by
  induction clk with
  | nil =>
    intro q L R
    simp [runSim]
  | cons x clk ih =>
    intro q L R
    rw [runSim, List.length_cons]
    rcases hm : M q R.headI with _ | ⟨q', d | b⟩
    · have hstep : TM0.step M ⟨q, Tape.mk₂ L R⟩ = none := by
        simp [TM0.step, SingleTapeToStack.mk₂_head, hm]
      rw [corMacro_halt M accept code sc hcode hc0 hsc ns ng hns hng q L R hm,
        corRun_halt M accept _ hstep]
    · cases d
      · have hstep : TM0.step M ⟨q, Tape.mk₂ L R⟩ =
            some ⟨q', Tape.mk₂ L.tail (L.headI :: R)⟩ := by
          simp [TM0.step, SingleTapeToStack.mk₂_head, hm, SingleTapeToStack.mk₂_move_left]
        rw [corMacro_left M accept code sc hcode hc0 hsc ns ng hns hng q q' L R hm,
          corRun_step M accept _ _ hstep, ← corMk₂_headI_tail]
        exact ih q' _ _
      · have hstep : TM0.step M ⟨q, Tape.mk₂ L R⟩ =
            some ⟨q', Tape.mk₂ (R.headI :: L) R.tail⟩ := by
          simp [TM0.step, SingleTapeToStack.mk₂_head, hm, SingleTapeToStack.mk₂_move_right]
        rw [corMacro_right M accept code sc hcode hc0 hsc ns ng hns hng q q' L R hm,
          corRun_step M accept _ _ hstep]
        exact ih q' _ _
    · have hstep : TM0.step M ⟨q, Tape.mk₂ L R⟩ =
          some ⟨q', Tape.mk₂ L (b :: R.tail)⟩ := by
        simp [TM0.step, SingleTapeToStack.mk₂_head, hm, SingleTapeToStack.mk₂_write]
      rw [corMacro_write M accept code sc hcode hc0 hsc ns ng hns hng q q' b L R hm,
        corRun_step M accept _ _ hstep]
      exact ih q' _ _

/-! ### The whole model -/

theorem corSimF_eq {l l₁ c l₂ m tr tb' : List W} (h1 : ldMarks l [] = (l₁, c))
    (h2 : ldMarks l₁ [] = (l₂, m)) (h3 : ldTab l₂ [] = (tr, tb')) :
    simF l = if m.length < tr.count W.sep then false else runSim c [] tb'.reverse [] tr := by
  unfold simF
  simp only [h1, h2, h3]

end Correct

/-- On the encoding of a single-tape machine `M` with clock `t`, cell budget
`m` and tape `R`, the model accepts exactly when the tape has at most `m`
cells and `M` halts in an accepting state after fewer than `t` steps. -/
theorem simF_correct {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool) (code : Γ → ℕ) (sc : Λ → ℕ)
    (hcode : Function.Injective code) (hc0 : code default = 0)
    (hsc : Function.Injective sc) (hs0 : sc default = 0)
    (ns ng : ℕ) (hns : ∀ q, sc q < ns) (hng : ∀ a, code a < ng) (t m : ℕ) (R : List Γ) :
    simF (header t m (tableOf ns ng (entOf M accept code sc)) ++ encCells code R) = true ↔
      R.length ≤ m ∧ ∃ n < t, ∃ c : TM0.Cfg Γ Λ,
        (flip bind (TM0.step M))^[n] (some (TM0.init R)) = some c ∧
        TM0.step M c = none ∧ accept c.q = true := by
  have e : header t m (tableOf ns ng (entOf M accept code sc)) ++ encCells code R =
      marks t ++ W.sep :: (marks m ++ W.sep ::
        (tableOf ns ng (entOf M accept code sc) ++ W.tend :: encCells code R)) := by
    simp [header]
  have h1 := corLdMarks t .sep (by simp) (marks m ++ W.sep ::
    (tableOf ns ng (entOf M accept code sc) ++ W.tend :: encCells code R)) []
  have h2 := corLdMarks m .sep (by simp)
    (tableOf ns ng (entOf M accept code sc) ++ W.tend :: encCells code R) []
  have h3 := corLdTab _ (corTable_tend ns ng _ (corEntOf_shape M accept code sc))
    (encCells code R) []
  rw [e, corSimF_eq h1 h2 h3, corCells_count]
  have hrun := corRunSim M accept code sc hcode hc0 hsc ns ng hns hng (marks t) default [] R
  rw [hs0] at hrun
  have hlen : (marks t).length = t := List.length_replicate ..
  have hlen' : (marks m ++ ([] : List W)).length = m := by simp [marks]
  rw [hlen] at hrun
  rw [hlen']
  have hrev : ((tableOf ns ng (entOf M accept code sc)).reverse ++ []).reverse =
      tableOf ns ng (entOf M accept code sc) := by simp
  rw [hrev]
  by_cases hlt : m < R.length
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro h
      cases h
    · rintro ⟨h, -⟩
      omega
  · simp only [hlt, ↓reduceIte]
    rw [List.append_nil]
    constructor
    · intro h
      exact ⟨by omega, hrun.mp h⟩
    · rintro ⟨-, h⟩
      exact hrun.mpr h

#print axioms Universal.simF_correct

/-! ## Part 7. The universal language is NP-complete -/

section Final

/-! ### The universal language -/

/-- Position of a letter in the working alphabet. -/
def wIdx : W → ℕ
  | .mark => 0 | .sep => 1 | .esep => 2 | .rsep => 3 | .kL => 4
  | .kR => 5 | .kW => 6 | .kY => 7 | .kN => 8 | .tend => 9

/-- The next letter (the last letter is its own successor). -/
def wNext : W → W
  | .mark => .sep | .sep => .esep | .esep => .rsep | .rsep => .kL | .kL => .kR
  | .kR => .kW | .kW => .kY | .kY => .kN | .kN => .tend | .tend => .tend

/-- The bit code of a letter: `wIdx a` times `true`, then `false`. -/
def codeW (a : W) : List Bool := List.replicate (wIdx a) true ++ [false]

/-- The bit code of a `W`-string. -/
def encW (l : List W) : List Bool := l.flatMap codeW

/-- The tape cell of a certificate bit: one mark for `false`, two for `true`. -/
def certCell (b : Bool) : List W := encCell (cond b 2 1)

/-- The decoder: instance bits are decoded letter by letter; every
certificate bit becomes a tape cell. The state is the letter being counted. -/
def preδ (s : W) : Bool ⊕ Bool → W × List W
  | .inl true => (wNext s, [])
  | .inl false => (.mark, [s])
  | .inr b => (.mark, certCell b)

/-- The decoder emits nothing at the end of the input. -/
def preFin (_ : W) : List W := []

/-- The verifier of the universal language: decode, then simulate. -/
def verifyU (wc : List Bool × List Bool) : Bool :=
  simF (trRun preδ preFin .mark (encodePair wc))

/-- The universal language: `w` is accepted together with some certificate
no longer than `w`. -/
def U : Language Bool := {w | ∃ c : List Bool, c.length ≤ w.length ∧ verifyU (w, c) = true}

/-- The universal language is in NP. -/
theorem inNP_U : InNP U := by
  obtain ⟨hs⟩ := simComputable
  exact ⟨verifyU, Polynomial.X,
    ⟨compComputableInPolyTime (transducerComputable encodePair preδ preFin W.mark) hs⟩,
    fun w => by rw [Polynomial.eval_X]; rfl⟩

/-! ### Decoding an encoded string -/

theorem wNext_iterate (a : W) : wNext^[wIdx a] .mark = a := by
  cases a <;> rfl

theorem pre_trues (k : ℕ) (s : W) (r : List (Bool ⊕ Bool)) :
    trRun preδ preFin s ((List.replicate k true).map Sum.inl ++ r) =
      trRun preδ preFin (wNext^[k] s) r := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.cons_append, Function.iterate_succ_apply]
    exact ih (wNext s)

theorem pre_letter (a : W) (r : List (Bool ⊕ Bool)) :
    trRun preδ preFin .mark ((codeW a).map Sum.inl ++ r) =
      a :: trRun preδ preFin .mark r := by
  unfold codeW
  rw [List.map_append, List.append_assoc, pre_trues, wNext_iterate]
  rfl

theorem pre_cert (c : List Bool) :
    trRun preδ preFin .mark (c.map Sum.inr) = c.flatMap certCell := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    rw [List.map_cons, List.flatMap_cons, ← ih]
    rfl

theorem pre_enc (l : List W) (c : List Bool) :
    trRun preδ preFin .mark ((encW l).map Sum.inl ++ c.map Sum.inr) =
      l ++ c.flatMap certCell := by
  induction l with
  | nil => exact pre_cert c
  | cons a l ih =>
    unfold encW at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.append_assoc, pre_letter, ih]
    rfl

theorem length_le_encW (l : List W) : l.length ≤ (encW l).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    unfold encW at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (codeW a).length := by simp [codeW]
    omega

/-! ### Numbering states and symbols -/

theorem exists_code3 {α : Type} [Fintype α] (a₀ a₁ a₂ : α) (h₀₁ : a₀ ≠ a₁) (h₀₂ : a₀ ≠ a₂)
    (h₁₂ : a₁ ≠ a₂) :
    ∃ f : α → ℕ, Function.Injective f ∧ f a₀ = 0 ∧ f a₁ = 1 ∧ f a₂ = 2 ∧ ∃ N, ∀ a, f a < N := by
  classical
  refine ⟨fun a => if a = a₀ then 0 else if a = a₁ then 1 else if a = a₂ then 2
    else 3 + (Fintype.equivFin α a).val, ?_, ?_, ?_, ?_, 3 + Fintype.card α, ?_⟩
  · intro x y h
    simp only at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;>
      first
        | omega
        | (subst_vars; rfl)
        | exact (Fintype.equivFin α).injective (Fin.ext (by omega))
  · simp
  · simp [h₀₁.symm]
  · simp [h₀₂.symm, h₁₂.symm]
  · intro a
    have := (Fintype.equivFin α a).isLt
    simp only
    split_ifs <;> omega

theorem exists_code1 {α : Type} [Fintype α] (a₀ : α) :
    ∃ f : α → ℕ, Function.Injective f ∧ f a₀ = 0 ∧ ∃ N, ∀ a, f a < N := by
  classical
  refine ⟨fun a => if a = a₀ then 0 else 1 + (Fintype.equivFin α a).val, ?_, ?_,
    1 + Fintype.card α, ?_⟩
  · intro x y h
    simp only at h
    split_ifs at h with h1 h2 h3 <;>
      first
        | omega
        | (subst_vars; rfl)
        | exact (Fintype.equivFin α).injective (Fin.ext (by omega))
  · simp
  · intro a
    have := (Fintype.equivFin α a).isLt
    simp only
    split_ifs <;> omega

/-! ### The reduction -/

/-- The bits still to be emitted before the tape cells: the separator closing
the clock (in phase `none`), then the separator closing the budget, the table
and its end marker (in phases `none` and `some false`). -/
def redPend (tbl : List W) : Option Bool → List Bool
  | none => codeW .sep ++ (codeW .sep ++ encW tbl ++ codeW .tend)
  | some false => codeW .sep ++ encW tbl ++ codeW .tend
  | some true => []

/-- The final transducer of the reduction. Input letters: `none` is a clock
mark, `some none` a budget mark, `some (some b)` an instance bit, written as a
tape cell with `c₀` or `c₁` marks. -/
def redδ (tbl : List W) (c₀ c₁ : ℕ) (s : Option Bool) :
    Option (Option Bool) → Option Bool × List Bool
  | none => (s, codeW .mark)
  | some none => (some false, (match s with
      | none => codeW .sep
      | _ => []) ++ codeW .mark)
  | some (some b) => (some true, redPend tbl s ++ encW (encCell (cond b c₁ c₀)))

/-- The cells of an instance. -/
def redCells (c₀ c₁ : ℕ) (x : List Bool) : List W := x.flatMap fun b => encCell (cond b c₁ c₀)

theorem encW_append (l₁ l₂ : List W) : encW (l₁ ++ l₂) = encW l₁ ++ encW l₂ :=
  List.flatMap_append

theorem red_cells (tbl : List W) (c₀ c₁ : ℕ) (x : List Bool) :
    trRun (redδ tbl c₀ c₁) (redPend tbl) (some true) (x.map fun b => some (some b)) =
      encW (redCells c₀ c₁ x) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    unfold redCells at ih ⊢
    rw [List.map_cons, List.flatMap_cons, encW_append, ← ih]
    rfl

theorem red_pend (tbl : List W) (c₀ c₁ : ℕ) (s : Option Bool) (x : List Bool) :
    trRun (redδ tbl c₀ c₁) (redPend tbl) s (x.map fun b => some (some b)) =
      redPend tbl s ++ encW (redCells c₀ c₁ x) := by
  cases x with
  | nil => simp [trRun, redCells, encW]
  | cons b x =>
    have h := red_cells tbl c₀ c₁ x
    unfold redCells at h ⊢
    rw [List.map_cons, List.flatMap_cons, encW_append, ← h, ← List.append_assoc]
    rfl

theorem red_budget (tbl : List W) (c₀ c₁ : ℕ) (m : ℕ) (r : List (Option (Option Bool))) :
    trRun (redδ tbl c₀ c₁) (redPend tbl) (some false) (List.replicate m (some none) ++ r) =
      encW (marks m) ++ trRun (redδ tbl c₀ c₁) (redPend tbl) (some false) r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, marks, List.replicate_succ, ← marks]
    show codeW .mark ++ trRun _ _ (some false) _ = encW (W.mark :: marks m) ++ _
    rw [ih]
    simp [encW]

theorem red_clock (tbl : List W) (c₀ c₁ : ℕ) (t : ℕ) (r : List (Option (Option Bool))) :
    trRun (redδ tbl c₀ c₁) (redPend tbl) none (List.replicate t none ++ r) =
      encW (marks t) ++ trRun (redδ tbl c₀ c₁) (redPend tbl) none r := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, marks, List.replicate_succ, ← marks]
    show codeW .mark ++ trRun _ _ none _ = encW (W.mark :: marks t) ++ _
    rw [ih]
    simp [encW]

theorem red_mid (tbl : List W) (c₀ c₁ : ℕ) (m : ℕ) (x : List Bool) :
    trRun (redδ tbl c₀ c₁) (redPend tbl) none
        (List.replicate m (some none) ++ x.map fun b => some (some b)) =
      codeW .sep ++ (encW (marks m) ++ (codeW .sep ++ encW tbl ++ codeW .tend ++
        encW (redCells c₀ c₁ x))) := by
  cases m with
  | zero =>
    rw [List.replicate_zero, List.nil_append, red_pend]
    simp [redPend, marks, encW]
  | succ m =>
    rw [List.replicate_succ, List.cons_append]
    show (codeW .sep ++ codeW .mark) ++ trRun _ _ (some false) _ = _
    rw [red_budget, red_pend]
    simp [redPend, marks, encW, List.replicate_succ]

/-- On a padded instance the final transducer writes the code of the header
followed by the cells of the instance. -/
theorem red_eq (tbl : List W) (c₀ c₁ : ℕ) (t m : ℕ) (x : List Bool) :
    trRun (redδ tbl c₀ c₁) (redPend tbl) none
        (List.replicate t none ++ (List.replicate m none ++ x.map some).map some) =
      encW (header t m tbl ++ redCells c₀ c₁ x) := by
  rw [List.map_append, List.map_replicate, List.map_map, red_clock]
  have h := red_mid tbl c₀ c₁ m x
  have e : (some ∘ some : Bool → Option (Option Bool)) = fun b => some (some b) := rfl
  rw [e, h]
  simp [header, encW, List.flatMap_append]

/-- The reduction: pad with a budget of `p(|x|)` marks, pad with a clock of
`q(p(|x|) + |x|)` marks, then write everything in bits. -/
def redFun (tbl : List W) (c₀ c₁ : ℕ) (p q : Polynomial ℕ) (x : List Bool) : List Bool :=
  trRun (redδ tbl c₀ c₁) (redPend tbl) none
    ((fun y : List (Option Bool) => List.replicate (q.eval y.length) none ++ y.map some)
      ((fun x : List Bool => List.replicate (p.eval x.length) none ++ x.map some) x))

theorem redFun_eq (tbl : List W) (c₀ c₁ : ℕ) (p q : Polynomial ℕ) (x : List Bool) :
    redFun tbl c₀ c₁ p q x =
      encW (header (q.eval (p.eval x.length + x.length)) (p.eval x.length) tbl ++
        redCells c₀ c₁ x) := by
  unfold redFun
  simp only [List.length_append, List.length_replicate, List.length_map]
  exact red_eq tbl c₀ c₁ _ _ x

theorem redFun_length (tbl : List W) (c₀ c₁ : ℕ) (p q : Polynomial ℕ) (x : List Bool) :
    p.eval x.length ≤ (redFun tbl c₀ c₁ p q x).length := by
  rw [redFun_eq]
  refine le_trans ?_ (length_le_encW _)
  simp only [header, marks, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- The reduction is computable in polynomial time. -/
theorem redFun_computable (tbl : List W) (c₀ c₁ : ℕ) (p q : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (redFun tbl c₀ c₁ p q)) := by
  obtain ⟨h₁⟩ := padPoly Bool p
  obtain ⟨h₂⟩ := padPoly (Option Bool) q
  exact ⟨compComputableInPolyTime (compComputableInPolyTime h₁ h₂)
    (transducerComputable (id : List (Option (Option Bool)) → List (Option (Option Bool)))
      (redδ tbl c₀ c₁) (redPend tbl) none)⟩

/-- What the universal verifier does on the image of the reduction. -/
theorem verifyU_red {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (embed : Bool ⊕ Bool → Γ) (accept : Λ → Bool) (code : Γ → ℕ) (sc : Λ → ℕ)
    (hcode : Function.Injective code) (hc0 : code default = 0)
    (hc1 : code (embed (.inr false)) = 1) (hc2 : code (embed (.inr true)) = 2)
    (hsc : Function.Injective sc) (hs0 : sc default = 0)
    (ns ng : ℕ) (hns : ∀ q, sc q < ns) (hng : ∀ a, code a < ng)
    (p q : Polynomial ℕ) (x c : List Bool) :
    verifyU (redFun (tableOf ns ng (entOf M accept code sc)) (code (embed (.inl false)))
        (code (embed (.inl true))) p q x, c) = true ↔
      x.length + c.length ≤ p.eval x.length ∧
        ∃ n < q.eval (p.eval x.length + x.length), ∃ cfg : TM0.Cfg Γ Λ,
          (flip bind (TM0.step M))^[n] (some (TM0.init ((encodePair (x, c)).map embed))) =
            some cfg ∧ TM0.step M cfg = none ∧ accept cfg.q = true := by
  have e : trRun preδ preFin .mark (encodePair (redFun (tableOf ns ng (entOf M accept code sc))
      (code (embed (.inl false))) (code (embed (.inl true))) p q x, c)) =
      header (q.eval (p.eval x.length + x.length)) (p.eval x.length)
        (tableOf ns ng (entOf M accept code sc)) ++
        encCells code ((encodePair (x, c)).map embed) := by
    rw [redFun_eq]
    unfold encodePair
    simp only
    rw [pre_enc, List.append_assoc]
    congr 1
    unfold encCells redCells certCell
    rw [List.map_append, List.flatMap_append, List.map_map, List.map_map, List.flatMap_map,
      List.flatMap_map]
    congr 1
    · apply List.flatMap_congr
      intro b _
      cases b <;> rfl
    · apply List.flatMap_congr
      intro b _
      cases b <;> simp [hc1, hc2]
  unfold verifyU
  rw [e, simF_correct M accept code sc hcode hc0 hsc hs0 ns ng hns hng]
  simp [encodePair]

/-- The universal language is NP-hard. -/
theorem npHard_U : NPHard U := by
  intro A hA
  obtain ⟨verify, p, hV, hA⟩ := (inNP_iff_singleTapeInNP A).mp hA
  obtain ⟨Γ, Λ, _, _, _, _, M, embed, accept, q, hinj, hne, hrun⟩ := hV
  obtain ⟨code, hcode, hc0, hc1, hc2, ng, hng⟩ :=
    exists_code3 (default : Γ) (embed (.inr false)) (embed (.inr true)) (hne _).symm (hne _).symm
      (fun h => by cases hinj h)
  obtain ⟨sc, hsc, hs0, ns, hns⟩ := exists_code1 (default : Λ)
  have key := verifyU_red M embed accept code sc hcode hc0 hc1 hc2 hsc hs0 ns ng hns hng
    (p + Polynomial.X) (q + 1)
  refine ⟨redFun (tableOf ns ng (entOf M accept code sc)) (code (embed (.inl false)))
    (code (embed (.inl true))) (p + Polynomial.X) (q + 1), redFun_computable _ _ _ _ _,
    fun x => ?_⟩
  have hlen : ∀ c : List Bool, (encodePair (x, c)).length = x.length + c.length := by
    intro c
    simp [encodePair]
  rw [hA x]
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨n, hn, cfg, hit, hhalt, hacc⟩ := hrun (x, c)
    refine ⟨c, ?_, (key x c).mpr ⟨?_, n, ?_, cfg, hit, hhalt, hacc.trans hv⟩⟩
    · refine le_trans (le_trans hc ?_) (redFun_length _ _ _ _ _ x)
      simp
    · simp only [Polynomial.eval_add, Polynomial.eval_X]
      omega
    · rw [hlen] at hn
      have hm : x.length + c.length ≤ (p + Polynomial.X).eval x.length + x.length := by
        simp only [Polynomial.eval_add, Polynomial.eval_X]
        omega
      have := PSubsetNP.eval_mono q hm
      simp only [Polynomial.eval_add, Polynomial.eval_one] at this ⊢
      omega
  · rintro ⟨c, -, hv⟩
    obtain ⟨hl, n, -, cfg, hit, hhalt, hacc⟩ := (key x c).mp hv
    obtain ⟨n', -, cfg', hit', hhalt', hacc'⟩ := hrun (x, c)
    obtain ⟨-, rfl⟩ := halting_unique (TM0.step M) _ cfg cfg' hhalt hhalt' n n' hit hit'
    refine ⟨c, ?_, hacc'.symm.trans hacc⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X] at hl
    omega

/-- An NP-complete language exists: the universal language. -/
theorem npComplete_U : NPComplete U := ⟨inNP_U, npHard_U⟩

end Final

end Universal
/-- There is an NP-complete language. -/
theorem exists_npComplete : ∃ B : Language Bool, NPComplete B :=
  ⟨Universal.U, Universal.npComplete_U⟩

/-- There is an NP-complete language `B`, and "P = NP" holds exactly when `B`
is in P. Neither side is proved. -/
theorem exists_npComplete_pEqNP_iff : ∃ B : Language Bool, NPComplete B ∧ (PEqNP ↔ InP B) :=
  ⟨Universal.U, Universal.npComplete_U, pEqNP_iff_npComplete_inP Universal.npComplete_U⟩

/-- For the explicit universal language `U`, "P = NP" holds exactly when `U`
is in P. Unlike a bare existential, this names the language. Neither side is
proved. -/
theorem Universal.pEqNP_iff_inP_U : PEqNP ↔ InP Universal.U :=
  pEqNP_iff_npComplete_inP Universal.npComplete_U

#print axioms Universal.pEqNP_iff_inP_U
#print axioms Universal.npComplete_U
#print axioms Universal.redFun_computable
#print axioms Universal.verifyU_red
#print axioms Universal.inNP_U
#print axioms Universal.npHard_U
#print axioms exists_npComplete
#print axioms exists_npComplete_pEqNP_iff

end PvsNpCertificates
