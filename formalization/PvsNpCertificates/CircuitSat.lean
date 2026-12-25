module

public import PvsNpCertificates.Universal
public import PvsNpCertificates.PPoly
public import PvsNpCertificates.CircuitsComplete
import Mathlib.Tactic

/-!
The Cook–Levin theorem for circuit satisfiability, for the classes of
`Statement.lean`:

    theorem circuitSat_npComplete : NPComplete CircuitSat
    theorem pEqNP_iff_inP_circuitSat : PEqNP ↔ InP CircuitSat

Both are proved unconditionally in this file. This is classical material
(Cook 1971, Levin 1973). Nothing here bears on whether P = NP.

## The language

`CircuitSat` is the set of bitstrings `w` such that `CSat.evalCode w y = true`
for some bitstring `y`. The evaluator `evalCode` is a total function on
bitstrings, so the language is defined without a well-formedness predicate.

Code format. A code is a sequence of gates. Each gate is a three-bit opcode
followed by two back-references. The opcodes (see `CSat.gop`) are

* `000` input,
* `001` NOT (of the first referenced wire),
* `010` constant false,
* `011` constant true,
* `100` AND,
* `101` OR,
* `110` NAND,
* `111` XOR.

A back-reference `d` is written in unary as `true^d false` and names the wire
computed `d + 1` gates earlier (`0` is the most recent wire). Input gates
consume the bits of `y` in order. Missing input bits and references that
point before the first wire read `false`. A gate cut short by the end of the
string is completed with empty references, and fewer than three trailing bits
are ignored, exactly as `CSat.parse` does. The output is the last wire
(`false` if there is no gate).

Membership of an ill-formed string is therefore, by definition, whatever the
total evaluator returns on it.

Relation to the circuits of this repository. `CSat.encCircuit_mem` shows that
for `c : Circuit m s` with `0 < s`, the code `encCircuit c` is in `CircuitSat`
exactly when `c.eval x = true` for some `x`. The converse statement, that
every bitstring is the code of some `Circuit`, is not claimed.

Because references are unary, the code of a circuit can be quadratically
longer than a binary description of the same circuit.

## Outline of the proof

1. Evaluator machine. A machine with six stacks computes
   `fun p => evalCode p.1 p.2` in linear time (`CSat.evalComputable`).
   Together with `CSat.circuitSat_iff` (inputs no longer than the code
   suffice) this gives `inNP_circuitSat`.
2. NP normal form. Every language in NP has a single-tape verifier that
   accepts `x` exactly with certificates of length exactly `2 p(|x|)`
   (`CSat.inNP_exact`).
3. The tableau on a helix. Cells are created in one sequence. Cell `i` is
   computed from the cells `i - S - 1`, `i - S`, `i - S + 1` (the three
   neighbours one row up, for rows of `S` cells) and from the accept flag of
   cell `i - 1`. Index `i` represents tape position `j` at time `t`, where
   `i = t * S + j + 3` and `-(T + 3) ≤ j < S - (T + 3)`. The wrap-around
   between consecutive rows is harmless because the tape is blank and without
   head far from the origin (`CSat.tableau_acc`).
4. Cells as gates. A cell is a block of `g` gates whose last `κ` wires carry
   its value. References are relative, so every cell of the recurrence is the
   same gate list `CSat.blockOf κ lg S` (`CSat.ca_rep`, `CSat.ca_out`); a gate
   list `lg` for an arbitrary local rule exists by `CSat.exists_lg`.
5. The generator. The code of the tableau circuit is produced from the
   instance by reversal, polynomial padding (`Universal.padPoly`), a repeat
   machine and two finite-state transducers (`CSat.tabFun_computable`).
6. Assembly (`CSat.tab_eval`, `CSat.reduction_exists`, `npHard_circuitSat`).

The reduction machine is obtained non-constructively from the verifier: the
gate list `lg` depends on the verifier's transition table and is extracted
from an existence statement (compare `redFun` in `Universal.lean`).
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. The code format, the total evaluator and the language -/

section

open Turing Computability

namespace CSat

/-! ### The circuit code format -/

/-- A gate of a coded circuit: a three-bit opcode and two back-references.
A reference `d` names the wire computed `d + 1` gates earlier (`0` is the most
recent wire). -/
structure RGate where
  /-- First opcode bit. -/
  o1 : Bool
  /-- Second opcode bit. -/
  o2 : Bool
  /-- Third opcode bit. -/
  o3 : Bool
  /-- First back-reference. -/
  a : ℕ
  /-- Second back-reference. -/
  b : ℕ

/-- The value of a gate with opcode `o1 o2 o3`, given the next unread input
bit `yv` and the values `va`, `vb` of the two referenced wires. Opcodes:
`000` input, `001` NOT, `010` constant false, `011` constant true, `100` AND,
`101` OR, `110` NAND, `111` XOR. -/
def gop : Bool → Bool → Bool → Bool → Bool → Bool → Bool
  | false, false, false, yv, _, _ => yv
  | false, false, true, _, va, _ => !va
  | false, true, false, _, _, _ => false
  | false, true, true, _, _, _ => true
  | true, false, false, _, va, vb => va && vb
  | true, false, true, _, va, vb => va || vb
  | true, true, false, _, va, vb => !(va && vb)
  | true, true, true, _, va, vb => xor va vb

/-- Is the gate an input gate (opcode `000`)? Input gates consume one input
bit each, in order. -/
def RGate.isInp (g : RGate) : Bool := !g.o1 && !g.o2 && !g.o3

/-- The value of gate `g` when the unread inputs are `y` and the wires
computed so far are `v` (most recent first). Missing inputs and references
beyond the first wire read as `false`. -/
def RGate.val (g : RGate) (y v : List Bool) : Bool :=
  gop g.o1 g.o2 g.o3 (y.headD false) (v.getD g.a false) (v.getD g.b false)

/-- Evaluate a list of gates: `y` are the unread input bits, `v` the wires
computed so far (most recent first). Returns all wires. -/
def runGates : List RGate → List Bool → List Bool → List Bool
  | [], _, v => v
  | g :: gs, y, v => runGates gs (if g.isInp then y.tail else y) (g.val y v :: v)

/-- The code of a gate: the opcode, then each reference `d` in unary as
`true ^ d` followed by `false`. -/
def encGate (g : RGate) : List Bool :=
  [g.o1, g.o2, g.o3] ++ (List.replicate g.a true ++ false :: (List.replicate g.b true ++ [false]))

/-- The code of a list of gates. -/
def encode (gs : List RGate) : List Bool := gs.flatMap encGate

/-- Read a unary number: the count of leading `true`s, and what follows the
first `false` (which is consumed). -/
def readRef : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: w => (0, w)
  | true :: w => ((readRef w).1 + 1, (readRef w).2)

theorem readRef_length (w : List Bool) : (readRef w).2.length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons c w ih =>
    cases c
    · exact Nat.le_succ _
    · exact Nat.le_succ_of_le ih

/-- Parse a bitstring into gates. Total: a gate cut short by the end of the
string is completed with empty references, and fewer than three trailing bits
are ignored. -/
def parse : List Bool → List RGate
  | o1 :: o2 :: o3 :: w =>
    ⟨o1, o2, o3, (readRef w).1, (readRef (readRef w).2).1⟩ :: parse (readRef (readRef w).2).2
  | _ => []
termination_by w => w.length
decreasing_by
  have h1 := readRef_length w
  have h2 := readRef_length (readRef w).2
  simp only [List.length_cons]
  omega

/-- The total evaluator: the value of the last wire of the circuit coded by
`w` on the input bits `y` (`false` if there is no gate). -/
def evalCode (w y : List Bool) : Bool := (runGates (parse w) y []).headD false

end CSat

/-- Circuit satisfiability: the bitstrings `w` for which some input makes the
circuit coded by `w` output `true`. -/
def CircuitSat : Language Bool := {w | ∃ y : List Bool, CSat.evalCode w y = true}

namespace CSat

/-! ### Basic facts -/

theorem parse_cons3 (o1 o2 o3 : Bool) (w : List Bool) :
    parse (o1 :: o2 :: o3 :: w) =
      ⟨o1, o2, o3, (readRef w).1, (readRef (readRef w).2).1⟩ ::
        parse (readRef (readRef w).2).2 := by
  rw [parse]

theorem parse_nil : parse [] = [] := by
  rw [parse]
  intro o1 o2 o3 w h
  cases h

theorem parse_one (a : Bool) : parse [a] = [] := by
  rw [parse]
  intro o1 o2 o3 w h
  cases h

theorem parse_two (a b : Bool) : parse [a, b] = [] := by
  rw [parse]
  intro o1 o2 o3 w h
  cases h

theorem readRef_replicate (n : ℕ) (w : List Bool) :
    readRef (List.replicate n true ++ false :: w) = (n, w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((readRef (List.replicate n true ++ false :: w)).1 + 1,
      (readRef (List.replicate n true ++ false :: w)).2) = _
    rw [ih]

theorem parse_encGate_append (g : RGate) (w : List Bool) :
    parse (encGate g ++ w) = g :: parse w := by
  have e : encGate g ++ w = g.o1 :: g.o2 :: g.o3 ::
      (List.replicate g.a true ++ false :: (List.replicate g.b true ++ false :: w)) := by
    simp [encGate]
  rw [e, parse_cons3, readRef_replicate, readRef_replicate]

/-- Parsing inverts encoding. -/
theorem parse_encode (gs : List RGate) : parse (encode gs) = gs := by
  induction gs with
  | nil => exact parse_nil
  | cons g gs ih =>
    show parse (encGate g ++ encode gs) = _
    rw [parse_encGate_append, ih]

theorem encode_append (g₁ g₂ : List RGate) : encode (g₁ ++ g₂) = encode g₁ ++ encode g₂ :=
  List.flatMap_append

/-- The inputs still unread after the gates `gs`. -/
def yAfter (gs : List RGate) (y : List Bool) : List Bool := y.drop (gs.countP RGate.isInp)

theorem yAfter_nil (y : List Bool) : yAfter [] y = y := rfl

theorem yAfter_cons (g : RGate) (gs : List RGate) (y : List Bool) :
    yAfter (g :: gs) y = yAfter gs (if g.isInp then y.tail else y) := by
  unfold yAfter
  rw [List.countP_cons]
  cases h : g.isInp
  · simp
  · simp

theorem yAfter_append (g₁ g₂ : List RGate) (y : List Bool) :
    yAfter (g₁ ++ g₂) y = yAfter g₂ (yAfter g₁ y) := by
  unfold yAfter
  rw [List.countP_append, List.drop_drop]

theorem runGates_append (g₁ g₂ : List RGate) (y v : List Bool) :
    runGates (g₁ ++ g₂) y v = runGates g₂ (yAfter g₁ y) (runGates g₁ y v) := by
  induction g₁ generalizing y v with
  | nil => rfl
  | cons g gs ih =>
    show runGates (gs ++ g₂) _ _ = _
    rw [ih, yAfter_cons]
    rfl

theorem runGates_length (gs : List RGate) (y v : List Bool) :
    (runGates gs y v).length = gs.length + v.length := by
  induction gs generalizing y v with
  | nil => simp [runGates]
  | cons g gs ih =>
    show (runGates gs _ _).length = _
    rw [ih]
    simp
    omega

/-- Evaluation of an encoded gate list. -/
theorem evalCode_encode (gs : List RGate) (y : List Bool) :
    evalCode (encode gs) y = (runGates gs y []).headD false := by
  unfold evalCode
  rw [parse_encode]

/-! ### Gate constructors -/

/-- Input gate. -/
def gInp : RGate := ⟨false, false, false, 0, 0⟩
/-- Constant gate. -/
def gConst (b : Bool) : RGate := ⟨false, true, b, 0, 0⟩
/-- NOT of the wire at depth `a`. -/
def gNot (a : ℕ) : RGate := ⟨false, false, true, a, 0⟩
/-- AND of the wires at depths `a`, `b`. -/
def gAnd (a b : ℕ) : RGate := ⟨true, false, false, a, b⟩
/-- OR of the wires at depths `a`, `b`. -/
def gOr (a b : ℕ) : RGate := ⟨true, false, true, a, b⟩
/-- Copy of the wire at depth `a`. -/
def gCopy (a : ℕ) : RGate := gAnd a a

theorem gInp_val (y v : List Bool) : gInp.val y v = y.headD false := rfl
theorem gConst_val (b : Bool) (y v : List Bool) : (gConst b).val y v = b := by cases b <;> rfl
theorem gNot_val (a : ℕ) (y v : List Bool) : (gNot a).val y v = !(v.getD a false) := rfl
theorem gAnd_val (a b : ℕ) (y v : List Bool) :
    (gAnd a b).val y v = (v.getD a false && v.getD b false) := rfl
theorem gOr_val (a b : ℕ) (y v : List Bool) :
    (gOr a b).val y v = (v.getD a false || v.getD b false) := rfl
theorem gCopy_val (a : ℕ) (y v : List Bool) : (gCopy a).val y v = v.getD a false := by
  show (v.getD a false && v.getD a false) = _
  exact Bool.and_self _

theorem gInp_isInp : gInp.isInp = true := rfl
theorem gConst_isInp (b : Bool) : (gConst b).isInp = false := rfl
theorem gNot_isInp (a : ℕ) : (gNot a).isInp = false := rfl
theorem gAnd_isInp (a b : ℕ) : (gAnd a b).isInp = false := rfl
theorem gOr_isInp (a b : ℕ) : (gOr a b).isInp = false := rfl
theorem gCopy_isInp (a : ℕ) : (gCopy a).isInp = false := rfl

end CSat

end

/-! ## Part 2. Cells, the recurrence, the local rule and the reduction function -/

section

open Turing Computability

namespace CSat

/-! ### Cells: blocks of `g` wires whose last `κ` wires carry a value -/

/-- The wires of a cell value `u`, most recent first (bit `0` is pushed
first). -/
def cellStk {κ : ℕ} (u : Fin κ → Bool) : List Bool := (List.ofFn u).reverse

/-- A cell of the first layer: a constant, or a function of one fresh input
bit. -/
inductive PCell (κ : ℕ) : Type
  | const (u : Fin κ → Bool) : PCell κ
  | inp (h : Bool → Fin κ → Bool) : PCell κ

/-- A gate computing `if v then b1 else b0` from the wire `v` at depth `d`. -/
def inpBit (d : ℕ) (b0 b1 : Bool) : RGate :=
  if b0 = b1 then gConst b0 else if b1 = true then gCopy d else gNot d

/-- The `g` gates of a first-layer cell: padding, then (for an input cell)
one input gate, then the `κ` value wires. -/
def pcellGates (g κ : ℕ) : PCell κ → List RGate
  | .const u => List.replicate (g - κ) (gConst false) ++ List.ofFn fun j : Fin κ => gConst (u j)
  | .inp h => List.replicate (g - κ - 1) (gConst false) ++
      (gInp :: List.ofFn fun j : Fin κ => inpBit j (h false j) (h true j))

/-- The values of a list of first-layer cells (in order) on the input bits
`y`; each input cell consumes one bit. -/
def pvals {κ : ℕ} : List (PCell κ) → List Bool → List (Fin κ → Bool)
  | [], _ => []
  | .const u :: l, y => u :: pvals l y
  | .inp h :: l, y => h (y.headD false) :: pvals l y.tail

/-- One step of the recurrence: the new cell is `F` of the cells `S + 1`,
`S`, `S - 1` and `1` places back. `L` lists the cells so far, most recent
first. -/
def caStep {V : Type} (F : V → V → V → V → V) (S : ℕ) (dflt : V) (L : List V) : List V :=
  F (L.getD S dflt) (L.getD (S - 1) dflt) (L.getD (S - 2) dflt) (L.getD 0 dflt) :: L

/-- The gates of one recurrence cell: copy the value wires of the cells
`S + 1`, `S`, `S - 1` and `1` places back, then apply the fixed gate list
`lg`. Each cell has `g = 4 κ + |lg|` gates. -/
def blockOf (κ : ℕ) (lg : List RGate) (S : ℕ) : List RGate :=
  List.replicate κ (gCopy (S * (4 * κ + lg.length) + κ - 1)) ++
  (List.replicate κ (gCopy ((S - 1) * (4 * κ + lg.length) + 2 * κ - 1)) ++
  (List.replicate κ (gCopy ((S - 2) * (4 * κ + lg.length) + 3 * κ - 1)) ++
  (List.replicate κ (gCopy (4 * κ - 1)) ++ lg)))

/-- `lg` computes `F`: started with the wires of four cell values on top, it
ends with the wires of `F` of them on top, and it has no input gate. -/
def LgSpec (κ : ℕ) (F : (Fin κ → Bool) → (Fin κ → Bool) → (Fin κ → Bool) → (Fin κ → Bool) →
    (Fin κ → Bool)) (lg : List RGate) : Prop :=
  (∀ g ∈ lg, RGate.isInp g = false) ∧
  ∀ (e1 e2 e3 e4 : Fin κ → Bool) (y r : List Bool), ∃ junk : List Bool,
    junk.length + κ = lg.length ∧
    runGates lg y (cellStk e4 ++ (cellStk e3 ++ (cellStk e2 ++ (cellStk e1 ++ r)))) =
      cellStk (F e1 e2 e3 e4) ++ (junk ++
        (cellStk e4 ++ (cellStk e3 ++ (cellStk e2 ++ (cellStk e1 ++ r)))))

/-- The wire stack `v` consists of blocks of `g` wires, one per cell of `L`
(most recent first), each block ending with the `κ` value wires of its
cell. -/
def Rep (g κ : ℕ) (L : List (Fin κ → Bool)) (v : List Bool) : Prop :=
  v.length = g * L.length ∧
  ∀ (d : ℕ) (hd : d < L.length) (j : Fin κ), v.getD (d * g + (κ - 1 - j)) false = L[d] j

/-! ### The local rule of a single-tape machine -/

section tm
variable {Γ Λ : Type} [Inhabited Λ]

/-- A tape cell: its symbol, and the machine state if the head is there. -/
abbrev TCell (Γ Λ : Type) : Type := Γ × Option Λ

/-- The state in which the head arrives from the neighbouring cell `src`
when it moves in direction `dir`, if it does. -/
def arrive (M : TM0.Machine Γ Λ) (src : TCell Γ Λ) (dir : Dir) : Option Λ :=
  match src.2 with
  | none => none
  | some q =>
    match M q src.1 with
    | some (q', TM0.Stmt.move d) => if d = dir then some q' else none
    | _ => none

/-- The next content of a cell, from its left neighbour `l`, itself `m` and
its right neighbour `r`. A halted configuration is left unchanged. -/
def loc (M : TM0.Machine Γ Λ) (l m r : TCell Γ Λ) : TCell Γ Λ :=
  match m.2 with
  | some q =>
    match M q m.1 with
    | none => m
    | some (q', TM0.Stmt.write b) => (b, some q')
    | some (_, TM0.Stmt.move _) => (m.1, none)
  | none => (m.1, (arrive M l Dir.right).orElse fun _ => arrive M r Dir.left)

/-- The head is on this cell, the machine has halted, and the state is
accepting. -/
def hacc (M : TM0.Machine Γ Λ) (accept : Λ → Bool) (m : TCell Γ Λ) : Bool :=
  match m.2 with
  | none => false
  | some q => (M q m.1).isNone && accept q

/-- The recurrence of the tableau: cells carry an extra flag "an accepting
halted head was seen". -/
def Floc (M : TM0.Machine Γ Λ) (accept : Λ → Bool) (e1 e2 e3 e4 : TCell Γ Λ × Bool) :
    TCell Γ Λ × Bool :=
  (loc M e1.1 e2.1 e3.1, e4.2 || hacc M accept e2.1)

/-- The first `S + 1` cells: three blanks, the input `zs` with the head in
the start state on its first cell, blanks. -/
def pre0 [Inhabited Γ] (zs : List Γ) (S : ℕ) : List (TCell Γ Λ × Bool) :=
  (List.range (S + 1)).map fun i =>
    ((if 3 ≤ i then zs.getD (i - 3) default else default,
      if i = 3 then some default else none), false)

end tm

/-! ### The reduction as a function -/

/-- Apply `f0` to the first element and `f1` to the others. -/
def headFirst {α β : Type} (f0 f1 : α → β) : List α → List β
  | [] => []
  | a :: l => f0 a :: l.map f1

/-- The symbols of the first layer after the three leading blanks: the
instance bits, `P1(|x|)` certificate cells, `P2(|x| + P1(|x|))` blanks. -/
noncomputable def syms (P1 P2 : Polynomial ℕ) (x : List Bool) : List (Option (Option Bool)) :=
  x.map (fun b => some (some b)) ++ (List.replicate (P1.eval x.length) (some none) ++
    List.replicate (P2.eval (x.length + P1.eval x.length)) none)

/-- The gates of the tableau circuit for the instance `x`. -/
noncomputable def tabGates (κ : ℕ) (lg : List RGate) (u0 : Fin κ → Bool)
    (sp0 sp1 : Option (Option Bool) → PCell κ) (P1 P2 : Polynomial ℕ) (x : List Bool) :
    List RGate :=
  (List.replicate 3 (PCell.const u0) ++ headFirst sp0 sp1 (syms P1 P2 x)).flatMap
      (pcellGates (4 * κ + lg.length) κ) ++
    (List.replicate (((syms P1 P2 x).length + 2) * ((syms P1 P2 x).length + 2))
      (blockOf κ lg ((syms P1 P2 x).length + 2))).flatten

/-- The reduction: the code of the tableau circuit. -/
noncomputable def tabFun (κ : ℕ) (lg : List RGate) (u0 : Fin κ → Bool)
    (sp0 sp1 : Option (Option Bool) → PCell κ) (P1 P2 : Polynomial ℕ) (x : List Bool) :
    List Bool :=
  encode (tabGates κ lg u0 sp0 sp1 P1 P2 x)

end CSat

end

/-! ## Part 3. The repeat function -/

section

namespace CSat

/-- Repeat the `some`-letters of the input once for every `none`. -/
def repFun {A : Type} (z : List (Option A)) : List A :=
  (List.replicate (z.countP Option.isNone) (z.filterMap id)).flatten

end CSat

end

/-! ## Part 4. Soundness for the repository circuits, short certificates, gate lists for local rules -/

section

open Turing Computability

namespace CSat

/-! ### List helpers -/

theorem getD_rev_ofFn {k : ℕ} (f : Fin k → Bool) (v : List Bool) (a : ℕ) (ha : a < k) :
    ((List.ofFn f).reverse ++ v).getD (k - 1 - a) false = f ⟨a, ha⟩ := by
  have h : k - 1 - a < (List.ofFn f).length := by
    rw [List.length_ofFn]
    omega
  have h' : k - 1 - a < (List.ofFn f).reverse.length := by
    rw [List.length_reverse]
    exact h
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h', List.getElem?_reverse h]
  have e : (List.ofFn f).length - 1 - (k - 1 - a) = a := by
    rw [List.length_ofFn]
    omega
  rw [e]
  simp [ha]

theorem getD_skip_ofFn {k : ℕ} (f : Fin k → Bool) (v : List Bool) (d : ℕ) :
    ((List.ofFn f).reverse ++ v).getD (k + d) false = v.getD d false := by
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem rev_ofFn_succ {α : Type} {k : ℕ} (f : Fin (k + 1) → α) :
    (List.ofFn f).reverse = f (Fin.last k) :: (List.ofFn fun i : Fin k => f i.castSucc).reverse := by
  rw [List.ofFn_succ']
  simp

theorem runGates_snoc (gs : List RGate) (g : RGate) (y v : List Bool) :
    runGates (gs ++ [g]) y v = g.val (yAfter gs y) (runGates gs y v) :: runGates gs y v := by
  rw [runGates_append]
  rfl

/-! ### 1. Translating repository circuits -/

/-- The relative gate for the gate at position `i` of a circuit on `n` inputs;
the inputs sit just below the wires of the circuit, input `j` at depth
`n - 1 - j` below them. -/
def trGate {n i : ℕ} : Gate n i → RGate
  | .input j => gCopy (i + (n - 1 - j))
  | .const b => gConst b
  | .not a => gNot (i - 1 - a)
  | .and a b => gAnd (i - 1 - a) (i - 1 - b)
  | .or a b => gOr (i - 1 - a) (i - 1 - b)

/-- The relative gate list of a circuit. -/
def trCircuit {n s : ℕ} (c : Circuit n s) : List RGate := List.ofFn fun i : Fin s => trGate (c i)

theorem trGate_isInp {n i : ℕ} (g : Gate n i) : (trGate g).isInp = false := by
  cases g <;> rfl

theorem runGates_trPrefix {n s : ℕ} (c : Circuit n s) (x : Fin n → Bool) (y v : List Bool)
    (hv : ∀ j : Fin n, v.getD (n - 1 - j) false = x j) : ∀ (k : ℕ) (hk : k ≤ s),
    runGates (List.ofFn fun i : Fin k => trGate (c ⟨i, lt_of_lt_of_le i.isLt hk⟩)) y v =
      (List.ofFn fun i : Fin k => c.wire x i (lt_of_lt_of_le i.isLt hk)).reverse ++ v
  | 0, _ => by simp [runGates]
  | k + 1, hk => by
    have hk' : k < s := hk
    have ih := runGates_trPrefix c x y v hv k (Nat.le_of_succ_le hk)
    have e1 : (List.ofFn fun i : Fin (k + 1) => trGate (c ⟨i, lt_of_lt_of_le i.isLt hk⟩)) =
        (List.ofFn fun i : Fin k => trGate (c ⟨i, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)) ++
          [trGate (c ⟨k, hk'⟩)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have e2 : (List.ofFn fun i : Fin (k + 1) => c.wire x i (lt_of_lt_of_le i.isLt hk)).reverse =
        c.wire x k hk' :: (List.ofFn fun i : Fin k =>
          c.wire x i (lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk))).reverse := by
      rw [rev_ofFn_succ]
      rfl
    rw [e1, e2, runGates_snoc, ih, List.cons_append]
    congr 1
    rw [Circuit.wire]
    generalize c ⟨k, hk'⟩ = g
    cases g with
    | input j =>
      show (gCopy (k + (n - 1 - j))).val _ _ = x j
      rw [gCopy_val, getD_skip_ofFn, hv]
    | const b =>
      show (gConst b).val _ _ = b
      rw [gConst_val]
    | not a =>
      show (gNot (k - 1 - a)).val _ _ = !_
      rw [gNot_val, getD_rev_ofFn _ _ a a.isLt]
    | and a b =>
      show (gAnd (k - 1 - a) (k - 1 - b)).val _ _ = (_ && _)
      rw [gAnd_val, getD_rev_ofFn _ _ a a.isLt, getD_rev_ofFn _ _ b b.isLt]
    | or a b =>
      show (gOr (k - 1 - a) (k - 1 - b)).val _ _ = (_ || _)
      rw [gOr_val, getD_rev_ofFn _ _ a a.isLt, getD_rev_ofFn _ _ b b.isLt]

theorem runGates_trCircuit {n s : ℕ} (c : Circuit n s) (x : Fin n → Bool) (y v : List Bool)
    (hv : ∀ j : Fin n, v.getD (n - 1 - j) false = x j) :
    runGates (trCircuit c) y v = (List.ofFn fun i : Fin s => c.wire x i i.isLt).reverse ++ v :=
  runGates_trPrefix c x y v hv s le_rfl

theorem trCircuit_noInp {n s : ℕ} (c : Circuit n s) : ∀ g ∈ trCircuit c, RGate.isInp g = false := by
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact trGate_isInp _

theorem trCircuit_length {n s : ℕ} (c : Circuit n s) : (trCircuit c).length = s :=
  List.length_ofFn

/-! ### 2. Codes of repository circuits -/

/-- The code of a repository circuit: `m` input gates, then its gates. -/
def encCircuit {m s : ℕ} (c : Circuit m s) : List Bool :=
  encode (List.replicate m gInp ++ trCircuit c)

theorem runGates_replicate_gInp : ∀ (m : ℕ) (y v : List Bool),
    runGates (List.replicate m gInp) y v =
      (List.ofFn fun j : Fin m => y.getD j false).reverse ++ v
  | 0, _, _ => by simp [runGates]
  | m + 1, y, v => by
    show runGates (List.replicate m gInp) y.tail (y.headD false :: v) = _
    rw [runGates_replicate_gInp m, List.ofFn_succ]
    cases y <;> simp

theorem evalCode_encCircuit {m s : ℕ} (hs : 0 < s) (c : Circuit m s) (x : Fin m → Bool)
    (y : List Bool) (hy : ∀ j : Fin m, y.getD j false = x j) :
    evalCode (encCircuit c) y = c.eval x := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  unfold encCircuit
  rw [evalCode_encode, runGates_append, runGates_replicate_gInp,
    runGates_trCircuit c x _ _ (fun j => by
      rw [getD_rev_ofFn _ _ j j.isLt]
      exact hy j),
    rev_ofFn_succ, Circuit.eval_eq_wire]
  rfl

theorem encCircuit_mem {m s : ℕ} (hs : 0 < s) (c : Circuit m s) :
    encCircuit c ∈ CircuitSat ↔ ∃ x : Fin m → Bool, c.eval x = true := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun j => y.getD j false, ?_⟩
    rw [← evalCode_encCircuit hs c _ y (fun _ => rfl)]
    exact hy
  · rintro ⟨x, hx⟩
    refine ⟨List.ofFn x, ?_⟩
    rw [evalCode_encCircuit hs c x _ (fun j => by simp [List.getD_eq_getElem?_getD])]
    exact hx

/-! ### 3. Short certificates -/

theorem runGates_take : ∀ (gs : List RGate) (k : ℕ) (_ : gs.length ≤ k) (y v : List Bool),
    runGates gs y v = runGates gs (y.take k) v
  | [], _, _, _, _ => rfl
  | g :: gs, 0, h, _, _ => by simp at h
  | g :: gs, k + 1, h, y, v => by
    have hk : gs.length ≤ k := Nat.le_of_succ_le_succ h
    have hval : g.val (y.take (k + 1)) v = g.val y v := by
      unfold RGate.val
      cases y <;> rfl
    show runGates gs _ _ = runGates gs _ _
    rw [hval]
    cases hg : g.isInp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [runGates_take gs k hk y, runGates_take gs k hk (y.take (k + 1)), List.take_take]
      simp
    · simp only [↓reduceIte]
      rw [runGates_take gs k hk y.tail, runGates_take gs k hk (y.take (k + 1)).tail]
      cases y <;> simp [List.take_take]

theorem parse_length_aux : ∀ (n : ℕ) (w : List Bool), w.length ≤ n → (parse w).length ≤ w.length
  | _, [], _ => by simp [parse_nil]
  | _, [a], _ => by simp [parse_one]
  | _, [a, b], _ => by simp [parse_two]
  | 0, _ :: _ :: _ :: _, h => by simp at h
  | n + 1, o1 :: o2 :: o3 :: w, h => by
    have h1 := readRef_length w
    have h2 := readRef_length (readRef w).2
    have h3 := parse_length_aux n (readRef (readRef w).2).2 (by
      simp only [List.length_cons] at h
      omega)
    rw [parse_cons3]
    simp only [List.length_cons]
    omega

theorem parse_length (w : List Bool) : (parse w).length ≤ w.length :=
  parse_length_aux w.length w le_rfl

theorem evalCode_take (w y : List Bool) : evalCode w y = evalCode w (y.take w.length) := by
  unfold evalCode
  rw [runGates_take (parse w) w.length (parse_length w) y]

theorem circuitSat_iff (w : List Bool) :
    w ∈ CircuitSat ↔ ∃ y : List Bool, y.length ≤ w.length ∧ evalCode w y = true := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y.take w.length, by simp, ?_⟩
    rw [← evalCode_take]
    exact hy
  · rintro ⟨y, -, hy⟩
    exact ⟨y, hy⟩

/-! ### 4. Sanity checks -/

theorem nil_notMem_circuitSat : ([] : List Bool) ∉ CircuitSat := by
  rintro ⟨y, hy⟩
  unfold evalCode at hy
  rw [parse_nil] at hy
  exact Bool.false_ne_true hy

theorem const_true_mem_circuitSat : encode [gConst true] ∈ CircuitSat :=
  ⟨[], by rw [evalCode_encode]; rfl⟩

theorem const_false_notMem_circuitSat : encode [gConst false] ∉ CircuitSat := by
  rintro ⟨y, hy⟩
  rw [evalCode_encode] at hy
  exact Bool.false_ne_true hy

theorem inp_mem_circuitSat : encode [gInp] ∈ CircuitSat :=
  ⟨[true], by rw [evalCode_encode]; rfl⟩

theorem contradiction_notMem_circuitSat : encode [gInp, gNot 0, gAnd 0 1] ∉ CircuitSat := by
  rintro ⟨y, hy⟩
  rw [evalCode_encode] at hy
  have h : (runGates [gInp, gNot 0, gAnd 0 1] y []).headD false = false := by
    cases y with
    | nil => rfl
    | cons a t => cases a <;> rfl
  rw [h] at hy
  exact Bool.false_ne_true hy

theorem circuitSat_ne_zero : CircuitSat ≠ (0 : Language Bool) := by
  intro h
  have hm := const_true_mem_circuitSat
  rw [h] at hm
  exact Language.notMem_zero _ hm

theorem circuitSat_ne_top : CircuitSat ≠ (⊤ : Language Bool) := by
  intro h
  apply nil_notMem_circuitSat
  rw [h]
  trivial

/-! ### 5. Every local rule is computed by a gate list -/

theorem exists_circuit_has {n : ℕ} : ∀ L : List ((Fin n → Bool) → Bool),
    ∃ (t : ℕ) (c : Circuit n t), ∀ f ∈ L, c.Has f
  | [] => ⟨0, fun i => i.elim0, fun _ h => by simp at h⟩
  | f :: L => by
    obtain ⟨t, c, hc⟩ := exists_circuit_has L
    obtain ⟨t', c', hmono, hf⟩ := addable_all n f t c
    refine ⟨t', c', fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · exact hmono g (hc g hg)

theorem runGates_copies : ∀ (k : ℕ) (d : Fin k → ℕ) (y W : List Bool),
    runGates (List.ofFn fun j : Fin k => gCopy (d j + j)) y W =
      (List.ofFn fun j : Fin k => W.getD (d j) false).reverse ++ W
  | 0, _, _, _ => by simp [runGates]
  | k + 1, d, y, W => by
    have ih := runGates_copies k (fun j => d j.castSucc) y W
    have e1 : (List.ofFn fun j : Fin (k + 1) => gCopy (d j + j)) =
        (List.ofFn fun j : Fin k => gCopy (d j.castSucc + j)) ++ [gCopy (d (Fin.last k) + k)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [e1, rev_ofFn_succ, runGates_snoc, ih, List.cons_append, gCopy_val,
      Nat.add_comm (d (Fin.last k)) k, getD_skip_ofFn]

theorem cellStk_length_c {κ : ℕ} (e : Fin κ → Bool) : (cellStk e).length = κ := by
  simp [cellStk]

theorem cellStk_getD_app {κ : ℕ} (e : Fin κ → Bool) (r : List Bool) (i : ℕ) (hi : i < κ) :
    (cellStk e ++ r).getD (κ - 1 - i) false = e ⟨i, hi⟩ :=
  getD_rev_ofFn e r i hi

theorem cellStk_getD_skip {κ : ℕ} (e : Fin κ → Bool) (r : List Bool) (d : ℕ) :
    (cellStk e ++ r).getD (κ + d) false = r.getD d false :=
  getD_skip_ofFn e r d

theorem exists_lg (κ : ℕ) (F : (Fin κ → Bool) → (Fin κ → Bool) → (Fin κ → Bool) →
    (Fin κ → Bool) → (Fin κ → Bool)) : ∃ lg : List RGate, LgSpec κ F lg := by
  let fs : Fin κ → (Fin (4 * κ) → Bool) → Bool := fun j x =>
    F (fun i => x ⟨i, by omega⟩) (fun i => x ⟨κ + i, by omega⟩)
      (fun i => x ⟨2 * κ + i, by omega⟩) (fun i => x ⟨3 * κ + i, by omega⟩) j
  obtain ⟨t, c, hc⟩ := exists_circuit_has (List.ofFn fs)
  have hc' : ∀ j : Fin κ, c.Has (fs j) := fun j => hc _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  choose i hi hw using hc'
  refine ⟨trCircuit c ++ List.ofFn (fun j : Fin κ => gCopy (t - 1 - i j + j)), ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact trCircuit_noInp c g hg
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
      rfl
  · intro e1 e2 e3 e4 y r
    let V : List Bool := cellStk e4 ++ (cellStk e3 ++ (cellStk e2 ++ (cellStk e1 ++ r)))
    let x : Fin (4 * κ) → Bool := fun j => V.getD (4 * κ - 1 - j) false
    have h1 : (fun i : Fin κ => x ⟨i, by omega⟩) = e1 := by
      funext a
      show V.getD (4 * κ - 1 - a) false = e1 a
      have e : 4 * κ - 1 - (a : ℕ) = κ + (κ + (κ + (κ - 1 - a))) := by omega
      rw [e, cellStk_getD_skip, cellStk_getD_skip, cellStk_getD_skip, cellStk_getD_app _ _ a a.isLt]
    have h2 : (fun i : Fin κ => x ⟨κ + i, by omega⟩) = e2 := by
      funext a
      show V.getD (4 * κ - 1 - (κ + a)) false = e2 a
      have e : 4 * κ - 1 - (κ + (a : ℕ)) = κ + (κ + (κ - 1 - a)) := by omega
      rw [e, cellStk_getD_skip, cellStk_getD_skip, cellStk_getD_app _ _ a a.isLt]
    have h3 : (fun i : Fin κ => x ⟨2 * κ + i, by omega⟩) = e3 := by
      funext a
      show V.getD (4 * κ - 1 - (2 * κ + a)) false = e3 a
      have e : 4 * κ - 1 - (2 * κ + (a : ℕ)) = κ + (κ - 1 - a) := by omega
      rw [e, cellStk_getD_skip, cellStk_getD_app _ _ a a.isLt]
    have h4 : (fun i : Fin κ => x ⟨3 * κ + i, by omega⟩) = e4 := by
      funext a
      show V.getD (4 * κ - 1 - (3 * κ + a)) false = e4 a
      have e : 4 * κ - 1 - (3 * κ + (a : ℕ)) = κ - 1 - a := by omega
      rw [e, cellStk_getD_app _ _ a a.isLt]
    have hfs : ∀ j : Fin κ, fs j x = F e1 e2 e3 e4 j := by
      intro j
      show F _ _ _ _ j = _
      rw [h1, h2, h3, h4]
    refine ⟨(List.ofFn fun a : Fin t => c.wire x a a.isLt).reverse, ?_, ?_⟩
    · simp [trCircuit_length]
    · show runGates _ y V = cellStk (F e1 e2 e3 e4) ++ (_ ++ V)
      rw [runGates_append, runGates_trCircuit c x y V (fun _ => rfl), runGates_copies]
      congr 1
      unfold cellStk
      congr 1
      refine congrArg List.ofFn (funext fun j => ?_)
      rw [getD_rev_ofFn _ _ (i j) (hi j)]
      exact (hw j x).trans (hfs j)

end CSat

end

/-! ## Part 5. The gate list computes the recurrence -/

section

open Turing Computability

namespace CSat

/-! ### Basic facts about cells and `Rep` -/

theorem cellStk_length {κ : ℕ} (u : Fin κ → Bool) : (cellStk u).length = κ := by
  simp [cellStk]

theorem cellStk_getD {κ : ℕ} (u : Fin κ → Bool) (j : Fin κ) :
    (cellStk u).getD (κ - 1 - j) false = u j := by
  have hj := j.isLt
  have e : κ - 1 - (κ - 1 - (j : ℕ)) = j := by omega
  unfold cellStk
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simp; omega), List.length_ofFn, e]
  simp

theorem getD_append_add {α : Type} (a b : List α) (i : ℕ) (d : α) :
    (a ++ b).getD (a.length + i) d = b.getD i d := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem Rep_nil (g κ : ℕ) : Rep g κ [] [] :=
  ⟨by simp, fun d hd => absurd hd (Nat.not_lt_zero d)⟩

/-- Pushing a block of `g` wires whose top `κ` wires carry `u`. -/
theorem Rep_push {g κ : ℕ} {L : List (Fin κ → Bool)} {v : List Bool} (hR : Rep g κ L v)
    {u : Fin κ → Bool} {p w : List Bool} (hw : w = cellStk u ++ p ++ v)
    (hlen : (cellStk u ++ p).length = g) : Rep g κ (u :: L) w := by
  subst hw
  refine ⟨?_, ?_⟩
  · rw [List.length_append, hlen, hR.1, List.length_cons, Nat.mul_succ, Nat.add_comm]
  · intro d hd j
    have hj := j.isLt
    cases d with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.append_assoc,
        List.getD_append _ _ _ _ (by rw [cellStk_length]; omega), cellStk_getD]
      rfl
    | succ d =>
      have hd' : d < L.length := by simpa using hd
      have e : (d + 1) * g + (κ - 1 - (j : ℕ)) =
          (cellStk u ++ p).length + (d * g + (κ - 1 - (j : ℕ))) := by
        rw [hlen, Nat.succ_mul]; omega
      rw [e, getD_append_add, hR.2 d hd' j]
      rfl

/-! ### Running gate lists without input gates -/

theorem yAfter_noInp (gs : List RGate) (y : List Bool)
    (h : ∀ g ∈ gs, RGate.isInp g = false) : yAfter gs y = y := by
  unfold yAfter
  rw [List.countP_eq_zero.2 (fun a ha => by simp [h a ha])]
  rfl

/-- A list of `κ` non-input gates, gate `j` evaluating to `u j` whatever the
`j` wires pushed before it, pushes the cell `u`. -/
theorem runGates_ofFn {κ : ℕ} (G : Fin κ → RGate) (u : Fin κ → Bool) (y v : List Bool)
    (hI : ∀ j, (G j).isInp = false)
    (hv : ∀ (j : Fin κ) (w : List Bool), w.length = j → (G j).val y (w ++ v) = u j) :
    runGates (List.ofFn G) y v = cellStk u ++ v := by
  induction κ generalizing v with
  | zero => simp [cellStk, runGates]
  | succ n ih =>
    rw [List.ofFn_succ]
    have h0 : (G 0).val y v = u 0 := hv 0 [] rfl
    show runGates _ (if (G 0).isInp then y.tail else y) ((G 0).val y v :: v) = _
    rw [hI 0, h0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun i => G i.succ) (fun i => u i.succ) (u 0 :: v) (fun j => hI _) ?_]
    · simp [cellStk, List.ofFn_succ]
    · intro j w hw
      have := hv j.succ (w ++ [u 0]) (by simp [hw])
      simpa using this

theorem runGates_pad (n : ℕ) (y v : List Bool) :
    ∃ p : List Bool, p.length = n ∧
      runGates (List.replicate n (gConst false)) y v = p ++ v := by
  induction n generalizing v with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp, e⟩ := ih (false :: v)
    refine ⟨p ++ [false], by simp [hp], ?_⟩
    rw [List.replicate_succ]
    show runGates (List.replicate n (gConst false)) y (false :: v) = _
    rw [e]
    simp

theorem pad_noInp (n : ℕ) : ∀ x ∈ List.replicate n (gConst false), RGate.isInp x = false :=
  fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl

theorem inpBit_isInp (d : ℕ) (b0 b1 : Bool) : (inpBit d b0 b1).isInp = false := by
  cases b0 <;> cases b1 <;> rfl

theorem inpBit_val (d : ℕ) (b0 b1 : Bool) (y v : List Bool) :
    (inpBit d b0 b1).val y v = if v.getD d false then b1 else b0 := by
  have hc := gCopy_val d y v
  have hn := gNot_val d y v
  generalize v.getD d false = c at hc hn ⊢
  cases b0 <;> cases b1 <;> cases c <;> simp [inpBit, gConst_val, hc, hn]

/-! ### The first layer -/

theorem pcell_const {g κ : ℕ} (hg : κ ≤ g) (u : Fin κ → Bool) {L : List (Fin κ → Bool)}
    (y : List Bool) {v : List Bool} (hR : Rep g κ L v) :
    Rep g κ (u :: L) (runGates (pcellGates g κ (.const u)) y v) ∧
      yAfter (pcellGates g κ (.const u)) y = y := by
  constructor
  · obtain ⟨p, hp, e⟩ := runGates_pad (g - κ) y v
    show Rep g κ (u :: L) (runGates (List.replicate (g - κ) (gConst false) ++
      List.ofFn fun j : Fin κ => gConst (u j)) y v)
    rw [runGates_append, e, runGates_ofFn _ u _ _ (fun j => rfl)
      (fun j w _ => gConst_val _ _ _)]
    exact Rep_push hR (List.append_assoc _ _ _).symm
      (by rw [List.length_append, cellStk_length, hp]; omega)
  · apply yAfter_noInp
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact pad_noInp _ x h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
      rfl

theorem pcell_inp {g κ : ℕ} (hg : κ + 1 ≤ g) (h : Bool → Fin κ → Bool)
    {L : List (Fin κ → Bool)} (y : List Bool) {v : List Bool} (hR : Rep g κ L v) :
    Rep g κ (h (y.headD false) :: L) (runGates (pcellGates g κ (.inp h)) y v) ∧
      yAfter (pcellGates g κ (.inp h)) y = y.tail := by
  have hno : ∀ x ∈ (List.ofFn fun j : Fin κ => inpBit j (h false j) (h true j)),
      RGate.isInp x = false := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact inpBit_isInp _ _ _
  constructor
  · obtain ⟨p, hp, e⟩ := runGates_pad (g - κ - 1) y v
    show Rep g κ _ (runGates (List.replicate (g - κ - 1) (gConst false) ++
      (gInp :: List.ofFn fun j : Fin κ => inpBit j (h false j) (h true j))) y v)
    rw [runGates_append, e, yAfter_noInp _ _ (pad_noInp _)]
    show Rep g κ _ (runGates (List.ofFn fun j : Fin κ => inpBit j (h false j) (h true j))
      y.tail (y.headD false :: (p ++ v)))
    rw [runGates_ofFn _ (h (y.headD false)) _ _ (fun j => inpBit_isInp _ _ _) ?_]
    · refine Rep_push hR (p := y.headD false :: p) (by simp) ?_
      rw [List.length_append, cellStk_length, List.length_cons, hp]; omega
    · intro j w hw
      have e2 : (w ++ y.headD false :: (p ++ v)).getD (j : ℕ) false = y.headD false := by
        rw [← hw, ← Nat.add_zero w.length, getD_append_add]
        rfl
      rw [inpBit_val, e2]
      cases y.headD false <;> rfl
  · show yAfter (List.replicate (g - κ - 1) (gConst false) ++
      (gInp :: List.ofFn fun j : Fin κ => inpBit j (h false j) (h true j))) y = _
    rw [yAfter_append, yAfter_noInp _ _ (pad_noInp _), yAfter_cons, gInp_isInp]
    exact yAfter_noInp _ _ hno

theorem pvals_length {κ : ℕ} (specs : List (PCell κ)) (y : List Bool) :
    (pvals specs y).length = specs.length := by
  induction specs generalizing y with
  | nil => rfl
  | cons c l ih =>
    cases c with
    | const u => exact congrArg Nat.succ (ih y)
    | inp h => exact congrArg Nat.succ (ih y.tail)

theorem layer_rep {g κ : ℕ} (hg : κ + 1 ≤ g) (specs : List (PCell κ))
    (L : List (Fin κ → Bool)) (y v : List Bool) (hR : Rep g κ L v) :
    Rep g κ ((pvals specs y).reverse ++ L)
      (runGates (specs.flatMap (pcellGates g κ)) y v) := by
  induction specs generalizing L y v with
  | nil => exact hR
  | cons c l ih =>
    rw [List.flatMap_cons, runGates_append]
    cases c with
    | const u =>
      obtain ⟨h1, h2⟩ := pcell_const (by omega) u y hR
      rw [h2]
      have := ih (u :: L) y _ h1
      show Rep g κ ((u :: pvals l y).reverse ++ L) _
      rw [List.reverse_cons, List.append_assoc]
      exact this
    | inp h =>
      obtain ⟨h1, h2⟩ := pcell_inp hg h y hR
      rw [h2]
      have := ih (h (y.headD false) :: L) y.tail _ h1
      show Rep g κ ((h (y.headD false) :: pvals l y.tail).reverse ++ L) _
      rw [List.reverse_cons, List.append_assoc]
      exact this

/-! ### One recurrence block -/

theorem copy_run {κ : ℕ} (r : ℕ) (u : Fin κ → Bool) (y v : List Bool) (hr : κ - 1 ≤ r)
    (h : ∀ j : Fin κ, v.getD (r - j) false = u j) :
    runGates (List.replicate κ (gCopy r)) y v = cellStk u ++ v := by
  rw [← List.ofFn_const]
  refine runGates_ofFn _ u y v (fun _ => rfl) (fun j w hw => ?_)
  have hj := j.isLt
  rw [gCopy_val, List.getD_append_right _ _ _ _ (by omega), hw]
  exact h j

theorem rep_get {g κ : ℕ} {L : List (Fin κ → Bool)} {v : List Bool} (hR : Rep g κ L v)
    (dflt : Fin κ → Bool) (d : ℕ) (hd : d < L.length) (s pre : List Bool)
    (hs : s = pre ++ v) (r : ℕ) (hr : r = d * g + κ - 1 + pre.length) (j : Fin κ) :
    s.getD (r - j) false = L.getD d dflt j := by
  have hj := j.isLt
  subst hs hr
  rw [List.getD_eq_getElem _ _ hd, ← hR.2 d hd j, ← getD_append_add pre v]
  congr 1
  omega

theorem block_rep (κ : ℕ) (F : (Fin κ → Bool) → (Fin κ → Bool) → (Fin κ → Bool) →
    (Fin κ → Bool) → (Fin κ → Bool)) (lg : List RGate) (hlg : LgSpec κ F lg) (hκ : 0 < κ)
    (S : ℕ) (dflt : Fin κ → Bool) (L : List (Fin κ → Bool)) (y v : List Bool)
    (hR : Rep (4 * κ + lg.length) κ L v) (hS : S + 1 ≤ L.length) :
    Rep (4 * κ + lg.length) κ (caStep F S dflt L) (runGates (blockOf κ lg S) y v) ∧
      yAfter (blockOf κ lg S) y = y := by
  have hc : ∀ r, ∀ x ∈ List.replicate κ (gCopy r), RGate.isInp x = false :=
    fun r x hx => by rw [List.eq_of_mem_replicate hx]; rfl
  constructor
  · have h1 : runGates (List.replicate κ (gCopy (S * (4 * κ + lg.length) + κ - 1))) y v =
        cellStk (L.getD S dflt) ++ v :=
      copy_run _ _ _ _ (by omega)
        (fun j => rep_get hR dflt S (by omega) v [] rfl _ (by simp) j)
    have h2 : runGates (List.replicate κ (gCopy ((S - 1) * (4 * κ + lg.length) + 2 * κ - 1))) y
        (cellStk (L.getD S dflt) ++ v) =
        cellStk (L.getD (S - 1) dflt) ++ (cellStk (L.getD S dflt) ++ v) :=
      copy_run _ _ _ _ (by omega)
        (fun j => rep_get hR dflt (S - 1) (by omega) _ (cellStk (L.getD S dflt)) rfl _
          (by rw [cellStk_length]; omega) j)
    have h3 : runGates (List.replicate κ (gCopy ((S - 2) * (4 * κ + lg.length) + 3 * κ - 1))) y
        (cellStk (L.getD (S - 1) dflt) ++ (cellStk (L.getD S dflt) ++ v)) =
        cellStk (L.getD (S - 2) dflt) ++
          (cellStk (L.getD (S - 1) dflt) ++ (cellStk (L.getD S dflt) ++ v)) :=
      copy_run _ _ _ _ (by omega)
        (fun j => rep_get hR dflt (S - 2) (by omega) _
          (cellStk (L.getD (S - 1) dflt) ++ cellStk (L.getD S dflt))
          (List.append_assoc _ _ _).symm _
          (by rw [List.length_append, cellStk_length, cellStk_length]; omega) j)
    have h4 : runGates (List.replicate κ (gCopy (4 * κ - 1))) y
        (cellStk (L.getD (S - 2) dflt) ++
          (cellStk (L.getD (S - 1) dflt) ++ (cellStk (L.getD S dflt) ++ v))) =
        cellStk (L.getD 0 dflt) ++ (cellStk (L.getD (S - 2) dflt) ++
          (cellStk (L.getD (S - 1) dflt) ++ (cellStk (L.getD S dflt) ++ v))) :=
      copy_run _ _ _ _ (by omega)
        (fun j => rep_get hR dflt 0 (by omega) _
          (cellStk (L.getD (S - 2) dflt) ++
            (cellStk (L.getD (S - 1) dflt) ++ cellStk (L.getD S dflt)))
          (by simp) _
          (by simp only [List.length_append, cellStk_length]; omega) j)
    obtain ⟨junk, hj, e⟩ := hlg.2 (L.getD S dflt) (L.getD (S - 1) dflt) (L.getD (S - 2) dflt)
      (L.getD 0 dflt) y v
    unfold blockOf caStep
    rw [runGates_append, yAfter_noInp _ _ (hc _), h1, runGates_append, yAfter_noInp _ _ (hc _),
      h2, runGates_append, yAfter_noInp _ _ (hc _), h3, runGates_append,
      yAfter_noInp _ _ (hc _), h4, e]
    refine Rep_push hR (p := junk ++ (cellStk (L.getD 0 dflt) ++ (cellStk (L.getD (S - 2) dflt) ++
      (cellStk (L.getD (S - 1) dflt) ++ cellStk (L.getD S dflt))))) (by simp) ?_
    simp only [List.length_append, cellStk_length]
    omega
  · apply yAfter_noInp
    intro x hx
    simp only [blockOf, List.mem_append] at hx
    rcases hx with h | h | h | h | h
    · exact hc _ x h
    · exact hc _ x h
    · exact hc _ x h
    · exact hc _ x h
    · exact hlg.1 x h

/-! ### Iterating -/

theorem caStep_iter_length {V : Type} (F : V → V → V → V → V) (S : ℕ) (dflt : V) (N : ℕ)
    (L : List V) : ((caStep F S dflt)^[N] L).length = N + L.length := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    show ((caStep F S dflt)^[N] L).length + 1 = _
    rw [ih]; omega

theorem ca_rep (κ : ℕ) (F : (Fin κ → Bool) → (Fin κ → Bool) → (Fin κ → Bool) →
    (Fin κ → Bool) → (Fin κ → Bool))
    (lg : List RGate) (hlg : LgSpec κ F lg) (hκ : 0 < κ) (S : ℕ) (hS : 2 ≤ S)
    (specs : List (PCell κ)) (hlen : specs.length = S + 1) (dflt : Fin κ → Bool) (N : ℕ)
    (y : List Bool) :
    Rep (4 * κ + lg.length) κ ((caStep F S dflt)^[N] (pvals specs y).reverse)
      (runGates (specs.flatMap (pcellGates (4 * κ + lg.length) κ) ++
        (List.replicate N (blockOf κ lg S)).flatten) y []) := by
  have _ := hS
  induction N with
  | zero =>
    have h := layer_rep (g := 4 * κ + lg.length) (by omega) specs [] y [] (Rep_nil _ _)
    simpa using h
  | succ N ih =>
    have hL : S + 1 ≤ ((caStep F S dflt)^[N] (pvals specs y).reverse).length := by
      rw [caStep_iter_length, List.length_reverse, pvals_length, hlen]; omega
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, ← List.append_assoc,
      runGates_append, Function.iterate_succ_apply']
    exact (block_rep κ F lg hlg hκ S dflt _ _ _ ih hL).1

theorem ca_out (κ : ℕ) (F : (Fin κ → Bool) → (Fin κ → Bool) → (Fin κ → Bool) →
    (Fin κ → Bool) → (Fin κ → Bool))
    (lg : List RGate) (hlg : LgSpec κ F lg) (hκ : 0 < κ) (S : ℕ) (hS : 2 ≤ S)
    (specs : List (PCell κ)) (hlen : specs.length = S + 1) (dflt : Fin κ → Bool) (N : ℕ)
    (y : List Bool) :
    (runGates (specs.flatMap (pcellGates (4 * κ + lg.length) κ) ++
        (List.replicate N (blockOf κ lg S)).flatten) y []).headD false =
      (((caStep F S dflt)^[N] (pvals specs y).reverse).headD dflt) ⟨κ - 1, by omega⟩ := by
  have hR := ca_rep κ F lg hlg hκ S hS specs hlen dflt N y
  have hL : 0 < ((caStep F S dflt)^[N] (pvals specs y).reverse).length := by
    rw [caStep_iter_length, List.length_reverse, pvals_length, hlen]; omega
  generalize (caStep F S dflt)^[N] (pvals specs y).reverse = L at hR hL
  generalize runGates _ y [] = v at hR
  have h := hR.2 0 hL ⟨κ - 1, by omega⟩
  cases L with
  | nil => exact absurd hL (Nat.lt_irrefl 0)
  | cons a L =>
    cases v with
    | nil =>
      have := hR.1
      simp at this
      omega
    | cons b v =>
      simpa using h

end CSat

end

/-! ## Part 6. The tableau of a single-tape machine on a helix -/

section

open Turing Computability

namespace CSat

open PPoly

/-! ### The sequence generated by the recurrence -/

section rec
variable {V : Type}

/-- The `i`-th cell (in order of creation) of the sequence generated by the
recurrence from the reversed prefix `L0`. -/
def caSeq (F : V → V → V → V → V) (S : ℕ) (dflt : V) (L0 : List V) (i : ℕ) : V :=
  if i ≤ S then L0.getD (S - i) dflt else ((caStep F S dflt)^[i - S] L0).headD dflt

theorem caSeq_getD (F : V → V → V → V → V) (S : ℕ) (dflt : V) (L0 : List V) :
    ∀ (m d : ℕ), d ≤ S + m →
      ((caStep F S dflt)^[m] L0).getD d dflt = caSeq F S dflt L0 (S + m - d) := by
  intro m
  induction m with
  | zero =>
    intro d hd
    have h1 : S + 0 - d ≤ S := by omega
    have h2 : S - (S + 0 - d) = d := by omega
    simp only [caSeq, ite_eq_left h1, h2, Function.iterate_zero, id_eq]
  | succ m ih =>
    intro d hd
    rw [Function.iterate_succ_apply']
    rcases d with _ | d
    · have h1 : ¬ (S + (m + 1) - 0 ≤ S) := by omega
      have h2 : S + (m + 1) - 0 - S = m + 1 := by omega
      simp only [caSeq, ite_eq_right h1, h2]
      rw [Function.iterate_succ_apply']
      rfl
    · have h2 : S + (m + 1) - (d + 1) = S + m - d := by omega
      rw [h2, ← ih d (by omega)]
      rfl

theorem caSeq_succ (F : V → V → V → V → V) (S : ℕ) (dflt : V) (L0 : List V) (hS : 2 ≤ S)
    (m : ℕ) :
    caSeq F S dflt L0 (S + m + 1) =
      F (caSeq F S dflt L0 m) (caSeq F S dflt L0 (m + 1)) (caSeq F S dflt L0 (m + 2))
        (caSeq F S dflt L0 (S + m)) := by
  have h1 : ¬ (S + m + 1 ≤ S) := by omega
  have h2 : S + m + 1 - S = m + 1 := by omega
  have e1 := caSeq_getD F S dflt L0 m S (by omega)
  have e2 := caSeq_getD F S dflt L0 m (S - 1) (by omega)
  have e3 := caSeq_getD F S dflt L0 m (S - 2) (by omega)
  have e4 := caSeq_getD F S dflt L0 m 0 (by omega)
  rw [show S + m - S = m by omega] at e1
  rw [show S + m - (S - 1) = m + 1 by omega] at e2
  rw [show S + m - (S - 2) = m + 2 by omega] at e3
  rw [show S + m - 0 = S + m by omega] at e4
  simp only [caSeq, ite_eq_right h1, h2]
  rw [Function.iterate_succ_apply']
  change F _ _ _ _ = _
  rw [e1, e2, e3, e4]
  simp only [caSeq]

theorem headD_iterate (F : V → V → V → V → V) (S : ℕ) (dflt : V) (L0 : List V) (m : ℕ) :
    ((caStep F S dflt)^[m] L0).headD dflt = caSeq F S dflt L0 (S + m) := by
  have h := caSeq_getD F S dflt L0 m 0 (by omega)
  rw [Nat.sub_zero] at h
  rw [← h]
  cases (caStep F S dflt)^[m] L0 <;> rfl

end rec

section tm
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- The cells of the tableau. -/
def cs (M : TM0.Machine Γ Λ) (accept : Λ → Bool) (zs : List Γ) (S : ℕ) (i : ℕ) :
    TCell Γ Λ × Bool :=
  caSeq (Floc M accept) S ((default, none), false) (pre0 zs S).reverse i

theorem cs_pre (M : TM0.Machine Γ Λ) (accept : Λ → Bool) (zs : List Γ) (S : ℕ) {i : ℕ}
    (hi : i ≤ S) :
    cs M accept zs S i = ((if 3 ≤ i then zs.getD (i - 3) default else default,
      if i = 3 then some default else none), false) := by
  have hlen : (pre0 (Λ := Λ) zs S).length = S + 1 := by simp [pre0]
  simp only [cs, caSeq, ite_eq_left hi]
  rw [List.getD_reverse _ (by omega), hlen, show S + 1 - 1 - (S - i) = i by omega]
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp [pre0]

theorem cs_succ (M : TM0.Machine Γ Λ) (accept : Λ → Bool) (zs : List Γ) (S : ℕ) (hS : 2 ≤ S)
    (m : ℕ) :
    cs M accept zs S (S + m + 1) =
      (loc M (cs M accept zs S m).1 (cs M accept zs S (m + 1)).1 (cs M accept zs S (m + 2)).1,
        (cs M accept zs S (S + m)).2 || hacc M accept (cs M accept zs S (m + 1)).1) :=
  caSeq_succ _ S _ _ hS m

/-! ### The positional run -/

/-- The positional configuration after `t` steps on input `zs`, the head
starting at position `0`. -/
def tcfg (M : TM0.Machine Γ Λ) (zs : List Γ) (t : ℕ) : ACfg Γ Λ :=
  (aStep M)^[t] ⟨default, 0, fun i => (Tape.mk₁ zs).nth i⟩

/-- The tableau cell at position `j` of a positional configuration. -/
def cellOf (d : ACfg Γ Λ) (j : ℤ) : TCell Γ Λ := (d.f j, if d.h = j then some d.q else none)

theorem tcfg_succ (M : TM0.Machine Γ Λ) (zs : List Γ) (t : ℕ) :
    tcfg M zs (t + 1) = aStep M (tcfg M zs t) :=
  Function.iterate_succ_apply' _ _ _

theorem tinit_rel (zs : List Γ) :
    Rel (TM0.init zs : TM0.Cfg Γ Λ) ⟨default, 0, fun i => (Tape.mk₁ zs).nth i⟩ :=
  ⟨rfl, fun i => by
    change _ = (Tape.mk₁ zs).nth (i - 0)
    rw [sub_zero]⟩

theorem tinit_nat (zs : List Γ) (m : ℕ) : (Tape.mk₁ zs).nth (m : ℤ) = zs.getD m default := by
  rw [Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat, ListBlank.nth_mk]
  rfl

theorem tinit_neg (zs : List Γ) (j : ℤ) (hj : j < 0) : (Tape.mk₁ zs).nth j = default := by
  rcases j with m | m
  · exact absurd (Int.natCast_nonneg m) (not_le.mpr hj)
  · rfl

theorem tinit_far (zs : List Γ) (j : ℤ) (hj : j < 0 ∨ (zs.length : ℤ) ≤ j) :
    (Tape.mk₁ zs).nth j = default := by
  rcases lt_or_ge j 0 with h | h
  · exact tinit_neg zs j h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [tinit_nat, List.getD_eq_default]
    omega

omit [Inhabited Γ] in
/-- The local rule. -/
theorem cellOf_aStep (M : TM0.Machine Γ Λ) (d : ACfg Γ Λ) (j : ℤ) :
    cellOf (aStep M d) j = loc M (cellOf d (j - 1)) (cellOf d j) (cellOf d (j + 1)) := by
  obtain ⟨q, h, f⟩ := d
  by_cases h0 : h = j
  · subst h0
    rcases hM : M q (f h) with _ | ⟨q', (dir | b)⟩
    · simp [cellOf, aStep, loc, hM, nextQ, hNew, wSel]
    · cases dir <;> simp [cellOf, aStep, loc, hM, nextQ, hNew, wSel]
    · simp [cellOf, aStep, loc, hM, nextQ, hNew, wSel]
  · by_cases h1 : h = j - 1
    · have h2 : ¬ (h = j + 1) := by omega
      have h3 : j - 1 ≠ j := by omega
      have h4 : ¬ (j - 1 = j + 1) := by omega
      have h8 : ¬ (j - 1 - 1 = j) := by omega
      have h9 : ¬ (j = j - 1) := by omega
      subst h1
      rcases hM : M q (f (j - 1)) with _ | ⟨q', (dir | b)⟩
      · simp [cellOf, aStep, loc, arrive, hM, nextQ, hNew, wSel, h3, h4]
      · cases dir <;> simp [cellOf, aStep, loc, arrive, hM, nextQ, hNew, wSel, h3, h4, h8]
      · simp [cellOf, aStep, loc, arrive, hM, nextQ, hNew, wSel, h3, h4, h9, Function.update]
    · by_cases h2 : h = j + 1
      · have h3 : j + 1 ≠ j := by omega
        have h4 : ¬ (j + 1 = j - 1) := by omega
        have h8 : ¬ (j + 1 + 1 = j) := by omega
        have h9 : ¬ (j = j + 1) := by omega
        subst h2
        rcases hM : M q (f (j + 1)) with _ | ⟨q', (dir | b)⟩
        · simp [cellOf, aStep, loc, arrive, hM, nextQ, hNew, wSel, h3, h4]
        · cases dir <;> simp [cellOf, aStep, loc, arrive, hM, nextQ, hNew, wSel, h3, h4, h8]
        · simp [cellOf, aStep, loc, arrive, hM, nextQ, hNew, wSel, h3, h4, h9, Function.update]
      · have h5 : ¬ (h - 1 = j) := by omega
        have h6 : ¬ (h + 1 = j) := by omega
        have h7 : ¬ (j = h) := fun e => h0 e.symm
        rcases hM : M q (f h) with _ | ⟨q', (dir | b)⟩
        · simp [cellOf, aStep, loc, arrive, hM, nextQ, hNew, wSel, h0, h1, h2]
        · cases dir <;> simp [cellOf, aStep, loc, arrive, hM, nextQ, hNew, wSel, h0, h1, h2, h5, h6]
        · simp [cellOf, aStep, loc, arrive, hM, nextQ, hNew, wSel, h0, h1, h2, h7, Function.update]

omit [Inhabited Γ] in
theorem aStep_f_ne (M : TM0.Machine Γ Λ) (d : ACfg Γ Λ) (j : ℤ) (hj : j ≠ d.h) :
    (aStep M d).f j = d.f j := by
  unfold aStep
  rcases wSel (M d.q (d.f d.h)) with _ | b
  · rfl
  · simp [Function.update, hj]

omit [Inhabited Γ] in
theorem aStep_halted (M : TM0.Machine Γ Λ) (d : ACfg Γ Λ) (h : M d.q (d.f d.h) = none) :
    aStep M d = d := by
  unfold aStep
  rw [h]
  rfl

omit [Inhabited Γ] [Inhabited Λ] in
theorem cellOf_blank (d : ACfg Γ Λ) (j : ℤ) (a : Γ) (h1 : d.h ≠ j) (h2 : d.f j = a) :
    cellOf d j = (a, none) := by
  simp [cellOf, h1, h2]

omit [Inhabited Γ] in
theorem hacc_cellOf (M : TM0.Machine Γ Λ) (accept : Λ → Bool) (d : ACfg Γ Λ) (j : ℤ) :
    hacc M accept (cellOf d j) = true ↔ d.h = j ∧ M d.q (d.f j) = none ∧ accept d.q = true := by
  by_cases h : d.h = j
  · simp [hacc, cellOf, h]
  · simp [hacc, cellOf, h]

/-- The head stays within `[-t, t]` and the tape is unchanged outside. -/
theorem tcfg_inv (M : TM0.Machine Γ Λ) (zs : List Γ) (t : ℕ) :
    -(t : ℤ) ≤ (tcfg M zs t).h ∧ (tcfg M zs t).h ≤ t ∧
      ∀ j : ℤ, (j < -(t : ℤ) ∨ (t : ℤ) < j) → (tcfg M zs t).f j = (Tape.mk₁ zs).nth j := by
  have hb : ∀ t : ℕ, -(t : ℤ) ≤ (tcfg M zs t).h ∧ (tcfg M zs t).h ≤ t := by
    intro t
    have := head_bounds M (⟨default, 0, fun i => (Tape.mk₁ zs).nth i⟩ : ACfg Γ Λ) t
    change (0 : ℤ) - t ≤ (tcfg M zs t).h ∧ (tcfg M zs t).h ≤ (0 : ℤ) + t at this
    omega
  refine ⟨(hb t).1, (hb t).2, ?_⟩
  induction t with
  | zero => intro j _; rfl
  | succ t ih =>
    intro j hj
    have := hb t
    rw [tcfg_succ, aStep_f_ne M _ j (by push_cast at hj; omega)]
    exact ih j (by push_cast at hj; omega)

theorem tcfg_fixed (M : TM0.Machine Γ Λ) (zs : List Γ) (t : ℕ)
    (h : aStep M (tcfg M zs t) = tcfg M zs t) (τ : ℕ) (hτ : t ≤ τ) :
    tcfg M zs τ = tcfg M zs t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hτ
  unfold tcfg
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed h m

/-- Far from the origin, every cell of every configuration is blank and
headless. -/
theorem cellOf_far (M : TM0.Machine Γ Λ) (zs : List Γ) (T n : ℕ) (hn : n ≤ T)
    (hfix : aStep M (tcfg M zs n) = tcfg M zs n) (τ : ℕ) (j : ℤ)
    (hj : j < -(T : ℤ) ∨ ((T : ℤ) < j ∧ (zs.length : ℤ) ≤ j)) :
    cellOf (tcfg M zs τ) j = (default, none) := by
  obtain ⟨τ', hτ', he⟩ : ∃ τ', τ' ≤ T ∧ tcfg M zs τ = tcfg M zs τ' := by
    rcases le_or_gt τ n with h | h
    · exact ⟨τ, by omega, rfl⟩
    · exact ⟨n, hn, tcfg_fixed M zs n hfix τ h.le⟩
  rw [he]
  obtain ⟨h1, h2, h3⟩ := tcfg_inv M zs τ'
  refine cellOf_blank _ _ _ (by omega) ?_
  rw [h3 j (by omega)]
  exact tinit_far zs j (by omega)

theorem cellOf_one (M : TM0.Machine Γ Λ) (zs : List Γ) (j : ℤ) (hj : j ≤ -3) :
    cellOf (tcfg M zs 1) j = (default, none) := by
  obtain ⟨h1, h2, h3⟩ := tcfg_inv M zs 1
  refine cellOf_blank _ _ _ (by omega) ?_
  rw [h3 j (by omega)]
  exact tinit_far zs j (by omega)

/-- Helix indexing: cell `i` with `i + T = t * S + r`, `r < S`, is the cell
at position `r - T - 3` of the configuration at time `t`. -/
theorem cs_cell (M : TM0.Machine Γ Λ) (accept : Λ → Bool) (zs : List Γ) (T S n : ℕ)
    (hn : n ≤ T) (hfix : aStep M (tcfg M zs n) = tcfg M zs n)
    (hS : zs.length + 2 * T + 10 ≤ S) :
    ∀ (i t r : ℕ), r < S → i + T = t * S + r →
      (cs M accept zs S i).1 = cellOf (tcfg M zs t) ((r : ℤ) - T - 3) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro t r hr hi
    by_cases hiS : i ≤ S
    · rw [cs_pre M accept zs S hiS]
      rcases t with _ | _ | t
      · rw [Nat.zero_mul] at hi
        have hj : ((r : ℤ) - T - 3) = (i : ℤ) - 3 := by omega
        rw [hj]
        change _ = ((Tape.mk₁ zs).nth ((i : ℤ) - 3), if (0 : ℤ) = (i : ℤ) - 3 then some default else none)
        by_cases h3 : 3 ≤ i
        · rw [show (i : ℤ) - 3 = ((i - 3 : ℕ) : ℤ) by omega, tinit_nat, ite_eq_left h3]
          by_cases h4 : i = 3
          · subst h4; simp
          · have : ¬ ((0 : ℤ) = ((i - 3 : ℕ) : ℤ)) := by omega
            simp [h4, this]
        · rw [tinit_neg zs _ (by omega), ite_eq_right h3]
          have h4 : ¬ (i = 3) := by omega
          have : ¬ ((0 : ℤ) = (i : ℤ) - 3) := by omega
          simp [h4, this]
      · rw [Nat.zero_add, Nat.one_mul] at hi
        rw [cellOf_one M zs _ (by omega)]
        have h3 : 3 ≤ i := by omega
        have h4 : ¬ (i = 3) := by omega
        rw [ite_eq_left h3, ite_eq_right h4, List.getD_eq_default _ _ (by omega)]
      · rw [Nat.succ_mul, Nat.succ_mul] at hi
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, i = S + m + 1 := ⟨i - S - 1, by omega⟩
      rw [cs_succ M accept zs S (by omega) m]
      change loc M _ _ _ = _
      rcases t with _ | t
      · rw [Nat.zero_mul] at hi
        omega
      rw [Nat.succ_mul] at hi
      have hmid := ih (m + 1) (by omega) t r hr (by omega)
      have hl : (cs M accept zs S m).1 = cellOf (tcfg M zs t) ((r : ℤ) - T - 3 - 1) := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0
          rcases t with _ | t
          · rw [Nat.zero_mul] at hi
            omega
          rw [Nat.succ_mul] at hi
          rw [ih m (by omega) t (S - 1) (by omega) (by omega),
            cellOf_far M zs T n hn hfix _ _ (by omega),
            cellOf_far M zs T n hn hfix _ _ (by omega)]
        · rw [ih m (by omega) t (r - 1) (by omega) (by omega)]
          congr 1
          omega
      have hrt : (cs M accept zs S (m + 2)).1 = cellOf (tcfg M zs t) ((r : ℤ) - T - 3 + 1) := by
        by_cases h0 : r + 1 < S
        · rw [ih (m + 2) (by omega) t (r + 1) h0 (by omega)]
          congr 1
          omega
        · rw [ih (m + 2) (by omega) (t + 1) 0 (by omega) (by rw [Nat.succ_mul]; omega),
            cellOf_far M zs T n hn hfix _ _ (by omega),
            cellOf_far M zs T n hn hfix _ _ (by omega)]
      rw [hl, hmid, hrt, tcfg_succ, cellOf_aStep]

/-- The flag of a cell: an accepting halted head was seen at least `S`
cells earlier. -/
theorem cs_flag (M : TM0.Machine Γ Λ) (accept : Λ → Bool) (zs : List Γ) (S : ℕ) (hS : 2 ≤ S) :
    ∀ m : ℕ, (cs M accept zs S (S + m)).2 = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ m ∧ hacc M accept (cs M accept zs S i).1 = true := by
  intro m
  induction m with
  | zero =>
    rw [Nat.add_zero, cs_pre M accept zs S le_rfl]
    constructor
    · intro h
      cases h
    · rintro ⟨i, h1, h2, -⟩
      omega
  | succ m ih =>
    rw [← Nat.add_assoc, cs_succ M accept zs S hS m]
    change ((cs M accept zs S (S + m)).2 || hacc M accept (cs M accept zs S (m + 1)).1) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, h1, h2, h3⟩ | h)
      · exact ⟨i, h1, by omega, h3⟩
      · exact ⟨m + 1, by omega, le_rfl, h⟩
    · rintro ⟨i, h1, h2, h3⟩
      by_cases h4 : i = m + 1
      · subst h4
        exact Or.inr h3
      · exact Or.inl ⟨i, h1, by omega, h3⟩

theorem tableau_acc {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (accept : Λ → Bool)
    (zs : List Γ) (T S N n : ℕ) (c : TM0.Cfg Γ Λ) (hn : n ≤ T)
    (hrun : (flip bind (TM0.step M))^[n] (some (TM0.init zs)) = some c)
    (hhalt : TM0.step M c = none)
    (hS : zs.length + 2 * T + 10 ≤ S) (hN : (T + 2) * S ≤ N) :
    (((caStep (Floc M accept) S ((default, none), false))^[N] (pre0 zs S).reverse).headD
      ((default, none), false)).2 = accept c.q := by
  have hrel : Rel c (tcfg M zs n) := rel_iterate M n _ c _ (tinit_rel zs) hrun
  have hfix : aStep M (tcfg M zs n) = tcfg M zs n := rel_halt M hrel hhalt
  have hq : (tcfg M zs n).q = c.q := hrel.1
  have hnone : M (tcfg M zs n).q ((tcfg M zs n).f (tcfg M zs n).h) = none := by
    rw [hrel.head, hq]
    obtain ⟨q, Tp⟩ := c
    simpa [TM0.step] using hhalt
  rw [headD_iterate]
  change (cs M accept zs S (S + N)).2 = accept c.q
  rw [Bool.eq_iff_iff, cs_flag M accept zs S (by omega) N]
  constructor
  · rintro ⟨i, -, -, h3⟩
    have hdm : i + T = (i + T) / S * S + (i + T) % S := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod _ _).symm
    rw [cs_cell M accept zs T S n hn hfix hS i _ _ (Nat.mod_lt _ (by omega)) hdm,
      hacc_cellOf] at h3
    obtain ⟨h4, h5, h6⟩ := h3
    rw [← h4] at h5
    have e1 := tcfg_fixed M zs _ (aStep_halted M _ h5) (max ((i + T) / S) n) (le_max_left _ _)
    have e2 := tcfg_fixed M zs n hfix (max ((i + T) / S) n) (le_max_right _ _)
    rw [← hq, ← e2, e1]
    exact h6
  · intro hacc'
    obtain ⟨h1, h2, -⟩ := tcfg_inv M zs n
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = (tcfg M zs n).h + T + 3 :=
      ⟨((tcfg M zs n).h + T + 3).toNat, by omega⟩
    have hnS : n * S ≤ T * S := Nat.mul_le_mul_right S hn
    rw [Nat.add_mul] at hN
    have hnn : n ≤ n * S := Nat.le_mul_of_pos_right n (by omega)
    refine ⟨n * S + r - T, by omega, by omega, ?_⟩
    rw [cs_cell M accept zs T S n hn hfix hS _ n r (by omega) (by omega), hacc_cellOf]
    have hj : (r : ℤ) - T - 3 = (tcfg M zs n).h := by omega
    rw [hj]
    exact ⟨rfl, hnone, by rw [hq]; exact hacc'⟩

end tm

end CSat

end

/-! ## Part 7. NP with certificates of exact length -/

section

open Turing Computability Universal

namespace CSat

/-- Decode a certificate written as (presence bit, value bit) pairs; stops at the
first `false` presence bit or at the end. -/
def unpair : List Bool → List Bool
  | true :: v :: r => v :: unpair r
  | _ => []

theorem unpair_length : ∀ d : List Bool, 2 * (unpair d).length ≤ d.length
  | [] => by simp [unpair]
  | [_] => by simp [unpair]
  | false :: _ :: _ => by simp [unpair]
  | true :: v :: r => by
    have := unpair_length r
    simp only [unpair, List.length_cons]
    omega

theorem unpair_replicate_false (k : ℕ) : unpair (List.replicate k false) = [] := by
  cases k <;> simp [unpair, List.replicate_succ]

theorem unpair_pad (c : List Bool) (k : ℕ) :
    unpair (c.flatMap (fun b => [true, b]) ++ List.replicate k false) = c := by
  induction c with
  | nil => simpa using unpair_replicate_false k
  | cons b c ih =>
    rw [List.flatMap_cons]
    exact congrArg (b :: ·) ih

theorem pad_length (c : List Bool) (k : ℕ) :
    (c.flatMap (fun b => [true, b]) ++ List.replicate k false).length = 2 * c.length + k := by
  induction c with
  | nil => simp
  | cons b c ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

/-- Transducer for `unpair` on encoded pairs. State: `some true` expects a presence
bit, `some false` expects a value bit, `none` is stopped. -/
def unpδ : Option Bool → Bool ⊕ Bool → Option Bool × List (Bool ⊕ Bool)
  | s, Sum.inl b => (s, [Sum.inl b])
  | some true, Sum.inr b => (if b then some false else none, [])
  | some false, Sum.inr v => (some true, [Sum.inr v])
  | none, Sum.inr _ => (none, [])

/-- End-of-input output of the `unpair` transducer. -/
def unpFin : Option Bool → List (Bool ⊕ Bool) := fun _ => []

theorem unp_none (d : List Bool) : trRun unpδ unpFin none (d.map Sum.inr) = [] := by
  induction d with
  | nil => rfl
  | cons b d ih =>
    show [] ++ trRun unpδ unpFin none (d.map Sum.inr) = []
    rw [ih]; rfl

theorem unp_cert : ∀ d : List Bool,
    trRun unpδ unpFin (some true) (d.map Sum.inr) = (unpair d).map Sum.inr
  | [] => rfl
  | [true] => rfl
  | [false] => rfl
  | false :: v :: r => by
    show [] ++ trRun unpδ unpFin none ((v :: r).map Sum.inr) = _
    rw [unp_none]; rfl
  | true :: v :: r => by
    show [] ++ ([Sum.inr v] ++ trRun unpδ unpFin (some true) (r.map Sum.inr)) = _
    rw [unp_cert r]; rfl

theorem unp_enc (x d : List Bool) :
    trRun unpδ unpFin (some true) (encodePair (x, d)) = encodePair (x, unpair d) := by
  unfold encodePair
  induction x with
  | nil => simpa using unp_cert d
  | cons b x ih =>
    show [Sum.inl b] ++ trRun unpδ unpFin (some true) (x.map Sum.inl ++ d.map Sum.inr) = _
    rw [ih]; rfl

theorem unp_outputs (a : List Bool × List Bool) :
    Nonempty (TM2OutputsInTime (transducerComputable encodePair unpδ unpFin (some true)).tm
      (List.map (Equiv.refl (Bool ⊕ Bool)).invFun (encodePair a))
      (some (List.map (Equiv.refl (Bool ⊕ Bool)).invFun (encodePair (a.1, unpair a.2))))
      ((transducerComputable encodePair unpδ unpFin (some true)).time.eval
        (encodePair a).length)) := by
  have h := (transducerComputable encodePair unpδ unpFin (some true)).outputsFun a
  have e : trRun unpδ unpFin (some true) (encodePair a) = encodePair (a.1, unpair a.2) :=
    unp_enc a.1 a.2
  rw [← e]
  exact ⟨h⟩

/-- The map `(x, d) ↦ (x, unpair d)` is polynomial-time on encoded pairs. -/
noncomputable def unpComputable :
    TM2ComputableInPolyTime encodePair encodePair
      (fun a : List Bool × List Bool => (a.1, unpair a.2)) where
  tm := (transducerComputable encodePair unpδ unpFin (some true)).tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := (transducerComputable encodePair unpδ unpFin (some true)).time
  outputsFun a := (unp_outputs a).some

/-- Every NP language has a single-tape verifier with certificates of exact
length `2 * p(|x|)`. -/
theorem inNP_exact {A : Language Bool} (h : InNP A) :
    ∃ (V : List Bool × List Bool → Bool) (p : Polynomial ℕ),
      SingleTapePolyTime encodePair V ∧
      ∀ x, x ∈ A ↔ ∃ d : List Bool, d.length = 2 * p.eval x.length ∧ V (x, d) = true := by
  obtain ⟨verify, p, ⟨hv⟩, hA⟩ := h
  refine ⟨verify ∘ (fun a : List Bool × List Bool => (a.1, unpair a.2)), p,
    singleTape_of_tm2 _ _ ⟨compComputableInPolyTime unpComputable hv⟩, fun x => ?_⟩
  rw [hA x]
  constructor
  · rintro ⟨c, hc, hvc⟩
    refine ⟨c.flatMap (fun b => [true, b]) ++
      List.replicate (2 * (p.eval x.length - c.length)) false, ?_, ?_⟩
    · rw [pad_length]; omega
    · show verify (x, unpair _) = true
      rw [unpair_pad]; exact hvc
  · rintro ⟨d, hd, hvd⟩
    refine ⟨unpair d, ?_, hvd⟩
    have := unpair_length d
    omega

end CSat

end

/-! ## Part 8. The reversal and repeat machines -/

section

open Turing Computability

namespace CSat

open StateTransition Function SingleTapeToStack

/-! ## Two-stack machines: draining and reversing -/

/-- An input and an output stack. -/
inductive IOStk
  | inp | out
  deriving DecidableEq

instance : Fintype IOStk :=
  ⟨{.inp, .out}, fun k => by cases k <;> simp⟩

/-- Stack alphabets of a two-stack machine. -/
abbrev IOΓ (G B : Type) : IOStk → Type
  | .inp => G
  | .out => B

/-- The two stacks, given their contents. -/
def ioStk {G B : Type} (i : List G) (o : List B) : ∀ k, List (IOΓ G B k)
  | .inp => i
  | .out => o

theorem io_upd_inp {G B : Type} (i i' : List G) (o : List B) :
    update (ioStk i o) .inp i' = ioStk i' o := by
  funext k; cases k <;> simp [ioStk]

theorem io_upd_out {G B : Type} (i : List G) (o o' : List B) :
    update (ioStk i o) .out o' = ioStk i o' := by
  funext k; cases k <;> simp [ioStk]

/-! ### Draining the input (the constant function `[]`) -/

/-- Pop the input until it is empty. -/
def drainProg (G B : Type) : Unit → TM2.Stmt (IOΓ G B) Unit Bool :=
  fun _ => .pop .inp (fun _ o => o.isSome) (.branch (fun s => s) (.goto fun _ => ()) .halt)

/-- The draining machine. -/
noncomputable def drainMachine (G B : Type) [Fintype G] : FinTM2 where
  K := IOStk
  k₀ := .inp
  k₁ := .out
  Γ := IOΓ G B
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype G)
  m := drainProg G B

theorem drain_step_cons {G B : Type} (s : Bool) (c : G) (i : List G) (o : List B) :
    TM2.step (drainProg G B) ⟨some (), s, ioStk (c :: i) o⟩ =
      some ⟨some (), true, ioStk i o⟩ := by
  simp [drainProg, ioStk, io_upd_inp]

theorem drain_step_nil {G B : Type} (s : Bool) (o : List B) :
    TM2.step (drainProg G B) ⟨some (), s, ioStk ([] : List G) o⟩ =
      some ⟨none, false, ioStk [] o⟩ := by
  simp [drainProg, ioStk, io_upd_inp]

theorem drain_loop {G B : Type} (o : List B) (l : List G) :
    ∀ s : Bool, ∃ s',
      Reach (TM2.step (drainProg G B)) l.length
        ⟨some (), s, ioStk l o⟩ ⟨some (), s', ioStk [] o⟩ := by
  induction l with
  | nil => exact fun s => ⟨s, Reach.refl _ _⟩
  | cons c l ih =>
    intro s
    obtain ⟨s', h⟩ := ih true
    exact ⟨s', Reach.head (drain_step_cons s c l o) h⟩

theorem drain_initList {G B : Type} [Fintype G] (l : List G) :
    initList (drainMachine G B) l = ⟨some (), false, ioStk l []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem drain_haltList {G B : Type} [Fintype G] (out : List B) :
    haltList (drainMachine G B) out = ⟨none, false, ioStk [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem drain_reach {G B : Type} (y : List G) :
    Reach (TM2.step (drainProg G B)) (y.length + 1)
      ⟨some (), false, ioStk y ([] : List B)⟩ ⟨none, false, ioStk [] []⟩ := by
  obtain ⟨s₁, h₁⟩ := drain_loop ([] : List B) y false
  have t₁ := drain_step_nil (G := G) s₁ ([] : List B)
  exact h₁.trans (Reach.single t₁)

theorem drain_run {G B : Type} [Fintype G] (y : List G) :
    ∃ m ≤ y.length + 1,
      (flip bind (drainMachine G B).step)^[m] (some (initList (drainMachine G B) y)) =
        some (haltList (drainMachine G B) []) :=
  ⟨_, le_rfl, (congrArg (fun c => (flip bind (drainMachine G B).step)^[y.length + 1] (some c))
    (drain_initList (B := B) y)).trans (Eq.trans (drain_reach (B := B) y)
      (congrArg some (drain_haltList (G := G) ([] : List B)).symm))⟩

theorem lin_time_eval (N : ℕ) :
    (Polynomial.X + Polynomial.C 1 : Polynomial ℕ).eval N = N + 1 := by
  simp

/-- The constant function `[]` is computable in polynomial time. -/
theorem drainComputable (G B : Type) [Fintype G] :
    Nonempty (TM2ComputableInPolyTime (id : List G → List G) (id : List B → List B)
      (fun _ => [])) := by
  refine ⟨{
    tm := drainMachine G B
    inputAlphabet := Equiv.refl G
    outputAlphabet := Equiv.refl B
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun y => ?_ }⟩
  have h : Nonempty (TM2OutputsInTime (drainMachine G B) y (some ([] : List B))
      (y.length + 1)) := by
    obtain ⟨m, hm, hm'⟩ := drain_run (B := B) y
    exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
  have e1 : List.map (Equiv.refl G).invFun (id y) = y := by simp
  have e2 : List.map (Equiv.refl B).invFun (id ([] : List B)) = [] := by simp
  rw [lin_time_eval]
  exact e1.symm ▸ e2.symm ▸ h.some

/-! ### Reversal -/

/-- Pop the input, push the output. The internal state is the last letter read. -/
def revProg {A : Type} (d : A) : Unit → TM2.Stmt (IOΓ A A) Unit (Option A) :=
  fun _ => .pop .inp (fun _ o => o)
    (.branch (fun s => s.isNone) .halt (.push .out (fun s => s.getD d) (.goto fun _ => ())))

/-- The reversing machine. -/
noncomputable def revMachine {A : Type} [Fintype A] (d : A) : FinTM2 where
  K := IOStk
  k₀ := .inp
  k₁ := .out
  Γ := IOΓ A A
  Λ := Unit
  main := ()
  σ := Option A
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := revProg d

theorem rev_step_cons {A : Type} (d : A) (s : Option A) (c : A) (i o : List A) :
    TM2.step (revProg d) ⟨some (), s, ioStk (c :: i) o⟩ =
      some ⟨some (), some c, ioStk i (c :: o)⟩ := by
  simp [revProg, ioStk, io_upd_inp, io_upd_out]

theorem rev_step_nil {A : Type} (d : A) (s : Option A) (o : List A) :
    TM2.step (revProg d) ⟨some (), s, ioStk [] o⟩ =
      some ⟨none, none, ioStk [] o⟩ := by
  simp [revProg, ioStk, io_upd_inp]

theorem rev_loop {A : Type} (d : A) (l : List A) :
    ∀ (s : Option A) (o : List A), ∃ s',
      Reach (TM2.step (revProg d)) l.length
        ⟨some (), s, ioStk l o⟩ ⟨some (), s', ioStk [] (l.reverse ++ o)⟩ := by
  induction l with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c l ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (c :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (rev_step_cons d s c l o) h
    simpa using h'

theorem rev_initList {A : Type} [Fintype A] (d : A) (l : List A) :
    initList (revMachine d) l = ⟨some (), none, ioStk l []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem rev_haltList {A : Type} [Fintype A] (d : A) (out : List A) :
    haltList (revMachine d) out = ⟨none, none, ioStk [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem rev_run {A : Type} [Fintype A] (d : A) (y : List A) :
    ∃ m ≤ y.length + 1,
      (flip bind (revMachine d).step)^[m] (some (initList (revMachine d) y)) =
        some (haltList (revMachine d) y.reverse) := by
  rw [rev_initList, rev_haltList]
  obtain ⟨s₁, h₁⟩ := rev_loop d y none []
  rw [List.append_nil] at h₁
  have t₁ := rev_step_nil d s₁ y.reverse
  have key := h₁.trans (Reach.single t₁)
  have key' : (flip bind (TM2.step (revProg d)))^[_] (some _) = some _ := key
  exact ⟨_, le_rfl, key'⟩

/-- List reversal is computable in polynomial time. -/
theorem revComputable (A : Type) [Fintype A] :
    Nonempty (TM2ComputableInPolyTime (id : List A → List A) (id : List A → List A)
      List.reverse) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨d⟩⟩
  · have e : (List.reverse : List A → List A) = fun _ => [] := by
      funext l
      exact Subsingleton.elim _ _
    rw [e]
    exact drainComputable A A
  · refine ⟨{
      tm := revMachine d
      inputAlphabet := Equiv.refl A
      outputAlphabet := Equiv.refl A
      time := Polynomial.X + Polynomial.C 1
      outputsFun := fun y => ?_ }⟩
    have h : Nonempty (TM2OutputsInTime (revMachine d) y (some y.reverse)
        (y.length + 1)) := by
      obtain ⟨m, hm, hm'⟩ := rev_run d y
      exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
    have e1 : List.map (Equiv.refl A).invFun (id y) = y := by simp
    have e2 : List.map (Equiv.refl A).invFun (id y.reverse) = y.reverse := by simp
    rw [lin_time_eval]
    exact e1.symm ▸ e2.symm ▸ h.some

/-! ## Repeating a word once per mark -/

/-- The five stacks of the repetition machine. -/
inductive RepStk
  | inp | cnt | v1 | v2 | out
  deriving DecidableEq

instance : Fintype RepStk :=
  ⟨{.inp, .cnt, .v1, .v2, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the repetition machine. -/
inductive RepLbl
  | rd | outer | fwd | bwd | fin
  deriving DecidableEq

instance : Fintype RepLbl :=
  ⟨{.rd, .outer, .fwd, .bwd, .fin}, fun k => by cases k <;> simp⟩

/-- Stack alphabets of the repetition machine. -/
abbrev RepΓ (A : Type) : RepStk → Type
  | .inp => Option A
  | .cnt => Unit
  | .v1 => A
  | .v2 => A
  | .out => A

/-- Is the last symbol read a mark? -/
def repIsMark {A : Type} : Option (Option A) → Bool
  | some none => true
  | _ => false

/-- The letter held in the internal state (`d` if there is none). -/
def repLetter {A : Type} (d : A) : Option (Option A) → A
  | some (some a) => a
  | _ => d

/-- The program. The internal state is the last symbol read (if any). -/
def repProg {A : Type} (d : A) :
    RepLbl → TM2.Stmt (RepΓ A) RepLbl (Option (Option A))
  | .rd =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .outer)
        (.branch (fun s => repIsMark s)
          (.push .cnt (fun _ => ()) (.goto fun _ => .rd))
          (.push .v1 (fun s => repLetter d s) (.goto fun _ => .rd))))
  | .outer =>
    .pop .cnt (fun _ o => o.map fun _ => none)
      (.branch (fun s => s.isNone) (.goto fun _ => .fin) (.goto fun _ => .fwd))
  | .fwd =>
    .pop .v1 (fun _ o => o.map some)
      (.branch (fun s => s.isNone) (.goto fun _ => .bwd)
        (.push .v2 (fun s => repLetter d s)
          (.push .out (fun s => repLetter d s) (.goto fun _ => .fwd))))
  | .bwd =>
    .pop .v2 (fun _ o => o.map some)
      (.branch (fun s => s.isNone) (.goto fun _ => .outer)
        (.push .v1 (fun s => repLetter d s) (.goto fun _ => .bwd)))
  | .fin =>
    .pop .v1 (fun _ o => o.map some)
      (.branch (fun s => s.isNone) .halt (.goto fun _ => .fin))

/-- The repetition machine. -/
noncomputable def repMachine {A : Type} [Fintype A] (d : A) : FinTM2 where
  K := RepStk
  k₀ := .inp
  k₁ := .out
  Γ := RepΓ A
  Λ := RepLbl
  main := .rd
  σ := Option (Option A)
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Option A))
  m := repProg d

/-- The five stacks, given their contents. -/
def repStk {A : Type} (i : List (Option A)) (c : List Unit) (x y o : List A) :
    ∀ k, List (RepΓ A k)
  | .inp => i
  | .cnt => c
  | .v1 => x
  | .v2 => y
  | .out => o

section RepUpd

variable {A : Type} (i i' : List (Option A)) (c c' : List Unit) (x x' y y' o o' : List A)

theorem rep_upd_inp : update (repStk i c x y o) .inp i' = repStk i' c x y o := by
  funext k; cases k <;> simp [repStk]

theorem rep_upd_cnt : update (repStk i c x y o) .cnt c' = repStk i c' x y o := by
  funext k; cases k <;> simp [repStk]

theorem rep_upd_v1 : update (repStk i c x y o) .v1 x' = repStk i c x' y o := by
  funext k; cases k <;> simp [repStk]

theorem rep_upd_v2 : update (repStk i c x y o) .v2 y' = repStk i c x y' o := by
  funext k; cases k <;> simp [repStk]

theorem rep_upd_out : update (repStk i c x y o) .out o' = repStk i c x y o' := by
  funext k; cases k <;> simp [repStk]

end RepUpd

/-! #### Single steps -/

section RepSteps

variable {A : Type} (d : A) (s : Option (Option A)) (i : List (Option A)) (c : List Unit)
  (x y o : List A)

theorem rep_step_rd_mark :
    TM2.step (repProg d) ⟨some .rd, s, repStk (none :: i) c x y o⟩ =
      some ⟨some .rd, some none, repStk i (() :: c) x y o⟩ := by
  simp [repProg, repStk, rep_upd_inp, rep_upd_cnt, repIsMark]

theorem rep_step_rd_letter (a : A) :
    TM2.step (repProg d) ⟨some .rd, s, repStk (some a :: i) c x y o⟩ =
      some ⟨some .rd, some (some a), repStk i c (a :: x) y o⟩ := by
  simp [repProg, repStk, rep_upd_inp, rep_upd_v1, repIsMark, repLetter]

theorem rep_step_rd_nil :
    TM2.step (repProg d) ⟨some .rd, s, repStk [] c x y o⟩ =
      some ⟨some .outer, none, repStk [] c x y o⟩ := by
  simp [repProg, repStk, rep_upd_inp]

theorem rep_step_outer_cons (u : Unit) :
    TM2.step (repProg d) ⟨some .outer, s, repStk i (u :: c) x y o⟩ =
      some ⟨some .fwd, some none, repStk i c x y o⟩ := by
  simp [repProg, repStk, rep_upd_cnt]

theorem rep_step_outer_nil :
    TM2.step (repProg d) ⟨some .outer, s, repStk i [] x y o⟩ =
      some ⟨some .fin, none, repStk i [] x y o⟩ := by
  simp [repProg, repStk, rep_upd_cnt]

theorem rep_step_fwd_cons (a : A) :
    TM2.step (repProg d) ⟨some .fwd, s, repStk i c (a :: x) y o⟩ =
      some ⟨some .fwd, some (some a), repStk i c x (a :: y) (a :: o)⟩ := by
  simp [repProg, repStk, rep_upd_v1, rep_upd_v2, rep_upd_out, repLetter]

theorem rep_step_fwd_nil :
    TM2.step (repProg d) ⟨some .fwd, s, repStk i c [] y o⟩ =
      some ⟨some .bwd, none, repStk i c [] y o⟩ := by
  simp [repProg, repStk, rep_upd_v1]

theorem rep_step_bwd_cons (a : A) :
    TM2.step (repProg d) ⟨some .bwd, s, repStk i c x (a :: y) o⟩ =
      some ⟨some .bwd, some (some a), repStk i c (a :: x) y o⟩ := by
  simp [repProg, repStk, rep_upd_v1, rep_upd_v2, repLetter]

theorem rep_step_bwd_nil :
    TM2.step (repProg d) ⟨some .bwd, s, repStk i c x [] o⟩ =
      some ⟨some .outer, none, repStk i c x [] o⟩ := by
  simp [repProg, repStk, rep_upd_v2]

theorem rep_step_fin_cons (a : A) :
    TM2.step (repProg d) ⟨some .fin, s, repStk i c (a :: x) y o⟩ =
      some ⟨some .fin, some (some a), repStk i c x y o⟩ := by
  simp [repProg, repStk, rep_upd_v1]

theorem rep_step_fin_nil :
    TM2.step (repProg d) ⟨some .fin, s, repStk i c [] y o⟩ =
      some ⟨none, none, repStk i c [] y o⟩ := by
  simp [repProg, repStk, rep_upd_v1]

end RepSteps

/-! #### Loops -/

/-- Number of marks. -/
def repCount {A : Type} : List (Option A) → ℕ
  | [] => 0
  | none :: l => repCount l + 1
  | some _ :: l => repCount l

/-- The letters. -/
def repWord {A : Type} : List (Option A) → List A
  | [] => []
  | none :: l => repWord l
  | some a :: l => a :: repWord l

theorem repCount_eq {A : Type} (z : List (Option A)) :
    repCount z = z.countP Option.isNone := by
  induction z with
  | nil => rfl
  | cons a l ih => cases a <;> simp [repCount, ih]

theorem repWord_eq {A : Type} (z : List (Option A)) : repWord z = z.filterMap id := by
  induction z with
  | nil => rfl
  | cons a l ih => cases a <;> simp [repWord, ih]

theorem rep_len {A : Type} (z : List (Option A)) :
    z.length = repCount z + (repWord z).length := by
  induction z with
  | nil => rfl
  | cons a l ih => cases a <;> simp [repCount, repWord, ih] <;> omega

theorem repFun_eq {A : Type} (z : List (Option A)) :
    repFun z = (List.replicate (repCount z) (repWord z)).flatten := by
  rw [repCount_eq, repWord_eq]; rfl

theorem rep_rd_loop {A : Type} (d : A) (y o : List A) (z : List (Option A)) :
    ∀ (s : Option (Option A)) (c : List Unit) (x : List A), ∃ s',
      Reach (TM2.step (repProg d)) z.length
        ⟨some .rd, s, repStk z c x y o⟩
        ⟨some .rd, s', repStk [] (List.replicate (repCount z) () ++ c)
          ((repWord z).reverse ++ x) y o⟩ := by
  induction z with
  | nil => exact fun s c x => ⟨s, Reach.refl _ _⟩
  | cons a z ih =>
    intro s c x
    cases a with
    | none =>
      obtain ⟨s', h⟩ := ih (some none) (() :: c) x
      refine ⟨s', ?_⟩
      have h' := Reach.head (rep_step_rd_mark d s z c x y o) h
      have e : List.replicate (repCount z) () ++ () :: c =
          List.replicate (repCount z + 1) () ++ c := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [e] at h'
      exact h'
    | some a =>
      obtain ⟨s', h⟩ := ih (some (some a)) c (a :: x)
      refine ⟨s', ?_⟩
      have h' := Reach.head (rep_step_rd_letter d s z c x y o a) h
      simpa [repCount, repWord] using h'

theorem rep_fwd_loop {A : Type} (d : A) (i : List (Option A)) (c : List Unit) (t : List A) :
    ∀ (s : Option (Option A)) (y o : List A), ∃ s',
      Reach (TM2.step (repProg d)) t.length
        ⟨some .fwd, s, repStk i c t y o⟩
        ⟨some .fwd, s', repStk i c [] (t.reverse ++ y) (t.reverse ++ o)⟩ := by
  induction t with
  | nil => exact fun s y o => ⟨s, Reach.refl _ _⟩
  | cons a t ih =>
    intro s y o
    obtain ⟨s', h⟩ := ih (some (some a)) (a :: y) (a :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (rep_step_fwd_cons d s i c t y o a) h
    simpa using h'

theorem rep_bwd_loop {A : Type} (d : A) (i : List (Option A)) (c : List Unit) (o : List A)
    (t : List A) :
    ∀ (s : Option (Option A)) (x : List A), ∃ s',
      Reach (TM2.step (repProg d)) t.length
        ⟨some .bwd, s, repStk i c x t o⟩
        ⟨some .bwd, s', repStk i c (t.reverse ++ x) [] o⟩ := by
  induction t with
  | nil => exact fun s x => ⟨s, Reach.refl _ _⟩
  | cons a t ih =>
    intro s x
    obtain ⟨s', h⟩ := ih (some (some a)) (a :: x)
    refine ⟨s', ?_⟩
    have h' := Reach.head (rep_step_bwd_cons d s i c x t o a) h
    simpa using h'

/-- One round of the outer loop. -/
theorem rep_round {A : Type} (d : A) (s : Option (Option A)) (i : List (Option A))
    (c : List Unit) (t o : List A) (u : Unit) :
    ∃ s', Reach (TM2.step (repProg d)) (2 * t.length + 3)
      ⟨some .outer, s, repStk i (u :: c) t [] o⟩
      ⟨some .outer, s', repStk i c t [] (t.reverse ++ o)⟩ := by
  have s₁ := rep_step_outer_cons d s i c t [] o u
  obtain ⟨s₂, h₂⟩ := rep_fwd_loop d i c t (some none) [] o
  rw [List.append_nil] at h₂
  have s₃ := rep_step_fwd_nil d s₂ i c t.reverse (t.reverse ++ o)
  obtain ⟨s₄, h₄⟩ := rep_bwd_loop d i c (t.reverse ++ o) t.reverse none []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₄
  have s₅ := rep_step_bwd_nil d s₄ i c t (t.reverse ++ o)
  have key := ((((Reach.single s₁).trans h₂).trans (Reach.single s₃)).trans h₄).trans
    (Reach.single s₅)
  have e : 1 + t.length + 1 + t.length + 1 = 2 * t.length + 3 := by omega
  rw [e] at key
  exact ⟨none, key⟩

theorem rep_outer_loop {A : Type} (d : A) (i : List (Option A)) (t : List A) (n : ℕ) :
    ∀ (s : Option (Option A)) (o : List A), ∃ s',
      Reach (TM2.step (repProg d)) (n * (2 * t.length + 3))
        ⟨some .outer, s, repStk i (List.replicate n ()) t [] o⟩
        ⟨some .outer, s', repStk i [] t []
          ((List.replicate n t.reverse).flatten ++ o)⟩ := by
  induction n with
  | zero =>
    intro s o
    refine ⟨s, ?_⟩
    simpa using Reach.refl (TM2.step (repProg d))
      (⟨some .outer, s, repStk i [] t [] o⟩ : TM2.Cfg _ _ _)
  | succ n ih =>
    intro s o
    obtain ⟨s₁, h₁⟩ := rep_round d s i (List.replicate n ()) t o ()
    obtain ⟨s₂, h₂⟩ := ih s₁ (t.reverse ++ o)
    refine ⟨s₂, ?_⟩
    have key := h₁.trans h₂
    have e₁ : 2 * t.length + 3 + n * (2 * t.length + 3) = (n + 1) * (2 * t.length + 3) := by
      ring
    have e₂ : (List.replicate n t.reverse).flatten ++ (t.reverse ++ o) =
        (List.replicate (n + 1) t.reverse).flatten ++ o := by
      rw [List.replicate_succ', List.flatten_append, List.append_assoc]
      simp
    rw [e₁, e₂] at key
    exact key

theorem rep_fin_loop {A : Type} (d : A) (i : List (Option A)) (c : List Unit) (y o : List A)
    (t : List A) :
    ∀ (s : Option (Option A)), ∃ s',
      Reach (TM2.step (repProg d)) t.length
        ⟨some .fin, s, repStk i c t y o⟩
        ⟨some .fin, s', repStk i c [] y o⟩ := by
  induction t with
  | nil => exact fun s => ⟨s, Reach.refl _ _⟩
  | cons a t ih =>
    intro s
    obtain ⟨s', h⟩ := ih (some (some a))
    exact ⟨s', Reach.head (rep_step_fin_cons d s i c t y o a) h⟩

/-! #### The whole run -/

theorem rep_initList {A : Type} [Fintype A] (d : A) (l : List (Option A)) :
    initList (repMachine d) l = ⟨some RepLbl.rd, none, repStk l [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem rep_haltList {A : Type} [Fintype A] (d : A) (out : List A) :
    haltList (repMachine d) out = ⟨none, none, repStk [] [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem rep_time_arith (k n : ℕ) :
    k + n + 1 + k * (2 * n + 3) + 1 + n + 1 ≤
      2 * ((k + n) * (k + n)) + 5 * (k + n) + 3 := by
  have h : k * n ≤ (k + n) * (k + n) := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have e : k * (2 * n + 3) = 2 * (k * n) + 3 * k := by ring
  rw [e]
  omega

theorem rep_reach {A : Type} (d : A) (z : List (Option A)) :
    ∃ m ≤ 2 * (z.length * z.length) + 5 * z.length + 3,
      Reach (TM2.step (repProg d)) m
        ⟨some .rd, none, repStk z [] [] [] []⟩ ⟨none, none, repStk [] [] [] [] (repFun z)⟩ := by
  rw [repFun_eq]
  have hlen := rep_len z
  obtain ⟨s₁, h₁⟩ := rep_rd_loop d [] [] z none [] []
  generalize repCount z = k at hlen h₁ ⊢
  generalize repWord z = w at hlen h₁ ⊢
  rw [List.append_nil, List.append_nil] at h₁
  have t₁ := rep_step_rd_nil d s₁ (List.replicate k ()) w.reverse [] []
  obtain ⟨s₂, h₂⟩ := rep_outer_loop d [] w.reverse k none []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₂
  have t₂ := rep_step_outer_nil d s₂ [] w.reverse [] (List.replicate k w).flatten
  obtain ⟨s₃, h₃⟩ := rep_fin_loop d [] [] [] (List.replicate k w).flatten w.reverse none
  rw [List.length_reverse] at h₃
  have t₃ := rep_step_fin_nil d s₃ [] [] [] (List.replicate k w).flatten
  have key := ((((h₁.trans (Reach.single t₁)).trans h₂).trans (Reach.single t₂)).trans
    h₃).trans (Reach.single t₃)
  refine ⟨_, ?_, key⟩
  rw [hlen]
  exact rep_time_arith k w.length

/-- The machine computes `repFun` within `2 N² + 5 N + 3` steps on inputs of
length `N`. -/
theorem rep_run {A : Type} [Fintype A] (d : A) (z : List (Option A)) :
    ∃ m ≤ 2 * (z.length * z.length) + 5 * z.length + 3,
      (flip bind (repMachine d).step)^[m] (some (initList (repMachine d) z)) =
        some (haltList (repMachine d) (repFun z)) := by
  obtain ⟨m, hm, h⟩ := rep_reach d z
  exact ⟨m, hm, (congrArg (fun c => (flip bind (repMachine d).step)^[m] (some c))
    (rep_initList d z)).trans (Eq.trans h (congrArg some (rep_haltList d (repFun z)).symm))⟩

theorem rep_time_eval (N : ℕ) :
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X +
      Polynomial.C 3 : Polynomial ℕ).eval N = 2 * (N * N) + 5 * N + 3 := by
  simp [pow_two]

/-- `repFun` is computable in polynomial time. -/
theorem repComputable (A : Type) [Fintype A] :
    Nonempty (TM2ComputableInPolyTime (id : List (Option A) → List (Option A))
      (id : List A → List A) repFun) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨d⟩⟩
  · have e : (repFun : List (Option A) → List A) = fun _ => [] := by
      funext l
      exact Subsingleton.elim _ _
    rw [e]
    exact drainComputable (Option A) A
  · refine ⟨{
      tm := repMachine d
      inputAlphabet := Equiv.refl (Option A)
      outputAlphabet := Equiv.refl A
      time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X +
        Polynomial.C 3
      outputsFun := fun y => ?_ }⟩
    have h : Nonempty (TM2OutputsInTime (repMachine d) y (some (repFun y))
        (2 * (y.length * y.length) + 5 * y.length + 3)) := by
      obtain ⟨m, hm, hm'⟩ := rep_run d y
      exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
    have e1 : List.map (Equiv.refl (Option A)).invFun (id y) = y := by simp
    have e2 : List.map (Equiv.refl A).invFun (id (repFun y)) = repFun y := by simp
    rw [rep_time_eval]
    exact e1.symm ▸ e2.symm ▸ h.some

theorem repCount_pad {A : Type} (k : ℕ) (s : List A) :
    repCount (List.replicate k none ++ s.map some) = k := by
  induction k with
  | zero =>
    induction s with
    | nil => rfl
    | cons a s ih => exact ih
  | succ k ih =>
    show repCount (List.replicate k none ++ s.map some) + 1 = k + 1
    rw [ih]

theorem repWord_pad {A : Type} (k : ℕ) (s : List A) :
    repWord (List.replicate k none ++ s.map some) = s := by
  induction k with
  | zero =>
    induction s with
    | nil => rfl
    | cons a s ih => exact congrArg (a :: ·) ih
  | succ k ih => exact ih

theorem repFun_pad {A : Type} (k : ℕ) (s : List A) :
    repFun (List.replicate k none ++ s.map some) = (List.replicate k s).flatten := by
  rw [repFun_eq, repCount_pad, repWord_pad]

end CSat

end

/-! ## Part 9. The evaluator machine -/

section

open Turing Computability Function
open SingleTapeToStack (Reach)
open PSubsetNP

namespace CSat

/-! ### Auxiliary facts about the code format -/

theorem readRef_cost (w : List Bool) : (readRef w).1 + (readRef w).2.length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons c w ih =>
    cases c
    · show 0 + w.length ≤ w.length + 1
      omega
    · show (readRef w).1 + 1 + (readRef w).2.length ≤ w.length + 1
      omega

theorem parse_length_le : ∀ (n : ℕ) (c : List Bool), c.length ≤ n →
    (parse c).length ≤ c.length := by
  intro n
  induction n with
  | zero =>
    intro c h
    cases c with
    | nil => rw [parse_nil]; exact Nat.le_refl _
    | cons a c => simp at h
  | succ n ih =>
    intro c h
    match c, h with
    | [], _ => rw [parse_nil]; exact Nat.le_refl _
    | [a], _ => rw [parse_one]; simp
    | [a, b], _ => rw [parse_two]; simp
    | o1 :: o2 :: o3 :: w, h =>
      rw [parse_cons3]
      have h1 := readRef_length w
      have h2 := readRef_length (readRef w).2
      have h3 := ih (readRef (readRef w).2).2 (by simp at h; omega)
      simp only [List.length_cons]
      omega

/-! ### The evaluator machine -/

/-- The stacks of the evaluator. -/
inductive EK
  | inp | c | y | v | t | out
  deriving DecidableEq

instance : Fintype EK :=
  ⟨{.inp, .c, .y, .v, .t, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the evaluator. -/
inductive EL
  | i1 | i2 | i3 | m0 | m1 | m2 | rd (i : Bool) | rs (i : Bool) | ex | fin | cv | cy
  deriving DecidableEq

instance : Fintype EL :=
  ⟨{.i1, .i2, .i3, .m0, .m1, .m2, .rd false, .rd true, .rs false, .rs true, .ex, .fin,
    .cv, .cy}, fun k => by rcases k with _ | _ | _ | _ | _ | _ | (_ | _) | (_ | _) | _ | _ | _ | _ <;> simp⟩

/-- Stack alphabets. -/
abbrev EΓ : EK → Type
  | .inp => Bool ⊕ Bool
  | .c => Bool
  | .y => Bool
  | .v => Bool
  | .t => Bool
  | .out => Bool

/-- The registers: three opcode bits and the two referenced values. -/
abbrev EReg : Type := Bool × Bool × Bool × Bool × Bool

/-- Internal state: a one-letter scratch register and the registers. -/
abbrev Eσ : Type := Option (Bool ⊕ Bool) × EReg

/-- Clear the scratch register. -/
def eRst (v : Eσ) : Eσ := (none, v.2)

/-- The bit in the scratch register. -/
def eVal (v : Eσ) : Bool :=
  match v.1 with
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b
  | none => false

/-- Is the scratch letter tagged `inr`? -/
def eIsR (v : Eσ) : Bool :=
  match v.1 with
  | some (Sum.inr _) => true
  | _ => false

/-- Set one of the two value registers. -/
def rSet : Bool → Bool → EReg → EReg
  | false, x, r => (r.1, r.2.1, r.2.2.1, x, r.2.2.2.2)
  | true, x, r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, x)

/-- The program of the evaluator. -/
def eProg : EL → TM2.Stmt EΓ EL Eσ
  | .i1 =>
    .pop .inp (fun v o => (o, v.2))
      (.branch (fun v => v.1.isNone)
        (.load eRst (.goto fun _ => .i2))
        (.branch eIsR
          (.push .v eVal (.load eRst (.goto fun _ => .i1)))
          (.push .t eVal (.load eRst (.goto fun _ => .i1)))))
  | .i2 =>
    .pop .t (fun v o => (o.map Sum.inl, v.2))
      (.branch (fun v => v.1.isNone)
        (.load eRst (.goto fun _ => .i3))
        (.push .c eVal (.load eRst (.goto fun _ => .i2))))
  | .i3 =>
    .pop .v (fun v o => (o.map Sum.inl, v.2))
      (.branch (fun v => v.1.isNone)
        (.load eRst (.goto fun _ => .m0))
        (.push .y eVal (.load eRst (.goto fun _ => .i3))))
  | .m0 =>
    .pop .c (fun v o => (o.map Sum.inl, v.2))
      (.branch (fun v => v.1.isNone)
        (.load eRst (.goto fun _ => .fin))
        (.load (fun v => (none, eVal v, v.2.2)) (.goto fun _ => .m1)))
  | .m1 =>
    .pop .c (fun v o => (o.map Sum.inl, v.2))
      (.branch (fun v => v.1.isNone)
        (.load eRst (.goto fun _ => .fin))
        (.load (fun v => (none, v.2.1, eVal v, v.2.2.2)) (.goto fun _ => .m2)))
  | .m2 =>
    .pop .c (fun v o => (o.map Sum.inl, v.2))
      (.branch (fun v => v.1.isNone)
        (.load eRst (.goto fun _ => .fin))
        (.load (fun v => (none, v.2.1, v.2.2.1, eVal v, v.2.2.2.2)) (.goto fun _ => .rd false)))
  | .rd i =>
    .pop .c (fun v o => (o.map Sum.inl, v.2))
      (.branch eVal
        (.pop .v (fun v o => (o.map Sum.inl, v.2))
          (.branch (fun v => v.1.isNone)
            (.load eRst (.goto fun _ => .rd i))
            (.push .t eVal (.load eRst (.goto fun _ => .rd i)))))
        (.peek .v (fun v o => (v.1, rSet i (o.getD false) v.2))
          (.load eRst (.goto fun _ => .rs i))))
  | .rs i =>
    .pop .t (fun v o => (o.map Sum.inl, v.2))
      (.branch (fun v => v.1.isNone)
        (.load eRst (.goto fun _ => bif i then .ex else .rd true))
        (.push .v eVal (.load eRst (.goto fun _ => .rs i))))
  | .ex =>
    .peek .y (fun v o => (o.map Sum.inl, v.2))
      (.push .v (fun v => gop v.2.1 v.2.2.1 v.2.2.2.1 (eVal v) v.2.2.2.2.1 v.2.2.2.2.2)
        (.branch (fun v => !v.2.1 && !v.2.2.1 && !v.2.2.2.1)
          (.pop .y (fun v _ => v) (.load eRst (.goto fun _ => .m0)))
          (.load eRst (.goto fun _ => .m0))))
  | .fin =>
    .peek .v (fun v o => (v.1, rSet false (o.getD false) v.2))
      (.load eRst (.goto fun _ => .cv))
  | .cv =>
    .pop .v (fun v o => (o.map Sum.inl, v.2))
      (.branch (fun v => v.1.isNone)
        (.load eRst (.goto fun _ => .cy))
        (.load eRst (.goto fun _ => .cv)))
  | .cy =>
    .pop .y (fun v o => (o.map Sum.inl, v.2))
      (.branch (fun v => v.1.isNone)
        (.push .out (fun v => v.2.2.2.2.1)
          (.load (fun _ => (none, false, false, false, false, false)) .halt))
        (.load eRst (.goto fun _ => .cy)))

/-- The evaluator. -/
noncomputable def eTM : FinTM2 where
  K := EK
  k₀ := .inp
  k₁ := .out
  Γ := EΓ
  Λ := EL
  main := .i1
  σ := Eσ
  initialState := (none, false, false, false, false, false)
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := eProg

/-- The stacks, given their contents. -/
def eStk (i : List (Bool ⊕ Bool)) (c y v t o : List Bool) : ∀ k, List (EΓ k)
  | .inp => i
  | .c => c
  | .y => y
  | .v => v
  | .t => t
  | .out => o

/-- A running configuration. -/
abbrev eC (l : EL) (s : Eσ) (i : List (Bool ⊕ Bool)) (c y v t o : List Bool) :
    TM2.Cfg EΓ EL Eσ :=
  ⟨some l, s, eStk i c y v t o⟩

section Steps

variable (i : List (Bool ⊕ Bool)) (c y v t o : List Bool) (r : EReg)

@[simp] theorem eStk_upd_inp (x : List (Bool ⊕ Bool)) :
    update (eStk i c y v t o) .inp x = eStk x c y v t o := by
  funext k; cases k <;> rfl

@[simp] theorem eStk_upd_c (x : List Bool) :
    update (eStk i c y v t o) .c x = eStk i x y v t o := by
  funext k; cases k <;> rfl

@[simp] theorem eStk_upd_y (x : List Bool) :
    update (eStk i c y v t o) .y x = eStk i c x v t o := by
  funext k; cases k <;> rfl

@[simp] theorem eStk_upd_v (x : List Bool) :
    update (eStk i c y v t o) .v x = eStk i c y x t o := by
  funext k; cases k <;> rfl

@[simp] theorem eStk_upd_t (x : List Bool) :
    update (eStk i c y v t o) .t x = eStk i c y v x o := by
  funext k; cases k <;> rfl

@[simp] theorem eStk_upd_out (x : List Bool) :
    update (eStk i c y v t o) .out x = eStk i c y v t x := by
  funext k; cases k <;> rfl

/-! ### Single steps -/

theorem e_i1_nil :
    TM2.step eProg (eC .i1 (none, r) [] c y v t o) = some (eC .i2 (none, r) [] c y v t o) := by
  simp [eProg, eStk, eRst]

theorem e_i1_inl (b : Bool) :
    TM2.step eProg (eC .i1 (none, r) (Sum.inl b :: i) c y v t o) =
      some (eC .i1 (none, r) i c y v (b :: t) o) := by
  simp [eProg, eStk, eRst, eVal, eIsR]

theorem e_i1_inr (b : Bool) :
    TM2.step eProg (eC .i1 (none, r) (Sum.inr b :: i) c y v t o) =
      some (eC .i1 (none, r) i c y (b :: v) t o) := by
  simp [eProg, eStk, eRst, eVal, eIsR]

theorem e_i2_nil :
    TM2.step eProg (eC .i2 (none, r) i c y v [] o) = some (eC .i3 (none, r) i c y v [] o) := by
  simp [eProg, eStk, eRst]

theorem e_i2_cons (b : Bool) :
    TM2.step eProg (eC .i2 (none, r) i c y v (b :: t) o) =
      some (eC .i2 (none, r) i (b :: c) y v t o) := by
  simp [eProg, eStk, eRst, eVal]

theorem e_i3_nil :
    TM2.step eProg (eC .i3 (none, r) i c y [] t o) = some (eC .m0 (none, r) i c y [] t o) := by
  simp [eProg, eStk, eRst]

theorem e_i3_cons (b : Bool) :
    TM2.step eProg (eC .i3 (none, r) i c y (b :: v) t o) =
      some (eC .i3 (none, r) i c (b :: y) v t o) := by
  simp [eProg, eStk, eRst, eVal]

theorem e_m0_nil :
    TM2.step eProg (eC .m0 (none, r) i [] y v t o) = some (eC .fin (none, r) i [] y v t o) := by
  simp [eProg, eStk, eRst]

theorem e_m0_cons (b : Bool) :
    TM2.step eProg (eC .m0 (none, r) i (b :: c) y v t o) =
      some (eC .m1 (none, b, r.2) i c y v t o) := by
  simp [eProg, eStk, eVal]

theorem e_m1_nil :
    TM2.step eProg (eC .m1 (none, r) i [] y v t o) = some (eC .fin (none, r) i [] y v t o) := by
  simp [eProg, eStk, eRst]

theorem e_m1_cons (b : Bool) :
    TM2.step eProg (eC .m1 (none, r) i (b :: c) y v t o) =
      some (eC .m2 (none, r.1, b, r.2.2) i c y v t o) := by
  simp [eProg, eStk, eVal]

theorem e_m2_nil :
    TM2.step eProg (eC .m2 (none, r) i [] y v t o) = some (eC .fin (none, r) i [] y v t o) := by
  simp [eProg, eStk, eRst]

theorem e_m2_cons (b : Bool) :
    TM2.step eProg (eC .m2 (none, r) i (b :: c) y v t o) =
      some (eC (.rd false) (none, r.1, r.2.1, b, r.2.2.2) i c y v t o) := by
  simp [eProg, eStk, eVal]

theorem e_rd_true_cons (j : Bool) (x : Bool) :
    TM2.step eProg (eC (.rd j) (none, r) i (true :: c) y (x :: v) t o) =
      some (eC (.rd j) (none, r) i c y v (x :: t) o) := by
  simp [eProg, eStk, eRst, eVal]

theorem e_rd_true_nil (j : Bool) :
    TM2.step eProg (eC (.rd j) (none, r) i (true :: c) y [] t o) =
      some (eC (.rd j) (none, r) i c y [] t o) := by
  simp [eProg, eStk, eRst, eVal]

theorem e_rd_false (j : Bool) :
    TM2.step eProg (eC (.rd j) (none, r) i (false :: c) y v t o) =
      some (eC (.rs j) (none, rSet j (v.head?.getD false) r) i c y v t o) := by
  simp [eProg, eStk, eRst, eVal]

theorem e_rd_nil (j : Bool) :
    TM2.step eProg (eC (.rd j) (none, r) i [] y v t o) =
      some (eC (.rs j) (none, rSet j (v.head?.getD false) r) i [] y v t o) := by
  simp [eProg, eStk, eRst, eVal]

theorem e_rs_nil (j : Bool) :
    TM2.step eProg (eC (.rs j) (none, r) i c y v [] o) =
      some (eC (bif j then .ex else .rd true) (none, r) i c y v [] o) := by
  simp [eProg, eStk, eRst]

theorem e_rs_cons (j : Bool) (x : Bool) :
    TM2.step eProg (eC (.rs j) (none, r) i c y v (x :: t) o) =
      some (eC (.rs j) (none, r) i c y (x :: v) t o) := by
  simp [eProg, eStk, eRst, eVal]

theorem e_ex (o1 o2 o3 va vb : Bool) :
    TM2.step eProg (eC .ex (none, o1, o2, o3, va, vb) i c y v t o) =
      some (eC .m0 (none, o1, o2, o3, va, vb) i c
        (if (!o1 && !o2 && !o3) = true then y.tail else y)
        (gop o1 o2 o3 (y.headD false) va vb :: v) t o) := by
  cases y <;> cases o1 <;> cases o2 <;> cases o3 <;> simp [eProg, eStk, eRst, eVal]

theorem e_fin :
    TM2.step eProg (eC .fin (none, r) i c y v t o) =
      some (eC .cv (none, rSet false (v.head?.getD false) r) i c y v t o) := by
  simp [eProg, eStk, eRst]

theorem e_cv_nil :
    TM2.step eProg (eC .cv (none, r) i c y [] t o) = some (eC .cy (none, r) i c y [] t o) := by
  simp [eProg, eStk, eRst]

theorem e_cv_cons (x : Bool) :
    TM2.step eProg (eC .cv (none, r) i c y (x :: v) t o) =
      some (eC .cv (none, r) i c y v t o) := by
  simp [eProg, eStk, eRst]

theorem e_cy_cons (x : Bool) :
    TM2.step eProg (eC .cy (none, r) i c (x :: y) v t o) =
      some (eC .cy (none, r) i c y v t o) := by
  simp [eProg, eStk, eRst]

theorem e_cy_nil :
    TM2.step eProg (eC .cy (none, r) i c [] v t o) =
      some ⟨none, (none, false, false, false, false, false),
        eStk i c [] v t (r.2.2.2.1 :: o)⟩ := by
  simp [eProg, eStk]

end Steps

/-! ### Loops -/

theorem e_i1_loop_l (rest : List (Bool ⊕ Bool)) (c y v o : List Bool) (r : EReg)
    (w : List Bool) : ∀ t : List Bool,
      Reach (TM2.step eProg) w.length
        (eC .i1 (none, r) (w.map Sum.inl ++ rest) c y v t o)
        (eC .i1 (none, r) rest c y v (w.reverse ++ t) o) := by
  induction w with
  | nil => exact fun t => Reach.refl _ _
  | cons b w ih =>
    intro t
    have h := Reach.head (e_i1_inl (w.map Sum.inl ++ rest) c y v t o r b) (ih (b :: t))
    simpa using h

theorem e_i1_loop_r (rest : List (Bool ⊕ Bool)) (c y t o : List Bool) (r : EReg)
    (w : List Bool) : ∀ v : List Bool,
      Reach (TM2.step eProg) w.length
        (eC .i1 (none, r) (w.map Sum.inr ++ rest) c y v t o)
        (eC .i1 (none, r) rest c y (w.reverse ++ v) t o) := by
  induction w with
  | nil => exact fun v => Reach.refl _ _
  | cons b w ih =>
    intro v
    have h := Reach.head (e_i1_inr (w.map Sum.inr ++ rest) c y v t o r b) (ih (b :: v))
    simpa using h

theorem e_i2_loop (i : List (Bool ⊕ Bool)) (y v o : List Bool) (r : EReg)
    (t : List Bool) : ∀ c : List Bool,
      Reach (TM2.step eProg) t.length
        (eC .i2 (none, r) i c y v t o)
        (eC .i2 (none, r) i (t.reverse ++ c) y v [] o) := by
  induction t with
  | nil => exact fun c => Reach.refl _ _
  | cons b t ih =>
    intro c
    have h := Reach.head (e_i2_cons i c y v t o r b) (ih (b :: c))
    simpa using h

theorem e_i3_loop (i : List (Bool ⊕ Bool)) (c t o : List Bool) (r : EReg)
    (v : List Bool) : ∀ y : List Bool,
      Reach (TM2.step eProg) v.length
        (eC .i3 (none, r) i c y v t o)
        (eC .i3 (none, r) i c (v.reverse ++ y) [] t o) := by
  induction v with
  | nil => exact fun y => Reach.refl _ _
  | cons b v ih =>
    intro y
    have h := Reach.head (e_i3_cons i c y v t o r b) (ih (b :: y))
    simpa using h

theorem e_rs_loop (i : List (Bool ⊕ Bool)) (c y o : List Bool) (r : EReg) (j : Bool)
    (t : List Bool) : ∀ v : List Bool,
      Reach (TM2.step eProg) t.length
        (eC (.rs j) (none, r) i c y v t o)
        (eC (.rs j) (none, r) i c y (t.reverse ++ v) [] o) := by
  induction t with
  | nil => exact fun v => Reach.refl _ _
  | cons b t ih =>
    intro v
    have h := Reach.head (e_rs_cons i c y v t o r j b) (ih (b :: v))
    simpa using h

theorem e_cv_loop (i : List (Bool ⊕ Bool)) (c y t o : List Bool) (r : EReg)
    (v : List Bool) :
      Reach (TM2.step eProg) v.length
        (eC .cv (none, r) i c y v t o)
        (eC .cv (none, r) i c y [] t o) := by
  induction v with
  | nil => exact Reach.refl _ _
  | cons b v ih => exact Reach.head (e_cv_cons i c y v t o r b) ih

theorem e_cy_loop (i : List (Bool ⊕ Bool)) (c v t o : List Bool) (r : EReg)
    (y : List Bool) :
      Reach (TM2.step eProg) y.length
        (eC .cy (none, r) i c y v t o)
        (eC .cy (none, r) i c [] v t o) := by
  induction y with
  | nil => exact Reach.refl _ _
  | cons b y ih => exact Reach.head (e_cy_cons i c y v t o r b) ih

theorem getD_zero_head (v : List Bool) : v.head?.getD false = v.getD 0 false := by
  cases v <;> rfl

/-- Reading a reference: move as many values as the reference says from `v`
to `t`, then record the value on top. -/
theorem e_rd_loop (i : List (Bool ⊕ Bool)) (y o : List Bool) (r : EReg) (j : Bool)
    (c : List Bool) : ∀ v t : List Bool,
      Reach (TM2.step eProg) ((readRef c).1 + 1)
        (eC (.rd j) (none, r) i c y v t o)
        (eC (.rs j) (none, rSet j (v.getD (readRef c).1 false) r) i (readRef c).2 y
          (v.drop (readRef c).1) ((v.take (readRef c).1).reverse ++ t) o) := by
  induction c with
  | nil =>
    intro v t
    have h := Reach.single (e_rd_nil i y v t o r j)
    rw [getD_zero_head] at h
    exact h
  | cons b c ih =>
    intro v t
    cases b with
    | false =>
      have h := Reach.single (e_rd_false i c y v t o r j)
      rw [getD_zero_head] at h
      exact h
    | true =>
      show Reach _ ((readRef c).1 + 1 + 1) _
        (eC (.rs j) (none, rSet j (v.getD ((readRef c).1 + 1) false) r) i (readRef c).2 y
          (v.drop ((readRef c).1 + 1)) ((v.take ((readRef c).1 + 1)).reverse ++ t) o)
      cases v with
      | nil =>
        have h := Reach.head (e_rd_true_nil i c y t o r j) (ih [] t)
        simpa using h
      | cons x v =>
        have h := Reach.head (e_rd_true_cons i c y v t o r j x) (ih v (x :: t))
        simpa using h

/-- Reading a reference and restoring the wire stack. -/
theorem e_ref (i : List (Bool ⊕ Bool)) (y o : List Bool) (r : EReg) (j : Bool)
    (c v : List Bool) :
    ∃ m, m ≤ 2 * (readRef c).1 + 2 ∧
      Reach (TM2.step eProg) m
        (eC (.rd j) (none, r) i c y v [] o)
        (eC (bif j then .ex else .rd true) (none, rSet j (v.getD (readRef c).1 false) r) i
          (readRef c).2 y v [] o) := by
  have h₁ := e_rd_loop i y o r j c v []
  have h₂ := e_rs_loop i (readRef c).2 y o (rSet j (v.getD (readRef c).1 false) r) j
    ((v.take (readRef c).1).reverse ++ []) (v.drop (readRef c).1)
  have h₃ := e_rs_nil i (readRef c).2 y v o (rSet j (v.getD (readRef c).1 false) r) j
  have e : ((v.take (readRef c).1).reverse ++ []).reverse ++ v.drop (readRef c).1 = v := by
    simp
  rw [e] at h₂
  refine ⟨_, ?_, (h₁.trans h₂).trans (Reach.single h₃)⟩
  have hl : (v.take (readRef c).1).length ≤ (readRef c).1 := by
    rw [List.length_take]; exact Nat.min_le_left _ _
  simp only [List.append_nil, List.length_reverse]
  omega

/-- One gate. -/
theorem e_gate (i : List (Bool ⊕ Bool)) (o : List Bool) (r : EReg) (o1 o2 o3 : Bool)
    (w y v : List Bool) :
    ∃ m r', m + 3 * (readRef (readRef w).2).2.length ≤ 3 * w.length + 9 ∧
      Reach (TM2.step eProg) m
        (eC .m0 (none, r) i (o1 :: o2 :: o3 :: w) y v [] o)
        (eC .m0 (none, r') i (readRef (readRef w).2).2
          (if (RGate.mk o1 o2 o3 (readRef w).1 (readRef (readRef w).2).1).isInp then y.tail
            else y)
          ((RGate.mk o1 o2 o3 (readRef w).1 (readRef (readRef w).2).1).val y v :: v) [] o) := by
  have s₁ := e_m0_cons i (o2 :: o3 :: w) y v [] o r o1
  have s₂ := e_m1_cons i (o3 :: w) y v [] o (o1, r.2) o2
  have s₃ := e_m2_cons i w y v [] o (o1, o2, r.2.2) o3
  obtain ⟨m₁, hm₁, h₁⟩ := e_ref i y o (o1, o2, o3, r.2.2.2) false w v
  obtain ⟨m₂, hm₂, h₂⟩ := e_ref i y o
    (rSet false (v.getD (readRef w).1 false) (o1, o2, o3, r.2.2.2)) true (readRef w).2 v
  have s₄ := e_ex i (readRef (readRef w).2).2 y v [] o o1 o2 o3
    (v.getD (readRef w).1 false) (v.getD (readRef (readRef w).2).1 false)
  have key := (((((Reach.single s₁).trans (Reach.single s₂)).trans (Reach.single s₃)).trans
    h₁).trans h₂).trans (Reach.single s₄)
  refine ⟨_, _, ?_, key⟩
  have c₁ := readRef_cost w
  have c₂ := readRef_cost (readRef w).2
  omega

/-- The main loop. -/
theorem e_main (i : List (Bool ⊕ Bool)) (o : List Bool) : ∀ (n : ℕ) (c : List Bool),
    c.length ≤ n → ∀ (y v : List Bool) (r : EReg), ∃ m r' y',
      m ≤ 3 * c.length + 3 ∧ y'.length ≤ y.length ∧
      Reach (TM2.step eProg) m
        (eC .m0 (none, r) i c y v [] o)
        (eC .fin (none, r') i [] y' (runGates (parse c) y v) [] o) := by
  intro n
  induction n with
  | zero =>
    intro c h y v r
    cases c with
    | nil =>
      refine ⟨1, r, y, by simp, Nat.le_refl _, ?_⟩
      rw [parse_nil]
      exact Reach.single (e_m0_nil i y v [] o r)
    | cons a c => simp at h
  | succ n ih =>
    intro c h y v r
    match c, h with
    | [], _ =>
      refine ⟨1, r, y, by simp, Nat.le_refl _, ?_⟩
      rw [parse_nil]
      exact Reach.single (e_m0_nil i y v [] o r)
    | [a], _ =>
      refine ⟨2, (a, r.2), y, by simp, Nat.le_refl _, ?_⟩
      rw [parse_one]
      exact (Reach.single (e_m0_cons i [] y v [] o r a)).trans
        (Reach.single (e_m1_nil i y v [] o _))
    | [a, b], _ =>
      refine ⟨3, (a, b, r.2.2), y, by simp, Nat.le_refl _, ?_⟩
      rw [parse_two]
      exact ((Reach.single (e_m0_cons i [b] y v [] o r a)).trans
        (Reach.single (e_m1_cons i [] y v [] o _ b))).trans
        (Reach.single (e_m2_nil i y v [] o _))
    | o1 :: o2 :: o3 :: w, h =>
      obtain ⟨m₁, r₁, hm₁, h₁⟩ := e_gate i o r o1 o2 o3 w y v
      have l1 := readRef_length w
      have l2 := readRef_length (readRef w).2
      obtain ⟨m₂, r₂, y₂, hm₂, hy₂, h₂⟩ := ih (readRef (readRef w).2).2
        (by simp only [List.length_cons] at h; omega)
        (if (RGate.mk o1 o2 o3 (readRef w).1 (readRef (readRef w).2).1).isInp then y.tail
          else y)
        ((RGate.mk o1 o2 o3 (readRef w).1 (readRef (readRef w).2).1).val y v :: v) r₁
      refine ⟨m₁ + m₂, r₂, y₂, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · refine le_trans hy₂ ?_
        split
        · simp
        · exact Nat.le_refl _
      · rw [parse_cons3]
        exact h₁.trans h₂

/-! ### The whole run -/

theorem e_initList (l : List (Bool ⊕ Bool)) :
    initList eTM l = eC .i1 (none, false, false, false, false, false) l [] [] [] [] [] := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem e_haltList (b : List Bool) :
    haltList eTM b = ⟨none, (none, false, false, false, false, false),
      eStk [] [] [] [] [] b⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem headD_eq (v : List Bool) : v.head?.getD false = v.headD false := by
  cases v <;> rfl

theorem e_whole (w y : List Bool) :
    ∃ m ≤ 6 * (w.length + y.length) + 9,
      Reach (TM2.step eProg) m
        (eC .i1 (none, false, false, false, false, false)
          (w.map Sum.inl ++ y.map Sum.inr) [] [] [] [] [])
        ⟨none, (none, false, false, false, false, false),
          eStk [] [] [] [] [] [evalCode w y]⟩ := by
  have h₁ := e_i1_loop_l (y.map Sum.inr) [] [] [] [] (false, false, false, false, false) w []
  have h₂ := e_i1_loop_r [] [] [] (w.reverse ++ []) [] (false, false, false, false, false) y []
  rw [List.append_nil] at h₂
  have s₁ := e_i1_nil [] [] (y.reverse ++ []) (w.reverse ++ []) []
    (false, false, false, false, false)
  have h₃ := e_i2_loop [] [] (y.reverse ++ []) [] (false, false, false, false, false)
    (w.reverse ++ []) []
  have s₂ := e_i2_nil [] ((w.reverse ++ []).reverse ++ []) [] (y.reverse ++ []) []
    (false, false, false, false, false)
  have h₄ := e_i3_loop [] ((w.reverse ++ []).reverse ++ []) [] []
    (false, false, false, false, false) (y.reverse ++ []) []
  have s₃ := e_i3_nil [] ((w.reverse ++ []).reverse ++ []) ((y.reverse ++ []).reverse ++ []) []
    [] (false, false, false, false, false)
  have ew : (w.reverse ++ []).reverse ++ [] = w := by simp
  have ey : (y.reverse ++ []).reverse ++ [] = y := by simp
  rw [ew] at s₂ h₄ s₃ h₃
  rw [ey] at s₃ h₄
  obtain ⟨m, r', y', hm, hy', h₅⟩ := e_main [] [] w.length w (Nat.le_refl _) y []
    (false, false, false, false, false)
  have s₄ := e_fin [] [] y' (runGates (parse w) y []) [] [] r'
  have h₆ := e_cv_loop [] [] y' [] []
    (rSet false ((runGates (parse w) y []).head?.getD false) r') (runGates (parse w) y [])
  have s₅ := e_cv_nil [] [] y' [] []
    (rSet false ((runGates (parse w) y []).head?.getD false) r')
  have h₇ := e_cy_loop [] [] [] [] []
    (rSet false ((runGates (parse w) y []).head?.getD false) r') y'
  have s₆ := e_cy_nil [] [] [] [] []
    (rSet false ((runGates (parse w) y []).head?.getD false) r')
  have key := ((((((((((((h₁.trans h₂).trans (Reach.single s₁)).trans h₃).trans
    (Reach.single s₂)).trans h₄).trans (Reach.single s₃)).trans h₅).trans
    (Reach.single s₄)).trans h₆).trans (Reach.single s₅)).trans h₇).trans (Reach.single s₆))
  have ev : (rSet false ((runGates (parse w) y []).head?.getD false) r').2.2.2.1 =
      evalCode w y := headD_eq _
  rw [ev] at key
  refine ⟨_, ?_, key⟩
  have l1 := parse_length_le w.length w (Nat.le_refl _)
  have l2 := runGates_length (parse w) y []
  simp only [List.length_append, List.length_reverse, List.length_nil] at *
  omega

theorem e_time_eval (N : ℕ) :
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 9 : Polynomial ℕ).eval N = 6 * N + 9 := by
  simp

theorem e_outputs (p : List Bool × List Bool) :
    Nonempty (TM2OutputsInTime eTM
      (List.map (Equiv.refl (Bool ⊕ Bool)).invFun (encodePair p))
      (some (List.map (Equiv.refl Bool).invFun (encodeBool (evalCode p.1 p.2))))
      ((Polynomial.C 6 * Polynomial.X + Polynomial.C 9 : Polynomial ℕ).eval
        (encodePair p).length)) := by
  obtain ⟨m, hm, hr⟩ := e_whole p.1 p.2
  have e1 : List.map (Equiv.refl (Bool ⊕ Bool)).invFun (encodePair p) = encodePair p := by simp
  have e2 : List.map (Equiv.refl Bool).invFun (encodeBool (evalCode p.1 p.2)) =
      [evalCode p.1 p.2] := by
    simp [encodeBool, pure]
  have e3 : (encodePair p).length = p.1.length + p.2.length := by simp [encodePair]
  have hr' : (flip bind eTM.step)^[m] (some (initList eTM (encodePair p))) =
      some (haltList eTM [evalCode p.1 p.2]) := by
    rw [e_initList]
    exact Eq.trans hr (congrArg some (e_haltList [evalCode p.1 p.2]).symm)
  have h : Nonempty (TM2OutputsInTime eTM (encodePair p) (some [evalCode p.1 p.2])
      (6 * (p.1.length + p.2.length) + 9)) :=
    ⟨⟨⟨m, hr'⟩, hm⟩⟩
  rw [e_time_eval, e3]
  exact e1.symm ▸ e2.symm ▸ h

/-- The circuit evaluator runs in polynomial time. -/
theorem evalComputable :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool
      (fun p : List Bool × List Bool => evalCode p.1 p.2)) :=
  ⟨{ tm := eTM
     inputAlphabet := Equiv.refl (Bool ⊕ Bool)
     outputAlphabet := Equiv.refl Bool
     time := Polynomial.C 6 * Polynomial.X + Polynomial.C 9
     outputsFun := fun p => (e_outputs p).some }⟩

end CSat

end

/-! ## Part 10. The generator of the tableau circuit -/

section

open Turing Computability

namespace CSat

open Universal (trRun)

/-! ### The repeat function on padded inputs -/

theorem gen_repFun_pad {A : Type} (k : ℕ) (s : List A) :
    repFun (List.replicate k none ++ s.map some) = (List.replicate k s).flatten := by
  have h1 : (List.replicate k (none : Option A) ++ s.map some).countP Option.isNone = k := by
    induction k with
    | zero =>
      induction s with
      | nil => rfl
      | cons a s ih => simp
    | succ k ih => simpa [List.replicate_succ] using ih
  have h2 : (List.replicate k (none : Option A) ++ s.map some).filterMap id = s := by
    induction k with
    | zero =>
      induction s with
      | nil => rfl
      | cons a s ih => simp
    | succ k ih => simp [List.replicate_succ]
  unfold repFun
  rw [h1, h2]

/-! ### Wrapping a string between a start and an end marker -/

/-- A string between a start marker `inl false` and an end marker
`inl true`. -/
def copyOf {L : Type} (l : List L) : List (Bool ⊕ L) :=
  Sum.inl false :: (l.map Sum.inr ++ [Sum.inl true])

/-- The wrapping transducer: the state records whether the start marker has
been written. -/
def wrapδ {L : Type} : Bool → L → Bool × List (Bool ⊕ L)
  | false, x => (true, [Sum.inl false, Sum.inr x])
  | true, x => (true, [Sum.inr x])

/-- End-of-input output of the wrapping transducer. -/
def wrapFin {L : Type} : Bool → List (Bool ⊕ L)
  | false => [Sum.inl false, Sum.inl true]
  | true => [Sum.inl true]

theorem wrap_true {L : Type} (l : List L) :
    trRun (wrapδ (L := L)) wrapFin true l = l.map Sum.inr ++ [Sum.inl true] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show [Sum.inr x] ++ trRun wrapδ wrapFin true l = _
    rw [ih]
    rfl

theorem wrap_eq {L : Type} (l : List L) :
    trRun (wrapδ (L := L)) wrapFin false l = copyOf l := by
  cases l with
  | nil => rfl
  | cons x l =>
    show [Sum.inl false, Sum.inr x] ++ trRun wrapδ wrapFin true l = _
    rw [wrap_true]
    rfl

theorem copyOf_length {L : Type} (l : List L) : (copyOf l).length = l.length + 2 := by
  simp [copyOf]

/-! ### The generic segment transducer -/

section gen

variable {L B : Type} (m : ℕ) (hd : List B) (f0 f1 : L → List B) (a e b : ℕ → List B)

/-- States: `inl none` initially, `inl (some c)` inside the first copy (`c`
tells whether a letter has been read), `inr j` in segment `j` of a block. -/
abbrev GSt (m : ℕ) : Type := Option Bool ⊕ Fin (m + 1)

/-- The segment state number `j mod (m + 1)`. -/
def gmk (m j : ℕ) : Fin (m + 1) := ⟨j % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- The segment transducer. -/
def gδ : GSt m → Bool ⊕ L → GSt m × List B
  | .inl none, .inl false => (.inl (some false), hd)
  | .inl none, .inl true => (.inl none, [])
  | .inl none, .inr _ => (.inl none, [])
  | .inl (some false), .inr x => (.inl (some true), f0 x)
  | .inl (some true), .inr x => (.inl (some true), f1 x)
  | .inl (some false), .inl true => (.inr (gmk m 0), [])
  | .inl (some true), .inl true => (.inr (gmk m 0), [])
  | .inl (some false), .inl false => (.inl (some false), [])
  | .inl (some true), .inl false => (.inl (some true), [])
  | .inr j, .inl false => (.inr j, a j)
  | .inr j, .inr _ => (.inr j, e j)
  | .inr j, .inl true => (.inr (gmk m (j + 1)), b j)

/-- The segment transducer writes nothing at the end of the input. -/
def gfin : GSt m → List B := fun _ => []

/-- The output for one copy with `n` letters in segment `i`. -/
def gseg (i n : ℕ) : List B := a i ++ ((List.replicate n (e i)).flatten ++ b i)

theorem g_first_tail (l : List L) (rest : List (Bool ⊕ L)) :
    trRun (gδ m hd f0 f1 a e b) (gfin m) (.inl (some true)) (l.map Sum.inr ++ rest) =
      (l.map f1).flatten ++ trRun (gδ m hd f0 f1 a e b) (gfin m) (.inl (some true)) rest := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show f1 x ++ trRun (gδ m hd f0 f1 a e b) (gfin m) (.inl (some true))
      (l.map Sum.inr ++ rest) = _
    rw [ih]
    simp

theorem g_first (l : List L) (rest : List (Bool ⊕ L)) :
    trRun (gδ m hd f0 f1 a e b) (gfin m) (.inl none)
        (Sum.inl false :: (l.map Sum.inr ++ Sum.inl true :: rest)) =
      hd ++ ((headFirst f0 f1 l).flatten ++
        trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr (gmk m 0)) rest) := by
  cases l with
  | nil => rfl
  | cons x l =>
    show hd ++ (f0 x ++ trRun (gδ m hd f0 f1 a e b) (gfin m) (.inl (some true))
      (l.map Sum.inr ++ Sum.inl true :: rest)) = _
    rw [g_first_tail]
    show hd ++ (f0 x ++ ((l.map f1).flatten ++ ([] ++
      trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr (gmk m 0)) rest))) = _
    simp [headFirst]

theorem g_letters (j : Fin (m + 1)) (l : List L) (rest : List (Bool ⊕ L)) :
    trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr j) (l.map Sum.inr ++ rest) =
      (List.replicate l.length (e j)).flatten ++
        trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr j) rest := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show e j ++ trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr j) (l.map Sum.inr ++ rest) = _
    rw [ih]
    simp [List.replicate_succ]

theorem g_copy (j : ℕ) (l : List L) (rest : List (Bool ⊕ L)) :
    trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr (gmk m j)) (copyOf l ++ rest) =
      gseg a e b (j % (m + 1)) l.length ++
        trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr (gmk m (j + 1))) rest := by
  have e0 : copyOf l ++ rest = Sum.inl false :: (l.map Sum.inr ++ Sum.inl true :: rest) := by
    simp [copyOf]
  rw [e0]
  show a (j % (m + 1)) ++ trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr (gmk m j))
    (l.map Sum.inr ++ Sum.inl true :: rest) = _
  rw [g_letters]
  show a (j % (m + 1)) ++ ((List.replicate l.length (e (j % (m + 1)))).flatten ++
    (b (j % (m + 1)) ++ trRun (gδ m hd f0 f1 a e b) (gfin m)
      (.inr (gmk m (j % (m + 1) + 1))) rest)) = _
  have h : gmk m (j % (m + 1) + 1) = gmk m (j + 1) := Fin.ext (Nat.mod_add_mod j (m + 1) 1)
  rw [h]
  simp [gseg]

theorem g_copies (l : List L) (d : ℕ) : ∀ (j : ℕ) (rest : List (Bool ⊕ L)),
    trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr (gmk m j))
        ((List.replicate d (copyOf l)).flatten ++ rest) =
      (List.range' j d).flatMap (fun i => gseg a e b (i % (m + 1)) l.length) ++
        trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr (gmk m (j + d))) rest := by
  induction d with
  | zero => intro j rest; rfl
  | succ d ih =>
    intro j rest
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, g_copy, ih,
      List.range'_succ, List.flatMap_cons, List.append_assoc]
    have h : j + 1 + d = j + (d + 1) := by omega
    rw [h]

theorem range_flatMap_congr {F F' : ℕ → List B} (k : ℕ) (h : ∀ i, i < k → F i = F' i) :
    (List.range k).flatMap F = (List.range k).flatMap F' :=
  List.flatMap_congr fun i hi => h i (List.mem_range.1 hi)

theorem g_blocks (l : List L) (K : ℕ) :
    trRun (gδ m hd f0 f1 a e b) (gfin m) (.inr (gmk m 0))
        (List.replicate ((m + 1) * K) (copyOf l)).flatten =
      (List.replicate K ((List.range (m + 1)).flatMap fun i => gseg a e b i l.length)).flatten := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h : (m + 1) * (K + 1) = (m + 1) + (m + 1) * K := by ring
    have h0 : gmk m (0 + (m + 1)) = gmk m 0 := Fin.ext (by simp [gmk])
    rw [h, List.replicate_add, List.flatten_append, g_copies, h0, ih, List.replicate_succ,
      List.flatten_cons, ← List.range_eq_range']
    congr 1
    exact range_flatMap_congr _ fun i hi => by rw [Nat.mod_eq_of_lt hi]

theorem g_total (l : List L) (K : ℕ) :
    trRun (gδ m hd f0 f1 a e b) (gfin m) (.inl none)
        (List.replicate ((m + 1) * K + 1) (copyOf l)).flatten =
      hd ++ ((headFirst f0 f1 l).flatten ++
        (List.replicate K
          ((List.range (m + 1)).flatMap fun i => gseg a e b i l.length)).flatten) := by
  have e0 : (List.replicate ((m + 1) * K + 1) (copyOf l)).flatten =
      Sum.inl false :: (l.map Sum.inr ++ Sum.inl true ::
        (List.replicate ((m + 1) * K) (copyOf l)).flatten) := by
    rw [Nat.add_comm, List.replicate_add]
    simp [copyOf]
  rw [e0, g_first, g_blocks]

end gen

/-! ### The bits of a block -/

/-- The constant part of the references of the copy gates of segment `i`. -/
def cst (κ g i : ℕ) : ℕ :=
  if i < 2 * κ then 2 * g + κ - 1 else if i < 4 * κ then g + 2 * κ - 1 else 3 * κ - 1

/-- What is written before the long run of segment `i`. -/
def aF (κ : ℕ) (lg : List RGate) (i : ℕ) : List Bool :=
  if i < 6 * κ then
    (if i % 2 = 0 then [true, false, false] else []) ++
      List.replicate (cst κ (4 * κ + lg.length) i) true
  else encode (List.replicate κ (gCopy (4 * κ - 1)) ++ lg)

/-- What is written for each letter in segment `i`. -/
def eF (κ : ℕ) (lg : List RGate) (i : ℕ) : List Bool :=
  if i < 6 * κ then List.replicate (4 * κ + lg.length) true else []

/-- What is written after the long run of segment `i`. -/
def bF (κ : ℕ) (i : ℕ) : List Bool := if i < 6 * κ then [false] else []

theorem enc_group (r k : ℕ) :
    ((List.range (2 * k)).flatMap fun i =>
        (if i % 2 = 0 then [true, false, false] else []) ++ (List.replicate r true ++ [false])) =
      encode (List.replicate k (gCopy r)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := rfl
    have h0 : 2 * k % 2 = 0 := by omega
    rw [h, List.range_succ, List.range_succ, List.flatMap_append, List.flatMap_append, ih,
      List.replicate_succ', encode_append]
    simp [encode, encGate, gCopy, gAnd, h0]

theorem seg_lt (κ : ℕ) (lg : List RGate) (i n : ℕ) (hi : i < 6 * κ) :
    gseg (aF κ lg) (eF κ lg) (bF κ) i n =
      (if i % 2 = 0 then [true, false, false] else []) ++
        (List.replicate (cst κ (4 * κ + lg.length) i + n * (4 * κ + lg.length)) true ++
          [false]) := by
  unfold gseg aF eF bF
  simp only [hi, ↓reduceIte]
  rw [List.flatten_replicate_replicate, List.append_assoc,
    ← List.append_assoc (List.replicate _ true) (List.replicate _ true),
    List.replicate_append_replicate]

theorem seg_last (κ : ℕ) (lg : List RGate) (n : ℕ) :
    gseg (aF κ lg) (eF κ lg) (bF κ) (6 * κ) n =
      encode (List.replicate κ (gCopy (4 * κ - 1)) ++ lg) := by
  simp [gseg, aF, eF, bF]

theorem block_bits (κ : ℕ) (hκ : 0 < κ) (lg : List RGate) (n : ℕ) :
    ((List.range (6 * κ + 1)).flatMap fun i => gseg (aF κ lg) (eF κ lg) (bF κ) i n) =
      encode (blockOf κ lg (n + 2)) := by
  have hmul2 : (n + 2) * (4 * κ + lg.length) =
      n * (4 * κ + lg.length) + 2 * (4 * κ + lg.length) := by ring
  have hmul1 : (n + 1) * (4 * κ + lg.length) =
      n * (4 * κ + lg.length) + (4 * κ + lg.length) := by ring
  have g0 : ((List.range (2 * κ)).flatMap fun i => gseg (aF κ lg) (eF κ lg) (bF κ) i n) =
      encode (List.replicate κ (gCopy ((n + 2) * (4 * κ + lg.length) + κ - 1))) := by
    rw [← enc_group]
    refine range_flatMap_congr _ fun i hi => ?_
    rw [seg_lt κ lg i n (by omega)]
    have hc : cst κ (4 * κ + lg.length) i + n * (4 * κ + lg.length) =
        (n + 2) * (4 * κ + lg.length) + κ - 1 := by
      unfold cst
      simp only [hi, ↓reduceIte]
      omega
    rw [hc]
  have g1 : ((List.range (2 * κ)).flatMap fun i =>
        gseg (aF κ lg) (eF κ lg) (bF κ) (2 * κ + i) n) =
      encode (List.replicate κ (gCopy ((n + 1) * (4 * κ + lg.length) + 2 * κ - 1))) := by
    rw [← enc_group]
    refine range_flatMap_congr _ fun i hi => ?_
    rw [seg_lt κ lg (2 * κ + i) n (by omega)]
    have hc : cst κ (4 * κ + lg.length) (2 * κ + i) + n * (4 * κ + lg.length) =
        (n + 1) * (4 * κ + lg.length) + 2 * κ - 1 := by
      unfold cst
      split_ifs <;> omega
    have hp : (2 * κ + i) % 2 = i % 2 := by omega
    rw [hc, hp]
  have g2 : ((List.range (2 * κ)).flatMap fun i =>
        gseg (aF κ lg) (eF κ lg) (bF κ) (2 * κ + 2 * κ + i) n) =
      encode (List.replicate κ (gCopy (n * (4 * κ + lg.length) + 3 * κ - 1))) := by
    rw [← enc_group]
    refine range_flatMap_congr _ fun i hi => ?_
    rw [seg_lt κ lg (2 * κ + 2 * κ + i) n (by omega)]
    have hc : cst κ (4 * κ + lg.length) (2 * κ + 2 * κ + i) + n * (4 * κ + lg.length) =
        n * (4 * κ + lg.length) + 3 * κ - 1 := by
      unfold cst
      split_ifs <;> omega
    have hp : (2 * κ + 2 * κ + i) % 2 = i % 2 := by omega
    rw [hc, hp]
  have h6 : 6 * κ = 2 * κ + 2 * κ + 2 * κ := by omega
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, seg_last]
  rw [h6, List.range_add, List.range_add, List.flatMap_append, List.flatMap_append,
    List.flatMap_map, List.flatMap_map, g0, g1, g2]
  show _ = encode (List.replicate κ (gCopy ((n + 2) * (4 * κ + lg.length) + κ - 1)) ++
    (List.replicate κ (gCopy ((n + 1) * (4 * κ + lg.length) + 2 * κ - 1)) ++
    (List.replicate κ (gCopy (n * (4 * κ + lg.length) + 3 * κ - 1)) ++
    (List.replicate κ (gCopy (4 * κ - 1)) ++ lg))))
  simp only [encode_append, List.append_assoc]

/-! ### The pipeline -/

/-- Padding by a polynomial. -/
noncomputable def padF (A : Type) (P : Polynomial ℕ) (x : List A) : List (Option A) :=
  List.replicate (P.eval x.length) none ++ x.map some

/-- The number of copies: `(6 κ + 1) S ^ 2 + 1`. -/
noncomputable def copyPoly (κ : ℕ) : Polynomial ℕ :=
  Polynomial.C (6 * κ + 1) * Polynomial.X ^ 2 + 1

theorem syms_eq (P1 P2 : Polynomial ℕ) (x : List Bool) :
    (padF (Option Bool) P2 (padF Bool P1 x.reverse)).reverse = syms P1 P2 x := by
  have h : (fun b : Bool => some (some b)) = some ∘ some := rfl
  simp [padF, syms, Nat.add_comm, h]

theorem encode_flatten (l : List (List RGate)) : encode l.flatten = (l.map encode).flatten := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [List.flatten_cons, encode_append, ih]; rfl

theorem encode_headFirst (g κ : ℕ) (sp0 sp1 : Option (Option Bool) → PCell κ)
    (l : List (Option (Option Bool))) :
    encode ((headFirst sp0 sp1 l).flatMap (pcellGates g κ)) =
      (headFirst (fun s => encode (pcellGates g κ (sp0 s)))
        (fun s => encode (pcellGates g κ (sp1 s))) l).flatten := by
  cases l with
  | nil => rfl
  | cons s l =>
    show encode (pcellGates g κ (sp0 s) ++ (l.map sp1).flatMap (pcellGates g κ)) = _
    rw [encode_append, List.flatMap_map, List.flatMap_def, encode_flatten]
    simp [headFirst, Function.comp_def]

/-- The whole pipeline writes the code of the tableau circuit. -/
theorem tab_pipeline (κ : ℕ) (hκ : 0 < κ) (lg : List RGate) (u0 : Fin κ → Bool)
    (sp0 sp1 : Option (Option Bool) → PCell κ) (P1 P2 : Polynomial ℕ) (x : List Bool) :
    trRun (gδ (6 * κ)
          (encode ((List.replicate 3 (PCell.const u0)).flatMap
            (pcellGates (4 * κ + lg.length) κ)))
          (fun s => encode (pcellGates (4 * κ + lg.length) κ (sp0 s)))
          (fun s => encode (pcellGates (4 * κ + lg.length) κ (sp1 s)))
          (aF κ lg) (eF κ lg) (bF κ)) (gfin (6 * κ)) (.inl none)
        (repFun (padF (Bool ⊕ Option (Option Bool)) (copyPoly κ)
          (trRun wrapδ wrapFin false
            (padF (Option Bool) P2 (padF Bool P1 x.reverse)).reverse))) =
      tabFun κ lg u0 sp0 sp1 P1 P2 x := by
  rw [syms_eq, wrap_eq]
  unfold padF
  rw [gen_repFun_pad, copyOf_length]
  have hq : (copyPoly κ).eval ((syms P1 P2 x).length + 2) =
      (6 * κ + 1) * (((syms P1 P2 x).length + 2) * ((syms P1 P2 x).length + 2)) + 1 := by
    simp [copyPoly, pow_two]
  rw [hq, g_total, block_bits κ hκ]
  unfold tabFun tabGates
  rw [List.flatMap_append, encode_append, encode_append, encode_headFirst, encode_flatten,
    List.map_replicate, List.append_assoc]

theorem computable_congr {f f' : List Bool → List Bool}
    (h : TM2ComputableInPolyTime encodeBits encodeBits f) (e : ∀ x, f x = f' x) :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits f') := by
  obtain rfl : f = f' := funext e
  exact ⟨h⟩

/-- The generator of the tableau circuit is computable in polynomial time,
given machines for reversal and for repetition. -/
theorem tabFun_computable
    (hrev : ∀ (A : Type) [Fintype A],
      Nonempty (TM2ComputableInPolyTime (id : List A → List A) (id : List A → List A) List.reverse))
    (hrep : ∀ (A : Type) [Fintype A],
      Nonempty (TM2ComputableInPolyTime (id : List (Option A) → List (Option A))
        (id : List A → List A) repFun))
    (κ : ℕ) (hκ : 0 < κ) (lg : List RGate) (u0 : Fin κ → Bool)
    (sp0 sp1 : Option (Option Bool) → PCell κ) (P1 P2 : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (tabFun κ lg u0 sp0 sp1 P1 P2)) := by
  obtain ⟨h1⟩ := hrev Bool
  obtain ⟨h2⟩ := Universal.padPoly Bool P1
  obtain ⟨h3⟩ := Universal.padPoly (Option Bool) P2
  obtain ⟨h4⟩ := hrev (Option (Option Bool))
  have h5 := Universal.transducerComputable
    (id : List (Option (Option Bool)) → List (Option (Option Bool)))
    (wrapδ (L := Option (Option Bool))) wrapFin false
  obtain ⟨h6⟩ := Universal.padPoly (Bool ⊕ Option (Option Bool)) (copyPoly κ)
  obtain ⟨h7⟩ := hrep (Bool ⊕ Option (Option Bool))
  have h8 := Universal.transducerComputable
    (id : List (Bool ⊕ Option (Option Bool)) → List (Bool ⊕ Option (Option Bool)))
    (gδ (6 * κ)
      (encode ((List.replicate 3 (PCell.const u0)).flatMap (pcellGates (4 * κ + lg.length) κ)))
      (fun s => encode (pcellGates (4 * κ + lg.length) κ (sp0 s)))
      (fun s => encode (pcellGates (4 * κ + lg.length) κ (sp1 s)))
      (aF κ lg) (eF κ lg) (bF κ)) (gfin (6 * κ)) (.inl none)
  have h := compComputableInPolyTime (compComputableInPolyTime (compComputableInPolyTime
    (compComputableInPolyTime (compComputableInPolyTime (compComputableInPolyTime
      (compComputableInPolyTime h1 h2) h3) h4) h5) h6) h7) h8
  exact computable_congr h (tab_pipeline κ hκ lg u0 sp0 sp1 P1 P2)

end CSat

end

/-! ## Part 11. Assembly -/

section

open Turing Computability

namespace CSat

/-! ### Assembly -/

theorem getD_map_enc {V W : Type} (f : V → W) (L : List V) (i : ℕ) (d : V) :
    (L.map f).getD i (f d) = f (L.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> rfl

theorem caStep_map {V W : Type} (enc : V → W) (F : V → V → V → V → V) (Fb : W → W → W → W → W)
    (h : ∀ a b c d, Fb (enc a) (enc b) (enc c) (enc d) = enc (F a b c d)) (S : ℕ) (dflt : V)
    (L : List V) :
    (caStep F S dflt L).map enc = caStep Fb S (enc dflt) (L.map enc) := by
  unfold caStep
  rw [List.map_cons, getD_map_enc, getD_map_enc, getD_map_enc, getD_map_enc, h]

theorem caStep_iter_map {V W : Type} (enc : V → W) (F : V → V → V → V → V)
    (Fb : W → W → W → W → W)
    (h : ∀ a b c d, Fb (enc a) (enc b) (enc c) (enc d) = enc (F a b c d)) (S : ℕ) (dflt : V)
    (N : ℕ) (L : List V) :
    ((caStep F S dflt)^[N] L).map enc = (caStep Fb S (enc dflt))^[N] (L.map enc) := by
  induction N generalizing L with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, caStep_map enc F Fb h]

/-- The encoding of a cell with flag as a bit vector: one-hot for the cell,
then the flag as last bit. -/
noncomputable def encE (T : Type) [Fintype T] (x : T × Bool) : Fin (Fintype.card T + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool)
    (fun i : Fin (Fintype.card T) => decide (Fintype.equivFin T x.1 = i)) x.2

theorem encE_last (T : Type) [Fintype T] (x : T × Bool) (h : Fintype.card T + 1 - 1 < Fintype.card T + 1) :
    encE T x ⟨Fintype.card T + 1 - 1, h⟩ = x.2 := by
  have e : (⟨Fintype.card T + 1 - 1, h⟩ : Fin (Fintype.card T + 1)) = Fin.last _ := by
    apply Fin.ext
    simp
  rw [e]
  unfold encE
  exact Fin.snoc_last (α := fun _ => Bool) _ _

theorem encE_inj (T : Type) [Fintype T] : Function.Injective (encE T) := by
  intro x y h
  have h2 : x.2 = y.2 := by
    have := congrFun h (Fin.last _)
    unfold encE at this
    rwa [Fin.snoc_last (α := fun _ => Bool), Fin.snoc_last (α := fun _ => Bool)] at this
  have h1 : x.1 = y.1 := by
    have := congrFun h (Fin.castSucc (Fintype.equivFin T x.1))
    unfold encE at this
    rw [Fin.snoc_castSucc (α := fun _ => Bool), Fin.snoc_castSucc (α := fun _ => Bool)] at this
    simp only [decide_true, true_eq_decide_iff] at this
    exact ((Fintype.equivFin T).injective this).symm
  exact Prod.ext h1 h2

/-- The local rule transported to bit vectors. -/
noncomputable def FbE {Γ Λ : Type} [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (accept : Λ → Bool)
    (u1 u2 u3 u4 : Fin (Fintype.card (TCell Γ Λ) + 1) → Bool) :
    Fin (Fintype.card (TCell Γ Λ) + 1) → Bool :=
  encE (TCell Γ Λ) (Floc M accept (Function.invFun (encE (TCell Γ Λ)) u1)
    (Function.invFun (encE (TCell Γ Λ)) u2) (Function.invFun (encE (TCell Γ Λ)) u3)
    (Function.invFun (encE (TCell Γ Λ)) u4))

theorem FbE_enc {Γ Λ : Type} [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (accept : Λ → Bool) (a b c d : TCell Γ Λ × Bool) :
    FbE M accept (encE _ a) (encE _ b) (encE _ c) (encE _ d) = encE _ (Floc M accept a b c d) := by
  have hl := Function.leftInverse_invFun (encE_inj (TCell Γ Λ))
  unfold FbE
  rw [hl a, hl b, hl c, hl d]

/-- First-layer cell for a symbol of the first layer. -/
def spc {Γ : Type} [Inhabited Γ] {κ : ℕ} (embed : Bool ⊕ Bool → Γ) (c : Γ → Fin κ → Bool) :
    Option (Option Bool) → PCell κ
  | some (some b) => .const (c (embed (Sum.inl b)))
  | some none => .inp (fun v => c (embed (Sum.inr v)))
  | none => .const (c default)

/-- The tape symbols of the first layer on the input bits `y`. -/
def svals {Γ : Type} [Inhabited Γ] (embed : Bool ⊕ Bool → Γ) :
    List (Option (Option Bool)) → List Bool → List Γ
  | [], _ => []
  | some (some b) :: l, y => embed (Sum.inl b) :: svals embed l y
  | some none :: l, y => embed (Sum.inr (y.headD false)) :: svals embed l y.tail
  | none :: l, y => default :: svals embed l y

theorem pvals_spc {Γ : Type} [Inhabited Γ] {κ : ℕ} (embed : Bool ⊕ Bool → Γ)
    (c : Γ → Fin κ → Bool) (l : List (Option (Option Bool))) (y : List Bool) :
    pvals (l.map (spc embed c)) y = (svals embed l y).map c := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    rcases a with _ | _ | b
    · show c default :: pvals (l.map (spc embed c)) y = _
      rw [ih]; rfl
    · show c (embed (Sum.inr (y.headD false))) :: pvals (l.map (spc embed c)) y.tail = _
      rw [ih]; rfl
    · show c (embed (Sum.inl b)) :: pvals (l.map (spc embed c)) y = _
      rw [ih]; rfl

theorem pvals_headFirst {Γ : Type} [Inhabited Γ] {κ : ℕ} (embed : Bool ⊕ Bool → Γ)
    (c0 c1 : Γ → Fin κ → Bool) (l : List (Option (Option Bool))) (y : List Bool) :
    pvals (headFirst (spc embed c0) (spc embed c1) l) y = headFirst c0 c1 (svals embed l y) := by
  cases l with
  | nil => rfl
  | cons a l =>
    rcases a with _ | _ | b
    · show c0 default :: pvals (l.map (spc embed c1)) y = _
      rw [pvals_spc]; rfl
    · show c0 (embed (Sum.inr (y.headD false))) :: pvals (l.map (spc embed c1)) y.tail = _
      rw [pvals_spc]; rfl
    · show c0 (embed (Sum.inl b)) :: pvals (l.map (spc embed c1)) y = _
      rw [pvals_spc]; rfl

theorem svals_inst {Γ : Type} [Inhabited Γ] (embed : Bool ⊕ Bool → Γ) (x : List Bool)
    (l : List (Option (Option Bool))) (y : List Bool) :
    svals embed (x.map (fun b => some (some b)) ++ l) y =
      x.map (fun b => embed (Sum.inl b)) ++ svals embed l y := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    show embed (Sum.inl b) :: svals embed (x.map (fun b => some (some b)) ++ l) y = _
    rw [ih]; rfl

theorem svals_cert {Γ : Type} [Inhabited Γ] (embed : Bool ⊕ Bool → Γ) (k : ℕ)
    (l : List (Option (Option Bool))) (y : List Bool) :
    svals embed (List.replicate k (some none) ++ l) y =
      (List.range k).map (fun i => embed (Sum.inr (y.getD i false))) ++
        svals embed l (y.drop k) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    show embed (Sum.inr (y.headD false)) ::
      svals embed (List.replicate k (some none) ++ l) y.tail = _
    rw [ih, List.range_succ_eq_map]
    cases y <;> simp [Function.comp_def]

theorem svals_blank {Γ : Type} [Inhabited Γ] (embed : Bool ⊕ Bool → Γ) (m : ℕ) (y : List Bool) :
    svals embed (List.replicate m none) y = List.replicate m default := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show default :: svals embed (List.replicate m none) y = _
    rw [ih]; rfl

theorem svals_syms {Γ : Type} [Inhabited Γ] (embed : Bool ⊕ Bool → Γ) (P1 P2 : Polynomial ℕ)
    (x y : List Bool) :
    svals embed (syms P1 P2 x) y =
      (encodePair (x, (List.range (P1.eval x.length)).map (fun i => y.getD i false))).map embed ++
        List.replicate (P2.eval (x.length + P1.eval x.length)) default := by
  unfold syms
  rw [svals_inst, svals_cert, svals_blank]
  simp [encodePair, Function.comp_def]

theorem headFirst_getElem? {α β : Type} (f0 f1 : α → β) (l : List α) (i : ℕ) :
    (headFirst f0 f1 l)[i]? = (l[i]?).map (if i = 0 then f0 else f1) := by
  cases l with
  | nil => simp [headFirst]
  | cons a l => cases i <;> simp [headFirst]

theorem first_layer {Γ Λ W : Type} [Inhabited Γ] [Inhabited Λ] (enc : TCell Γ Λ × Bool → W)
    (zs : List Γ) (m S : ℕ) (hS : S + 1 = 3 + zs.length + m) :
    List.replicate 3 (enc ((default, none), false)) ++
      headFirst (fun a => enc ((a, some default), false)) (fun a => enc ((a, none), false))
        (zs ++ List.replicate m default) = (pre0 zs S).map enc := by
  apply List.ext_getElem?
  intro i
  unfold pre0
  rw [List.map_map, List.getElem?_map]
  by_cases h3 : i < 3
  · rw [List.getElem?_append_left (by simpa using h3)]
    have h4 : i < S + 1 := by omega
    interval_cases i <;> simp [h4]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel,
      headFirst_getElem?]
    by_cases hj : j < zs.length
    · have h4 : j + 3 < S + 1 := by omega
      rw [List.getElem?_append_left hj]
      cases j with
      | zero => simp [h4, hj]
      | succ j => simp [h4, hj]
    · by_cases hm : j < zs.length + m
      · have h4 : j + 3 < S + 1 := by omega
        have h5 : j - zs.length < m := by omega
        have h6 : zs.length ≤ j := by omega
        rw [List.getElem?_append_right h6]
        cases j with
        | zero =>
          have hm0 : 0 < m := by omega
          simp [h4, h6, hm0]
        | succ j => simp [h4, h5, h6]
      · have h4 : ¬ j + 3 < S + 1 := by omega
        have h5 : ¬ j - zs.length < m := by omega
        have h6 : zs.length ≤ j := by omega
        rw [List.getElem?_append_right h6]
        simp [h4, h5]

theorem headFirst_length {α β : Type} (f0 f1 : α → β) (l : List α) :
    (headFirst f0 f1 l).length = l.length := by
  cases l <;> simp [headFirst]

theorem headD_map_enc {V W : Type} (f : V → W) (L : List V) (d : V) :
    (L.map f).headD (f d) = f (L.headD d) := by
  cases L <;> rfl

theorem pvals_specs {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {κ : ℕ}
    (enc : TCell Γ Λ × Bool → Fin κ → Bool) (embed : Bool ⊕ Bool → Γ) (P1 P2 : Polynomial ℕ)
    (x y : List Bool) :
    pvals (List.replicate 3 (PCell.const (enc ((default, none), false))) ++
      headFirst (spc embed (fun a => enc ((a, some default), false)))
        (spc embed (fun a => enc ((a, none), false))) (syms P1 P2 x)) y =
      (pre0 ((encodePair (x, (List.range (P1.eval x.length)).map
        (fun i => y.getD i false))).map embed) ((syms P1 P2 x).length + 2)).map enc := by
  have e : pvals (List.replicate 3 (PCell.const (enc ((default, none), false))) ++
      headFirst (spc embed (fun a => enc ((a, some default), false)))
        (spc embed (fun a => enc ((a, none), false))) (syms P1 P2 x)) y =
      List.replicate 3 (enc ((default, none), false)) ++
        pvals (headFirst (spc embed (fun a => enc ((a, some default), false)))
        (spc embed (fun a => enc ((a, none), false))) (syms P1 P2 x)) y := rfl
  rw [e, pvals_headFirst, svals_syms]
  apply first_layer
  simp [syms, encodePair]
  omega

/-- The evaluation of the tableau circuit is the verifier's answer on the
certificate read by the input gates. -/
theorem tab_eval {Γ Λ : Type} [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (embed : Bool ⊕ Bool → Γ) (accept : Λ → Bool) (q P1 : Polynomial ℕ)
    (V : List Bool × List Bool → Bool)
    (hrun : ∀ a, ∃ n ≤ q.eval (encodePair a).length, ∃ c : TM0.Cfg Γ Λ,
      (flip bind (TM0.step M))^[n] (some (TM0.init ((encodePair a).map embed))) = some c ∧
      TM0.step M c = none ∧ accept c.q = V a)
    (lg : List RGate) (hlg : LgSpec (Fintype.card (TCell Γ Λ) + 1) (FbE M accept) lg)
    (x y : List Bool) :
    evalCode (tabFun (Fintype.card (TCell Γ Λ) + 1) lg (encE (TCell Γ Λ) ((default, none), false))
      (spc embed (fun a => encE (TCell Γ Λ) ((a, some default), false)))
      (spc embed (fun a => encE (TCell Γ Λ) ((a, none), false))) P1
      (Polynomial.C 2 * q + Polynomial.C 8) x) y =
      V (x, (List.range (P1.eval x.length)).map (fun i => y.getD i false)) := by
  obtain ⟨n, hn, c, hc, hh, hacc⟩ := hrun (x, (List.range (P1.eval x.length)).map
    (fun i => y.getD i false))
  have hzl : (encodePair (x, (List.range (P1.eval x.length)).map
      (fun i => y.getD i false))).length = x.length + P1.eval x.length := by
    simp [encodePair]
  have hsl : (syms P1 (Polynomial.C 2 * q + Polynomial.C 8) x).length =
      x.length + P1.eval x.length + (2 * q.eval (x.length + P1.eval x.length) + 8) := by
    simp [syms]
    omega
  rw [hzl] at hn
  unfold tabFun tabGates
  rw [evalCode_encode, ca_out _ (FbE M accept) lg hlg (Nat.succ_pos _) _ (by omega) _
    (by simp [headFirst_length]) (encE (TCell Γ Λ) ((default, none), false)),
    pvals_specs (encE (TCell Γ Λ)) embed, ← List.map_reverse,
    ← caStep_iter_map (encE (TCell Γ Λ)) (Floc M accept) (FbE M accept) (FbE_enc M accept),
    headD_map_enc, encE_last, ← hacc]
  refine tableau_acc M accept _ (q.eval (x.length + P1.eval x.length)) _ _ n c hn hc hh ?_ ?_
  · rw [List.length_map, hzl, hsl]
    omega
  · rw [hsl]
    apply Nat.mul_le_mul_right
    omega

/-- The reduction for a verifier given by a single-tape machine. -/
theorem reduction_exists {Γ Λ : Type} [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (embed : Bool ⊕ Bool → Γ) (accept : Λ → Bool) (q p : Polynomial ℕ)
    (V : List Bool × List Bool → Bool)
    (hrun : ∀ a, ∃ n ≤ q.eval (encodePair a).length, ∃ c : TM0.Cfg Γ Λ,
      (flip bind (TM0.step M))^[n] (some (TM0.init ((encodePair a).map embed))) = some c ∧
      TM0.step M c = none ∧ accept c.q = V a) :
    ∃ r : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime encodeBits encodeBits r) ∧
      ∀ x, (∃ d : List Bool, d.length = 2 * p.eval x.length ∧ V (x, d) = true) ↔
        r x ∈ CircuitSat := by
  obtain ⟨lg, hlg⟩ := exists_lg (Fintype.card (TCell Γ Λ) + 1) (FbE M accept)
  refine ⟨tabFun (Fintype.card (TCell Γ Λ) + 1) lg (encE (TCell Γ Λ) ((default, none), false))
      (spc embed (fun a => encE (TCell Γ Λ) ((a, some default), false)))
      (spc embed (fun a => encE (TCell Γ Λ) ((a, none), false))) (Polynomial.C 2 * p)
      (Polynomial.C 2 * q + Polynomial.C 8),
    tabFun_computable (fun A _ => revComputable A) (fun A _ => repComputable A) _
      (Nat.succ_pos _) _ _ _ _ _ _, fun x => ?_⟩
  have hP : (Polynomial.C 2 * p).eval x.length = 2 * p.eval x.length := by simp
  constructor
  · rintro ⟨d, hd, hV⟩
    refine ⟨d, ?_⟩
    rw [tab_eval M embed accept q _ V hrun lg hlg, hP, ← hd]
    have e : (List.range d.length).map (fun i => d.getD i false) = d := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [List.getD_eq_getElem?_getD, h2]
    rw [e]
    exact hV
  · rintro ⟨y, hy⟩
    rw [tab_eval M embed accept q _ V hrun lg hlg] at hy
    exact ⟨_, by rw [List.length_map, List.length_range, hP], hy⟩

end CSat

theorem inNP_circuitSat : InNP CircuitSat := by
  refine ⟨fun p => CSat.evalCode p.1 p.2, Polynomial.X, CSat.evalComputable, fun w => ?_⟩
  rw [CSat.circuitSat_iff]
  simp

theorem npHard_circuitSat : NPHard CircuitSat := by
  intro A hA
  obtain ⟨V, p, hV, hAx⟩ := CSat.inNP_exact hA
  obtain ⟨Γ, Λ, _, _, _, _, M, embed, accept, q, -, -, hrun⟩ := hV
  obtain ⟨r, hr, hc⟩ := CSat.reduction_exists M embed accept q p V hrun
  exact ⟨r, hr, fun x => (hAx x).trans (hc x)⟩

theorem circuitSat_npComplete : NPComplete CircuitSat := ⟨inNP_circuitSat, npHard_circuitSat⟩

theorem pEqNP_iff_inP_circuitSat : PEqNP ↔ InP CircuitSat :=
  pEqNP_iff_npComplete_inP circuitSat_npComplete

end

#print axioms inNP_circuitSat
#print axioms npHard_circuitSat
#print axioms circuitSat_npComplete
#print axioms pEqNP_iff_inP_circuitSat
#print axioms CSat.encCircuit_mem
#print axioms CSat.circuitSat_iff
#print axioms CSat.circuitSat_ne_zero
#print axioms CSat.circuitSat_ne_top
#print axioms CSat.evalComputable
#print axioms CSat.ca_out
#print axioms CSat.tableau_acc
#print axioms CSat.inNP_exact
#print axioms CSat.revComputable
#print axioms CSat.repComputable
#print axioms CSat.tabFun_computable
#print axioms CSat.exists_lg
#print axioms CSat.ca_rep
#print axioms CSat.tab_eval
#print axioms CSat.reduction_exists

end PvsNpCertificates
