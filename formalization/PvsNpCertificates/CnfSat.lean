module

public import PvsNpCertificates.CircuitSat
public import PvsNpCertificates.Closure
import Mathlib.Tactic

/-!
NP-completeness of CNF satisfiability and of 3-CNF satisfiability, for the
classes of `Statement.lean`:

    theorem cnfSat_npComplete : NPComplete CnfSat
    theorem pEqNP_iff_inP_cnfSat : PEqNP ↔ InP CnfSat
    theorem threeSat_npComplete : NPComplete ThreeSat
    theorem pEqNP_iff_inP_threeSat : PEqNP ↔ InP ThreeSat

All four are proved unconditionally in this file, on top of
`circuitSat_npComplete` (`CircuitSat.lean`). Every stage is complete: the
semantics and soundness of the code format, the Tseitin correctness proof,
both reductions as polynomial-time machines, membership in NP, and the 3-CNF
refinement. This is classical material (Cook 1971, Levin 1973, Tseitin 1968;
3-SAT is in Karp 1972). Nothing here bears on whether P = NP.

## The languages

Semantic objects (`namespace CnfS`). A literal is a pair `(s, v)` of a sign
(`true` = positive) and a variable index `v : ℕ`. A clause is a list of
literals, a formula (`Cnf`) a list of clauses. An assignment is a function
`σ : ℕ → Bool`. `cnfEval σ f` is true when every clause contains a literal
`(s, v)` with `σ v = s`. The empty clause is false and the empty formula is
true. Repeated literals, clauses containing a variable in both signs and
repeated clauses are allowed. `Satisfiable f` means `∃ σ, cnfEval σ f = true`.

Code format. Variable indices are absolute and written in unary.

* A literal `(s, v)` is coded as `true`, the bit `s`, `true ^ v`, `false`.
* A clause is coded as the codes of its literals followed by `false`.
* A formula is coded as the concatenation of the codes of its clauses
  (`encodeCnf`).

The decoder `decodeCnf` is a total function on bitstrings. It reads tokens
(`toks`): at a token boundary `false` closes the current clause and `true`
starts a literal, whose next bit is the sign and whose index is the number of
`true`s up to the next `false`. Whatever follows the last clause-closing
`false` is ignored: a literal cut short by the end of the string is dropped,
and so are the literals of a clause that is never closed. Hence every
bitstring codes a formula, and `decodeCnf (encodeCnf f) = f`
(`CnfS.decodeCnf_encodeCnf`).

    def CnfSat : Language Bool := {w | CnfS.Satisfiable (CnfS.decodeCnf w)}
    def ThreeSat : Language Bool :=
      {w | (∀ c ∈ CnfS.decodeCnf w, c.length ≤ 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}

Soundness with respect to the standard semantics: for every formula `f`,
`encodeCnf f ∈ CnfSat ↔ Satisfiable f` and
`encodeCnf f ∈ ThreeSat ↔ (∀ c ∈ f, c.length ≤ 3) ∧ Satisfiable f`
(`CnfS.encodeCnf_mem_cnfSat`, `CnfS.encodeCnf_mem_threeSat`).

Conventions a reader must know.

* Membership of an ill-formed string is membership of the formula that the
  total decoder returns. For instance a string consisting of unclosed
  literals decodes to the empty formula and is in both languages
  (`CnfS.unterminated_mem_cnfSat`).
* `ThreeSat` means at most three literals per clause, not exactly three. The
  width condition is on the decoded formula, so an unclosed final clause of
  any width is ignored. A code with a closed clause of four or more literals
  is not in `ThreeSat`, even if the formula is satisfiable
  (`CnfS.wide_notMem_threeSat`).
* Because indices are unary, the code of a formula over variables up to `n`
  can be longer than a binary code by a factor of order `n / log n`. The
  binary-index variant is not formalized.
* A satisfiable code has a satisfying assignment given by a bitstring no
  longer than the code, read with default `false` (`CnfS.cnfSat_iff_list`).

## Outline of the proof

1. The counter machine (Part 2). `CnfS.absF` interprets a stream of
   instructions with two unary counters `c` and `t`: write a bit, increment
   `c`, move one unit from `c` to `t`, move `t` back, write `true ^ c`, write
   `true ^ t`. A hand-written five-stack machine writes the reversed output
   in quadratic time; composed with `CSat.revComputable` it computes
   `fun l => absF l 0 0` (`CnfS.absComputable`). This is
   the only new machine. It turns the relative back-references of circuit
   codes into absolute indices, and back.
2. Tseitin correctness (Part 3, no machines). For a gate list `gs`
   (`CSat.RGate`, all eight opcodes) the formula `CnfS.tseitin gs` uses
   variable `3 i + 3` for wire `i`, variables `3 i + 1` and `3 i + 2` as
   copies of the two wires referenced by gate `i`, and variable `0` for
   references before the first wire. It consists of two clauses per copy, the
   usual clauses of the gate over the three local variables (none for an
   input gate), a unit clause asserting the last wire (variable `0` if there
   is no gate) and the unit clause `¬ x₀`. Every clause has at most three
   literals (`CnfS.tseitin_width`), and `tseitin gs` is satisfiable exactly
   when some input makes the last wire of `gs` true (`CnfS.tseitin_sat`). The
   empty gate list gives the unsatisfiable formula `x₀ ∧ ¬ x₀`, matching
   `CSat.evalCode`.
3. The Tseitin reduction (Part 4). A finite-state transducer reads a circuit
   code exactly as `CSat.parse` does (including a final gate cut short and up
   to two stray bits) and emits an instruction stream; `absF` of that stream
   is `encodeCnf (tseitin (parse w))` (`CnfS.ts_red`). With
   `Universal.transducerComputable` and step 1 this gives
   `circuitSat_reducible_cnfSat` and, by the width bound, the same function
   reduces `CircuitSat` to `ThreeSat`.
4. Membership in NP (Part 5). No new verifier machine is written. Instead
   `CnfSat` is reduced to `CircuitSat`: the code `w` is padded with `|w|`
   marks (`Universal.padPoly`), a transducer emits one input gate per mark
   and then, per token, a constant number of gates maintaining "the current
   clause has a true literal" and "all closed clauses are true"; the
   reference from a literal to the input gate of its variable is computed by
   the counter machine. `CnfS.cc_eval` identifies the value of the resulting
   circuit on `y` with the value of the decoded formula under `y`, and
   `inNP_cnfSat` follows from `inNP_of_reducible` and `inNP_circuitSat`.
5. Width (Part 6). "Every clause of the decoded formula has at most three
   literals" is decided by a finite automaton (`inP_width3`), so
   `ThreeSat = Width3 ⊓ CnfSat` is in NP by `inNP_inf`.

Design alternatives that were rejected: a code format with clause-relative or
token-relative variable references, for which the Tseitin map is closer to a
finite-state transducer but which is not the standard format (and still
needs a wire's index written several times); and a dedicated Tseitin machine
plus a dedicated formula evaluator, which would need two machines instead of
one.
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. Formulas in conjunctive normal form, their codes and the languages -/

section

open Turing Computability

namespace CnfS

/-! ### Semantics -/

/-- A literal: a sign (`true` for a positive literal) and a variable index. -/
abbrev Lit : Type := Bool × ℕ

/-- A clause: a list of literals, read as their disjunction. -/
abbrev Clause : Type := List Lit

/-- A formula in conjunctive normal form: a list of clauses, read as their
conjunction. -/
abbrev Cnf : Type := List Clause

/-- The value of a literal under the assignment `σ`. -/
def litEval (σ : ℕ → Bool) (l : Lit) : Bool := σ l.2 == l.1

/-- The value of a clause: some literal is true. The empty clause is false. -/
def clauseEval (σ : ℕ → Bool) (c : Clause) : Bool := c.any (litEval σ)

/-- The value of a formula: every clause is true. The empty formula is true. -/
def cnfEval (σ : ℕ → Bool) (f : Cnf) : Bool := f.all (clauseEval σ)

/-- A formula is satisfiable if some assignment makes it true. -/
def Satisfiable (f : Cnf) : Prop := ∃ σ : ℕ → Bool, cnfEval σ f = true

/-! ### The code format -/

/-- The code of a literal: `true`, the sign, then the variable index `v` in
unary as `true ^ v` followed by `false`. -/
def encLit (l : Lit) : List Bool := true :: l.1 :: (List.replicate l.2 true ++ [false])

/-- The code of a clause: the codes of its literals, then `false`. -/
def encClause (c : Clause) : List Bool := c.flatMap encLit ++ [false]

/-- The code of a formula: the codes of its clauses. -/
def encodeCnf (f : Cnf) : List Bool := f.flatMap encClause

/-- The state of the tokeniser: expecting a token, expecting the sign of a
literal, or inside the unary index of a literal with sign `s`, having read
`k` marks. -/
inductive Mode
  | tok
  | sign
  | run (s : Bool) (k : ℕ)

/-- A token: a literal, or (`none`) the end of a clause. -/
abbrev Tok : Type := Option Lit

/-- Split a bitstring into tokens. Total: a literal cut short by the end of
the string is dropped. -/
def toks : Mode → List Bool → List Tok
  | _, [] => []
  | .tok, false :: w => none :: toks .tok w
  | .tok, true :: w => toks .sign w
  | .sign, s :: w => toks (.run s 0) w
  | .run s k, true :: w => toks (.run s (k + 1)) w
  | .run s k, false :: w => some (s, k) :: toks .tok w

/-- Group tokens into clauses; `cur` holds the literals of the clause being
read. Literals after the last end-of-clause token are dropped. -/
def grp : Clause → List Tok → Cnf
  | _, [] => []
  | cur, none :: l => cur :: grp [] l
  | cur, some x :: l => grp (cur ++ [x]) l

/-- The total decoder: the formula coded by a bitstring. Whatever follows the
last complete clause is ignored. -/
def decodeCnf (w : List Bool) : Cnf := grp [] (toks .tok w)

end CnfS

/-- CNF satisfiability: the bitstrings whose decoded formula is satisfiable. -/
def CnfSat : Language Bool := {w | CnfS.Satisfiable (CnfS.decodeCnf w)}

/-- 3-CNF satisfiability: the bitstrings whose decoded formula has at most
three literals in every clause and is satisfiable. -/
def ThreeSat : Language Bool :=
  {w | (∀ c ∈ CnfS.decodeCnf w, c.length ≤ 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}

namespace CnfS

/-! ### The instruction streams of the counter machine -/

/-- Instructions of the counter machine. It keeps two unary counters, `c`
and `t`, and writes bits. -/
inductive AbsI
  /-- Write the bit `b`. -/
  | lit (b : Bool)
  /-- Increment `c`. -/
  | tick
  /-- If `c > 0`, move one unit from `c` to `t`. -/
  | down
  /-- Move all of `t` back to `c`. -/
  | up
  /-- Write `true ^ c`. -/
  | emitC
  /-- Write `true ^ t`. -/
  | emitT
  deriving DecidableEq

instance : Fintype AbsI :=
  ⟨{.lit false, .lit true, .tick, .down, .up, .emitC, .emitT}, fun x => by
    cases x with
    | lit b => cases b <;> simp
    | _ => simp⟩

/-- The bits written by an instruction stream, started with counters `c`
and `t`. -/
def absF : List AbsI → ℕ → ℕ → List Bool
  | [], _, _ => []
  | .lit b :: l, c, t => b :: absF l c t
  | .tick :: l, c, t => absF l (c + 1) t
  | .down :: l, 0, t => absF l 0 t
  | .down :: l, c + 1, t => absF l c (t + 1)
  | .up :: l, c, t => absF l (c + t) 0
  | .emitC :: l, c, t => List.replicate c true ++ absF l c t
  | .emitT :: l, c, t => List.replicate t true ++ absF l c t

/-! ### The Tseitin formula of a gate list -/

/-- The two clauses stating that variable `3 i + k` equals variable `r`. -/
def aliasCl (i k r : ℕ) : Cnf :=
  [[(false, 3 * i + k), (true, r)], [(true, 3 * i + k), (false, r)]]

/-- The clauses stating that `z = 3 i + 3` is the value of the gate with the
given opcode on `α = 3 i + 1` and `β = 3 i + 2`. An input gate (opcode `000`)
is unconstrained. -/
def gateCl : Bool → Bool → Bool → ℕ → Cnf
  | false, false, false, _ => []
  | false, false, true, i => [[(true, 3 * i + 3), (true, 3 * i + 1)],
      [(false, 3 * i + 3), (false, 3 * i + 1)]]
  | false, true, false, i => [[(false, 3 * i + 3)]]
  | false, true, true, i => [[(true, 3 * i + 3)]]
  | true, false, false, i => [[(false, 3 * i + 3), (true, 3 * i + 1)],
      [(false, 3 * i + 3), (true, 3 * i + 2)],
      [(true, 3 * i + 3), (false, 3 * i + 1), (false, 3 * i + 2)]]
  | true, false, true, i => [[(true, 3 * i + 3), (false, 3 * i + 1)],
      [(true, 3 * i + 3), (false, 3 * i + 2)],
      [(false, 3 * i + 3), (true, 3 * i + 1), (true, 3 * i + 2)]]
  | true, true, false, i => [[(true, 3 * i + 3), (true, 3 * i + 1)],
      [(true, 3 * i + 3), (true, 3 * i + 2)],
      [(false, 3 * i + 3), (false, 3 * i + 1), (false, 3 * i + 2)]]
  | true, true, true, i => [[(false, 3 * i + 3), (true, 3 * i + 1), (true, 3 * i + 2)],
      [(false, 3 * i + 3), (false, 3 * i + 1), (false, 3 * i + 2)],
      [(true, 3 * i + 3), (false, 3 * i + 1), (true, 3 * i + 2)],
      [(true, 3 * i + 3), (true, 3 * i + 1), (false, 3 * i + 2)]]

/-- The clauses of gate number `i`. Wire `j` is variable `3 j + 3`; variable
`0` stands for a reference before the first wire. Variables `3 i + 1` and
`3 i + 2` are copies of the two referenced wires. -/
def gateClauses (i : ℕ) (g : CSat.RGate) : Cnf :=
  aliasCl i 1 (3 * (i - g.a)) ++ (aliasCl i 2 (3 * (i - g.b)) ++ gateCl g.o1 g.o2 g.o3 i)

/-- The clauses of a gate list whose first gate has number `i`. -/
def tsGates : ℕ → List CSat.RGate → Cnf
  | _, [] => []
  | i, g :: gs => gateClauses i g ++ tsGates (i + 1) gs

/-- The Tseitin formula of a gate list: the gate clauses, a unit clause
asserting the last wire (variable `0` if there is no gate), and a unit clause
forcing variable `0` to be false. -/
def tseitin (gs : List CSat.RGate) : Cnf :=
  tsGates 0 gs ++ [[(true, 3 * gs.length)], [(false, 0)]]

end CnfS

end

/-! ## Part 2. The counter machine computes `absF` in quadratic time -/

section

open Turing Computability

namespace CnfS

open StateTransition Function SingleTapeToStack

/-- The five stacks of the counter machine. -/
inductive AbsStk
  | inp | C | T | X | out
  deriving DecidableEq

instance : Fintype AbsStk :=
  ⟨{.inp, .C, .T, .X, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the counter machine. -/
inductive AbsLbl
  | main | e1C | e2C | e1T | e2T | up | dC | dT
  deriving DecidableEq

instance : Fintype AbsLbl :=
  ⟨{.main, .e1C, .e2C, .e1T, .e2T, .up, .dC, .dT}, fun k => by cases k <;> simp⟩

/-- Stack alphabets of the counter machine. -/
abbrev AbsΓ : AbsStk → Type
  | .inp => AbsI
  | .C => Unit
  | .T => Unit
  | .X => Unit
  | .out => Bool

/-- The register value recording that a unit was popped. -/
def absMark : Option Unit → Option AbsI := fun o => o.map fun _ => AbsI.tick

/-- The program. The internal state records the last symbol popped. -/
def absProg : AbsLbl → TM2.Stmt AbsΓ AbsLbl (Option AbsI)
  | .main =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .dC)
      (.branch (fun s => decide (s = some (.lit true)))
        (.push .out (fun _ => true) (.goto fun _ => .main))
      (.branch (fun s => decide (s = some (.lit false)))
        (.push .out (fun _ => false) (.goto fun _ => .main))
      (.branch (fun s => decide (s = some .tick))
        (.push .C (fun _ => ()) (.goto fun _ => .main))
      (.branch (fun s => decide (s = some .down))
        (.pop .C (fun _ o => absMark o)
          (.branch (fun s => s.isNone) (.goto fun _ => .main)
            (.push .T (fun _ => ()) (.goto fun _ => .main))))
      (.branch (fun s => decide (s = some .up)) (.goto fun _ => .up)
      (.branch (fun s => decide (s = some .emitC)) (.goto fun _ => .e1C)
        (.goto fun _ => .e1T))))))))
  | .e1C =>
    .pop .C (fun _ o => absMark o)
      (.branch (fun s => s.isNone) (.goto fun _ => .e2C)
        (.push .X (fun _ => ()) (.push .out (fun _ => true) (.goto fun _ => .e1C))))
  | .e2C =>
    .pop .X (fun _ o => absMark o)
      (.branch (fun s => s.isNone) (.goto fun _ => .main)
        (.push .C (fun _ => ()) (.goto fun _ => .e2C)))
  | .e1T =>
    .pop .T (fun _ o => absMark o)
      (.branch (fun s => s.isNone) (.goto fun _ => .e2T)
        (.push .X (fun _ => ()) (.push .out (fun _ => true) (.goto fun _ => .e1T))))
  | .e2T =>
    .pop .X (fun _ o => absMark o)
      (.branch (fun s => s.isNone) (.goto fun _ => .main)
        (.push .T (fun _ => ()) (.goto fun _ => .e2T)))
  | .up =>
    .pop .T (fun _ o => absMark o)
      (.branch (fun s => s.isNone) (.goto fun _ => .main)
        (.push .C (fun _ => ()) (.goto fun _ => .up)))
  | .dC =>
    .pop .C (fun _ o => absMark o)
      (.branch (fun s => s.isNone) (.goto fun _ => .dT) (.goto fun _ => .dC))
  | .dT =>
    .pop .T (fun _ o => absMark o)
      (.branch (fun s => s.isNone) .halt (.goto fun _ => .dT))

/-- The counter machine. -/
noncomputable def absMachine : FinTM2 where
  K := AbsStk
  k₀ := .inp
  k₁ := .out
  Γ := AbsΓ
  Λ := AbsLbl
  main := .main
  σ := Option AbsI
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype AbsI)
  m := absProg

/-- The five stacks, given their contents. -/
def absStk (i : List AbsI) (c t x : List Unit) (o : List Bool) : ∀ k, List (AbsΓ k)
  | .inp => i
  | .C => c
  | .T => t
  | .X => x
  | .out => o

section AbsUpd

variable (i i' : List AbsI) (c c' t t' x x' : List Unit) (o o' : List Bool)

theorem abs_upd_inp : update (absStk i c t x o) .inp i' = absStk i' c t x o := by
  funext k; cases k <;> simp [absStk]

theorem abs_upd_C : update (absStk i c t x o) .C c' = absStk i c' t x o := by
  funext k; cases k <;> simp [absStk]

theorem abs_upd_T : update (absStk i c t x o) .T t' = absStk i c t' x o := by
  funext k; cases k <;> simp [absStk]

theorem abs_upd_X : update (absStk i c t x o) .X x' = absStk i c t x' o := by
  funext k; cases k <;> simp [absStk]

theorem abs_upd_out : update (absStk i c t x o) .out o' = absStk i c t x o' := by
  funext k; cases k <;> simp [absStk]

end AbsUpd

/-! ### Single steps -/

section AbsSteps

variable (s : Option AbsI) (i : List AbsI) (c t x : List Unit) (o : List Bool)

theorem abs_step_main_nil :
    TM2.step absProg ⟨some .main, s, absStk [] c t x o⟩ =
      some ⟨some .dC, none, absStk [] c t x o⟩ := by
  simp [absProg, absStk, abs_upd_inp]

theorem abs_step_main_lit (b : Bool) :
    TM2.step absProg ⟨some .main, s, absStk (.lit b :: i) c t x o⟩ =
      some ⟨some .main, some (.lit b), absStk i c t x (b :: o)⟩ := by
  cases b <;> simp [absProg, absStk, abs_upd_inp, abs_upd_out]

theorem abs_step_main_tick :
    TM2.step absProg ⟨some .main, s, absStk (.tick :: i) c t x o⟩ =
      some ⟨some .main, some .tick, absStk i (() :: c) t x o⟩ := by
  simp [absProg, absStk, abs_upd_inp, abs_upd_C]

theorem abs_step_main_down_nil :
    TM2.step absProg ⟨some .main, s, absStk (.down :: i) [] t x o⟩ =
      some ⟨some .main, none, absStk i [] t x o⟩ := by
  simp [absProg, absStk, abs_upd_inp, abs_upd_C, absMark]

theorem abs_step_main_down_cons (u : Unit) :
    TM2.step absProg ⟨some .main, s, absStk (.down :: i) (u :: c) t x o⟩ =
      some ⟨some .main, some .tick, absStk i c (() :: t) x o⟩ := by
  simp [absProg, absStk, abs_upd_inp, abs_upd_C, abs_upd_T, absMark]

theorem abs_step_main_up :
    TM2.step absProg ⟨some .main, s, absStk (.up :: i) c t x o⟩ =
      some ⟨some .up, some .up, absStk i c t x o⟩ := by
  simp [absProg, absStk, abs_upd_inp]

theorem abs_step_main_emitC :
    TM2.step absProg ⟨some .main, s, absStk (.emitC :: i) c t x o⟩ =
      some ⟨some .e1C, some .emitC, absStk i c t x o⟩ := by
  simp [absProg, absStk, abs_upd_inp]

theorem abs_step_main_emitT :
    TM2.step absProg ⟨some .main, s, absStk (.emitT :: i) c t x o⟩ =
      some ⟨some .e1T, some .emitT, absStk i c t x o⟩ := by
  simp [absProg, absStk, abs_upd_inp]

theorem abs_step_e1C_cons (u : Unit) :
    TM2.step absProg ⟨some .e1C, s, absStk i (u :: c) t x o⟩ =
      some ⟨some .e1C, some .tick, absStk i c t (() :: x) (true :: o)⟩ := by
  simp [absProg, absStk, abs_upd_C, abs_upd_X, abs_upd_out, absMark]

theorem abs_step_e1C_nil :
    TM2.step absProg ⟨some .e1C, s, absStk i [] t x o⟩ =
      some ⟨some .e2C, none, absStk i [] t x o⟩ := by
  simp [absProg, absStk, abs_upd_C, absMark]

theorem abs_step_e2C_cons (u : Unit) :
    TM2.step absProg ⟨some .e2C, s, absStk i c t (u :: x) o⟩ =
      some ⟨some .e2C, some .tick, absStk i (() :: c) t x o⟩ := by
  simp [absProg, absStk, abs_upd_C, abs_upd_X, absMark]

theorem abs_step_e2C_nil :
    TM2.step absProg ⟨some .e2C, s, absStk i c t [] o⟩ =
      some ⟨some .main, none, absStk i c t [] o⟩ := by
  simp [absProg, absStk, abs_upd_X, absMark]

theorem abs_step_e1T_cons (u : Unit) :
    TM2.step absProg ⟨some .e1T, s, absStk i c (u :: t) x o⟩ =
      some ⟨some .e1T, some .tick, absStk i c t (() :: x) (true :: o)⟩ := by
  simp [absProg, absStk, abs_upd_T, abs_upd_X, abs_upd_out, absMark]

theorem abs_step_e1T_nil :
    TM2.step absProg ⟨some .e1T, s, absStk i c [] x o⟩ =
      some ⟨some .e2T, none, absStk i c [] x o⟩ := by
  simp [absProg, absStk, abs_upd_T, absMark]

theorem abs_step_e2T_cons (u : Unit) :
    TM2.step absProg ⟨some .e2T, s, absStk i c t (u :: x) o⟩ =
      some ⟨some .e2T, some .tick, absStk i c (() :: t) x o⟩ := by
  simp [absProg, absStk, abs_upd_T, abs_upd_X, absMark]

theorem abs_step_e2T_nil :
    TM2.step absProg ⟨some .e2T, s, absStk i c t [] o⟩ =
      some ⟨some .main, none, absStk i c t [] o⟩ := by
  simp [absProg, absStk, abs_upd_X, absMark]

theorem abs_step_up_cons (u : Unit) :
    TM2.step absProg ⟨some .up, s, absStk i c (u :: t) x o⟩ =
      some ⟨some .up, some .tick, absStk i (() :: c) t x o⟩ := by
  simp [absProg, absStk, abs_upd_T, abs_upd_C, absMark]

theorem abs_step_up_nil :
    TM2.step absProg ⟨some .up, s, absStk i c [] x o⟩ =
      some ⟨some .main, none, absStk i c [] x o⟩ := by
  simp [absProg, absStk, abs_upd_T, absMark]

theorem abs_step_dC_cons (u : Unit) :
    TM2.step absProg ⟨some .dC, s, absStk i (u :: c) t x o⟩ =
      some ⟨some .dC, some .tick, absStk i c t x o⟩ := by
  simp [absProg, absStk, abs_upd_C, absMark]

theorem abs_step_dC_nil :
    TM2.step absProg ⟨some .dC, s, absStk i [] t x o⟩ =
      some ⟨some .dT, none, absStk i [] t x o⟩ := by
  simp [absProg, absStk, abs_upd_C, absMark]

theorem abs_step_dT_cons (u : Unit) :
    TM2.step absProg ⟨some .dT, s, absStk i c (u :: t) x o⟩ =
      some ⟨some .dT, some .tick, absStk i c t x o⟩ := by
  simp [absProg, absStk, abs_upd_T, absMark]

theorem abs_step_dT_nil :
    TM2.step absProg ⟨some .dT, s, absStk i c [] x o⟩ =
      some ⟨none, none, absStk i c [] x o⟩ := by
  simp [absProg, absStk, abs_upd_T, absMark]

end AbsSteps

/-! ### Loops (each including its exit step) -/

theorem abs_e1C_loop (i : List AbsI) (t : List Unit) (c : List Unit) :
    ∀ (s : Option AbsI) (x : List Unit) (o : List Bool),
      Reach (TM2.step absProg) (c.length + 1)
        ⟨some .e1C, s, absStk i c t x o⟩
        ⟨some .e2C, none, absStk i [] t (c.reverse ++ x)
          (List.replicate c.length true ++ o)⟩ := by
  induction c with
  | nil => exact fun s x o => Reach.single (abs_step_e1C_nil s i t x o)
  | cons u c ih =>
    intro s x o
    have h' := Reach.head (abs_step_e1C_cons s i c t x o u) (ih (some .tick) (() :: x) (true :: o))
    have e : List.replicate c.length true ++ true :: o =
        List.replicate (c.length + 1) true ++ o := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e] at h'
    simpa using h'

theorem abs_e2C_loop (i : List AbsI) (t : List Unit) (o : List Bool) (x : List Unit) :
    ∀ (s : Option AbsI) (c : List Unit),
      Reach (TM2.step absProg) (x.length + 1)
        ⟨some .e2C, s, absStk i c t x o⟩
        ⟨some .main, none, absStk i (x.reverse ++ c) t [] o⟩ := by
  induction x with
  | nil => exact fun s c => Reach.single (abs_step_e2C_nil s i c t o)
  | cons u x ih =>
    intro s c
    have h' := Reach.head (abs_step_e2C_cons s i c t x o u) (ih (some .tick) (() :: c))
    simpa using h'

theorem abs_e1T_loop (i : List AbsI) (c : List Unit) (t : List Unit) :
    ∀ (s : Option AbsI) (x : List Unit) (o : List Bool),
      Reach (TM2.step absProg) (t.length + 1)
        ⟨some .e1T, s, absStk i c t x o⟩
        ⟨some .e2T, none, absStk i c [] (t.reverse ++ x)
          (List.replicate t.length true ++ o)⟩ := by
  induction t with
  | nil => exact fun s x o => Reach.single (abs_step_e1T_nil s i c x o)
  | cons u t ih =>
    intro s x o
    have h' := Reach.head (abs_step_e1T_cons s i c t x o u) (ih (some .tick) (() :: x) (true :: o))
    have e : List.replicate t.length true ++ true :: o =
        List.replicate (t.length + 1) true ++ o := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e] at h'
    simpa using h'

theorem abs_e2T_loop (i : List AbsI) (c : List Unit) (o : List Bool) (x : List Unit) :
    ∀ (s : Option AbsI) (t : List Unit),
      Reach (TM2.step absProg) (x.length + 1)
        ⟨some .e2T, s, absStk i c t x o⟩
        ⟨some .main, none, absStk i c (x.reverse ++ t) [] o⟩ := by
  induction x with
  | nil => exact fun s t => Reach.single (abs_step_e2T_nil s i c t o)
  | cons u x ih =>
    intro s t
    have h' := Reach.head (abs_step_e2T_cons s i c t x o u) (ih (some .tick) (() :: t))
    simpa using h'

theorem abs_up_loop (i : List AbsI) (x : List Unit) (o : List Bool) (t : List Unit) :
    ∀ (s : Option AbsI) (c : List Unit),
      Reach (TM2.step absProg) (t.length + 1)
        ⟨some .up, s, absStk i c t x o⟩
        ⟨some .main, none, absStk i (t.reverse ++ c) [] x o⟩ := by
  induction t with
  | nil => exact fun s c => Reach.single (abs_step_up_nil s i c x o)
  | cons u t ih =>
    intro s c
    have h' := Reach.head (abs_step_up_cons s i c t x o u) (ih (some .tick) (() :: c))
    simpa using h'

theorem abs_dC_loop (i : List AbsI) (t x : List Unit) (o : List Bool) (c : List Unit) :
    ∀ (s : Option AbsI),
      Reach (TM2.step absProg) (c.length + 1)
        ⟨some .dC, s, absStk i c t x o⟩ ⟨some .dT, none, absStk i [] t x o⟩ := by
  induction c with
  | nil => exact fun s => Reach.single (abs_step_dC_nil s i t x o)
  | cons u c ih =>
    exact fun s => Reach.head (abs_step_dC_cons s i c t x o u) (ih (some .tick))

theorem abs_dT_loop (i : List AbsI) (c x : List Unit) (o : List Bool) (t : List Unit) :
    ∀ (s : Option AbsI),
      Reach (TM2.step absProg) (t.length + 1)
        ⟨some .dT, s, absStk i c t x o⟩ ⟨none, none, absStk i c [] x o⟩ := by
  induction t with
  | nil => exact fun s => Reach.single (abs_step_dT_nil s i c x o)
  | cons u t ih =>
    exact fun s => Reach.head (abs_step_dT_cons s i c t x o u) (ih (some .tick))

/-! ### The whole run -/

theorem abs_arith (n S S' k m : ℕ) (hm : m ≤ (n + 1) * (2 * (S' + n) + 5))
    (hS : S' ≤ S + 1) (hk : k ≤ 2 * S + 3) :
    k + m ≤ (n + 1 + 1) * (2 * (S + (n + 1)) + 5) := by
  have h1 : (n + 1) * (2 * (S' + n) + 5) ≤ (n + 1) * (2 * (S + 1 + n) + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : (n + 1 + 1) * (2 * (S + (n + 1)) + 5) =
      (n + 1) * (2 * (S + 1 + n) + 5) + (2 * (S + 1 + n) + 5) := by ring
  rw [e]
  omega

theorem abs_main (l : List AbsI) :
    ∀ (s : Option AbsI) (c t : List Unit) (o : List Bool),
      ∃ m ≤ (l.length + 1) * (2 * (c.length + t.length + l.length) + 5),
        Reach (TM2.step absProg) m
          ⟨some .main, s, absStk l c t [] o⟩
          ⟨none, none, absStk [] [] [] [] ((absF l c.length t.length).reverse ++ o)⟩ := by
  induction l with
  | nil =>
    intro s c t o
    have key := ((Reach.single (abs_step_main_nil s c t [] o)).trans
      (abs_dC_loop [] t [] o c none)).trans (abs_dT_loop [] [] [] o t none)
    refine ⟨_, ?_, by simpa [absF] using key⟩
    simp only [List.length_nil]
    omega
  | cons a l ih =>
    intro s c t o
    simp only [List.length_cons]
    cases a with
    | lit b =>
      obtain ⟨m, hm, h⟩ := ih (some (.lit b)) c t (b :: o)
      have key := Reach.head (abs_step_main_lit s l c t [] o b) h
      refine ⟨m + 1, ?_, by simpa [absF] using key⟩
      have := abs_arith l.length (c.length + t.length) _ 1 m hm (by omega) (by omega)
      omega
    | tick =>
      obtain ⟨m, hm, h⟩ := ih (some .tick) (() :: c) t o
      have key := Reach.head (abs_step_main_tick s l c t [] o) h
      refine ⟨m + 1, ?_, by simpa [absF] using key⟩
      have := abs_arith l.length (c.length + t.length) _ 1 m hm
        (by simp only [List.length_cons]; omega) (by omega)
      omega
    | down =>
      cases c with
      | nil =>
        obtain ⟨m, hm, h⟩ := ih none [] t o
        have key := Reach.head (abs_step_main_down_nil s l t [] o) h
        refine ⟨m + 1, ?_, by simpa [absF] using key⟩
        have := abs_arith l.length (([] : List Unit).length + t.length) _ 1 m hm
          (by omega) (by omega)
        omega
      | cons u c =>
        obtain ⟨m, hm, h⟩ := ih (some .tick) c (() :: t) o
        have key := Reach.head (abs_step_main_down_cons s l c t [] o u) h
        refine ⟨m + 1, ?_, by simpa [absF] using key⟩
        have := abs_arith l.length ((u :: c).length + t.length) _ 1 m hm
          (by simp only [List.length_cons]; omega) (by omega)
        omega
    | up =>
      obtain ⟨m, hm, h⟩ := ih none (t.reverse ++ c) [] o
      have key := ((Reach.single (abs_step_main_up s l c t [] o)).trans
        (abs_up_loop l [] o t (some .up) c)).trans h
      refine ⟨1 + (t.length + 1) + m, ?_, by simpa [absF, Nat.add_comm] using key⟩
      have := abs_arith l.length (c.length + t.length) _ (1 + (t.length + 1)) m hm
        (by simp only [List.length_append, List.length_reverse, List.length_nil]; omega)
        (by omega)
      omega
    | emitC =>
      obtain ⟨m, hm, h⟩ := ih none c t (List.replicate c.length true ++ o)
      have h1 := abs_e1C_loop l t c (some .emitC) [] o
      have h2 := abs_e2C_loop l t (List.replicate c.length true ++ o) c.reverse none []
      rw [List.append_nil] at h1
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
      have key := (((Reach.single (abs_step_main_emitC s l c t [] o)).trans h1).trans h2).trans h
      refine ⟨1 + (c.length + 1) + (c.length + 1) + m, ?_, by simpa [absF] using key⟩
      have := abs_arith l.length (c.length + t.length) _
        (1 + (c.length + 1) + (c.length + 1)) m hm (by omega) (by omega)
      omega
    | emitT =>
      obtain ⟨m, hm, h⟩ := ih none c t (List.replicate t.length true ++ o)
      have h1 := abs_e1T_loop l c t (some .emitT) [] o
      have h2 := abs_e2T_loop l c (List.replicate t.length true ++ o) t.reverse none []
      rw [List.append_nil] at h1
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
      have key := (((Reach.single (abs_step_main_emitT s l c t [] o)).trans h1).trans h2).trans h
      refine ⟨1 + (t.length + 1) + (t.length + 1) + m, ?_, by simpa [absF] using key⟩
      have := abs_arith l.length (c.length + t.length) _
        (1 + (t.length + 1) + (t.length + 1)) m hm (by omega) (by omega)
      omega

theorem abs_initList (l : List AbsI) :
    initList absMachine l = ⟨some AbsLbl.main, none, absStk l [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem abs_haltList (out : List Bool) :
    haltList absMachine out = ⟨none, none, absStk [] [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- The machine computes the reversed output of `absF` within `(N + 1) (2 N + 5)`
steps on inputs of length `N`. -/
theorem abs_run (z : List AbsI) :
    ∃ m ≤ (z.length + 1) * (2 * z.length + 5),
      (flip bind absMachine.step)^[m] (some (initList absMachine z)) =
        some (haltList absMachine (absF z 0 0).reverse) := by
  obtain ⟨m, hm, h⟩ := abs_main z none [] [] []
  simp only [List.length_nil, Nat.zero_add, List.append_nil] at hm h
  exact ⟨m, hm, (congrArg (fun c => (flip bind absMachine.step)^[m] (some c))
    (abs_initList z)).trans (Eq.trans h (congrArg some (abs_haltList _).symm))⟩

theorem abs_time_eval (N : ℕ) :
    ((Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 5) :
      Polynomial ℕ).eval N = (N + 1) * (2 * N + 5) := by
  simp

/-- The reversed output of the counter machine is computable in polynomial time. -/
theorem absRevComputable :
    Nonempty (TM2ComputableInPolyTime (id : List AbsI → List AbsI) (id : List Bool → List Bool)
      (fun l => (absF l 0 0).reverse)) := by
  refine ⟨{
    tm := absMachine
    inputAlphabet := Equiv.refl AbsI
    outputAlphabet := Equiv.refl Bool
    time := (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 5)
    outputsFun := fun y => ?_ }⟩
  have h : Nonempty (TM2OutputsInTime absMachine y (some (absF y 0 0).reverse)
      ((y.length + 1) * (2 * y.length + 5))) := by
    obtain ⟨m, hm, hm'⟩ := abs_run y
    exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
  have e1 : List.map (Equiv.refl AbsI).invFun (id y) = y := by simp
  have e2 : List.map (Equiv.refl Bool).invFun (id (absF y 0 0).reverse) =
      (absF y 0 0).reverse := by simp
  rw [abs_time_eval]
  exact e1.symm ▸ e2.symm ▸ h.some

/-- `absF` is computable in polynomial time. -/
theorem absComputable :
    Nonempty (TM2ComputableInPolyTime (id : List AbsI → List AbsI) (id : List Bool → List Bool)
      (fun l => absF l 0 0)) := by
  obtain ⟨h1⟩ := absRevComputable
  obtain ⟨h2⟩ := CSat.revComputable Bool
  have e : (List.reverse ∘ fun l : List AbsI => (absF l 0 0).reverse) = fun l => absF l 0 0 := by
    funext l
    simp
  exact e ▸ ⟨compComputableInPolyTime h1 h2⟩

end CnfS

end

/-! ## Part 3. Correctness of the Tseitin formula (no machines) -/

section

open Turing Computability

namespace CnfS

/-! ### Correctness of the Tseitin formula -/

theorem ts_alias_iff (σ : ℕ → Bool) (i k r : ℕ) :
    cnfEval σ (aliasCl i k r) = true ↔ σ (3 * i + k) = σ r := by
  simp only [cnfEval, clauseEval, litEval, aliasCl, List.all_cons, List.any_cons, List.all_nil,
    List.any_nil]
  generalize σ (3 * i + k) = p
  generalize σ r = q
  cases p <;> cases q <;> simp

theorem ts_gateCl_iff (σ : ℕ → Bool) (o1 o2 o3 x : Bool) (i : ℕ) :
    cnfEval σ (gateCl o1 o2 o3 i) = true ↔
      ((o1 || o2 || o3) = true → σ (3 * i + 3) = CSat.gop o1 o2 o3 x (σ (3 * i + 1)) (σ (3 * i + 2))) := by
  generalize hp : σ (3 * i + 3) = p
  generalize hq : σ (3 * i + 1) = q
  generalize hr : σ (3 * i + 2) = r
  cases o1 <;> cases o2 <;> cases o3 <;>
    simp only [cnfEval, clauseEval, litEval, gateCl, CSat.gop, List.all_cons, List.any_cons,
      List.all_nil, List.any_nil, hp, hq, hr] <;>
    cases p <;> cases q <;> cases r <;> simp

theorem ts_gateClauses_iff (σ : ℕ → Bool) (i : ℕ) (g : CSat.RGate) (x : Bool) :
    cnfEval σ (gateClauses i g) = true ↔
      (σ (3 * i + 1) = σ (3 * (i - g.a)) ∧ σ (3 * i + 2) = σ (3 * (i - g.b)) ∧
        ((g.o1 || g.o2 || g.o3) = true →
          σ (3 * i + 3) = CSat.gop g.o1 g.o2 g.o3 x (σ (3 * i + 1)) (σ (3 * i + 2)))) := by
  have h1 := ts_alias_iff σ i 1 (3 * (i - g.a))
  have h2 := ts_alias_iff σ i 2 (3 * (i - g.b))
  have h3 := ts_gateCl_iff σ g.o1 g.o2 g.o3 x i
  simp only [cnfEval] at h1 h2 h3
  simp only [cnfEval, gateClauses, List.all_append, Bool.and_eq_true, h1, h2, h3]

/-- The input bits read off an assignment: the wires of the input gates. -/
def ts_ys (σ : ℕ → Bool) : ℕ → List CSat.RGate → List Bool
  | _, [] => []
  | i, g :: gs => if g.isInp then σ (3 * i + 3) :: ts_ys σ (i + 1) gs else ts_ys σ (i + 1) gs

theorem ts_inv_cons (σ : ℕ → Bool) (i : ℕ) (v : List Bool) (b : Bool)
    (hv : ∀ j, v.getD j false = σ (3 * (i - j))) (hb : b = σ (3 * i + 3)) :
    ∀ j, (b :: v).getD j false = σ (3 * (i + 1 - j)) := by
  intro j
  cases j with
  | zero => simp [hb, Nat.mul_add]
  | succ j => simpa using hv j

theorem ts_fwd (σ : ℕ → Bool) : ∀ (gs : List CSat.RGate) (i : ℕ) (v : List Bool),
    cnfEval σ (tsGates i gs) = true → (∀ j, v.getD j false = σ (3 * (i - j))) →
    (CSat.runGates gs (ts_ys σ i gs) v).headD false = σ (3 * (i + gs.length)) := by
  intro gs
  induction gs with
  | nil =>
    intro i v _ hv
    have := hv 0
    cases v <;> simpa [CSat.runGates] using this
  | cons g gs ih =>
    intro i v hc hv
    have hc' : cnfEval σ (gateClauses i g) = true ∧ cnfEval σ (tsGates (i + 1) gs) = true := by
      simpa [cnfEval, tsGates, List.all_append] using hc
    obtain ⟨hg, hrest⟩ := hc'
    obtain ⟨ha, hb, hz⟩ := (ts_gateClauses_iff σ i g ((ts_ys σ i (g :: gs)).headD false)).1 hg
    have hval : g.val (ts_ys σ i (g :: gs)) v = σ (3 * i + 3) := by
      by_cases hi : g.isInp = true
      · have ho : g.o1 = false ∧ g.o2 = false ∧ g.o3 = false := by
          simpa [CSat.RGate.isInp, and_assoc] using hi
        simp [CSat.RGate.val, ts_ys, hi, ho.1, ho.2.1, ho.2.2, CSat.gop]
      · have ho : (g.o1 || g.o2 || g.o3) = true := by
          revert hi
          simp only [CSat.RGate.isInp]
          cases g.o1 <;> cases g.o2 <;> cases g.o3 <;> simp
        rw [hz ho, ha, hb, ← hv, ← hv]
        rfl
    have key := ih (i + 1) (g.val (ts_ys σ i (g :: gs)) v :: v) hrest
      (ts_inv_cons σ i v _ hv hval)
    have hlen : 3 * (i + (g :: gs).length) = 3 * (i + 1 + gs.length) := by
      simp only [List.length_cons]; ring
    rw [hlen, ← key]
    by_cases hi : g.isInp = true
    · simp [CSat.runGates, ts_ys, hi]
    · simp [CSat.runGates, ts_ys, hi]

theorem ts_bwd : ∀ (gs : List CSat.RGate) (i : ℕ) (y v : List Bool) (σ₀ : ℕ → Bool),
    (∀ j, v.getD j false = σ₀ (3 * (i - j))) →
    ∃ σ : ℕ → Bool, (∀ m, m ≤ 3 * i → σ m = σ₀ m) ∧ cnfEval σ (tsGates i gs) = true ∧
      σ (3 * (i + gs.length)) = (CSat.runGates gs y v).headD false := by
  intro gs
  induction gs with
  | nil =>
    intro i y v σ₀ hv
    refine ⟨σ₀, fun _ _ => rfl, by simp [tsGates, cnfEval], ?_⟩
    have := hv 0
    cases v <;> simpa [CSat.runGates] using this.symm
  | cons g gs ih =>
    intro i y v σ₀ hv
    let σ₁ : ℕ → Bool := fun m =>
      if m = 3 * i + 1 then σ₀ (3 * (i - g.a)) else if m = 3 * i + 2 then σ₀ (3 * (i - g.b))
      else if m = 3 * i + 3 then g.val y v else σ₀ m
    have h1low : ∀ m, m ≤ 3 * i → σ₁ m = σ₀ m := by
      intro m hm
      have e1 : m ≠ 3 * i + 1 := by omega
      have e2 : m ≠ 3 * i + 2 := by omega
      have e3 : m ≠ 3 * i + 3 := by omega
      simp [σ₁, e1, e2, e3]
    have h13 : σ₁ (3 * i + 3) = g.val y v := by
      simp [σ₁]
    have h11 : σ₁ (3 * i + 1) = σ₀ (3 * (i - g.a)) := by
      simp [σ₁]
    have h12 : σ₁ (3 * i + 2) = σ₀ (3 * (i - g.b)) := by
      simp [σ₁]
    have hv1 : ∀ j, v.getD j false = σ₁ (3 * (i - j)) := by
      intro j
      rw [h1low _ (by have := Nat.sub_le i j; omega)]
      exact hv j
    obtain ⟨σ, hag, hrest, hout⟩ :=
      ih (i + 1) (if g.isInp then y.tail else y) (g.val y v :: v) σ₁
        (ts_inv_cons σ₁ i v _ hv1 h13.symm)
    have hlow : ∀ m, m ≤ 3 * i → σ m = σ₀ m := fun m hm => by
      rw [hag m (by omega), h1low m hm]
    refine ⟨σ, hlow, ?_, ?_⟩
    · have hg : cnfEval σ (gateClauses i g) = true := by
        rw [ts_gateClauses_iff σ i g (y.headD false)]
        rw [hag (3 * i + 1) (by omega), hag (3 * i + 2) (by omega), hag (3 * i + 3) (by omega),
          hlow _ (by have := Nat.sub_le i g.a; omega),
          hlow _ (by have := Nat.sub_le i g.b; omega), h11, h12, h13]
        refine ⟨rfl, rfl, fun _ => ?_⟩
        rw [← hv, ← hv]
        rfl
      simp only [cnfEval, tsGates, List.all_append, Bool.and_eq_true]
      exact ⟨hg, hrest⟩
    · have hlen : 3 * (i + (g :: gs).length) = 3 * (i + 1 + gs.length) := by
        simp only [List.length_cons]; ring
      rw [hlen, hout]
      rfl

theorem tseitin_sat (gs : List CSat.RGate) :
    Satisfiable (tseitin gs) ↔ ∃ y : List Bool, (CSat.runGates gs y []).headD false = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h : cnfEval σ (tsGates 0 gs) = true ∧ σ (3 * gs.length) = true ∧ σ 0 = false := by
      simpa [tseitin, cnfEval, clauseEval, litEval, List.all_append] using hσ
    obtain ⟨hg, hout, h0⟩ := h
    refine ⟨ts_ys σ 0 gs, ?_⟩
    have := ts_fwd σ gs 0 [] hg (fun j => by simp [h0])
    rw [this, Nat.zero_add, hout]
  · rintro ⟨y, hy⟩
    obtain ⟨σ, hlow, hg, hout⟩ := ts_bwd gs 0 y [] (fun _ => false) (fun j => by simp)
    refine ⟨σ, ?_⟩
    have h0 : σ 0 = false := hlow 0 (Nat.le_refl _)
    rw [Nat.zero_add, hy] at hout
    simp only [tseitin, cnfEval, List.all_append, Bool.and_eq_true]
    exact ⟨hg, by simp [clauseEval, litEval, h0, hout]⟩

theorem ts_gateClauses_width (i : ℕ) (g : CSat.RGate) : ∀ c ∈ gateClauses i g, c.length ≤ 3 := by
  obtain ⟨o1, o2, o3, a, b⟩ := g
  have h : (gateClauses i ⟨o1, o2, o3, a, b⟩).all (fun c => decide (c.length ≤ 3)) = true := by
    cases o1 <;> cases o2 <;> cases o3 <;> simp [gateClauses, aliasCl, gateCl]
  intro c hc
  simpa using List.all_eq_true.1 h c hc

theorem ts_tsGates_width : ∀ (gs : List CSat.RGate) (i : ℕ), ∀ c ∈ tsGates i gs, c.length ≤ 3 := by
  intro gs
  induction gs with
  | nil => intro i c hc; simp [tsGates] at hc
  | cons g gs ih =>
    intro i c hc
    simp only [tsGates, List.mem_append] at hc
    rcases hc with h | h
    · exact ts_gateClauses_width i g c h
    · exact ih (i + 1) c h

theorem tseitin_width (gs : List CSat.RGate) : ∀ c ∈ tseitin gs, c.length ≤ 3 := by
  intro c hc
  simp only [tseitin, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h
  · exact ts_tsGates_width gs 0 c h
  · subst h; simp
  · subst h; simp

end CnfS

end

/-! ## Part 4. The Tseitin transducer writes the code of the Tseitin formula -/

section

open Turing Computability

namespace CnfS

/-! ### Symbolic formulas and their instruction streams -/

/-- Instructions writing the unary index `c + (if e then t else 0) + k`. -/
def tsIxI (e : Bool) (k : ℕ) : List AbsI :=
  AbsI.emitC :: ((if e then [AbsI.emitT] else []) ++ List.replicate k (AbsI.lit true))

/-- Instructions writing a symbolic literal `(sign, e, k)`. -/
def tsLitI (l : Bool × Bool × ℕ) : List AbsI :=
  AbsI.lit true :: AbsI.lit l.1 :: (tsIxI l.2.1 l.2.2 ++ [AbsI.lit false])

/-- Instructions writing a symbolic clause. -/
def tsClI (c : List (Bool × Bool × ℕ)) : List AbsI := c.flatMap tsLitI ++ [AbsI.lit false]

/-- Instructions writing a symbolic formula. -/
def tsCnfI (F : List (List (Bool × Bool × ℕ))) : List AbsI := F.flatMap tsClI

/-- The literal denoted by a symbolic literal at counters `c`, `t`. -/
def tsLitV (c t : ℕ) (l : Bool × Bool × ℕ) : Lit := (l.1, c + (if l.2.1 then t else 0) + l.2.2)

/-- The formula denoted by a symbolic formula at counters `c`, `t`. -/
def tsCnfV (c t : ℕ) (F : List (List (Bool × Bool × ℕ))) : Cnf := F.map (List.map (tsLitV c t))

theorem ts_abs_lits (k : ℕ) (r : List AbsI) (c t : ℕ) :
    absF (List.replicate k (AbsI.lit true) ++ r) c t = List.replicate k true ++ absF r c t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show true :: absF (List.replicate k (AbsI.lit true) ++ r) c t = _
    rw [ih]; rfl

theorem ts_abs_ix (e : Bool) (k : ℕ) (r : List AbsI) (c t : ℕ) :
    absF (tsIxI e k ++ r) c t =
      List.replicate (c + (if e then t else 0) + k) true ++ absF r c t := by
  cases e
  · show List.replicate c true ++ absF (List.replicate k (AbsI.lit true) ++ r) c t = _
    rw [ts_abs_lits]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero, List.replicate_add,
      List.append_assoc]
  · show List.replicate c true ++
      (List.replicate t true ++ absF (List.replicate k (AbsI.lit true) ++ r) c t) = _
    rw [ts_abs_lits]
    simp only [ite_true, List.replicate_add, List.append_assoc]

theorem ts_abs_lit (l : Bool × Bool × ℕ) (r : List AbsI) (c t : ℕ) :
    absF (tsLitI l ++ r) c t = encLit (tsLitV c t l) ++ absF r c t := by
  show true :: l.1 :: absF ((tsIxI l.2.1 l.2.2 ++ [AbsI.lit false]) ++ r) c t = _
  rw [List.append_assoc, ts_abs_ix]
  simp [encLit, tsLitV, absF]

theorem ts_abs_cl (cl : List (Bool × Bool × ℕ)) (r : List AbsI) (c t : ℕ) :
    absF (tsClI cl ++ r) c t = encClause (cl.map (tsLitV c t)) ++ absF r c t := by
  unfold tsClI encClause
  induction cl with
  | nil => rfl
  | cons l cl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.append_assoc] at ih ⊢
    rw [ts_abs_lit, ih]

theorem ts_abs_cnf (F : List (List (Bool × Bool × ℕ))) (r : List AbsI) (c t : ℕ) :
    absF (tsCnfI F ++ r) c t = encodeCnf (tsCnfV c t F) ++ absF r c t := by
  unfold tsCnfI encodeCnf tsCnfV
  induction F with
  | nil => rfl
  | cons cl F ih =>
    simp only [List.flatMap_cons, List.map_cons, List.append_assoc] at ih ⊢
    rw [ts_abs_cl, ih]

theorem ts_abs_down (k : ℕ) (r : List AbsI) (c t : ℕ) :
    absF (List.replicate k AbsI.down ++ r) c t = absF r (c - k) (t + min k c) := by
  induction k generalizing c t with
  | zero => simp
  | succ k ih =>
    cases c with
    | zero =>
      show absF (List.replicate k AbsI.down ++ r) 0 t = _
      rw [ih]; simp
    | succ c =>
      show absF (List.replicate k AbsI.down ++ r) c (t + 1) = _
      rw [ih]
      congr 1
      · omega
      · omega

/-! ### The streams -/

/-- The alias clauses for variable `3 i + k` (written `c + t + k`) and variable `c`, then `up`. -/
def tsAliasI (k : ℕ) : List AbsI :=
  tsCnfI [[(false, true, k), (true, false, 0)], [(true, true, k), (false, false, 0)]] ++ [AbsI.up]

/-- The symbolic gate clauses. -/
def tsGateS : Bool → Bool → Bool → List (List (Bool × Bool × ℕ))
  | false, false, false => []
  | false, false, true => [[(true, false, 3), (true, false, 1)],
      [(false, false, 3), (false, false, 1)]]
  | false, true, false => [[(false, false, 3)]]
  | false, true, true => [[(true, false, 3)]]
  | true, false, false => [[(false, false, 3), (true, false, 1)],
      [(false, false, 3), (true, false, 2)],
      [(true, false, 3), (false, false, 1), (false, false, 2)]]
  | true, false, true => [[(true, false, 3), (false, false, 1)],
      [(true, false, 3), (false, false, 2)],
      [(false, false, 3), (true, false, 1), (true, false, 2)]]
  | true, true, false => [[(true, false, 3), (true, false, 1)],
      [(true, false, 3), (true, false, 2)],
      [(false, false, 3), (false, false, 1), (false, false, 2)]]
  | true, true, true => [[(false, false, 3), (true, false, 1), (true, false, 2)],
      [(false, false, 3), (false, false, 1), (false, false, 2)],
      [(true, false, 3), (false, false, 1), (true, false, 2)],
      [(true, false, 3), (true, false, 1), (false, false, 2)]]

/-- The gate clauses followed by three ticks. -/
def tsTailI (o1 o2 o3 : Bool) : List AbsI :=
  tsCnfI (tsGateS o1 o2 o3) ++ [AbsI.tick, AbsI.tick, AbsI.tick]

/-- The stream of one gate. -/
def tsGateI (g : CSat.RGate) : List AbsI :=
  List.replicate (3 * g.a) AbsI.down ++ (tsAliasI 1 ++
    (List.replicate (3 * g.b) AbsI.down ++ (tsAliasI 2 ++ tsTailI g.o1 g.o2 g.o3)))

/-- The final stream. -/
def tsEndI : List AbsI :=
  tsCnfI [[(true, false, 0)]] ++
    [AbsI.lit true, AbsI.lit false, AbsI.lit false, AbsI.lit false]

/-! ### The transducer -/

/-- Phases of the transducer. -/
inductive TsPh
  | p0 | p1 | p2 | pa | pb
  deriving DecidableEq

instance : Fintype TsPh :=
  ⟨{.p0, .p1, .p2, .pa, .pb}, fun x => by cases x <;> simp⟩

/-- States: the opcode bits read so far (unused ones arbitrary) and the phase. -/
abbrev TsSt : Type := Bool × Bool × Bool × TsPh

/-- Transition/output function. -/
def tsδ : TsSt → Bool → TsSt × List AbsI
  | (_, o2, o3, .p0), x => ((x, o2, o3, .p1), [])
  | (o1, _, o3, .p1), x => ((o1, x, o3, .p2), [])
  | (o1, o2, _, .p2), x => ((o1, o2, x, .pa), [])
  | (o1, o2, o3, .pa), true => ((o1, o2, o3, .pa), [.down, .down, .down])
  | (o1, o2, o3, .pa), false => ((o1, o2, o3, .pb), tsAliasI 1)
  | (o1, o2, o3, .pb), true => ((o1, o2, o3, .pb), [.down, .down, .down])
  | (o1, o2, o3, .pb), false => ((o1, o2, o3, .p0), tsAliasI 2 ++ tsTailI o1 o2 o3)

/-- End-of-input output. -/
def tsFin : TsSt → List AbsI
  | (_, _, _, .p0) => tsEndI
  | (_, _, _, .p1) => tsEndI
  | (_, _, _, .p2) => tsEndI
  | (o1, o2, o3, .pa) => tsAliasI 1 ++ (tsAliasI 2 ++ (tsTailI o1 o2 o3 ++ tsEndI))
  | (o1, o2, o3, .pb) => tsAliasI 2 ++ (tsTailI o1 o2 o3 ++ tsEndI)

/-- Start state. -/
def tsStart : TsSt := (false, false, false, .p0)

theorem ts_rep3 (n : ℕ) :
    List.replicate (3 * (n + 1)) AbsI.down =
      [AbsI.down, AbsI.down, AbsI.down] ++ List.replicate (3 * n) AbsI.down := by
  have : 3 * (n + 1) = 3 * n + 1 + 1 + 1 := by ring
  rw [this]; rfl

theorem ts_run_b (o1 o2 o3 : Bool) (w : List Bool) :
    Universal.trRun tsδ tsFin (o1, o2, o3, TsPh.pb) w =
      List.replicate (3 * (CSat.readRef w).1) AbsI.down ++ (tsAliasI 2 ++ (tsTailI o1 o2 o3 ++
        Universal.trRun tsδ tsFin (o1, o2, o3, TsPh.p0) (CSat.readRef w).2)) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x
    · exact List.append_assoc _ _ _
    · show [AbsI.down, AbsI.down, AbsI.down] ++
        Universal.trRun tsδ tsFin (o1, o2, o3, TsPh.pb) w = _
      rw [ih]
      show _ = List.replicate (3 * ((CSat.readRef w).1 + 1)) AbsI.down ++ _
      rw [ts_rep3, List.append_assoc]
      rfl

theorem ts_run_a (o1 o2 o3 : Bool) (w : List Bool) :
    Universal.trRun tsδ tsFin (o1, o2, o3, TsPh.pa) w =
      List.replicate (3 * (CSat.readRef w).1) AbsI.down ++ (tsAliasI 1 ++
        Universal.trRun tsδ tsFin (o1, o2, o3, TsPh.pb) (CSat.readRef w).2) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x
    · rfl
    · show [AbsI.down, AbsI.down, AbsI.down] ++
        Universal.trRun tsδ tsFin (o1, o2, o3, TsPh.pa) w = _
      rw [ih]
      show _ = List.replicate (3 * ((CSat.readRef w).1 + 1)) AbsI.down ++ _
      rw [ts_rep3, List.append_assoc]
      rfl

theorem ts_run_aux (n : ℕ) : ∀ (w : List Bool), w.length ≤ n → ∀ o1 o2 o3 : Bool,
    Universal.trRun tsδ tsFin (o1, o2, o3, TsPh.p0) w =
      (CSat.parse w).flatMap tsGateI ++ tsEndI := by
  induction n with
  | zero =>
    intro w hw o1 o2 o3
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    rw [CSat.parse_nil]; rfl
  | succ n ih =>
    intro w hw o1 o2 o3
    match w, hw with
    | [], _ => rw [CSat.parse_nil]; rfl
    | [a], _ => rw [CSat.parse_one]; rfl
    | [a, b], _ => rw [CSat.parse_two]; rfl
    | a :: b :: c :: w, hw =>
      have h1 := CSat.readRef_length w
      have h2 := CSat.readRef_length (CSat.readRef w).2
      have hl : (CSat.readRef (CSat.readRef w).2).2.length ≤ n := by
        simp only [List.length_cons] at hw
        omega
      show Universal.trRun tsδ tsFin (a, b, c, TsPh.pa) w = _
      rw [ts_run_a, ts_run_b, ih _ hl, CSat.parse_cons3]
      simp [tsGateI]

theorem ts_run (w : List Bool) :
    Universal.trRun tsδ tsFin tsStart w = (CSat.parse w).flatMap tsGateI ++ tsEndI :=
  ts_run_aux w.length w le_rfl false false false

/-! ### Evaluating the streams -/

theorem ts_abs_alias (i k c t : ℕ) (h : c + t = 3 * i) (r : List AbsI) :
    absF (tsAliasI k ++ r) c t = encodeCnf (aliasCl i k c) ++ absF r (3 * i) 0 := by
  unfold tsAliasI
  rw [List.append_assoc, ts_abs_cnf]
  show _ ++ absF r (c + t) 0 = _
  rw [h]
  congr 1
  simp [tsCnfV, tsLitV, aliasCl, h]

theorem ts_abs_tail (o1 o2 o3 : Bool) (i : ℕ) (r : List AbsI) :
    absF (tsTailI o1 o2 o3 ++ r) (3 * i) 0 =
      encodeCnf (gateCl o1 o2 o3 i) ++ absF r (3 * (i + 1)) 0 := by
  unfold tsTailI
  rw [List.append_assoc, ts_abs_cnf]
  have e : tsCnfV (3 * i) 0 (tsGateS o1 o2 o3) = gateCl o1 o2 o3 i := by
    cases o1 <;> cases o2 <;> cases o3 <;> simp [tsCnfV, tsLitV, tsGateS, gateCl]
  rw [e]
  rfl

theorem ts_encodeCnf_append (F G : Cnf) : encodeCnf (F ++ G) = encodeCnf F ++ encodeCnf G :=
  List.flatMap_append

theorem ts_abs_gate (g : CSat.RGate) (i : ℕ) (r : List AbsI) :
    absF (tsGateI g ++ r) (3 * i) 0 =
      encodeCnf (gateClauses i g) ++ absF r (3 * (i + 1)) 0 := by
  unfold tsGateI gateClauses
  simp only [List.append_assoc]
  rw [ts_abs_down, ts_abs_alias i 1 _ _ (by omega), ts_abs_down,
    ts_abs_alias i 2 _ _ (by omega), ts_abs_tail, ts_encodeCnf_append, ts_encodeCnf_append]
  have ea : 3 * i - 3 * g.a = 3 * (i - g.a) := by omega
  have eb : 3 * i - 3 * g.b = 3 * (i - g.b) := by omega
  rw [ea, eb]
  simp only [List.append_assoc]

theorem ts_abs_end (n : ℕ) :
    absF tsEndI (3 * n) 0 = encodeCnf [[(true, 3 * n)], [(false, 0)]] := by
  unfold tsEndI
  rw [ts_abs_cnf]
  simp [tsCnfV, tsLitV, absF, encodeCnf, encClause, encLit]

theorem ts_abs_gates (gs : List CSat.RGate) : ∀ i : ℕ,
    absF (gs.flatMap tsGateI ++ tsEndI) (3 * i) 0 =
      encodeCnf (tsGates i gs ++ [[(true, 3 * (i + gs.length))], [(false, 0)]]) := by
  induction gs with
  | nil => intro i; exact ts_abs_end i
  | cons g gs ih =>
    intro i
    rw [List.flatMap_cons, List.append_assoc, ts_abs_gate, ih, ← ts_encodeCnf_append,
      ← List.append_assoc, List.length_cons,
      show i + 1 + gs.length = i + (gs.length + 1) by omega]
    rfl

theorem ts_red (w : List Bool) :
    absF (Universal.trRun tsδ tsFin tsStart w) 0 0 = encodeCnf (tseitin (CSat.parse w)) := by
  rw [ts_run]
  have h := ts_abs_gates (CSat.parse w) 0
  simpa [tseitin] using h

end CnfS

end

/-! ## Part 5. From formula codes to circuit codes -/

section

open Turing Computability

namespace CnfS

/-! ### The transducer from formula codes to circuit codes -/

/-- States: a flag "still in the padding prefix" and the tokeniser mode
(`none` = token, `some none` = sign, `some (some s)` = inside a unary index). -/
abbrev CcSt : Type := Bool × Option (Option Bool)

/-- Instructions for one input gate. -/
def ccInp : List AbsI :=
  [.lit false, .lit false, .lit false, .lit false, .lit false, .tick]

/-- Instructions for the two initial accumulator gates. -/
def ccInit : List AbsI :=
  [.lit false, .lit true, .lit true, .lit false, .lit false,
   .lit false, .lit true, .lit false, .lit false, .lit false, .tick, .tick]

/-- Instructions at the end of a clause. -/
def ccEnd : List AbsI :=
  [.lit true, .lit false, .lit false, .lit false, .lit true, .lit false,
   .lit false, .lit true, .lit false, .lit false, .lit false, .tick, .tick]

/-- Instructions at the end of a literal with sign `s`. -/
def ccLitEnd (s : Bool) : List AbsI :=
  [.down, .lit s, .lit false, .lit true, .emitC, .lit false, .emitC, .lit false, .up,
   .lit true, .lit false, .lit false, .lit true, .lit true, .lit false,
   .lit true, .lit true, .lit false,
   .lit true, .lit false, .lit true, .lit true, .lit false, .lit true, .lit true, .lit false,
   .tick, .tick, .tick]

/-- Instructions for the final gate. -/
def ccFinal : List AbsI :=
  [.lit true, .lit false, .lit false, .lit true, .lit false, .lit true, .lit false]

/-- The step on the tokeniser mode. -/
def ccStep : Option (Option Bool) → Bool → Option (Option Bool) × List AbsI
  | none, false => (none, ccEnd)
  | none, true => (some none, [])
  | some none, s => (some (some s), [])
  | some (some s), true => (some (some s), [.down])
  | some (some s), false => (none, ccLitEnd s)

/-- The transition function. -/
def ccδ : CcSt → Option Bool → CcSt × List AbsI
  | (true, _), none => ((true, none), ccInp)
  | (true, _), some b => ((false, (ccStep none b).1), ccInit ++ (ccStep none b).2)
  | (false, m), none => ((false, m), [])
  | (false, m), some b => ((false, (ccStep m b).1), (ccStep m b).2)

/-- The end-of-input output. -/
def ccFin : CcSt → List AbsI
  | (true, _) => ccInit ++ ccFinal
  | (false, _) => ccFinal

/-- The start state. -/
def ccStart : CcSt := (true, none)

/-- The partial unary count of a mode. -/
def ccK : Mode → ℕ
  | .run _ k => k
  | _ => 0

/-- The transducer mode of a tokeniser mode. -/
def ccMd : Mode → Option (Option Bool)
  | .tok => none
  | .sign => some none
  | .run s _ => some (some s)

/-- The gates written for the bits `w`, read in mode `m`, when `G` gates
have been written before. -/
def ccG : Mode → ℕ → List Bool → List CSat.RGate
  | _, _, [] => [CSat.gAnd 1 1]
  | .tok, G, false :: w => CSat.gAnd 0 1 :: CSat.gConst false :: ccG .tok (G + 2) w
  | .tok, G, true :: w => ccG .sign G w
  | .sign, G, s :: w => ccG (.run s 0) G w
  | .run s k, G, true :: w => ccG (.run s (k + 1)) G w
  | .run s k, G, false :: w =>
    ⟨s, false, true, G - (k + 1), G - (k + 1)⟩ :: CSat.gAnd 2 2 :: CSat.gOr 1 2 ::
      ccG .tok (G + 3) w

theorem cc_G_sign (G : ℕ) (b : Bool) (w : List Bool) :
    ccG .sign G (b :: w) = ccG (.run b 0) G w := by cases b <;> rfl

theorem cc_G_run_false (s : Bool) (k G : ℕ) (w : List Bool) :
    ccG (.run s k) G (false :: w) =
      [⟨s, false, true, G - (k + 1), G - (k + 1)⟩, CSat.gAnd 2 2, CSat.gOr 1 2] ++
        ccG .tok (G + 3) w := rfl

theorem cc_toks_sign (b : Bool) (w : List Bool) :
    toks .sign (b :: w) = toks (.run b 0) w := by cases b <;> rfl

/-! ### The string identity -/

theorem cc_absF_down (l : List AbsI) (G k : ℕ) :
    absF (.down :: l) (G - k) (min k G) = absF l (G - (k + 1)) (min (k + 1) G) := by
  rcases Nat.lt_or_ge k G with h | h
  · obtain ⟨c, hc⟩ : ∃ c, G - k = c + 1 := ⟨G - k - 1, by omega⟩
    have e1 : G - (k + 1) = c := by omega
    have e2 : min k G = k := by omega
    have e3 : min (k + 1) G = k + 1 := by omega
    rw [hc, e1, e2, e3]
    rfl
  · have e0 : G - k = 0 := by omega
    have e1 : G - (k + 1) = 0 := by omega
    have e2 : min k G = G := by omega
    have e3 : min (k + 1) G = G := by omega
    rw [e0, e1, e2, e3]
    rfl

theorem cc_abs_inp (r : List AbsI) (c t : ℕ) :
    absF (ccInp ++ r) c t = CSat.encode [CSat.gInp] ++ absF r (c + 1) t := by
  simp [ccInp, absF, CSat.encode, CSat.encGate, CSat.gInp]

theorem cc_abs_init (r : List AbsI) (c t : ℕ) :
    absF (ccInit ++ r) c t =
      CSat.encode [CSat.gConst true, CSat.gConst false] ++ absF r (c + 2) t := by
  simp [ccInit, absF, CSat.encode, CSat.encGate, CSat.gConst]

theorem cc_abs_end (r : List AbsI) (c t : ℕ) :
    absF (ccEnd ++ r) c t =
      CSat.encode [CSat.gAnd 0 1, CSat.gConst false] ++ absF r (c + 2) t := by
  simp [ccEnd, absF, CSat.encode, CSat.encGate, CSat.gConst, CSat.gAnd, List.replicate_succ]

theorem cc_abs_final (c t : ℕ) :
    absF ccFinal c t = CSat.encode [CSat.gAnd 1 1] := by
  simp [ccFinal, absF, CSat.encode, CSat.encGate, CSat.gAnd, List.replicate_succ]

theorem cc_abs_lit (s : Bool) (r : List AbsI) (G k : ℕ) :
    absF (ccLitEnd s ++ r) (G - k) (min k G) =
      CSat.encode [⟨s, false, true, G - (k + 1), G - (k + 1)⟩, CSat.gAnd 2 2, CSat.gOr 1 2] ++
        absF r (G + 3) 0 := by
  have e : G - (k + 1) + min (k + 1) G = G := by omega
  show absF (.down :: _) _ _ = _
  rw [cc_absF_down]
  simp [absF, CSat.encode, CSat.encGate, CSat.gAnd, CSat.gOr, List.replicate_succ, e]

theorem cc_stream (w : List Bool) : ∀ (m : Mode) (G : ℕ),
    absF (Universal.trRun ccδ ccFin (false, ccMd m) (w.map some)) (G - ccK m) (min (ccK m) G) =
      CSat.encode (ccG m G w) := by
  induction w with
  | nil =>
    intro m G
    have e : ccG m G [] = [CSat.gAnd 1 1] := by cases m <;> rfl
    rw [e]
    exact cc_abs_final _ _
  | cons b w ih =>
    intro m G
    cases m with
    | tok =>
      cases b with
      | false =>
        have h := ih .tok (G + 2)
        simp only [ccK, Nat.sub_zero, Nat.zero_min, ccMd] at h ⊢
        show absF (ccEnd ++ Universal.trRun ccδ ccFin (false, none) (w.map some)) G 0 = _
        rw [cc_abs_end, h]
        rfl
      | true =>
        have h := ih .sign G
        simp only [ccK, Nat.sub_zero, Nat.zero_min, ccMd] at h ⊢
        show absF ([] ++ Universal.trRun ccδ ccFin (false, some none) (w.map some)) G 0 = _
        rw [List.nil_append, h]
        rfl
    | sign =>
      have h := ih (.run b 0) G
      simp only [ccK, Nat.sub_zero, Nat.zero_min, ccMd] at h ⊢
      show absF ([] ++ Universal.trRun ccδ ccFin (false, some (some b)) (w.map some)) G 0 = _
      rw [List.nil_append, h, cc_G_sign]
    | run s k =>
      cases b with
      | false =>
        have h := ih .tok (G + 3)
        simp only [ccK, Nat.sub_zero, Nat.zero_min, ccMd] at h ⊢
        show absF (ccLitEnd s ++ Universal.trRun ccδ ccFin (false, none) (w.map some))
          (G - k) (min k G) = _
        rw [cc_abs_lit, h, cc_G_run_false, CSat.encode_append]
      | true =>
        have h := ih (.run s (k + 1)) G
        simp only [ccK, ccMd] at h ⊢
        show absF (.down :: Universal.trRun ccδ ccFin (false, some (some s)) (w.map some))
          (G - k) (min k G) = _
        rw [cc_absF_down, h]
        rfl

theorem cc_pre_start (w : List Bool) :
    Universal.trRun ccδ ccFin (true, none) (w.map some) =
      ccInit ++ Universal.trRun ccδ ccFin (false, none) (w.map some) := by
  cases w with
  | nil => rfl
  | cons b w =>
    show (ccInit ++ (ccStep none b).2) ++ _ = ccInit ++ ((ccStep none b).2 ++ _)
    rw [List.append_assoc]
    rfl

theorem cc_pre (j : ℕ) (l : List (Option Bool)) (c : ℕ) :
    absF (Universal.trRun ccδ ccFin (true, none) (List.replicate j none ++ l)) c 0 =
      CSat.encode (List.replicate j CSat.gInp) ++
        absF (Universal.trRun ccδ ccFin (true, none) l) (c + j) 0 := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
    show absF (ccInp ++ Universal.trRun ccδ ccFin (true, none) (List.replicate j none ++ l)) c 0
      = _
    rw [cc_abs_inp, ih, List.replicate_succ]
    have e : c + 1 + j = c + (j + 1) := by omega
    rw [e]
    show _ = (CSat.encGate CSat.gInp ++ CSat.encode (List.replicate j CSat.gInp)) ++ _
    simp [CSat.encode]

/-- All gates of the circuit of `w`, padded to `n` inputs. -/
def ccAll (n : ℕ) (w : List Bool) : List CSat.RGate :=
  List.replicate n CSat.gInp ++ ([CSat.gConst true, CSat.gConst false] ++ ccG .tok (n + 2) w)

theorem cc_string (n : ℕ) (w : List Bool) :
    absF (Universal.trRun ccδ ccFin ccStart (List.replicate n none ++ w.map some)) 0 0 =
      CSat.encode (ccAll n w) := by
  have h := cc_stream w .tok (n + 2)
  simp only [ccK, Nat.sub_zero, Nat.zero_min, ccMd] at h
  show absF (Universal.trRun ccδ ccFin (true, none) _) 0 0 = _
  rw [cc_pre, cc_pre_start, cc_abs_init, Nat.zero_add, h, ccAll, CSat.encode_append,
    CSat.encode_append]

/-! ### Semantics -/

/-- The bottom `n` wires of `W` are the values of the variables. -/
def ccGood (σ : ℕ → Bool) (n : ℕ) (W : List Bool) : Prop :=
  n ≤ W.length ∧ ∀ v < n, W.getD (W.length - 1 - v) false = σ v

theorem ccGood_cons {σ : ℕ → Bool} {n : ℕ} {W : List Bool} (x : Bool) (h : ccGood σ n W) :
    ccGood σ n (x :: W) := by
  refine ⟨by have := h.1; simp only [List.length_cons]; omega, fun v hv => ?_⟩
  have h1 := h.1
  have e : (x :: W).length - 1 - v = (W.length - 1 - v) + 1 := by
    simp only [List.length_cons]; omega
  rw [e, List.getD_cons_succ]
  exact h.2 v hv

theorem cc_inputs (y : List Bool) (n : ℕ) :
    ccGood (fun v => y.getD v false) n (CSat.runGates (List.replicate n CSat.gInp) y []) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
  | succ n ih =>
    have hl : (CSat.runGates (List.replicate n CSat.gInp) y []).length = n := by
      rw [CSat.runGates_length]; simp
    have hy : CSat.yAfter (List.replicate n CSat.gInp) y = y.drop n := by
      simp [CSat.yAfter, List.countP_replicate, CSat.gInp_isInp]
    rw [List.replicate_succ', CSat.runGates_append, hy]
    show ccGood _ _ ((y.drop n).headD false :: _)
    refine ⟨by simp only [List.length_cons, hl]; exact Nat.le_refl _, fun v hv => ?_⟩
    simp only [List.length_cons, hl]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | h
    · have e : n + 1 - 1 - v = (n - 1 - v) + 1 := by omega
      rw [e, List.getD_cons_succ]
      have := ih.2 v h
      rw [hl] at this
      exact this
    · subst h
      have e : v + 1 - 1 - v = 0 := by omega
      rw [e]
      simp [List.getD_eq_getElem?_getD, List.head?_drop]

theorem cc_run_step (g : CSat.RGate) (gs : List CSat.RGate) (y v : List Bool)
    (h : g.isInp = false) :
    CSat.runGates (g :: gs) y v = CSat.runGates gs y (g.val y v :: v) := by
  show CSat.runGates gs (if g.isInp then y.tail else y) _ = _
  rw [h]
  rfl

theorem cc_litval (σ : ℕ → Bool) (s : Bool) (a k : ℕ) (y W : List Bool)
    (h : W.getD a false = σ k) :
    (⟨s, false, true, a, a⟩ : CSat.RGate).val y W = litEval σ (s, k) := by
  show CSat.gop s false true _ (W.getD a false) (W.getD a false) = (σ k == s)
  rw [h]
  cases s <;> cases σ k <;> rfl

theorem cc_sem (σ : ℕ → Bool) (n : ℕ) (w : List Bool) :
    ∀ (m : Mode) (cur : Clause) (Facc : Bool) (W y : List Bool),
      ccGood σ n W → ccK m + w.length ≤ n →
      (CSat.runGates (ccG m (W.length + 2) w) y (clauseEval σ cur :: Facc :: W)).headD false =
        (Facc && cnfEval σ (grp cur (toks m w))) := by
  induction w with
  | nil =>
    intro m cur Facc W y _ _
    have e : ccG m (W.length + 2) [] = [CSat.gAnd 1 1] := by cases m <;> rfl
    have e2 : toks m [] = [] := by cases m <;> rfl
    rw [e, e2]
    show (Facc && Facc) = (Facc && true)
    cases Facc <;> rfl
  | cons b w ih =>
    intro m cur Facc W y hg hk
    simp only [List.length_cons] at hk
    cases m with
    | tok =>
      cases b with
      | false =>
        have h := ih .tok [] (clauseEval σ cur && Facc) (clauseEval σ cur :: Facc :: W) y
          (ccGood_cons _ (ccGood_cons _ hg)) (by simp only [ccK]; omega)
        show (CSat.runGates (ccG .tok (W.length + 2 + 2) w) y
          (false :: (clauseEval σ cur && Facc) :: clauseEval σ cur :: Facc :: W)).headD false
            = (Facc && cnfEval σ (cur :: grp [] (toks .tok w)))
        have e : clauseEval σ [] = false := rfl
        rw [e] at h
        simp only [List.length_cons] at h
        rw [h]
        show _ = (Facc && (clauseEval σ cur && cnfEval σ (grp [] (toks .tok w))))
        cases Facc <;> cases clauseEval σ cur <;> rfl
      | true =>
        exact ih .sign cur Facc W y hg (by simp only [ccK]; omega)
    | sign =>
      rw [cc_G_sign, cc_toks_sign]
      exact ih (.run b 0) cur Facc W y hg (by simp only [ccK]; omega)
    | run s k =>
      simp only [ccK] at hk
      cases b with
      | true =>
        exact ih (.run s (k + 1)) cur Facc W y hg (by simp only [ccK]; omega)
      | false =>
        have hv : (clauseEval σ cur :: Facc :: W).getD (W.length + 2 - (k + 1)) false = σ k := by
          have := (ccGood_cons (clauseEval σ cur) (ccGood_cons Facc hg)).2 k (by omega)
          simp only [List.length_cons] at this
          have e : W.length + 2 - (k + 1) = W.length + 1 + 1 - 1 - k := by omega
          rw [e]
          exact this
        have hL := cc_litval σ s _ k y _ hv
        have h := ih .tok (cur ++ [(s, k)]) Facc
          (litEval σ (s, k) :: clauseEval σ cur :: Facc :: W) y
          (ccGood_cons _ (ccGood_cons _ (ccGood_cons _ hg))) (by simp only [ccK]; omega)
        have e : clauseEval σ (cur ++ [(s, k)]) = (litEval σ (s, k) || clauseEval σ cur) := by
          simp [clauseEval, Bool.or_comm]
        rw [e] at h
        simp only [List.length_cons] at h
        have hi : (⟨s, false, true, W.length + 2 - (k + 1), W.length + 2 - (k + 1)⟩ :
            CSat.RGate).isInp = false := by cases s <;> rfl
        rw [cc_G_run_false]
        show (CSat.runGates (_ :: CSat.gAnd 2 2 :: CSat.gOr 1 2 :: _) y _).headD false = _
        rw [cc_run_step _ _ _ _ hi, cc_run_step _ _ _ _ (CSat.gAnd_isInp 2 2),
          cc_run_step _ _ _ _ (CSat.gOr_isInp 1 2), hL]
        have e3 : (CSat.gAnd 2 2).val y
            (litEval σ (s, k) :: clauseEval σ cur :: Facc :: W) = Facc := Bool.and_self _
        rw [e3]
        exact h

theorem cc_eval (w y : List Bool) :
    CSat.evalCode (absF (Universal.trRun ccδ ccFin ccStart
      (List.replicate w.length none ++ w.map some)) 0 0) y =
      cnfEval (fun v => y.getD v false) (decodeCnf w) := by
  rw [cc_string, CSat.evalCode_encode, ccAll, CSat.runGates_append]
  have hg := cc_inputs y w.length
  have hl : (CSat.runGates (List.replicate w.length CSat.gInp) y []).length = w.length := by
    rw [CSat.runGates_length]; simp
  have h := cc_sem (fun v => y.getD v false) w.length w .tok [] true _
    (CSat.yAfter (List.replicate w.length CSat.gInp) y) hg (by simp [ccK])
  rw [hl] at h
  rw [Bool.true_and] at h
  exact h

/-! ### Variables of the decoded formula -/

theorem cc_var_lt (B : ℕ) (w : List Bool) : ∀ (m : Mode) (cur : Clause),
    (∀ l ∈ cur, l.2 < B) → ccK m + w.length ≤ B →
      ∀ c ∈ grp cur (toks m w), ∀ l ∈ c, l.2 < B := by
  induction w with
  | nil =>
    intro m cur _ _ c hc
    have e2 : toks m [] = [] := by cases m <;> rfl
    rw [e2] at hc
    cases hc
  | cons b w ih =>
    intro m cur hcur hk
    simp only [List.length_cons] at hk
    cases m with
    | tok =>
      cases b with
      | false =>
        intro c hc
        rcases List.mem_cons.mp hc with h | h
        · subst h; exact hcur
        · exact ih .tok [] (fun l hl => absurd hl List.not_mem_nil)
            (by simp only [ccK]; omega) c h
      | true => exact ih .sign cur hcur (by simp only [ccK]; omega)
    | sign =>
      rw [cc_toks_sign]
      exact ih (.run b 0) cur hcur (by simp only [ccK]; omega)
    | run s k =>
      simp only [ccK] at hk
      cases b with
      | true => exact ih (.run s (k + 1)) cur hcur (by simp only [ccK]; omega)
      | false =>
        refine ih .tok (cur ++ [(s, k)]) (fun l hl => ?_) (by simp only [ccK]; omega)
        rcases List.mem_append.mp hl with h | h
        · exact hcur l h
        · rw [List.mem_singleton.mp h]
          show k < B
          omega

theorem decode_var_lt (w : List Bool) : ∀ c ∈ decodeCnf w, ∀ l ∈ c, l.2 < w.length :=
  cc_var_lt w.length w .tok [] (fun l hl => absurd hl List.not_mem_nil)
    (by simp only [ccK]; omega)

theorem cc_cnfEval_congr (σ τ : ℕ → Bool) (f : Cnf)
    (h : ∀ c ∈ f, ∀ l ∈ c, σ l.2 = τ l.2) : cnfEval σ f = cnfEval τ f := by
  have hc : ∀ c : Clause, (∀ l ∈ c, σ l.2 = τ l.2) → clauseEval σ c = clauseEval τ c := by
    intro c
    induction c with
    | nil => intro _; rfl
    | cons l c ih =>
      intro h
      show (litEval σ l || clauseEval σ c) = (litEval τ l || clauseEval τ c)
      rw [ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]
      unfold litEval
      rw [h l List.mem_cons_self]
  induction f with
  | nil => rfl
  | cons c f ih =>
    show (clauseEval σ c && cnfEval σ f) = (clauseEval τ c && cnfEval τ f)
    rw [ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')), hc c (h c List.mem_cons_self)]

theorem cc_mem (w : List Bool) :
    w ∈ CnfSat ↔ absF (Universal.trRun ccδ ccFin ccStart
      (List.replicate w.length none ++ w.map some)) 0 0 ∈ CircuitSat := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨(List.range w.length).map σ, ?_⟩
    rw [cc_eval, ← hσ]
    apply cc_cnfEval_congr
    intro c hc l hl
    have := decode_var_lt w c hc l hl
    simp [List.getD_eq_getElem?_getD, this]
  · rintro ⟨y, hy⟩
    rw [cc_eval] at hy
    exact ⟨_, hy⟩

end CnfS

end

/-! ## Part 6. Soundness of the code format, the width test and the assembly -/

section

open Turing Computability

namespace CnfS

/-! ### Decoding inverts encoding -/

theorem toks_run_replicate (s : Bool) (k v : ℕ) (w : List Bool) :
    toks (.run s k) (List.replicate v true ++ false :: w) = some (s, k + v) :: toks .tok w := by
  induction v generalizing k with
  | zero => rfl
  | succ v ih =>
    show toks (.run s (k + 1)) (List.replicate v true ++ false :: w) = _
    rw [ih]
    congr 3
    omega

theorem toks_encLit (l : Lit) (w : List Bool) :
    toks .tok (encLit l ++ w) = some l :: toks .tok w := by
  obtain ⟨s, v⟩ := l
  have e : encLit (s, v) ++ w = true :: s :: (List.replicate v true ++ false :: w) := by
    simp [encLit]
  have e2 : toks .tok (true :: s :: (List.replicate v true ++ false :: w)) =
      toks (.run s 0) (List.replicate v true ++ false :: w) := by
    cases s <;> rfl
  rw [e, e2, toks_run_replicate, Nat.zero_add]

theorem toks_encClause (c : Clause) (w : List Bool) :
    toks .tok (encClause c ++ w) = c.map some ++ none :: toks .tok w := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have e : encClause (l :: c) ++ w = encLit l ++ (encClause c ++ w) := by
      simp [encClause]
    rw [e, toks_encLit, ih]
    rfl

theorem grp_lits (cur c : Clause) (l : List Tok) :
    grp cur (c.map some ++ none :: l) = (cur ++ c) :: grp [] l := by
  induction c generalizing cur with
  | nil => simp [grp]
  | cons x c ih =>
    show grp (cur ++ [x]) (c.map some ++ none :: l) = _
    rw [ih]
    simp

/-- Decoding inverts encoding. -/
theorem decodeCnf_encodeCnf (f : Cnf) : decodeCnf (encodeCnf f) = f := by
  unfold decodeCnf
  induction f with
  | nil => rfl
  | cons c f ih =>
    show grp [] (toks .tok (encClause c ++ encodeCnf f)) = _
    rw [toks_encClause, grp_lits, ih]
    rfl

/-- The code of a formula is in `CnfSat` exactly when the formula is
satisfiable. -/
theorem encodeCnf_mem_cnfSat (f : Cnf) : encodeCnf f ∈ CnfSat ↔ Satisfiable f := by
  show Satisfiable (decodeCnf (encodeCnf f)) ↔ _
  rw [decodeCnf_encodeCnf]

/-- The code of a formula is in `ThreeSat` exactly when every clause has at
most three literals and the formula is satisfiable. -/
theorem encodeCnf_mem_threeSat (f : Cnf) :
    encodeCnf f ∈ ThreeSat ↔ (∀ c ∈ f, c.length ≤ 3) ∧ Satisfiable f := by
  show (∀ c ∈ decodeCnf (encodeCnf f), c.length ≤ 3) ∧ Satisfiable (decodeCnf (encodeCnf f)) ↔ _
  rw [decodeCnf_encodeCnf]

/-- Assignments may be taken to be bitstrings no longer than the code, read
with default `false`. -/
theorem cnfSat_iff_list (w : List Bool) :
    w ∈ CnfSat ↔ ∃ y : List Bool, y.length ≤ w.length ∧
      cnfEval (fun v => y.getD v false) (decodeCnf w) = true := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (cc_mem w).mp h
    rw [cc_eval] at hy
    refine ⟨y.take w.length, by simp, ?_⟩
    rw [← hy]
    refine cc_cnfEval_congr _ _ _ fun c hc l hl => ?_
    have hv := decode_var_lt w c hc l hl
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt hv]
  · rintro ⟨y, -, hy⟩
    exact ⟨_, hy⟩

/-! ### Sanity checks -/

theorem nil_mem_cnfSat : ([] : List Bool) ∈ CnfSat := ⟨fun _ => false, rfl⟩

theorem emptyClause_notMem_cnfSat : encodeCnf [[]] ∉ CnfSat := by
  rw [encodeCnf_mem_cnfSat]
  rintro ⟨σ, hσ⟩
  exact Bool.false_ne_true hσ

theorem unit_mem_cnfSat : encodeCnf [[(true, 0)]] ∈ CnfSat := by
  rw [encodeCnf_mem_cnfSat]
  exact ⟨fun _ => true, rfl⟩

theorem contradiction_notMem_cnfSat : encodeCnf [[(true, 0)], [(false, 0)]] ∉ CnfSat := by
  rw [encodeCnf_mem_cnfSat]
  rintro ⟨σ, hσ⟩
  revert hσ
  unfold cnfEval clauseEval litEval
  cases σ 0 <;> simp

/-- An ill-formed string: the clause `x₀ ∨ ¬x₀ …` is never closed, so the
decoded formula is empty. Likewise a contradiction followed by an unclosed
clause stays unsatisfiable. -/
theorem unterminated_mem_cnfSat :
    decodeCnf (encLit (true, 0) ++ encLit (false, 0)) = [] ∧
      encLit (true, 0) ++ encLit (false, 0) ∈ CnfSat ∧
      encodeCnf [[]] ++ encLit (true, 0) ∉ CnfSat := by
  refine ⟨rfl, ⟨fun _ => false, rfl⟩, ?_⟩
  rintro ⟨σ, hσ⟩
  exact Bool.false_ne_true hσ

theorem cnfSat_ne_zero : CnfSat ≠ (0 : Language Bool) := by
  intro h
  have hm := nil_mem_cnfSat
  rw [h] at hm
  exact Language.notMem_zero _ hm

theorem cnfSat_ne_top : CnfSat ≠ (⊤ : Language Bool) := by
  intro h
  apply emptyClause_notMem_cnfSat
  rw [h]
  trivial

theorem nil_mem_threeSat : ([] : List Bool) ∈ ThreeSat :=
  ⟨fun c hc => by simp [decodeCnf, toks, grp] at hc, fun _ => false, rfl⟩

theorem threeSat_le_cnfSat : ThreeSat ≤ CnfSat := fun _ h => h.2

/-- A satisfiable formula with a clause of four literals: its code is in
`CnfSat` but not in `ThreeSat`. -/
theorem wide_notMem_threeSat :
    encodeCnf [[(true, 0), (true, 1), (true, 2), (true, 3)]] ∈ CnfSat ∧
      encodeCnf [[(true, 0), (true, 1), (true, 2), (true, 3)]] ∉ ThreeSat := by
  rw [encodeCnf_mem_cnfSat, encodeCnf_mem_threeSat]
  refine ⟨⟨fun _ => true, rfl⟩, fun h => ?_⟩
  have := h.1 _ (List.mem_singleton_self _)
  simp at this

theorem threeSat_ne_zero : ThreeSat ≠ (0 : Language Bool) := by
  intro h
  have hm := nil_mem_threeSat
  rw [h] at hm
  exact Language.notMem_zero _ hm

theorem threeSat_ne_top : ThreeSat ≠ (⊤ : Language Bool) := by
  intro h
  apply emptyClause_notMem_cnfSat
  apply threeSat_le_cnfSat
  rw [h]
  trivial

/-! ### The width test is a finite automaton -/

/-- The automaton state for a tokeniser mode: `none` expecting a token,
`some false` expecting a sign, `some true` inside a unary index. -/
def wMode : Mode → Option Bool
  | .tok => none
  | .sign => some false
  | .run _ _ => some true

/-- Count up to four. -/
def wSucc (c : Fin 5) : Fin 5 := ⟨min (c.val + 1) 4, by omega⟩

/-- One step of the width automaton. The state holds the number of literals
of the current clause (capped at four), the tokeniser mode, and whether all
completed clauses had at most three literals. -/
def wStep (s : Fin 5 × Option Bool × Bool) (a : Bool) : Fin 5 × Option Bool × Bool :=
  match s.2.1, a with
  | none, false => (0, none, s.2.2 && decide (s.1.val < 4))
  | none, true => (s.1, some false, s.2.2)
  | some false, _ => (s.1, some true, s.2.2)
  | some true, true => (s.1, some true, s.2.2)
  | some true, false => (wSucc s.1, none, s.2.2)

theorem w_fold (w : List Bool) : ∀ (m : Mode) (cur : Clause) (c : Fin 5) (ok : Bool),
    c.val = min cur.length 4 →
    (w.foldl wStep (c, wMode m, ok)).2.2 =
      (ok && (grp cur (toks m w)).all fun cl => decide (cl.length ≤ 3)) := by
  induction w with
  | nil =>
    intro m cur c ok _
    cases m <;> simp [toks, grp]
  | cons a w ih =>
    intro m cur c ok hc
    cases m with
    | tok =>
      cases a with
      | false =>
        show (w.foldl wStep (0, wMode .tok, ok && decide (c.val < 4))).2.2 = _
        rw [ih .tok [] 0 _ (by simp)]
        have e : decide (c.val < 4) = decide (cur.length ≤ 3) := by
          rw [hc]
          apply decide_eq_decide.mpr
          omega
        simp [toks, grp, e, Bool.and_assoc]
      | true =>
        show (w.foldl wStep (c, wMode .sign, ok)).2.2 = _
        rw [ih .sign cur c ok hc]
        rfl
    | sign =>
      show (w.foldl wStep (c, wMode (.run a 0), ok)).2.2 = _
      rw [ih (.run a 0) cur c ok hc]
      cases a <;> rfl
    | run s k =>
      cases a with
      | true =>
        show (w.foldl wStep (c, wMode (.run s (k + 1)), ok)).2.2 = _
        rw [ih (.run s (k + 1)) cur c ok hc]
        rfl
      | false =>
        show (w.foldl wStep (wSucc c, wMode .tok, ok)).2.2 = _
        rw [ih .tok (cur ++ [(s, k)]) (wSucc c) ok (by simp [wSucc, hc]; omega)]
        rfl

theorem w_trRun (w : List Bool) (s : Fin 5 × Option Bool × Bool) :
    Universal.trRun (fun s a => (wStep s a, ([] : List Bool))) (fun s => [s.2.2]) s w =
      [(w.foldl wStep s).2.2] := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (wStep s a)

end CnfS

/-- The bitstrings whose decoded formula has at most three literals in every
clause. -/
def Width3 : Language Bool := {w | ∀ c ∈ CnfS.decodeCnf w, c.length ≤ 3}

namespace CnfS

theorem w_decide (w : List Bool) :
    w ∈ Width3 ↔ (w.foldl wStep (0, none, true)).2.2 = true := by
  have h := w_fold w .tok [] 0 true (by simp)
  have h' : (w.foldl wStep (0, none, true)).2.2 =
      (grp [] (toks .tok w)).all fun cl => decide (cl.length ≤ 3) := by
    simpa [wMode] using h
  rw [h']
  show (∀ c ∈ grp [] (toks .tok w), c.length ≤ 3) ↔ _
  simp

theorem w_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool
      (fun w : List Bool => (w.foldl wStep (0, none, true)).2.2)) := by
  have h := Universal.transducerComputable (id : List Bool → List Bool)
    (fun (s : Fin 5 × Option Bool × Bool) a => (wStep s a, ([] : List Bool)))
    (fun s => [s.2.2]) (0, none, true)
  have e : (fun w : List Bool => Universal.trRun
      (fun (s : Fin 5 × Option Bool × Bool) a => (wStep s a, ([] : List Bool)))
      (fun s => [s.2.2]) (0, none, true) (id w)) =
      fun w => encodeBool ((w.foldl wStep (0, none, true)).2.2) := by
    funext w
    exact w_trRun w _
  rw [e] at h
  exact ⟨{ tm := h.tm
           inputAlphabet := h.inputAlphabet
           outputAlphabet := h.outputAlphabet
           time := h.time
           outputsFun := h.outputsFun }⟩

/-! ### The two reductions as polynomial-time functions -/

/-- The Tseitin reduction: from a circuit code to the code of its Tseitin
formula. -/
def tsRed (w : List Bool) : List Bool := absF (Universal.trRun tsδ tsFin tsStart w) 0 0

theorem tsRed_eq (w : List Bool) : tsRed w = encodeCnf (tseitin (CSat.parse w)) := ts_red w

theorem tsRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits tsRed) := by
  obtain ⟨h2⟩ := absComputable
  have h1 := Universal.transducerComputable (id : List Bool → List Bool) tsδ tsFin tsStart
  exact ⟨compComputableInPolyTime h1 h2⟩

theorem tsRed_mem (w : List Bool) : w ∈ CircuitSat ↔ tsRed w ∈ CnfSat := by
  rw [tsRed_eq, encodeCnf_mem_cnfSat, tseitin_sat]
  rfl

theorem tsRed_mem_three (w : List Bool) : w ∈ CircuitSat ↔ tsRed w ∈ ThreeSat := by
  rw [tsRed_eq, encodeCnf_mem_threeSat, tseitin_sat]
  exact ⟨fun h => ⟨tseitin_width _, h⟩, fun h => h.2⟩

/-- The reduction from formulas to circuits. -/
def ccRed (w : List Bool) : List Bool :=
  absF (Universal.trRun ccδ ccFin ccStart (List.replicate w.length none ++ w.map some)) 0 0

theorem ccRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits ccRed) := by
  obtain ⟨h0⟩ := Universal.padPoly Bool Polynomial.X
  obtain ⟨h2⟩ := absComputable
  have h1 := Universal.transducerComputable (id : List (Option Bool) → List (Option Bool))
    ccδ ccFin ccStart
  have h := compComputableInPolyTime (compComputableInPolyTime h0 h1) h2
  refine CSat.computable_congr h fun w => ?_
  simp [ccRed]

end CnfS

end

/-! ### The theorems -/

theorem circuitSat_reducible_cnfSat : PolyTimeReducible CircuitSat CnfSat :=
  ⟨CnfS.tsRed, CnfS.tsRed_computable, CnfS.tsRed_mem⟩

theorem circuitSat_reducible_threeSat : PolyTimeReducible CircuitSat ThreeSat :=
  ⟨CnfS.tsRed, CnfS.tsRed_computable, CnfS.tsRed_mem_three⟩

theorem cnfSat_reducible_circuitSat : PolyTimeReducible CnfSat CircuitSat :=
  ⟨CnfS.ccRed, CnfS.ccRed_computable, CnfS.cc_mem⟩

theorem inNP_cnfSat : InNP CnfSat := inNP_of_reducible cnfSat_reducible_circuitSat inNP_circuitSat

theorem npHard_cnfSat : NPHard CnfSat :=
  npHard_of_reducible npHard_circuitSat circuitSat_reducible_cnfSat

/-- CNF satisfiability is NP-complete. -/
theorem cnfSat_npComplete : NPComplete CnfSat := ⟨inNP_cnfSat, npHard_cnfSat⟩

theorem pEqNP_iff_inP_cnfSat : PEqNP ↔ InP CnfSat :=
  pEqNP_iff_npComplete_inP cnfSat_npComplete

theorem inP_width3 : InP Width3 :=
  ⟨_, CnfS.w_decide, CnfS.w_computable⟩

theorem threeSat_eq : ThreeSat = Width3 ⊓ CnfSat := rfl

theorem inNP_threeSat : InNP ThreeSat :=
  inNP_inf (inP_imp_inNP _ inP_width3) inNP_cnfSat

theorem npHard_threeSat : NPHard ThreeSat :=
  npHard_of_reducible npHard_circuitSat circuitSat_reducible_threeSat

/-- 3-CNF satisfiability is NP-complete. -/
theorem threeSat_npComplete : NPComplete ThreeSat := ⟨inNP_threeSat, npHard_threeSat⟩

theorem pEqNP_iff_inP_threeSat : PEqNP ↔ InP ThreeSat :=
  pEqNP_iff_npComplete_inP threeSat_npComplete

#print axioms cnfSat_npComplete
#print axioms pEqNP_iff_inP_cnfSat
#print axioms threeSat_npComplete
#print axioms pEqNP_iff_inP_threeSat

#print axioms inNP_cnfSat
#print axioms npHard_cnfSat
#print axioms inNP_threeSat
#print axioms npHard_threeSat
#print axioms circuitSat_reducible_cnfSat
#print axioms circuitSat_reducible_threeSat
#print axioms cnfSat_reducible_circuitSat
#print axioms inP_width3
#print axioms CnfS.decodeCnf_encodeCnf
#print axioms CnfS.encodeCnf_mem_cnfSat
#print axioms CnfS.encodeCnf_mem_threeSat
#print axioms CnfS.cnfSat_iff_list
#print axioms CnfS.cnfSat_ne_zero
#print axioms CnfS.cnfSat_ne_top
#print axioms CnfS.threeSat_ne_zero
#print axioms CnfS.threeSat_ne_top
#print axioms CnfS.wide_notMem_threeSat
#print axioms CnfS.unterminated_mem_cnfSat
#print axioms CnfS.absComputable
#print axioms CnfS.tseitin_sat
#print axioms CnfS.tseitin_width
#print axioms CnfS.ts_red
#print axioms CnfS.cc_eval
#print axioms CnfS.decode_var_lt
#print axioms CnfS.cc_mem
#print axioms threeSat_eq

end PvsNpCertificates
