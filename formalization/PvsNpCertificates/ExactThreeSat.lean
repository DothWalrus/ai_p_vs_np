module

public import PvsNpCertificates.CnfSat
import Mathlib.Tactic

/-!
NP-completeness of 3-SAT with EXACTLY three literals in every clause, for the
classes of `Statement.lean`:

    theorem threeSat_reducible_exactThreeSat : PolyTimeReducible ThreeSat ExactThreeSat
    theorem inNP_exactThreeSat : InNP ExactThreeSat
    theorem exactThreeSat_npComplete : NPComplete ExactThreeSat
    theorem pEqNP_iff_inP_exactThreeSat : PEqNP ↔ InP ExactThreeSat

All four are proved unconditionally in this file, on top of
`npHard_threeSat` and `inNP_cnfSat` (`CnfSat.lean`). Every stage is
complete: the padding map on formulas and its correctness, the reduction as
one finite-state transducer with a specification for every bitstring, its
computability, membership in NP, and the soundness of the code format. This
is classical material: padding short clauses is a standard exercise (3-SAT
with at most three literals per clause is in Karp 1972; exactly three
literals per clause is the convention of Garey and Johnson 1979, whose
clauses are sets of literals, see the main caveat below). Nothing here bears
on whether P = NP.

## The language

    def ExactThreeSat : Language Bool :=
      {w | (∀ c ∈ CnfS.decodeCnf w, c.length = 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}

Formulas, their semantics, the code format and the decoder are those of
`CnfSat.lean`, unchanged. A literal is a pair `(s, v)` of a sign (`true` =
positive) and a variable index `v : ℕ`; a clause is a LIST of literals, a
formula a list of clauses; `Satisfiable f` means that some `σ : ℕ → Bool`
makes a literal of every clause true. Variable indices are absolute and
written in unary: the literal `(s, v)` is coded as `true`, the bit `s`,
`true ^ v`, `false`; a clause is the codes of its literals followed by
`false`; a formula is the concatenation of the codes of its clauses
(`CnfS.encodeCnf`). The decoder `CnfS.decodeCnf` is total: at a token
boundary `false` closes the current clause and `true` starts a literal;
whatever follows the last clause-closing `false` is ignored (a literal cut
short by the end of the string is dropped, and so are the literals of a
clause that is never closed).

Soundness with respect to the standard semantics, for every formula `f`
(`E3S.encodeCnf_mem_exactThreeSat`):

    encodeCnf f ∈ ExactThreeSat ↔ (∀ c ∈ f, c.length = 3) ∧ Satisfiable f

MAIN CAVEAT: repeated literals count. The width of a clause is the length of
the list of its literals. A literal may occur several times in a clause, and
a variable may occur in both signs; `x₀ ∨ x₀ ∨ x₀` is a clause with exactly
three literals (`E3S.repeated_mem_exactThreeSat`). The reduction relies on
this: its output contains the clause `¬z ∨ ¬z ∨ ¬z` and clauses such as
`l ∨ z ∨ z`. The variants in which the three literals of a clause must be
pairwise different (clauses as sets of three literals, the convention of
Garey and Johnson 1979), or must have three different variables, are NOT
formalized here, and they do not follow from this file: the output of the
reduction always contains the clause `¬z ∨ ¬z ∨ ¬z`, so it is never an
instance of them, and `ThreeSat` itself allows repeated literals, which
padding does not remove. The usual textbook reduction to those variants pads
a short clause with one or two fresh variables in every sign pattern (two or
four clauses in place of one), so it needs unused indices and several copies
of the clause's literals; the transducer of this file produces neither.

Other conventions a reader must know.

* Membership of an ill-formed string is membership of the formula that the
  total decoder returns. The empty string decodes to the empty formula and
  is a member (`E3S.nil_mem_exactThreeSat`). The width condition is on the
  decoded formula, so a final clause that is never closed is ignored
  whatever its width (`E3S.unterminated_mem_exactThreeSat`).
* A closed clause with 0, 1, 2 or more than 3 literals makes a string a
  non-member, also when the decoded formula is satisfiable (examples with
  two and with four literals: `E3S.short_notMem_exactThreeSat`,
  `E3S.wide_notMem_exactThreeSat`). `ExactThreeSat ≤ ThreeSat`
  (`exactThreeSat_subset_threeSat`), and the inclusion is proper
  (`exactThreeSat_ne_threeSat`).
* Indices are unary, as in `CnfSat.lean`. The exact-width variant with
  binary indices is not formalized (`CnfSatBin.lean` treats "at most three").

## The reduction from `ThreeSat`

The padding map on formulas (`namespace E3S`, Part 1, no machines). Let `z`
be variable `0`.

    def shiftLit (l : Lit) : Lit := (l.1, l.2 + 1)
    def padCl (c : Clause) : Clause := c.map shiftLit ++ List.replicate (3 - c.length) zPos
    def pad3 (f : Cnf) : Cnf := [zNeg, zNeg, zNeg] :: f.map padCl

`pad3 f` renames every variable `x` of `f` to `x + 1`, appends `3 - m`
copies of the positive literal `z` to every clause with `m < 3` literals
(clauses with three or more literals are only renamed) and puts the clause
`¬z ∨ ¬z ∨ ¬z` in front. The empty clause becomes `z ∨ z ∨ z`. Then

    theorem pad3_width (f : Cnf) : (∀ c ∈ pad3 f, c.length = 3) ↔ ∀ c ∈ f, c.length ≤ 3
    theorem sat_pad3 (f : Cnf) : Satisfiable (pad3 f) ↔ Satisfiable f
    theorem pad3_spec (f : Cnf) :
        ((∀ c ∈ pad3 f, c.length = 3) ∧ Satisfiable (pad3 f)) ↔
          ((∀ c ∈ f, c.length ≤ 3) ∧ Satisfiable f)

`sat_pad3` carries no hypothesis on the widths: an assignment satisfies
`pad3 f` exactly when it makes `z` false and its shift satisfies `f`
(`E3S.cnfEval_pad3`). A clause of `f` with more than three literals gives a
clause of `pad3 f` with more than three literals, so both sides of
`pad3_spec` are then false.

The machine (Part 2). `E3S.e3Red` is ONE finite-state transducer
(`E3S.redδ`, `E3S.redFin`, thirteen states: a start state, and a phase of
the tokeniser together with the number of literals of the current clause
capped at three), run by the generic transducer machine
(`Universal.transducerComputable`). No new Turing machine is written. No
literal has to be copied twice and no index has to be computed:

* with its first step, or as its final output if the input is empty, it
  writes the ten bits of the code of `¬z ∨ ¬z ∨ ¬z`;
* it copies every literal and writes one more mark after the sign bit (the
  index `x` becomes `x + 1`);
* at a `false` that closes a clause in which it has counted `m` literals it
  writes `3 - m` codes of the literal `z` (none if `m ≥ 3`) and then the
  `false`.

Specification, for EVERY bitstring `w` and every formula `f`:

    theorem e3Red_spec (w : List Bool) : decodeCnf (e3Red w) = pad3 (decodeCnf w)
    theorem e3Red_encodeCnf (f : Cnf) : e3Red (encodeCnf f) = encodeCnf (pad3 f)
    theorem e3Red_mem (w : List Bool) : w ∈ ThreeSat ↔ e3Red w ∈ ExactThreeSat

What the output looks like. It always begins with the code of
`¬z ∨ ¬z ∨ ¬z` (`E3S.e3Red_eq`). On a canonical code it is exactly the
canonical code of the padded formula. On other inputs only the decoded form
is proved, and the output need not be a canonical code: a literal cut short
or a last clause that is never closed is copied (renamed as far as it goes)
without padding and without a terminator, and the decoder drops it on both
sides. This is why the clause `¬z ∨ ¬z ∨ ¬z` is written first and not last.
For instance `e3Red (encLit (true, 2))` is the code of `¬z ∨ ¬z ∨ ¬z`
followed by `encLit (true, 3)` (`E3S.e3Red_examples`), which is not the code
of any formula (`E3S.e3Red_not_canonical`). If the input has a closed clause
with more than three literals, so has the output, and the output is not in
`ExactThreeSat`, as the input is not in `ThreeSat`.

## Membership in NP

`ExactThreeSat = ExactWidth3 ⊓ CnfSat` holds by definition
(`exactThreeSat_eq`), where `ExactWidth3` is the set of bitstrings whose
decoded formula has exactly three literals in every clause. `ExactWidth3`
is decided by a finite automaton (`E3S.xStep`, the automaton of
`inP_width3` with the test "exactly three" at the end of a clause), so it is
in P (`inP_exactWidth3`); then `inNP_inf`, `inP_imp_inNP` and `inNP_cnfSat`
give `inNP_exactThreeSat`. NP-hardness is `npHard_threeSat` followed by the
reduction above.

## Hypotheses of helper theorems

`E3S.clauseEval_padCl` assumes `σ 0 = false`. `E3S.red_run` and
`E3S.red_run_clause` assume that the counter in the state is the number of
literals read so far in the current clause, capped at three
(`c.val = min cur.length 3`, respectively `cs.val = min n 3`), and
`E3S.x_fold` the same with the cap four (`c.val = min cur.length 4`). The
other theorems carry no hypotheses beyond those displayed.

## Conventions chosen for the convenience of the proof

* Repeated literals are allowed in a clause (the main caveat above). The
  reduction uses them: it pads with copies of one literal and so is a single
  finite-state transduction. That no finite-state transduction reaches the
  variants without repetitions is not proved.
* The padding variable is variable `0` and every variable of the input is
  renamed `x ↦ x + 1`, so that no unused index has to be computed.
* The clause `¬z ∨ ¬z ∨ ¬z` comes first, so that an unfinished last clause
  of the input stays unfinished in the output.
* The unary indices and the total decoder of `CnfSat.lean` are kept.

## What is not proved

The variants with pairwise different literals or with three different
variables per clause; the exact-width variant with binary indices; anything
about whether `ExactThreeSat` is in P.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-- 3-SAT with exactly three literals in every clause: the bitstrings whose
decoded formula has exactly three literals in every clause and is
satisfiable. The three literals of a clause need not be distinct. -/
def ExactThreeSat : Language Bool :=
  {w | (∀ c ∈ CnfS.decodeCnf w, c.length = 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}

/-- The bitstrings whose decoded formula has exactly three literals in every
clause. -/
def ExactWidth3 : Language Bool := {w | ∀ c ∈ CnfS.decodeCnf w, c.length = 3}

namespace E3S

open CnfS

/-! ## Part 1. The padding map on formulas (no machines) -/

/-- Rename the variable `x` of a literal to `x + 1`. -/
def shiftLit (l : Lit) : Lit := (l.1, l.2 + 1)

/-- The positive literal of the padding variable `z`, which is variable `0`. -/
def zPos : Lit := (true, 0)

/-- The negative literal of the padding variable `z`. -/
def zNeg : Lit := (false, 0)

/-- Pad a clause: rename its variables and append `3 - m` copies of the
literal `z`, where `m` is the number of its literals. A clause with three or
more literals is only renamed. -/
def padCl (c : Clause) : Clause := c.map shiftLit ++ List.replicate (3 - c.length) zPos

/-- Pad a formula: the clause `¬z ∨ ¬z ∨ ¬z` followed by the padded clauses. -/
def pad3 (f : Cnf) : Cnf := [zNeg, zNeg, zNeg] :: f.map padCl

theorem padCl_length (c : Clause) : (padCl c).length = c.length + (3 - c.length) := by
  simp [padCl]

/-- Every clause of the padded formula has exactly three literals if and only
if every clause of the formula has at most three. -/
theorem pad3_width (f : Cnf) : (∀ c ∈ pad3 f, c.length = 3) ↔ ∀ c ∈ f, c.length ≤ 3 := by
  constructor
  · intro h c hc
    have h1 := h (padCl c) (List.mem_cons_of_mem _ (List.mem_map_of_mem hc))
    rw [padCl_length] at h1
    omega
  · intro h c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      have h1 := h d hd
      rw [padCl_length]
      omega

/-- Under an assignment that makes `z` false, a padded clause has the value
of the original clause under the shifted assignment. -/
theorem clauseEval_padCl (σ : ℕ → Bool) (hσ : σ 0 = false) (c : Clause) :
    clauseEval σ (padCl c) = clauseEval (fun v => σ (v + 1)) c := by
  have hz : (List.replicate (3 - c.length) zPos).any (litEval σ) = false := by
    rw [List.any_eq_false]
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    simp [litEval, zPos, hσ]
  unfold clauseEval padCl
  rw [List.any_append, hz, Bool.or_false, List.any_map]
  rfl

/-- An assignment satisfies the padded formula exactly when it makes `z`
false and the shifted assignment satisfies the formula. -/
theorem cnfEval_pad3 (σ : ℕ → Bool) (f : Cnf) :
    cnfEval σ (pad3 f) = true ↔ σ 0 = false ∧ cnfEval (fun v => σ (v + 1)) f = true := by
  have h0 : clauseEval σ [zNeg, zNeg, zNeg] = !σ 0 := by
    cases h : σ 0 <;> simp [clauseEval, litEval, zNeg, h]
  have h1 : cnfEval σ (pad3 f) = (!σ 0 && (f.map padCl).all (clauseEval σ)) := by
    show (clauseEval σ [zNeg, zNeg, zNeg] && (f.map padCl).all (clauseEval σ)) = _
    rw [h0]
  rw [h1]
  cases h : σ 0 with
  | true => simp
  | false =>
    have h2 : (f.map padCl).all (clauseEval σ) = cnfEval (fun v => σ (v + 1)) f := by
      unfold cnfEval
      rw [List.all_map]
      exact congrArg (fun p => f.all p) (funext fun c => clauseEval_padCl σ h c)
    rw [h2]
    simp

/-- Padding preserves satisfiability (no hypothesis on the widths). -/
theorem sat_pad3 (f : Cnf) : Satisfiable (pad3 f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨fun v => σ (v + 1), ((cnfEval_pad3 σ f).mp hσ).2⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨fun v => Nat.casesOn v false τ, (cnfEval_pad3 _ f).mpr ⟨rfl, hτ⟩⟩

/-- The padding map is correct: the padded formula has exactly three literals
in every clause and is satisfiable if and only if the formula has at most
three literals in every clause and is satisfiable. -/
theorem pad3_spec (f : Cnf) :
    ((∀ c ∈ pad3 f, c.length = 3) ∧ Satisfiable (pad3 f)) ↔
      ((∀ c ∈ f, c.length ≤ 3) ∧ Satisfiable f) := by
  rw [pad3_width, sat_pad3]

/-! ## Part 2. The transducer -/

/-- The phases of the transducer: at a token boundary, expecting a sign,
inside a unary index. -/
inductive Ph
  | tok
  | sign
  | run
  deriving DecidableEq

instance ph_fintype : Fintype Ph :=
  ⟨{.tok, .sign, .run}, fun x => by cases x <;> simp⟩

/-- Count up to three. -/
def cSucc (c : Fin 4) : Fin 4 := ⟨min (c.val + 1) 3, by omega⟩

/-- The transducer after its first step. The state holds the phase and the
number of literals of the current clause, capped at three. A literal is
copied with one more mark in its index; when a clause closes with `m < 3`
literals, `3 - m` copies of the literal `z` are written before the
terminator. -/
def coreδ (s : Ph × Fin 4) (a : Bool) : (Ph × Fin 4) × List Bool :=
  match s.1, a with
  | .tok, false => ((.tok, 0), encClause (List.replicate (3 - s.2.val) zPos))
  | .tok, true => ((.sign, s.2), [true])
  | .sign, b => ((.run, s.2), [b, true])
  | .run, true => ((.run, s.2), [true])
  | .run, false => ((.tok, cSucc s.2), [false])

/-- The transducer. The state `none` is the start state: the code of the
clause `¬z ∨ ¬z ∨ ¬z` is written with the first step. -/
def redδ : Option (Ph × Fin 4) → Bool → Option (Ph × Fin 4) × List Bool
  | none, a => (some (coreδ (.tok, 0) a).1, encClause [zNeg, zNeg, zNeg] ++ (coreδ (.tok, 0) a).2)
  | some s, a => (some (coreδ s a).1, (coreδ s a).2)

/-- The final output: on the empty input the clause `¬z ∨ ¬z ∨ ¬z` is still
to be written; otherwise nothing. -/
def redFin : Option (Ph × Fin 4) → List Bool
  | none => encClause [zNeg, zNeg, zNeg]
  | some _ => []

/-- The reduction from `ThreeSat` to `ExactThreeSat`. -/
def e3Red (w : List Bool) : List Bool := Universal.trRun redδ redFin none w

theorem red_some (w : List Bool) : ∀ s : Ph × Fin 4,
    Universal.trRun redδ redFin (some s) w = Universal.trRun coreδ (fun _ => []) s w := by
  induction w with
  | nil =>
    intro s
    rfl
  | cons a w ih =>
    intro s
    show (coreδ s a).2 ++ Universal.trRun redδ redFin (some (coreδ s a).1) w = _
    rw [ih]
    rfl

/-- The output is the code of `¬z ∨ ¬z ∨ ¬z` followed by the output of the
transducer without the start state. -/
theorem e3Red_eq (w : List Bool) :
    e3Red w = encClause [zNeg, zNeg, zNeg] ++
      Universal.trRun coreδ (fun _ => []) (Ph.tok, 0) w := by
  cases w with
  | nil => exact (List.append_nil _).symm
  | cons a w =>
    show (encClause [zNeg, zNeg, zNeg] ++ (coreδ (.tok, 0) a).2) ++
      Universal.trRun redδ redFin (some (coreδ (.tok, 0) a).1) w = _
    rw [red_some, List.append_assoc]
    rfl

/-! ### The specification for every bitstring -/

/-- The phase of a tokeniser mode. -/
def phOf : Mode → Ph
  | .tok => .tok
  | .sign => .sign
  | .run _ _ => .run

/-- The mode of the tokeniser on the output while the tokeniser on the input
is in mode `m`: an index under construction has one more mark. -/
def outMode : Mode → Mode
  | .tok => .tok
  | .sign => .sign
  | .run s k => .run s (k + 1)

theorem red_run (w : List Bool) : ∀ (m : Mode) (cur : Clause) (c : Fin 4),
    c.val = min cur.length 3 →
    grp (cur.map shiftLit)
        (toks (outMode m) (Universal.trRun coreδ (fun _ => []) (phOf m, c) w)) =
      (grp cur (toks m w)).map padCl := by
  induction w with
  | nil =>
    intro m cur c _
    cases m <;> rfl
  | cons a w ih =>
    intro m cur c hc
    cases m with
    | tok =>
      cases a with
      | false =>
        show grp (cur.map shiftLit) (toks .tok (encClause (List.replicate (3 - c.val) zPos) ++
          Universal.trRun coreδ (fun _ => []) (phOf .tok, 0) w)) =
          (cur :: grp [] (toks .tok w)).map padCl
        have h := ih .tok [] 0 (by simp)
        have e : 3 - c.val = 3 - cur.length := by omega
        rw [toks_encClause, grp_lits, e]
        show _ :: grp (([] : Clause).map shiftLit) (toks (outMode .tok)
          (Universal.trRun coreδ (fun _ => []) (phOf .tok, 0) w)) = _
        rw [h]
        rfl
      | true =>
        show grp (cur.map shiftLit) (toks (outMode .sign)
          (Universal.trRun coreδ (fun _ => []) (phOf .sign, c) w)) =
          (grp cur (toks .sign w)).map padCl
        exact ih .sign cur c hc
    | sign =>
      have h := ih (.run a 0) cur c hc
      cases a <;> exact h
    | run s k =>
      cases a with
      | true =>
        show grp (cur.map shiftLit) (toks (outMode (.run s (k + 1)))
          (Universal.trRun coreδ (fun _ => []) (phOf (.run s (k + 1)), c) w)) =
          (grp cur (toks (.run s (k + 1)) w)).map padCl
        exact ih (.run s (k + 1)) cur c hc
      | false =>
        show grp (cur.map shiftLit ++ [shiftLit (s, k)]) (toks (outMode .tok)
          (Universal.trRun coreδ (fun _ => []) (phOf .tok, cSucc c) w)) =
          (grp (cur ++ [(s, k)]) (toks .tok w)).map padCl
        have h := ih .tok (cur ++ [(s, k)]) (cSucc c) (by simp [cSucc, hc]; omega)
        rw [List.map_append] at h
        exact h

/-- The specification of the reduction, for every bitstring: the output
decodes to the padded formula of the input. -/
theorem e3Red_spec (w : List Bool) : decodeCnf (e3Red w) = pad3 (decodeCnf w) := by
  have h := red_run w .tok [] 0 (by simp)
  rw [e3Red_eq]
  show grp [] (toks .tok (encClause [zNeg, zNeg, zNeg] ++
    Universal.trRun coreδ (fun _ => []) (Ph.tok, 0) w)) = _
  rw [toks_encClause, grp_lits]
  show _ :: grp (([] : Clause).map shiftLit) (toks (outMode .tok)
    (Universal.trRun coreδ (fun _ => []) (phOf .tok, 0) w)) = _
  rw [h]
  rfl

/-! ### The transducer on canonical codes -/

theorem red_run_ones (c : Fin 4) (k : ℕ) (w : List Bool) :
    Universal.trRun coreδ (fun _ => []) (Ph.run, c) (List.replicate k true ++ false :: w) =
      List.replicate k true ++
        false :: Universal.trRun coreδ (fun _ => []) (Ph.tok, cSucc c) w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show true ::
      Universal.trRun coreδ (fun _ => []) (Ph.run, c) (List.replicate k true ++ false :: w) = _
    rw [ih]
    rfl

theorem red_run_lit (c : Fin 4) (l : Lit) (w : List Bool) :
    Universal.trRun coreδ (fun _ => []) (Ph.tok, c) (encLit l ++ w) =
      encLit (shiftLit l) ++ Universal.trRun coreδ (fun _ => []) (Ph.tok, cSucc c) w := by
  obtain ⟨s, v⟩ := l
  have e : encLit (s, v) ++ w = true :: s :: (List.replicate v true ++ false :: w) := by
    simp [encLit]
  have e2 : Universal.trRun coreδ (fun _ => []) (Ph.tok, c)
      (true :: s :: (List.replicate v true ++ false :: w)) =
      true :: s :: true ::
        Universal.trRun coreδ (fun _ => []) (Ph.run, c)
          (List.replicate v true ++ false :: w) := by
    cases s <;> rfl
  rw [e, e2, red_run_ones]
  simp [encLit, shiftLit, List.replicate_succ]

theorem red_run_clause (c : Clause) : ∀ (n : ℕ) (cs : Fin 4), cs.val = min n 3 →
    ∀ w : List Bool,
    Universal.trRun coreδ (fun _ => []) (Ph.tok, cs) (encClause c ++ w) =
      (c.map shiftLit).flatMap encLit ++
        (encClause (List.replicate (3 - (n + c.length)) zPos) ++
          Universal.trRun coreδ (fun _ => []) (Ph.tok, 0) w) := by
  induction c with
  | nil =>
    intro n cs hc w
    have e : 3 - (n + ([] : Clause).length) = 3 - cs.val := by
      simp only [List.length_nil]
      omega
    rw [e]
    rfl
  | cons l c ih =>
    intro n cs hc w
    have e : encClause (l :: c) ++ w = encLit l ++ (encClause c ++ w) := by
      simp [encClause]
    have e3 : n + (l :: c).length = n + 1 + c.length := by
      simp only [List.length_cons]
      omega
    rw [e, red_run_lit, ih (n + 1) (cSucc cs) (by simp [cSucc, hc]; omega), e3]
    simp

theorem red_run_cnf (f : Cnf) :
    Universal.trRun coreδ (fun _ => []) (Ph.tok, 0) (encodeCnf f) =
      encodeCnf (f.map padCl) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    have e : encodeCnf (c :: f) = encClause c ++ encodeCnf f := by
      simp [encodeCnf]
    rw [e, red_run_clause c 0 0 (by simp), ih]
    simp [encodeCnf, encClause, padCl]

/-- On the code of a formula the reduction writes exactly the code of the
padded formula. -/
theorem e3Red_encodeCnf (f : Cnf) : e3Red (encodeCnf f) = encodeCnf (pad3 f) := by
  rw [e3Red_eq, red_run_cnf]
  rfl

/-! ### Computability and correctness of the reduction -/

/-- The reduction is computable in polynomial (linear) time. -/
theorem e3Red_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits e3Red) :=
  ⟨Universal.transducerComputable (id : List Bool → List Bool) redδ redFin none⟩

/-- The transducer reduces `ThreeSat` to `ExactThreeSat`. -/
theorem e3Red_mem (w : List Bool) : w ∈ ThreeSat ↔ e3Red w ∈ ExactThreeSat := by
  show ((∀ c ∈ decodeCnf w, c.length ≤ 3) ∧ Satisfiable (decodeCnf w)) ↔
    ((∀ c ∈ decodeCnf (e3Red w), c.length = 3) ∧ Satisfiable (decodeCnf (e3Red w)))
  rw [e3Red_spec, pad3_spec]

/-! ## Part 3. The width test is a finite automaton -/

/-- One step of the automaton for "every clause has exactly three literals".
The state holds the number of literals of the current clause (capped at
four), the tokeniser mode (as in `CnfS.wMode`), and whether all completed
clauses had exactly three literals. -/
def xStep (s : Fin 5 × Option Bool × Bool) (a : Bool) : Fin 5 × Option Bool × Bool :=
  match s.2.1, a with
  | none, false => (0, none, s.2.2 && decide (s.1.val = 3))
  | none, true => (s.1, some false, s.2.2)
  | some false, _ => (s.1, some true, s.2.2)
  | some true, true => (s.1, some true, s.2.2)
  | some true, false => (wSucc s.1, none, s.2.2)

theorem x_fold (w : List Bool) : ∀ (m : Mode) (cur : Clause) (c : Fin 5) (ok : Bool),
    c.val = min cur.length 4 →
    (w.foldl xStep (c, wMode m, ok)).2.2 =
      (ok && (grp cur (toks m w)).all fun cl => decide (cl.length = 3)) := by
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
        show (w.foldl xStep (0, wMode .tok, ok && decide (c.val = 3))).2.2 = _
        have e : decide (c.val = 3) = decide (cur.length = 3) := by
          rw [hc]
          apply decide_eq_decide.mpr
          omega
        rw [ih .tok [] 0 _ (by simp), e]
        simp [toks, grp, Bool.and_assoc]
      | true =>
        show (w.foldl xStep (c, wMode .sign, ok)).2.2 = _
        rw [ih .sign cur c ok hc]
        rfl
    | sign =>
      show (w.foldl xStep (c, wMode (.run a 0), ok)).2.2 = _
      rw [ih (.run a 0) cur c ok hc]
      cases a <;> rfl
    | run s k =>
      cases a with
      | true =>
        show (w.foldl xStep (c, wMode (.run s (k + 1)), ok)).2.2 = _
        rw [ih (.run s (k + 1)) cur c ok hc]
        rfl
      | false =>
        show (w.foldl xStep (wSucc c, wMode .tok, ok)).2.2 = _
        rw [ih .tok (cur ++ [(s, k)]) (wSucc c) ok (by simp [wSucc, hc]; omega)]
        rfl

theorem x_trRun (w : List Bool) (s : Fin 5 × Option Bool × Bool) :
    Universal.trRun (fun s a => (xStep s a, ([] : List Bool))) (fun s => [s.2.2]) s w =
      [(w.foldl xStep s).2.2] := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (xStep s a)

theorem x_decide (w : List Bool) :
    w ∈ ExactWidth3 ↔ (w.foldl xStep (0, none, true)).2.2 = true := by
  have h := x_fold w .tok [] 0 true (by simp)
  have h' : (w.foldl xStep (0, none, true)).2.2 =
      (grp [] (toks .tok w)).all fun cl => decide (cl.length = 3) := by
    simpa [wMode] using h
  rw [h']
  show (∀ c ∈ grp [] (toks .tok w), c.length = 3) ↔ _
  simp

theorem x_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool
      (fun w : List Bool => (w.foldl xStep (0, none, true)).2.2)) := by
  have h := Universal.transducerComputable (id : List Bool → List Bool)
    (fun (s : Fin 5 × Option Bool × Bool) a => (xStep s a, ([] : List Bool)))
    (fun s => [s.2.2]) (0, none, true)
  have e : (fun w : List Bool => Universal.trRun
      (fun (s : Fin 5 × Option Bool × Bool) a => (xStep s a, ([] : List Bool)))
      (fun s => [s.2.2]) (0, none, true) (id w)) =
      fun w => encodeBool ((w.foldl xStep (0, none, true)).2.2) := by
    funext w
    exact x_trRun w _
  rw [e] at h
  exact ⟨{ tm := h.tm
           inputAlphabet := h.inputAlphabet
           outputAlphabet := h.outputAlphabet
           time := h.time
           outputsFun := h.outputsFun }⟩

/-! ## Part 4. Soundness of the code format and sanity checks -/

/-- The code of a formula is in `ExactThreeSat` exactly when every clause has
exactly three literals and the formula is satisfiable. -/
theorem encodeCnf_mem_exactThreeSat (f : Cnf) :
    encodeCnf f ∈ ExactThreeSat ↔ (∀ c ∈ f, c.length = 3) ∧ Satisfiable f := by
  show (∀ c ∈ decodeCnf (encodeCnf f), c.length = 3) ∧ Satisfiable (decodeCnf (encodeCnf f)) ↔ _
  rw [decodeCnf_encodeCnf]

/-- The empty string codes the empty formula, which is a member. -/
theorem nil_mem_exactThreeSat : ([] : List Bool) ∈ ExactThreeSat :=
  ⟨fun c hc => by simp [decodeCnf, toks, grp] at hc, fun _ => false, rfl⟩

/-- A satisfiable formula with one clause of three literals. -/
theorem triple_mem_exactThreeSat :
    encodeCnf [[(true, 0), (false, 1), (true, 2)]] ∈ ExactThreeSat := by
  rw [encodeCnf_mem_exactThreeSat]
  refine ⟨fun c hc => ?_, fun _ => true, rfl⟩
  rw [List.mem_singleton.mp hc]
  rfl

/-- Repeated literals are allowed: the clause `x₀ ∨ x₀ ∨ x₀` has exactly
three literals, and with `¬x₀ ∨ ¬x₀ ∨ ¬x₀` it is an unsatisfiable formula of
exact width three. -/
theorem repeated_mem_exactThreeSat :
    encodeCnf [[(true, 0), (true, 0), (true, 0)]] ∈ ExactThreeSat ∧
      encodeCnf [[(true, 0), (true, 0), (true, 0)], [(false, 0), (false, 0), (false, 0)]] ∉
        ExactThreeSat := by
  rw [encodeCnf_mem_exactThreeSat, encodeCnf_mem_exactThreeSat]
  refine ⟨⟨fun c hc => ?_, fun _ => true, rfl⟩, ?_⟩
  · rw [List.mem_singleton.mp hc]
    rfl
  · rintro ⟨-, σ, hσ⟩
    revert hσ
    unfold cnfEval clauseEval litEval
    cases σ 0 <;> simp

/-- A satisfiable clause of two literals: its code is in `ThreeSat` but not
in `ExactThreeSat`. -/
theorem short_notMem_exactThreeSat :
    encodeCnf [[(true, 0), (true, 1)]] ∈ ThreeSat ∧
      encodeCnf [[(true, 0), (true, 1)]] ∉ ExactThreeSat := by
  rw [encodeCnf_mem_threeSat, encodeCnf_mem_exactThreeSat]
  refine ⟨⟨fun c hc => ?_, fun _ => true, rfl⟩, fun h => ?_⟩
  · rw [List.mem_singleton.mp hc]
    decide
  · have := h.1 _ (List.mem_singleton_self _)
    simp at this

/-- A satisfiable clause of four literals: its code is not a member. -/
theorem wide_notMem_exactThreeSat :
    encodeCnf [[(true, 0), (true, 1), (true, 2), (true, 3)]] ∉ ExactThreeSat := by
  rw [encodeCnf_mem_exactThreeSat]
  intro h
  have := h.1 _ (List.mem_singleton_self _)
  simp at this

/-- An ill-formed string: a clause of one literal that is never closed is
ignored by the decoder, so the string is a member. -/
theorem unterminated_mem_exactThreeSat :
    decodeCnf (encLit (true, 0)) = [] ∧ encLit (true, 0) ∈ ExactThreeSat :=
  ⟨rfl, fun c hc => by simp [decodeCnf, encLit, toks, grp] at hc, fun _ => false, rfl⟩

/-- The reduction on the empty input, on the empty clause, on a clause of
two literals, and on a clause that is never closed (it stays unclosed). -/
theorem e3Red_examples :
    e3Red [] = encodeCnf [[(false, 0), (false, 0), (false, 0)]] ∧
      e3Red (encodeCnf [[]]) =
        encodeCnf [[(false, 0), (false, 0), (false, 0)], [(true, 0), (true, 0), (true, 0)]] ∧
      e3Red (encodeCnf [[(true, 4), (false, 0)]]) =
        encodeCnf [[(false, 0), (false, 0), (false, 0)], [(true, 5), (false, 1), (true, 0)]] ∧
      e3Red (encLit (true, 2)) =
        encodeCnf [[(false, 0), (false, 0), (false, 0)]] ++ encLit (true, 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The output on a clause that is never closed is not the code of any
formula: the reduction's output need not be a canonical code. -/
theorem e3Red_not_canonical : ¬ ∃ g : Cnf, e3Red (encLit (true, 2)) = encodeCnf g := by
  rintro ⟨g, hg⟩
  have h := congrArg decodeCnf hg
  rw [decodeCnf_encodeCnf] at h
  subst h
  revert hg
  decide

end E3S

/-! ## The theorems -/

/-- A formula with exactly three literals in every clause has at most three:
`ExactThreeSat` is contained in `ThreeSat`. -/
theorem exactThreeSat_subset_threeSat : ExactThreeSat ≤ ThreeSat :=
  fun _ h => ⟨fun c hc => le_of_eq (h.1 c hc), h.2⟩

/-- `ExactThreeSat` is contained in `CnfSat`. -/
theorem exactThreeSat_le_cnfSat : ExactThreeSat ≤ CnfSat := fun _ h => h.2

/-- The inclusion in `ThreeSat` is proper. -/
theorem exactThreeSat_ne_threeSat : ExactThreeSat ≠ ThreeSat := by
  intro h
  apply E3S.short_notMem_exactThreeSat.2
  rw [h]
  exact E3S.short_notMem_exactThreeSat.1

theorem exactThreeSat_ne_zero : ExactThreeSat ≠ (0 : Language Bool) := by
  intro h
  have hm := E3S.nil_mem_exactThreeSat
  rw [h] at hm
  exact Language.notMem_zero _ hm

theorem exactThreeSat_ne_top : ExactThreeSat ≠ (⊤ : Language Bool) := by
  intro h
  apply E3S.short_notMem_exactThreeSat.2
  rw [h]
  trivial

/-- 3-SAT with at most three literals per clause reduces to 3-SAT with
exactly three literals per clause (repeated literals allowed), by the
transducer `E3S.e3Red`. -/
theorem threeSat_reducible_exactThreeSat : PolyTimeReducible ThreeSat ExactThreeSat :=
  ⟨E3S.e3Red, E3S.e3Red_computable, E3S.e3Red_mem⟩

/-- "Every clause of the decoded formula has exactly three literals" is
decided by a finite automaton. -/
theorem inP_exactWidth3 : InP ExactWidth3 :=
  ⟨_, E3S.x_decide, E3S.x_computable⟩

/-- `ExactThreeSat` is the width condition together with satisfiability. -/
theorem exactThreeSat_eq : ExactThreeSat = ExactWidth3 ⊓ CnfSat := rfl

theorem inNP_exactThreeSat : InNP ExactThreeSat :=
  inNP_inf (inP_imp_inNP _ inP_exactWidth3) inNP_cnfSat

theorem npHard_exactThreeSat : NPHard ExactThreeSat :=
  npHard_of_reducible npHard_threeSat threeSat_reducible_exactThreeSat

/-- 3-SAT with exactly three literals in every clause is NP-complete. -/
theorem exactThreeSat_npComplete : NPComplete ExactThreeSat :=
  ⟨inNP_exactThreeSat, npHard_exactThreeSat⟩

theorem pEqNP_iff_inP_exactThreeSat : PEqNP ↔ InP ExactThreeSat :=
  pEqNP_iff_npComplete_inP exactThreeSat_npComplete

#print axioms exactThreeSat_npComplete
#print axioms pEqNP_iff_inP_exactThreeSat
#print axioms threeSat_reducible_exactThreeSat
#print axioms inNP_exactThreeSat
#print axioms npHard_exactThreeSat
#print axioms inP_exactWidth3
#print axioms exactThreeSat_eq
#print axioms exactThreeSat_subset_threeSat

#print axioms E3S.padCl_length
#print axioms E3S.pad3_width
#print axioms E3S.clauseEval_padCl
#print axioms E3S.cnfEval_pad3
#print axioms E3S.sat_pad3
#print axioms E3S.pad3_spec
#print axioms E3S.red_some
#print axioms E3S.e3Red_eq
#print axioms E3S.red_run
#print axioms E3S.e3Red_spec
#print axioms E3S.red_run_ones
#print axioms E3S.red_run_lit
#print axioms E3S.red_run_clause
#print axioms E3S.red_run_cnf
#print axioms E3S.e3Red_encodeCnf
#print axioms E3S.e3Red_computable
#print axioms E3S.e3Red_mem
#print axioms E3S.x_fold
#print axioms E3S.x_trRun
#print axioms E3S.x_decide
#print axioms E3S.x_computable
#print axioms E3S.encodeCnf_mem_exactThreeSat
#print axioms E3S.nil_mem_exactThreeSat
#print axioms E3S.triple_mem_exactThreeSat
#print axioms E3S.repeated_mem_exactThreeSat
#print axioms E3S.short_notMem_exactThreeSat
#print axioms E3S.wide_notMem_exactThreeSat
#print axioms E3S.unterminated_mem_exactThreeSat
#print axioms E3S.e3Red_examples
#print axioms E3S.e3Red_not_canonical
#print axioms exactThreeSat_le_cnfSat
#print axioms exactThreeSat_ne_threeSat
#print axioms exactThreeSat_ne_zero
#print axioms exactThreeSat_ne_top

end PvsNpCertificates
