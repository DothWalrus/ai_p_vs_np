module

public import PvsNpCertificates.IndependentSet
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
NP-completeness of graph 3-COLOURABILITY, for the classes of `Statement.lean`:

    theorem inNP_threeColorable : InNP ThreeColorable
    theorem threeSat_reducible_threeColorable : PolyTimeReducible ThreeSat ThreeColorable
    theorem npHard_threeColorable : NPHard ThreeColorable
    theorem threeColorable_npComplete : NPComplete ThreeColorable
    theorem pEqNP_iff_inP_threeColorable : PEqNP ↔ InP ThreeColorable

All five are proved unconditionally in this file, on top of
`threeSat_npComplete` (`CnfSat.lean`). Every stage is complete: (i) the
semantics, the soundness of the code format, the bridge to Mathlib and sanity
checks; (ii) the graph-theoretic correctness of the reduction; (iii) the
reduction as a polynomial-time machine; (iv) membership in NP; (v) the
assembly. Nothing is conditional. This is classical material (Karp 1972 for
the problem, Garey, Johnson and Stockmeyer 1976 for the gadgets, in the
textbook form with a palette triangle and OR-gadgets). Nothing here bears on
whether P = NP.

## The language

Semantic objects (`namespace TCol`). A graph is a number `n` of vertices,
named `0, …, n - 1`, and a list `E : List (ℕ × ℕ)` of edges.

    def IsColoring (n : ℕ) (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) : Prop :=
      ∀ e ∈ E, e.1 < n → e.2 < n → col e.1 ≠ col e.2
    def Colorable3 (n : ℕ) (E : List (ℕ × ℕ)) : Prop := ∃ col : ℕ → Fin 3, IsColoring n E col

Code format: that of `IndependentSet.lean`, with the same total decoder
`ISet.decodeIS`. All numbers are in unary; an edge `(u, v)` is coded as
`true`, `true ^ u`, `false`, `true ^ v`, `false`; an instance is coded as the
codes of its edges, `false`, `true ^ n`, `false`, `true ^ k` (`ISet.encodeIS`).
The third component `k` has no meaning for colourings and is ignored.

    def ThreeColorable : Language Bool :=
      {w | TCol.Colorable3 (ISet.decodeIS w).2.1 (ISet.decodeIS w).1}

Soundness: for every `E`, `n`, `k`,
`encodeIS E n k ∈ ThreeColorable ↔ Colorable3 n E` (`TCol.encodeIS_mem`).

Conventions a reader must know.

* A colouring is a function on all of `ℕ`; only its values below `n` matter.
* Repeated edges are allowed and an edge is unordered in effect.
* A loop `(u, u)` with `u < n` makes the graph non-colourable
  (`TCol.not_colorable3_loop`, `TCol.loop_notMem_threeColorable`). For a list
  without loops, `Colorable3 n E` is `SimpleGraph.Colorable 3` for the simple
  graph on `Fin n` whose edges are the listed pairs
  (`TCol.colorable3_iff_simpleGraph`).
* An edge with an endpoint `≥ n` is permitted in a code and imposes no
  condition (`TCol.colorable3_filter`, `TCol.outOfRange_mem_threeColorable`).
  The reduction below uses this, and so does the verifier.
* Membership of an ill-formed string is membership of the instance that the
  total decoder returns. If the string ends inside the edge list, the
  unfinished edge is dropped and `n = 0`, so the string is in the language;
  in particular the empty string is (`TCol.nil_mem_threeColorable`). A string
  that ends inside the run for `n` has the number of `true`s read so far as
  `n`. Whatever follows the `false` after the run for `n` is ignored.
* Because numbers are unary, a code can be longer than a binary code of the
  same graph by a factor of order `n / log n`. The binary variant is not
  formalized.

## Outline of the proof

1. The graph of a formula (Parts 1 and 2, no machines). For a formula `f` and
   a bound `L` on its variable indices: vertices `0`, `1`, `2` are the
   palette `T`, `F`, `B`, pairwise joined; vertex `3` is a second copy of
   `F`, joined to `0` and `2` (`TCol.palE`). Variable `x < L` has the
   vertices `4 + 2 x` (literal `x`) and `4 + 2 x + 1` (literal `¬ x`), joined
   to each other and to `2` (`TCol.varE`, `TCol.pairE`); `TCol.litV` is the
   vertex of a literal. Fresh vertices are numbered from `4 + 2 L`. In a
   clause whose first fresh vertex is `b`, each of the first three literals
   gets an OR-gadget on three fresh vertices `p`, `p + 1`, `p + 2` with edges
   `(p, a)`, `(p, p + 1)`, `(p + 2, p)`, `(p + 2, p + 1)`, `(p + 1, litV l)`
   (`TCol.gadE`), where the accumulator `a` is vertex `3` for the first
   literal and the output `p + 2` of the previous gadget afterwards
   (`TCol.accV`). A clause with at most three literals is closed by joining
   its last accumulator to `1` and `2`; a clause with more than three
   literals is closed by the edge `(3, 1)`, which no colouring satisfies
   (`TCol.closeE`). An empty clause therefore also yields `(3, 1)`. A clause
   with one or two literals simply has a shorter chain.
   `TCol.graph_correct`: this graph is 3-colourable exactly when every clause
   has at most three literals and `f` is satisfiable. Edges whose first
   endpoint is not a vertex may be added freely. The edge lists produced by
   `TCol.tcRed` contain no loop; this is not formalized, and was confirmed
   only by testing in the independent audit (the lists of
   `TCol.graph_correct` can contain a loop when a variable index is not
   below `L`).
2. The reduction (Part 3), with the architecture of `ISet.isRed`. The code
   `w` is padded with `|w|` marks (`Universal.padPoly`). A finite-state
   transducer emits, per mark, the instructions for one variable gadget, and
   then reads the formula code as `CnfS.toks` does, emitting instructions for
   the gadget of each literal and the closing edges of each clause; at the
   end it emits the palette edges and the number of vertices. The counter
   machine of `CnfSat.lean` (`CnfS.absF`, `CnfS.absComputable`) writes the
   unary vertex numbers. `TCol.tcRed_spec` identifies the output with the
   code of the graph of `decodeCnf w` with `L = |w|` (one variable gadget for
   every index below `|w|`, used or not), plus edges whose first endpoint is
   `≥ n`, coming from the literals of an unclosed final clause, which
   `decodeCnf` drops. No new machine is written.
3. Membership in NP (Part 4). No new machine is written either. A certificate
   `c` is a bitstring; the bit at position `j + 3 v` says that vertex `v` may
   take colour `j`. The verifier `TCol.np_V` is the conjunction
   (`bothComputableInPolyTime`) of four tests, each the value on `c` of the
   circuit that `CnfS.ccRed` builds for a formula (`CnfS.cc_eval`,
   `CSat.evalComputable`): for each colour `j`, the formula with one clause
   `¬ x_(j + 3 u) ∨ ¬ x_(j + 3 v)` per edge `(u, v)`, written by a
   transducer; and the formula with one clause
   `x_(3 v) ∨ x_(3 v + 1) ∨ x_(3 v + 2)` per vertex `v < n`, written by a
   transducer and the counter machine. `TCol.np_V_iff` is the specification.
   Edges with an endpoint `≥ n` are harmless because the certificate of a
   colouring has no bit set at such positions. Certificates have length at
   most `3 |x|`.
4. Assembly (Part 5): soundness of the code, the bridge to Mathlib's simple
   graphs, sanity checks (a triangle is in the language, `K₄` and a loop are
   not) and the theorems.

Design alternatives that were rejected: advancing the vertex counter inside
a clause (the gadgets of an unclosed final clause would then be in range and
the graph theorem would need an open chain); a loop as the unsatisfiable
gadget (the output would not be loop-free); one `K₄` per wide clause (more
edges than the single edge `(3, 1)`); membership in NP by a reduction to
`CnfSat` (each endpoint of an edge is needed once per colour, which a single
transducer pass cannot write; the verifier runs three passes in parallel
instead); a two-bit colour code in the certificate (the clauses would need
an endpoint twice).
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. Colourings, the language and the graph of a formula -/

section

open Turing Computability

namespace TCol

/-! ### Semantics -/

/-- `col` is a proper colouring, with three colours, of the graph with
vertices `0, …, n - 1` and edge list `E`: the endpoints of every edge whose
endpoints are both vertices get different colours. -/
def IsColoring (n : ℕ) (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) : Prop :=
  ∀ e ∈ E, e.1 < n → e.2 < n → col e.1 ≠ col e.2

/-- The graph `(n, E)` has a proper colouring with three colours. -/
def Colorable3 (n : ℕ) (E : List (ℕ × ℕ)) : Prop := ∃ col : ℕ → Fin 3, IsColoring n E col

end TCol

/-- Three-colourability: the bitstrings whose decoded graph `(E, n)` has a
proper colouring with three colours. The code and the total decoder are those
of `IndependentSet`; the third component of the decoded instance is ignored. -/
def ThreeColorable : Language Bool :=
  {w | TCol.Colorable3 (ISet.decodeIS w).2.1 (ISet.decodeIS w).1}

namespace TCol

open CnfS ISet

/-! ### The graph of a formula

Vertices `0`, `1`, `2` are the palette (`T`, `F`, `B`), vertex `3` is a
second copy of `F`. Variable `x` has the vertices `4 + 2 x` (the literal `x`)
and `4 + 2 x + 1` (the literal `¬ x`). -/

/-- The vertex of a literal. -/
def litV (l : Lit) : ℕ := 4 + (2 * l.2 + (if l.1 then 0 else 1))

/-- The accumulator vertex before the literal in position `i` of a clause
whose first fresh vertex is `b`: vertex `3` at the start, afterwards the
output vertex of the previous gadget. -/
def accV (b : ℕ) : ℕ → ℕ
  | 0 => 3
  | i + 1 => b + 3 * i + 2

/-- The first four edges of an OR-gadget with fresh vertices `p`, `p + 1`,
`p + 2` (the output) and first input `a`. -/
def gad4 (p a : ℕ) : List (ℕ × ℕ) := [(p, a), (p, p + 1), (p + 2, p), (p + 2, p + 1)]

/-- The edges of an OR-gadget with inputs `a` and `lv`. -/
def gadE (p a lv : ℕ) : List (ℕ × ℕ) := gad4 p a ++ [(p + 1, lv)]

/-- The edges contributed by the literal `l` in position `i` of a clause
whose first fresh vertex is `b`. Only the first three literals of a clause
get a gadget. -/
def litE (b i : ℕ) (l : Lit) : List (ℕ × ℕ) :=
  if i < 3 then gadE (b + 3 * i) (accV b i) (litV l) else []

/-- The gadget edges of the literals of a clause from position `i` on. -/
def clE (b : ℕ) : ℕ → Clause → List (ℕ × ℕ)
  | _, [] => []
  | i, l :: c => litE b i l ++ clE b (i + 1) c

/-- The closing edges of a clause with `m` literals: the last accumulator is
joined to `F` and `B`; a clause with more than three literals gets the edge
between the two copies of `F`. -/
def closeE (b m : ℕ) : List (ℕ × ℕ) :=
  if m ≤ 3 then [(accV b m, 1), (accV b m, 2)] else [(3, 1)]

/-- The clause edges of a formula whose first fresh vertex is `b`. -/
def cnfE (b : ℕ) : Cnf → List (ℕ × ℕ)
  | [] => []
  | c :: f => clE b 0 c ++ (closeE b c.length ++ cnfE (b + 3 * min c.length 3) f)

/-- The number of fresh vertices of a formula. -/
def cnfV : Cnf → ℕ
  | [] => 0
  | c :: f => 3 * min c.length 3 + cnfV f

/-- The edges of the gadget of the variable `v`. -/
def varE (v : ℕ) : List (ℕ × ℕ) := [(2 * v + 4, 2 * v + 5), (2 * v + 4, 2), (2 * v + 5, 2)]

/-- The edges of the variable gadgets for the variables below `L`. -/
def pairE (L : ℕ) : List (ℕ × ℕ) := (List.range L).flatMap varE

/-- The palette edges. -/
def palE : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2), (3, 0), (3, 2)]

/-! ### The transducer from formula codes to graph codes -/

/-- A symbolic vertex: an offset, relative to the counter or absolute. -/
abbrev SV : Type := Bool × ℕ

/-- Instructions writing a symbolic vertex in unary. -/
def svI : SV → List AbsI
  | (true, m) => .emitC :: List.replicate m (.lit true)
  | (false, m) => List.replicate m (.lit true)

/-- The value of a symbolic vertex when the counter is `c`. -/
def svV (c : ℕ) : SV → ℕ
  | (true, m) => c + m
  | (false, m) => m

/-- Instructions writing the code of a symbolic edge. -/
def seI (e : SV × SV) : List AbsI :=
  .lit true :: (svI e.1 ++ .lit false :: (svI e.2 ++ [.lit false]))

/-- Instructions writing the codes of a list of symbolic edges. -/
def sesI (es : List (SV × SV)) : List AbsI := es.flatMap seI

/-- States: the tokeniser mode (`none` = token, `some false` = sign,
`some true` = inside a unary index) and the number of literals of the current
clause read so far, capped at `4`. -/
abbrev TcSt : Type := Option Bool × Fin 5

/-- Instructions for one variable gadget. -/
def tcPad : List AbsI :=
  sesI [((true, 4), (true, 5)), ((true, 4), (false, 2)), ((true, 5), (false, 2))] ++
    [.tick, .tick]

/-- The symbolic accumulator vertex. -/
def accS : ℕ → SV
  | 0 => (false, 3)
  | i + 1 => (true, 4 + 3 * i + 2)

/-- Instructions at the start of the literal in position `i`: four gadget
edges and the beginning of the fifth. -/
def tcLitStart (i : ℕ) : List AbsI :=
  if i < 3 then
    sesI [((true, 4 + 3 * i), accS i), ((true, 4 + 3 * i), (true, 4 + 3 * i + 1)),
      ((true, 4 + 3 * i + 2), (true, 4 + 3 * i)),
      ((true, 4 + 3 * i + 2), (true, 4 + 3 * i + 1))] ++
    (.lit true :: (svI (true, 4 + 3 * i + 1) ++ .lit false :: List.replicate 4 (.lit true)))
  else []

/-- Instructions at the end of a clause with `i` literals (capped at `4`). -/
def tcClose (i : ℕ) : List AbsI :=
  sesI (if i ≤ 3 then [(accS i, (false, 1)), (accS i, (false, 2))]
    else [((false, 3), (false, 1))]) ++ List.replicate (3 * min i 3) .tick

/-- The transition function. -/
def tcδ : TcSt → Option Bool → TcSt × List AbsI
  | s, none => (s, tcPad)
  | (none, i), some false => ((none, 0), tcClose i.val)
  | (none, i), some true => ((some false, i), tcLitStart i.val)
  | (some false, i), some s =>
    ((some true, i), if i.val < 3 then (if s = true then [] else [.lit true]) else [])
  | (some true, i), some true =>
    ((some true, i), if i.val < 3 then [.lit true, .lit true] else [])
  | (some true, i), some false =>
    ((none, Fin.ofNat 5 (min (i.val + 1) 4)), if i.val < 3 then [.lit false] else [])

/-- The instructions for the palette edges, the number of vertices and the
(empty) third component. -/
def tcEnd : List AbsI :=
  sesI [((false, 0), (false, 1)), ((false, 1), (false, 2)), ((false, 0), (false, 2)),
    ((false, 3), (false, 0)), ((false, 3), (false, 2))] ++
  (.lit false :: (svI (true, 4) ++ [.lit false]))

/-- The end-of-input output. -/
def tcFin : TcSt → List AbsI
  | (none, _) => tcEnd
  | (some _, i) => (if i.val < 3 then [.lit false] else []) ++ tcEnd

/-- The start state. -/
def tcStart : TcSt := (none, 0)

/-- The reduction from formula codes to graph codes. -/
def tcRed (w : List Bool) : List Bool :=
  absF (Universal.trRun tcδ tcFin tcStart (List.replicate w.length none ++ w.map some)) 0 0

end TCol

end

section

open Turing Computability

namespace TCol

open ISet CnfS

/-! ## Part 2. The graph of a formula is three-colourable iff the formula is a satisfiable
3-CNF -/

/-! ### Finite facts about three colours -/

/-- Two colours that both differ from two different colours are equal. -/
theorem gr_third :
    ∀ p q o x : Fin 3, p ≠ q → o ≠ p → o ≠ q → x ≠ p → x ≠ q → o = x := by decide

/-- The colour of the first fresh vertex of an OR-gadget. -/
def gr_P (a l : Fin 3) : Fin 3 := if a = 0 then 1 else if l = 0 then 2 else 0

/-- The colour of the second fresh vertex of an OR-gadget. -/
def gr_Q (a l : Fin 3) : Fin 3 := if a = 0 then 2 else if l = 0 then 1 else 2

/-- The colour of the output vertex of an OR-gadget. -/
def gr_O (a l : Fin 3) : Fin 3 := if a = 0 ∨ l = 0 then 0 else 1

theorem gr_gad_fin : ∀ a l : Fin 3, a ≠ 2 → l ≠ 2 →
    gr_P a l ≠ a ∧ gr_P a l ≠ gr_Q a l ∧ gr_O a l ≠ gr_P a l ∧ gr_O a l ≠ gr_Q a l ∧
      gr_Q a l ≠ l := by decide

theorem gr_O_ne : ∀ a l : Fin 3, gr_O a l ≠ 2 := by decide

theorem gr_O_zero : ∀ a l : Fin 3, gr_O a l = 0 ↔ (a = 0 ∨ l = 0) := by decide

/-! ### Ranges of the vertices -/

theorem gr_litV_lt (L : ℕ) (l : Lit) (h : l.2 < L) : litV l < 4 + 2 * L := by
  unfold litV
  split <;> omega

theorem gr_accV_lt (b i : ℕ) (hb : 4 ≤ b) : accV b i < b + 3 * i := by
  rcases i with _ | i <;> simp only [accV] <;> omega

theorem gr_litE_range (b i : ℕ) (l : Lit) (hb : 4 ≤ b) (hl : litV l < b) :
    ∀ e ∈ litE b i l, e.1 < b + 3 * (i + 1) ∧ e.2 < b + 3 * (i + 1) ∧ i < 3 := by
  intro e he
  have ha := gr_accV_lt b i hb
  unfold litE at he
  split at he
  · simp only [gadE, gad4, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      (refine ⟨?_, ?_, ?_⟩ <;> try dsimp only) <;> omega
  · simp at he

theorem gr_clE_range (b : ℕ) (hb : 4 ≤ b) :
    ∀ (c : Clause) (i : ℕ), (∀ l ∈ c, litV l < b) →
      ∀ e ∈ clE b i c, e.1 < b + 3 * min (i + c.length) 3 ∧
        e.2 < b + 3 * min (i + c.length) 3 := by
  intro c
  induction c with
  | nil => intro i _ e he; simp [clE] at he
  | cons l c ih =>
    intro i hl e he
    simp only [clE, List.mem_append] at he
    simp only [List.length_cons]
    rcases he with he | he
    · obtain ⟨h1, h2, h3⟩ := gr_litE_range b i l hb (hl l (by simp)) e he
      omega
    · obtain ⟨h1, h2⟩ := ih (i + 1) (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')) e he
      omega

theorem gr_closeE_range (b m : ℕ) (hb : 4 ≤ b) :
    ∀ e ∈ closeE b m, e.1 < b + 3 * min m 3 ∧ e.2 < b + 3 * min m 3 := by
  intro e he
  have ha := gr_accV_lt b m hb
  unfold closeE at he
  split at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (dsimp only; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    dsimp only
    omega

theorem gr_cnfE_range :
    ∀ (f : Cnf) (b : ℕ), 4 ≤ b → (∀ c ∈ f, ∀ l ∈ c, litV l < b) →
      ∀ e ∈ cnfE b f, e.1 < b + cnfV f ∧ e.2 < b + cnfV f := by
  intro f
  induction f with
  | nil => intro b _ _ e he; simp [cnfE] at he
  | cons c f ih =>
    intro b hb hl e he
    simp only [cnfE, List.mem_append] at he
    simp only [cnfV]
    rcases he with he | he | he
    · obtain ⟨h1, h2⟩ := gr_clE_range b hb c 0 (hl c (by simp)) e he
      omega
    · obtain ⟨h1, h2⟩ := gr_closeE_range b c.length hb e he
      omega
    · obtain ⟨h1, h2⟩ := ih (b + 3 * min c.length 3) (by omega)
        (fun c' hc' l hl' => by
          have := hl c' (List.mem_cons_of_mem _ hc') l hl'
          omega) e he
      omega

/-! ### From a colouring to a satisfying assignment -/

/-- If the accumulator and all literals of a clause have the colour `x`, then
so has the last accumulator. -/
theorem gr_cl_false (col : ℕ → Fin 3) (b : ℕ) (x : Fin 3) :
    ∀ (c : Clause) (i : ℕ), i + c.length ≤ 3 → (∀ e ∈ clE b i c, col e.1 ≠ col e.2) →
      col (accV b i) = x → (∀ l ∈ c, col (litV l) = x) →
      col (accV b (i + c.length)) = x := by
  intro c
  induction c with
  | nil => intro i _ _ ha _; simpa using ha
  | cons l c ih =>
    intro i hi hE ha hl
    have hi' : i + 1 + c.length ≤ 3 := by simp only [List.length_cons] at hi; omega
    have hi3 : i < 3 := by omega
    have hg : ∀ e ∈ gadE (b + 3 * i) (accV b i) (litV l), col e.1 ≠ col e.2 := by
      intro e he
      apply hE e
      simp only [clE, litE, ite_eq_left hi3, List.mem_append]
      exact Or.inl he
    have h1 := hg (b + 3 * i, accV b i) (by simp [gadE, gad4])
    have h2 := hg (b + 3 * i, b + 3 * i + 1) (by simp [gadE, gad4])
    have h3 := hg (b + 3 * i + 2, b + 3 * i) (by simp [gadE, gad4])
    have h4 := hg (b + 3 * i + 2, b + 3 * i + 1) (by simp [gadE, gad4])
    have h5 := hg (b + 3 * i + 1, litV l) (by simp [gadE, gad4])
    have hll := hl l (by simp)
    dsimp only at h1 h2 h3 h4 h5
    rw [ha] at h1
    rw [hll] at h5
    have ho : col (accV b (i + 1)) = x := gr_third _ _ _ _ h2 h3 h4 h1.symm h5.symm
    have := ih (i + 1) hi'
      (fun e he => hE e (by simp only [clE, List.mem_append]; exact Or.inr he)) ho
      (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl'))
    have e : i + (l :: c).length = i + 1 + c.length := by
      simp only [List.length_cons]; omega
    rw [e]
    exact this

theorem gr_cnf_fwd (col : ℕ → Fin 3) (σ : ℕ → Bool) (h31 : col 3 = col 1) :
    ∀ (f : Cnf) (b : ℕ), (∀ e ∈ cnfE b f, col e.1 ≠ col e.2) →
      (∀ c ∈ f, ∀ l ∈ c, litEval σ l = false → col (litV l) = col 1) →
      (∀ c ∈ f, c.length ≤ 3) ∧ cnfEval σ f = true := by
  intro f
  induction f with
  | nil => intro b _ _; simp [cnfEval]
  | cons c f ih =>
    intro b hE hl
    have hE' : ∀ e, (e ∈ clE b 0 c ∨ e ∈ closeE b c.length ∨
        e ∈ cnfE (b + 3 * min c.length 3) f) → col e.1 ≠ col e.2 := by
      intro e he
      apply hE e
      simp only [cnfE, List.mem_append]
      exact he
    obtain ⟨ihw, ihe⟩ := ih _ (fun e he => hE' e (Or.inr (Or.inr he)))
      (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
    have hc3 : c.length ≤ 3 := by
      by_contra hn
      exact hE' (3, 1) (Or.inr (Or.inl (by simp [closeE, hn]))) h31
    have hce : clauseEval σ c = true := by
      by_contra hn
      have hall : ∀ l ∈ c, col (litV l) = col 1 := by
        intro l hlc
        apply hl c (by simp) l hlc
        have hn' : ¬ (c.any (litEval σ) = true) := hn
        simp only [List.any_eq_true, not_exists, not_and] at hn'
        simpa using hn' l hlc
      have := gr_cl_false col b (col 1) c 0 (by omega) (fun e he => hE' e (Or.inl he)) h31 hall
      exact hE' (accV b c.length, 1) (Or.inr (Or.inl (by simp [closeE, hc3])))
        (by simpa using this)
    refine ⟨?_, ?_⟩
    · intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | h
      · exact hc3
      · exact ihw c' h
    · simp only [cnfEval, List.all_cons, Bool.and_eq_true]
      exact ⟨hce, ihe⟩

/-! ### From a satisfying assignment to a colouring -/

/-- The colouring of the palette and of the literal vertices. -/
def gr_col0 (σ : ℕ → Bool) (v : ℕ) : Fin 3 :=
  if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 1 else
    if v % 2 = 0 then (if σ ((v - 4) / 2) then 0 else 1)
    else (if σ ((v - 4) / 2) then 1 else 0)

theorem gr_col0_even (σ : ℕ → Bool) (v : ℕ) :
    gr_col0 σ (2 * v + 4) = if σ v then 0 else 1 := by
  unfold gr_col0
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), show (2 * v + 4 - 4) / 2 = v by omega]

theorem gr_col0_odd (σ : ℕ → Bool) (v : ℕ) :
    gr_col0 σ (2 * v + 5) = if σ v then 1 else 0 := by
  unfold gr_col0
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), show (2 * v + 5 - 4) / 2 = v by omega]

/-- Recolouring the three fresh vertices of a gadget. -/
def gr_upd (col : ℕ → Fin 3) (p : ℕ) (P Q O : Fin 3) (v : ℕ) : Fin 3 :=
  if v = p then P else if v = p + 1 then Q else if v = p + 2 then O else col v

theorem gr_upd_lt (col : ℕ → Fin 3) (p : ℕ) (P Q O : Fin 3) (v : ℕ) (h : v < p) :
    gr_upd col p P Q O v = col v := by
  unfold gr_upd
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem gr_upd_zero (col : ℕ → Fin 3) (p : ℕ) (P Q O : Fin 3) :
    gr_upd col p P Q O p = P := by
  unfold gr_upd
  rw [ite_eq_left rfl]

theorem gr_upd_one (col : ℕ → Fin 3) (p : ℕ) (P Q O : Fin 3) :
    gr_upd col p P Q O (p + 1) = Q := by
  unfold gr_upd
  rw [ite_eq_right (by omega), ite_eq_left rfl]

theorem gr_upd_two (col : ℕ → Fin 3) (p : ℕ) (P Q O : Fin 3) :
    gr_upd col p P Q O (p + 2) = O := by
  unfold gr_upd
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- Extending a colouring over the gadgets of a clause: the last accumulator
is coloured `0` exactly when the first one is or some literal is true. -/
theorem gr_cl_ext (σ : ℕ → Bool) (b : ℕ) (hb : 4 ≤ b) :
    ∀ (c : Clause) (i : ℕ) (col : ℕ → Fin 3), i + c.length ≤ 3 →
      (∀ l ∈ c, litV l < b ∧ col (litV l) ≠ 2 ∧ (col (litV l) = 0 ↔ litEval σ l = true)) →
      col (accV b i) ≠ 2 →
      ∃ col' : ℕ → Fin 3, (∀ v, v < b + 3 * i → col' v = col v) ∧
        (∀ e ∈ clE b i c, col' e.1 ≠ col' e.2) ∧ col' (accV b (i + c.length)) ≠ 2 ∧
        (col' (accV b (i + c.length)) = 0 ↔
          (col (accV b i) = 0 ∨ c.any (litEval σ) = true)) := by
  intro c
  induction c with
  | nil =>
    intro i col _ _ ha
    exact ⟨col, fun _ _ => rfl, by simp [clE], by simpa using ha, by simp⟩
  | cons l c ih =>
    intro i col hi hl ha
    have hi' : i + 1 + c.length ≤ 3 := by simp only [List.length_cons] at hi; omega
    have hi3 : i < 3 := by omega
    have hacc := gr_accV_lt b i hb
    obtain ⟨hlb, hl2, hl0⟩ := hl l (by simp)
    obtain ⟨g1, g2, g3, g4, g5⟩ := gr_gad_fin (col (accV b i)) (col (litV l)) ha hl2
    obtain ⟨col', hag, hE, hne, hiff⟩ := ih (i + 1)
      (gr_upd col (b + 3 * i) (gr_P (col (accV b i)) (col (litV l)))
        (gr_Q (col (accV b i)) (col (litV l))) (gr_O (col (accV b i)) (col (litV l)))) hi'
      (fun l' hl' => by
        obtain ⟨h1, h2, h3⟩ := hl l' (List.mem_cons_of_mem _ hl')
        rw [gr_upd_lt _ _ _ _ _ _ (by omega)]
        exact ⟨h1, h2, h3⟩)
      (by
        show gr_upd _ _ _ _ _ (b + 3 * i + 2) ≠ 2
        rw [gr_upd_two]
        exact gr_O_ne _ _)
    have v0 : col' (b + 3 * i) = gr_P (col (accV b i)) (col (litV l)) := by
      rw [hag _ (by omega), gr_upd_zero]
    have v1 : col' (b + 3 * i + 1) = gr_Q (col (accV b i)) (col (litV l)) := by
      rw [hag _ (by omega), gr_upd_one]
    have v2 : col' (b + 3 * i + 2) = gr_O (col (accV b i)) (col (litV l)) := by
      rw [hag _ (by omega), gr_upd_two]
    have va : col' (accV b i) = col (accV b i) := by
      rw [hag _ (by omega), gr_upd_lt _ _ _ _ _ _ (by omega)]
    have vl : col' (litV l) = col (litV l) := by
      rw [hag _ (by omega), gr_upd_lt _ _ _ _ _ _ (by omega)]
    have e : i + (l :: c).length = i + 1 + c.length := by
      simp only [List.length_cons]; omega
    refine ⟨col', ?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [hag _ (by omega), gr_upd_lt _ _ _ _ _ _ (by omega)]
    · intro e he
      simp only [clE, litE, ite_eq_left hi3, List.mem_append] at he
      rcases he with he | he
      · simp only [gadE, gad4, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · show col' (b + 3 * i) ≠ col' (accV b i)
          rw [v0, va]; exact g1
        · show col' (b + 3 * i) ≠ col' (b + 3 * i + 1)
          rw [v0, v1]; exact g2
        · show col' (b + 3 * i + 2) ≠ col' (b + 3 * i)
          rw [v2, v0]; exact g3
        · show col' (b + 3 * i + 2) ≠ col' (b + 3 * i + 1)
          rw [v2, v1]; exact g4
        · show col' (b + 3 * i + 1) ≠ col' (litV l)
          rw [v1, vl]; exact g5
      · exact hE e he
    · rw [e]; exact hne
    · rw [e, hiff]
      have hO : gr_upd col (b + 3 * i) (gr_P (col (accV b i)) (col (litV l)))
          (gr_Q (col (accV b i)) (col (litV l))) (gr_O (col (accV b i)) (col (litV l)))
          (accV b (i + 1)) = gr_O (col (accV b i)) (col (litV l)) := gr_upd_two _ _ _ _ _
      rw [hO, gr_O_zero, hl0, List.any_cons, Bool.or_eq_true, or_assoc]

theorem gr_cnf_ext (σ : ℕ → Bool) :
    ∀ (f : Cnf) (b : ℕ) (col : ℕ → Fin 3), 4 ≤ b → (∀ c ∈ f, c.length ≤ 3) →
      cnfEval σ f = true →
      (∀ c ∈ f, ∀ l ∈ c,
        litV l < b ∧ col (litV l) ≠ 2 ∧ (col (litV l) = 0 ↔ litEval σ l = true)) →
      col 1 = 1 → col 2 = 2 → col 3 = 1 →
      ∃ col' : ℕ → Fin 3, (∀ v, v < b → col' v = col v) ∧
        ∀ e ∈ cnfE b f, col' e.1 ≠ col' e.2 := by
  intro f
  induction f with
  | nil =>
    intro b col _ _ _ _ _ _ _
    exact ⟨col, fun _ _ => rfl, by simp [cnfE]⟩
  | cons c f ih =>
    intro b col hb hw hsat hl c1 c2 c3
    have hc3 : c.length ≤ 3 := hw c (by simp)
    simp only [cnfEval, List.all_cons, Bool.and_eq_true] at hsat
    have hce : c.any (litEval σ) = true := hsat.1
    obtain ⟨col1, hag1, hE1, -, hiff1⟩ := gr_cl_ext σ b hb c 0 col (by omega) (hl c (by simp))
      (by show col 3 ≠ 2; rw [c3]; decide)
    have hag1' : ∀ v, v < b → col1 v = col v := fun v hv => hag1 v (by omega)
    have hacc : col1 (accV b c.length) = 0 := by
      have := hiff1.2 (Or.inr hce)
      simpa using this
    have haccl := gr_accV_lt b c.length hb
    obtain ⟨col2, hag2, hE2⟩ := ih (b + 3 * min c.length 3) col1 (by omega)
      (fun c' hc' => hw c' (List.mem_cons_of_mem _ hc')) hsat.2
      (fun c' hc' l hl' => by
        obtain ⟨h1, h2, h3⟩ := hl c' (List.mem_cons_of_mem _ hc') l hl'
        rw [hag1' _ h1]
        exact ⟨by omega, h2, h3⟩)
      (by rw [hag1' 1 (by omega)]; exact c1) (by rw [hag1' 2 (by omega)]; exact c2)
      (by rw [hag1' 3 (by omega)]; exact c3)
    refine ⟨col2, fun v hv => by rw [hag2 v (by omega), hag1' v hv], ?_⟩
    intro e he
    simp only [cnfE, List.mem_append] at he
    rcases he with he | he | he
    · obtain ⟨r1, r2⟩ := gr_clE_range b hb c 0 (fun l hl' => (hl c (by simp) l hl').1) e he
      rw [hag2 _ (by omega), hag2 _ (by omega)]
      exact hE1 e he
    · rw [closeE, ite_eq_left hc3] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · show col2 (accV b c.length) ≠ col2 1
        rw [hag2 _ (by omega), hag2 _ (by omega), hacc, hag1' 1 (by omega), c1]
        decide
      · show col2 (accV b c.length) ≠ col2 2
        rw [hag2 _ (by omega), hag2 _ (by omega), hacc, hag1' 2 (by omega), c2]
        decide
    · exact hE2 e he

/-! ### The graph theorem -/

/-- **Correctness of the graph of a formula.** The graph is three-colourable
iff the formula has clauses of width at most three and is satisfiable. -/
theorem graph_correct (L : ℕ) (f : CnfS.Cnf) (J : List (ℕ × ℕ))
    (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L)
    (hJ : ∀ e ∈ J, 4 + 2 * L + cnfV f ≤ e.1) :
    Colorable3 (4 + 2 * L + cnfV f) (pairE L ++ (cnfE (4 + 2 * L) f ++ (J ++ palE))) ↔
      (∀ c ∈ f, c.length ≤ 3) ∧ CnfS.Satisfiable f := by
  constructor
  · rintro ⟨col, hcol⟩
    have hmem : ∀ e, (e ∈ pairE L ∨ e ∈ cnfE (4 + 2 * L) f ∨ e ∈ palE) →
        e.1 < 4 + 2 * L + cnfV f → e.2 < 4 + 2 * L + cnfV f → col e.1 ≠ col e.2 := by
      intro e he
      apply hcol e
      simp only [List.mem_append]
      tauto
    have hmem' : ∀ u v, ((u, v) ∈ pairE L ∨ (u, v) ∈ cnfE (4 + 2 * L) f ∨ (u, v) ∈ palE) →
        u < 4 + 2 * L + cnfV f → v < 4 + 2 * L + cnfV f → col u ≠ col v :=
      fun u v h => hmem (u, v) h
    have h01 := hmem' 0 1 (by simp [palE]) (by omega) (by omega)
    have h12 := hmem' 1 2 (by simp [palE]) (by omega) (by omega)
    have h02 := hmem' 0 2 (by simp [palE]) (by omega) (by omega)
    have h30 := hmem' 3 0 (by simp [palE]) (by omega) (by omega)
    have h32 := hmem' 3 2 (by simp [palE]) (by omega) (by omega)
    have h31 : col 3 = col 1 := gr_third (col 0) (col 2) (col 3) (col 1) h02 h30 h32 h01.symm h12
    have hlit : ∀ c ∈ f, ∀ l ∈ c,
        litEval (fun x => decide (col (2 * x + 4) = col 0)) l = false →
          col (litV l) = col 1 := by
      intro c hc l hl hev
      obtain ⟨s, x⟩ := l
      have hL : x < L := hv c hc (s, x) hl
      have hin : ∀ e ∈ varE x, e ∈ pairE L := fun e he =>
        List.mem_flatMap.2 ⟨x, List.mem_range.2 hL, he⟩
      have a1 := hmem' (2 * x + 4) (2 * x + 5) (Or.inl (hin _ (by simp [varE])))
        (by omega) (by omega)
      have a2 := hmem' (2 * x + 4) 2 (Or.inl (hin _ (by simp [varE]))) (by omega) (by omega)
      have a3 := hmem' (2 * x + 5) 2 (Or.inl (hin _ (by simp [varE]))) (by omega) (by omega)
      cases s
      · have h0 : col (2 * x + 4) = col 0 := by simpa [litEval] using hev
        have e : litV (false, x) = 2 * x + 5 := by
          show 4 + (2 * x + 1) = 2 * x + 5
          omega
        rw [e]
        rw [h0] at a1
        exact gr_third (col 0) (col 2) _ _ h02 a1.symm a3 h01.symm h12
      · have h0 : col (2 * x + 4) ≠ col 0 := by simpa [litEval] using hev
        have e : litV (true, x) = 2 * x + 4 := by
          show 4 + (2 * x + 0) = 2 * x + 4
          omega
        rw [e]
        exact gr_third (col 0) (col 2) _ _ h02 h0 a2 h01.symm h12
    have hr := gr_cnfE_range f (4 + 2 * L) (by omega)
      (fun c hc l hl => gr_litV_lt L l (hv c hc l hl))
    obtain ⟨hw, hs⟩ := gr_cnf_fwd col _ h31 f _
      (fun e he => hmem e (Or.inr (Or.inl he)) (hr e he).1 (hr e he).2) hlit
    exact ⟨hw, _, hs⟩
  · rintro ⟨hw, σ, hs⟩
    obtain ⟨col, hag, hE⟩ := gr_cnf_ext σ f (4 + 2 * L) (gr_col0 σ) (by omega) hw hs
      (by
        intro c hc l hl
        obtain ⟨s, x⟩ := l
        have hL : x < L := hv c hc (s, x) hl
        cases s
        · have e : litV (false, x) = 2 * x + 5 := by
            show 4 + (2 * x + 1) = 2 * x + 5
            omega
          rw [e, gr_col0_odd]
          refine ⟨by omega, ?_, ?_⟩ <;> cases h : σ x <;> simp [litEval, h]
        · have e : litV (true, x) = 2 * x + 4 := by
            show 4 + (2 * x + 0) = 2 * x + 4
            omega
          rw [e, gr_col0_even]
          refine ⟨by omega, ?_, ?_⟩ <;> cases h : σ x <;> simp [litEval, h])
      rfl rfl rfl
    have c0 : col 0 = 0 := by rw [hag 0 (by omega)]; rfl
    have c1 : col 1 = 1 := by rw [hag 1 (by omega)]; rfl
    have c2 : col 2 = 2 := by rw [hag 2 (by omega)]; rfl
    have c3 : col 3 = 1 := by rw [hag 3 (by omega)]; rfl
    refine ⟨col, ?_⟩
    intro e he h1 h2
    simp only [List.mem_append] at he
    rcases he with he | he | he | he
    · obtain ⟨v, hv', hev⟩ := List.mem_flatMap.1 he
      have hvL := List.mem_range.1 hv'
      simp only [varE, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · show col (2 * v + 4) ≠ col (2 * v + 5)
        rw [hag _ (by omega), hag _ (by omega), gr_col0_even, gr_col0_odd]
        cases σ v <;> simp
      · show col (2 * v + 4) ≠ col 2
        rw [hag _ (by omega), c2, gr_col0_even]
        cases σ v <;> simp
      · show col (2 * v + 5) ≠ col 2
        rw [hag _ (by omega), c2, gr_col0_odd]
        cases σ v <;> simp
    · exact hE e he
    · exact absurd h1 (by have := hJ e he; omega)
    · simp only [palE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · show col 0 ≠ col 1
        rw [c0, c1]; decide
      · show col 1 ≠ col 2
        rw [c1, c2]; decide
      · show col 0 ≠ col 2
        rw [c0, c2]; decide
      · show col 3 ≠ col 0
        rw [c3, c0]; decide
      · show col 3 ≠ col 2
        rw [c3, c2]; decide

end TCol

end

/-! ## Part 3. The transducer writes the code of the graph of a formula -/

section

open Turing Computability

namespace TCol

open ISet CnfS

/-! ### The symbolic edge instructions -/

theorem tc_sv (v : SV) (r : List AbsI) (c t : ℕ) :
    absF (svI v ++ r) c t = List.replicate (svV c v) true ++ absF r c t := by
  obtain ⟨b, m⟩ := v
  cases b with
  | false => exact is_abs_lits m true r c t
  | true =>
    show List.replicate c true ++ absF (List.replicate m (.lit true) ++ r) c t = _
    rw [is_abs_lits]
    show _ = List.replicate (c + m) true ++ _
    rw [← List.replicate_append_replicate, List.append_assoc]

theorem tc_se (e : SV × SV) (r : List AbsI) (c t : ℕ) :
    absF (seI e ++ r) c t = encEdge (svV c e.1, svV c e.2) ++ absF r c t := by
  have h : seI e ++ r =
      .lit true :: (svI e.1 ++ (.lit false :: (svI e.2 ++ (.lit false :: r)))) := by
    simp [seI]
  rw [h]
  show true :: absF (svI e.1 ++ _) c t = _
  rw [tc_sv]
  show true :: (_ ++ false :: absF (svI e.2 ++ _) c t) = _
  rw [tc_sv]
  simp [encEdge, absF]

theorem tc_ses (es : List (SV × SV)) (r : List AbsI) (c t : ℕ) :
    absF (sesI es ++ r) c t =
      (es.map fun e => (svV c e.1, svV c e.2)).flatMap encEdge ++ absF r c t := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : sesI (e :: es) ++ r = seI e ++ (sesI es ++ r) := by simp [sesI]
    rw [h, tc_se, ih]
    simp

/-- The part of the current gadget that has already been written. -/
def tcPre : Mode → ℕ → ℕ → List Bool
  | .tok, _, _ => []
  | .sign, i, b =>
    if i < 3 then
      (gad4 (b + 3 * i) (accV b i)).flatMap encEdge ++
        (true :: (List.replicate (b + 3 * i + 1) true ++ false :: List.replicate 4 true))
    else []
  | .run s k, i, b =>
    if i < 3 then
      (gad4 (b + 3 * i) (accV b i)).flatMap encEdge ++
        (true :: (List.replicate (b + 3 * i + 1) true ++
          false :: List.replicate (4 + (2 * k + if s = true then 0 else 1)) true))
    else []

theorem tc_abs_pad (r : List AbsI) (v t : ℕ) :
    absF (tcPad ++ r) (2 * v) t = (varE v).flatMap encEdge ++ absF r (2 * (v + 1)) t := by
  rw [tcPad, List.append_assoc, tc_ses]
  simp [varE, svV, absF, Nat.mul_add]

theorem tc_abs_start (n : ℕ) (r : List AbsI) (c t : ℕ) :
    absF (tcLitStart (min n 4) ++ r) c t = tcPre .sign n (c + 4) ++ absF r c t := by
  by_cases h : n < 3
  · have e : min n 4 = n := by omega
    rw [e]
    simp only [tcLitStart, tcPre, h, ite_true]
    rw [List.append_assoc, tc_ses, List.cons_append, List.append_assoc]
    show _ ++ (true :: absF (svI _ ++ _) c t) = _
    rw [tc_sv]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      simp [gad4, accV, accS, svV, absF, Nat.add_assoc]
  · have e : ¬ min n 4 < 3 := by omega
    simp [tcLitStart, tcPre, h, e]

theorem tc_abs_sign (n : ℕ) (s : Bool) (r : List AbsI) (b c t : ℕ) :
    tcPre .sign n b ++
        absF ((if min n 4 < 3 then (if s = true then [] else [.lit true]) else []) ++ r) c t =
      tcPre (.run s 0) n b ++ absF r c t := by
  by_cases h : n < 3
  · have e : min n 4 < 3 := by omega
    cases s <;> simp [tcPre, h, e, absF, List.replicate_succ']
  · have e : ¬ min n 4 < 3 := by omega
    simp [tcPre, h, e]

theorem tc_abs_run (n : ℕ) (s : Bool) (k : ℕ) (r : List AbsI) (b c t : ℕ) :
    tcPre (.run s k) n b ++
        absF ((if min n 4 < 3 then [.lit true, .lit true] else []) ++ r) c t =
      tcPre (.run s (k + 1)) n b ++ absF r c t := by
  by_cases h : n < 3
  · have e : min n 4 < 3 := by omega
    have e2 : ∀ x : ℕ, 4 + (2 * (k + 1) + x) = (4 + (2 * k + x)) + 2 := fun x => by omega
    simp [tcPre, h, e, absF, e2, List.replicate_succ']
  · have e : ¬ min n 4 < 3 := by omega
    simp [tcPre, h, e]

theorem tc_abs_litEnd (n : ℕ) (s : Bool) (k : ℕ) (r : List AbsI) (b c t : ℕ) :
    tcPre (.run s k) n b ++ absF ((if min n 4 < 3 then [.lit false] else []) ++ r) c t =
      (litE b n (s, k)).flatMap encEdge ++ absF r c t := by
  by_cases h : n < 3
  · have e : min n 4 < 3 := by omega
    cases s <;> simp [tcPre, h, e, absF, litE, gadE, litV, encEdge]
  · have e : ¬ min n 4 < 3 := by omega
    simp [tcPre, h, e, litE]

theorem tc_abs_close (n : ℕ) (r : List AbsI) (c t : ℕ) :
    absF (tcClose (min n 4) ++ r) c t =
      (closeE (c + 4) n).flatMap encEdge ++ absF r (c + 3 * min n 3) t := by
  rw [tcClose, List.append_assoc, tc_ses, is_abs_ticks]
  have e : min (min n 4) 3 = min n 3 := by omega
  rw [e]
  by_cases h : n ≤ 3
  · have e4 : min n 4 = n := by omega
    rw [e4]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
      simp [closeE, accV, accS, svV, Nat.add_assoc]
  · have e4 : min n 4 = 4 := by omega
    rw [e4]
    simp [closeE, h, svV]

theorem tc_abs_end (c t : ℕ) :
    absF tcEnd c t = palE.flatMap encEdge ++ false :: (List.replicate (c + 4) true ++ [false]) := by
  have h : tcEnd = sesI [((false, 0), (false, 1)), ((false, 1), (false, 2)),
      ((false, 0), (false, 2)), ((false, 3), (false, 0)), ((false, 3), (false, 2))] ++
      (.lit false :: (svI (true, 4) ++ [.lit false])) := rfl
  rw [h, tc_ses]
  show _ ++ false :: absF (svI (true, 4) ++ [.lit false]) c t = _
  rw [tc_sv]
  simp [palE, svV, absF]

theorem tc_abs_fin (m : Mode) (n c t : ℕ) :
    ∃ J : List (ℕ × ℕ), (∀ e ∈ J, c + 4 ≤ e.1) ∧
      tcPre m n (c + 4) ++ absF (tcFin (isMd m, isIx n)) c t =
        J.flatMap encEdge ++
          (palE.flatMap encEdge ++ false :: (List.replicate (c + 4) true ++ [false])) := by
  cases m with
  | tok =>
    refine ⟨[], by simp, ?_⟩
    show _ ++ absF tcEnd c t = _
    rw [tc_abs_end]
    simp [tcPre]
  | sign =>
    by_cases h : n < 3
    · have e := (is_ix_lt n).2 h
      refine ⟨gad4 (c + 4 + 3 * n) (accV (c + 4) n) ++ [(c + 4 + 3 * n + 1, 4)], ?_, ?_⟩
      · intro x hx
        simp only [gad4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> dsimp only <;> omega
      · show _ ++ absF ((if (isIx n).val < 3 then [.lit false] else []) ++ tcEnd) c t = _
        simp only [e, ite_true]
        show _ ++ false :: absF tcEnd c t = _
        rw [tc_abs_end]
        simp [tcPre, h, encEdge, List.flatMap_append]
    · have e : ¬ (isIx n).val < 3 := fun h' => h ((is_ix_lt n).1 h')
      refine ⟨[], by simp, ?_⟩
      show _ ++ absF ((if (isIx n).val < 3 then [.lit false] else []) ++ tcEnd) c t = _
      simp only [e, ite_false, List.nil_append]
      rw [tc_abs_end]
      simp [tcPre, h]
  | run s k =>
    by_cases h : n < 3
    · have e := (is_ix_lt n).2 h
      refine ⟨gad4 (c + 4 + 3 * n) (accV (c + 4) n) ++
        [(c + 4 + 3 * n + 1, 4 + (2 * k + if s = true then 0 else 1))], ?_, ?_⟩
      · intro x hx
        simp only [gad4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> dsimp only <;> omega
      · show _ ++ absF ((if (isIx n).val < 3 then [.lit false] else []) ++ tcEnd) c t = _
        simp only [e, ite_true]
        show _ ++ false :: absF tcEnd c t = _
        rw [tc_abs_end]
        simp [tcPre, h, encEdge, List.flatMap_append]
    · have e : ¬ (isIx n).val < 3 := fun h' => h ((is_ix_lt n).1 h')
      refine ⟨[], by simp, ?_⟩
      show _ ++ absF ((if (isIx n).val < 3 then [.lit false] else []) ++ tcEnd) c t = _
      simp only [e, ite_false, List.nil_append]
      rw [tc_abs_end]
      simp [tcPre, h]

/-! ### Facts on the edge lists -/

theorem tc_litE_ge (b i : ℕ) (l : Lit) (e : ℕ × ℕ) (h : e ∈ litE b i l) : b ≤ e.1 := by
  unfold litE at h
  split_ifs at h
  · simp only [gadE, gad4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl | rfl | rfl) | rfl <;> dsimp only <;> omega
  · simp at h

theorem tc_clE_ge (b : ℕ) (c : Clause) : ∀ (i : ℕ) (e : ℕ × ℕ), e ∈ clE b i c → b ≤ e.1 := by
  induction c with
  | nil => intro i e h; simp [clE] at h
  | cons l c ih =>
    intro i e h
    rcases List.mem_append.1 h with h | h
    · exact tc_litE_ge b i l e h
    · exact ih _ e h

theorem tc_clE_snoc (b : ℕ) (c : Clause) (x : Lit) : ∀ i : ℕ,
    clE b i (c ++ [x]) = clE b i c ++ litE b (i + c.length) x := by
  induction c with
  | nil => intro i; simp [clE]
  | cons l c ih =>
    intro i
    show litE b i l ++ clE b (i + 1) (c ++ [x]) = (litE b i l ++ clE b (i + 1) c) ++ _
    rw [ih, List.append_assoc]
    have e : i + 1 + c.length = i + (l :: c).length := by simp; omega
    rw [e]

/-! ### The stream identity -/

theorem tc_stream (w : List Bool) : ∀ (m : Mode) (cur : Clause) (c t : ℕ),
    ∃ J : List (ℕ × ℕ), (∀ e ∈ J, c + 4 + cnfV (grp cur (toks m w)) ≤ e.1) ∧
      (clE (c + 4) 0 cur).flatMap encEdge ++ (tcPre m cur.length (c + 4) ++
          absF (Universal.trRun tcδ tcFin (isMd m, isIx cur.length) (w.map some)) c t) =
        encodeIS (cnfE (c + 4) (grp cur (toks m w)) ++ (J ++ palE))
          (c + 4 + cnfV (grp cur (toks m w))) 0 := by
  induction w with
  | nil =>
    intro m cur c t
    have e : grp cur (toks m []) = [] := by cases m <;> rfl
    obtain ⟨J, hJ, h⟩ := tc_abs_fin m cur.length c t
    refine ⟨clE (c + 4) 0 cur ++ J, ?_, ?_⟩
    · intro x hx
      rw [e]
      rcases List.mem_append.1 hx with hx | hx
      · have := tc_clE_ge (c + 4) cur 0 x hx
        simp only [cnfV]
        omega
      · have := hJ x hx
        simp only [cnfV]
        omega
    · rw [e]
      show _ ++ (_ ++ absF (tcFin (isMd m, isIx cur.length)) c t) = _
      rw [h]
      simp [encodeIS, cnfE, cnfV, List.flatMap_append]
  | cons a w ih =>
    intro m cur c t
    cases m with
    | tok =>
      cases a with
      | false =>
        obtain ⟨J, hJ, h⟩ := ih .tok [] (c + 3 * min cur.length 3) t
        have e : grp cur (toks .tok (false :: w)) = cur :: grp [] (toks .tok w) := rfl
        have e3 : c + 3 * min cur.length 3 + 4 = c + 4 + 3 * min cur.length 3 := by omega
        rw [e3] at h hJ
        refine ⟨J, ?_, ?_⟩
        · rw [e]
          intro x hx
          have := hJ x hx
          simp only [cnfV]
          omega
        · rw [e]
          show _ ++ (_ ++ absF (tcClose (isIx cur.length).val ++
            Universal.trRun tcδ tcFin (none, 0) (w.map some)) c t) = _
          rw [is_ix_val, tc_abs_close]
          have h' : absF (Universal.trRun tcδ tcFin (none, 0) (w.map some))
              (c + 3 * min cur.length 3) t = _ := h
          rw [h']
          show _ = encodeIS ((clE (c + 4) 0 cur ++ (closeE (c + 4) cur.length ++
            cnfE (c + 4 + 3 * min cur.length 3) _)) ++ (J ++ palE)) _ _
          simp only [tcPre, List.nil_append, cnfV, List.append_assoc, is_enc_append,
            Nat.add_assoc]
      | true =>
        obtain ⟨J, hJ, h⟩ := ih .sign cur c t
        refine ⟨J, hJ, ?_⟩
        show _ ++ (_ ++ absF (tcLitStart (isIx cur.length).val ++
          Universal.trRun tcδ tcFin (some false, isIx cur.length) (w.map some)) c t) = _
        rw [is_ix_val, tc_abs_start]
        exact h
    | sign =>
      obtain ⟨J, hJ, h⟩ := ih (.run a 0) cur c t
      rw [cc_toks_sign]
      refine ⟨J, hJ, ?_⟩
      have key : absF (Universal.trRun tcδ tcFin (isMd .sign, isIx cur.length)
          ((a :: w).map some)) c t = absF ((if (isIx cur.length).val < 3 then
            (if a = true then [] else [.lit true]) else []) ++
          Universal.trRun tcδ tcFin (some true, isIx cur.length) (w.map some)) c t := by
        cases a <;> rfl
      rw [key, is_ix_val, tc_abs_sign]
      exact h
    | run s k =>
      cases a with
      | true =>
        obtain ⟨J, hJ, h⟩ := ih (.run s (k + 1)) cur c t
        refine ⟨J, hJ, ?_⟩
        show _ ++ (_ ++ absF ((if (isIx cur.length).val < 3 then
            [.lit true, .lit true] else []) ++
          Universal.trRun tcδ tcFin (some true, isIx cur.length) (w.map some)) c t) = _
        rw [is_ix_val, tc_abs_run]
        exact h
      | false =>
        obtain ⟨J, hJ, h⟩ := ih .tok (cur ++ [(s, k)]) c t
        have e : grp cur (toks (.run s k) (false :: w)) =
          grp (cur ++ [(s, k)]) (toks .tok w) := rfl
        rw [e]
        refine ⟨J, hJ, ?_⟩
        show _ ++ (_ ++ absF ((if (isIx cur.length).val < 3 then [.lit false] else []) ++
          Universal.trRun tcδ tcFin
            (none, Fin.ofNat 5 (min ((isIx cur.length).val + 1) 4)) (w.map some)) c t) = _
        rw [is_ix_succ, is_ix_val, tc_abs_litEnd, ← h, tc_clE_snoc, List.flatMap_append,
          List.append_assoc, Nat.zero_add, List.length_append]
        rfl

theorem tc_pre (j : ℕ) : ∀ l : List (Option Bool),
    absF (Universal.trRun tcδ tcFin tcStart (List.replicate j none ++ l)) 0 0 =
      (pairE j).flatMap encEdge ++ absF (Universal.trRun tcδ tcFin tcStart l) (2 * j) 0 := by
  induction j with
  | zero => intro l; rfl
  | succ j ih =>
    intro l
    have e : List.replicate (j + 1) (none : Option Bool) ++ l =
        List.replicate j none ++ (none :: l) := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [e, ih]
    show _ ++ absF (tcPad ++ Universal.trRun tcδ tcFin tcStart l) (2 * j) 0 = _
    rw [tc_abs_pad]
    simp [pairE, List.range_succ, List.flatMap_append]

theorem tcRed_spec (w : List Bool) :
    ∃ J : List (ℕ × ℕ), (∀ e ∈ J, 4 + 2 * w.length + cnfV (decodeCnf w) ≤ e.1) ∧
      tcRed w = encodeIS (pairE w.length ++ (cnfE (4 + 2 * w.length) (decodeCnf w) ++
        (J ++ palE))) (4 + 2 * w.length + cnfV (decodeCnf w)) 0 := by
  obtain ⟨J, hJ, h⟩ := tc_stream w .tok [] (2 * w.length) 0
  have e4 : 2 * w.length + 4 = 4 + 2 * w.length := Nat.add_comm _ _
  rw [e4] at h hJ
  refine ⟨J, hJ, ?_⟩
  rw [is_enc_append]
  show absF _ 0 0 = _
  rw [tc_pre]
  congr 1

theorem tcRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits tcRed) := by
  obtain ⟨h0⟩ := Universal.padPoly Bool Polynomial.X
  obtain ⟨h2⟩ := absComputable
  have h1 := Universal.transducerComputable (id : List (Option Bool) → List (Option Bool))
    tcδ tcFin tcStart
  have h := compComputableInPolyTime (compComputableInPolyTime h0 h1) h2
  refine CSat.computable_congr h fun w => ?_
  simp [tcRed]

end TCol

end

/-! ## Part 4. Membership in NP -/

section

open Turing Computability

namespace TCol

open ISet CnfS Universal

/-! ## Membership of three-colourability in NP

A certificate is a bitstring `c`; the bit `c.getD (j + 3 * v) false` says
that vertex `v` may take colour `j`. The verifier checks that every vertex
may take some colour and that, for each colour `j`, no edge has both
endpoints allowed to take colour `j`. -/

/-! ### The edge tests -/

/-- The output of the edge-to-clause transducer of colour `j`. -/
def np_eOut (j : ℕ) : VfQ → Bool → List Bool
  | .e0, true => true :: false :: List.replicate j true
  | .eu, true => [true, true, true]
  | .eu, false => false :: true :: false :: List.replicate j true
  | .ev, true => [true, true, true]
  | .ev, false => [false, false]
  | _, _ => []

/-- The edge-to-clause transducer of colour `j`. -/
def np_eδ (j : ℕ) (s : VfQ) (a : Bool) : VfQ × List Bool := (vf_next s a, np_eOut j s a)

/-- The code of the formula with one clause `¬ (j + 3 u) ∨ ¬ (j + 3 v)` for
each edge `(u, v)`. -/
def np_g (j : ℕ) (x : List Bool) : List Bool := trRun (np_eδ j) (fun _ => []) .e0 x

/-- The clause of an edge for colour `j`. -/
def np_cl (j : ℕ) (e : ℕ × ℕ) : Clause := [(false, j + 3 * e.1), (false, j + 3 * e.2)]

theorem np_toks_rep (s : Bool) (w : List Bool) (m : ℕ) : ∀ k : ℕ,
    toks (.run s k) (List.replicate m true ++ w) = toks (.run s (k + m)) w := by
  induction m with
  | zero => intro k; rfl
  | succ m ih =>
    intro k
    show toks (.run s (k + 1)) (List.replicate m true ++ w) = _
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

theorem np_e_nn (j : ℕ) (x : List Bool) : trRun (np_eδ j) (fun _ => []) .nn x = [] ∧
    trRun (np_eδ j) (fun _ => []) .kk x = [] ∧ trRun (np_eδ j) (fun _ => []) .dn x = [] := by
  induction x with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a x ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases a
    · exact ⟨h2, h3, h3⟩
    · exact ⟨h1, h2, h3⟩

theorem np_e_run (j : ℕ) (x : List Bool) :
    grp [] (toks .tok (trRun (np_eδ j) (fun _ => []) .e0 x)) = (decG .e0 x).1.map (np_cl j) ∧
    (∀ u, grp [] (toks (.run false (j + 3 * u)) (trRun (np_eδ j) (fun _ => []) .eu x)) =
      (decG (.eu u) x).1.map (np_cl j)) ∧
    (∀ u v, grp [(false, j + 3 * u)]
      (toks (.run false (j + 3 * v)) (trRun (np_eδ j) (fun _ => []) .ev x)) =
      (decG (.ev u v) x).1.map (np_cl j)) := by
  induction x with
  | nil => exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  | cons a x ih =>
    obtain ⟨h0, hu, hv⟩ := ih
    cases a with
    | false =>
      refine ⟨?_, fun u => ?_, fun u v => ?_⟩
      · show grp [] (toks .tok ([] ++ trRun (np_eδ j) (fun _ => []) .nn x)) = _
        rw [(np_e_nn j x).1]
        rfl
      · show grp [(false, j + 3 * u)] (toks (.run false 0)
          (List.replicate j true ++ trRun (np_eδ j) (fun _ => []) .ev x)) = _
        rw [np_toks_rep, show 0 + j = j + 3 * 0 by omega]
        exact hv u 0
      · show [(false, j + 3 * u), (false, j + 3 * v)] ::
          grp [] (toks .tok (trRun (np_eδ j) (fun _ => []) .e0 x)) = _
        rw [h0]
        rfl
    | true =>
      refine ⟨?_, fun u => ?_, fun u v => ?_⟩
      · show grp [] (toks (.run false 0)
          (List.replicate j true ++ trRun (np_eδ j) (fun _ => []) .eu x)) = _
        rw [np_toks_rep, show 0 + j = j + 3 * 0 by omega]
        exact hu 0
      · exact hu (u + 1)
      · exact hv u (v + 1)

theorem np_g_decode (j : ℕ) (x : List Bool) :
    decodeCnf (np_g j x) = (decodeIS x).1.map (np_cl j) :=
  (np_e_run j x).1

/-- The edge test of colour `j`: no edge has both endpoints allowed to take
colour `j`. -/
def np_E (j : ℕ) (p : List Bool × List Bool) : Bool := CSat.evalCode (ccRed (np_g j p.1)) p.2

theorem np_E_eq (j : ℕ) (x c : List Bool) :
    np_E j (x, c) = cnfEval (fun v => c.getD v false) ((decodeIS x).1.map (np_cl j)) := by
  unfold np_E ccRed
  rw [cc_eval, np_g_decode]

theorem np_E_iff (j : ℕ) (x c : List Bool) : np_E j (x, c) = true ↔
    ∀ e ∈ (decodeIS x).1,
      ¬ (c.getD (j + 3 * e.1) false = true ∧ c.getD (j + 3 * e.2) false = true) := by
  rw [np_E_eq]
  simp only [cnfEval, List.all_map, List.all_eq_true, Function.comp]
  refine forall₂_congr fun e _ => ?_
  have key : ∀ a b : Bool, ((a == false) || ((b == false) || false)) = true ↔
      ¬ (a = true ∧ b = true) := by decide
  exact key _ _

theorem np_g_computable (j : ℕ) :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (np_g j)) :=
  ⟨transducerComputable (id : List Bool → List Bool) (np_eδ j) (fun _ => []) .e0⟩

theorem np_E_computable (j : ℕ) :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool (np_E j)) := by
  obtain ⟨h1⟩ := np_g_computable j
  obtain ⟨h2⟩ := ccRed_computable
  obtain ⟨h3⟩ := CSat.evalComputable
  exact ⟨compComputableInPolyTime
    (pairMapComputableInPolyTime (compComputableInPolyTime h1 h2)) h3⟩

/-! ### The cover test -/

/-- The formula with one clause `c ∨ (c + 1) ∨ (c + 2)`, `(c + 3) ∨ …`, … for
each of `m` vertices, the bits of the first one starting at `c`. -/
def np_cov : ℕ → ℕ → Cnf
  | _, 0 => []
  | c, m + 1 => [(true, c), (true, c + 1), (true, c + 2)] :: np_cov (c + 3) m

/-- The instructions writing the code of the clause `c ∨ (c + 1) ∨ (c + 2)`
and adding `3` to the counter `c`. -/
def np_cIns : List AbsI :=
  [.lit true, .lit true, .emitC, .lit false, .tick,
   .lit true, .lit true, .emitC, .lit false, .tick,
   .lit true, .lit true, .emitC, .lit false, .lit false, .tick]

/-- The output of the cover transducer. -/
def np_cOut : VfQ → Bool → List AbsI
  | .nn, true => np_cIns
  | _, _ => []

/-- The cover transducer. -/
def np_cδ (s : VfQ) (a : Bool) : VfQ × List AbsI := (vf_next s a, np_cOut s a)

/-- The code of the formula stating that every vertex may take a colour. -/
def np_gc (x : List Bool) : List Bool := absF (trRun np_cδ (fun _ => []) .e0 x) 0 0

theorem np_c_ins (l : List AbsI) (c : ℕ) : absF (np_cIns ++ l) c 0 =
    encClause [(true, c), (true, c + 1), (true, c + 2)] ++ absF l (c + 3) 0 := by
  simp [np_cIns, absF, encClause, encLit]

theorem np_c_kk (x : List Bool) : trRun np_cδ (fun _ => []) .kk x = [] ∧
    trRun np_cδ (fun _ => []) .dn x = [] := by
  induction x with
  | nil => exact ⟨rfl, rfl⟩
  | cons a x ih =>
    obtain ⟨h2, h3⟩ := ih
    cases a
    · exact ⟨h3, h3⟩
    · exact ⟨h2, h3⟩

theorem np_c_nn (x : List Bool) : ∀ c : ℕ,
    absF (trRun np_cδ (fun _ => []) .nn x) c 0 = encodeCnf (np_cov c (decN x).1) := by
  induction x with
  | nil => intro c; rfl
  | cons a x ih =>
    intro c
    cases a with
    | false =>
      show absF ([] ++ trRun np_cδ (fun _ => []) .kk x) c 0 = _
      rw [(np_c_kk x).1]
      rfl
    | true =>
      show absF (np_cIns ++ trRun np_cδ (fun _ => []) .nn x) c 0 = _
      rw [np_c_ins, ih]
      rfl

theorem np_c_run (x : List Bool) : ∀ (m : DMode) (c : ℕ),
    absF (trRun np_cδ (fun _ => []) (vf_sh m) x) c 0 = encodeCnf (np_cov c (decG m x).2.1) := by
  induction x with
  | nil => intro m c; cases m <;> rfl
  | cons a x ih =>
    intro m c
    cases m with
    | e0 =>
      cases a with
      | false => exact np_c_nn x c
      | true => exact ih (.eu 0) c
    | eu u =>
      cases a with
      | false => exact ih (.ev u 0) c
      | true => exact ih (.eu (u + 1)) c
    | ev u v =>
      cases a with
      | false => exact ih .e0 c
      | true => exact ih (.ev u (v + 1)) c

theorem np_gc_eq (x : List Bool) : np_gc x = encodeCnf (np_cov 0 (decodeIS x).2.1) :=
  np_c_run x .e0 0

theorem np_cov_eval (σ : ℕ → Bool) (m : ℕ) : ∀ c : ℕ, cnfEval σ (np_cov c m) = true ↔
    ∀ v < m, σ (c + 3 * v) = true ∨ σ (c + 3 * v + 1) = true ∨ σ (c + 3 * v + 2) = true := by
  induction m with
  | zero => intro c; simp [np_cov, cnfEval]
  | succ m ih =>
    intro c
    have h := ih (c + 3)
    simp only [cnfEval] at h
    simp only [np_cov, cnfEval, List.all_cons, Bool.and_eq_true, h]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      cases v with
      | zero => simpa [clauseEval, litEval] using h1
      | succ v =>
        have := h2 v (by omega)
        rwa [show c + 3 + 3 * v = c + 3 * (v + 1) by omega] at this
    · intro H
      refine ⟨?_, fun v hv => ?_⟩
      · simpa [clauseEval, litEval] using H 0 (by omega)
      · have := H (v + 1) (by omega)
        rwa [show c + 3 * (v + 1) = c + 3 + 3 * v by omega] at this

/-- The cover test: every vertex may take a colour. -/
def np_C (p : List Bool × List Bool) : Bool := CSat.evalCode (ccRed (np_gc p.1)) p.2

theorem np_C_iff (x c : List Bool) : np_C (x, c) = true ↔
    ∀ v < (decodeIS x).2.1, c.getD (0 + 3 * v) false = true ∨
      c.getD (1 + 3 * v) false = true ∨ c.getD (2 + 3 * v) false = true := by
  unfold np_C ccRed
  rw [cc_eval, np_gc_eq, decodeCnf_encodeCnf, np_cov_eval]
  refine forall₂_congr fun v _ => ?_
  rw [show 0 + 3 * v + 1 = 1 + 3 * v by omega, show 0 + 3 * v + 2 = 2 + 3 * v by omega]

theorem np_gc_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits np_gc) := by
  obtain ⟨h2⟩ := absComputable
  have h1 := transducerComputable (id : List Bool → List Bool) np_cδ (fun _ => []) .e0
  exact ⟨compComputableInPolyTime h1 h2⟩

theorem np_C_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool np_C) := by
  obtain ⟨h1⟩ := np_gc_computable
  obtain ⟨h2⟩ := ccRed_computable
  obtain ⟨h3⟩ := CSat.evalComputable
  exact ⟨compComputableInPolyTime
    (pairMapComputableInPolyTime (compComputableInPolyTime h1 h2)) h3⟩

/-! ### The verifier -/

/-- The verifier: the cover test and the three edge tests. -/
def np_V (p : List Bool × List Bool) : Bool :=
  (fun a b : Bool => a && b) (np_C p) ((fun a b : Bool => a && b) (np_E 0 p)
    ((fun a b : Bool => a && b) (np_E 1 p) (np_E 2 p)))

theorem np_V_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool np_V) := by
  obtain ⟨hc⟩ := np_C_computable
  obtain ⟨h0⟩ := np_E_computable 0
  obtain ⟨h1⟩ := np_E_computable 1
  obtain ⟨h2⟩ := np_E_computable 2
  exact ⟨bothComputableInPolyTime (fun a b : Bool => a && b) hc
    (bothComputableInPolyTime (fun a b : Bool => a && b) h0
      (bothComputableInPolyTime (fun a b : Bool => a && b) h1 h2))⟩

/-- The specification of the verifier: `(x, c)` is accepted exactly when
every vertex `v` of the graph coded by `x` has one of the bits `3 v`,
`1 + 3 v`, `2 + 3 v` of `c` set, and for no colour `j < 3` and edge `(u, v)`
are the bits `j + 3 u` and `j + 3 v` of `c` both set. -/
theorem np_V_iff (x c : List Bool) : np_V (x, c) = true ↔
    (∀ v < (decodeIS x).2.1, c.getD (0 + 3 * v) false = true ∨
      c.getD (1 + 3 * v) false = true ∨ c.getD (2 + 3 * v) false = true) ∧
    ∀ j < 3, ∀ e ∈ (decodeIS x).1,
      ¬ (c.getD (j + 3 * e.1) false = true ∧ c.getD (j + 3 * e.2) false = true) := by
  show (np_C (x, c) && (np_E 0 (x, c) && (np_E 1 (x, c) && np_E 2 (x, c)))) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, np_C_iff, np_E_iff, np_E_iff,
    np_E_iff]
  refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h => ⟨h 0 (by omega), h 1 (by omega),
    h 2 (by omega)⟩⟩
  obtain ⟨h0, h1, h2⟩ := h
  interval_cases j
  · exact h0
  · exact h1
  · exact h2

/-- The certificate of a colouring. -/
def np_cert (n : ℕ) (col : ℕ → Fin 3) : List Bool :=
  (List.range (3 * n)).map fun i => decide ((col (i / 3)).val = i % 3)

theorem np_cert_get (n : ℕ) (col : ℕ → Fin 3) (j v : ℕ) (hj : j < 3) :
    (np_cert n col).getD (j + 3 * v) false = true ↔ v < n ∧ (col v).val = j := by
  have h1 : (j + 3 * v) / 3 = v := by omega
  have h2 : (j + 3 * v) % 3 = j := by omega
  unfold np_cert
  by_cases hv : v < n
  · have hlt : j + 3 * v < 3 * n := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp [h1, h2, hv]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp [hv]

theorem np_correct (x : List Bool) :
    x ∈ ThreeColorable ↔ ∃ c : List Bool, c.length ≤ 3 * x.length ∧ np_V (x, c) = true := by
  show Colorable3 (decodeIS x).2.1 (decodeIS x).1 ↔ _
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨np_cert (decodeIS x).2.1 col, ?_, ?_⟩
    · have := vf_decG_le x .e0
      simp only [np_cert, List.length_map, List.length_range]
      exact Nat.mul_le_mul_left 3 this
    · rw [np_V_iff]
      refine ⟨fun v hv => ?_, fun j hj e he h => ?_⟩
      · rw [np_cert_get _ _ 0 v (by omega), np_cert_get _ _ 1 v (by omega),
          np_cert_get _ _ 2 v (by omega)]
        have := (col v).isLt
        omega
      · rw [np_cert_get _ _ j _ hj, np_cert_get _ _ j _ hj] at h
        exact hcol e he h.1.1 h.2.1 (Fin.ext (h.1.2.trans h.2.2.symm))
  · rintro ⟨c, -, hV⟩
    rw [np_V_iff] at hV
    obtain ⟨hc, hE⟩ := hV
    let col : ℕ → Fin 3 := fun v =>
      if c.getD (0 + 3 * v) false = true then 0
      else if c.getD (1 + 3 * v) false = true then 1 else 2
    have hbit : ∀ v < (decodeIS x).2.1, c.getD ((col v).val + 3 * v) false = true := by
      intro v hv
      have h := hc v hv
      show c.getD ((if c.getD (0 + 3 * v) false = true then (0 : Fin 3)
        else if c.getD (1 + 3 * v) false = true then 1 else 2).val + 3 * v) false = true
      split_ifs with a b
      · exact a
      · exact b
      · exact h.resolve_left a |>.resolve_left b
    refine ⟨col, fun e he h1 h2 heq => ?_⟩
    have b1 := hbit e.1 h1
    have b2 := hbit e.2 h2
    rw [heq] at b1
    exact hE _ (col e.2).isLt e he ⟨b1, b2⟩

end TCol

/-- Three-colourability is in NP. -/
theorem inNP_threeColorable : InNP ThreeColorable :=
  ⟨TCol.np_V, Polynomial.C 3 * Polynomial.X, TCol.np_V_computable, fun x => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact TCol.np_correct x⟩

end

/-! ## Part 5. Soundness of the code format, sanity checks and the assembly -/

section

open Turing Computability

namespace TCol

open ISet CnfS

/-! ### Soundness of the code format -/

/-- Soundness of the code format: the code of `(E, n, k)` is in the language
exactly when the graph `(n, E)` has a proper colouring with three colours;
the third component `k` is ignored. -/
theorem encodeIS_mem (E : List (ℕ × ℕ)) (n k : ℕ) :
    encodeIS E n k ∈ ThreeColorable ↔ Colorable3 n E := by
  show Colorable3 (decodeIS (encodeIS E n k)).2.1 (decodeIS (encodeIS E n k)).1 ↔ _
  rw [decodeIS_encodeIS]

/-! ### The semantics is the standard one -/

/-- For an edge list without loops, `Colorable3 n E` says that the simple
graph on `Fin n` whose edges are the listed pairs is 3-colourable in
Mathlib's sense. -/
theorem colorable3_iff_simpleGraph (n : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    Colorable3 n E ↔
      (SimpleGraph.fromRel fun a b : Fin n => (a.val, b.val) ∈ E).Colorable 3 := by
  constructor
  · rintro ⟨col, h⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v : Fin n => col v.val) ?_⟩
    intro a b hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h' | h'
    · exact h _ h' a.2 b.2
    · exact (h _ h' b.2 a.2).symm
  · rintro ⟨C⟩
    refine ⟨fun v => if hv : v < n then C ⟨v, hv⟩ else 0, fun e he h1 h2 => ?_⟩
    simp only [h1, h2, dite_true]
    refine C.valid ?_
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h => hE e he (congrArg Fin.val h), Or.inl he⟩

/-- A loop at a vertex makes the graph non-colourable. -/
theorem not_colorable3_loop {n : ℕ} {E : List (ℕ × ℕ)} {u : ℕ} (hu : (u, u) ∈ E) (h : u < n) :
    ¬ Colorable3 n E := fun ⟨_, hc⟩ => hc _ hu h h rfl

/-- Edges with an endpoint that is not a vertex impose nothing. -/
theorem colorable3_filter (n : ℕ) (E : List (ℕ × ℕ)) :
    Colorable3 n E ↔ Colorable3 n (E.filter fun e => decide (e.1 < n ∧ e.2 < n)) := by
  constructor
  · rintro ⟨col, h⟩
    exact ⟨col, fun e he => h e (List.mem_filter.1 he).1⟩
  · rintro ⟨col, h⟩
    exact ⟨col, fun e he h1 h2 => h e (List.mem_filter.2 ⟨he, by simp [h1, h2]⟩) h1 h2⟩

/-! ### Sanity checks -/

theorem nil_mem_threeColorable : ([] : List Bool) ∈ ThreeColorable :=
  ⟨fun _ => 0, fun _ he => absurd he (by simp [decodeIS, decG])⟩

/-- A triangle is 3-colourable. -/
theorem triangle_mem_threeColorable : encodeIS [(0, 1), (1, 2), (0, 2)] 3 0 ∈ ThreeColorable := by
  rw [encodeIS_mem]
  refine ⟨fun v => if v = 0 then 0 else if v = 1 then 1 else 2, fun e he _ _ => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp

theorem tc_four : ∀ a b c d : Fin 3,
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
  decide

/-- The complete graph on four vertices is not 3-colourable. -/
theorem k4_notMem_threeColorable :
    encodeIS [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 4 0 ∉ ThreeColorable := by
  rw [encodeIS_mem]
  rintro ⟨col, h⟩
  exact tc_four (col 0) (col 1) (col 2) (col 3)
    ⟨h (0, 1) (by simp) (by norm_num) (by norm_num),
      h (0, 2) (by simp) (by norm_num) (by norm_num),
      h (0, 3) (by simp) (by norm_num) (by norm_num),
      h (1, 2) (by simp) (by norm_num) (by norm_num),
      h (1, 3) (by simp) (by norm_num) (by norm_num),
      h (2, 3) (by simp) (by norm_num) (by norm_num)⟩

/-- A loop at a vertex: not 3-colourable. -/
theorem loop_notMem_threeColorable : encodeIS [(0, 0)] 1 0 ∉ ThreeColorable := by
  rw [encodeIS_mem]
  exact not_colorable3_loop (u := 0) (by simp) (by norm_num)

/-- A loop at a number that is not a vertex is ignored. -/
theorem outOfRange_mem_threeColorable : encodeIS [(0, 0)] 0 0 ∈ ThreeColorable := by
  rw [encodeIS_mem]
  exact ⟨fun _ => 0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem threeColorable_ne_zero : ThreeColorable ≠ (0 : Language Bool) := fun h => by
  have := nil_mem_threeColorable
  rw [h] at this
  exact this

theorem threeColorable_ne_top : ThreeColorable ≠ (⊤ : Language Bool) := fun h =>
  k4_notMem_threeColorable (h ▸ trivial)

/-! ### The reduction from 3-SAT -/

theorem tcRed_mem (w : List Bool) : w ∈ ThreeSat ↔ tcRed w ∈ ThreeColorable := by
  obtain ⟨J, hJ, e⟩ := tcRed_spec w
  rw [e, encodeIS_mem, graph_correct w.length (decodeCnf w) J (decode_var_lt w) hJ]
  rfl

end TCol

theorem threeSat_reducible_threeColorable : PolyTimeReducible ThreeSat ThreeColorable :=
  ⟨TCol.tcRed, TCol.tcRed_computable, TCol.tcRed_mem⟩

theorem npHard_threeColorable : NPHard ThreeColorable :=
  fun A hA => polyTimeReducible_trans (threeSat_npComplete.2 A hA) threeSat_reducible_threeColorable

/-- Three-colourability is NP-complete. -/
theorem threeColorable_npComplete : NPComplete ThreeColorable :=
  ⟨inNP_threeColorable, npHard_threeColorable⟩

theorem pEqNP_iff_inP_threeColorable : PEqNP ↔ InP ThreeColorable :=
  pEqNP_iff_npComplete_inP threeColorable_npComplete

end

#print axioms inNP_threeColorable
#print axioms threeSat_reducible_threeColorable
#print axioms npHard_threeColorable
#print axioms threeColorable_npComplete
#print axioms pEqNP_iff_inP_threeColorable
#print axioms TCol.graph_correct
#print axioms TCol.tcRed_spec
#print axioms TCol.tcRed_computable
#print axioms TCol.tcRed_mem
#print axioms TCol.np_V_iff
#print axioms TCol.np_V_computable
#print axioms TCol.np_correct
#print axioms TCol.encodeIS_mem
#print axioms TCol.colorable3_iff_simpleGraph
#print axioms TCol.colorable3_filter
#print axioms TCol.triangle_mem_threeColorable
#print axioms TCol.k4_notMem_threeColorable
#print axioms TCol.loop_notMem_threeColorable
#print axioms TCol.threeColorable_ne_zero
#print axioms TCol.threeColorable_ne_top
#print axioms TCol.not_colorable3_loop
#print axioms TCol.nil_mem_threeColorable
#print axioms TCol.outOfRange_mem_threeColorable

end PvsNpCertificates
