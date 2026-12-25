module

public import PvsNpCertificates.CnfSat
public import PvsNpCertificates.LeftToSolveR1
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
NP-completeness of INDEPENDENT SET, for the classes of `Statement.lean`:

    theorem inNP_independentSet : InNP IndependentSet
    theorem threeSat_reducible_independentSet : PolyTimeReducible ThreeSat IndependentSet
    theorem npHard_independentSet : NPHard IndependentSet
    theorem independentSet_npComplete : NPComplete IndependentSet
    theorem pEqNP_iff_inP_independentSet : PEqNP ↔ InP IndependentSet

All five are proved unconditionally in this file, on top of
`threeSat_npComplete` (`CnfSat.lean`). Every stage is complete: the semantics
and soundness of the code format, the graph-theoretic correctness of the
reduction, the reduction as a polynomial-time machine, and membership in NP.
Nothing is conditional. This is classical material (Karp 1972). Nothing here
bears on whether P = NP. CLIQUE and VERTEX COVER are not treated in this
file; they are formalized as languages, with the same code, in `Clique.lean`
and `VertexCover.lean`. About them this file proves only the complement
relation between independent sets and vertex covers, as a statement about
finite sets
(`ISet.hasIndepSet_iff_vertexCover`).

## The language

Semantic objects (`namespace ISet`). A graph is a number `n` of vertices,
named `0, …, n - 1`, and a list `E : List (ℕ × ℕ)` of edges.

    def IsIndep (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
      (∀ v ∈ S, v < n) ∧ ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)
    def HasIndepSet (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Prop :=
      ∃ S : Finset ℕ, IsIndep n E S ∧ k ≤ S.card

Code format. All numbers are written in unary.

* An edge `(u, v)` is coded as `true`, `true ^ u`, `false`, `true ^ v`,
  `false`.
* An instance `(E, n, k)` is coded as the codes of its edges, `false`,
  `true ^ n`, `false`, `true ^ k` (`encodeIS`). The edge list comes first and
  the number of vertices after it.

The decoder `decodeIS` is a total function on bitstrings and
`decodeIS (encodeIS E n k) = (E, n, k)` (`ISet.decodeIS_encodeIS`).

    def IndependentSet : Language Bool :=
      {w | ISet.HasIndepSet (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}

Soundness with respect to the semantics: for every `E`, `n`, `k`,
`encodeIS E n k ∈ IndependentSet ↔ HasIndepSet n E k` (`ISet.encodeIS_mem`).

Conventions a reader must know.

* Repeated edges are allowed and an edge is unordered in effect: `(u, v)`
  and `(v, u)` impose the same condition.
* A loop `(u, u)` forbids its vertex `u` (`ISet.isIndep_loop`); this is the
  usual meaning of independence in a graph with loops. For a list without
  loops, `IsIndep` is independence in Mathlib's sense in the simple graph
  whose edges are the listed pairs (`ISet.isIndep_iff_simpleGraph`).
* An edge with an endpoint `≥ n` is permitted in a code and imposes no
  condition, because an independent set only contains vertices `< n`.
* Membership of an ill-formed string is membership of the instance that the
  total decoder returns. If the string ends inside the edge list, the
  unfinished edge is dropped and `n = k = 0`, so the string is in the
  language; in particular the empty string is (`ISet.nil_mem_independentSet`).
  If it ends inside the run for `n`, then `k = 0`. Whatever follows a `false`
  after the run for `k` is ignored.
* Because numbers are unary, a code can be longer than a binary code of the
  same graph by a factor of order `n / log n`, and `k` is given in unary. The
  binary variant is not formalized.

## Outline of the proof

1. The graph of a formula (Part 2, no machines). For a formula `f` and a
   bound `L` on its variable indices the graph has, for each variable
   `x < L`, the vertices `2 x` ("`x` is true") and `2 x + 1` ("`x` is
   false") joined by an edge, and one vertex for each of the first three
   literals of each clause, numbered consecutively from `2 L`; the vertices
   of a clause are pairwise joined, and the vertex of a literal is joined to
   the variable vertex that contradicts it (`ISet.confV`). The target is
   `L +` the number of clauses `+` the number of clauses with more than
   three literals. `ISet.graph_correct`: this graph has an independent set of
   the target size exactly when every clause has at most three literals and
   `f` is satisfiable. Edges whose first endpoint is not a vertex may be
   added freely. This is the variable-gadget form of the classical
   reduction; the form with an edge between every pair of complementary
   occurrences would need all pairs of occurrences to be compared.
2. The reduction (Part 3). The code `w` is padded with `|w|` marks
   (`Universal.padPoly`). A finite-state transducer emits, per mark, the
   instructions for one variable gadget, and then reads the formula code as
   `CnfS.toks` does, emitting instructions for the edges of each literal; the
   counter machine of `CnfSat.lean` (`CnfS.absF`, `CnfS.absComputable`)
   writes the unary vertex numbers, the number of vertices and the target.
   `ISet.isRed_spec` identifies the output with the code of the graph of
   `decodeCnf w` with `L = |w|`, plus edges at vertices `≥ n` coming from
   the literals of an unclosed final clause, which `decodeCnf` drops. No new
   machine is written.
3. Membership in NP (Part 4). No new machine is written either. A
   certificate `c` is a bit-vector marking the chosen vertices. The verifier
   is the conjunction (`bothComputableInPolyTime`) of three tests: no edge
   has both endpoints marked, which is the value on `c` of the circuit that
   `CnfS.ccRed` builds for the formula with one clause `¬ x_u ∨ ¬ x_v` per
   edge (`CnfS.cc_eval`, `CSat.evalComputable`); no mark at a position
   `≥ n`; and at least `k` marks. The last two compare two unary quantities
   in lockstep with the zip machine `LTSRone.zipComputable`, after a
   transducer and before a scan (`anyComputableInPolyTime`).
4. Assembly (Part 5): decoding inverts encoding, the bridge to Mathlib's
   simple graphs, sanity checks and the theorems.

Design alternatives that were rejected: the reduction with conflict edges
between complementary occurrences (quadratically many comparisons of
unbounded indices, not a transducer); a code with the number of vertices
before the edge list (the reduction would need it before it is known);
membership in NP by a formula with a cardinality constraint (a counter
circuit with long-range wiring) or by a hand-written evaluator machine.
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. Graphs, their codes and the language -/

section

open Turing Computability

namespace ISet

/-! ### Semantics -/

/-- `S` is an independent set of the graph with vertices `0, …, n - 1` and
edge list `E`: every element of `S` is a vertex and no edge has both of its
endpoints in `S`. -/
def IsIndep (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
  (∀ v ∈ S, v < n) ∧ ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S)

/-- The graph `(n, E)` has an independent set with at least `k` vertices. -/
def HasIndepSet (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ S : Finset ℕ, IsIndep n E S ∧ k ≤ S.card

/-! ### The code format -/

/-- The code of an edge `(u, v)`: `true`, `true ^ u`, `false`, `true ^ v`,
`false`. -/
def encEdge (e : ℕ × ℕ) : List Bool :=
  true :: (List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false]))

/-- The code of an instance: the codes of the edges, `false`, the number of
vertices in unary, `false`, the target size in unary. -/
def encodeIS (E : List (ℕ × ℕ)) (n k : ℕ) : List Bool :=
  E.flatMap encEdge ++ false :: (List.replicate n true ++ false :: List.replicate k true)

/-- The state of the edge reader: at an edge boundary, inside the first
endpoint, inside the second endpoint. -/
inductive DMode
  | e0
  | eu (u : ℕ)
  | ev (u v : ℕ)

/-- The target size: the number of leading `true`s. -/
def decK : List Bool → ℕ
  | true :: w => decK w + 1
  | _ => 0

/-- The number of vertices (the leading `true`s) and, after the first
`false`, the target size. -/
def decN : List Bool → ℕ × ℕ
  | [] => (0, 0)
  | true :: w => ((decN w).1 + 1, (decN w).2)
  | false :: w => (0, decK w)

/-- The total decoder, started in a given state of the edge reader. The
result is (edge list, number of vertices, target size). -/
def decG : DMode → List Bool → List (ℕ × ℕ) × ℕ × ℕ
  | _, [] => ([], 0, 0)
  | .e0, false :: w => ([], decN w)
  | .e0, true :: w => decG (.eu 0) w
  | .eu u, true :: w => decG (.eu (u + 1)) w
  | .eu u, false :: w => decG (.ev u 0) w
  | .ev u v, true :: w => decG (.ev u (v + 1)) w
  | .ev u v, false :: w => ((u, v) :: (decG .e0 w).1, (decG .e0 w).2)

/-- The total decoder: (edge list, number of vertices, target size). -/
def decodeIS (w : List Bool) : List (ℕ × ℕ) × ℕ × ℕ := decG .e0 w

end ISet

/-- Independent Set: the bitstrings whose decoded instance `(E, n, k)` has an
independent set with at least `k` vertices. -/
def IndependentSet : Language Bool :=
  {w | ISet.HasIndepSet (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}

namespace ISet

open CnfS

/-! ### The graph of a formula -/

/-- The vertex in the variable gadget that conflicts with the literal `l`:
variable `x` has the two vertices `2 x` ("`x` is true") and `2 x + 1`
("`x` is false"). -/
def confV (l : Lit) : ℕ := 2 * l.2 + (if l.1 then 1 else 0)

/-- The edges contributed by the literal `l` in position `i` of a clause
whose first occurrence vertex is `b`. Only the first three literals of a
clause get a vertex. -/
def litE (b : ℕ) : ℕ → Lit → List (ℕ × ℕ)
  | 0, l => [(b, confV l)]
  | 1, l => [(b + 1, confV l), (b + 1, b)]
  | 2, l => [(b + 2, confV l), (b + 2, b), (b + 2, b + 1)]
  | _, _ => []

/-- The edges of the literals of a clause from position `i` on. -/
def clE (b : ℕ) : ℕ → Clause → List (ℕ × ℕ)
  | _, [] => []
  | i, l :: c => litE b i l ++ clE b (i + 1) c

/-- The clause edges of a formula whose first occurrence vertex is `b`. -/
def cnfE (b : ℕ) : Cnf → List (ℕ × ℕ)
  | [] => []
  | c :: f => clE b 0 c ++ cnfE (b + min c.length 3) f

/-- The number of occurrence vertices of a formula. -/
def cnfV : Cnf → ℕ
  | [] => 0
  | c :: f => min c.length 3 + cnfV f

/-- The number of clauses with more than three literals. -/
def wideN : Cnf → ℕ
  | [] => 0
  | c :: f => (if 3 < c.length then 1 else 0) + wideN f

/-- The edges of the variable gadgets for the variables below `L`. -/
def pairE (L : ℕ) : List (ℕ × ℕ) := (List.range L).map fun v => (2 * v, 2 * v + 1)

end ISet

end

/-! ## Part 2. Correctness of the graph of a formula (no machines) -/

section

open Turing Computability

namespace ISet

open CnfS

/-! ### Upper bound and extraction -/

theorem ga_clause_bound (S : Finset ℕ) (b : ℕ) (c : Clause)
    (hE : ∀ e ∈ clE b 0 c, ¬ (e.1 ∈ S ∧ e.2 ∈ S)) :
    (∀ u ∈ S, ∀ v ∈ S, b ≤ u → u < b + min c.length 3 → b ≤ v → v < b + min c.length 3 →
      u = v) ∧
    (∀ u ∈ S, b ≤ u → u < b + min c.length 3 → ∃ l ∈ c, confV l ∉ S) := by
  match c, hE with
  | [], _ =>
    refine ⟨fun u _ v _ h1 h2 _ _ => ?_, fun u _ h1 h2 => ?_⟩ <;>
      simp only [List.length_nil] at h2 <;> omega
  | [l0], hE =>
    have h0 : ¬ (b ∈ S ∧ confV l0 ∈ S) := hE (b, confV l0) (by simp [clE, litE])
    refine ⟨fun u _ v _ h1 h2 h3 h4 => ?_, fun u hu h1 h2 => ?_⟩
    · simp only [List.length_cons, List.length_nil] at h2 h4
      omega
    · simp only [List.length_cons, List.length_nil] at h2
      rw [(by omega : u = b)] at hu
      exact ⟨l0, by simp, fun h => h0 ⟨hu, h⟩⟩
  | [l0, l1], hE =>
    have h0 : ¬ (b ∈ S ∧ confV l0 ∈ S) := hE (b, confV l0) (by simp [clE, litE])
    have h1' : ¬ (b + 1 ∈ S ∧ confV l1 ∈ S) := hE (b + 1, confV l1) (by simp [clE, litE])
    have h10 : ¬ (b + 1 ∈ S ∧ b ∈ S) := hE (b + 1, b) (by simp [clE, litE])
    refine ⟨fun u hu v hv h1 h2 h3 h4 => ?_, fun u hu h1 h2 => ?_⟩
    · simp only [List.length_cons, List.length_nil] at h2 h4
      rcases (by omega : u = b ∨ u = b + 1) with h | h <;>
        rcases (by omega : v = b ∨ v = b + 1) with h' | h' <;>
        first
          | omega
          | (rw [h] at hu; rw [h'] at hv; exact absurd (And.intro hu hv) (by assumption))
          | (rw [h] at hu; rw [h'] at hv; exact absurd (And.intro hv hu) (by assumption))
    · simp only [List.length_cons, List.length_nil] at h2
      rcases (by omega : u = b ∨ u = b + 1) with h | h <;> rw [h] at hu
      · exact ⟨l0, by simp, fun h => h0 ⟨hu, h⟩⟩
      · exact ⟨l1, by simp, fun h => h1' ⟨hu, h⟩⟩
  | l0 :: l1 :: l2 :: r, hE =>
    have h0 : ¬ (b ∈ S ∧ confV l0 ∈ S) := hE (b, confV l0) (by simp [clE, litE])
    have h1' : ¬ (b + 1 ∈ S ∧ confV l1 ∈ S) := hE (b + 1, confV l1) (by simp [clE, litE])
    have h10 : ¬ (b + 1 ∈ S ∧ b ∈ S) := hE (b + 1, b) (by simp [clE, litE])
    have h2' : ¬ (b + 2 ∈ S ∧ confV l2 ∈ S) := hE (b + 2, confV l2) (by simp [clE, litE])
    have h20 : ¬ (b + 2 ∈ S ∧ b ∈ S) := hE (b + 2, b) (by simp [clE, litE])
    have h21 : ¬ (b + 2 ∈ S ∧ b + 1 ∈ S) := hE (b + 2, b + 1) (by simp [clE, litE])
    refine ⟨fun u hu v hv h1 h2 h3 h4 => ?_, fun u hu h1 h2 => ?_⟩
    · simp only [List.length_cons] at h2 h4
      rcases (by omega : u = b ∨ u = b + 1 ∨ u = b + 2) with h | h | h <;>
        rcases (by omega : v = b ∨ v = b + 1 ∨ v = b + 2) with h' | h' | h' <;>
        first
          | omega
          | (rw [h] at hu; rw [h'] at hv; exact absurd (And.intro hu hv) (by assumption))
          | (rw [h] at hu; rw [h'] at hv; exact absurd (And.intro hv hu) (by assumption))
    · simp only [List.length_cons] at h2
      rcases (by omega : u = b ∨ u = b + 1 ∨ u = b + 2) with h | h | h <;> rw [h] at hu
      · exact ⟨l0, by simp, fun h => h0 ⟨hu, h⟩⟩
      · exact ⟨l1, by simp, fun h => h1' ⟨hu, h⟩⟩
      · exact ⟨l2, by simp, fun h => h2' ⟨hu, h⟩⟩

theorem ga_cnf_bound (S : Finset ℕ) : ∀ (f : Cnf) (b : ℕ),
    (∀ e ∈ cnfE b f, ¬ (e.1 ∈ S ∧ e.2 ∈ S)) →
    (S.filter (fun v => b ≤ v ∧ v < b + cnfV f)).card ≤ f.length ∧
    (f.length ≤ (S.filter (fun v => b ≤ v ∧ v < b + cnfV f)).card →
      ∀ c ∈ f, ∃ l ∈ c, confV l ∉ S)
  | [], b, _ => by simp [cnfV]
  | c :: f, b, hE => by
    obtain ⟨h1, h2⟩ := ga_clause_bound S b c (fun e he => hE e (by simp [cnfE, he]))
    obtain ⟨i1, i2⟩ := ga_cnf_bound S f (b + min c.length 3)
      (fun e he => hE e (by simp [cnfE, he]))
    have hm : cnfV (c :: f) = min c.length 3 + cnfV f := rfl
    rw [hm]
    generalize min c.length 3 = m at h1 h2 i1 i2 ⊢
    have hsplit : S.filter (fun v => b ≤ v ∧ v < b + (m + cnfV f)) =
        S.filter (fun v => b ≤ v ∧ v < b + m) ∪
        S.filter (fun v => b + m ≤ v ∧ v < b + m + cnfV f) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_union]
      rw [← and_or_left]
      exact and_congr_right fun _ => by omega
    have hfirst : (S.filter (fun v => b ≤ v ∧ v < b + m)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv => ?_
      simp only [Finset.mem_filter] at hu hv
      exact h1 u hu.1 v hv.1 hu.2.1 hu.2.2 hv.2.1 hv.2.2
    have hle := Finset.card_union_le (S.filter (fun v => b ≤ v ∧ v < b + m))
      (S.filter (fun v => b + m ≤ v ∧ v < b + m + cnfV f))
    rw [hsplit, List.length_cons]
    refine ⟨by omega, fun hge c' hc' => ?_⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · have hpos : 0 < (S.filter (fun v => b ≤ v ∧ v < b + m)).card := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter] at hu
      exact h2 u hu.1 hu.2.1 hu.2.2
    · exact i2 (by omega) c' hc'

theorem ga_gadget_bound (S : Finset ℕ) (L : ℕ)
    (hE : ∀ x < L, ¬ (2 * x ∈ S ∧ 2 * x + 1 ∈ S)) :
    (S.filter (fun v => v < 2 * L)).card ≤ L ∧
    (L ≤ (S.filter (fun v => v < 2 * L)).card → ∀ x < L, 2 * x ∈ S ∨ 2 * x + 1 ∈ S) := by
  have hinj : Set.InjOn (fun v : ℕ => v / 2) (S.filter (fun v => v < 2 * L) : Set ℕ) := by
    intro u hu v hv huv
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
    dsimp only at huv
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have e1 : u = 2 * (u / 2) := by omega
      have e2 : v = 2 * (u / 2) + 1 := by omega
      exact hE (u / 2) (by omega) ⟨e1 ▸ hu.1, e2 ▸ hv.1⟩
    · have e1 : v = 2 * (u / 2) := by omega
      have e2 : u = 2 * (u / 2) + 1 := by omega
      exact hE (u / 2) (by omega) ⟨e1 ▸ hv.1, e2 ▸ hu.1⟩
  have himg : (S.filter (fun v => v < 2 * L)).image (fun v : ℕ => v / 2) ⊆ Finset.range L := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    simp only [Finset.mem_range]
    omega
  have hc := Finset.card_image_of_injOn hinj
  have hle := Finset.card_le_card himg
  rw [hc, Finset.card_range] at hle
  refine ⟨hle, fun hge x hx => ?_⟩
  have heq := Finset.eq_of_subset_of_card_le himg (by rw [hc, Finset.card_range]; exact hge)
  have hxm : x ∈ (S.filter (fun v => v < 2 * L)).image (fun v : ℕ => v / 2) := by
    rw [heq]; exact Finset.mem_range.mpr hx
  simp only [Finset.mem_image, Finset.mem_filter] at hxm
  obtain ⟨v, hv, rfl⟩ := hxm
  rcases (by omega : v = 2 * (v / 2) ∨ v = 2 * (v / 2) + 1) with h | h
  · exact Or.inl (h ▸ hv.1)
  · exact Or.inr (h ▸ hv.1)

theorem ga_wide_zero : ∀ f : Cnf, wideN f = 0 ↔ ∀ c ∈ f, c.length ≤ 3
  | [] => by simp [wideN]
  | c :: f => by
    have := ga_wide_zero f
    simp only [wideN, List.mem_cons, forall_eq_or_imp, ← this]
    split_ifs <;> omega

/-! ### The witness -/

theorem ga_clause_wit (σ : ℕ → Bool) (b : ℕ) (c : Clause) (h3 : c.length ≤ 3)
    (hc : clauseEval σ c = true) :
    c.findIdx (litEval σ) < min c.length 3 ∧
    ∀ e ∈ clE b 0 c, (b ≤ e.1 ∧ e.1 < b + min c.length 3) ∧
      (e.1 = b + c.findIdx (litEval σ) →
        (∃ l, e.2 = confV l ∧ litEval σ l = true ∧ l ∈ c) ∨
        (b ≤ e.2 ∧ e.2 < b + c.findIdx (litEval σ))) := by
  rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, r⟩⟩⟩⟩
  · simp [clauseEval] at hc
  · have h0 : litEval σ l0 = true := by simpa [clauseEval] using hc
    have hl : [l0].length = 1 := rfl
    rw [hl]
    have hi : List.findIdx (litEval σ) [l0] = 0 := by simp [List.findIdx_cons, h0]
    rw [hi]
    refine ⟨by omega, fun e he => ?_⟩
    simp only [clE, litE, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl
    dsimp only
    exact ⟨⟨by omega, by omega⟩, fun _ => Or.inl ⟨_, rfl, by assumption, by simp⟩⟩
  · have hc' : litEval σ l0 = true ∨ litEval σ l1 = true := by simpa [clauseEval] using hc
    have hl : [l0, l1].length = 2 := rfl
    rw [hl]
    by_cases h0 : litEval σ l0 = true
    · have hi : List.findIdx (litEval σ) [l0, l1] = 0 := by simp [List.findIdx_cons, h0]
      rw [hi]
      refine ⟨by omega, fun e he => ?_⟩
      simp only [clE, litE, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      all_goals dsimp only
      all_goals first
        | exact ⟨⟨by omega, by omega⟩, fun h => absurd h (by omega)⟩
        | exact ⟨⟨by omega, by omega⟩, fun _ => Or.inl ⟨_, rfl, by assumption, by simp⟩⟩
    · have h1 : litEval σ l1 = true := hc'.resolve_left h0
      have hi : List.findIdx (litEval σ) [l0, l1] = 1 := by simp [List.findIdx_cons, h0, h1]
      rw [hi]
      refine ⟨by omega, fun e he => ?_⟩
      simp only [clE, litE, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      all_goals dsimp only
      all_goals first
        | exact ⟨⟨by omega, by omega⟩, fun h => absurd h (by omega)⟩
        | exact ⟨⟨by omega, by omega⟩, fun _ => Or.inl ⟨_, rfl, by assumption, by simp⟩⟩
        | exact ⟨⟨by omega, by omega⟩, fun _ => Or.inr ⟨by omega, by omega⟩⟩
  · have hc' : litEval σ l0 = true ∨ litEval σ l1 = true ∨ litEval σ l2 = true := by
      simpa [clauseEval] using hc
    have hl : [l0, l1, l2].length = 3 := rfl
    rw [hl]
    by_cases h0 : litEval σ l0 = true
    · have hi : List.findIdx (litEval σ) [l0, l1, l2] = 0 := by simp [List.findIdx_cons, h0]
      rw [hi]
      refine ⟨by omega, fun e he => ?_⟩
      simp only [clE, litE, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | (rfl | rfl) | rfl | rfl | rfl
      all_goals dsimp only
      all_goals first
        | exact ⟨⟨by omega, by omega⟩, fun h => absurd h (by omega)⟩
        | exact ⟨⟨by omega, by omega⟩, fun _ => Or.inl ⟨_, rfl, by assumption, by simp⟩⟩
    · by_cases h1 : litEval σ l1 = true
      · have hi : List.findIdx (litEval σ) [l0, l1, l2] = 1 := by simp [List.findIdx_cons, h0, h1]
        rw [hi]
        refine ⟨by omega, fun e he => ?_⟩
        simp only [clE, litE, List.append_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | (rfl | rfl) | rfl | rfl | rfl
        all_goals dsimp only
        all_goals first
          | exact ⟨⟨by omega, by omega⟩, fun h => absurd h (by omega)⟩
          | exact ⟨⟨by omega, by omega⟩, fun _ => Or.inl ⟨_, rfl, by assumption, by simp⟩⟩
          | exact ⟨⟨by omega, by omega⟩, fun _ => Or.inr ⟨by omega, by omega⟩⟩
      · have h2 : litEval σ l2 = true := (hc'.resolve_left h0).resolve_left h1
        have hi : List.findIdx (litEval σ) [l0, l1, l2] = 2 := by simp [List.findIdx_cons, h0, h1, h2]
        rw [hi]
        refine ⟨by omega, fun e he => ?_⟩
        simp only [clE, litE, List.append_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | (rfl | rfl) | rfl | rfl | rfl
        all_goals dsimp only
        all_goals first
          | exact ⟨⟨by omega, by omega⟩, fun h => absurd h (by omega)⟩
          | exact ⟨⟨by omega, by omega⟩, fun _ => Or.inl ⟨_, rfl, by assumption, by simp⟩⟩
          | exact ⟨⟨by omega, by omega⟩, fun _ => Or.inr ⟨by omega, by omega⟩⟩
  · simp only [List.length_cons] at h3
    omega

/-- The occurrence vertices chosen by the assignment `σ`: for each clause, the
vertex of its first true literal. -/
def ga_occ (σ : ℕ → Bool) : ℕ → Cnf → Finset ℕ
  | _, [] => ∅
  | b, c :: f => insert (b + c.findIdx (litEval σ)) (ga_occ σ (b + min c.length 3) f)

theorem ga_occ_spec (σ : ℕ → Bool) : ∀ (f : Cnf) (b : ℕ),
    (∀ c ∈ f, c.length ≤ 3) → cnfEval σ f = true →
    (∀ v ∈ ga_occ σ b f, b ≤ v ∧ v < b + cnfV f) ∧ (ga_occ σ b f).card = f.length ∧
    (∀ e ∈ cnfE b f, (b ≤ e.1 ∧ e.1 < b + cnfV f) ∧
      (e.1 ∈ ga_occ σ b f →
        (∃ l, e.2 = confV l ∧ litEval σ l = true ∧ ∃ c ∈ f, l ∈ c) ∨
        (b ≤ e.2 ∧ e.2 ∉ ga_occ σ b f)))
  | [], b, _, _ => by simp [ga_occ, cnfE]
  | c :: f, b, h3, hs => by
    have hs' : clauseEval σ c = true ∧ cnfEval σ f = true := by
      simpa [cnfEval] using hs
    obtain ⟨hi, hcl⟩ := ga_clause_wit σ b c (h3 c (by simp)) hs'.1
    obtain ⟨t1, t2, t3⟩ := ga_occ_spec σ f (b + min c.length 3)
      (fun c' hc' => h3 c' (by simp [hc'])) hs'.2
    have hm : cnfV (c :: f) = min c.length 3 + cnfV f := rfl
    have ho : ga_occ σ b (c :: f) =
        insert (b + c.findIdx (litEval σ)) (ga_occ σ (b + min c.length 3) f) := rfl
    have hce : cnfE b (c :: f) = clE b 0 c ++ cnfE (b + min c.length 3) f := rfl
    rw [hm, ho, hce]
    generalize min c.length 3 = m at hi hcl t1 t2 t3 ⊢
    generalize c.findIdx (litEval σ) = i at hi hcl ⊢
    generalize ga_occ σ (b + m) f = T at t1 t2 t3 ⊢
    have hnot : ∀ v, v < b + m → v ∉ T := fun v hv hvT => by
      have := t1 v hvT
      omega
    refine ⟨fun v hv => ?_, ?_, fun e he => ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · omega
      · have := t1 v hv
        omega
    · rw [Finset.card_insert_of_notMem (hnot _ (by omega)), t2, List.length_cons]
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨hr, hx⟩ := hcl e he
        refine ⟨by omega, fun h1 => ?_⟩
        rcases Finset.mem_insert.mp h1 with h1 | h1
        · rcases hx h1 with ⟨l, e1, e2, e3⟩ | ⟨e1, e2⟩
          · exact Or.inl ⟨l, e1, e2, c, by simp, e3⟩
          · refine Or.inr ⟨e1, fun h => ?_⟩
            rcases Finset.mem_insert.mp h with h | h
            · omega
            · exact hnot _ (by omega) h
        · exact absurd h1 (hnot _ hr.2)
      · obtain ⟨hr, hx⟩ := t3 e he
        refine ⟨by omega, fun h1 => ?_⟩
        rcases Finset.mem_insert.mp h1 with h1 | h1
        · omega
        · rcases hx h1 with ⟨l, e1, e2, c', e3, e4⟩ | ⟨e1, e2⟩
          · exact Or.inl ⟨l, e1, e2, c', by simp [e3], e4⟩
          · refine Or.inr ⟨by omega, fun h => ?_⟩
            rcases Finset.mem_insert.mp h with h | h
            · omega
            · exact e2 h

/-! ### The main theorem -/

theorem graph_correct (L : ℕ) (f : CnfS.Cnf) (J : List (ℕ × ℕ))
    (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L)
    (hJ : ∀ e ∈ J, 2 * L + cnfV f ≤ e.1) :
    HasIndepSet (2 * L + cnfV f) (pairE L ++ (cnfE (2 * L) f ++ J)) (L + f.length + wideN f) ↔
      (∀ c ∈ f, c.length ≤ 3) ∧ CnfS.Satisfiable f := by
  constructor
  · rintro ⟨S, ⟨hlt, hE⟩, hk⟩
    obtain ⟨g1, g2⟩ := ga_gadget_bound S L (fun x hx => hE (2 * x, 2 * x + 1)
      (List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩)))
    obtain ⟨c1, c2⟩ := ga_cnf_bound S f (2 * L) (fun e he => hE e
      (List.mem_append_right _ (List.mem_append_left _ he)))
    have hS : S = S.filter (fun v => v < 2 * L) ∪
        S.filter (fun v => 2 * L ≤ v ∧ v < 2 * L + cnfV f) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
      have := hlt v h
      by_cases h' : v < 2 * L
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, by omega, this⟩
    have hle := Finset.card_union_le (S.filter (fun v => v < 2 * L))
      (S.filter (fun v => 2 * L ≤ v ∧ v < 2 * L + cnfV f))
    rw [← hS] at hle
    refine ⟨(ga_wide_zero f).mp (by omega), fun x => decide (2 * x ∈ S), ?_⟩
    have g3 := g2 (by omega)
    have c3 := c2 (by omega)
    simp only [cnfEval, List.all_eq_true, clauseEval, List.any_eq_true]
    intro c hc
    obtain ⟨l, hl, hnl⟩ := c3 c hc
    refine ⟨l, hl, ?_⟩
    have hx := hv c hc l hl
    have hg := g3 l.2 hx
    obtain ⟨s, x⟩ := l
    cases s
    · have : 2 * x ∉ S := by simpa [confV] using hnl
      simp [litEval, this]
    · have : 2 * x + 1 ∉ S := by simpa [confV] using hnl
      have h2 : 2 * x ∈ S := hg.resolve_right this
      simp [litEval, h2]
  · rintro ⟨h3, σ, hσ⟩
    obtain ⟨t1, t2, t3⟩ := ga_occ_spec σ f (2 * L) h3 hσ
    have hinj : Function.Injective (fun x : ℕ => 2 * x + if σ x then 0 else 1) := by
      intro x y hxy
      dsimp only at hxy
      split_ifs at hxy <;> omega
    have hG : ∀ v ∈ (Finset.range L).image (fun x : ℕ => 2 * x + if σ x then 0 else 1),
        v < 2 * L ∧ v = 2 * (v / 2) + if σ (v / 2) then 0 else 1 := by
      intro v hv'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv'
      have hx' := Finset.mem_range.mp hx
      have hd : (2 * x + if σ x then 0 else 1) / 2 = x := by split_ifs <;> omega
      rw [hd]
      refine ⟨?_, rfl⟩
      split_ifs <;> omega
    have hdisj : Disjoint ((Finset.range L).image (fun x : ℕ => 2 * x + if σ x then 0 else 1))
        (ga_occ σ (2 * L) f) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have := (hG v h1).1
      have := (t1 v h2).1
      omega
    refine ⟨(Finset.range L).image (fun x : ℕ => 2 * x + if σ x then 0 else 1) ∪
      ga_occ σ (2 * L) f, ⟨fun v hv' => ?_, fun e he => ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp hv' with h | h
      · have := (hG v h).1
        omega
      · exact (t1 v h).2
    · rintro ⟨m1, m2⟩
      rcases List.mem_append.mp he with he | he
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        have hx' := List.mem_range.mp hx
        dsimp only at m1 m2
        rcases Finset.mem_union.mp m1 with h1 | h1
        · rcases Finset.mem_union.mp m2 with h2 | h2
          · have a1 := (hG _ h1).2
            have a2 := (hG _ h2).2
            have d1 : (2 * x) / 2 = x := by omega
            have d2 : (2 * x + 1) / 2 = x := by omega
            rw [d1] at a1
            rw [d2] at a2
            split_ifs at a1 a2 <;> omega
          · have := (t1 _ h2).1
            omega
        · have := (t1 _ h1).1
          omega
      · rcases List.mem_append.mp he with he | he
        · obtain ⟨hr, hx⟩ := t3 e he
          have m1' : e.1 ∈ ga_occ σ (2 * L) f := by
            rcases Finset.mem_union.mp m1 with h1 | h1
            · have := (hG _ h1).1
              omega
            · exact h1
          rcases hx m1' with ⟨l, e1, e2, c, e3, e4⟩ | ⟨e1, e2⟩
          · have hlL := hv c e3 l e4
            rw [e1] at m2
            rcases Finset.mem_union.mp m2 with h2 | h2
            · have a := (hG _ h2).2
              obtain ⟨s, x⟩ := l
              have hσx : σ x = s := by simpa [litEval] using e2
              cases s
              · have d : confV (false, x) = 2 * x := by simp [confV]
                rw [d, (by omega : 2 * x / 2 = x), hσx] at a
                simp at a
              · have d : confV (true, x) = 2 * x + 1 := by simp [confV]
                rw [d, (by omega : (2 * x + 1) / 2 = x), hσx] at a
                simp at a
            · have := (t1 _ h2).1
              have hc : confV l < 2 * L := by
                unfold confV
                split_ifs <;> omega
              omega
          · rcases Finset.mem_union.mp m2 with h2 | h2
            · have := (hG _ h2).1
              omega
            · exact e2 h2
        · have := hJ e he
          rcases Finset.mem_union.mp m1 with h1 | h1
          · have := (hG _ h1).1
            omega
          · have := (t1 _ h1).2
            omega
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
        Finset.card_range, t2, (ga_wide_zero f).mpr h3]
      omega

end ISet

end

/-! ## Part 3. The transducer writes the code of the graph of a formula -/

section

open Turing Computability

namespace ISet

open CnfS

/-! ### The transducer from formula codes to graph codes -/

/-- States: the tokeniser mode (`none` = token, `some false` = sign,
`some true` = inside a unary index) and the number of literals of the current
clause read so far, capped at `4`. -/
abbrev IsSt : Type := Option Bool × Fin 5

/-- Instructions for one variable gadget. -/
def isPad : List AbsI :=
  [.lit true, .emitC, .lit false, .emitC, .lit true, .lit false, .tick, .tick, .tick, .down]

/-- Instructions at the start of the literal in position `i`. -/
def isLitStart (i : ℕ) : List AbsI :=
  if i < 3 then [.lit true, .emitC] ++ (List.replicate i (.lit true) ++ [.lit false]) else []

/-- Instructions at the end of the literal in position `i`. -/
def isLitEnd : ℕ → List AbsI
  | 0 => [.lit false]
  | 1 => [.lit false, .lit true, .emitC, .lit true, .lit false, .emitC, .lit false]
  | 2 => [.lit false, .lit true, .emitC, .lit true, .lit true, .lit false, .emitC, .lit false,
      .lit true, .emitC, .lit true, .lit true, .lit false, .emitC, .lit true, .lit false]
  | _ => []

/-- Instructions at the end of a clause with `i` literals (capped at `4`). -/
def isClose (i : ℕ) : List AbsI :=
  List.replicate (min i 3) .tick ++ (.tick :: .down :: (if i = 4 then [.tick, .down] else []))

/-- The transition function. -/
def isδ : IsSt → Option Bool → IsSt × List AbsI
  | s, none => (s, isPad)
  | (none, i), some false => ((none, 0), isClose i.val)
  | (none, i), some true => ((some false, i), isLitStart i.val)
  | (some false, i), some s =>
    ((some true, i), if i.val < 3 then (if s = true then [.lit true] else []) else [])
  | (some true, i), some true =>
    ((some true, i), if i.val < 3 then [.lit true, .lit true] else [])
  | (some true, i), some false => ((none, Fin.ofNat 5 (min (i.val + 1) 4)), isLitEnd i.val)

/-- The end-of-input output. -/
def isFin : IsSt → List AbsI
  | (none, _) => [.lit false, .emitC, .lit false, .emitT]
  | (some _, i) =>
    (if i.val < 3 then [.lit false] else []) ++ [.lit false, .emitC, .lit false, .emitT]

/-- The start state. -/
def isStart : IsSt := (none, 0)

/-- The reduction from formula codes to graph codes. -/
def isRed (w : List Bool) : List Bool :=
  absF (Universal.trRun isδ isFin isStart (List.replicate w.length none ++ w.map some)) 0 0

/-! ### Auxiliary notions for the stream identity -/

/-- The transducer mode of a tokeniser mode. -/
def isMd : Mode → Option Bool
  | .tok => none
  | .sign => some false
  | .run _ _ => some true

/-- The capped literal counter. -/
def isIx (n : ℕ) : Fin 5 := Fin.ofNat 5 (min n 4)

/-- The part of the current edge that has already been written. -/
def isPre : Mode → ℕ → ℕ → List Bool
  | .tok, _, _ => []
  | .sign, i, b => if i < 3 then true :: (List.replicate (b + i) true ++ [false]) else []
  | .run s k, i, b =>
    if i < 3 then
      true :: (List.replicate (b + i) true ++
        false :: List.replicate (2 * k + if s = true then 1 else 0) true)
    else []

theorem is_ix_val (n : ℕ) : (isIx n).val = min n 4 := by
  show min n 4 % 5 = min n 4
  omega

theorem is_ix_succ (n : ℕ) : Fin.ofNat 5 (min ((isIx n).val + 1) 4) = isIx (n + 1) := by
  rw [is_ix_val]
  show Fin.ofNat 5 _ = Fin.ofNat 5 _
  congr 1
  omega

theorem is_ix_lt (n : ℕ) : (isIx n).val < 3 ↔ n < 3 := by
  rw [is_ix_val]
  omega

theorem is_rep (b i : ℕ) (X : List Bool) :
    List.replicate (b + i) true ++ X = List.replicate b true ++ (List.replicate i true ++ X) := by
  rw [← List.replicate_append_replicate, List.append_assoc]

theorem is_abs_lits (n : ℕ) (x : Bool) (r : List AbsI) (c t : ℕ) :
    absF (List.replicate n (.lit x) ++ r) c t = List.replicate n x ++ absF r c t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show x :: absF (List.replicate n (.lit x) ++ r) c t = _
    rw [ih]
    rfl

theorem is_abs_ticks (n : ℕ) (r : List AbsI) (c t : ℕ) :
    absF (List.replicate n .tick ++ r) c t = absF r (c + n) t := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show absF (List.replicate n .tick ++ r) (c + 1) t = _
    rw [ih]
    congr 1
    omega

theorem is_abs_pad (r : List AbsI) (v : ℕ) :
    absF (isPad ++ r) (2 * v) v = encEdge (2 * v, 2 * v + 1) ++ absF r (2 * (v + 1)) (v + 1) := by
  show true :: (List.replicate (2 * v) true ++ false :: (List.replicate (2 * v) true ++
    true :: false :: absF r (2 * v + 2) (v + 1))) = _
  simp [encEdge, List.replicate_succ', Nat.mul_add]

theorem is_abs_close (n : ℕ) (r : List AbsI) (b t : ℕ) :
    absF (isClose (min n 4) ++ r) b t =
      absF r (b + min n 3) (t + 1 + if 3 < n then 1 else 0) := by
  unfold isClose
  rw [List.append_assoc, is_abs_ticks]
  have e : min (min n 4) 3 = min n 3 := by omega
  rw [e]
  by_cases h : 3 < n
  · have e4 : min n 4 = 4 := by omega
    simp only [e4, h, ite_true]
    rfl
  · have e4 : min n 4 ≠ 4 := by omega
    simp only [e4, h, ite_false]
    rfl

theorem is_abs_start (n : ℕ) (r : List AbsI) (b t : ℕ) :
    absF (isLitStart (min n 4) ++ r) b t = isPre .sign n b ++ absF r b t := by
  by_cases h : n < 3
  · have e : min n 4 = n := by omega
    rw [e]
    simp only [isLitStart, isPre, h, ite_true, List.append_assoc]
    show true :: (List.replicate b true ++ absF (List.replicate n (.lit true) ++ _) b t) = _
    rw [is_abs_lits]
    simp [is_rep, absF]
  · have e : ¬ min n 4 < 3 := by omega
    simp [isLitStart, isPre, h, e]

theorem is_abs_sign (n : ℕ) (s : Bool) (r : List AbsI) (b t : ℕ) :
    isPre .sign n b ++
        absF ((if min n 4 < 3 then (if s = true then [.lit true] else []) else []) ++ r) b t =
      isPre (.run s 0) n b ++ absF r b t := by
  by_cases h : n < 3
  · have e : min n 4 < 3 := by omega
    cases s <;> simp [isPre, h, e, absF]
  · have e : ¬ min n 4 < 3 := by omega
    simp [isPre, h, e]

theorem is_abs_run (n : ℕ) (s : Bool) (k : ℕ) (r : List AbsI) (b t : ℕ) :
    isPre (.run s k) n b ++
        absF ((if min n 4 < 3 then [.lit true, .lit true] else []) ++ r) b t =
      isPre (.run s (k + 1)) n b ++ absF r b t := by
  by_cases h : n < 3
  · have e : min n 4 < 3 := by omega
    have e2 : ∀ c : ℕ, 2 * (k + 1) + c = (2 * k + c) + 2 := fun c => by omega
    simp [isPre, h, e, absF, e2, List.replicate_succ']
  · have e : ¬ min n 4 < 3 := by omega
    simp [isPre, h, e]

theorem is_abs_litEnd (n : ℕ) (s : Bool) (k : ℕ) (r : List AbsI) (b t : ℕ) :
    isPre (.run s k) n b ++ absF (isLitEnd (min n 4) ++ r) b t =
      (litE b n (s, k)).flatMap encEdge ++ absF r b t := by
  match n with
  | 0 => simp [isPre, isLitEnd, litE, encEdge, confV, absF]
  | 1 => simp [isPre, isLitEnd, litE, encEdge, confV, absF, List.replicate_succ']
  | 2 => simp [isPre, isLitEnd, litE, encEdge, confV, absF, List.replicate_succ']
  | n + 3 =>
    have e : min (n + 3) 4 = 3 ∨ min (n + 3) 4 = 4 := by omega
    rcases e with e | e <;> rw [e] <;> simp [isPre, isLitEnd, litE]

theorem is_abs_fin (m : Mode) (n b t : ℕ) :
    ∃ J : List (ℕ × ℕ), (∀ e ∈ J, b ≤ e.1) ∧
      isPre m n b ++ absF (isFin (isMd m, isIx n)) b t =
        J.flatMap encEdge ++ false :: (List.replicate b true ++ false :: List.replicate t true) := by
  cases m with
  | tok => exact ⟨[], by simp, by simp [isPre, isFin, isMd, absF]⟩
  | sign =>
    by_cases h : n < 3
    · have e := (is_ix_lt n).2 h
      exact ⟨[(b + n, 0)], by simp, by simp [isPre, isFin, isMd, absF, h, e, encEdge]⟩
    · have e : ¬ (isIx n).val < 3 := fun h' => h ((is_ix_lt n).1 h')
      exact ⟨[], by simp, by simp [isPre, isFin, isMd, absF, h, e]⟩
  | run s k =>
    by_cases h : n < 3
    · have e := (is_ix_lt n).2 h
      exact ⟨[(b + n, 2 * k + if s = true then 1 else 0)], by simp,
        by simp [isPre, isFin, isMd, absF, h, e, encEdge]⟩
    · have e : ¬ (isIx n).val < 3 := fun h' => h ((is_ix_lt n).1 h')
      exact ⟨[], by simp, by simp [isPre, isFin, isMd, absF, h, e]⟩

/-! ### Facts on the edge lists -/

theorem is_litE_ge (b i : ℕ) (l : Lit) (e : ℕ × ℕ) (h : e ∈ litE b i l) : b ≤ e.1 := by
  match i with
  | 0 => simp [litE] at h; subst h; simp
  | 1 => simp [litE] at h; rcases h with rfl | rfl <;> simp
  | 2 => simp [litE] at h; rcases h with rfl | rfl | rfl <;> simp
  | n + 3 => simp [litE] at h

theorem is_clE_ge (b : ℕ) (c : Clause) : ∀ (i : ℕ) (e : ℕ × ℕ), e ∈ clE b i c → b ≤ e.1 := by
  induction c with
  | nil => intro i e h; simp [clE] at h
  | cons l c ih =>
    intro i e h
    rcases List.mem_append.1 h with h | h
    · exact is_litE_ge b i l e h
    · exact ih _ e h

theorem is_clE_snoc (b : ℕ) (c : Clause) (x : Lit) : ∀ i : ℕ,
    clE b i (c ++ [x]) = clE b i c ++ litE b (i + c.length) x := by
  induction c with
  | nil => intro i; simp [clE]
  | cons l c ih =>
    intro i
    show litE b i l ++ clE b (i + 1) (c ++ [x]) = (litE b i l ++ clE b (i + 1) c) ++ _
    rw [ih, List.append_assoc]
    have e : i + 1 + c.length = i + (l :: c).length := by simp; omega
    rw [e]

theorem is_enc_append (E E' : List (ℕ × ℕ)) (n k : ℕ) :
    encodeIS (E ++ E') n k = E.flatMap encEdge ++ encodeIS E' n k := by
  simp [encodeIS, List.flatMap_append]

/-! ### The stream identity -/

theorem is_stream (w : List Bool) : ∀ (m : Mode) (cur : Clause) (b t : ℕ),
    ∃ J : List (ℕ × ℕ), (∀ e ∈ J, b + cnfV (grp cur (toks m w)) ≤ e.1) ∧
      (clE b 0 cur).flatMap encEdge ++ (isPre m cur.length b ++
          absF (Universal.trRun isδ isFin (isMd m, isIx cur.length) (w.map some)) b t) =
        encodeIS (cnfE b (grp cur (toks m w)) ++ J) (b + cnfV (grp cur (toks m w)))
          (t + (grp cur (toks m w)).length + wideN (grp cur (toks m w))) := by
  induction w with
  | nil =>
    intro m cur b t
    have e : grp cur (toks m []) = [] := by cases m <;> rfl
    obtain ⟨J, hJ, h⟩ := is_abs_fin m cur.length b t
    refine ⟨clE b 0 cur ++ J, ?_, ?_⟩
    · intro x hx
      rw [e]
      rcases List.mem_append.1 hx with hx | hx
      · exact is_clE_ge b cur 0 x hx
      · exact hJ x hx
    · rw [e]
      show _ ++ (_ ++ absF (isFin (isMd m, isIx cur.length)) b t) = _
      rw [h]
      simp [encodeIS, cnfE, cnfV, wideN, List.flatMap_append]
  | cons a w ih =>
    intro m cur b t
    cases m with
    | tok =>
      cases a with
      | false =>
        obtain ⟨J, hJ, h⟩ := ih .tok [] (b + min cur.length 3)
          (t + 1 + if 3 < cur.length then 1 else 0)
        have e : grp cur (toks .tok (false :: w)) = cur :: grp [] (toks .tok w) := rfl
        refine ⟨J, ?_, ?_⟩
        · rw [e]
          intro x hx
          have := hJ x hx
          simp only [cnfV]
          omega
        · rw [e]
          show _ ++ (_ ++ absF (isClose (isIx cur.length).val ++
            Universal.trRun isδ isFin (none, 0) (w.map some)) b t) = _
          rw [is_ix_val, is_abs_close]
          have h' : absF (Universal.trRun isδ isFin (none, 0) (w.map some))
              (b + min cur.length 3) (t + 1 + if 3 < cur.length then 1 else 0) = _ := h
          rw [h']
          show _ = encodeIS ((clE b 0 cur ++ cnfE (b + min cur.length 3) _) ++ J) _ _
          rw [List.append_assoc, is_enc_append]
          simp only [isPre, List.nil_append, cnfV, wideN, List.length_cons]
          have e2 : t + ((grp [] (toks .tok w)).length + 1) +
              ((if 3 < cur.length then 1 else 0) + wideN (grp [] (toks .tok w))) =
              (t + 1 + if 3 < cur.length then 1 else 0) + (grp [] (toks .tok w)).length +
                wideN (grp [] (toks .tok w)) := by omega
          rw [e2, ← Nat.add_assoc, is_enc_append, is_enc_append]
      | true =>
        obtain ⟨J, hJ, h⟩ := ih .sign cur b t
        refine ⟨J, hJ, ?_⟩
        show _ ++ (_ ++ absF (isLitStart (isIx cur.length).val ++
          Universal.trRun isδ isFin (some false, isIx cur.length) (w.map some)) b t) = _
        rw [is_ix_val, is_abs_start]
        exact h
    | sign =>
      obtain ⟨J, hJ, h⟩ := ih (.run a 0) cur b t
      rw [cc_toks_sign]
      refine ⟨J, hJ, ?_⟩
      have key : absF (Universal.trRun isδ isFin (isMd .sign, isIx cur.length)
          ((a :: w).map some)) b t = absF ((if (isIx cur.length).val < 3 then
            (if a = true then [.lit true] else []) else []) ++
          Universal.trRun isδ isFin (some true, isIx cur.length) (w.map some)) b t := by
        cases a <;> rfl
      rw [key, is_ix_val, is_abs_sign]
      exact h
    | run s k =>
      cases a with
      | true =>
        obtain ⟨J, hJ, h⟩ := ih (.run s (k + 1)) cur b t
        refine ⟨J, hJ, ?_⟩
        show _ ++ (_ ++ absF ((if (isIx cur.length).val < 3 then
            [.lit true, .lit true] else []) ++
          Universal.trRun isδ isFin (some true, isIx cur.length) (w.map some)) b t) = _
        rw [is_ix_val, is_abs_run]
        exact h
      | false =>
        obtain ⟨J, hJ, h⟩ := ih .tok (cur ++ [(s, k)]) b t
        have e : grp cur (toks (.run s k) (false :: w)) =
          grp (cur ++ [(s, k)]) (toks .tok w) := rfl
        rw [e]
        refine ⟨J, hJ, ?_⟩
        show _ ++ (_ ++ absF (isLitEnd (isIx cur.length).val ++
          Universal.trRun isδ isFin
            (none, Fin.ofNat 5 (min ((isIx cur.length).val + 1) 4)) (w.map some)) b t) = _
        rw [is_ix_succ, is_ix_val, is_abs_litEnd, ← h, is_clE_snoc, List.flatMap_append,
          List.append_assoc, Nat.zero_add, List.length_append]
        rfl

theorem is_pre (j : ℕ) : ∀ l : List (Option Bool),
    absF (Universal.trRun isδ isFin isStart (List.replicate j none ++ l)) 0 0 =
      (pairE j).flatMap encEdge ++ absF (Universal.trRun isδ isFin isStart l) (2 * j) j := by
  induction j with
  | zero => intro l; rfl
  | succ j ih =>
    intro l
    have e : List.replicate (j + 1) (none : Option Bool) ++ l =
        List.replicate j none ++ (none :: l) := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [e, ih]
    show _ ++ absF (isPad ++ Universal.trRun isδ isFin isStart l) (2 * j) j = _
    rw [is_abs_pad]
    simp [pairE, List.range_succ, List.flatMap_append]

theorem isRed_spec (w : List Bool) :
    ∃ J : List (ℕ × ℕ), (∀ e ∈ J, 2 * w.length + cnfV (decodeCnf w) ≤ e.1) ∧
      isRed w = encodeIS (pairE w.length ++ (cnfE (2 * w.length) (decodeCnf w) ++ J))
        (2 * w.length + cnfV (decodeCnf w))
        (w.length + (decodeCnf w).length + wideN (decodeCnf w)) := by
  obtain ⟨J, hJ, h⟩ := is_stream w .tok [] (2 * w.length) w.length
  refine ⟨J, hJ, ?_⟩
  rw [is_enc_append]
  show absF _ 0 0 = _
  rw [is_pre]
  congr 1

theorem isRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits isRed) := by
  obtain ⟨h0⟩ := Universal.padPoly Bool Polynomial.X
  obtain ⟨h2⟩ := absComputable
  have h1 := Universal.transducerComputable (id : List (Option Bool) → List (Option Bool))
    isδ isFin isStart
  have h := compComputableInPolyTime (compComputableInPolyTime h0 h1) h2
  refine CSat.computable_congr h fun w => ?_
  simp [isRed]

end ISet

end

/-! ## Part 4. Membership in NP -/

section

open Turing Computability

namespace ISet

open CnfS Universal LTSRone

/-! ### Membership of Independent Set in NP -/

/-- The finite shadow of the decoder: edge boundary, first endpoint, second
endpoint, the run of the number of vertices, the run of the target size,
done. -/
inductive VfQ
  | e0
  | eu
  | ev
  | nn
  | kk
  | dn
  deriving DecidableEq

instance vf_fintype : Fintype VfQ :=
  ⟨{.e0, .eu, .ev, .nn, .kk, .dn}, fun x => by cases x <;> simp⟩

/-- The next state of the shadow decoder. -/
def vf_next : VfQ → Bool → VfQ
  | .e0, true => .eu
  | .e0, false => .nn
  | .eu, true => .eu
  | .eu, false => .ev
  | .ev, true => .ev
  | .ev, false => .e0
  | .nn, true => .nn
  | .nn, false => .kk
  | .kk, true => .kk
  | .kk, false => .dn
  | .dn, _ => .dn

/-- The shadow of a decoder state. -/
def vf_sh : DMode → VfQ
  | .e0 => .e0
  | .eu _ => .eu
  | .ev _ _ => .ev

/-! ### The edge-to-clause transducer -/

/-- The output of the edge-to-clause transducer. -/
def vf_eOut : VfQ → Bool → List Bool
  | .e0, true => [true, false]
  | .eu, true => [true]
  | .eu, false => [false, true, false]
  | .ev, true => [true]
  | .ev, false => [false, false]
  | _, _ => []

/-- The edge-to-clause transducer. -/
def vf_eδ (s : VfQ) (a : Bool) : VfQ × List Bool := (vf_next s a, vf_eOut s a)

/-- The code of the formula with one clause `¬ u ∨ ¬ v` for each edge. -/
def vf_g (x : List Bool) : List Bool := trRun vf_eδ (fun _ => []) .e0 x

/-- The clause of an edge. -/
def vf_cl (e : ℕ × ℕ) : Clause := [(false, e.1), (false, e.2)]

theorem vf_e_nn (x : List Bool) : trRun vf_eδ (fun _ => []) .nn x = [] ∧
    trRun vf_eδ (fun _ => []) .kk x = [] ∧ trRun vf_eδ (fun _ => []) .dn x = [] := by
  induction x with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a x ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases a
    · exact ⟨h2, h3, h3⟩
    · exact ⟨h1, h2, h3⟩

theorem vf_e_run (x : List Bool) :
    grp [] (toks .tok (trRun vf_eδ (fun _ => []) .e0 x)) = (decG .e0 x).1.map vf_cl ∧
    (∀ u, grp [] (toks (.run false u) (trRun vf_eδ (fun _ => []) .eu x)) =
      (decG (.eu u) x).1.map vf_cl) ∧
    (∀ u v, grp [(false, u)] (toks (.run false v) (trRun vf_eδ (fun _ => []) .ev x)) =
      (decG (.ev u v) x).1.map vf_cl) := by
  induction x with
  | nil => exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  | cons a x ih =>
    obtain ⟨h0, hu, hv⟩ := ih
    cases a with
    | false =>
      refine ⟨?_, fun u => ?_, fun u v => ?_⟩
      · show grp [] (toks .tok ([] ++ trRun vf_eδ (fun _ => []) .nn x)) = _
        rw [(vf_e_nn x).1]
        rfl
      · show grp [] (toks (.run false u)
          ([false, true, false] ++ trRun vf_eδ (fun _ => []) .ev x)) = _
        exact hv u 0
      · show grp [(false, u)] (toks (.run false v)
          ([false, false] ++ trRun vf_eδ (fun _ => []) .e0 x)) = _
        show [(false, u), (false, v)] ::
          grp [] (toks .tok (trRun vf_eδ (fun _ => []) .e0 x)) = _
        rw [h0]
        rfl
    | true =>
      refine ⟨?_, fun u => ?_, fun u v => ?_⟩
      · show grp [] (toks .tok ([true, false] ++ trRun vf_eδ (fun _ => []) .eu x)) = _
        exact hu 0
      · exact hu (u + 1)
      · exact hv u (v + 1)

theorem vf_g_decode (x : List Bool) : decodeCnf (vf_g x) = (decodeIS x).1.map vf_cl :=
  (vf_e_run x).1

/-- The first test: no edge has both endpoints marked. -/
def vf_V1 (p : List Bool × List Bool) : Bool := CSat.evalCode (ccRed (vf_g p.1)) p.2

theorem vf_V1_eq (x c : List Bool) :
    vf_V1 (x, c) = cnfEval (fun v => c.getD v false) ((decodeIS x).1.map vf_cl) := by
  unfold vf_V1 ccRed
  rw [cc_eval, vf_g_decode]

theorem vf_V1_iff (x c : List Bool) : vf_V1 (x, c) = true ↔
    ∀ e ∈ (decodeIS x).1, ¬ (c.getD e.1 false = true ∧ c.getD e.2 false = true) := by
  rw [vf_V1_eq]
  simp only [cnfEval, List.all_map, List.all_eq_true, Function.comp]
  refine forall₂_congr fun e _ => ?_
  have key : ∀ a b : Bool, ((a == false) || ((b == false) || false)) = true ↔
      ¬ (a = true ∧ b = true) := by decide
  exact key _ _

theorem vf_g_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits vf_g) :=
  ⟨transducerComputable (id : List Bool → List Bool) vf_eδ (fun _ => []) .e0⟩

theorem vf_V1_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool vf_V1) := by
  obtain ⟨h1⟩ := vf_g_computable
  obtain ⟨h2⟩ := ccRed_computable
  obtain ⟨h3⟩ := CSat.evalComputable
  exact ⟨compComputableInPolyTime
    (pairMapComputableInPolyTime (compComputableInPolyTime h1 h2)) h3⟩

/-! ### The transducers on pairs -/

section Pair

variable {B : Type} (on ok : List B) (oc : Bool → List B)

/-- The output of a pair transducer: `on` for every `true` of the run of the
number of vertices, `ok` for every `true` of the run of the target size,
`oc b` for the certificate bit `b`. -/
def vf_pOut : VfQ → Bool ⊕ Bool → List B
  | .nn, .inl true => on
  | .kk, .inl true => ok
  | _, .inl _ => []
  | _, .inr b => oc b

/-- A pair transducer. -/
def vf_pδ (s : VfQ) (a : Bool ⊕ Bool) : VfQ × List B :=
  (a.elim (vf_next s) (fun _ => s), vf_pOut on ok oc s a)

theorem vf_p_cert (c : List Bool) (s : VfQ) :
    trRun (vf_pδ on ok oc) (fun _ => []) s (c.map Sum.inr) = c.flatMap oc := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    show vf_pOut on ok oc s (.inr b) ++ trRun (vf_pδ on ok oc) (fun _ => []) s (c.map Sum.inr) = _
    rw [ih]
    cases s <;> rfl

theorem vf_p_dn (c x : List Bool) :
    trRun (vf_pδ on ok oc) (fun _ => []) .dn (x.map Sum.inl ++ c.map Sum.inr) =
      c.flatMap oc := by
  induction x with
  | nil => exact vf_p_cert on ok oc c _
  | cons a x ih => cases a <;> exact ih

theorem vf_p_kk (c x : List Bool) :
    trRun (vf_pδ on ok oc) (fun _ => []) .kk (x.map Sum.inl ++ c.map Sum.inr) =
      (List.replicate (decK x) ok).flatten ++ c.flatMap oc := by
  induction x with
  | nil => exact vf_p_cert on ok oc c _
  | cons a x ih =>
    cases a with
    | false => exact vf_p_dn on ok oc c x
    | true =>
      show ok ++ trRun (vf_pδ on ok oc) (fun _ => []) .kk (x.map Sum.inl ++ c.map Sum.inr) = _
      rw [ih]
      simp [decK, List.replicate_succ]

theorem vf_p_nn (c x : List Bool) :
    trRun (vf_pδ on ok oc) (fun _ => []) .nn (x.map Sum.inl ++ c.map Sum.inr) =
      (List.replicate (decN x).1 on).flatten ++
        ((List.replicate (decN x).2 ok).flatten ++ c.flatMap oc) := by
  induction x with
  | nil => exact vf_p_cert on ok oc c _
  | cons a x ih =>
    cases a with
    | false => exact vf_p_kk on ok oc c x
    | true =>
      show on ++ trRun (vf_pδ on ok oc) (fun _ => []) .nn (x.map Sum.inl ++ c.map Sum.inr) = _
      rw [ih]
      simp [decN, List.replicate_succ]

theorem vf_p_run (c x : List Bool) : ∀ m : DMode,
    trRun (vf_pδ on ok oc) (fun _ => []) (vf_sh m) (x.map Sum.inl ++ c.map Sum.inr) =
      (List.replicate (decG m x).2.1 on).flatten ++
        ((List.replicate (decG m x).2.2 ok).flatten ++ c.flatMap oc) := by
  induction x with
  | nil => intro m; exact vf_p_cert on ok oc c _
  | cons a x ih =>
    intro m
    cases m with
    | e0 =>
      cases a with
      | false => exact vf_p_nn on ok oc c x
      | true => exact ih (.eu 0)
    | eu u =>
      cases a with
      | false => exact ih (.ev u 0)
      | true => exact ih (.eu (u + 1))
    | ev u v =>
      cases a with
      | false => exact ih .e0
      | true => exact ih (.ev u (v + 1))

end Pair

/-! ### The second test: no mark at a position that is not a vertex -/

/-- The transducer of the second test: `none` for every vertex, `some b` for
the certificate bit `b`. -/
def vf_aδ : VfQ → Bool ⊕ Bool → VfQ × List (Option Bool) :=
  vf_pδ [none] [] (fun b => [some b])

/-- A certificate bit `true` that is paired with no vertex. -/
def vf_badA : Option (Option Bool) × Option (Option Bool) → Bool
  | (none, some (some true)) => true
  | _ => false

/-- The second test, as computed: `true` when the test fails. -/
def vf_A (p : List Bool × List Bool) : Bool :=
  (zipFun Option.isNone (trRun vf_aδ (fun _ => []) .e0 (encodePair p))).any vf_badA

theorem vf_zipA_nil (c : List Bool) :
    (zipPad ([] : List (Option Bool)) (c.map some)).any vf_badA = c.any id := by
  induction c with
  | nil => simp [zipPad]
  | cons b c ih =>
    rw [List.map_cons, zipPad, List.any_cons, ih]
    cases b <;> rfl

theorem vf_zipA (n : ℕ) : ∀ c : List Bool,
    (zipPad (List.replicate n (none : Option Bool)) (c.map some)).any vf_badA =
      (c.drop n).any id := by
  induction n with
  | zero => intro c; exact vf_zipA_nil c
  | succ n ih =>
    intro c
    cases c with
    | nil =>
      have h := ih []
      rw [List.map_nil] at h
      rw [List.replicate_succ, List.map_nil, zipPad, List.any_cons, h]
      simp [vf_badA]
    | cons b c =>
      rw [List.replicate_succ, List.map_cons, zipPad, List.any_cons, ih c]
      rfl

theorem vf_flat (c : List Bool) : c.flatMap (fun b => [some b]) = c.map some := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [ih]

theorem vf_A_eq (x c : List Bool) : vf_A (x, c) = (c.drop (decodeIS x).2.1).any id := by
  have h := vf_p_run [(none : Option Bool)] [] (fun b => [some b]) c x .e0
  have e : (List.replicate (decG .e0 x).2.1 [(none : Option Bool)]).flatten ++
      ((List.replicate (decG .e0 x).2.2 ([] : List (Option Bool))).flatten ++
        c.flatMap (fun b => [some b])) =
      List.replicate (decodeIS x).2.1 none ++ c.map some := by
    rw [vf_flat]
    simp [decodeIS]
  rw [e] at h
  show (zipFun Option.isNone (trRun (vf_pδ [(none : Option Bool)] [] (fun b => [some b]))
    (fun _ => []) (vf_sh .e0) (x.map Sum.inl ++ c.map Sum.inr))).any vf_badA = _
  rw [h, zipFun, List.any_reverse, ← vf_zipA]
  congr 2
  · simp [List.filter_append, List.filter_map, Function.comp_def]
  · simp [List.filter_append, List.filter_map, Function.comp_def]

theorem vf_A_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool vf_A) :=
  ptComp (ptComp ⟨transducerComputable encodePair vf_aδ (fun _ => []) .e0⟩
    (zipComputable (none : Option Bool) Option.isNone))
    ⟨anyComputableInPolyTime
      (id : List (Option (Option Bool) × Option (Option Bool)) → _) vf_badA⟩

/-! ### The third test: enough marks -/

/-- The transducer of the third test: `false` for every unit of the target
size, `true` for every marked position. -/
def vf_bδ : VfQ → Bool ⊕ Bool → VfQ × List Bool :=
  vf_pδ [] [false] (fun b => if b then [true] else [])

/-- The third test, as computed: `true` when the test fails. -/
def vf_Bf (p : List Bool × List Bool) : Bool :=
  (zipFun id (trRun vf_bδ (fun _ => []) .e0 (encodePair p))).any fun q => q.1.isNone

theorem vf_zipB (a : List Bool) : ∀ b : List Bool,
    ((zipPad a b).any fun q => q.1.isNone) = decide (a.length < b.length) := by
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => simp [zipPad]
    | cons y b => simp [zipPad]
  | cons x a ih =>
    intro b
    cases b with
    | nil => have h := ih []; simp [zipPad] at h ⊢; exact h
    | cons y b => have h := ih b; simp [zipPad] at h ⊢; exact h

theorem vf_marks (c : List Bool) :
    c.flatMap (fun b => if b then [true] else []) = List.replicate (c.count true) true := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    cases b
    · simpa using ih
    · simp [ih, List.replicate_succ]

theorem vf_B_eq (x c : List Bool) :
    vf_Bf (x, c) = decide (c.count true < (decodeIS x).2.2) := by
  have h := vf_p_run ([] : List Bool) [false] (fun b => if b then [true] else []) c x .e0
  have e : (List.replicate (decG .e0 x).2.1 ([] : List Bool)).flatten ++
      ((List.replicate (decG .e0 x).2.2 [false]).flatten ++
        c.flatMap (fun b => if b then [true] else [])) =
      List.replicate (decodeIS x).2.2 false ++ List.replicate (c.count true) true := by
    rw [vf_marks]
    simp [decodeIS]
  rw [e] at h
  show ((zipFun id (trRun (vf_pδ ([] : List Bool) [false] (fun b => if b then [true] else []))
    (fun _ => []) (vf_sh .e0) (x.map Sum.inl ++ c.map Sum.inr))).any fun q => q.1.isNone) = _
  rw [h, zipFun, List.any_reverse, vf_zipB]
  simp [List.filter_append]

theorem vf_B_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool vf_Bf) :=
  ptComp (ptComp ⟨transducerComputable encodePair vf_bδ (fun _ => []) .e0⟩
    (zipComputable false id))
    ⟨anyComputableInPolyTime
      (id : List (Option Bool × Option Bool) → _) fun q => q.1.isNone⟩

/-! ### Decoder facts -/

theorem vf_decN_le (x : List Bool) : (decN x).1 ≤ x.length := by
  induction x with
  | nil => exact Nat.le_refl 0
  | cons a x ih =>
    cases a
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ih

theorem vf_decG_le (x : List Bool) : ∀ m : DMode, (decG m x).2.1 ≤ x.length := by
  induction x with
  | nil => intro m; cases m <;> exact Nat.le_refl 0
  | cons a x ih =>
    intro m
    cases m with
    | e0 =>
      cases a with
      | false => exact (vf_decN_le x).trans (Nat.le_succ _)
      | true => exact (ih (.eu 0)).trans (Nat.le_succ _)
    | eu u =>
      cases a with
      | false => exact (ih (.ev u 0)).trans (Nat.le_succ _)
      | true => exact (ih (.eu (u + 1))).trans (Nat.le_succ _)
    | ev u v =>
      cases a with
      | false => exact (ih .e0).trans (Nat.le_succ _)
      | true => exact (ih (.ev u (v + 1))).trans (Nat.le_succ _)

/-! ### Marked vertices -/

theorem vf_card (c : List Bool) (n : ℕ) :
    ((Finset.range n).filter fun v => c.getD v false = true).card = (c.take n).count true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.take_add_one, List.count_append, ← ih]
    by_cases h : c.getD n false = true
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
      rw [List.getD_eq_getElem?_getD] at h
      cases hc : c[n]? with
      | none => rw [hc] at h; simp at h
      | some b =>
        rw [hc] at h
        have hb : b = true := by simpa using h
        simp [hb]
    · simp only [h]
      rw [List.getD_eq_getElem?_getD] at h
      cases hc : c[n]? with
      | none => simp
      | some b =>
        rw [hc] at h
        have hb : b = false := by simpa using h
        simp [hb]

/-! ### The verifier -/

/-- The verifier. -/
def vf_V (p : List Bool × List Bool) : Bool :=
  (fun a b : Bool => a && b) (vf_V1 p) ((fun a b : Bool => !a && !b) (vf_A p) (vf_Bf p))

theorem vf_V_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool vf_V) := by
  obtain ⟨h1⟩ := vf_V1_computable
  obtain ⟨h2⟩ := vf_A_computable
  obtain ⟨h3⟩ := vf_B_computable
  exact ⟨bothComputableInPolyTime (fun a b : Bool => a && b) h1
    (bothComputableInPolyTime (fun a b : Bool => !a && !b) h2 h3)⟩

theorem vf_V_iff (x c : List Bool) : vf_V (x, c) = true ↔
    (∀ e ∈ (decodeIS x).1, ¬ (c.getD e.1 false = true ∧ c.getD e.2 false = true)) ∧
    (∀ b ∈ c.drop (decodeIS x).2.1, b = false) ∧ (decodeIS x).2.2 ≤ c.count true := by
  show (vf_V1 (x, c) && (!vf_A (x, c) && !vf_Bf (x, c))) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, vf_V1_iff, vf_A_eq, vf_B_eq]
  simp

theorem vf_correct (x : List Bool) :
    x ∈ IndependentSet ↔ ∃ c : List Bool, c.length ≤ x.length ∧ vf_V (x, c) = true := by
  show HasIndepSet (decodeIS x).2.1 (decodeIS x).1 (decodeIS x).2.2 ↔ _
  constructor
  · rintro ⟨S, ⟨hS1, hS2⟩, hk⟩
    have hget : ∀ v, ((List.range (decodeIS x).2.1).map fun v => decide (v ∈ S)).getD v false
        = true ↔ v ∈ S := by
      intro v
      by_cases hv : v < (decodeIS x).2.1
      · simp [List.getD_eq_getElem?_getD, hv]
      · have : v ∉ S := fun h => hv (hS1 v h)
        simp [List.getD_eq_getElem?_getD, hv, this]
    refine ⟨(List.range (decodeIS x).2.1).map fun v => decide (v ∈ S), ?_, ?_⟩
    · rw [List.length_map, List.length_range]
      exact vf_decG_le x .e0
    · rw [vf_V_iff]
      refine ⟨fun e he h => hS2 e he ⟨(hget _).1 h.1, (hget _).1 h.2⟩, ?_, ?_⟩
      · rw [List.drop_of_length_le (by simp)]
        simp
      · have h := vf_card ((List.range (decodeIS x).2.1).map fun v => decide (v ∈ S))
          (decodeIS x).2.1
        rw [List.take_of_length_le (by simp)] at h
        have e : ((Finset.range (decodeIS x).2.1).filter fun v =>
            ((List.range (decodeIS x).2.1).map fun v => decide (v ∈ S)).getD v false = true)
            = S := by
          ext v
          rw [Finset.mem_filter, hget, Finset.mem_range]
          exact ⟨fun h => h.2, fun h => ⟨hS1 v h, h⟩⟩
        rw [e] at h
        rw [← h]
        exact hk
  · rintro ⟨c, -, hV⟩
    rw [vf_V_iff] at hV
    obtain ⟨h1, h2, h3⟩ := hV
    refine ⟨(Finset.range (decodeIS x).2.1).filter fun v => c.getD v false = true,
      ⟨fun v hv => Finset.mem_range.1 (Finset.mem_filter.1 hv).1,
        fun e he h => h1 e he ⟨(Finset.mem_filter.1 h.1).2, (Finset.mem_filter.1 h.2).2⟩⟩, ?_⟩
    rw [vf_card]
    have h0 : (c.drop (decodeIS x).2.1).count true = 0 :=
      List.count_eq_zero.2 fun h => Bool.noConfusion (h2 true h)
    have hc : c.count true = (c.take (decodeIS x).2.1).count true +
        (c.drop (decodeIS x).2.1).count true := by
      rw [← List.count_append, List.take_append_drop]
    omega

end ISet

/-- Independent Set is in NP. -/
theorem inNP_independentSet : InNP IndependentSet :=
  ⟨ISet.vf_V, Polynomial.X, ISet.vf_V_computable, fun x => by
    rw [Polynomial.eval_X]
    exact ISet.vf_correct x⟩

end

/-! ## Part 5. Soundness of the code format, sanity checks and the assembly -/

section

open Turing Computability

namespace ISet

open CnfS

/-! ### Decoding inverts encoding -/

theorem decK_replicate (k : ℕ) : decK (List.replicate k true) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, decK, ih]

theorem decN_replicate (n k : ℕ) :
    decN (List.replicate n true ++ false :: List.replicate k true) = (n, k) := by
  induction n with
  | zero => simp [decN, decK_replicate]
  | succ n ih => simp [List.replicate_succ, decN, ih]

theorem decG_eu_replicate (a : ℕ) (w : List Bool) : ∀ u : ℕ,
    decG (.eu u) (List.replicate a true ++ false :: w) = decG (.ev (u + a) 0) w := by
  induction a with
  | zero => intro u; simp [decG]
  | succ a ih =>
    intro u
    rw [List.replicate_succ, List.cons_append, decG, ih]
    congr 2
    omega

theorem decG_ev_replicate (a u : ℕ) (w : List Bool) : ∀ v : ℕ,
    decG (.ev u v) (List.replicate a true ++ false :: w) =
      ((u, v + a) :: (decG .e0 w).1, (decG .e0 w).2) := by
  induction a with
  | zero => intro v; simp [decG]
  | succ a ih =>
    intro v
    rw [List.replicate_succ, List.cons_append, decG, ih]
    congr 3
    omega

theorem decG_encEdge (e : ℕ × ℕ) (w : List Bool) :
    decG .e0 (encEdge e ++ w) = (e :: (decG .e0 w).1, (decG .e0 w).2) := by
  obtain ⟨u, v⟩ := e
  have h : encEdge (u, v) ++ w =
      true :: (List.replicate u true ++ false :: (List.replicate v true ++ false :: w)) := by
    simp [encEdge]
  rw [h, decG, decG_eu_replicate, decG_ev_replicate]
  simp

/-- The decoder inverts the encoder. -/
theorem decodeIS_encodeIS (E : List (ℕ × ℕ)) (n k : ℕ) : decodeIS (encodeIS E n k) = (E, n, k) := by
  unfold decodeIS encodeIS
  induction E with
  | nil => simp [decG, decN_replicate]
  | cons e E ih =>
    rw [List.flatMap_cons, List.append_assoc, decG_encEdge, ih]

/-- Soundness of the code format: the code of `(E, n, k)` is in the language
exactly when the graph `(n, E)` has an independent set with at least `k`
vertices. -/
theorem encodeIS_mem (E : List (ℕ × ℕ)) (n k : ℕ) :
    encodeIS E n k ∈ IndependentSet ↔ HasIndepSet n E k := by
  show HasIndepSet (decodeIS (encodeIS E n k)).2.1 (decodeIS (encodeIS E n k)).1
    (decodeIS (encodeIS E n k)).2.2 ↔ _
  rw [decodeIS_encodeIS]

/-! ### The semantics is the standard one -/

/-- For a list of edges without loops, `IsIndep` says that `S` is a set of
vertices below `n` which is independent, in Mathlib's sense, in the simple
graph on `ℕ` whose edges are the listed pairs. -/
theorem isIndep_iff_simpleGraph (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ)
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    IsIndep n E S ↔ (∀ v ∈ S, v < n) ∧
      (SimpleGraph.fromRel fun a b : ℕ => (a, b) ∈ E).IsIndepSet (S : Set ℕ) := by
  unfold IsIndep
  refine and_congr_right fun _ => ?_
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h a ha b hb _ hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h' | h'
    · exact h _ h' ⟨ha, hb⟩
    · exact h _ h' ⟨hb, ha⟩
  · intro h e he hS
    have hne := hE e he
    refine h hS.1 hS.2 hne ?_
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl he⟩

/-- A loop forbids its vertex. -/
theorem isIndep_loop {n : ℕ} {E : List (ℕ × ℕ)} {S : Finset ℕ} (h : IsIndep n E S) {u : ℕ}
    (hu : (u, u) ∈ E) : u ∉ S := fun hS => h.2 _ hu ⟨hS, hS⟩

/-- Independent sets and vertex covers are complementary: the graph has an
independent set with at least `k` vertices exactly when some set `C` of
vertices with `C.card + k ≤ n` meets every edge whose endpoints are both
vertices. -/
theorem hasIndepSet_iff_vertexCover (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    HasIndepSet n E k ↔ ∃ C : Finset ℕ, C ⊆ Finset.range n ∧ C.card + k ≤ n ∧
      ∀ e ∈ E, e.1 < n → e.2 < n → e.1 ∈ C ∨ e.2 ∈ C := by
  constructor
  · rintro ⟨S, ⟨hS, hE⟩, hk⟩
    have hsub : S ⊆ Finset.range n := fun v hv => Finset.mem_range.mpr (hS v hv)
    refine ⟨Finset.range n \ S, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    · intro e he h1 h2
      by_contra hc
      rw [not_or] at hc
      simp only [Finset.mem_sdiff, Finset.mem_range, not_and, not_not] at hc
      exact hE e he ⟨hc.1 h1, hc.2 h2⟩
  · rintro ⟨C, hC, hk, hE⟩
    refine ⟨Finset.range n \ C, ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      exact Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1
    · rintro e he ⟨h1, h2⟩
      rw [Finset.mem_sdiff, Finset.mem_range] at h1 h2
      rcases hE e he h1.1 h2.1 with h | h
      · exact h1.2 h
      · exact h2.2 h
    · rw [Finset.card_sdiff_of_subset hC, Finset.card_range]
      omega

/-! ### Sanity checks -/

theorem hasIndepSet_zero (n : ℕ) (E : List (ℕ × ℕ)) : HasIndepSet n E 0 :=
  ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => Finset.notMem_empty _ h.1⟩,
    Nat.zero_le _⟩

theorem nil_mem_independentSet : ([] : List Bool) ∈ IndependentSet := hasIndepSet_zero _ _

/-- A graph has no independent set with more vertices than it has. -/
theorem not_hasIndepSet_of_lt {n k : ℕ} (E : List (ℕ × ℕ)) (h : n < k) : ¬ HasIndepSet n E k := by
  rintro ⟨S, ⟨hS, -⟩, hk⟩
  have hsub : S ⊆ Finset.range n := fun v hv => Finset.mem_range.mpr (hS v hv)
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  omega

/-- A single edge has an independent set of size one and none of size two. -/
theorem edge_mem_independentSet : encodeIS [(0, 1)] 2 1 ∈ IndependentSet := by
  rw [encodeIS_mem]
  refine ⟨{0}, ⟨?_, ?_⟩, ?_⟩ <;> simp

theorem edge_notMem_independentSet : encodeIS [(0, 1)] 2 2 ∉ IndependentSet := by
  rw [encodeIS_mem]
  rintro ⟨S, ⟨hS, hE⟩, hk⟩
  have hsub : S ⊆ {0, 1} := by
    intro v hv
    have := hS v hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard : S = {0, 1} := Finset.eq_of_subset_of_card_le hsub (by simpa using hk)
  exact hE (0, 1) (by simp) (by simp [hcard])

theorem independentSet_ne_zero : IndependentSet ≠ (0 : Language Bool) := fun h => by
  have := nil_mem_independentSet
  rw [h] at this
  exact this

theorem independentSet_ne_top : IndependentSet ≠ (⊤ : Language Bool) := fun h =>
  edge_notMem_independentSet (h ▸ trivial)

/-! ### The reduction from 3-SAT -/

theorem isRed_mem (w : List Bool) : w ∈ ThreeSat ↔ isRed w ∈ IndependentSet := by
  obtain ⟨J, hJ, e⟩ := isRed_spec w
  rw [e, encodeIS_mem, graph_correct w.length (decodeCnf w) J (decode_var_lt w) hJ]
  rfl

end ISet

theorem threeSat_reducible_independentSet : PolyTimeReducible ThreeSat IndependentSet :=
  ⟨ISet.isRed, ISet.isRed_computable, ISet.isRed_mem⟩

theorem npHard_independentSet : NPHard IndependentSet :=
  fun A hA => polyTimeReducible_trans (threeSat_npComplete.2 A hA) threeSat_reducible_independentSet

theorem independentSet_npComplete : NPComplete IndependentSet :=
  ⟨inNP_independentSet, npHard_independentSet⟩

theorem pEqNP_iff_inP_independentSet : PEqNP ↔ InP IndependentSet :=
  pEqNP_iff_npComplete_inP independentSet_npComplete

end

#print axioms inNP_independentSet
#print axioms threeSat_reducible_independentSet
#print axioms npHard_independentSet
#print axioms independentSet_npComplete
#print axioms pEqNP_iff_inP_independentSet
#print axioms ISet.graph_correct
#print axioms ISet.isRed_spec
#print axioms ISet.decodeIS_encodeIS
#print axioms ISet.encodeIS_mem
#print axioms ISet.isIndep_iff_simpleGraph
#print axioms ISet.hasIndepSet_iff_vertexCover
#print axioms ISet.independentSet_ne_zero
#print axioms ISet.independentSet_ne_top
#print axioms ISet.isRed_mem
#print axioms ISet.isRed_computable
#print axioms ISet.vf_correct
#print axioms ISet.vf_V_iff
#print axioms ISet.nil_mem_independentSet
#print axioms ISet.isIndep_loop

end PvsNpCertificates
