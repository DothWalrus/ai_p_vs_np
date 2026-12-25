module

public import PvsNpCertificates.SetCover
public import PvsNpCertificates.ThreeColoring
import Mathlib.Tactic

/-!
NP-completeness of five graph problems for a STRICT instance format, for the
classes of `Statement.lean`:

    theorem inP_strictCode : InP StrictCode
    theorem independentSetStrict_npComplete : NPComplete IndependentSetStrict
    theorem vertexCoverStrict_npComplete : NPComplete VertexCoverStrict
    theorem cliqueStrict_npComplete : NPComplete CliqueStrict
    theorem threeColorableStrict_npComplete : NPComplete ThreeColorableStrict
    theorem dominatingSetStrict_npComplete : NPComplete DominatingSetStrict

together with `inNP_…Strict`, `npHard_…Strict` and `pEqNP_iff_inP_…Strict`
for each of the five. All are proved unconditionally in this file, on top of
the earlier files. All five strict languages are proved NP-complete; none is
left "only NP-hard" or "only in NP". This is classical material (Karp 1972;
Garey, Johnson and Stockmeyer 1976). Nothing here bears on whether P = NP.

## Why this file exists

`IndependentSet.lean`, `VertexCover.lean`, `Clique.lean`,
`ThreeColoring.lean` and `DominatingSet.lean` prove the five problems
NP-complete for a LENIENT code: the decoder `ISet.decodeIS` is total, every
bitstring is an instance, edges with an endpoint that is not a vertex and
loops are tolerated, and each language treats them in its own way. The audits
of those files noted that hardness for a format in which only canonical codes
of simple graphs are members was neither claimed nor proved. This file
proves it.

## The strict format

    def SGr.WellFormed (E : List (ℕ × ℕ)) (n : ℕ) : Prop :=
      ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2
    def StrictCode : Language Bool :=
      {w | ∃ E n k, w = ISet.encodeIS E n k ∧ SGr.WellFormed E n}
    def IndependentSetStrict : Language Bool := StrictCode ⊓ IndependentSet

and likewise `VertexCoverStrict`, `CliqueStrict`, `ThreeColorableStrict`,
`DominatingSetStrict`.

What is required of a member:

* canonical string: the string is exactly `ISet.encodeIS E n k` for some
  `(E, n, k)`: the codes of the edges, `false`, `true ^ n`, `false`,
  `true ^ k`, and nothing else. An unfinished edge, a missing part or
  anything after the target makes a string a non-member
  (`SGr.trailing_notMem_strictCode`, `SGr.nil_notMem_strictCode`). The code
  is injective, so a strict code is the code of exactly one instance, the
  decoded one (`SGr.strictCode_iff_decode`, `SGr.encodeIS_mem_strictCode`);
* range: both endpoints of every listed edge are below `n`
  (`SGr.outOfRange_notMem_strictCode`);
* no loops (`SGr.loop_notMem_strictCode`).

What is NOT required:

* repeated edges are allowed, and so are both orientations `(u, v)` and
  `(v, u)` of an edge; the edge list is not required to be sorted. None of
  the five semantics depends on repetitions, orientation or order;
* `k` is unconstrained; in particular `ThreeColorableStrict` does not fix the
  ignored third component (`k ≤ n` is not required for the other four
  either);
* `n = 0` is allowed (then the edge list is empty).

What remains lenient: numbers are still written in unary, as in the earlier
files. So the size of an instance is `Θ(n + k + sum of the endpoints)`; this
file says nothing about binary codes or adjacency matrices.

On strict codes the semantics is the usual one without side conditions:
`SGr.mem_independentSetStrict` and its four analogues unfold membership, and
for a well-formed instance `SGr.wf_isIndep_iff`, `SGr.wf_isCover_iff` and
`SGr.wf_colorable3_iff` identify the predicates with Mathlib's `IsIndepSet`,
`IsVertexCover` and `Colorable 3` for the simple graph of the listed pairs
(for cliques and dominating sets the earlier bridges
`Clq.isClq_iff_simpleGraph` and `DSet.isDom_iff_simpleGraph` already have no
hypothesis).

## The proof

1. `InP StrictCode` (Part 2 and Part 5). The decision function is
   `SGr.strictDec w = !(canonFlags w).any id && !(violFlags w).any id`.
   `SGr.canonFlags` is the output of a five-state automaton `SGr.kδ`, which
   raises a flag exactly on the strings that are not canonical codes
   (`SGr.canonFlags_iff`). `SGr.violFlags` is computed by the reader
   `Clq.t0δ` of `Clique.lean`, one round `Clq.roundF` (the word of runs is
   repeated once for each `i ≤ n` and every run is compared with `i`), and a
   new writer `SGr.vδ`: in copy `i` it raises a flag for an edge `(i, i)`,
   and in copy `i = n` a flag if some endpoint is at least `n`. On a
   canonical code no flag is raised exactly when the instance is well formed
   (`SGr.violFlags_iff`). No new Turing machine is written: the pieces are
   `Universal.transducerComputable`, `Clq.round_computable`,
   `anyComputableInPolyTime` and `bothComputableInPolyTime`.
2. Membership in NP of `StrictCode ⊓ L` follows from `InNP L`,
   `inP_imp_inNP` and `inNP_inf` (`SGr.inNP_strictInf`).
3. Hardness (`SGr.npHard_strictInf`): a polynomial-time reduction into `L`
   ALL of whose values are strict codes is a reduction into
   `StrictCode ⊓ L`. The reductions used:
   * `CliqueStrict`: `Clq.cgRed false`, from `IndependentSet`; its values
     are canonical codes by `Clq.cgRed_spec`, and the complement lists
     `Clq.cgE` are in range and loop-free (`SGr.cgE_wf`).
   * `IndependentSetStrict`: `Clq.cgRed true`, from `Clique`.
   * `VertexCoverStrict`: `w ↦ VCov.vcRed (Clq.cgRed true w)`, from
     `Clique`. On a canonical code `VCov.vcRed` yields the canonical code of
     the transformed instance (`SGr.vcRed_encodeIS_eq`, a string identity
     that `VertexCover.lean` states only through the decoder), and the
     transformation keeps well-formedness (`SGr.gad_wf`).
   * `ThreeColorableStrict` and `DominatingSetStrict`:
     `w ↦ SGr.simpRed (TCol.tcRed w)` from `ThreeSat` and
     `w ↦ SGr.simpRed (DSet.dsRed w)` from `CnfSat`, where
     `SGr.simpRed = Clq.cgRed true ∘ Clq.cgRed false` is the double
     complement `(E, n, k) ↦ (SGr.simpE n E, n + 2, k + 2)`. Its values are
     always strict codes (`SGr.simpRed_strict`). If `(E, n)` has no loop at
     a vertex, `SGr.simpE n E` is the simple graph of the in-range edges of
     `E` with all vertices raised by two and two new isolated vertices
     (`SGr.mem_simpE`): out-of-range edges disappear. This keeps
     three-colourability (`SGr.colorable3_simpE`) and turns "dominating set
     with at most `k` vertices" into "with at most `k + 2` vertices"
     (`SGr.hasDom_simpE`). The outputs of `TCol.tcRed` and `DSet.dsRed`
     have no loop at a vertex, for every input (`SGr.tcRed_noLoop`,
     `SGr.dsRed_noLoop`). For an instance with a loop at a vertex the double
     complement is NOT semantics-preserving (a looped vertex becomes
     adjacent to every other old vertex); it is used only where no such loop occurs.

No reduction FROM a lenient language to its strict version by a clean-up map
is formalized, and none is needed for the theorems above.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-! ## Part 1. The strict format -/

namespace SGr

open ISet Clq

/-- The instance `(E, n)` is a well-formed simple graph: every listed edge has
both endpoints below `n` and is not a loop. Repeated edges and both
orientations of an edge are allowed. -/
def WellFormed (E : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

/-- The edge list of the double complement of `(E, n)`: on the vertices
`0, …, n + 1`. -/
def simpE (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cgE true (n + 1) (cgE false n E)

/-- The double complement as a transformation of codes. -/
def simpRed (w : List Bool) : List Bool := cgRed true (cgRed false w)

theorem simpRed_spec (w : List Bool) :
    simpRed w = encodeIS (simpE (decodeIS w).2.1 (decodeIS w).1) ((decodeIS w).2.1 + 2)
      ((decodeIS w).2.2 + 2) := by
  unfold simpRed simpE
  rw [cgRed_spec true, cgRed_spec false, decodeIS_encodeIS]

end SGr

/-- The canonical codes of well-formed instances. -/
def StrictCode : Language Bool :=
  {w | ∃ (E : List (ℕ × ℕ)) (n k : ℕ), w = ISet.encodeIS E n k ∧ SGr.WellFormed E n}

/-! ## Part 2. Canonical strings and violations of well-formedness -/

namespace SGr

open CnfS ISet Clq

/-! ### Canonical strings -/

/-- The states of the automaton for canonical codes: edge boundary, first
endpoint, second endpoint, number of vertices, target. -/
inductive KQ
  | e0
  | eu
  | ev
  | nn
  | kk
  deriving DecidableEq

instance kq_fintype : Fintype KQ :=
  ⟨{.e0, .eu, .ev, .nn, .kk}, fun x => by cases x <;> simp⟩

/-- The automaton for canonical codes, as a transducer: it writes a flag when
a `false` follows the target. -/
def kδ : KQ → Bool → KQ × List Bool
  | .e0, true => (.eu, [])
  | .e0, false => (.nn, [])
  | .eu, true => (.eu, [])
  | .eu, false => (.ev, [])
  | .ev, true => (.ev, [])
  | .ev, false => (.e0, [])
  | .nn, true => (.nn, [])
  | .nn, false => (.kk, [])
  | .kk, true => (.kk, [])
  | .kk, false => (.kk, [true])

/-- The end-of-input output: a flag unless the target has been reached. -/
def kFin : KQ → List Bool
  | .kk => []
  | _ => [true]

/-- The flags of non-canonicity of a string. -/
def canonFlags (w : List Bool) : List Bool := Universal.trRun kδ kFin .e0 w

/-- The shape of the rest of a canonical code, by state of the automaton. -/
def kShape : KQ → List Bool → Prop
  | .e0, w => ∃ (E : List (ℕ × ℕ)) (n k : ℕ), w = encodeIS E n k
  | .eu, w => ∃ (u v : ℕ) (E : List (ℕ × ℕ)) (n k : ℕ),
      w = List.replicate u true ++ false :: (List.replicate v true ++ false :: encodeIS E n k)
  | .ev, w => ∃ (v : ℕ) (E : List (ℕ × ℕ)) (n k : ℕ),
      w = List.replicate v true ++ false :: encodeIS E n k
  | .nn, w => ∃ n k : ℕ, w = List.replicate n true ++ false :: List.replicate k true
  | .kk, w => ∃ k : ℕ, w = List.replicate k true

theorem k_shape (w : List Bool) : ∀ s : KQ,
    (Universal.trRun kδ kFin s w).any id = false → kShape s w := by
  induction w with
  | nil =>
    intro s h
    cases s
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact ⟨0, rfl⟩
  | cons a w ih =>
    intro s h
    cases s with
    | e0 =>
      cases a with
      | true =>
        obtain ⟨u, v, E, n, k, rfl⟩ := ih .eu h
        exact ⟨(u, v) :: E, n, k, by simp [encodeIS, encEdge]⟩
      | false =>
        obtain ⟨n, k, rfl⟩ := ih .nn h
        exact ⟨[], n, k, rfl⟩
    | eu =>
      cases a with
      | true =>
        obtain ⟨u, v, E, n, k, rfl⟩ := ih .eu h
        exact ⟨u + 1, v, E, n, k, rfl⟩
      | false =>
        obtain ⟨v, E, n, k, rfl⟩ := ih .ev h
        exact ⟨0, v, E, n, k, rfl⟩
    | ev =>
      cases a with
      | true =>
        obtain ⟨v, E, n, k, rfl⟩ := ih .ev h
        exact ⟨v + 1, E, n, k, rfl⟩
      | false =>
        obtain ⟨E, n, k, rfl⟩ := ih .e0 h
        exact ⟨0, E, n, k, rfl⟩
    | nn =>
      cases a with
      | true =>
        obtain ⟨n, k, rfl⟩ := ih .nn h
        exact ⟨n + 1, k, rfl⟩
      | false =>
        obtain ⟨k, rfl⟩ := ih .kk h
        exact ⟨0, k, rfl⟩
    | kk =>
      cases a with
      | true =>
        obtain ⟨k, rfl⟩ := ih .kk h
        exact ⟨k + 1, rfl⟩
      | false => exact absurd h (by simp [Universal.trRun, kδ])

theorem k_kk : ∀ k : ℕ, Universal.trRun kδ kFin .kk (List.replicate k true) = [] := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem k_nn (k : ℕ) : ∀ n : ℕ,
    Universal.trRun kδ kFin .nn (List.replicate n true ++ false :: List.replicate k true) = [] := by
  intro n
  induction n with
  | zero => exact k_kk k
  | succ n ih => exact ih

theorem k_eu (w : List Bool) : ∀ u : ℕ,
    Universal.trRun kδ kFin .eu (List.replicate u true ++ false :: w) =
      Universal.trRun kδ kFin .ev w := by
  intro u
  induction u with
  | zero => rfl
  | succ u ih => exact ih

theorem k_ev (w : List Bool) : ∀ v : ℕ,
    Universal.trRun kδ kFin .ev (List.replicate v true ++ false :: w) =
      Universal.trRun kδ kFin .e0 w := by
  intro v
  induction v with
  | zero => rfl
  | succ v ih => exact ih

theorem canonFlags_encodeIS (E : List (ℕ × ℕ)) (n k : ℕ) : canonFlags (encodeIS E n k) = [] := by
  unfold canonFlags encodeIS
  induction E with
  | nil => exact k_nn k n
  | cons e E ih =>
    obtain ⟨u, v⟩ := e
    have h : List.flatMap encEdge ((u, v) :: E) ++
        false :: (List.replicate n true ++ false :: List.replicate k true) =
        true :: (List.replicate u true ++ false :: (List.replicate v true ++ false ::
          (List.flatMap encEdge E ++
            false :: (List.replicate n true ++ false :: List.replicate k true)))) := by
      simp [encEdge]
    rw [h]
    show Universal.trRun kδ kFin .eu _ = _
    rw [k_eu, k_ev, ih]

/-- A string is a canonical code exactly when the automaton raises no
flag. -/
theorem canonFlags_iff (w : List Bool) :
    (canonFlags w).any id = false ↔ ∃ (E : List (ℕ × ℕ)) (n k : ℕ), w = encodeIS E n k := by
  constructor
  · exact k_shape w .e0
  · rintro ⟨E, n, k, rfl⟩
    rw [canonFlags_encodeIS]
    rfl

/-! ### Violations of well-formedness -/

/-- No run is followed by the copy index. -/
def selF : T0 → Bool := fun _ => false

/-- The writer of the violation flags. It reads the word of the runs after
one round; in copy `i` it writes, for each edge, whether both endpoints equal
`i`, and at the number of vertices `n` whether `i = n` and some endpoint of
the copy was at least `i`. The state: the first endpoint equals `i`, the
first endpoint is at least `i`, some endpoint of the copy was at least `i`. -/
def vδ : Bool × Bool × Bool → Option (Lt (Option (T0 × Fin 4))) → (Bool × Bool × Bool) × List Bool
  | s, none => (s, [])
  | (_, _, bad), some (.e (some (.ra, r))) => ((decide (r.val = 1), decide (r.val < 2), bad), [])
  | (p, q, bad), some (.e (some (.rb, r))) =>
    ((false, false, bad || (q || decide (r.val < 2))), [p && decide (r.val = 1)])
  | (_, _, bad), some (.e (some (.rn, r))) => ((false, false, false), [bad && decide (r.val = 1)])
  | s, _ => (s, [])

/-- The violation flags of a string. -/
def violFlags (w : List Bool) : List Bool :=
  Universal.trRun vδ (fun _ => []) (false, false, false)
    (roundF tk0 selF (Universal.trRun t0δ t0Fin .s0 w))

abbrev vrun (s : Bool × Bool × Bool) (z : List (Option (Lt (Option (T0 × Fin 4))))) : List Bool :=
  Universal.trRun vδ (fun _ => []) s z

theorem v_filter (z : List (Option (Lt (Option (T0 × Fin 4))))) (s : Bool × Bool × Bool) :
    vrun s z = vrun s ((z.filterMap id).map some) := by
  induction z generalizing s with
  | nil => rfl
  | cons a z ih =>
    cases a with
    | none => exact ih s
    | some a =>
      show (vδ s (some a)).2 ++ vrun (vδ s (some a)).1 z =
        (vδ s (some a)).2 ++ vrun (vδ s (some a)).1 ((z.filterMap id).map some)
      rw [ih]

theorem v_units (s : Bool × Bool × Bool) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    ∀ x : ℕ, vrun s (List.replicate x (some Lt.u) ++ rest) = vrun s rest := by
  intro x
  induction x with
  | zero => rfl
  | succ x ih =>
    obtain ⟨p, q, bad⟩ := s
    exact ih

theorem v_one (s : Bool × Bool × Bool) (g : Option (T0 × Fin 4)) (x : ℕ)
    (L : List (Option (T0 × Fin 4) × ℕ)) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    vrun s ((wd ((g, x) :: L)).map some ++ rest) =
      (vδ s (some (.e g))).2 ++ vrun (vδ s (some (.e g))).1 ((wd L).map some ++ rest) := by
  rw [wr_wd_cons, v_units]
  rfl

theorem v_cls_lt (i a : ℕ) : (cls (i + 1 - a)).val < 2 ↔ i ≤ a := by
  show min (i + 1 - a) 3 < 2 ↔ _
  omega

theorem v_d1 (i a : ℕ) : decide ((cls (i + 1 - a)).val = 1) = decide (a = i) :=
  decide_eq_decide.mpr (DSet.dw_cls i a)

theorem v_d2 (i a : ℕ) : decide ((cls (i + 1 - a)).val < 2) = decide (i ≤ a) :=
  decide_eq_decide.mpr (v_cls_lt i a)

/-- Whether the edge is a loop at `i`. -/
def lf (i : ℕ) (e : ℕ × ℕ) : Bool := decide (e.1 = i) && decide (e.2 = i)

/-- Whether an endpoint of the edge is at least `i`. -/
def ob (i : ℕ) (e : ℕ × ℕ) : Bool := decide (i ≤ e.1) || decide (i ≤ e.2)

/-- The runs of the edges in copy `i`. -/
def vEr (i : ℕ) (E : List (ℕ × ℕ)) : List (Option (T0 × Fin 4) × ℕ) :=
  E.flatMap fun e => [(some (T0.ra, cls (i + 1 - e.1)), e.1), (some (T0.rb, cls (i + 1 - e.2)), e.2)]

theorem v_edges (i : ℕ) (L : List (Option (T0 × Fin 4) × ℕ))
    (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    ∀ (E : List (ℕ × ℕ)) (bad : Bool),
      vrun (false, false, bad) ((wd (vEr i E ++ L)).map some ++ rest) =
        E.map (lf i) ++ vrun (false, false, bad || E.any (ob i)) ((wd L).map some ++ rest) := by
  intro E
  induction E with
  | nil =>
    intro bad
    simp [vEr]
  | cons e E ih =>
    intro bad
    obtain ⟨a, b⟩ := e
    have h : vEr i ((a, b) :: E) ++ L = (some (T0.ra, cls (i + 1 - a)), a) ::
        (some (T0.rb, cls (i + 1 - b)), b) :: (vEr i E ++ L) := rfl
    rw [h, v_one, v_one]
    show [decide ((cls (i + 1 - a)).val = 1) && decide ((cls (i + 1 - b)).val = 1)] ++
      vrun (false, false, bad || (decide ((cls (i + 1 - a)).val < 2) ||
        decide ((cls (i + 1 - b)).val < 2))) _ = _
    rw [ih, v_d1, v_d1, v_d2, v_d2]
    simp [lf, ob, Bool.or_assoc]

/-- The runs of copy `i`. -/
def vCp (E : List (ℕ × ℕ)) (n k i : ℕ) : List (Option (T0 × Fin 4) × ℕ) :=
  (some (T0.rz, cls (i + 1 - 0)), 0) :: (vEr i E ++
    [(some (T0.re, cls (i + 1 - 0)), 0), (some (T0.rf, cls (i + 1 - 0)), 0),
      (some (T0.rn, cls (i + 1 - n)), n), (some (T0.rg, cls (i + 1 - 0)), 0),
      (some (T0.rk, cls (i + 1 - k)), k)])

theorem v_rnd (E : List (ℕ × ℕ)) (n k m : ℕ) :
    rnd m selF (runs0 E n k) = (List.range m).flatMap fun i => vCp E n k i := by
  unfold rnd
  refine List.flatMap_congr fun i _ => ?_
  simp [runs0, vCp, vEr, selF, List.flatMap_assoc]

/-- The flags written in copy `i`. -/
def vOut (E : List (ℕ × ℕ)) (n i : ℕ) : List Bool :=
  E.map (lf i) ++ [E.any (ob i) && decide (n = i)]

theorem v_copy (E : List (ℕ × ℕ)) (n k i : ℕ)
    (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    vrun (false, false, false) ((wd (vCp E n k i)).map some ++ rest) =
      vOut E n i ++ vrun (false, false, false) rest := by
  unfold vCp
  rw [v_one]
  show vrun (false, false, false) _ = _
  rw [v_edges, v_one, v_one, v_one]
  show E.map (lf i) ++ ([(false || E.any (ob i)) && decide ((cls (i + 1 - n)).val = 1)] ++
    vrun (false, false, false) _) = _
  rw [v_one, v_one]
  show E.map (lf i) ++ ([(false || E.any (ob i)) && decide ((cls (i + 1 - n)).val = 1)] ++
    vrun (false, false, false) rest) = _
  rw [v_d1]
  simp [vOut]

theorem v_all (E : List (ℕ × ℕ)) (n k : ℕ) : ∀ I : List ℕ,
    vrun (false, false, false) ((wd (I.flatMap fun i => vCp E n k i)).map some) =
      I.flatMap fun i => vOut E n i := by
  intro I
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← List.append_nil (List.map some _), wr_wd_append,
      v_copy, List.append_nil, ih]

theorem violFlags_encodeIS (E : List (ℕ × ℕ)) (n k : ℕ) :
    violFlags (encodeIS E n k) = (List.range (n + 1)).flatMap fun i => vOut E n i := by
  obtain ⟨h1, h2⟩ := SCov.sw_reader E n k
  obtain ⟨a1, -⟩ := round_spec tk0 selF _ (n + 1) T0.rz _ h1 h2 rfl
    (fun r hr => as_tk0 _ (as_tail0 E _ _ r hr))
  have a2 : (roundF tk0 selF (Universal.trRun t0δ t0Fin .s0 (encodeIS E n k))).filterMap id =
      wd (rnd (n + 1) selF (runs0 E n k)) := a1
  show vrun _ _ = _
  rw [v_filter, a2, v_rnd, v_all]

/-- On a canonical code no violation flag is raised exactly when the instance
is well formed. -/
theorem violFlags_iff (E : List (ℕ × ℕ)) (n k : ℕ) :
    (violFlags (encodeIS E n k)).any id = false ↔ WellFormed E n := by
  rw [violFlags_encodeIS, List.any_eq_false]
  simp only [List.mem_flatMap, List.mem_range, vOut, List.mem_append, List.mem_map,
    List.mem_singleton, id]
  constructor
  · intro h e he
    have h1 : ¬ (E.any (ob n) && decide (n = n)) = true :=
      h _ ⟨n, by omega, Or.inr rfl⟩
    have h2 : ¬ lf e.1 e = true := h _ ⟨e.1, ?_, Or.inl ⟨e, he, rfl⟩⟩
    · simp only [decide_true, Bool.and_true, List.any_eq_true, not_exists, not_and] at h1
      have h3 := h1 e he
      simp only [ob, Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at h3
      refine ⟨h3.1, h3.2, fun h4 => h2 ?_⟩
      simp [lf, h4]
    · have h3 := h1
      simp only [decide_true, Bool.and_true, List.any_eq_true, not_exists, not_and] at h3
      have h4 := h3 e he
      simp only [ob, Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at h4
      omega
  · rintro h b ⟨i, hi, hb | rfl⟩
    · obtain ⟨e, he, rfl⟩ := hb
      obtain ⟨h1, h2, h3⟩ := h e he
      simp only [lf, Bool.and_eq_true, decide_eq_true_eq, not_and]
      omega
    · simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, not_and]
      rintro ⟨e, he, hob⟩ rfl
      obtain ⟨h1, h2, h3⟩ := h e he
      simp only [ob, Bool.or_eq_true, decide_eq_true_eq] at hob
      omega

end SGr

/-! ## Part 3. Vertex Cover: the transformation on canonical codes -/

namespace SGr

open CnfS ISet Clq VCov

theorem vc_eu (w : List Bool) (c t : ℕ) : ∀ a : ℕ,
    absF (Universal.trRun rδ rFin .eu (List.replicate a true ++ false :: w)) c t =
      List.replicate a true ++ false :: true :: true ::
        absF (Universal.trRun rδ rFin .ev w) c t := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    show true :: absF (Universal.trRun rδ rFin .eu (List.replicate a true ++ false :: w)) c t = _
    rw [ih]
    rfl

theorem vc_ev (w : List Bool) (c t : ℕ) : ∀ a : ℕ,
    absF (Universal.trRun rδ rFin .ev (List.replicate a true ++ false :: w)) c t =
      List.replicate a true ++ false :: absF (Universal.trRun rδ rFin .e0 w) c t := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    show true :: absF (Universal.trRun rδ rFin .ev (List.replicate a true ++ false :: w)) c t = _
    rw [ih]
    rfl

theorem vc_edges (w : List Bool) (c t : ℕ) : ∀ E : List (ℕ × ℕ),
    absF (Universal.trRun rδ rFin .e0 (E.flatMap encEdge ++ w)) c t =
      (E.map fun e => (e.1 + 2, e.2 + 2)).flatMap encEdge ++
        absF (Universal.trRun rδ rFin .e0 w) c t := by
  intro E
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨u, v⟩ := e
    have h : List.flatMap encEdge ((u, v) :: E) ++ w =
        true :: (List.replicate u true ++ false :: (List.replicate v true ++ false ::
          (List.flatMap encEdge E ++ w))) := by
      simp [encEdge]
    rw [h]
    show true :: true :: true :: absF (Universal.trRun rδ rFin .eu
      (List.replicate u true ++ false :: (List.replicate v true ++ false ::
          (List.flatMap encEdge E ++ w)))) c t = _
    rw [vc_eu, vc_ev, ih]
    simp [encEdge, List.replicate_succ]

theorem vc_kk : ∀ k c t : ℕ,
    absF (Universal.trRun rδ rFin .kk (List.replicate k true)) c t =
      List.replicate (c - k) true := by
  intro k
  induction k with
  | zero =>
    intro c t
    show List.replicate c true ++ [] = _
    simp
  | succ k ih =>
    intro c t
    cases c with
    | zero =>
      show absF (Universal.trRun rδ rFin .kk (List.replicate k true)) 0 t = _
      rw [ih]
      simp
    | succ c =>
      show absF (Universal.trRun rδ rFin .kk (List.replicate k true)) c (t + 1) = _
      rw [ih]
      congr 1
      omega

theorem vc_nn (k t : ℕ) : ∀ n c : ℕ,
    absF (Universal.trRun rδ rFin .nn (List.replicate n true ++ false :: List.replicate k true))
      c t = List.replicate n true ++ false :: List.replicate (c + n - k) true := by
  intro n
  induction n with
  | zero =>
    intro c
    show false :: absF (Universal.trRun rδ rFin .kk (List.replicate k true)) c t = _
    rw [vc_kk]
    rfl
  | succ n ih =>
    intro c
    show true :: absF (Universal.trRun rδ rFin .nn
      (List.replicate n true ++ false :: List.replicate k true)) (c + 1) t = _
    rw [ih]
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and,
      List.append_cancel_left_eq]
    congr 1
    omega

/-- On a canonical code the transformation of `VertexCover.lean` yields the
canonical code of the transformed instance. -/
theorem vcRed_encodeIS_eq (E : List (ℕ × ℕ)) (n k : ℕ) :
    vcRed (encodeIS E n k) = encodeIS (gad E) (n + 2) (n + 1 - k) := by
  unfold vcRed encodeIS
  rw [vc_edges]
  show _ ++ true :: false :: true :: false :: false :: true :: true ::
    absF (Universal.trRun rδ rFin .nn (List.replicate n true ++ false :: List.replicate k true))
      1 0 = _
  rw [vc_nn, (by omega : 1 + n - k = n + 1 - k)]
  simp [gad, encEdge, List.replicate_succ]

theorem gad_wf {E : List (ℕ × ℕ)} {n : ℕ} (h : WellFormed E n) : WellFormed (gad E) (n + 2) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2, h3⟩ := h e' he'
    exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  · rw [List.mem_singleton.mp he]
    exact ⟨by omega, by omega, by decide⟩

end SGr

/-! ## Part 4. The double complement -/

namespace SGr

open CnfS ISet Clq

/-! ### The double complement -/

theorem simpE_wf (n : ℕ) (E : List (ℕ × ℕ)) : WellFormed (simpE n E) (n + 2) := by
  rintro ⟨x, y⟩ h
  unfold simpE at h
  rw [mem_cgE, cg_pairOk] at h
  obtain ⟨hy, hxy, -, -⟩ := h
  dsimp only
  omega

theorem mem_simpE (n : ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < n → e.2 < n → e.1 ≠ e.2) (x y : ℕ) :
    (x, y) ∈ simpE n E ↔ x < y ∧ ∃ e ∈ E, e.1 < n ∧ e.2 < n ∧
      ((e.1 + 2 = x ∧ e.2 + 2 = y) ∨ (e.2 + 2 = x ∧ e.1 + 2 = y)) := by
  unfold simpE
  rw [mem_cgE, cg_pairOk]
  constructor
  · rintro ⟨hy, hxy, hx0, hall⟩
    have hx0 := hx0 rfl
    refine ⟨hxy, ?_⟩
    by_contra hne
    have hmem : (x - 1, y - 1) ∈ cgE false n E := by
      rw [mem_cgE, cg_pairOk]
      refine ⟨by omega, by omega, by simp, ?_⟩
      intro e he hbad
      rw [cg_edgeBad_false] at hbad
      apply hne
      have h1 : e.1 < n := by omega
      have h2 : e.2 < n := by omega
      have := hE e he h1 h2
      exact ⟨e, he, h1, h2, by omega⟩
    refine hall _ hmem ((cg_edgeBad_true _ _ _).2 (Or.inl ⟨?_, ?_⟩)) <;> dsimp only <;> omega
  · rintro ⟨hxy, e, he, h1, h2, h⟩
    refine ⟨by omega, hxy, fun _ => by omega, ?_⟩
    rintro ⟨a, b⟩ he' hbad
    rw [cg_edgeBad_true] at hbad
    rw [mem_cgE, cg_pairOk] at he'
    obtain ⟨-, hab, -, hall⟩ := he'
    apply hall e he
    rw [cg_edgeBad_false]
    dsimp only at hbad
    omega

/-- an in-range edge of the given graph yields an edge of the double complement -/
theorem sp_edge (n : ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < n → e.2 < n → e.1 ≠ e.2) (e : ℕ × ℕ) (he : e ∈ E)
    (h1 : e.1 < n) (h2 : e.2 < n) :
    (e.1 + 2, e.2 + 2) ∈ simpE n E ∨ (e.2 + 2, e.1 + 2) ∈ simpE n E := by
  have hne := hE e he h1 h2
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl ((mem_simpE n E hE _ _).2 ⟨by omega, e, he, h1, h2, Or.inl ⟨rfl, rfl⟩⟩)
  · exact Or.inr ((mem_simpE n E hE _ _).2 ⟨by omega, e, he, h1, h2, Or.inr ⟨rfl, rfl⟩⟩)

theorem colorable3_simpE (n : ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < n → e.2 < n → e.1 ≠ e.2) :
    TCol.Colorable3 n E ↔ TCol.Colorable3 (n + 2) (simpE n E) := by
  constructor
  · rintro ⟨col, h⟩
    refine ⟨fun v => col (v - 2), ?_⟩
    rintro ⟨x, y⟩ hxy - -
    obtain ⟨-, e, he, h1, h2, h3⟩ := (mem_simpE n E hE x y).1 hxy
    have hc := h e he h1 h2
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hc
    · simpa using hc.symm
  · rintro ⟨col, h⟩
    refine ⟨fun v => col (v + 2), ?_⟩
    intro e he h1 h2
    rcases sp_edge n E hE e he h1 h2 with h3 | h3
    · exact h _ h3 (by dsimp only; omega) (by dsimp only; omega)
    · exact (h _ h3 (by dsimp only; omega) (by dsimp only; omega)).symm

theorem hasDom_simpE (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ)
    (hE : ∀ e ∈ E, e.1 < n → e.2 < n → e.1 ≠ e.2) :
    DSet.HasDom n E k ↔ DSet.HasDom (n + 2) (simpE n E) (k + 2) := by
  constructor
  · rintro ⟨D, ⟨hD1, hD2⟩, hc⟩
    have hup : ∀ u ∈ D, u + 2 ∈ insert 0 (insert 1 (D.image (· + 2))) := by
      intro u hu
      simp [hu]
    refine ⟨insert 0 (insert 1 (D.image (· + 2))), ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_image] at hv
      rcases hv with rfl | rfl | ⟨u, hu, rfl⟩
      · omega
      · omega
      · have := hD1 u hu
        omega
    · intro v hv
      rcases v with _ | _ | u
      · simp
      · simp
      · rcases hD2 u (by omega) with hu | ⟨e, he, hu⟩
        · exact Or.inl (hup u hu)
        · by_cases hl : e.1 = e.2
          · refine Or.inl (hup u ?_)
            rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
            · rw [hl]; exact hu
            · rw [← hl]; exact hu
          · have h1 : e.1 < n := by
              rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
              · omega
              · exact hD1 _ hu
            have h2 : e.2 < n := by
              rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
              · exact hD1 _ hu
              · omega
            right
            rcases sp_edge n E hE e he h1 h2 with h3 | h3
            · refine ⟨_, h3, ?_⟩
              rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
              · exact Or.inl ⟨rfl, hup _ hu⟩
              · exact Or.inr ⟨rfl, hup _ hu⟩
            · refine ⟨_, h3, ?_⟩
              rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
              · exact Or.inr ⟨rfl, hup _ hu⟩
              · exact Or.inl ⟨rfl, hup _ hu⟩
    · calc (insert 0 (insert 1 (D.image (· + 2)))).card
          ≤ (insert 1 (D.image (· + 2))).card + 1 := Finset.card_insert_le _ _
        _ ≤ (D.image (· + 2)).card + 1 + 1 := by
          have := Finset.card_insert_le 1 (D.image (· + 2))
          omega
        _ ≤ D.card + 1 + 1 := by
          have := Finset.card_image_le (s := D) (f := (· + 2))
          omega
        _ ≤ k + 2 := by omega
  · rintro ⟨D, ⟨hD1, hD2⟩, hc⟩
    have hiso : ∀ v < 2, v ∈ D := by
      intro v hv
      rcases hD2 v (by omega) with h | ⟨⟨x, y⟩, he, h⟩
      · exact h
      · obtain ⟨hxy, e, -, -, -, h3⟩ := (mem_simpE n E hE x y).1 he
        dsimp only at h
        omega
    have hdn : ∀ u, u + 2 ∈ D → u ∈ ((D.erase 0).erase 1).image (· - 2) := by
      intro u hu
      refine Finset.mem_image.2 ⟨u + 2, ?_, by omega⟩
      simp [hu]
    refine ⟨((D.erase 0).erase 1).image (· - 2), ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      simp only [Finset.mem_image, Finset.mem_erase] at hv
      obtain ⟨u, ⟨h1, h0, hu⟩, rfl⟩ := hv
      have := hD1 u hu
      omega
    · intro v hv
      rcases hD2 (v + 2) (by omega) with h | ⟨⟨x, y⟩, he, h⟩
      · exact Or.inl (hdn v h)
      · obtain ⟨hxy, e, he', -, -, h3⟩ := (mem_simpE n E hE x y).1 he
        dsimp only at h
        refine Or.inr ⟨e, he', ?_⟩
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h with ⟨h, hm⟩ | ⟨h, hm⟩
          · exact Or.inl ⟨by omega, hdn _ hm⟩
          · exact Or.inr ⟨by omega, hdn _ hm⟩
        · rcases h with ⟨h, hm⟩ | ⟨h, hm⟩
          · exact Or.inr ⟨by omega, hdn _ hm⟩
          · exact Or.inl ⟨by omega, hdn _ hm⟩
    · have h0 : 0 ∈ D := hiso 0 (by omega)
      have h1 : 1 ∈ D.erase 0 := Finset.mem_erase.2 ⟨by omega, hiso 1 (by omega)⟩
      have e1 := Finset.card_erase_of_mem h0
      have e2 := Finset.card_erase_of_mem h1
      have e3 := Finset.card_image_le (s := (D.erase 0).erase 1) (f := (· - 2))
      omega

/-! ### The graphs of the two reductions have no in-range loops -/

theorem sp_litE_noLoop (b i : ℕ) (l : Lit) (hb : 4 ≤ b) (hl : TCol.litV l < b) :
    ∀ e ∈ TCol.litE b i l, e.1 ≠ e.2 := by
  intro e he
  have ha := TCol.gr_accV_lt b i hb
  unfold TCol.litE at he
  split at he
  · simp only [TCol.gadE, TCol.gad4, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · simp at he

theorem sp_clE_noLoop (b : ℕ) (hb : 4 ≤ b) :
    ∀ (c : Clause) (i : ℕ), (∀ l ∈ c, TCol.litV l < b) →
      ∀ e ∈ TCol.clE b i c, e.1 ≠ e.2 := by
  intro c
  induction c with
  | nil => intro i _ e he; simp [TCol.clE] at he
  | cons l c ih =>
    intro i hl e he
    simp only [TCol.clE, List.mem_append] at he
    rcases he with he | he
    · exact sp_litE_noLoop b i l hb (hl l (by simp)) e he
    · exact ih (i + 1) (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')) e he

theorem sp_closeE_noLoop (b m : ℕ) (hb : 4 ≤ b) : ∀ e ∈ TCol.closeE b m, e.1 ≠ e.2 := by
  intro e he
  have ha : 3 ≤ TCol.accV b m := by
    rcases m with _ | m <;> simp only [TCol.accV] <;> omega
  unfold TCol.closeE at he
  split at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> dsimp only <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    simp

theorem sp_cnfE_noLoop :
    ∀ (f : Cnf) (b : ℕ), 4 ≤ b → (∀ c ∈ f, ∀ l ∈ c, TCol.litV l < b) →
      ∀ e ∈ TCol.cnfE b f, e.1 ≠ e.2 := by
  intro f
  induction f with
  | nil => intro b _ _ e he; simp [TCol.cnfE] at he
  | cons c f ih =>
    intro b hb hl e he
    simp only [TCol.cnfE, List.mem_append] at he
    rcases he with he | he | he
    · exact sp_clE_noLoop b hb c 0 (hl c (by simp)) e he
    · exact sp_closeE_noLoop b c.length hb e he
    · exact ih (b + 3 * min c.length 3) (by omega)
        (fun c' hc' l hl' => by
          have := hl c' (List.mem_cons_of_mem _ hc') l hl'
          omega) e he

theorem tcRed_noLoop (w : List Bool) : ∀ e ∈ (decodeIS (TCol.tcRed w)).1,
    e.1 < (decodeIS (TCol.tcRed w)).2.1 → e.2 < (decodeIS (TCol.tcRed w)).2.1 →
      e.1 ≠ e.2 := by
  obtain ⟨J, hJ, h⟩ := TCol.tcRed_spec w
  rw [h, decodeIS_encodeIS]
  intro e he h1 _
  simp only [List.mem_append] at he
  rcases he with he | he | he | he
  · simp only [TCol.pairE, TCol.varE, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    obtain ⟨v, -, rfl | rfl | rfl⟩ := he <;> dsimp only <;> omega
  · exact sp_cnfE_noLoop _ _ (by omega) (fun c hc l hl =>
      TCol.gr_litV_lt w.length l (decode_var_lt w c hc l hl)) e he
  · have := hJ e he
    dsimp only at h1
    omega
  · simp only [TCol.palE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp

theorem dsRed_noLoop (w : List Bool) : ∀ e ∈ (decodeIS (DSet.dsRed w)).1,
    e.1 < (decodeIS (DSet.dsRed w)).2.1 → e.2 < (decodeIS (DSet.dsRed w)).2.1 →
      e.1 ≠ e.2 := by
  obtain ⟨J, hJ, h⟩ := DSet.dsRed_spec w
  rw [h, decodeIS_encodeIS]
  intro e he h1 _
  simp only [List.mem_append] at he
  rcases he with he | he | he
  · rw [DSet.gr_mem_triE] at he
    obtain ⟨x, -, rfl | rfl | rfl⟩ := he <;> dsimp only <;> omega
  · rw [DSet.gr_mem_cnfD] at he
    obtain ⟨j, c, hj, l, hl, rfl⟩ := he
    have := DSet.gr_litV_lt l w.length (decode_var_lt w c (List.mem_of_getElem? hj) l hl)
    dsimp only
    omega
  · have := hJ e he
    dsimp only at h1
    omega

/-! ### The composed reductions -/

theorem simpRed_tcRed_mem (w : List Bool) :
    w ∈ ThreeSat ↔ simpRed (TCol.tcRed w) ∈ ThreeColorable := by
  rw [simpRed_spec, TCol.encodeIS_mem, ← colorable3_simpE _ _ (tcRed_noLoop w)]
  exact TCol.tcRed_mem w

theorem simpRed_dsRed_mem (w : List Bool) :
    w ∈ CnfSat ↔ simpRed (DSet.dsRed w) ∈ DominatingSet := by
  rw [simpRed_spec, DSet.encodeIS_mem_dominatingSet, ← hasDom_simpE _ _ _ (dsRed_noLoop w)]
  exact DSet.dsRed_mem w

theorem simpRed_strict (w : List Bool) :
    ∃ (E : List (ℕ × ℕ)) (n k : ℕ), simpRed w = encodeIS E n k ∧ WellFormed E n :=
  ⟨_, _, _, simpRed_spec w, simpE_wf _ _⟩

end SGr

/-! ## Part 5. Decidability, membership, and the theorems -/

/-- Independent Set on canonical codes of well-formed instances. -/
def IndependentSetStrict : Language Bool := StrictCode ⊓ IndependentSet

/-- Vertex Cover on canonical codes of well-formed instances. -/
def VertexCoverStrict : Language Bool := StrictCode ⊓ VertexCover

/-- Clique on canonical codes of well-formed instances. -/
def CliqueStrict : Language Bool := StrictCode ⊓ Clique

/-- Three-colourability on canonical codes of well-formed instances. The
third component `k` of the code is not constrained. -/
def ThreeColorableStrict : Language Bool := StrictCode ⊓ ThreeColorable

/-- Dominating Set on canonical codes of well-formed instances. -/
def DominatingSetStrict : Language Bool := StrictCode ⊓ DominatingSet

namespace SGr

open CnfS ISet Clq

/-! ### The strict codes are decidable in polynomial time -/

/-- The decision function for `StrictCode`. -/
def strictDec (w : List Bool) : Bool := !(canonFlags w).any id && !(violFlags w).any id

theorem canonAny_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool fun w => (canonFlags w).any id) :=
  ⟨compComputableInPolyTime
    (Universal.transducerComputable (id : List Bool → List Bool) kδ kFin .e0)
    (anyComputableInPolyTime (id : List Bool → List Bool) id)⟩

theorem violAny_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool fun w => (violFlags w).any id) := by
  have h1 := Universal.transducerComputable (id : List Bool → List Bool) t0δ t0Fin .s0
  obtain ⟨h2⟩ := round_computable tk0 selF
  have h3 := Universal.transducerComputable
    (id : List (Option (Lt (Option (T0 × Fin 4)))) → _) vδ (fun _ => []) (false, false, false)
  exact ⟨compComputableInPolyTime
    (compComputableInPolyTime (compComputableInPolyTime h1 h2) h3)
    (anyComputableInPolyTime (id : List Bool → List Bool) id)⟩

theorem strictDec_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool strictDec) := by
  obtain ⟨h1⟩ := canonAny_computable
  obtain ⟨h2⟩ := violAny_computable
  exact ⟨bothComputableInPolyTime (fun u v => !u && !v) h1 h2⟩

theorem strictDec_iff (w : List Bool) : w ∈ StrictCode ↔ strictDec w = true := by
  unfold strictDec
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  constructor
  · rintro ⟨E, n, k, rfl, h⟩
    exact ⟨(canonFlags_iff _).2 ⟨E, n, k, rfl⟩, (violFlags_iff E n k).2 h⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨E, n, k, rfl⟩ := (canonFlags_iff w).1 h1
    exact ⟨E, n, k, rfl, (violFlags_iff E n k).1 h2⟩

/-- The code of an instance is strict exactly when the instance is well
formed. -/
theorem encodeIS_mem_strictCode (E : List (ℕ × ℕ)) (n k : ℕ) :
    encodeIS E n k ∈ StrictCode ↔ WellFormed E n := by
  constructor
  · rintro ⟨E', n', k', h, hw⟩
    have h' := congrArg decodeIS h
    rw [decodeIS_encodeIS, decodeIS_encodeIS] at h'
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h'
    exact hw
  · exact fun h => ⟨E, n, k, rfl, h⟩

/-- A strict code is the canonical code of its decoded instance, which is
well formed. -/
theorem strictCode_iff_decode (w : List Bool) :
    w ∈ StrictCode ↔ w = encodeIS (decodeIS w).1 (decodeIS w).2.1 (decodeIS w).2.2 ∧
      WellFormed (decodeIS w).1 (decodeIS w).2.1 := by
  constructor
  · rintro ⟨E, n, k, rfl, h⟩
    rw [decodeIS_encodeIS]
    exact ⟨rfl, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, _, h1, h2⟩

theorem nil_notMem_strictCode : ([] : List Bool) ∉ StrictCode := by
  rintro ⟨E, n, k, h, -⟩
  have := congrArg List.length h
  simp [encodeIS] at this

theorem loop_notMem_strictCode : encodeIS [(0, 0)] 1 0 ∉ StrictCode := by
  rw [encodeIS_mem_strictCode]
  intro h
  exact (h (0, 0) (by simp)).2.2 rfl

theorem outOfRange_notMem_strictCode : encodeIS [(0, 1)] 1 0 ∉ StrictCode := by
  rw [encodeIS_mem_strictCode]
  intro h
  exact absurd (h (0, 1) (by simp)).2.1 (by decide)

theorem edge_mem_strictCode : encodeIS [(0, 1)] 2 1 ∈ StrictCode := by
  rw [encodeIS_mem_strictCode]
  intro e he
  rw [List.mem_singleton.mp he]
  exact ⟨by decide, by decide, by decide⟩

/-- A string with a trailing `false` after the target is not a strict code,
although it decodes to the same instance. -/
theorem trailing_notMem_strictCode : encodeIS [(0, 1)] 2 1 ++ [false] ∉ StrictCode := by
  rw [strictCode_iff_decode]
  rintro ⟨h, -⟩
  have := congrArg List.length h
  revert this
  decide

/-! ### Membership in the strict languages -/

theorem cgE_wf (dir : Bool) (n : ℕ) (E : List (ℕ × ℕ)) : WellFormed (cgE dir n E) (n + 1) := by
  rintro ⟨x, y⟩ h
  rw [mem_cgE, cg_pairOk] at h
  exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

theorem cgRed_strict (dir : Bool) (w : List Bool) : cgRed dir w ∈ StrictCode :=
  ⟨_, _, _, cgRed_spec dir w, cgE_wf dir _ _⟩

theorem vcRed_cgRed_strict (w : List Bool) : VCov.vcRed (cgRed true w) ∈ StrictCode := by
  rw [cgRed_spec, vcRed_encodeIS_eq]
  exact ⟨_, _, _, rfl, gad_wf (cgE_wf true _ _)⟩

theorem simpRed_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits simpRed) := by
  obtain ⟨h1⟩ := cgRed_computable false
  obtain ⟨h2⟩ := cgRed_computable true
  exact CSat.computable_congr (compComputableInPolyTime h1 h2) fun _ => by
    simp only [simpRed, Function.comp_apply]

theorem simpRed_tcRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits
    fun w => simpRed (TCol.tcRed w)) := by
  obtain ⟨h1⟩ := TCol.tcRed_computable
  obtain ⟨h2⟩ := simpRed_computable
  exact CSat.computable_congr (compComputableInPolyTime h1 h2) fun _ => by
    simp only [Function.comp_apply]

theorem simpRed_dsRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits
    fun w => simpRed (DSet.dsRed w)) := by
  obtain ⟨h1⟩ := DSet.dsRed_computable
  obtain ⟨h2⟩ := simpRed_computable
  exact CSat.computable_congr (compComputableInPolyTime h1 h2) fun _ => by
    simp only [Function.comp_apply]

theorem vcRed_cgRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits
    fun w => VCov.vcRed (cgRed true w)) := by
  obtain ⟨h1⟩ := cgRed_computable true
  obtain ⟨h2⟩ := VCov.vcRed_computable
  exact CSat.computable_congr (compComputableInPolyTime h1 h2) fun _ => by
    simp only [Function.comp_apply]

/-- Membership in NP passes to the strict language. -/
theorem inNP_strictInf {L : Language Bool} (hL : InNP L) : InNP (StrictCode ⊓ L) :=
  inNP_inf (inP_imp_inNP _ ⟨strictDec, strictDec_iff, strictDec_computable⟩) hL

/-- Hardness of a strict language: a reduction into `L` all of whose values
are strict codes is a reduction into `StrictCode ⊓ L`. -/
theorem npHard_strictInf {A L : Language Bool} (hA : NPHard A) (f : List Bool → List Bool)
    (hf : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits f))
    (h1 : ∀ w, f w ∈ StrictCode) (h2 : ∀ w, w ∈ A ↔ f w ∈ L) : NPHard (StrictCode ⊓ L) :=
  npHard_of_reducible hA ⟨f, hf, fun w => by
    rw [mem_inf_iff, h2 w]
    exact ⟨fun h => ⟨h1 w, h⟩, fun h => h.2⟩⟩

/-- A string is in a strict language exactly when it is the canonical code of
a well-formed instance whose code is in the lenient language. -/
theorem mem_strictInf (L : Language Bool) (w : List Bool) :
    w ∈ StrictCode ⊓ L ↔ ∃ (E : List (ℕ × ℕ)) (n k : ℕ),
      w = encodeIS E n k ∧ WellFormed E n ∧ encodeIS E n k ∈ L := by
  rw [mem_inf_iff]
  constructor
  · rintro ⟨⟨E, n, k, rfl, h⟩, hL⟩
    exact ⟨E, n, k, rfl, h, hL⟩
  · rintro ⟨E, n, k, rfl, h, hL⟩
    exact ⟨⟨E, n, k, rfl, h⟩, hL⟩

theorem mem_independentSetStrict (w : List Bool) :
    w ∈ IndependentSetStrict ↔ ∃ (E : List (ℕ × ℕ)) (n k : ℕ),
      w = encodeIS E n k ∧ WellFormed E n ∧ HasIndepSet n E k := by
  unfold IndependentSetStrict
  rw [mem_strictInf]
  simp only [ISet.encodeIS_mem]

theorem mem_vertexCoverStrict (w : List Bool) :
    w ∈ VertexCoverStrict ↔ ∃ (E : List (ℕ × ℕ)) (n k : ℕ),
      w = encodeIS E n k ∧ WellFormed E n ∧ VCov.HasCover n E k := by
  unfold VertexCoverStrict
  rw [mem_strictInf]
  simp only [VCov.encodeIS_mem_vertexCover]

theorem mem_cliqueStrict (w : List Bool) :
    w ∈ CliqueStrict ↔ ∃ (E : List (ℕ × ℕ)) (n k : ℕ),
      w = encodeIS E n k ∧ WellFormed E n ∧ HasClique n E k := by
  unfold CliqueStrict
  rw [mem_strictInf]
  simp only [encodeIS_mem_clique]

theorem mem_threeColorableStrict (w : List Bool) :
    w ∈ ThreeColorableStrict ↔ ∃ (E : List (ℕ × ℕ)) (n k : ℕ),
      w = encodeIS E n k ∧ WellFormed E n ∧ TCol.Colorable3 n E := by
  unfold ThreeColorableStrict
  rw [mem_strictInf]
  simp only [TCol.encodeIS_mem]

theorem mem_dominatingSetStrict (w : List Bool) :
    w ∈ DominatingSetStrict ↔ ∃ (E : List (ℕ × ℕ)) (n k : ℕ),
      w = encodeIS E n k ∧ WellFormed E n ∧ DSet.HasDom n E k := by
  unfold DominatingSetStrict
  rw [mem_strictInf]
  simp only [DSet.encodeIS_mem_dominatingSet]

/-! ### On well-formed instances the semantics is Mathlib's -/

/-- For a well-formed instance, the independent sets are the sets of vertices
below `n` that are independent, in Mathlib's sense, in the simple graph whose
edges are the listed pairs. -/
theorem wf_isIndep_iff {E : List (ℕ × ℕ)} {n : ℕ} (h : WellFormed E n) (S : Finset ℕ) :
    IsIndep n E S ↔ (∀ v ∈ S, v < n) ∧
      (SimpleGraph.fromRel fun a b : ℕ => (a, b) ∈ E).IsIndepSet (S : Set ℕ) :=
  isIndep_iff_simpleGraph n E S fun e he => (h e he).2.2

/-- For a well-formed instance, the vertex covers are the sets of vertices
below `n` that are vertex covers, in Mathlib's sense, of the simple graph
whose edges are the listed pairs. -/
theorem wf_isCover_iff {E : List (ℕ × ℕ)} {n : ℕ} (h : WellFormed E n) (C : Finset ℕ) :
    VCov.IsCover n E C ↔ (∀ v ∈ C, v < n) ∧
      (SimpleGraph.fromRel fun a b : ℕ => (a, b) ∈ E).IsVertexCover (C : Set ℕ) := by
  unfold VCov.IsCover
  refine and_congr_right fun _ => ?_
  constructor
  · intro hc v w hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h' | h'
    · exact hc _ h' (h _ h').1 (h _ h').2.1
    · exact (hc _ h' (h _ h').1 (h _ h').2.1).symm
  · intro hc e he _ _
    refine hc (v := e.1) (w := e.2) ?_
    rw [SimpleGraph.fromRel_adj]
    exact ⟨(h e he).2.2, Or.inl he⟩

/-- For a well-formed instance, three-colourability is Mathlib's, for the
simple graph on `Fin n` whose edges are the listed pairs. -/
theorem wf_colorable3_iff {E : List (ℕ × ℕ)} {n : ℕ} (h : WellFormed E n) :
    TCol.Colorable3 n E ↔
      (SimpleGraph.fromRel fun a b : Fin n => (a.val, b.val) ∈ E).Colorable 3 :=
  TCol.colorable3_iff_simpleGraph n E fun e he => (h e he).2.2

end SGr

/-! ### The theorems -/

/-- Being a canonical code of a well-formed instance is decidable in
polynomial time. -/
theorem inP_strictCode : InP StrictCode :=
  ⟨SGr.strictDec, SGr.strictDec_iff, SGr.strictDec_computable⟩

theorem inNP_independentSetStrict : InNP IndependentSetStrict :=
  SGr.inNP_strictInf inNP_independentSet

theorem inNP_vertexCoverStrict : InNP VertexCoverStrict :=
  SGr.inNP_strictInf inNP_vertexCover

theorem inNP_cliqueStrict : InNP CliqueStrict :=
  SGr.inNP_strictInf inNP_clique

theorem inNP_threeColorableStrict : InNP ThreeColorableStrict :=
  SGr.inNP_strictInf inNP_threeColorable

theorem inNP_dominatingSetStrict : InNP DominatingSetStrict :=
  SGr.inNP_strictInf inNP_dominatingSet

theorem npHard_cliqueStrict : NPHard CliqueStrict :=
  SGr.npHard_strictInf npHard_independentSet (Clq.cgRed false) (Clq.cgRed_computable false)
    (SGr.cgRed_strict false) Clq.cgRed_mem_clique

theorem npHard_independentSetStrict : NPHard IndependentSetStrict :=
  SGr.npHard_strictInf npHard_clique (Clq.cgRed true) (Clq.cgRed_computable true)
    (SGr.cgRed_strict true) Clq.cgRed_mem_independentSet

theorem npHard_vertexCoverStrict : NPHard VertexCoverStrict :=
  SGr.npHard_strictInf npHard_clique (fun w => VCov.vcRed (Clq.cgRed true w))
    SGr.vcRed_cgRed_computable SGr.vcRed_cgRed_strict fun w =>
      (Clq.cgRed_mem_independentSet w).trans (VCov.vcRed_mem_vertexCover _)

theorem npHard_threeColorableStrict : NPHard ThreeColorableStrict :=
  SGr.npHard_strictInf threeSat_npComplete.2 (fun w => SGr.simpRed (TCol.tcRed w))
    SGr.simpRed_tcRed_computable (fun w => SGr.simpRed_strict (TCol.tcRed w))
    fun w => SGr.simpRed_tcRed_mem w

theorem npHard_dominatingSetStrict : NPHard DominatingSetStrict :=
  SGr.npHard_strictInf cnfSat_npComplete.2 (fun w => SGr.simpRed (DSet.dsRed w))
    SGr.simpRed_dsRed_computable (fun w => SGr.simpRed_strict (DSet.dsRed w))
    fun w => SGr.simpRed_dsRed_mem w

theorem independentSetStrict_npComplete : NPComplete IndependentSetStrict :=
  ⟨inNP_independentSetStrict, npHard_independentSetStrict⟩

theorem vertexCoverStrict_npComplete : NPComplete VertexCoverStrict :=
  ⟨inNP_vertexCoverStrict, npHard_vertexCoverStrict⟩

theorem cliqueStrict_npComplete : NPComplete CliqueStrict :=
  ⟨inNP_cliqueStrict, npHard_cliqueStrict⟩

theorem threeColorableStrict_npComplete : NPComplete ThreeColorableStrict :=
  ⟨inNP_threeColorableStrict, npHard_threeColorableStrict⟩

theorem dominatingSetStrict_npComplete : NPComplete DominatingSetStrict :=
  ⟨inNP_dominatingSetStrict, npHard_dominatingSetStrict⟩

theorem pEqNP_iff_inP_independentSetStrict : PEqNP ↔ InP IndependentSetStrict :=
  pEqNP_iff_npComplete_inP independentSetStrict_npComplete

theorem pEqNP_iff_inP_vertexCoverStrict : PEqNP ↔ InP VertexCoverStrict :=
  pEqNP_iff_npComplete_inP vertexCoverStrict_npComplete

theorem pEqNP_iff_inP_cliqueStrict : PEqNP ↔ InP CliqueStrict :=
  pEqNP_iff_npComplete_inP cliqueStrict_npComplete

theorem pEqNP_iff_inP_threeColorableStrict : PEqNP ↔ InP ThreeColorableStrict :=
  pEqNP_iff_npComplete_inP threeColorableStrict_npComplete

theorem pEqNP_iff_inP_dominatingSetStrict : PEqNP ↔ InP DominatingSetStrict :=
  pEqNP_iff_npComplete_inP dominatingSetStrict_npComplete

#print axioms SGr.simpRed_spec
#print axioms SGr.k_shape
#print axioms SGr.k_kk
#print axioms SGr.k_nn
#print axioms SGr.k_eu
#print axioms SGr.k_ev
#print axioms SGr.canonFlags_encodeIS
#print axioms SGr.canonFlags_iff
#print axioms SGr.v_filter
#print axioms SGr.v_units
#print axioms SGr.v_one
#print axioms SGr.v_cls_lt
#print axioms SGr.v_d1
#print axioms SGr.v_d2
#print axioms SGr.v_edges
#print axioms SGr.v_rnd
#print axioms SGr.v_copy
#print axioms SGr.v_all
#print axioms SGr.violFlags_encodeIS
#print axioms SGr.violFlags_iff
#print axioms SGr.vc_eu
#print axioms SGr.vc_ev
#print axioms SGr.vc_edges
#print axioms SGr.vc_kk
#print axioms SGr.vc_nn
#print axioms SGr.vcRed_encodeIS_eq
#print axioms SGr.gad_wf
#print axioms SGr.simpE_wf
#print axioms SGr.mem_simpE
#print axioms SGr.sp_edge
#print axioms SGr.colorable3_simpE
#print axioms SGr.hasDom_simpE
#print axioms SGr.sp_litE_noLoop
#print axioms SGr.sp_clE_noLoop
#print axioms SGr.sp_closeE_noLoop
#print axioms SGr.sp_cnfE_noLoop
#print axioms SGr.tcRed_noLoop
#print axioms SGr.dsRed_noLoop
#print axioms SGr.simpRed_tcRed_mem
#print axioms SGr.simpRed_dsRed_mem
#print axioms SGr.simpRed_strict
#print axioms SGr.canonAny_computable
#print axioms SGr.violAny_computable
#print axioms SGr.strictDec_computable
#print axioms SGr.strictDec_iff
#print axioms SGr.encodeIS_mem_strictCode
#print axioms SGr.strictCode_iff_decode
#print axioms SGr.nil_notMem_strictCode
#print axioms SGr.loop_notMem_strictCode
#print axioms SGr.outOfRange_notMem_strictCode
#print axioms SGr.edge_mem_strictCode
#print axioms SGr.trailing_notMem_strictCode
#print axioms SGr.cgE_wf
#print axioms SGr.cgRed_strict
#print axioms SGr.vcRed_cgRed_strict
#print axioms SGr.simpRed_computable
#print axioms SGr.simpRed_tcRed_computable
#print axioms SGr.simpRed_dsRed_computable
#print axioms SGr.vcRed_cgRed_computable
#print axioms SGr.inNP_strictInf
#print axioms SGr.npHard_strictInf
#print axioms SGr.mem_strictInf
#print axioms SGr.mem_independentSetStrict
#print axioms SGr.mem_vertexCoverStrict
#print axioms SGr.mem_cliqueStrict
#print axioms SGr.mem_threeColorableStrict
#print axioms SGr.mem_dominatingSetStrict
#print axioms SGr.wf_isIndep_iff
#print axioms SGr.wf_isCover_iff
#print axioms SGr.wf_colorable3_iff
#print axioms inP_strictCode
#print axioms inNP_independentSetStrict
#print axioms inNP_vertexCoverStrict
#print axioms inNP_cliqueStrict
#print axioms inNP_threeColorableStrict
#print axioms inNP_dominatingSetStrict
#print axioms npHard_cliqueStrict
#print axioms npHard_independentSetStrict
#print axioms npHard_vertexCoverStrict
#print axioms npHard_threeColorableStrict
#print axioms npHard_dominatingSetStrict
#print axioms independentSetStrict_npComplete
#print axioms vertexCoverStrict_npComplete
#print axioms cliqueStrict_npComplete
#print axioms threeColorableStrict_npComplete
#print axioms dominatingSetStrict_npComplete
#print axioms pEqNP_iff_inP_independentSetStrict
#print axioms pEqNP_iff_inP_vertexCoverStrict
#print axioms pEqNP_iff_inP_cliqueStrict
#print axioms pEqNP_iff_inP_threeColorableStrict
#print axioms pEqNP_iff_inP_dominatingSetStrict

end PvsNpCertificates
