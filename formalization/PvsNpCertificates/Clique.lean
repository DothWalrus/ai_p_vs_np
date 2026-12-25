module

public import PvsNpCertificates.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
NP-completeness of CLIQUE, for the classes of `Statement.lean`:

    theorem independentSet_reducible_clique : PolyTimeReducible IndependentSet Clique
    theorem clique_reducible_independentSet : PolyTimeReducible Clique IndependentSet
    theorem threeSat_reducible_clique : PolyTimeReducible ThreeSat Clique
    theorem vertexCover_reducible_clique : PolyTimeReducible VertexCover Clique
    theorem clique_reducible_vertexCover : PolyTimeReducible Clique VertexCover
    theorem inNP_clique : InNP Clique
    theorem npHard_clique : NPHard Clique
    theorem clique_npComplete : NPComplete Clique
    theorem pEqNP_iff_inP_clique : PEqNP ↔ InP Clique

All nine are proved unconditionally in this file, on top of
`independentSet_npComplete` (`IndependentSet.lean`) and the two reductions of
`VertexCover.lean`. Every stage is complete: the semantics and the soundness
of the code format, the graph-theoretic correctness of the complement in both
directions, the complement as a polynomial-time function, hardness and
membership in NP. Nothing is conditional. This is classical material
(Karp 1972). Nothing here bears on whether P = NP.

## The language

Semantic objects (`namespace Clq`). As in `IndependentSet.lean` a graph is a
number `n` of vertices, named `0, …, n - 1`, and a list `E : List (ℕ × ℕ)` of
edges.

    def IsClq (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
      (∀ v ∈ S, v < n) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (u, v) ∈ E ∨ (v, u) ∈ E
    def HasClique (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Prop :=
      ∃ S : Finset ℕ, IsClq n E S ∧ k ≤ S.card

The code format and the total decoder are those of Independent Set
(`ISet.encodeIS`, `ISet.decodeIS`): the codes of the edges, `false`,
`true ^ n`, `false`, `true ^ k`, all numbers in unary, an edge `(u, v)` being
`true`, `true ^ u`, `false`, `true ^ v`, `false`. Only the meaning changes.

    def Clique : Language Bool :=
      {w | Clq.HasClique (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}

Soundness with respect to the semantics: for every `E`, `n`, `k`,
`encodeIS E n k ∈ Clique ↔ HasClique n E k` (`Clq.encodeIS_mem_clique`).

Conventions a reader must know.

* A clique is a set of distinct vertices below `n`, any two of which are
  joined by a listed edge in one of the two orientations. This is
  `SimpleGraph.IsClique` for the simple graph whose edges are the listed
  pairs, for every edge list (`Clq.isClq_iff_simpleGraph`); no hypothesis on
  loops is needed.
* "At least `k`" and "exactly `k`" vertices are equivalent
  (`Clq.hasClique_iff_card_eq`, and `Clq.hasClique_iff_isNClique` for
  Mathlib's `IsNClique`).
* Loops, repeated edges, the orientation of an edge and edges with an
  endpoint `≥ n` do not matter (`Clq.isClq_congr`, `Clq.isClq_filter`). In
  particular a loop does not join a vertex to itself in any useful sense:
  `Clq.loop_notMem_clique`. This differs from `IndependentSet.lean`, where a
  loop forbids its vertex.
* Membership of an ill-formed string is membership of the instance that the
  total decoder returns. A string that ends inside the edge list decodes to
  `n = k = 0` and is in the language, in particular the empty string
  (`Clq.nil_mem_clique`). A string that ends inside the run for `n` has
  `k = 0`. Whatever follows a `false` after the run for `k` is ignored.
* All numbers, including `k`, are unary; the binary variant is not
  formalized.

## The complement

Both reductions use one instance transformation with a Boolean parameter
`dir`:

    (E, n, k) ↦ (cgE dir n E, n + 1, k + 1)

The new graph has the vertices `0, …, n`; the vertex `v` of the given graph
is the vertex `v + 1`, and `0` is new. `cgE dir n E` lists the pairs `(x, y)`
with `x < y ≤ n` that survive (`Clq.pairOk`, `Clq.mem_cgE`):

* `dir = false` (Independent Set to Clique): no edge `e ∈ E` has both
  `e.1 + 1` and `e.2 + 1` in `{x, y}`. So a vertex with a loop becomes
  isolated, and `0` is joined to every vertex without a loop.
  `Clq.hasIndepSet_iff_hasClique_cg : HasIndepSet n E k ↔
  HasClique (n + 1) (cgE false n E) (k + 1)`.
* `dir = true` (Clique to Independent Set): `x ≠ 0` and no edge `e ∈ E` has
  `{e.1 + 1, e.2 + 1} = {x, y}` as an ordered pair in either orientation. So
  `0` is isolated. `Clq.hasClique_iff_hasIndepSet_cg : HasClique n E k ↔
  HasIndepSet (n + 1) (cgE true n E) (k + 1)`.

The new vertex and the target `k + 1` are what make the first equivalence
hold at `k = 1` when every vertex carries a loop (a vertex with a loop is not
an independent set, but it is a clique with one vertex), and they keep one copy
of the data alive in the machine when `n = 0`. Both complements are
loop-free (`Clq.cgE_loopless`). The textbook statement on one vertex set
(the cliques are the independent sets of any list of exactly the
non-adjacent pairs of distinct vertices) is `Clq.isClq_iff_isIndep_of_compl`.

## The machine

No new Turing machine is written. `Clq.cgRed dir` is a composition of
finite-state transducers (`Universal.trRun`, `Universal.transducerComputable`),
the repeat machine (`CSat.repFun`, `CSat.repComputable`) and the counter
machine of `CnfSat.lean` (`CnfS.absF`, `CnfS.absComputable`), and

    Clq.cgRed_spec : cgRed dir w = encodeIS (cgE dir n E) (n + 1) (k + 1)
                       where (E, n, k) = decodeIS w

holds for every bitstring `w`. The stages:

1. The reader `t0δ` turns the code into a marked word: `n + 1` marks, and
   letters spelling a list of runs `(tag, length)`, each run written as its
   units followed by an end letter with the tag (`wd`, `runs0`): an empty
   first run, two runs per edge, two empty runs, a run of length `n`, an
   empty run, a run of length `k`. An unfinished last edge is closed; this
   happens only when `n = 0`, where the complement has no edges
   (`Clq.reader_spec`).
2. A round (`roundF`, generic in the type of tags; `Clq.round_spec`): the
   word is repeated once per mark. In copy `i` the counter is `i + 1`. Each
   unit of a run of length `x` is copied and moves one unit of the counter
   away (the instruction `down` saturates at `0`), so at the end of the run
   the counter machine can write `true ^ (i + 1 - x)`, which compares `x`
   with `i`; then the counter is restored. The tag is written in unary, and
   after selected runs the value `i` is written. A transducer reads this
   back into a marked word whose tags carry the class `0, 1, 2, ≥ 3` of
   `i + 1 - x`. On lists of runs this is `rnd`.
3. Two rounds give, for every pair `(y, x)` of copy indices, a copy of all
   runs in which each endpoint of each edge carries its comparison with `x`
   and with `y`, together with runs of lengths `x` and `y`, the comparison
   of `x` with `y`, and of `x` and `y` with `n`.
4. The writer `cδ dir` reads a copy, decides from the tags whether the pair
   survives, and then copies the runs of lengths `x` and `y` as an edge. In
   the copy with `x = y = n` it writes the end of the code
   (`Clq.writer_spec`). The output is exactly the canonical code.

Membership in NP is `Clique ≤ IndependentSet` with `inNP_of_reducible`, so
the verifier is that of Independent Set after the transformation with
`dir = true`; hardness is `IndependentSet ≤ Clique` with `dir = false`.

Design alternatives that were rejected: a complement on the same vertex set
(wrong from Independent Set to Clique at `k = 1` when every vertex carries a
loop, and the word would vanish for `n = 0`);
a new machine with a double loop over unary counters (a proof of
the size of `CnfS.absComputable`); padding all numbers to a common width and
comparing them with the lockstep machine `LTSRone.zipComputable` (two
quantities per number against one free counter); an adjacency-matrix code
for Clique (another code format for no gain: the pair table is needed
anyway); a direct reduction from 3-SAT (all pairs of occurrences again); a
separate verifier for cliques.
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. Cliques, the language, the complement and the definitions of the machine -/

section

open Turing Computability

namespace Clq

/-! ### Semantics -/

/-- `S` is a clique of the graph with vertices `0, …, n - 1` and edge list
`E`: every element of `S` is a vertex and any two distinct elements of `S`
are joined by a listed edge, in one of the two orientations. -/
def IsClq (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
  (∀ v ∈ S, v < n) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (u, v) ∈ E ∨ (v, u) ∈ E

/-- The graph `(n, E)` has a clique with at least `k` vertices. -/
def HasClique (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ S : Finset ℕ, IsClq n E S ∧ k ≤ S.card

end Clq

/-- Clique: the bitstrings whose decoded instance `(E, n, k)` (the code
format and the total decoder of `IndependentSet`) has a clique with at least
`k` vertices. -/
def Clique : Language Bool :=
  {w | Clq.HasClique (ISet.decodeIS w).2.1 (ISet.decodeIS w).1 (ISet.decodeIS w).2.2}

namespace Clq

open ISet CnfS

/-! ### The complement graph on shifted vertices -/

/-- Whether the edge `e` of the given graph, with both endpoints raised by
one, excludes the pair `x < y` from the complement. `dir = false` (from
Independent Set to Clique): both raised endpoints lie in `{x, y}`, so loops
count. `dir = true` (from Clique to Independent Set): the raised edge is the
pair `{x, y}`. -/
def edgeBad (dir : Bool) (x y : ℕ) (e : ℕ × ℕ) : Bool :=
  if dir then (decide (e.1 + 1 = x) && decide (e.2 + 1 = y)) ||
      (decide (e.1 + 1 = y) && decide (e.2 + 1 = x))
  else (decide (e.1 + 1 = x) || decide (e.1 + 1 = y)) &&
      (decide (e.2 + 1 = x) || decide (e.2 + 1 = y))

/-- Whether the pair `(x, y)` is an edge of the complement. For
`dir = true` the vertex `0` stays isolated. -/
def pairOk (dir : Bool) (E : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  decide (x < y) && (!dir || decide (x ≠ 0)) && !(E.any (edgeBad dir x y))

/-- The edge list of the complement graph on the vertices `0, …, n`: the
vertex `v` of the given graph is the vertex `v + 1`, and `0` is new. -/
def cgE (dir : Bool) (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (n + 1)).flatMap fun y => (List.range (n + 1)).flatMap fun x =>
    if pairOk dir E x y then [(x, y)] else []

/-! ### Tagged runs and their codes -/

/-- A finite type of tags with a numbering, used to write a tag in unary. -/
class TagCode (G : Type) where
  idx : G → ℕ
  dec : ℕ → Option G
  bound : ℕ
  idx_lt : ∀ g, idx g < bound
  dec_idx : ∀ g, dec (idx g) = some g

/-- The letters of a word of runs: a unit, or the end of a run with its
tag. -/
inductive Lt (G : Type)
  | u
  | e (g : G)
  deriving DecidableEq

def ltEquiv (G : Type) : Lt G ≃ Option G where
  toFun
    | .u => none
    | .e g => some g
  invFun
    | none => .u
    | some g => .e g
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance lt_fintype (G : Type) [Fintype G] : Fintype (Lt G) :=
  Fintype.ofEquiv (Option G) (ltEquiv G).symm

/-- The word of a list of runs `(tag, length)`: each run is its units
followed by its end letter. -/
def wd {G : Type} (L : List (G × ℕ)) : List (Lt G) :=
  L.flatMap fun r => List.replicate r.2 Lt.u ++ [Lt.e r.1]

/-- The comparison class of a difference: `0`, `1`, `2`, or at least `3`. -/
def cls (r : ℕ) : Fin 4 := ⟨min r 3, Nat.lt_succ_of_le (Nat.min_le_right r 3)⟩

def clsInc (r : Fin 4) : Fin 4 := cls (r.val + 1)

def finInc {N : ℕ} (j : Fin (N + 1)) : Fin (N + 1) :=
  if h : j.val < N then ⟨j.val + 1, Nat.succ_lt_succ h⟩ else j

/-- One round, on lists of runs: the list is repeated `m` times; in copy `i`
each run `(g, x)` gets the tag `(g, cls (i + 1 - x))`, and after each selected
run a run of length `i` with tag `none` is inserted. -/
def rnd {G : Type} (m : ℕ) (sel : G → Bool) (L : List (G × ℕ)) :
    List (Option (G × Fin 4) × ℕ) :=
  (List.range m).flatMap fun i => L.flatMap fun r =>
    (some (r.1, cls (i + 1 - r.2)), r.2) :: (if sel r.1 then [(none, i)] else [])

/-- The instructions for the counter machine: a unit is copied and moved
from the counter; at the end of a run the rest of the counter, the tag and,
for a selected run, the counter minus one are written. A run with `tk`
raises the counter first. -/
def tiδ {G : Type} [TagCode G] (tk sel : G → Bool) : Unit → Lt G → Unit × List AbsI
  | _, .u => ((), [.lit true, .down])
  | _, .e g => ((), (if tk g then [AbsI.tick] else []) ++
      ([.lit false, .emitC, .lit false, .up] ++
      ((List.replicate (TagCode.idx g) (AbsI.lit true) ++ [.lit false]) ++
      (if sel g then [.down, .emitC, .lit false, .up] else []))))

/-- The phases of the reader of the output of the counter machine: units of
a run, the comparison run, the tag, the inserted counter run. -/
inductive TpP
  | U
  | R
  | T
  | X
  deriving DecidableEq

instance tpP_fintype : Fintype TpP :=
  ⟨{.U, .R, .T, .X}, fun x => by cases x <;> simp⟩

/-- The reader of the output of the counter machine. It writes the word of
the new runs, and a mark (`none`) after each run with `tk`. -/
def tpδ {G : Type} [TagCode G] (tk sel : G → Bool) :
    TpP × Fin 4 × Fin (TagCode.bound G + 1) → Bool →
      (TpP × Fin 4 × Fin (TagCode.bound G + 1)) × List (Option (Lt (Option (G × Fin 4))))
  | (.U, r, j), true => ((.U, r, j), [some .u])
  | (.U, _, j), false => ((.R, 0, j), [])
  | (.R, r, j), true => ((.R, clsInc r, j), [])
  | (.R, r, _), false => ((.T, r, 0), [])
  | (.T, r, j), true => ((.T, r, finInc j), [])
  | (.T, r, j), false =>
    match TagCode.dec (G := G) j.val with
    | none => ((.U, 0, 0), [])
    | some g => ((if sel g then .X else .U, 0, 0),
        some (.e (some (g, r))) :: (if tk g then [none] else []))
  | (.X, r, j), true => ((.X, r, j), [some .u])
  | (.X, _, _), false => ((.U, 0, 0), [some (.e none)])

/-- One round as a function on marked words: repeat, instruct the counter
machine, run it, read its output. -/
def roundF {G : Type} [TagCode G] (tk sel : G → Bool) (z : List (Option (Lt G))) :
    List (Option (Lt (Option (G × Fin 4)))) :=
  Universal.trRun (tpδ tk sel) (fun _ => []) (.U, 0, 0)
    (absF (Universal.trRun (tiδ tk sel) (fun _ => []) () (CSat.repFun z)) 0 0)

/-! ### The runs of an instance -/

/-- The tags of the runs of an instance: the initial empty run, the two
endpoints of an edge, two empty runs after the edge list, the number of
vertices, an empty run after it, the target. -/
inductive T0
  | rz
  | ra
  | rb
  | re
  | rf
  | rn
  | rg
  | rk
  deriving DecidableEq

instance t0_fintype : Fintype T0 :=
  ⟨{.rz, .ra, .rb, .re, .rf, .rn, .rg, .rk}, fun x => by cases x <;> simp⟩

def t0Idx : T0 → ℕ
  | .rz => 0
  | .ra => 1
  | .rb => 2
  | .re => 3
  | .rf => 4
  | .rn => 5
  | .rg => 6
  | .rk => 7

def t0Dec : ℕ → Option T0
  | 0 => some .rz
  | 1 => some .ra
  | 2 => some .rb
  | 3 => some .re
  | 4 => some .rf
  | 5 => some .rn
  | 6 => some .rg
  | 7 => some .rk
  | _ => none

theorem t0Idx_lt (g : T0) : t0Idx g < 8 := by cases g <;> decide

theorem t0Dec_idx (g : T0) : t0Dec (t0Idx g) = some g := by cases g <;> rfl

instance t0_tagCode : TagCode T0 := ⟨t0Idx, t0Dec, 8, t0Idx_lt, t0Dec_idx⟩

def optIdx {G : Type} [TagCode G] : Option (G × Fin 4) → ℕ
  | none => 0
  | some (g, r) => 4 * TagCode.idx g + r.val + 1

def optDec {G : Type} [TagCode G] : ℕ → Option (Option (G × Fin 4))
  | 0 => some none
  | v + 1 => (TagCode.dec (G := G) (v / 4)).map fun g => some (g, ⟨v % 4, Nat.mod_lt v (by decide)⟩)

theorem optIdx_lt {G : Type} [TagCode G] (g : Option (G × Fin 4)) :
    optIdx g < 4 * TagCode.bound G + 1 := by
  match g with
  | none => simp [optIdx]
  | some (g, r) =>
    have := TagCode.idx_lt g
    have := r.isLt
    simp only [optIdx]
    omega

theorem optDec_idx {G : Type} [TagCode G] (g : Option (G × Fin 4)) :
    optDec (optIdx g) = some g := by
  match g with
  | none => rfl
  | some (g, r) =>
    have hr := r.isLt
    have h1 : (4 * TagCode.idx g + r.val) / 4 = TagCode.idx g := by omega
    have h2 : (4 * TagCode.idx g + r.val) % 4 = r.val := by omega
    simp only [optIdx, optDec, h1, TagCode.dec_idx, Option.map_some]
    congr 3
    exact Fin.ext h2

instance opt_tagCode {G : Type} [TagCode G] : TagCode (Option (G × Fin 4)) :=
  ⟨optIdx, optDec, 4 * TagCode.bound G + 1, optIdx_lt, optDec_idx⟩

/-- The runs of the instance `(E, n, k)`. -/
def runs0 (E : List (ℕ × ℕ)) (n k : ℕ) : List (T0 × ℕ) :=
  (T0.rz, 0) :: (E.flatMap (fun e => [(T0.ra, e.1), (T0.rb, e.2)]) ++
    [(T0.re, 0), (T0.rf, 0), (T0.rn, n), (T0.rg, 0), (T0.rk, k)])

/-- The states of the reader of a code: start, edge boundary, first
endpoint, second endpoint, number of vertices, target, done. -/
inductive Q0
  | s0
  | e0
  | eu
  | ev
  | nn
  | kk
  | dd
  deriving DecidableEq

instance q0_fintype : Fintype Q0 :=
  ⟨{.s0, .e0, .eu, .ev, .nn, .kk, .dd}, fun x => by cases x <;> simp⟩

/-- The reader of a code. It writes the word of `runs0`, a mark for each unit
of the number of vertices, and one more mark at the end. -/
def t0δ : Q0 → Bool → Q0 × List (Option (Lt T0))
  | .s0, true => (.eu, [some (.e .rz)])
  | .s0, false => (.nn, [some (.e .rz), some (.e .re), some (.e .rf)])
  | .e0, true => (.eu, [])
  | .e0, false => (.nn, [some (.e .re), some (.e .rf)])
  | .eu, true => (.eu, [some .u])
  | .eu, false => (.ev, [some (.e .ra)])
  | .ev, true => (.ev, [some .u])
  | .ev, false => (.e0, [some (.e .rb)])
  | .nn, true => (.nn, [none, some .u])
  | .nn, false => (.kk, [some (.e .rn), some (.e .rg)])
  | .kk, true => (.kk, [some .u])
  | .kk, false => (.dd, [some (.e .rk)])
  | .dd, _ => (.dd, [])

/-- The end-of-input output: unfinished runs are closed. -/
def t0Fin : Q0 → List (Option (Lt T0))
  | .s0 => [some (.e .rz), some (.e .re), some (.e .rf), some (.e .rn), some (.e .rg), some (.e .rk),
      none]
  | .e0 => [some (.e .re), some (.e .rf), some (.e .rn), some (.e .rg), some (.e .rk), none]
  | .eu => [some (.e .ra), some (.e .rb), some (.e .re), some (.e .rf), some (.e .rn), some (.e .rg),
      some (.e .rk), none]
  | .ev => [some (.e .rb), some (.e .re), some (.e .rf), some (.e .rn), some (.e .rg), some (.e .rk),
      none]
  | .nn => [some (.e .rn), some (.e .rg), some (.e .rk), none]
  | .kk => [some (.e .rk), none]
  | .dd => [none]

def tk0 : T0 → Bool
  | .rz => true
  | _ => false

def sel0 : T0 → Bool
  | .re => true
  | .rf => true
  | .rg => true
  | _ => false

def tk1 : Option (T0 × Fin 4) → Bool
  | some (.rz, r) => decide (r.val = 1)
  | _ => false

def sel1 : Option (T0 × Fin 4) → Bool
  | none => true
  | _ => false

/-! ### The writer of the complement -/

/-- The phases of the writer. -/
inductive CP
  | E
  | I1
  | J1
  | I2
  | J2
  | N
  | I3
  | J3
  | K
  deriving DecidableEq

instance cp_fintype : Fintype CP :=
  ⟨{.E, .I1, .J1, .I2, .J2, .N, .I3, .J3, .K}, fun x => by cases x <;> simp⟩

/-- Whether an edge excludes the pair, from the four equalities of its
raised endpoints with `x` and `y`. -/
def kill (dir ax ay bx by' : Bool) : Bool :=
  if dir then (ax && by') || (ay && bx) else (ax || ay) && (bx || by')

/-- The writer. It reads the word of the runs after two rounds; the copies
are indexed by `(y, x)`. In each copy it collects whether some edge excludes
the pair, whether `x < y` and whether `x ≠ 0`, writes the edge `(x, y)` if
the pair survives, and in the last copy writes the end of the code. -/
def cδ (dir : Bool) : CP × Bool × Bool × Bool →
    Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))) → (CP × Bool × Bool × Bool) × List Bool
  | s, none => (s, [])
  | (.E, _, _, bad), some (.e (some (some (.ra, ri), rj))) =>
    ((.E, decide (ri.val = 2), decide (rj.val = 2), bad), [])
  | (.E, p, q, bad), some (.e (some (some (.rb, ri), rj))) =>
    ((.E, false, false, bad || kill dir p q (decide (ri.val = 2)) (decide (rj.val = 2))), [])
  | (.E, _, _, bad), some (.e (some (some (.re, _), _))) => ((.I1, false, false, bad), [])
  | (.I1, _, q, bad), some .u => ((.I1, true, q, bad), [])
  | (.I1, p, _, bad), some (.e (some (none, rj))) => ((.J1, p, decide (2 ≤ rj.val), bad), [])
  | (.J1, p, q, bad), some (.e (some (some (.rf, _), _))) =>
    ((.I2, !bad && q && (!dir || p), false, false),
      if !bad && q && (!dir || p) then [true] else [])
  | (.I2, p, q, bad), some .u => ((.I2, p, q, bad), if p then [true] else [])
  | (.I2, p, q, bad), some (.e (some (none, _))) => ((.J2, p, q, bad), if p then [false] else [])
  | (.J2, p, q, bad), some .u => ((.J2, p, q, bad), if p then [true] else [])
  | (.J2, p, _, _), some (.e none) => ((.N, false, false, false), if p then [false] else [])
  | (.N, _, _, _), some (.e (some (some (.rn, ri), rj))) =>
    ((.N, decide (ri.val = 1) && decide (rj.val = 1), false, false), [])
  | (.N, p, q, bad), some (.e (some (some (.rg, _), _))) =>
    ((.I3, p, q, bad), if p then [false] else [])
  | (.I3, p, q, bad), some .u => ((.I3, p, q, bad), if p then [true] else [])
  | (.I3, p, q, bad), some (.e (some (none, _))) =>
    ((.J3, p, q, bad), if p then [true, false] else [])
  | (.J3, p, q, bad), some (.e none) => ((.K, p, q, bad), [])
  | (.K, p, q, bad), some .u => ((.K, p, q, bad), if p then [true] else [])
  | (.K, p, _, _), some (.e (some (some (.rk, _), _))) =>
    ((.E, false, false, false), if p then [true] else [])
  | s, _ => (s, [])

/-- The transformation of codes: `(E, n, k) ↦ (cgE dir n E, n + 1, k + 1)`. -/
def cgRed (dir : Bool) (w : List Bool) : List Bool :=
  Universal.trRun (cδ dir) (fun _ => []) (.E, false, false, false)
    (roundF tk1 sel1 (roundF tk0 sel0 (Universal.trRun t0δ t0Fin .s0 w)))

end Clq

end

/-! ## Part 2. Graph theory: the complement, the bridge to Mathlib, sanity checks -/

section

open Turing Computability

namespace Clq

open ISet CnfS

/-! ### The complement edge lists -/

theorem cg_edgeBad_false (x y : ℕ) (e : ℕ × ℕ) : edgeBad false x y e = true ↔
    (e.1 + 1 = x ∨ e.1 + 1 = y) ∧ (e.2 + 1 = x ∨ e.2 + 1 = y) := by
  simp [edgeBad]

theorem cg_edgeBad_true (x y : ℕ) (e : ℕ × ℕ) : edgeBad true x y e = true ↔
    (e.1 + 1 = x ∧ e.2 + 1 = y) ∨ (e.1 + 1 = y ∧ e.2 + 1 = x) := by
  simp [edgeBad]

theorem cg_pairOk (dir : Bool) (E : List (ℕ × ℕ)) (x y : ℕ) : pairOk dir E x y = true ↔
    x < y ∧ (dir = true → x ≠ 0) ∧ ∀ e ∈ E, ¬ edgeBad dir x y e = true := by
  cases dir <;> simp [pairOk, and_assoc]

/-- membership in the complement edge list -/
theorem mem_cgE (dir : Bool) (n : ℕ) (E : List (ℕ × ℕ)) (x y : ℕ) :
    (x, y) ∈ cgE dir n E ↔ y ≤ n ∧ pairOk dir E x y = true := by
  unfold cgE
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨y', hy', x', -, h⟩
    by_cases hp : pairOk dir E x' y' = true
    · simp only [hp, ite_true, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, hp⟩
    · simp [hp] at h
  · rintro ⟨hy, hp⟩
    have hlt := ((cg_pairOk dir E x y).mp hp).1
    exact ⟨y, by omega, x, by omega, by simp [hp]⟩

theorem cgE_zero (dir : Bool) (E : List (ℕ × ℕ)) : cgE dir 0 E = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  rintro ⟨x, y⟩ h
  rw [mem_cgE, cg_pairOk] at h
  omega

/-- loop-freeness of the complement lists (both directions) -/
theorem cgE_loopless (dir : Bool) (n : ℕ) (E : List (ℕ × ℕ)) :
    ∀ e ∈ cgE dir n E, e.1 ≠ e.2 := by
  rintro ⟨x, y⟩ h
  rw [mem_cgE, cg_pairOk] at h
  exact Nat.ne_of_lt h.2.1

/-! ### Raising and lowering vertex sets -/

theorem cg_mem_up (S : Finset ℕ) (v : ℕ) :
    v + 1 ∈ insert 0 (S.image (· + 1)) ↔ v ∈ S := by
  simp

theorem cg_up_cases {S : Finset ℕ} {x : ℕ} (h : x ∈ insert 0 (S.image (· + 1))) :
    x = 0 ∨ ∃ u ∈ S, x = u + 1 := by
  rcases Finset.mem_insert.mp h with rfl | h
  · exact Or.inl rfl
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨u, hu, rfl⟩

theorem cg_up_lt {n : ℕ} {S : Finset ℕ} (hS : ∀ v ∈ S, v < n) :
    ∀ v ∈ insert 0 (S.image (· + 1)), v < n + 1 := by
  intro v hv
  rcases cg_up_cases hv with rfl | ⟨u, hu, rfl⟩
  · omega
  · have := hS u hu
    omega

theorem cg_card_up (S : Finset ℕ) : (insert 0 (S.image (· + 1))).card = S.card + 1 := by
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun a b h => Nat.succ.inj h)]

theorem cg_mem_down {n : ℕ} {S : Finset ℕ} (hS : ∀ v ∈ S, v < n + 1) (v : ℕ) :
    v ∈ (Finset.range n).filter (fun v => v + 1 ∈ S) ↔ v + 1 ∈ S := by
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have := hS _ h
  omega

theorem cg_card_down {n : ℕ} {S : Finset ℕ} (hS : ∀ v ∈ S, v < n + 1) :
    S.card ≤ ((Finset.range n).filter (fun v => v + 1 ∈ S)).card + 1 := by
  have hsub : S ⊆ insert 0 (((Finset.range n).filter (fun v => v + 1 ∈ S)).image (· + 1)) := by
    intro v hv
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · exact Finset.mem_insert_self _ _
    · obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
      rw [cg_mem_up, cg_mem_down hS]
      exact hv
  have := Finset.card_le_card hsub
  rw [cg_card_up] at this
  exact this

/-! ### The two transformations -/

/-- IS -> Clique -/
theorem hasIndepSet_iff_hasClique_cg (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    HasIndepSet n E k ↔ HasClique (n + 1) (cgE false n E) (k + 1) := by
  constructor
  · rintro ⟨S, ⟨hS, hE⟩, hk⟩
    have key : ∀ a ∈ insert 0 (S.image (· + 1)), ∀ b ∈ insert 0 (S.image (· + 1)), a < b →
        (a, b) ∈ cgE false n E := by
      intro a ha b hb hab
      rw [mem_cgE, cg_pairOk]
      have hb' := cg_up_lt hS b hb
      refine ⟨by omega, hab, by simp, ?_⟩
      intro e he hbad
      rw [cg_edgeBad_false] at hbad
      refine hE e he ⟨?_, ?_⟩
      · rw [← cg_mem_up]
        rcases hbad.1 with h | h <;> rw [h] <;> assumption
      · rw [← cg_mem_up]
        rcases hbad.2 with h | h <;> rw [h] <;> assumption
    refine ⟨insert 0 (S.image (· + 1)), ⟨cg_up_lt hS, ?_⟩, ?_⟩
    · intro a ha b hb hab
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact Or.inl (key a ha b hb h)
      · exact Or.inr (key b hb a ha h)
    · rw [cg_card_up]
      omega
  · rintro ⟨S, ⟨hS, hC⟩, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact hasIndepSet_zero _ _
    have key : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ e ∈ E,
        ¬ ((e.1 + 1 = a ∨ e.1 + 1 = b) ∧ (e.2 + 1 = a ∨ e.2 + 1 = b)) := by
      intro a ha b hb hab e he hbad
      rcases hC a ha b hb hab with h | h
      · rw [mem_cgE, cg_pairOk] at h
        exact h.2.2.2 e he ((cg_edgeBad_false _ _ _).mpr hbad)
      · rw [mem_cgE, cg_pairOk] at h
        exact h.2.2.2 e he ((cg_edgeBad_false _ _ _).mpr ⟨hbad.1.symm, hbad.2.symm⟩)
    refine ⟨(Finset.range n).filter (fun v => v + 1 ∈ S), ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    · rintro e he ⟨h1, h2⟩
      rw [cg_mem_down hS] at h1 h2
      by_cases hne : e.1 = e.2
      · obtain ⟨v, hv, hvne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) (e.1 + 1)
        exact key _ h1 v hv (Ne.symm hvne) e he ⟨Or.inl rfl, Or.inl (by rw [hne])⟩
      · exact key _ h1 _ h2 (by omega) e he ⟨Or.inl rfl, Or.inr rfl⟩
    · have := cg_card_down hS
      omega

/-- Clique -> IS -/
theorem hasClique_iff_hasIndepSet_cg (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    HasClique n E k ↔ HasIndepSet (n + 1) (cgE true n E) (k + 1) := by
  constructor
  · rintro ⟨S, ⟨hS, hC⟩, hk⟩
    refine ⟨insert 0 (S.image (· + 1)), ⟨cg_up_lt hS, ?_⟩, ?_⟩
    · rintro ⟨x, y⟩ he ⟨h1, h2⟩
      rw [mem_cgE, cg_pairOk] at he
      obtain ⟨-, hxy, hx0, hok⟩ := he
      rcases cg_up_cases h1 with rfl | ⟨u, hu, rfl⟩
      · exact hx0 rfl rfl
      rcases cg_up_cases h2 with rfl | ⟨v, hv, rfl⟩
      · omega
      rcases hC u hu v hv (by omega) with h | h
      · exact hok _ h ((cg_edgeBad_true _ _ _).mpr (Or.inl ⟨rfl, rfl⟩))
      · exact hok _ h ((cg_edgeBad_true _ _ _).mpr (Or.inr ⟨rfl, rfl⟩))
    · rw [cg_card_up]
      omega
  · rintro ⟨S, ⟨hS, hE⟩, hk⟩
    have key : ∀ u, u + 1 ∈ S → ∀ v, v + 1 ∈ S → u < v → (u, v) ∈ E ∨ (v, u) ∈ E := by
      intro u hu v hv huv
      have hnot : (u + 1, v + 1) ∉ cgE true n E := fun h => hE _ h ⟨hu, hv⟩
      rw [mem_cgE, cg_pairOk] at hnot
      have hv' := hS _ hv
      by_contra hcon
      refine hnot ⟨by omega, by omega, fun _ => by omega, ?_⟩
      intro e he hbad
      rw [cg_edgeBad_true] at hbad
      obtain ⟨a, b⟩ := e
      rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : a = u := by simpa using h1
        obtain rfl : b = v := by simpa using h2
        exact hcon (Or.inl he)
      · obtain rfl : a = v := by simpa using h1
        obtain rfl : b = u := by simpa using h2
        exact hcon (Or.inr he)
    refine ⟨(Finset.range n).filter (fun v => v + 1 ∈ S), ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    · intro u hu v hv huv
      rw [cg_mem_down hS] at hu hv
      rcases Nat.lt_or_gt_of_ne huv with h | h
      · exact key u hu v hv h
      · exact (key v hv u hu h).symm
    · have := cg_card_down hS
      omega

/-! ### Soundness of the code -/

/-- soundness of the code -/
theorem encodeIS_mem_clique (E : List (ℕ × ℕ)) (n k : ℕ) :
    encodeIS E n k ∈ Clique ↔ HasClique n E k := by
  show HasClique (decodeIS (encodeIS E n k)).2.1 (decodeIS (encodeIS E n k)).1
    (decodeIS (encodeIS E n k)).2.2 ↔ _
  rw [decodeIS_encodeIS]

/-! ### The semantics is the standard one -/

/-- Mathlib bridge -/
theorem isClq_iff_simpleGraph (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) :
    IsClq n E S ↔ (∀ v ∈ S, v < n) ∧
      (SimpleGraph.fromRel fun a b : ℕ => (a, b) ∈ E).IsClique (S : Set ℕ) := by
  unfold IsClq
  refine and_congr_right fun _ => ?_
  rw [SimpleGraph.isClique_iff]
  constructor
  · intro h a ha b hb hab
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hab, h a ha b hb hab⟩
  · intro h a ha b hb hab
    have := h (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
    rw [SimpleGraph.fromRel_adj] at this
    exact this.2

/-- "at least k" is the same as "exactly k" -/
theorem hasClique_iff_card_eq (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    HasClique n E k ↔ ∃ S : Finset ℕ, IsClq n E S ∧ S.card = k := by
  constructor
  · rintro ⟨S, ⟨hS, hC⟩, hk⟩
    obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hk
    exact ⟨T, ⟨fun v hv => hS v (hT hv), fun u hu v hv => hC u (hT hu) v (hT hv)⟩, hcard⟩
  · rintro ⟨S, hS, hk⟩
    exact ⟨S, hS, hk.ge⟩

theorem hasClique_iff_isNClique (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    HasClique n E k ↔ ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧
      (SimpleGraph.fromRel fun a b : ℕ => (a, b) ∈ E).IsNClique k S := by
  rw [hasClique_iff_card_eq]
  refine exists_congr fun S => ?_
  rw [isClq_iff_simpleGraph, SimpleGraph.isNClique_iff, and_assoc]

/-- conventions: loops, orientation, repeated and out-of-range edges are irrelevant -/
theorem isClq_congr {n : ℕ} {E E' : List (ℕ × ℕ)} (S : Finset ℕ)
    (h : ∀ u v : ℕ, u < n → v < n → u ≠ v →
      ((u, v) ∈ E ∨ (v, u) ∈ E ↔ (u, v) ∈ E' ∨ (v, u) ∈ E')) :
    IsClq n E S ↔ IsClq n E' S := by
  unfold IsClq
  refine and_congr_right fun hS => ?_
  constructor
  · intro hC u hu v hv huv
    exact (h u v (hS u hu) (hS v hv) huv).mp (hC u hu v hv huv)
  · intro hC u hu v hv huv
    exact (h u v (hS u hu) (hS v hv) huv).mpr (hC u hu v hv huv)

theorem isClq_filter (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset ℕ) :
    IsClq n E S ↔ IsClq n (E.filter fun e => decide (e.1 ≠ e.2 ∧ e.1 < n ∧ e.2 < n)) S := by
  refine isClq_congr S fun u v hu hv huv => ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨h, huv, hu, hv⟩
    · exact Or.inr ⟨h, Ne.symm huv, hv, hu⟩
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h.1

/-- a clique in the complement of a loop-free graph is an independent set and conversely: for
a graph without loops, the cliques are the independent sets of any list `E'` that contains
exactly the non-adjacent pairs -/
theorem isClq_iff_isIndep_of_compl {n : ℕ} {E E' : List (ℕ × ℕ)} (S : Finset ℕ)
    (h : ∀ u v : ℕ, u < n → v < n → ((u, v) ∈ E' ↔ u ≠ v ∧ (u, v) ∉ E ∧ (v, u) ∉ E)) :
    IsClq n E S ↔ IsIndep n E' S := by
  unfold IsClq IsIndep
  refine and_congr_right fun hS => ?_
  constructor
  · rintro hC ⟨u, v⟩ he ⟨hu, hv⟩
    obtain ⟨huv, h1, h2⟩ := (h u v (hS u hu) (hS v hv)).mp he
    rcases hC u hu v hv huv with h' | h'
    · exact h1 h'
    · exact h2 h'
  · intro hI u hu v hv huv
    by_contra hcon
    rw [not_or] at hcon
    exact hI (u, v) ((h u v (hS u hu) (hS v hv)).mpr ⟨huv, hcon.1, hcon.2⟩) ⟨hu, hv⟩

/-! ### Sanity checks -/

/-- sanity -/
theorem hasClique_zero (n : ℕ) (E : List (ℕ × ℕ)) : HasClique n E 0 :=
  ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _)⟩, Nat.zero_le _⟩

theorem hasClique_mono {n k k' : ℕ} {E : List (ℕ × ℕ)} (h : k ≤ k') :
    HasClique n E k' → HasClique n E k := by
  rintro ⟨S, hS, hk⟩
  exact ⟨S, hS, h.trans hk⟩

theorem not_hasClique_of_lt {n k : ℕ} (E : List (ℕ × ℕ)) (h : n < k) : ¬ HasClique n E k := by
  rintro ⟨S, ⟨hS, -⟩, hk⟩
  have hsub : S ⊆ Finset.range n := fun v hv => Finset.mem_range.mpr (hS v hv)
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  omega

theorem hasClique_one {n : ℕ} (E : List (ℕ × ℕ)) (h : 0 < n) : HasClique n E 1 := by
  refine ⟨{0}, ⟨?_, ?_⟩, by simp⟩
  · intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact h
  · intro u hu v hv huv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv
    exact absurd rfl huv

theorem nil_mem_clique : ([] : List Bool) ∈ Clique := hasClique_zero _ _

theorem triangle_mem_clique : encodeIS [(0, 1), (1, 2), (0, 2)] 3 3 ∈ Clique := by
  rw [encodeIS_mem_clique]
  refine ⟨{0, 1, 2}, ⟨by decide, by decide⟩, by decide⟩

theorem cg_full {n : ℕ} {E : List (ℕ × ℕ)} {S : Finset ℕ} (hS : IsClq n E S)
    (hk : n ≤ S.card) : S = Finset.range n :=
  Finset.eq_of_subset_of_card_le (fun v hv => Finset.mem_range.mpr (hS.1 v hv))
    (by rw [Finset.card_range]; exact hk)

theorem path_notMem_clique : encodeIS [(0, 1), (1, 2)] 3 3 ∉ Clique := by
  rw [encodeIS_mem_clique]
  rintro ⟨S, hS, hk⟩
  have hfull := cg_full hS hk
  have := hS.2 0 (by rw [hfull]; decide) 2 (by rw [hfull]; decide) (by decide)
  revert this
  decide

theorem loop_notMem_clique : encodeIS [(0, 0), (1, 1)] 2 2 ∉ Clique := by
  rw [encodeIS_mem_clique]
  rintro ⟨S, hS, hk⟩
  have hfull := cg_full hS hk
  have := hS.2 0 (by rw [hfull]; decide) 1 (by rw [hfull]; decide) (by decide)
  revert this
  decide

theorem clique_ne_zero : Clique ≠ (0 : Language Bool) := fun h => by
  have := nil_mem_clique
  rw [h] at this
  exact this

theorem clique_ne_top : Clique ≠ (⊤ : Language Bool) := fun h =>
  path_notMem_clique (h ▸ trivial)

end Clq

end

/-! ## Part 3. One round: repeat, compare with the counter, read back -/

section

open Turing Computability

namespace Clq

open ISet CnfS

/-! ### The instruction stream -/

theorem rd_ti_append {G : Type} [TagCode G] (tk sel : G → Bool) (l₁ l₂ : List (Lt G)) :
    Universal.trRun (tiδ tk sel) (fun _ => []) () (l₁ ++ l₂) =
      Universal.trRun (tiδ tk sel) (fun _ => []) () l₁ ++
        Universal.trRun (tiδ tk sel) (fun _ => []) () l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    show (tiδ tk sel () a).2 ++ Universal.trRun (tiδ tk sel) (fun _ => []) () (l ++ l₂) =
      ((tiδ tk sel () a).2 ++ _) ++ _
    rw [ih, List.append_assoc]

/-- The instructions of a run without the tick. -/
def rd_ins0 {G : Type} [TagCode G] (sel : G → Bool) (r : G × ℕ) : List AbsI :=
  (List.replicate r.2 [AbsI.lit true, .down]).flatten ++
    ([.lit false, .emitC, .lit false, .up] ++
    ((List.replicate (TagCode.idx r.1) (AbsI.lit true) ++ [.lit false]) ++
    (if sel r.1 then [.down, .emitC, .lit false, .up] else [])))

/-- The instructions of a run. -/
def rd_ins {G : Type} [TagCode G] (tk sel : G → Bool) (r : G × ℕ) : List AbsI :=
  (List.replicate r.2 [AbsI.lit true, .down]).flatten ++ (tiδ tk sel () (Lt.e r.1)).2

theorem rd_ti_units {G : Type} [TagCode G] (tk sel : G → Bool) (x : ℕ) :
    Universal.trRun (tiδ tk sel) (fun _ => []) () (List.replicate x Lt.u) =
      (List.replicate x [AbsI.lit true, .down]).flatten := by
  induction x with
  | zero => rfl
  | succ x ih =>
    show [AbsI.lit true, .down] ++
      Universal.trRun (tiδ tk sel) (fun _ => []) () (List.replicate x Lt.u) = _
    rw [ih, List.replicate_succ, List.flatten_cons]

theorem rd_wd_cons {G : Type} (r : G × ℕ) (L : List (G × ℕ)) :
    wd (r :: L) = List.replicate r.2 Lt.u ++ ([Lt.e r.1] ++ wd L) := by
  simp [wd]

theorem rd_wd_append {G : Type} (A B : List (G × ℕ)) : wd (A ++ B) = wd A ++ wd B := by
  simp [wd]

theorem rd_ti_wd {G : Type} [TagCode G] (tk sel : G → Bool) (L : List (G × ℕ)) :
    Universal.trRun (tiδ tk sel) (fun _ => []) () (wd L) = L.flatMap (rd_ins tk sel) := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [rd_wd_cons, rd_ti_append, rd_ti_append, rd_ti_units, ih, List.flatMap_cons, rd_ins,
      List.append_assoc]
    congr 2
    exact List.append_nil _

theorem rd_ti_rep {G : Type} [TagCode G] (tk sel : G → Bool) (L : List (G × ℕ)) (m : ℕ) :
    Universal.trRun (tiδ tk sel) (fun _ => []) () (List.replicate m (wd L)).flatten =
      (List.replicate m (L.flatMap (rd_ins tk sel))).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, rd_ti_append, ih, rd_ti_wd, List.replicate_succ,
      List.flatten_cons]

/-! ### The counter machine -/

theorem rd_abs_units (rest : List AbsI) (x c t : ℕ) :
    absF ((List.replicate x [AbsI.lit true, .down]).flatten ++ rest) c t =
      List.replicate x true ++ absF rest (c - x) (t + min x c) := by
  induction x generalizing c t with
  | zero => simp
  | succ x ih =>
    cases c with
    | zero =>
      show true :: absF ((List.replicate x [AbsI.lit true, .down]).flatten ++ rest) 0 t = _
      rw [ih]
      simp [List.replicate_succ]
    | succ c =>
      show true :: absF ((List.replicate x [AbsI.lit true, .down]).flatten ++ rest) c (t + 1) = _
      rw [ih]
      have h1 : c + 1 - (x + 1) = c - x := by omega
      have h2 : t + min (x + 1) (c + 1) = t + 1 + min x c := by omega
      rw [h1, h2]
      rfl

theorem rd_abs_lits (rest : List AbsI) (k c t : ℕ) :
    absF (List.replicate k (AbsI.lit true) ++ rest) c t =
      List.replicate k true ++ absF rest c t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show true :: absF (List.replicate k (AbsI.lit true) ++ rest) c t = _
    rw [ih]
    rfl

/-- The bits written for a run in copy `i`. -/
def rd_out {G : Type} [TagCode G] (sel : G → Bool) (i : ℕ) (r : G × ℕ) : List Bool :=
  List.replicate r.2 true ++ false :: (List.replicate (i + 1 - r.2) true ++
    false :: (List.replicate (TagCode.idx r.1) true ++
    false :: (if sel r.1 then List.replicate i true ++ [false] else [])))

theorem rd_abs_mid (rest : List AbsI) (c t : ℕ) :
    absF ([AbsI.lit false, .emitC, .lit false, .up] ++ rest) c t =
      false :: (List.replicate c true ++ false :: absF rest (c + t) 0) := rfl

theorem rd_abs_ins0 {G : Type} [TagCode G] (sel : G → Bool) (r : G × ℕ) (rest : List AbsI)
    (i : ℕ) :
    absF (rd_ins0 sel r ++ rest) (i + 1) 0 = rd_out sel i r ++ absF rest (i + 1) 0 := by
  obtain ⟨g, x⟩ := r
  have hc : i + 1 - x + (0 + min x (i + 1)) = i + 1 := by omega
  simp only [rd_ins0, List.append_assoc]
  rw [rd_abs_units, rd_abs_mid, hc, rd_abs_lits]
  cases hs : sel g
  · simp only [rd_out, hs, Bool.false_eq_true, ite_false, List.nil_append,
      List.append_assoc, List.cons_append]
    rfl
  · simp only [rd_out, hs, ite_true, List.append_assoc, List.cons_append,
      List.nil_append]
    rfl

theorem rd_abs_tail {G : Type} [TagCode G] (tk sel : G → Bool) (L : List (G × ℕ))
    (hL : ∀ r ∈ L, tk r.1 = false) (rest : List AbsI) (i : ℕ) :
    absF (L.flatMap (rd_ins tk sel) ++ rest) (i + 1) 0 =
      L.flatMap (rd_out sel i) ++ absF rest (i + 1) 0 := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    have hr : rd_ins tk sel r = rd_ins0 sel r := by
      simp [rd_ins, rd_ins0, tiδ, hL r List.mem_cons_self]
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, hr, rd_abs_ins0,
      ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)), List.append_assoc]

theorem rd_abs_copy {G : Type} [TagCode G] (tk sel : G → Bool) (g₀ : G) (L' : List (G × ℕ))
    (h₀ : tk g₀ = true) (hL : ∀ r ∈ L', tk r.1 = false) (rest : List AbsI) (i : ℕ) :
    absF (((g₀, 0) :: L').flatMap (rd_ins tk sel) ++ rest) i 0 =
      ((g₀, 0) :: L').flatMap (rd_out sel i) ++ absF rest (i + 1) 0 := by
  have hr : rd_ins tk sel (g₀, 0) = AbsI.tick :: rd_ins0 sel (g₀, 0) := by
    simp [rd_ins, rd_ins0, tiδ, h₀]
  rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, hr]
  show absF (rd_ins0 sel (g₀, 0) ++ _) (i + 1) 0 = _
  rw [rd_abs_ins0, rd_abs_tail tk sel L' hL, List.append_assoc]

theorem rd_abs_all {G : Type} [TagCode G] (tk sel : G → Bool) (g₀ : G) (L' : List (G × ℕ))
    (h₀ : tk g₀ = true) (hL : ∀ r ∈ L', tk r.1 = false) (rest : List AbsI) (m s : ℕ) :
    absF ((List.replicate m (((g₀, 0) :: L').flatMap (rd_ins tk sel))).flatten ++ rest) s 0 =
      (List.range' s m).flatMap (fun i => ((g₀, 0) :: L').flatMap (rd_out sel i)) ++
        absF rest (s + m) 0 := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc,
      rd_abs_copy tk sel g₀ L' h₀ hL, ih, List.range'_succ, List.flatMap_cons, List.append_assoc]
    have hs : s + 1 + m = s + (m + 1) := by omega
    rw [hs]
    simp only [List.flatMap_cons, List.append_assoc]

/-! ### The reader -/

/-- The letters read from the bits of a run in copy `i`. -/
def rd_tpo {G : Type} [TagCode G] (tk sel : G → Bool) (i : ℕ) (r : G × ℕ) :
    List (Option (Lt (Option (G × Fin 4)))) :=
  List.replicate r.2 (some Lt.u) ++ some (Lt.e (some (r.1, cls (i + 1 - r.2)))) ::
    ((if tk r.1 then [none] else []) ++
    (if sel r.1 then List.replicate i (some Lt.u) ++ [some (Lt.e none)] else []))

theorem rd_tp_U {G : Type} [TagCode G] (tk sel : G → Bool) (r : Fin 4)
    (j : Fin (TagCode.bound G + 1)) (x : ℕ) (rest : List Bool) :
    Universal.trRun (tpδ tk sel) (fun _ => []) (.U, r, j) (List.replicate x true ++ rest) =
      List.replicate x (some Lt.u) ++
        Universal.trRun (tpδ tk sel) (fun _ => []) (.U, r, j) rest := by
  induction x with
  | zero => rfl
  | succ x ih =>
    show some Lt.u :: Universal.trRun (tpδ tk sel) (fun _ => []) (.U, r, j)
      (List.replicate x true ++ rest) = _
    rw [ih]
    rfl

theorem rd_tp_X {G : Type} [TagCode G] (tk sel : G → Bool) (r : Fin 4)
    (j : Fin (TagCode.bound G + 1)) (x : ℕ) (rest : List Bool) :
    Universal.trRun (tpδ tk sel) (fun _ => []) (.X, r, j) (List.replicate x true ++ rest) =
      List.replicate x (some Lt.u) ++
        Universal.trRun (tpδ tk sel) (fun _ => []) (.X, r, j) rest := by
  induction x with
  | zero => rfl
  | succ x ih =>
    show some Lt.u :: Universal.trRun (tpδ tk sel) (fun _ => []) (.X, r, j)
      (List.replicate x true ++ rest) = _
    rw [ih]
    rfl

theorem rd_clsInc (a : ℕ) : clsInc (cls a) = cls (a + 1) := by
  apply Fin.ext
  simp only [clsInc, cls]
  omega

theorem rd_tp_R {G : Type} [TagCode G] (tk sel : G → Bool) (a : ℕ)
    (j : Fin (TagCode.bound G + 1)) (d : ℕ) (rest : List Bool) :
    Universal.trRun (tpδ tk sel) (fun _ => []) (.R, cls a, j) (List.replicate d true ++ rest) =
      Universal.trRun (tpδ tk sel) (fun _ => []) (.R, cls (a + d), j) rest := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    show Universal.trRun (tpδ tk sel) (fun _ => []) (.R, clsInc (cls a), j)
      (List.replicate d true ++ rest) = _
    rw [rd_clsInc, ih]
    congr 4
    omega

theorem rd_tp_T {G : Type} [TagCode G] (tk sel : G → Bool) (r : Fin 4) (d : ℕ)
    (rest : List Bool) (j : Fin (TagCode.bound G + 1)) (h : j.val + d ≤ TagCode.bound G) :
    Universal.trRun (tpδ tk sel) (fun _ => []) (.T, r, j) (List.replicate d true ++ rest) =
      Universal.trRun (tpδ tk sel) (fun _ => []) (.T, r, ⟨j.val + d, Nat.lt_succ_of_le h⟩)
        rest := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    have hj : j.val < TagCode.bound G := by omega
    have hf : finInc j = ⟨j.val + 1, Nat.succ_lt_succ hj⟩ := by
      simp only [finInc, hj, dite_true]
    show Universal.trRun (tpδ tk sel) (fun _ => []) (.T, r, finInc j)
      (List.replicate d true ++ rest) = _
    rw [hf, ih _ (by show j.val + 1 + d ≤ _; omega)]
    congr 3
    apply Fin.ext
    show j.val + 1 + d = j.val + (d + 1)
    omega

theorem rd_tp_Tf {G : Type} [TagCode G] (tk sel : G → Bool) (r : Fin 4) (g : G)
    (rest : List Bool) (j : Fin (TagCode.bound G + 1)) (hj : j.val = TagCode.idx g) :
    Universal.trRun (tpδ tk sel) (fun _ => []) (.T, r, j) (false :: rest) =
      some (Lt.e (some (g, r))) :: ((if tk g then [none] else []) ++
        Universal.trRun (tpδ tk sel) (fun _ => []) (if sel g then .X else .U, 0, 0) rest) := by
  have h : tpδ tk sel (.T, r, j) false = ((if sel g then .X else .U, 0, 0),
      some (Lt.e (some (g, r))) :: (if tk g then [none] else [])) := by
    simp only [tpδ, hj, TagCode.dec_idx]
  show (tpδ tk sel (.T, r, j) false).2 ++
    Universal.trRun (tpδ tk sel) (fun _ => []) (tpδ tk sel (.T, r, j) false).1 rest = _
  rw [h]
  rfl

theorem rd_tp_out {G : Type} [TagCode G] (tk sel : G → Bool) (i : ℕ) (r : G × ℕ)
    (rest : List Bool) :
    Universal.trRun (tpδ tk sel) (fun _ => []) (.U, 0, 0) (rd_out sel i r ++ rest) =
      rd_tpo tk sel i r ++ Universal.trRun (tpδ tk sel) (fun _ => []) (.U, 0, 0) rest := by
  obtain ⟨g, x⟩ := r
  have hb := TagCode.idx_lt g
  simp only [rd_out, rd_tpo, List.append_assoc, List.cons_append]
  rw [rd_tp_U]
  show _ ++ Universal.trRun (tpδ tk sel) (fun _ => []) (.R, cls 0, 0) _ = _
  rw [rd_tp_R]
  show _ ++ Universal.trRun (tpδ tk sel) (fun _ => []) (.T, cls (0 + (i + 1 - x)), 0) _ = _
  rw [rd_tp_T tk sel _ _ _ 0 (by show 0 + _ ≤ _; omega), rd_tp_Tf tk sel _ g _ _ (by simp),
    Nat.zero_add]
  cases hs : sel g
  · simp
  · simp only [ite_true, List.append_assoc]
    rw [rd_tp_X]
    rfl

theorem rd_tp_list {G : Type} [TagCode G] (tk sel : G → Bool) (i : ℕ) (L : List (G × ℕ))
    (rest : List Bool) :
    Universal.trRun (tpδ tk sel) (fun _ => []) (.U, 0, 0) (L.flatMap (rd_out sel i) ++ rest) =
      L.flatMap (rd_tpo tk sel i) ++
        Universal.trRun (tpδ tk sel) (fun _ => []) (.U, 0, 0) rest := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, rd_tp_out, ih,
      List.append_assoc]

theorem rd_tp_all {G : Type} [TagCode G] (tk sel : G → Bool) (I : List ℕ) (L : List (G × ℕ))
    (rest : List Bool) :
    Universal.trRun (tpδ tk sel) (fun _ => []) (.U, 0, 0)
        (I.flatMap (fun i => L.flatMap (rd_out sel i)) ++ rest) =
      I.flatMap (fun i => L.flatMap (rd_tpo tk sel i)) ++
        Universal.trRun (tpδ tk sel) (fun _ => []) (.U, 0, 0) rest := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, rd_tp_list, ih,
      List.append_assoc]

/-! ### Letters and marks of the result -/

theorem rd_fm_rep {A : Type} (x : ℕ) (a : A) :
    (List.replicate x (some a)).filterMap id = List.replicate x a := by
  induction x with
  | zero => rfl
  | succ x ih => simp [List.replicate_succ]

theorem rd_cnt_rep {A : Type} (x : ℕ) (a : A) :
    (List.replicate x (some a)).countP Option.isNone = 0 := by
  induction x with
  | zero => rfl
  | succ x ih => rw [List.replicate_succ, List.countP_cons, ih]; rfl

theorem rd_fm_tpo {G : Type} [TagCode G] (tk sel : G → Bool) (i : ℕ) (r : G × ℕ) :
    (rd_tpo tk sel i r).filterMap id =
      wd ((some (r.1, cls (i + 1 - r.2)), r.2) :: (if sel r.1 then [(none, i)] else [])) := by
  obtain ⟨g, x⟩ := r
  cases ht : tk g <;> cases hs : sel g <;>
    simp [rd_tpo, wd, List.filterMap_append, ht, hs]

theorem rd_cnt_tpo {G : Type} [TagCode G] (tk sel : G → Bool) (i : ℕ) (r : G × ℕ) :
    (rd_tpo tk sel i r).countP Option.isNone = if tk r.1 then 1 else 0 := by
  obtain ⟨g, x⟩ := r
  cases ht : tk g <;> cases hs : sel g <;>
    simp [rd_tpo, rd_cnt_rep, List.countP_append, ht, hs]

theorem rd_fm_list {G : Type} [TagCode G] (tk sel : G → Bool) (i : ℕ) (L : List (G × ℕ)) :
    (L.flatMap (rd_tpo tk sel i)).filterMap id =
      wd (L.flatMap fun r =>
        (some (r.1, cls (i + 1 - r.2)), r.2) :: (if sel r.1 then [(none, i)] else [])) := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.filterMap_append, rd_wd_append, ih, rd_fm_tpo]

theorem rd_fm_all {G : Type} [TagCode G] (tk sel : G → Bool) (I : List ℕ) (L : List (G × ℕ)) :
    (I.flatMap fun i => L.flatMap (rd_tpo tk sel i)).filterMap id =
      wd (I.flatMap fun i => L.flatMap fun r =>
        (some (r.1, cls (i + 1 - r.2)), r.2) :: (if sel r.1 then [(none, i)] else [])) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.filterMap_append, rd_wd_append, ih, rd_fm_list]

theorem rd_cnt_tail {G : Type} [TagCode G] (tk sel : G → Bool) (i : ℕ) (L : List (G × ℕ))
    (hL : ∀ r ∈ L, tk r.1 = false) :
    (L.flatMap (rd_tpo tk sel i)).countP Option.isNone = 0 := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.flatMap_cons, List.countP_append, rd_cnt_tpo, hL r List.mem_cons_self,
      ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))]
    rfl

theorem rd_cnt_all {G : Type} [TagCode G] (tk sel : G → Bool) (I : List ℕ) (g₀ : G)
    (L' : List (G × ℕ)) (h₀ : tk g₀ = true) (hL : ∀ r ∈ L', tk r.1 = false) :
    (I.flatMap fun i => ((g₀, 0) :: L').flatMap (rd_tpo tk sel i)).countP Option.isNone =
      I.length := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.flatMap_cons, List.countP_append,
      rd_cnt_tpo, rd_cnt_tail tk sel i L' hL, h₀, List.length_cons]
    simp only [ite_true]
    omega

/-- One round, on marked words: if the letters of `z` spell the word of the runs `(g₀, 0) :: L'`, where the
first run is the only one with `tk`, and `z` has `m` marks, then the letters of `roundF tk sel z` spell the
word of `rnd m sel ((g₀, 0) :: L')` and it has again `m` marks. -/
theorem round_spec {G : Type} [TagCode G] (tk sel : G → Bool) (z : List (Option (Lt G))) (m : ℕ)
    (g₀ : G) (L' : List (G × ℕ))
    (hz : z.filterMap id = wd ((g₀, 0) :: L')) (hm : z.countP Option.isNone = m)
    (h₀ : tk g₀ = true) (hL : ∀ r ∈ L', tk r.1 = false) :
    (roundF tk sel z).filterMap id = wd (rnd m sel ((g₀, 0) :: L')) ∧
      (roundF tk sel z).countP Option.isNone = m := by
  have h : roundF tk sel z =
      (List.range' 0 m).flatMap fun i => ((g₀, 0) :: L').flatMap (rd_tpo tk sel i) := by
    have h1 := rd_abs_all tk sel g₀ L' h₀ hL [] m 0
    have h2 := rd_tp_all tk sel (List.range' 0 m) ((g₀, 0) :: L') []
    rw [List.append_nil] at h1 h2
    rw [roundF, CSat.repFun, hz, hm, rd_ti_rep, h1.trans (List.append_nil _)]
    exact h2.trans (List.append_nil _)
  rw [h, rd_fm_all, rd_cnt_all tk sel _ g₀ L' h₀ hL, List.length_range', rnd,
    List.range_eq_range']
  exact ⟨rfl, rfl⟩

end Clq

end

/-! ## Part 4. The reader of a code -/

section

open Turing Computability

namespace Clq

open ISet CnfS

/-- The letters after the edge list. -/
def rr_tl (n k : ℕ) : List (Lt T0) :=
  Lt.e .re :: Lt.e .rf :: (List.replicate n Lt.u ++
    Lt.e .rn :: Lt.e .rg :: (List.replicate k Lt.u ++ [Lt.e .rk]))

/-- The letters of the edge list. -/
def rr_we (E : List (ℕ × ℕ)) : List (Lt T0) :=
  E.flatMap fun e => List.replicate e.1 Lt.u ++ Lt.e .ra :: (List.replicate e.2 Lt.u ++ [Lt.e .rb])

/-- The letters of the current edge that are already written. -/
def rr_done : DMode → List (Lt T0)
  | .e0 => []
  | .eu u => List.replicate u Lt.u
  | .ev u v => List.replicate u Lt.u ++ Lt.e .ra :: List.replicate v Lt.u

/-- The transducer state of a decoder state. -/
def rr_st : DMode → Q0
  | .e0 => .e0
  | .eu _ => .eu
  | .ev _ _ => .ev

theorem rr_wd_runs0 (E : List (ℕ × ℕ)) (n k : ℕ) :
    wd (runs0 E n k) = Lt.e .rz :: (rr_we E ++ rr_tl n k) := by
  have h : ∀ E : List (ℕ × ℕ),
      wd (E.flatMap (fun e => [(T0.ra, e.1), (T0.rb, e.2)])) = rr_we E := by
    intro E
    induction E with
    | nil => rfl
    | cons e E ih =>
      have ih' := ih
      simp only [wd, rr_we] at ih' ⊢
      simp [List.flatMap_cons, ih']
  have h2 : wd (runs0 E n k) = Lt.e .rz ::
      (wd (E.flatMap (fun e => [(T0.ra, e.1), (T0.rb, e.2)])) ++ rr_tl n k) := by
    simp [wd, runs0, rr_tl, List.flatMap_append]
  rw [h2, h]

theorem rr_dd (w : List Bool) : Universal.trRun t0δ t0Fin .dd w = [none] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- The letters of a marked word. -/
def rr_out (l : List (Option (Lt T0))) : List (Lt T0) := l.filterMap id

theorem rr_out_some (a : Lt T0) (l : List (Option (Lt T0))) :
    rr_out (some a :: l) = a :: rr_out l := rfl

theorem rr_out_none (l : List (Option (Lt T0))) : rr_out (none :: l) = rr_out l := rfl

theorem rr_kk (w : List Bool) :
    rr_out (Universal.trRun t0δ t0Fin .kk w) = List.replicate (decK w) Lt.u ++ [Lt.e .rk] ∧
      (Universal.trRun t0δ t0Fin .kk w).countP Option.isNone = 1 := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons a w ih =>
    cases a with
    | false =>
      change rr_out ((some (Lt.e T0.rk)) :: Universal.trRun t0δ t0Fin .dd w) = _ ∧
        ((some (Lt.e T0.rk)) :: Universal.trRun t0δ t0Fin .dd w).countP Option.isNone = 1
      rw [rr_dd]
      exact ⟨rfl, rfl⟩
    | true =>
      change rr_out ((some Lt.u) :: Universal.trRun t0δ t0Fin .kk w) =
          List.replicate (decK w + 1) Lt.u ++ [Lt.e .rk] ∧
        ((some Lt.u) :: Universal.trRun t0δ t0Fin .kk w).countP Option.isNone = 1
      simp [rr_out_some, ih.1, ih.2, List.replicate_succ]

theorem rr_nn (w : List Bool) :
    rr_out (Universal.trRun t0δ t0Fin .nn w) =
        List.replicate (decN w).1 Lt.u ++
          Lt.e .rn :: Lt.e .rg :: (List.replicate (decN w).2 Lt.u ++ [Lt.e .rk]) ∧
      (Universal.trRun t0δ t0Fin .nn w).countP Option.isNone = (decN w).1 + 1 := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons a w ih =>
    cases a with
    | false =>
      change rr_out ((some (Lt.e T0.rn)) :: (some (Lt.e T0.rg)) ::
          Universal.trRun t0δ t0Fin .kk w) =
          List.replicate 0 Lt.u ++
            Lt.e .rn :: Lt.e .rg :: (List.replicate (decK w) Lt.u ++ [Lt.e .rk]) ∧
        ((some (Lt.e T0.rn)) :: (some (Lt.e T0.rg)) ::
          Universal.trRun t0δ t0Fin .kk w).countP Option.isNone = 0 + 1
      simp [rr_out_some, (rr_kk w).1, (rr_kk w).2]
    | true =>
      change rr_out (none :: (some Lt.u) :: Universal.trRun t0δ t0Fin .nn w) =
          List.replicate ((decN w).1 + 1) Lt.u ++
            Lt.e .rn :: Lt.e .rg :: (List.replicate (decN w).2 Lt.u ++ [Lt.e .rk]) ∧
        (none :: (some Lt.u) :: Universal.trRun t0δ t0Fin .nn w).countP Option.isNone =
          (decN w).1 + 1 + 1
      simp [rr_out_some, rr_out_none, ih.1, ih.2, List.replicate_succ]

theorem rr_run (w : List Bool) : ∀ m : DMode, ∃ E' : List (ℕ × ℕ),
    rr_done m ++ rr_out (Universal.trRun t0δ t0Fin (rr_st m) w) =
        rr_we E' ++ rr_tl (decG m w).2.1 (decG m w).2.2 ∧
      (Universal.trRun t0δ t0Fin (rr_st m) w).countP Option.isNone = (decG m w).2.1 + 1 ∧
      (E' = (decG m w).1 ∨ (decG m w).2.1 = 0) := by
  induction w with
  | nil =>
    intro m
    cases m with
    | e0 => exact ⟨[], rfl, rfl, Or.inl rfl⟩
    | eu u =>
      refine ⟨[(u, 0)], ?_, rfl, Or.inr rfl⟩
      change List.replicate u Lt.u ++ rr_out (t0Fin .eu) = rr_we [(u, 0)] ++ rr_tl 0 0
      simp [rr_we, rr_tl, t0Fin, rr_out]
    | ev u v =>
      refine ⟨[(u, v)], ?_, rfl, Or.inr rfl⟩
      change (List.replicate u Lt.u ++ Lt.e .ra :: List.replicate v Lt.u) ++ rr_out (t0Fin .ev) =
        rr_we [(u, v)] ++ rr_tl 0 0
      simp [rr_we, rr_tl, t0Fin, rr_out]
  | cons a w ih =>
    intro m
    cases m with
    | e0 =>
      cases a with
      | false =>
        refine ⟨[], ?_, ?_, Or.inl rfl⟩
        · change rr_out ((some (Lt.e T0.re)) :: (some (Lt.e T0.rf)) ::
            Universal.trRun t0δ t0Fin .nn w) = rr_tl (decN w).1 (decN w).2
          simp [rr_out_some, (rr_nn w).1, rr_tl]
        · change ((some (Lt.e T0.re)) :: (some (Lt.e T0.rf)) ::
            Universal.trRun t0δ t0Fin .nn w).countP Option.isNone = (decN w).1 + 1
          simp [(rr_nn w).2]
      | true => exact ih (.eu 0)
    | eu u =>
      cases a with
      | false =>
        obtain ⟨E', h1, h2, h3⟩ := ih (.ev u 0)
        refine ⟨E', ?_, ?_, h3⟩
        · change List.replicate u Lt.u ++
              rr_out ((some (Lt.e T0.ra)) :: Universal.trRun t0δ t0Fin .ev w) =
            rr_we E' ++ rr_tl (decG (.ev u 0) w).2.1 (decG (.ev u 0) w).2.2
          rw [← h1]
          simp [rr_done, rr_st, rr_out_some]
        · change ((some (Lt.e T0.ra)) :: Universal.trRun t0δ t0Fin .ev w).countP Option.isNone =
            (decG (.ev u 0) w).2.1 + 1
          rw [← h2]
          simp [rr_st]
      | true =>
        obtain ⟨E', h1, h2, h3⟩ := ih (.eu (u + 1))
        refine ⟨E', ?_, ?_, h3⟩
        · change List.replicate u Lt.u ++
              rr_out ((some Lt.u) :: Universal.trRun t0δ t0Fin .eu w) =
            rr_we E' ++ rr_tl (decG (.eu (u + 1)) w).2.1 (decG (.eu (u + 1)) w).2.2
          rw [← h1]
          simp [rr_done, rr_st, rr_out_some, List.replicate_succ']
        · change ((some Lt.u) :: Universal.trRun t0δ t0Fin .eu w).countP Option.isNone =
            (decG (.eu (u + 1)) w).2.1 + 1
          rw [← h2]
          simp [rr_st]
    | ev u v =>
      cases a with
      | false =>
        obtain ⟨E', h1, h2, h3⟩ := ih .e0
        refine ⟨(u, v) :: E', ?_, ?_, ?_⟩
        · change (List.replicate u Lt.u ++ Lt.e .ra :: List.replicate v Lt.u) ++
              rr_out ((some (Lt.e T0.rb)) :: Universal.trRun t0δ t0Fin .e0 w) =
            rr_we ((u, v) :: E') ++ rr_tl (decG .e0 w).2.1 (decG .e0 w).2.2
          have h1' : rr_out (Universal.trRun t0δ t0Fin .e0 w) =
              rr_we E' ++ rr_tl (decG .e0 w).2.1 (decG .e0 w).2.2 := h1
          rw [rr_out_some, h1']
          simp [rr_we]
        · change ((some (Lt.e T0.rb)) :: Universal.trRun t0δ t0Fin .e0 w).countP Option.isNone =
            (decG .e0 w).2.1 + 1
          rw [← h2]
          simp [rr_st]
        · rcases h3 with h3 | h3
          · exact Or.inl (by rw [h3]; rfl)
          · exact Or.inr h3
      | true =>
        obtain ⟨E', h1, h2, h3⟩ := ih (.ev u (v + 1))
        refine ⟨E', ?_, ?_, h3⟩
        · change (List.replicate u Lt.u ++ Lt.e .ra :: List.replicate v Lt.u) ++
              rr_out ((some Lt.u) :: Universal.trRun t0δ t0Fin .ev w) =
            rr_we E' ++ rr_tl (decG (.ev u (v + 1)) w).2.1 (decG (.ev u (v + 1)) w).2.2
          rw [← h1]
          simp [rr_done, rr_st, rr_out_some, List.replicate_succ']
        · change ((some Lt.u) :: Universal.trRun t0δ t0Fin .ev w).countP Option.isNone =
            (decG (.ev u (v + 1)) w).2.1 + 1
          rw [← h2]
          simp [rr_st]

/-- The reader writes, for every bitstring `w`, the marked word of an instance with the decoded number of
vertices and target; its edge list is the decoded one, except possibly when the number of vertices is `0`
(an unfinished last edge is closed). -/
theorem reader_spec (w : List Bool) :
    ∃ E' : List (ℕ × ℕ),
      (Universal.trRun t0δ t0Fin .s0 w).filterMap id =
        wd (runs0 E' (decodeIS w).2.1 (decodeIS w).2.2) ∧
      (Universal.trRun t0δ t0Fin .s0 w).countP Option.isNone = (decodeIS w).2.1 + 1 ∧
      (E' = (decodeIS w).1 ∨ (decodeIS w).2.1 = 0) := by
  cases w with
  | nil => exact ⟨[], rfl, rfl, Or.inl rfl⟩
  | cons a w =>
    cases a with
    | false =>
      refine ⟨[], ?_, ?_, Or.inl rfl⟩
      · change rr_out ((some (Lt.e T0.rz)) :: (some (Lt.e T0.re)) :: (some (Lt.e T0.rf)) ::
          Universal.trRun t0δ t0Fin .nn w) = wd (runs0 [] (decN w).1 (decN w).2)
        rw [rr_wd_runs0]
        simp [rr_out_some, (rr_nn w).1, rr_we, rr_tl]
      · change ((some (Lt.e T0.rz)) :: (some (Lt.e T0.re)) :: (some (Lt.e T0.rf)) ::
          Universal.trRun t0δ t0Fin .nn w).countP Option.isNone = (decN w).1 + 1
        simp [(rr_nn w).2]
    | true =>
      obtain ⟨E', h1, h2, h3⟩ := rr_run w (.eu 0)
      refine ⟨E', ?_, ?_, h3⟩
      · change rr_out ((some (Lt.e T0.rz)) :: Universal.trRun t0δ t0Fin .eu w) =
          wd (runs0 E' (decG (.eu 0) w).2.1 (decG (.eu 0) w).2.2)
        have h1' : rr_out (Universal.trRun t0δ t0Fin .eu w) =
            rr_we E' ++ rr_tl (decG (.eu 0) w).2.1 (decG (.eu 0) w).2.2 := h1
        rw [rr_wd_runs0, rr_out_some, h1']
      · change ((some (Lt.e T0.rz)) :: Universal.trRun t0δ t0Fin .eu w).countP Option.isNone =
          (decG (.eu 0) w).2.1 + 1
        rw [← h2]
        simp [rr_st]

end Clq

end

/-! ## Part 5. The writer of the complement -/

section

open Turing Computability

namespace Clq

open ISet CnfS

/-! ### The writer: correctness -/

/-- The run of the writer. -/
abbrev wr_run (dir : Bool) (s : CP × Bool × Bool × Bool)
    (w : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) : List Bool :=
  Universal.trRun (cδ dir) (fun _ => []) s w

theorem wr_none (dir : Bool) (s : CP × Bool × Bool × Bool) : cδ dir s none = (s, []) := by
  obtain ⟨ph, p, q, bad⟩ := s
  cases ph <;> rfl

theorem wr_filter (dir : Bool) (z : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4)))))
    (s : CP × Bool × Bool × Bool) :
    wr_run dir s z = wr_run dir s ((z.filterMap id).map some) := by
  induction z generalizing s with
  | nil => rfl
  | cons a z ih =>
    cases a with
    | none =>
      show (cδ dir s none).2 ++ wr_run dir (cδ dir s none).1 z = _
      rw [wr_none]
      exact ih s
    | some a =>
      show (cδ dir s (some a)).2 ++ wr_run dir (cδ dir s (some a)).1 z =
        (cδ dir s (some a)).2 ++ wr_run dir (cδ dir s (some a)).1 ((z.filterMap id).map some)
      rw [ih]

/-! #### Comparison classes -/

theorem wr_cls_two (r : ℕ) : (cls r).val = 2 ↔ r = 2 := by
  show min r 3 = 2 ↔ r = 2
  omega

theorem wr_cls_one (r : ℕ) : (cls r).val = 1 ↔ r = 1 := by
  show min r 3 = 1 ↔ r = 1
  omega

theorem wr_cls_ge (r : ℕ) : 2 ≤ (cls r).val ↔ 2 ≤ r := by
  show 2 ≤ min r 3 ↔ 2 ≤ r
  omega

theorem wr_dec_two (i a : ℕ) : decide ((cls (i + 1 - a)).val = 2) = decide (a + 1 = i) := by
  rw [decide_eq_decide, wr_cls_two]
  omega

theorem wr_kill (dir : Bool) (i j a b : ℕ) :
    kill dir (decide ((cls (i + 1 - a)).val = 2)) (decide ((cls (j + 1 - a)).val = 2))
      (decide ((cls (i + 1 - b)).val = 2)) (decide ((cls (j + 1 - b)).val = 2)) =
      edgeBad dir i j (a, b) := by
  rw [wr_dec_two, wr_dec_two, wr_dec_two, wr_dec_two]
  rfl

/-! #### Units -/

theorem wr_u_E (dir : Bool) (p q b : Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.E, p, q, b) (List.replicate x (some Lt.u) ++ rest) =
      wr_run dir (.E, p, q, b) rest := by
  induction x with
  | zero => rfl
  | succ x ih => exact ih

theorem wr_u_J1 (dir : Bool) (p q b : Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.J1, p, q, b) (List.replicate x (some Lt.u) ++ rest) =
      wr_run dir (.J1, p, q, b) rest := by
  induction x with
  | zero => rfl
  | succ x ih => exact ih

theorem wr_u_N (dir : Bool) (p q b : Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.N, p, q, b) (List.replicate x (some Lt.u) ++ rest) =
      wr_run dir (.N, p, q, b) rest := by
  induction x with
  | zero => rfl
  | succ x ih => exact ih

theorem wr_u_J3 (dir : Bool) (p q b : Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.J3, p, q, b) (List.replicate x (some Lt.u) ++ rest) =
      wr_run dir (.J3, p, q, b) rest := by
  induction x with
  | zero => rfl
  | succ x ih => exact ih

theorem wr_u_I1 (dir : Bool) (p q b : Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.I1, p, q, b) (List.replicate x (some Lt.u) ++ rest) =
      wr_run dir (.I1, p || decide (x ≠ 0), q, b) rest := by
  induction x generalizing p with
  | zero => simp
  | succ x ih =>
    have h : (p || decide (x + 1 ≠ 0)) = true := by simp
    rw [h]
    exact ih true

theorem wr_u_I2 (dir : Bool) (p q b : Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.I2, p, q, b) (List.replicate x (some Lt.u) ++ rest) =
      (if p then List.replicate x true else []) ++ wr_run dir (.I2, p, q, b) rest := by
  cases p
  · induction x with
    | zero => rfl
    | succ x ih => exact ih
  · induction x with
    | zero => rfl
    | succ x ih =>
      show true :: wr_run dir (.I2, true, q, b) (List.replicate x (some Lt.u) ++ rest) = _
      rw [ih]
      rfl

theorem wr_u_J2 (dir : Bool) (p q b : Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.J2, p, q, b) (List.replicate x (some Lt.u) ++ rest) =
      (if p then List.replicate x true else []) ++ wr_run dir (.J2, p, q, b) rest := by
  cases p
  · induction x with
    | zero => rfl
    | succ x ih => exact ih
  · induction x with
    | zero => rfl
    | succ x ih =>
      show true :: wr_run dir (.J2, true, q, b) (List.replicate x (some Lt.u) ++ rest) = _
      rw [ih]
      rfl

theorem wr_u_I3 (dir : Bool) (p q b : Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.I3, p, q, b) (List.replicate x (some Lt.u) ++ rest) =
      (if p then List.replicate x true else []) ++ wr_run dir (.I3, p, q, b) rest := by
  cases p
  · induction x with
    | zero => rfl
    | succ x ih => exact ih
  · induction x with
    | zero => rfl
    | succ x ih =>
      show true :: wr_run dir (.I3, true, q, b) (List.replicate x (some Lt.u) ++ rest) = _
      rw [ih]
      rfl

theorem wr_u_K (dir : Bool) (p q b : Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.K, p, q, b) (List.replicate x (some Lt.u) ++ rest) =
      (if p then List.replicate x true else []) ++ wr_run dir (.K, p, q, b) rest := by
  cases p
  · induction x with
    | zero => rfl
    | succ x ih => exact ih
  · induction x with
    | zero => rfl
    | succ x ih =>
      show true :: wr_run dir (.K, true, q, b) (List.replicate x (some Lt.u) ++ rest) = _
      rw [ih]
      rfl

/-! #### Words of runs -/

theorem wr_wd_nil {G : Type} (rest : List (Option (Lt G))) :
    (wd ([] : List (G × ℕ))).map some ++ rest = rest := rfl

theorem wr_wd_cons {G : Type} (g : G) (x : ℕ) (L : List (G × ℕ))
    (rest : List (Option (Lt G))) :
    (wd ((g, x) :: L)).map some ++ rest =
      List.replicate x (some Lt.u) ++ some (Lt.e g) :: ((wd L).map some ++ rest) := by
  simp [wd]

theorem wr_wd_append {G : Type} (L₁ L₂ : List (G × ℕ)) (rest : List (Option (Lt G))) :
    (wd (L₁ ++ L₂)).map some ++ rest = (wd L₁).map some ++ ((wd L₂).map some ++ rest) := by
  simp [wd]

theorem wr_wd_flatMap {G α : Type} (l : List α) (f : α → List (G × ℕ)) :
    wd (l.flatMap f) = l.flatMap fun a => wd (f a) := by
  simp [wd, List.flatMap_assoc]

/-! #### The edges -/

/-- The runs of the edges in the copy `(j, i)`. -/
def wr_eruns (E : List (ℕ × ℕ)) (i j : ℕ) :
    List (Option (Option (T0 × Fin 4) × Fin 4) × ℕ) :=
  E.flatMap fun e => [(some (some (T0.ra, cls (i + 1 - e.1)), cls (j + 1 - e.1)), e.1),
    (some (some (T0.rb, cls (i + 1 - e.2)), cls (j + 1 - e.2)), e.2)]

theorem wr_edges (dir : Bool) (i j : ℕ) (E : List (ℕ × ℕ)) (bad : Bool)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.E, false, false, bad) ((wd (wr_eruns E i j)).map some ++ rest) =
      wr_run dir (.E, false, false, bad || E.any (edgeBad dir i j)) rest := by
  induction E generalizing bad with
  | nil => simp [wr_eruns, wd]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    have h : wr_eruns ((a, b) :: E) i j =
        (some (some (T0.ra, cls (i + 1 - a)), cls (j + 1 - a)), a) ::
        (some (some (T0.rb, cls (i + 1 - b)), cls (j + 1 - b)), b) :: wr_eruns E i j := rfl
    rw [h, wr_wd_cons, wr_wd_cons, wr_u_E]
    show wr_run dir (.E, decide ((cls (i + 1 - a)).val = 2), decide ((cls (j + 1 - a)).val = 2),
      bad) _ = _
    rw [wr_u_E]
    show wr_run dir (.E, false, false, bad || kill dir (decide ((cls (i + 1 - a)).val = 2))
      (decide ((cls (j + 1 - a)).val = 2)) (decide ((cls (i + 1 - b)).val = 2))
      (decide ((cls (j + 1 - b)).val = 2))) _ = _
    rw [ih, wr_kill, List.any_cons, Bool.or_assoc]

/-! #### A group -/

/-- The runs of the copy `(j, i)`. -/
def wr_group (E : List (ℕ × ℕ)) (n k i j : ℕ) :
    List (Option (Option (T0 × Fin 4) × Fin 4) × ℕ) :=
  (some (some (T0.rz, cls (i + 1 - 0)), cls (j + 1 - 0)), 0) :: (wr_eruns E i j ++
    [(some (some (T0.re, cls (i + 1 - 0)), cls (j + 1 - 0)), 0),
      (some (none, cls (j + 1 - i)), i), (none, j),
      (some (some (T0.rf, cls (i + 1 - 0)), cls (j + 1 - 0)), 0),
      (some (none, cls (j + 1 - i)), i), (none, j),
      (some (some (T0.rn, cls (i + 1 - n)), cls (j + 1 - n)), n),
      (some (some (T0.rg, cls (i + 1 - 0)), cls (j + 1 - 0)), 0),
      (some (none, cls (j + 1 - i)), i), (none, j),
      (some (some (T0.rk, cls (i + 1 - k)), cls (j + 1 - k)), k)])

theorem wr_rnd (E : List (ℕ × ℕ)) (n k : ℕ) :
    rnd (n + 1) sel1 (rnd (n + 1) sel0 (runs0 E n k)) =
      (List.range (n + 1)).flatMap fun j => (List.range (n + 1)).flatMap fun i =>
        wr_group E n k i j := by
  unfold rnd
  refine List.flatMap_congr fun j _ => ?_
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun i _ => ?_
  simp [runs0, wr_group, wr_eruns, sel0, sel1, List.flatMap_assoc]

/-- The trailer of the code. -/
def wr_trailer (n k : ℕ) : List Bool :=
  false :: (List.replicate (n + 1) true ++ false :: List.replicate (k + 1) true)

theorem wr_ok (dir : Bool) (E : List (ℕ × ℕ)) (i j : ℕ) :
    (!(false || E.any (edgeBad dir i j)) && decide (2 ≤ (cls (j + 1 - i)).val) &&
      (!dir || (false || decide (i ≠ 0)))) = pairOk dir E i j := by
  have h : decide (2 ≤ (cls (j + 1 - i)).val) = decide (i < j) := by
    rw [decide_eq_decide, wr_cls_ge]
    omega
  rw [h]
  unfold pairOk
  cases dir <;> cases E.any (edgeBad _ i j) <;> cases decide (i < j) <;>
    cases decide (i ≠ 0) <;> rfl

theorem wr_last (i j n : ℕ) :
    (decide ((cls (i + 1 - n)).val = 1) && decide ((cls (j + 1 - n)).val = 1)) =
      decide (i = n ∧ j = n) := by
  rw [← Bool.decide_and, decide_eq_decide, wr_cls_one, wr_cls_one]
  omega

theorem wr_group_run (dir : Bool) (E : List (ℕ × ℕ)) (n k i j : ℕ)
    (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.E, false, false, false) ((wd (wr_group E n k i j)).map some ++ rest) =
      (if pairOk dir E i j then encEdge (i, j) else []) ++
        ((if i = n ∧ j = n then wr_trailer n k else []) ++
          wr_run dir (.E, false, false, false) rest) := by
  unfold wr_group
  simp only [wr_wd_cons, wr_wd_append, wr_wd_nil, List.replicate_zero, List.nil_append]
  show wr_run dir (.E, false, false, false) (List.map some (wd (wr_eruns E i j)) ++ _) = _
  rw [wr_edges]
  show wr_run dir (.I1, false, false, _) _ = _
  rw [wr_u_I1]
  show wr_run dir (.J1, _, decide (2 ≤ (cls (j + 1 - i)).val), _) _ = _
  rw [wr_u_J1]
  show wr_run dir (.J1, _, _, _) _ = _
  show (if (!(false || E.any (edgeBad dir i j)) && decide (2 ≤ (cls (j + 1 - i)).val) &&
      (!dir || (false || decide (i ≠ 0)))) then [true] else []) ++
    wr_run dir (.I2, (!(false || E.any (edgeBad dir i j)) &&
      decide (2 ≤ (cls (j + 1 - i)).val) && (!dir || (false || decide (i ≠ 0)))), false, false)
      _ = _
  rw [wr_ok, wr_u_I2]
  show _ ++ (_ ++ ((if pairOk dir E i j then [false] else []) ++
    wr_run dir (.J2, pairOk dir E i j, false, false) _)) = _
  rw [wr_u_J2]
  show _ ++ (_ ++ (_ ++ (_ ++ ((if pairOk dir E i j then [false] else []) ++
    wr_run dir (.N, false, false, false) _)))) = _
  rw [wr_u_N]
  show _ ++ (_ ++ (_ ++ (_ ++ (_ ++
    ((if (decide ((cls (i + 1 - n)).val = 1) && decide ((cls (j + 1 - n)).val = 1)) then [false]
        else []) ++
      wr_run dir (.I3, (decide ((cls (i + 1 - n)).val = 1) && decide ((cls (j + 1 - n)).val = 1)),
        false, false) _))))) = _
  rw [wr_last, wr_u_I3]
  show _ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++
    ((if decide (i = n ∧ j = n) then [true, false] else []) ++
      wr_run dir (.J3, decide (i = n ∧ j = n), false, false) _))))))) = _
  rw [wr_u_J3]
  show _ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++
      wr_run dir (.K, decide (i = n ∧ j = n), false, false) _))))))) = _
  rw [wr_u_K]
  show _ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++
    ((if decide (i = n ∧ j = n) then [true] else []) ++
      wr_run dir (.E, false, false, false) rest))))))))) = _
  by_cases hp : pairOk dir E i j = true <;> by_cases hl : i = n ∧ j = n
  · obtain ⟨rfl, rfl⟩ := hl
    simp [hp, encEdge, wr_trailer, List.replicate_succ']
  · simp [hp, hl, encEdge]
  · obtain ⟨rfl, rfl⟩ := hl
    simp [hp, wr_trailer, List.replicate_succ']
  · simp [hp, hl]

/-! #### All groups -/

theorem wr_flat {α : Type} (dir : Bool)
    (f : α → List (Lt (Option (Option (T0 × Fin 4) × Fin 4)))) (o : α → List Bool)
    (h : ∀ a rest, wr_run dir (.E, false, false, false) ((f a).map some ++ rest) =
      o a ++ wr_run dir (.E, false, false, false) rest)
    (l : List α) (rest : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4))))) :
    wr_run dir (.E, false, false, false) ((l.flatMap f).map some ++ rest) =
      l.flatMap o ++ wr_run dir (.E, false, false, false) rest := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.append_assoc, h, ih, List.flatMap_cons,
      List.append_assoc]

theorem wr_sum_last (n : ℕ) (a : ℕ → List Bool) (c : Prop) [Decidable c] (t : List Bool) :
    ((List.range (n + 1)).flatMap fun i => a i ++ if i = n ∧ c then t else []) =
      (List.range (n + 1)).flatMap a ++ if c then t else [] := by
  have h : ((List.range n).flatMap fun i => a i ++ if i = n ∧ c then t else []) =
      (List.range n).flatMap a := by
    refine List.flatMap_congr fun i hi => ?_
    have : i ≠ n := (List.mem_range.mp hi).ne
    simp [this]
  rw [List.range_succ, List.flatMap_append, List.flatMap_append, h]
  simp

theorem wr_out (dir : Bool) (E : List (ℕ × ℕ)) (n k : ℕ) :
    ((List.range (n + 1)).flatMap fun j => (List.range (n + 1)).flatMap fun i =>
      (if pairOk dir E i j then encEdge (i, j) else []) ++
        (if i = n ∧ j = n then wr_trailer n k else [])) =
      encodeIS (cgE dir n E) (n + 1) (k + 1) := by
  have h1 : ∀ j, ((List.range (n + 1)).flatMap fun i =>
      (if pairOk dir E i j then encEdge (i, j) else []) ++
        (if i = n ∧ j = n then wr_trailer n k else [])) =
      ((List.range (n + 1)).flatMap fun i => if pairOk dir E i j then encEdge (i, j) else []) ++
        if j = n ∧ True then wr_trailer n k else [] := by
    intro j
    rw [wr_sum_last]
    simp
  simp only [h1]
  rw [wr_sum_last]
  unfold encodeIS cgE wr_trailer
  rw [List.flatMap_assoc]
  simp only [List.flatMap_assoc, ite_true]
  congr 1
  refine List.flatMap_congr fun j _ => List.flatMap_congr fun i _ => ?_
  split <;> simp

/-- The writer, applied to a marked word whose letters spell the runs of an instance after
two rounds, writes the code of the complement instance. -/
theorem writer_spec (dir : Bool) (E : List (ℕ × ℕ)) (n k : ℕ)
    (z : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4)))))
    (hz : z.filterMap id = wd (rnd (n + 1) sel1 (rnd (n + 1) sel0 (runs0 E n k)))) :
    Universal.trRun (cδ dir) (fun _ => []) (.E, false, false, false) z =
      encodeIS (cgE dir n E) (n + 1) (k + 1) := by
  have h := wr_filter dir z (.E, false, false, false)
  rw [hz, wr_rnd, wr_wd_flatMap] at h
  have h2 := wr_flat dir
    (fun j => wd ((List.range (n + 1)).flatMap fun i => wr_group E n k i j))
    (fun j => (List.range (n + 1)).flatMap fun i =>
      (if pairOk dir E i j then encEdge (i, j) else []) ++
        (if i = n ∧ j = n then wr_trailer n k else []))
    (fun j rest => by
      rw [wr_wd_flatMap]
      exact wr_flat dir (fun i => wd (wr_group E n k i j)) _
        (fun i rest => by rw [List.append_assoc]; exact wr_group_run dir E n k i j rest) _ rest)
    (List.range (n + 1)) []
  rw [List.append_nil] at h2
  rw [wr_out] at h2
  exact h.trans (h2.trans (List.append_nil _))

end Clq

end

/-! ## Part 6. The specification of the transformation, computability and the theorems -/

section

open Turing Computability

namespace Clq

open ISet CnfS

/-! ### The specification of the transformation -/

/-- The runs after one round start with the run of the first copy of the
first run. -/
theorem as_rnd_head {G : Type} (m : ℕ) (sel : G → Bool) (g₀ : G) (L' : List (G × ℕ))
    (hs : sel g₀ = false) :
    rnd (m + 1) sel ((g₀, 0) :: L') = (some (g₀, cls 1), 0) ::
      (L'.flatMap (fun r => (some (r.1, cls (0 + 1 - r.2)), r.2) ::
          (if sel r.1 then [(none, 0)] else [])) ++
        (List.range m).flatMap fun i => ((g₀, 0) :: L').flatMap fun r =>
          (some (r.1, cls (i + 1 + 1 - r.2)), r.2) :: (if sel r.1 then [(none, i + 1)] else [])) := by
  unfold rnd
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons, hs]
  rfl

theorem as_cls_ne (i : ℕ) : (cls (i + 1 + 1 - 0)).val ≠ 1 := by
  show min (i + 1 + 1 - 0) 3 ≠ 1
  omega

theorem as_tail0 (E : List (ℕ × ℕ)) (n k : ℕ) :
    ∀ r ∈ E.flatMap (fun e => [(T0.ra, e.1), (T0.rb, e.2)]) ++
      [(T0.re, 0), (T0.rf, 0), (T0.rn, n), (T0.rg, 0), (T0.rk, k)], r.1 ≠ T0.rz := by
  intro r hr
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨e, -, rfl | rfl⟩ | rfl | rfl | rfl | rfl | rfl <;> simp

theorem as_tk0 (g : T0) (h : g ≠ T0.rz) : tk0 g = false := by
  cases g <;> first | rfl | exact absurd rfl h

theorem as_tk1 (g : T0) (r : Fin 4) (h : g ≠ T0.rz ∨ r.val ≠ 1) : tk1 (some (g, r)) = false := by
  rcases h with h | h
  · cases g <;> first | rfl | exact absurd rfl h
  · cases g <;> simp [tk1, h]

theorem as_mem_blk {G : Type} {r : Option (G × Fin 4) × ℕ} {g : G} {c : Fin 4} {x i : ℕ}
    {s : Bool} (h : r ∈ (some (g, c), x) :: (if s then [(none, i)] else [])) :
    r = (some (g, c), x) ∨ r = (none, i) := by
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · cases s
    · exact absurd h List.not_mem_nil
    · exact Or.inr (List.mem_singleton.mp h)

/-- The transformation writes the code of the complement instance of the
decoded instance, for every bitstring. -/
theorem cgRed_spec (dir : Bool) (w : List Bool) :
    cgRed dir w = encodeIS (cgE dir (decodeIS w).2.1 (decodeIS w).1) ((decodeIS w).2.1 + 1)
      ((decodeIS w).2.2 + 1) := by
  obtain ⟨E', h1, h2, h3⟩ := reader_spec w
  generalize (decodeIS w).2.1 = n at h1 h2 h3 ⊢
  generalize (decodeIS w).2.2 = k at h1 ⊢
  have ht := as_tail0 E' n k
  obtain ⟨a1, a2⟩ := round_spec tk0 sel0 _ (n + 1) T0.rz _ h1 h2 rfl
    (fun r hr => as_tk0 _ (ht r hr))
  have hh := as_rnd_head n sel0 T0.rz
    (E'.flatMap (fun e => [(T0.ra, e.1), (T0.rb, e.2)]) ++
      [(T0.re, 0), (T0.rf, 0), (T0.rn, n), (T0.rg, 0), (T0.rk, k)]) rfl
  have a1' := a1
  rw [hh] at a1'
  obtain ⟨b1, -⟩ := round_spec tk1 sel1 _ (n + 1) _ _ a1' a2 rfl (by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r', hr', hr⟩ := List.mem_flatMap.mp hr
      rcases as_mem_blk hr with rfl | rfl
      · exact as_tk1 _ _ (Or.inl (ht r' hr'))
      · rfl
    · obtain ⟨i, -, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨r', hr', hr⟩ := List.mem_flatMap.mp hr
      rcases as_mem_blk hr with rfl | rfl
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact as_tk1 _ _ (Or.inr (as_cls_ne i))
        · exact as_tk1 _ _ (Or.inl (ht r' hr'))
      · rfl)
  rw [← hh] at b1
  have hw := writer_spec dir E' n k _ b1
  have e : cgE dir n E' = cgE dir n (decodeIS w).1 := by
    rcases h3 with h | h
    · rw [h]
    · subst h
      rw [cgE_zero, cgE_zero]
  rw [← e]
  exact hw

/-- On the code of an instance `(E, n, k)` the transformation yields the
code of `(cgE dir n E, n + 1, k + 1)`. -/
theorem cgRed_encodeIS (dir : Bool) (E : List (ℕ × ℕ)) (n k : ℕ) :
    cgRed dir (encodeIS E n k) = encodeIS (cgE dir n E) (n + 1) (k + 1) := by
  rw [cgRed_spec, decodeIS_encodeIS]

/-! ### The transformation is computable in polynomial time -/

theorem round_computable {G : Type} [TagCode G] [Fintype G] (tk sel : G → Bool) :
    Nonempty (TM2ComputableInPolyTime (id : List (Option (Lt G)) → List (Option (Lt G)))
      (id : List (Option (Lt (Option (G × Fin 4)))) → List (Option (Lt (Option (G × Fin 4)))))
      (roundF tk sel)) := by
  obtain ⟨h1⟩ := CSat.repComputable (Lt G)
  have h2 := Universal.transducerComputable (id : List (Lt G) → List (Lt G)) (tiδ tk sel)
    (fun _ => []) ()
  obtain ⟨h3⟩ := absComputable
  have h4 := Universal.transducerComputable (id : List Bool → List Bool) (tpδ tk sel)
    (fun _ => []) (.U, 0, 0)
  exact ⟨compComputableInPolyTime (compComputableInPolyTime (compComputableInPolyTime h1 h2) h3) h4⟩

theorem cgRed_computable (dir : Bool) :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (cgRed dir)) := by
  have h1 := Universal.transducerComputable (id : List Bool → List Bool) t0δ t0Fin .s0
  obtain ⟨h2⟩ := round_computable tk0 sel0
  obtain ⟨h3⟩ := round_computable tk1 sel1
  have h4 := Universal.transducerComputable
    (id : List (Option (Lt (Option (Option (T0 × Fin 4) × Fin 4)))) → _) (cδ dir)
    (fun _ => []) (.E, false, false, false)
  exact CSat.computable_congr
    (compComputableInPolyTime (compComputableInPolyTime (compComputableInPolyTime h1 h2) h3) h4)
    fun _ => rfl

/-! ### Correctness of the two reductions -/

theorem cgRed_mem_clique (w : List Bool) : w ∈ IndependentSet ↔ cgRed false w ∈ Clique := by
  rw [cgRed_spec, encodeIS_mem_clique]
  exact hasIndepSet_iff_hasClique_cg _ _ _

theorem cgRed_mem_independentSet (w : List Bool) :
    w ∈ Clique ↔ cgRed true w ∈ IndependentSet := by
  rw [cgRed_spec, encodeIS_mem]
  exact hasClique_iff_hasIndepSet_cg _ _ _

end Clq

/-! ### The theorems -/

theorem independentSet_reducible_clique : PolyTimeReducible IndependentSet Clique :=
  ⟨Clq.cgRed false, Clq.cgRed_computable false, Clq.cgRed_mem_clique⟩

theorem clique_reducible_independentSet : PolyTimeReducible Clique IndependentSet :=
  ⟨Clq.cgRed true, Clq.cgRed_computable true, Clq.cgRed_mem_independentSet⟩

theorem threeSat_reducible_clique : PolyTimeReducible ThreeSat Clique :=
  polyTimeReducible_trans threeSat_reducible_independentSet independentSet_reducible_clique

theorem vertexCover_reducible_clique : PolyTimeReducible VertexCover Clique :=
  polyTimeReducible_trans vertexCover_reducible_independentSet independentSet_reducible_clique

theorem clique_reducible_vertexCover : PolyTimeReducible Clique VertexCover :=
  polyTimeReducible_trans clique_reducible_independentSet independentSet_reducible_vertexCover

theorem inNP_clique : InNP Clique :=
  inNP_of_reducible clique_reducible_independentSet inNP_independentSet

theorem npHard_clique : NPHard Clique :=
  npHard_of_reducible npHard_independentSet independentSet_reducible_clique

theorem clique_npComplete : NPComplete Clique :=
  ⟨inNP_clique, npHard_clique⟩

theorem pEqNP_iff_inP_clique : PEqNP ↔ InP Clique :=
  pEqNP_iff_npComplete_inP clique_npComplete

end

#print axioms independentSet_reducible_clique
#print axioms clique_reducible_independentSet
#print axioms threeSat_reducible_clique
#print axioms vertexCover_reducible_clique
#print axioms clique_reducible_vertexCover
#print axioms inNP_clique
#print axioms npHard_clique
#print axioms clique_npComplete
#print axioms pEqNP_iff_inP_clique
#print axioms Clq.hasIndepSet_iff_hasClique_cg
#print axioms Clq.hasClique_iff_hasIndepSet_cg
#print axioms Clq.round_spec
#print axioms Clq.reader_spec
#print axioms Clq.writer_spec
#print axioms Clq.cgRed_spec
#print axioms Clq.cgRed_encodeIS
#print axioms Clq.cgRed_computable
#print axioms Clq.encodeIS_mem_clique
#print axioms Clq.isClq_iff_simpleGraph
#print axioms Clq.hasClique_iff_isNClique
#print axioms Clq.hasClique_iff_card_eq
#print axioms Clq.isClq_filter
#print axioms Clq.isClq_iff_isIndep_of_compl
#print axioms Clq.clique_ne_zero
#print axioms Clq.clique_ne_top
#print axioms Clq.cgRed_mem_clique
#print axioms Clq.cgRed_mem_independentSet
#print axioms Clq.round_computable

end PvsNpCertificates
