module

public import PvsNpCertificates.HamCycle
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic

/-!
NP-completeness of UNDIRECTED HAMILTONIAN CYCLE, for the classes of
`Statement.lean`:

    theorem inNP_undirHamCycle : InNP UndirHamCycle
    theorem dirHamCycle_reducible_undirHamCycle :
        PolyTimeReducible DirHamCycle UndirHamCycle
    theorem npHard_undirHamCycle : NPHard UndirHamCycle
    theorem undirHamCycle_npComplete : NPComplete UndirHamCycle
    theorem pEqNP_iff_inP_undirHamCycle : PEqNP ↔ InP UndirHamCycle

All five are proved unconditionally in this file, on top of
`npHard_dirHamCycle` (`HamCycle.lean`). Every stage is complete: (i) the
semantics, its agreement with Mathlib's `SimpleGraph.IsHamiltonian` for
every number of vertices, the soundness of the code and sanity checks; (ii)
membership in NP by a verifier, with a machine-free acceptance predicate,
its soundness for every certificate, its completeness with certificates of
length at most `|x| ^ 2`, and the proof that the verifier is a
polynomial-time machine computing that predicate; (iii) the split graph of a
directed graph and the proof, without machines, that for at least one vertex
it is Hamiltonian exactly when the directed graph has a Hamiltonian cycle,
together with the version for every number of vertices, in which the graph
without vertices is mapped to a triangle; (iv) the reduction as a
polynomial-time function with its specification for every bitstring.
Nothing is conditional and nothing is left unproved. This is classical
material (Karp 1972; the reduction is the textbook vertex splitting, in
which every vertex becomes a path of three vertices). Nothing here bears on
whether P = NP.

The Hamiltonian path problems and the travelling salesman problem are not
formalized.

## The language

Semantic objects (`namespace UHam`). As in `IndependentSet.lean` a graph is
a number `n` of vertices, named `0, …, n - 1`, and a list `E : List (ℕ × ℕ)`;
here a listed pair `(u, v)` with `u ≠ v` and both numbers below `n` is an
EDGE between `u` and `v`, whichever of the two orientations is listed.

    def Adj (E : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
      u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)
    def HasHamCycle (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
      n = 1 ∨ (3 ≤ n ∧ ∃ s : Cycle ℕ, s.Nodup ∧ (∀ v, v ∈ s ↔ v < n) ∧
        s.Chain (Adj E))

`Cycle ℕ` is Mathlib's type of lists up to rotation
(`Mathlib/Data/List/Cycle.lean`). So `HasHamCycle n E` says: there is
exactly one vertex, or there are at least three vertices and some cyclic
arrangement contains every vertex below `n` exactly once and nothing else,
and every entry is adjacent to the entry after it, the last one to the
first. The list form is `UHam.hasHamCycle_iff_list : HasHamCycle n E ↔
n = 1 ∨ (3 ≤ n ∧ ∃ l : List ℕ, HamList (Adj E) (fun v => v < n) l)` with the
predicate `DHam.HamList` of `HamCycle.lean`.

The bridge to Mathlib is proved for EVERY `n`, the cases `0`, `1`, `2`
included, with no hypothesis:

    theorem hasHamCycle_iff_isHamiltonian (n : ℕ) (E : List (ℕ × ℕ)) :
        HasHamCycle n E ↔
          (SimpleGraph.fromRel fun a b : Fin n =>
            ((a : ℕ), (b : ℕ)) ∈ E).IsHamiltonian

`SimpleGraph.fromRel r` is Mathlib's simple graph in which two different
vertices are adjacent iff `r` relates them in one of the two orders, here
the graph on `Fin n` whose adjacency is `Adj E` (`UHam.ub_fromRel_adj`).
`SimpleGraph.IsHamiltonian G`
(`Mathlib/Combinatorics/SimpleGraph/Hamiltonian.lean`) says: if the number
of vertices is not one, some closed walk of `G` is a Hamiltonian cycle (a
cycle that, after its first step, visits every vertex exactly once). For
`3 ≤ n` the statement with the walk spelled out is
`UHam.hasHamCycle_iff_walk`; in its proof the list `a :: m` corresponds to
the closed walk with the support `a :: (m ++ [a])` (`UHam.ub_walk_of_chain`,
`UHam.ub_support_closed`).

The code format and the total decoder are those of Independent Set
(`ISet.encodeIS`, `ISet.decodeIS`), as for `DirHamCycle`: the codes of the
listed pairs, `false`, `true ^ n`, `false`, `true ^ k`, all numbers in
unary, a pair `(u, v)` being `true`, `true ^ u`, `false`, `true ^ v`,
`false`. The third component `k` of the code has no meaning here and is
ignored.

    def UndirHamCycle : Language Bool :=
      {w | UHam.HasHamCycle (ISet.decodeIS w).2.1 (ISet.decodeIS w).1}

Soundness with respect to the semantics: for every `E`, `n`, `k`,
`encodeIS E n k ∈ UndirHamCycle ↔ HasHamCycle n E`
(`UHam.encodeIS_mem_undirHamCycle`).

Conventions a reader must know.

* The conventions for `n ≤ 2` are those of Mathlib. The graph with one
  vertex is Hamiltonian, whatever is listed (`UHam.hasHamCycle_one`); the
  graph without vertices is not (`UHam.not_hasHamCycle_zero`); no graph with
  two vertices is (`UHam.not_hasHamCycle_two`), also when the edge between
  the two vertices is listed in both orientations. This is the effect of the
  case distinction in the definition: the condition on the cyclic
  arrangement alone holds for the graph without vertices
  (`UHam.arrangement_zero`), fails for one vertex
  (`UHam.not_arrangement_one`), and holds for two vertices exactly when they
  are joined by an edge (`UHam.arrangement_two`). The conventions differ
  from those of `DirHamCycle`, where the graph without vertices is a member,
  one vertex needs the loop and two vertices need both arcs.
* Loops are irrelevant (`UHam.hasHamCycle_noLoop`). The orientation in which
  the pairs are listed is irrelevant: reversing all of them changes nothing
  (`UHam.hasHamCycle_swap`), and in general only the adjacency relation
  between vertices matters (`UHam.hasHamCycle_congr`). A pair with a number
  `≥ n` is permitted in a code and cannot be used
  (`UHam.hasHamCycle_filter`). Repeated pairs and the order of the list do
  not matter (`UHam.hasHamCycle_dedup`, `UHam.hasHamCycle_perm`), and
  listing more pairs keeps a Hamiltonian graph Hamiltonian
  (`UHam.hasHamCycle_mono`).
* For `3 ≤ n` the graph is Hamiltonian iff the directed graph whose arcs are
  the listed pairs in both orientations has a Hamiltonian cycle in the sense
  of `HamCycle.lean` (`UHam.hasHamCycle_iff_dir`, with
  `UHam.symE E = E ++ E.map Prod.swap`); in particular a directed
  Hamiltonian cycle on at least three vertices is an undirected one
  (`UHam.hasHamCycle_of_dir`).
* In a member with `3 ≤ n` every vertex has two different neighbours
  (`UHam.hasHamCycle_two_neighbours`). A member is connected, in this form:
  a property of vertices that is passed on to neighbours and holds for one
  vertex holds for all vertices (`UHam.hasHamCycle_closed`).
* Membership of an ill-formed string is membership of the instance that the
  total decoder returns. A string that ends inside the list of pairs (at a
  pair boundary, inside the first number of a pair or inside its second
  number) decodes to the complete pairs read and to `n = 0`
  (`UHam.decodeIS_cut_boundary`, `UHam.decodeIS_cut_first`,
  `UHam.decodeIS_cut_second`) and is NOT a member
  (`UHam.cut_boundary_notMem_undirHamCycle`,
  `UHam.cut_first_notMem_undirHamCycle`,
  `UHam.cut_second_notMem_undirHamCycle`; in general
  `UHam.notMem_undirHamCycle_of_zero`), in particular the empty string
  (`UHam.nil_notMem_undirHamCycle`). A string that ends inside the run for
  `n` decodes to the pairs read and, as `n`, to the number of `true`s read
  so far (`UHam.decodeIS_cut_run`). By the definitions of `ISet.decN` and
  `ISet.decK`, the `true`s after the `false` that ends the run for `n` are
  the ignored component `k`, and whatever follows the next `false` is not
  read.
* All numbers are unary; the binary variant is not formalized.

Sanity checks: the triangle (listed as `(0, 1), (2, 1), (2, 0)`, a string
that is not in `DirHamCycle`), the cycle on four vertices and the complete
graph on four vertices without one edge are members
(`UHam.triangle_mem_undirHamCycle`, `UHam.fourCycle_mem_undirHamCycle`,
`UHam.k4MinusEdge_mem_undirHamCycle`); the path on three vertices, the star
with three leaves and two disjoint triangles are not
(`UHam.path_notMem_undirHamCycle`, `UHam.star_notMem_undirHamCycle`,
`UHam.twoTriangles_notMem_undirHamCycle`); for the small cases see
`UHam.oneVertex_mem_undirHamCycle`, `UHam.twoVertices_notMem_undirHamCycle`
and `UHam.nil_notMem_undirHamCycle`; the language is neither empty nor full
(`UHam.undirHamCycle_ne_zero`, `UHam.undirHamCycle_ne_top`).

## Membership in NP

The certificate is that of the directed problem: the list of the vertices in
the order of the cycle, each written in unary and closed by `false`
(`DHam.encCert`, decoder `DHam.certList`; units after the last `false` are
dropped, the first vertex is not repeated at the end). For an instance with
exactly one vertex every certificate is accepted, in particular the empty
one.

    theorem uV_iff (x c : List Bool) :
        uV (x, c) = true ↔ (decodeIS x).2.1 = 1 ∨ (3 ≤ (decodeIS x).2.1 ∧
          HamList (Adj (decodeIS x).1) (fun v => v < (decodeIS x).2.1)
            (certList c))
    theorem uV_sound (x c : List Bool) (h : uV (x, c) = true) :
        x ∈ UndirHamCycle
    theorem uV_complete (x : List Bool) (h : x ∈ UndirHamCycle) :
        ∃ c : List Bool, c.length ≤ x.length * x.length ∧ uV (x, c) = true
    theorem uV_computable :
        Nonempty (TM2ComputableInPolyTime encodePair encodeBool uV)

`uV_iff` and `uV_sound` hold for every instance string and every
certificate, with no side hypothesis. No new Turing machine is written; the
verifier `UHam.uV` composes machines proved earlier with three transition
tables, the new `UHam.ncδ` and `UHam.uwδ` and the packer `DHam.vpδ` of the
directed verifier:

1. The classifier `UHam.ncδ` (a transducer on `encodePair (x, c)`) follows
   the total decoder on the instance and counts the units of the run for `n`
   up to three. Its output `UHam.uCl` is `[false]` if `n = 1`, `[true]` if
   `3 ≤ n` and empty otherwise (`UHam.uCl_spec`). Two scans
   (`anyComputableInPolyTime`) read the two answers from it.
2. The error test `UHam.uVe` is the error test `DHam.hVe` of the directed
   verifier with another writer: the packer `DHam.vpδ` and the two rounds of
   `Clique.lean` are unchanged, so for every pair `(j, i)` of numbers `≤ n`
   there is a copy of the word in which every run carries the comparison of
   its length with `i` and with `j`. The writer `UHam.uwδ` is the writer
   `DHam.vwδ` with one more bit of state. It differs only on the two runs of
   a listed pair: it also records whether the first number of the pair is
   `j`, and the pair counts as the arc `(i, j)` when it is `(i, j)` or
   `(j, i)`. As before it emits one bit per copy, `true` for an error; a
   scan for an error bit follows.
3. The three answers are combined: `uV p` is `n = 1`, or `3 ≤ n` and no
   error (`bothComputableInPolyTime` twice, `notComputableInPolyTime`).

The machine-free form of the test is
`UHam.uAccB E n vs = decide (n = 1) || (decide (3 ≤ n) && accB (symE E) n vs)`
with the predicate `DHam.accB` of the directed verifier.
`UHam.uV_spec : uV (x, c) = uAccB (decodeIS x).1 (decodeIS x).2.1
(certList c)` holds for every pair, without exception (`UHam.uVe_spec`
states the part about the error test; there the pair list is the decoded
one except possibly when `n = 0`, where the reader closes an unfinished last
pair, and in that case the verifier rejects anyway). `UHam.uAccB_iff`:
`uAccB E n vs = true ↔ n = 1 ∨ (3 ≤ n ∧ HamList (Adj E) (fun v => v < n) vs)`.
The kernel evaluates the verifier on examples: `UHam.uV_accepts_triangle`,
`UHam.uV_accepts_reversed`, `UHam.uV_rejects_repeated`,
`UHam.uV_rejects_missing`, `UHam.uV_rejects_nonEdge`,
`UHam.uV_rejects_closing`, `UHam.uV_accepts_one`, `UHam.uV_rejects_two`,
`UHam.uV_rejects_zero`.

## The split graph of a directed graph

For a directed graph `(n, E)` with `n ≥ 1` the split graph has `3 n`
vertices: the vertex `v < n` becomes the path `3 v`, `3 v + 1`, `3 v + 2`
(entry, middle, exit) with the two fixed edges `(3 v, 3 v + 1)` and
`(3 v + 1, 3 v + 2)` (`UHam.sTri n`), and every listed arc `(u, v)` becomes
the pair `(3 u + 2, 3 v)`, from the exit of `u` to the entry of `v`
(`UHam.sE E`). `UHam.adj_split_iff` describes the adjacency of the split
graph.

    theorem split_pos {n : ℕ} (hn : 0 < n) (E : List (ℕ × ℕ)) :
        DHam.HasHamCycle n E ↔ HasHamCycle (3 * n) (sE E ++ sTri n)
    theorem split_iff (n : ℕ) (E J : List (ℕ × ℕ)) (hJ : J = [] ∨ n = 0) :
        DHam.HasHamCycle n E ↔ HasHamCycle (sN n) (sE (E ++ J) ++ sT n)

`split_pos` is proved in two parts. `UHam.split_complete`: in a directed
Hamiltonian cycle every vertex is replaced by its triple. `UHam.split_sound`:
a Hamiltonian cycle of the split graph is turned into its successor
permutation; a middle vertex has only the two neighbours in its triple, so
every triple is passed from the entry to the exit or from the exit to the
entry; after replacing the permutation by its inverse if necessary the
triple of the vertex `0` is passed from the entry to the exit, then so is
every triple, and the map that sends `v` to the vertex whose entry follows
the exit of `v` is a permutation of the vertices along the arcs with a
single orbit, which gives a directed Hamiltonian cycle
(`DHam.hs_hamList_of_perm`).

`split_iff` is the statement for exactly the map that the machine computes:
`sN n = 3 n` and `sT n = sTri n` for `n ≥ 1`, and `sN 0 = 3`,
`sT 0 = [(0, 1), (1, 2), (2, 0)]`. The small cases:

* `n = 0`. The graph without vertices is a member of `DirHamCycle`, and no
  graph without vertices is Hamiltonian here. So an instance with `n = 0` is
  mapped to the triangle on three vertices, which is the split graph of one
  vertex with its loop. The images `(3 u + 2, 3 v)` of the listed pairs and
  of the additional pairs `J` are listed too; this is harmless, because the
  triangle is Hamiltonian whatever else is listed (`UHam.split_zero`).
* `n = 1`. The directed graph needs the loop `(0, 0)`; its image `(2, 0)`
  closes the path `0, 1, 2` to a triangle.
* `n = 2`. The directed graph needs both arcs; their images close the two
  paths to a cycle on six vertices (`UHam.uRed_twoCycle`).
* For `n ≥ 1` an arc with an endpoint `≥ n` becomes a pair with a number
  `≥ 3 n`, which cannot be used. A loop `(v, v)` becomes the pair
  `(3 v + 2, 3 v)` between the exit and the entry of the same triple; no
  special treatment is needed.

## The reduction

    theorem uRed_spec (w : List Bool) :
        uRed w = encodeIS (sE ((decodeIS w).1 ++ uOpen w) ++
          sT (decodeIS w).2.1) (sN (decodeIS w).2.1) (decodeIS w).2.2
    theorem uRed_computable :
        Nonempty (TM2ComputableInPolyTime encodeBits encodeBits uRed)
    theorem uRed_mem (w : List Bool) : w ∈ DirHamCycle ↔ uRed w ∈ UndirHamCycle

`uRed_spec` holds for EVERY bitstring `w`. With `(E, n, k)` the instance
decoded from `w`, the output is a canonical code. Its pair list consists of
the images `(3 u + 2, 3 v)` of the pairs of `E`, in their order; then at
most one further image, that of `UHam.uOpen w`, the pair that `w` ends
inside of, closed (`[(u, 0)]` if `w` ends inside the first number `u` of a
pair, `[(u, v)]` if it ends inside the second number `v`, and `[]`
otherwise; `UHam.uOpen_length_le`, `UHam.uOpen_cut_first`,
`UHam.uOpen_cut_second`, `UHam.uOpen_cut_boundary`, `UHam.uOpen_closed`);
then the fixed part `sT n`. Its number of vertices is `sN n` and its third
component is `k`, copied. The list `uOpen w` can be non-empty only if `n = 0`
(`UHam.uOpen_eq_nil`), and it is empty on codes (`UHam.uOpen_encodeIS`), so
`uRed (encodeIS E n k) = encodeIS (sE E ++ sT n) (sN n) k`
(`UHam.uRed_encodeIS`). `UHam.decodeIS_uRed` states what the total decoder
reads from the output, for every `w`. An input that ends inside the pair
list decodes to `n = 0` and is therefore a member of `DirHamCycle`
(`DHam.mem_dirHamCycle_of_zero`); its output is the code of a graph on three
vertices whose pair list consists of the images of the complete pairs read,
the image of the unfinished pair, closed, if the input ends inside a pair,
and the triangle (`UHam.uRed_cut_boundary`, `UHam.uRed_cut_first`,
`UHam.uRed_cut_second`; in general `UHam.decodeIS_uRed_zero`), a member of
`UndirHamCycle`. An input that ends inside the run for `n`, after `m` units
of it and with the pair list `E`, is mapped to
`encodeIS (sE E ++ sT m) (sN m) 0` (`UHam.uRed_cut_run`). The kernel
evaluates the reduction on examples: `UHam.uRed_nil` (the empty string is
mapped to the code of the triangle), `UHam.uRed_loop`, `UHam.uRed_twoCycle`,
`UHam.uRed_open`.

No new Turing machine is written. `UHam.uRed` is one transducer followed by
the counter machine `CnfS.absF` of `CnfSat.lean`. The transducer `UHam.sδ`
(seven states) writes instructions for the counter machine: in the pair list
every unit of a number is tripled and the first number of a pair gets two
more units; the `false` that ends the pair list is held back; every unit of
the run for `n` writes, with the counter `c`, the pairs `(c, c + 1)` and
`(c + 1, c + 2)` and adds three to the counter; the end of that run writes
`false`, the counter, `false`, and the third component is copied. If the run
for `n` is empty, or if the input ends inside the pair list (where an
unfinished pair is closed first), the triangle and the number `3` are
written.

## Hypotheses of helper theorems, and conventions chosen for the proof

The headline theorems and `hasHamCycle_iff_isHamiltonian`, `uV_iff`,
`uV_spec`, `uRed_spec`, `uRed_mem` have no hypothesis; `uV_sound` and
`uV_complete` have only the premise that they are about (an accepted pair, a
member). The helper theorems with hypotheses are these.

* The number of vertices. `UHam.hasHamCycle_iff_walk`,
  `UHam.hasHamCycle_iff_dir`, `UHam.hasHamCycle_of_dir` and
  `UHam.hasHamCycle_two_neighbours` assume `3 ≤ n`; `UHam.hamList_adj_iff`
  assumes `2 ≤ n`; `UHam.split_pos`, `UHam.split_sound`,
  `UHam.ub_hamList_fin_of_nat`, `UHam.up_perm_exists` and `UHam.up_core`
  assume `0 < n`; `UHam.split_iff` assumes that the additional pairs `J` are
  absent unless `n = 0`.
* The decoded number of vertices. `UHam.uOpen_eq_nil` and `UHam.um_opG_nil`
  assume that it is not `0`; `UHam.notMem_undirHamCycle_of_zero` and
  `UHam.decodeIS_uRed_zero` that it is `0`; `UHam.mem_undirHamCycle_of_one`
  that it is `1`; `UHam.notMem_undirHamCycle_of_two` that it is `2`.
* Lists and walks. `UHam.us_hamList_ne` assumes a list of length at least
  two; `UHam.ub_walk_of_hamList` and `UHam.up_perm_of_hamList` assume a list
  of length at least three; `UHam.ub_support_closed` assumes a walk with at
  least one edge.
* The split graph. `UHam.up_adj_entry_mid` and `UHam.up_adj_mid_exit` assume
  a vertex below `n`; `UHam.up_adj_exit_entry` assumes a listed arc;
  `UHam.up_chain_flat` assumes entries below `n`; `UHam.up_adj_mid` and
  `UHam.up_adj_exit` assume a number with the residue `1` resp. `2` modulo
  three. `UHam.up_orbit_ind` is an induction along an orbit: besides the
  base case and the step it assumes that the orbit of the starting point is
  everything. The lemmas `UHam.up_fwd_entry`, `UHam.up_fwd_exit`,
  `UHam.up_fwd_next`, `UHam.up_fwd_all`, `UHam.up_fwd_zero`,
  `UHam.up_fwd_two`, `UHam.up_perm_exists` and `UHam.up_core` are about a
  permutation of `Fin (3 * n)` and take its properties as hypotheses: it
  moves every vertex to a neighbour in the split graph and returns to no
  vertex after two steps; in `up_fwd_all`, `up_perm_exists` and `up_core` it
  has a single orbit; it passes the triple in question, the triple of the
  vertex `0`, or every triple from the middle vertex to the exit. The six
  lemmas `up_fwd_entry` to `up_fwd_two` also assume the stated residue
  modulo three or position of the vertices they are about.
* The machines. `UHam.uv_fold_flat` assumes that the output on every block
  does not depend on the state, and `UHam.uv_writer` that the letters of the
  word spell the runs after two rounds, as their directed models
  `DHam.vm_fold_flat` and `DHam.vm_writer`.
* Plain implications, whose premise is their subject: a Hamiltonian cycle in
  list form in `UHam.split_complete`, `UHam.split_sound`,
  `UHam.ub_walk_of_hamList`, `UHam.ub_hamList_fin_of_nat`,
  `UHam.ub_hamList_nat_of_fin`, `UHam.us_hamList_ne` and
  `UHam.up_perm_of_hamList`; a Hamiltonian cycle of Mathlib in
  `UHam.ub_hamList_of_walk`; a chain in `UHam.ub_walk_of_chain` and
  `UHam.up_chain_flat`; an adjacency in `UHam.adj_symm`, `UHam.up_adj_mid`
  and `UHam.up_adj_exit`; a Hamiltonian graph in
  `UHam.hasHamCycle_two_neighbours`, in `UHam.hasHamCycle_closed` (with the
  property, its invariance and a vertex that has it) and in
  `UHam.hasHamCycle_mono` (with the inclusion of the pair lists); a directed
  Hamiltonian cycle in `UHam.hasHamCycle_of_dir`; an accepted list in
  `UHam.hasHamCycle_of_uAccB`. `UHam.hasHamCycle_congr` and
  `UHam.hasHamCycle_perm` compare two pair lists that give the same
  adjacency between vertices resp. that are permutations of each other.

Chosen for the convenience of the proof: the graph code of
`IndependentSet.lean` with its third component ignored; Mathlib's
conventions for fewer than three vertices, in particular membership of every
graph with one vertex, for which the verifier accepts every certificate; the
certificate format of the directed problem; the numbering `3 v`, `3 v + 1`,
`3 v + 2` of the split graph; the triangle as the image of every instance
without vertices, with the images of its listed pairs kept; the closed
unfinished pair in the output for an input that ends inside a pair; the
copied third component.

## What is not proved

Hamiltonian path (directed or undirected); the travelling salesman problem;
a strict format in which only canonical codes are members (the outputs of
the reduction are canonical codes whose pair lists have no loop,
`UHam.split_noLoop`, but they can contain pairs with a number out of range
and repeated pairs, and no strict language is defined here); binary vertex
numbers; any restriction to special graph classes (planar, cubic, bipartite,
…); an explicit reduction from the undirected to the directed problem as a
machine (`UHam.hasHamCycle_iff_dir` is a statement about graphs only). The
bridge to Mathlib is about the simple graph `SimpleGraph.fromRel` on `Fin n`
built from the pair list; no other graph representation of Mathlib is
compared.

Design alternatives that were not pursued (remarks on the design, not
theorems, except where a theorem is cited): the condition on the cyclic
arrangement alone as the definition for every `n` (it disagrees with Mathlib
for the graph without vertices, for one vertex, and for two vertices joined
by an edge: `UHam.arrangement_zero`, `UHam.not_arrangement_one`,
`UHam.arrangement_two`); membership in NP by a
reduction to `DirHamCycle` that lists every pair in both orientations (it
would be a further machine with its own specification for every bitstring,
whereas the verifier only changes the two clauses of the directed writer
about listed pairs and adds a classifier); the test of the number of
vertices inside the writer of the verifier (the writer reports one error bit
per copy; a separate classifier of the run for `n` is simpler); the split
graph without a special case for `n = 0` (a member would be mapped to a
non-member: `DHam.hasHamCycle_zero`, `UHam.not_hasHamCycle_zero`); the graph
with one vertex as the image of the instances with `n = 0` (it would rest on
the convention for one vertex, which the triangle does not).
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. Undirected Hamiltonian cycles, the language, the machines -/

section

open Turing Computability

namespace UHam

/-! ### Semantics -/

/-- Adjacency in the undirected graph with the pair list `E`: two different
numbers that are joined by a listed pair, in one of the two orientations. -/
def Adj (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

/-- The undirected graph with vertices `0, …, n - 1` and pair list `E` (a
pair `(u, v)` with `u ≠ v` is an edge between `u` and `v`) is Hamiltonian:
it has exactly one vertex, or it has at least three vertices and a cyclic
arrangement of all the vertices, each exactly once, in which every vertex is
adjacent to the one after it. -/
def HasHamCycle (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  n = 1 ∨ (3 ≤ n ∧ ∃ s : Cycle ℕ, s.Nodup ∧ (∀ v, v ∈ s ↔ v < n) ∧ s.Chain (Adj E))

end UHam

/-- UNDIRECTED HAMILTONIAN CYCLE: the bitstrings whose decoded instance
`(E, n, k)` (the code format and the total decoder of `IndependentSet`; a
pair `(u, v)` of `E` with `u ≠ v` and both numbers below `n` is an edge
between `u` and `v`, the number `k` is ignored) is a Hamiltonian graph. -/
def UndirHamCycle : Language Bool :=
  {w | UHam.HasHamCycle (ISet.decodeIS w).2.1 (ISet.decodeIS w).1}

namespace UHam

open CnfS ISet Clq DHam

/-- The pair list with every pair also in the other orientation. -/
def symE (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E ++ E.map Prod.swap

/-! ### The split graph of a directed graph -/

/-- The images of the arcs: the arc `(u, v)` becomes the pair
`(3 u + 2, 3 v)`, from the exit of `u` to the entry of `v`. -/
def sE (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E.map fun e => (3 * e.1 + 2, 3 * e.2)

/-- The two fixed edges of the triples of the vertices below `n`: the vertex
`v` becomes the path `3 v, 3 v + 1, 3 v + 2` (entry, middle, exit). -/
def sTri (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => [(3 * v, 3 * v + 1), (3 * v + 1, 3 * v + 2)]

/-- The fixed part of the split graph. Without vertices it is a triangle (the
split graph of one vertex with a loop). -/
def sT (n : ℕ) : List (ℕ × ℕ) := if n = 0 then [(0, 1), (1, 2), (2, 0)] else sTri n

/-- The number of vertices of the split graph: `3 n`, and `3` if `n = 0`. -/
def sN (n : ℕ) : ℕ := if n = 0 then 3 else 3 * n

/-! ### The reduction: one transducer and the counter machine -/

/-- The states of the transducer of the reduction: pair boundary, first
number, second number, before the first unit of the number of vertices, in
the run of the number of vertices, the third component, done. -/
inductive SQ
  | e0
  | eu
  | ev
  | n0
  | nn
  | kk
  | dd
  deriving DecidableEq

instance sq_fintype : Fintype SQ :=
  ⟨{.e0, .eu, .ev, .n0, .nn, .kk, .dd}, fun x => by cases x <;> simp⟩

/-- Instructions for one unit of the number of vertices: with the counter
`c`, the pairs `(c, c + 1)` and `(c + 1, c + 2)`, then three ticks. -/
def trI : List AbsI :=
  arcI (numC 0) (numC 1) ++ (arcI (numC 1) (numC 2) ++ [.tick, .tick, .tick])

/-- Instructions writing the code of the pair `(2, 0)`. -/
def lpI : List AbsI := [.lit true, .lit true, .lit true, .lit false, .lit false]

/-- Instructions closing the pair list and writing the counter as the number
of vertices. -/
def enI : List AbsI := [.lit false, .emitC, .lit false]

/-- The transducer of the reduction. In the pair list every unit of a number
is tripled and the first number of a pair gets two more units; every unit of
the number of vertices writes the two fixed edges of a triple; the third
component is copied. Without a unit of the number of vertices a triangle is
written. -/
def sδ : SQ → Bool → SQ × List AbsI
  | .e0, true => (.eu, [.lit true])
  | .e0, false => (.n0, [])
  | .eu, true => (.eu, [.lit true, .lit true, .lit true])
  | .eu, false => (.ev, [.lit true, .lit true, .lit false])
  | .ev, true => (.ev, [.lit true, .lit true, .lit true])
  | .ev, false => (.e0, [.lit false])
  | .n0, true => (.nn, trI)
  | .n0, false => (.kk, trI ++ (lpI ++ enI))
  | .nn, true => (.nn, trI)
  | .nn, false => (.kk, enI)
  | .kk, true => (.kk, [.lit true])
  | .kk, false => (.dd, [])
  | .dd, _ => (.dd, [])

/-- The end-of-input output of the transducer of the reduction: an
unfinished pair is closed, and the triangle or the number of vertices is
written. -/
def sFin : SQ → List AbsI
  | .e0 => trI ++ (lpI ++ enI)
  | .eu => [.lit true, .lit true, .lit false, .lit false] ++ (trI ++ (lpI ++ enI))
  | .ev => .lit false :: (trI ++ (lpI ++ enI))
  | .n0 => trI ++ (lpI ++ enI)
  | .nn => enI
  | .kk => []
  | .dd => []

/-- The reduction from codes of directed graphs to codes of undirected
graphs. -/
def uRed (w : List Bool) : List Bool := absF (Universal.trRun sδ sFin .e0 w) 0 0

/-- The pair that a string ends inside of, closed: `[(u, 0)]` if the string
ends inside the first number `u` of a pair, `[(u, v)]` if it ends inside the
second number `v`, and `[]` otherwise. -/
def opG : DMode → List Bool → List (ℕ × ℕ)
  | .e0, [] => []
  | .eu u, [] => [(u, 0)]
  | .ev u v, [] => [(u, v)]
  | .e0, false :: _ => []
  | .e0, true :: w => opG (.eu 0) w
  | .eu u, true :: w => opG (.eu (u + 1)) w
  | .eu u, false :: w => opG (.ev u 0) w
  | .ev u v, true :: w => opG (.ev u (v + 1)) w
  | .ev _ _, false :: w => opG .e0 w

/-- The pair that the string `w` ends inside of, closed (empty if `w` does
not end inside a pair). -/
def uOpen (w : List Bool) : List (ℕ × ℕ) := opG .e0 w

/-! ### The verifier: the classifier of the number of vertices and the writer -/

/-- The states of the classifier of the number of vertices: in the pair list
(pair boundary, first number, second number), in the run of the number of
vertices with the number of units read so far capped at three, and finished
with that capped number. -/
inductive NQ
  | e0
  | eu
  | ev
  | nn (k : Fin 4)
  | dn (k : Fin 4)
  deriving DecidableEq

instance nq_fintype : Fintype NQ :=
  ⟨{.e0, .eu, .ev, .nn 0, .nn 1, .nn 2, .nn 3, .dn 0, .dn 1, .dn 2, .dn 3}, fun x => by
    cases x with
    | nn k => fin_cases k <;> simp
    | dn k => fin_cases k <;> simp
    | _ => simp⟩

/-- The classifier of the number of vertices, a transducer on a pair
(instance, certificate). It follows the total decoder on the instance and
counts the units of the number of vertices up to three. -/
def ncδ : NQ → Bool ⊕ Bool → NQ × List Bool
  | .e0, .inl true => (.eu, [])
  | .e0, .inl false => (.nn 0, [])
  | .eu, .inl true => (.eu, [])
  | .eu, .inl false => (.ev, [])
  | .ev, .inl true => (.ev, [])
  | .ev, .inl false => (.e0, [])
  | .nn k, .inl true => (.nn (clsInc k), [])
  | .nn k, .inl false => (.dn k, [])
  | .nn k, .inr _ => (.dn k, [])
  | .dn k, _ => (.dn k, [])
  | _, .inr _ => (.dn 0, [])

/-- The verdict of the classifier: `false` for exactly one vertex, `true`
for at least three vertices, nothing otherwise. -/
def ncOut (k : Fin 4) : List Bool :=
  if k.val = 1 then [false] else if k.val = 3 then [true] else []

/-- The end-of-input output of the classifier. -/
def ncFin : NQ → List Bool
  | .nn k => ncOut k
  | .dn k => ncOut k
  | _ => []

/-- The output of the classifier on a pair (instance, certificate). -/
def uCl (p : List Bool × List Bool) : List Bool :=
  Universal.trRun ncδ ncFin .e0 (encodePair p)

/-- The writer of the verifier: one bit for every copy. It is the writer
`DHam.vwδ` of the directed verifier, except on the two runs of a listed
pair: in the copy `(j, i)` the additional bit of the state records whether
the first number of the pair is `j`, and the pair counts as the arc `(i, j)`
when it is `(i, j)` or `(j, i)`. -/
def uwδ : VS × Bool → Option (Lt (Option (Option (VT × Fin 4) × Fin 4))) → (VS × Bool) × List Bool
  | (s, _), some (.e (some (some (.g .ra, ri), rj))) =>
    (({ s with pa := decide (ri.val = 1) }, decide (rj.val = 1)), [])
  | (s, pb), some (.e (some (some (.g .rb, ri), rj))) =>
    (({ s with pa := false,
               arc := s.arc || ((s.pa && decide (rj.val = 1)) || (pb && decide (ri.val = 1))) },
      false), [])
  | (s, pb), a => (((vwδ s a).1, pb), (vwδ s a).2)

/-- The error test of the verifier, as computed: `true` when some copy
reports an error. The packer and the two rounds are those of the directed
verifier. -/
def uVe (p : List Bool × List Bool) : Bool :=
  (Universal.trRun uwδ (fun _ => []) (vsInit, false)
    (roundF vTk1 vSel1 (roundF vTk0 vSel0
      (Universal.trRun vpδ vpFin (.s0, false) (encodePair p))))).any id

/-- The verifier: the instance has exactly one vertex, or it has at least
three vertices and no copy reports an error. -/
def uV (p : List Bool × List Bool) : Bool :=
  (uCl p).any (fun b => !b) || ((uCl p).any id && !uVe p)

/-- The acceptance predicate of the verifier, without machines. -/
def uAccB (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) : Bool :=
  decide (n = 1) || (decide (3 ≤ n) && accB (symE E) n vs)

/-! ### The list form of the semantics -/

/-- The list form of the semantics: one vertex, or at least three vertices
and a list that is a Hamiltonian cycle for the adjacency relation. -/
theorem hasHamCycle_iff_list (n : ℕ) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔
      n = 1 ∨ (3 ≤ n ∧ ∃ l : List ℕ, HamList (Adj E) (fun v => v < n) l) := by
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨s, hnd, hmem, hch⟩
    obtain ⟨l, rfl⟩ := Quot.exists_rep s
    exact ⟨l, Cycle.nodup_coe_iff.1 hnd, fun v => Cycle.mem_coe_iff.symm.trans (hmem v), hch⟩
  · rintro ⟨l, hnd, hmem, hch⟩
    exact ⟨(l : Cycle ℕ), Cycle.nodup_coe_iff.2 hnd,
      fun v => Cycle.mem_coe_iff.trans (hmem v), hch⟩

end UHam

end

/-! ## Part 2. Semantics: the bridge to Mathlib, conventions and sanity checks -/

section

open Turing Computability

namespace UHam

open CnfS ISet Clq DHam

/-! ### The bridge to the Hamiltonian graphs of Mathlib

The graph of Mathlib that belongs to the pair list `E` and the number of vertices `n` is
`SimpleGraph.fromRel fun a b : Fin n => ((a : ℕ), (b : ℕ)) ∈ E`: its vertices are the numbers
below `n`, and two different vertices are adjacent iff a listed pair joins them, in one of
the two orientations. `UHam.HasHamCycle n E` holds iff this graph is Hamiltonian in the sense
of Mathlib (`SimpleGraph.IsHamiltonian`), for every `n`: both notions accept the graph with
one vertex and reject the graph without vertices and every graph with two vertices. For at
least three vertices, a cyclic arrangement of all the vertices along edges is the same as a
closed walk of Mathlib that is a Hamiltonian cycle: the list `a :: m` corresponds to the walk
with the support `a :: (m ++ [a])`. -/

/-! #### The small cases -/

/-- A graph without vertices is not Hamiltonian. -/
theorem not_hasHamCycle_zero (E : List (ℕ × ℕ)) : ¬ HasHamCycle 0 E := by
  rintro (h | ⟨h, -⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The graph with one vertex is Hamiltonian, whatever the pair list. -/
theorem hasHamCycle_one (E : List (ℕ × ℕ)) : HasHamCycle 1 E :=
  Or.inl rfl

/-- No graph with two vertices is Hamiltonian. -/
theorem not_hasHamCycle_two (E : List (ℕ × ℕ)) : ¬ HasHamCycle 2 E := by
  rintro (h | ⟨h, -⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-! #### Lists and closed walks -/

/-- A chain of adjacent vertices from `a` through the list `m` to `b` is the support of a
walk from `a` to `b`. -/
theorem ub_walk_of_chain {α : Type} (G : SimpleGraph α) :
    ∀ (m : List α) (a b : α), List.IsChain G.Adj (a :: (m ++ [b])) →
      ∃ p : G.Walk a b, p.support = a :: (m ++ [b])
  | [], _, _, h => ⟨SimpleGraph.Walk.cons (List.isChain_pair.1 h) SimpleGraph.Walk.nil, rfl⟩
  | c :: m, a, b, h => by
    have h2 := List.isChain_cons_cons.1 h
    obtain ⟨q, hq⟩ := ub_walk_of_chain G m c b h2.2
    exact ⟨SimpleGraph.Walk.cons h2.1 q, by rw [SimpleGraph.Walk.support_cons, hq]; rfl⟩

/-- The support of a closed walk with at least one edge begins and ends with the base
vertex. -/
theorem ub_support_closed {α : Type} {G : SimpleGraph α} {a : α} (p : G.Walk a a)
    (hp : ¬ p.Nil) : ∃ m : List α, p.support = a :: (m ++ [a]) := by
  cases p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
  | cons h q =>
    refine ⟨q.support.dropLast, ?_⟩
    rw [SimpleGraph.Walk.support_cons]
    congr 1
    have h1 := List.dropLast_append_getLast q.support_ne_nil
    rw [q.getLast_support] at h1
    exact h1.symm

/-- A Hamiltonian cycle in list form with at least three entries gives a closed walk of
Mathlib that is a Hamiltonian cycle. -/
theorem ub_walk_of_hamList {α : Type} [DecidableEq α] {G : SimpleGraph α} {l : List α}
    (h : HamList G.Adj (fun _ => True) l) (h3 : 3 ≤ l.length) :
    ∃ (a : α) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨hnd, hmem, hch⟩ := h
  cases l with
  | nil =>
    rw [List.length_nil] at h3
    omega
  | cons a m =>
    rw [Cycle.chain_coe_cons] at hch
    obtain ⟨p, hp⟩ := ub_walk_of_chain G m a a hch
    have hlen : p.length = m.length + 1 := by
      have h1 := p.length_support
      rw [hp] at h1
      simp only [List.length_cons, List.length_append, List.length_nil] at h1
      omega
    have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.2 (by omega)
    refine ⟨a, p, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.2
      ⟨SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨?_, ?_⟩, fun v => ?_⟩⟩
    · refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_tail_of_not_nil p hnil, hp, List.tail_cons]
      exact (List.perm_append_singleton a m).nodup_iff.2 hnd
    · rw [hlen]
      exact h3
    · rw [hp]
      have hv : v ∈ a :: m := (hmem v).2 trivial
      rcases List.mem_cons.1 hv with rfl | hv
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)

/-- A closed walk of Mathlib that is a Hamiltonian cycle gives a Hamiltonian cycle in list
form. -/
theorem ub_hamList_of_walk {α : Type} [DecidableEq α] {G : SimpleGraph α} {a : α}
    (p : G.Walk a a) (hp : p.IsHamiltonianCycle) :
    ∃ l : List α, HamList G.Adj (fun _ => True) l := by
  obtain ⟨m, hm⟩ := ub_support_closed p hp.isCycle.not_nil
  refine ⟨a :: m, ?_, fun v => ⟨fun _ => trivial, fun _ => ?_⟩, ?_⟩
  · have h1 := hp.isCycle.support_nodup
    rw [hm, List.tail_cons] at h1
    exact (List.perm_append_singleton a m).nodup_iff.1 h1
  · have h1 := hp.mem_support v
    rw [hm] at h1
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact List.mem_cons_self
    · rcases List.mem_append.1 h1 with h1 | h1
      · exact List.mem_cons_of_mem _ h1
      · rw [List.mem_singleton.1 h1]
        exact List.mem_cons_self
  · rw [Cycle.chain_coe_cons, ← hm]
    exact p.isChain_adj_support

/-! #### Transport between the numbers below `n` and `Fin n` -/

/-- The adjacency of the graph of Mathlib on `Fin n` is the adjacency of the pair list. -/
theorem ub_fromRel_adj {n : ℕ} (E : List (ℕ × ℕ)) (a b : Fin n) :
    (SimpleGraph.fromRel fun a b : Fin n => ((a : ℕ), (b : ℕ)) ∈ E).Adj a b ↔
      Adj E (a : ℕ) (b : ℕ) := by
  rw [SimpleGraph.fromRel_adj]
  exact and_congr (not_congr Fin.ext_iff) Iff.rfl

/-- For `0 < n`, a Hamiltonian cycle of the pair list, as a list of numbers below `n`, gives
a Hamiltonian cycle of the graph on `Fin n`, as a list of length `n`. -/
theorem ub_hamList_fin_of_nat {n : ℕ} (E : List (ℕ × ℕ)) {l : List ℕ}
    (h : HamList (Adj E) (fun v => v < n) l) (hn : 0 < n) :
    ∃ l2 : List (Fin n), l2.length = n ∧
      HamList (SimpleGraph.fromRel fun a b : Fin n => ((a : ℕ), (b : ℕ)) ∈ E).Adj
        (fun _ => True) l2 := by
  refine ⟨l.map fun v => if hv : v < n then (⟨v, hv⟩ : Fin n) else ⟨0, hn⟩, ?_, ?_⟩
  · rw [List.length_map]
    exact hamList_length_lt h
  · refine hamList_map _ ?_ ?_ ?_ h
    · intro a b ha hb hab
      simp only [dite_eq_left ha, dite_eq_left hb] at hab
      exact Fin.mk.inj hab
    · intro b
      exact ⟨fun _ => ⟨b.1, b.2, dite_eq_left b.2⟩, fun _ => trivial⟩
    · intro a b ha hb hab
      rw [ub_fromRel_adj]
      simpa only [dite_eq_left ha, dite_eq_left hb] using hab

/-- A Hamiltonian cycle of the graph on `Fin n`, as a list, gives a Hamiltonian cycle of the
pair list, as a list of numbers below `n`. -/
theorem ub_hamList_nat_of_fin {n : ℕ} (E : List (ℕ × ℕ)) {l : List (Fin n)}
    (h : HamList (SimpleGraph.fromRel fun a b : Fin n => ((a : ℕ), (b : ℕ)) ∈ E).Adj
      (fun _ => True) l) :
    HamList (Adj E) (fun v => v < n) (l.map Fin.val) := by
  refine hamList_map Fin.val ?_ ?_ ?_ h
  · intro a b _ _ hab
    exact Fin.ext hab
  · intro b
    exact ⟨fun hb => ⟨⟨b, hb⟩, trivial, rfl⟩, by
      rintro ⟨a, -, rfl⟩
      exact a.2⟩
  · intro a b _ _ hab
    exact (ub_fromRel_adj E a b).1 hab

/-! #### The bridge -/

/-- Walk form for at least three vertices: a closed walk of Mathlib that is a Hamiltonian cycle. -/
theorem hasHamCycle_iff_walk {n : ℕ} (hn : 3 ≤ n) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ ∃ (a : Fin n)
      (p : (SimpleGraph.fromRel fun a b : Fin n => ((a : ℕ), (b : ℕ)) ∈ E).Walk a a),
      p.IsHamiltonianCycle := by
  rw [hasHamCycle_iff_list]
  constructor
  · rintro (h | ⟨-, l, h⟩)
    · exact absurd h (by omega)
    · obtain ⟨l2, hlen, hl2⟩ := ub_hamList_fin_of_nat E h (by omega)
      exact ub_walk_of_hamList hl2 (by omega)
  · rintro ⟨a, p, hp⟩
    obtain ⟨l, hl⟩ := ub_hamList_of_walk p hp
    exact Or.inr ⟨hn, l.map Fin.val, ub_hamList_nat_of_fin E hl⟩

/-- The bridge to Mathlib, for every number of vertices. -/
theorem hasHamCycle_iff_isHamiltonian (n : ℕ) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔
      (SimpleGraph.fromRel fun a b : Fin n => ((a : ℕ), (b : ℕ)) ∈ E).IsHamiltonian := by
  rcases Nat.lt_or_ge n 3 with h | h
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact iff_of_false (not_hasHamCycle_zero E) SimpleGraph.not_isHamiltonian_of_isEmpty
    · exact iff_of_true (hasHamCycle_one E)
        (SimpleGraph.IsHamiltonian.of_card_eq_one (Fintype.card_fin 1))
    · exact iff_of_false (not_hasHamCycle_two E)
        (SimpleGraph.not_isHamiltonian_of_card_eq_two (Fintype.card_fin 2))
  · rw [hasHamCycle_iff_walk h E]
    constructor
    · rintro ⟨a, p, hp⟩
      exact hp.isHamiltonian
    · intro hG
      exact hG (by rw [Fintype.card_fin]; omega)

/-! ### Conventions: orientation, loops, pairs out of range, the symmetrised list -/

/-- In a Hamiltonian cycle with at least two entries, cyclically consecutive
entries are different. -/
theorem us_hamList_ne {α : Type} {r : α → α → Prop} {S : α → Prop} {l : List α}
    (h : HamList r S l) (h2 : 2 ≤ l.length) : HamList (fun a b => a ≠ b ∧ r a b) S l := by
  rw [hamList_iff_getElem] at h ⊢
  obtain ⟨hnd, hmem, hch⟩ := h
  refine ⟨hnd, hmem, fun i hi a b ha hb => ⟨?_, hch i hi a b ha hb⟩⟩
  rintro rfl
  have hii := (hnd.getElem?_inj hi).1 (ha.trans hb.symm)
  exact hs_mod_succ_ne h2 hi hii.symm

/-- A pair is in the list of the reversed pairs iff its reverse is listed. -/
theorem us_mem_swap (E : List (ℕ × ℕ)) (u v : ℕ) : (u, v) ∈ E.map Prod.swap ↔ (v, u) ∈ E := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, h, heq⟩
    have heq2 : (b, a) = (u, v) := heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
    exact h
  · intro h
    exact ⟨(v, u), h, rfl⟩

/-- A pair is in the symmetrised list iff it is listed in one of the two
orientations. -/
theorem mem_symE (E : List (ℕ × ℕ)) (u v : ℕ) : (u, v) ∈ symE E ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  unfold symE
  rw [List.mem_append, us_mem_swap]

/-- Two numbers are adjacent iff they are different and form a pair of the
symmetrised list. -/
theorem adj_iff_symE (E : List (ℕ × ℕ)) (u v : ℕ) : Adj E u v ↔ u ≠ v ∧ (u, v) ∈ symE E := by
  rw [mem_symE]
  exact Iff.rfl

/-- Adjacency is symmetric. -/
theorem adj_symm {E : List (ℕ × ℕ)} {u v : ℕ} (h : Adj E u v) : Adj E v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- For at least two vertices, the Hamiltonian cycles for the adjacency
relation are the Hamiltonian cycles of the directed graph whose arcs are the
pairs of the symmetrised list. -/
theorem hamList_adj_iff {n : ℕ} (hn : 2 ≤ n) (E : List (ℕ × ℕ)) (l : List ℕ) :
    HamList (Adj E) (fun v => v < n) l ↔
      HamList (fun u v => (u, v) ∈ symE E) (fun v => v < n) l := by
  constructor
  · rintro ⟨hnd, hmem, hch⟩
    exact ⟨hnd, hmem, hch.imp fun a b hab => ((adj_iff_symE E a b).1 hab).2⟩
  · intro h
    have hlen := hamList_length_lt h
    obtain ⟨hnd, hmem, hch⟩ := us_hamList_ne h (by omega)
    exact ⟨hnd, hmem, hch.imp fun a b hab => (adj_iff_symE E a b).2 hab⟩

/-- For at least three vertices the undirected graph is Hamiltonian iff the
directed graph whose arcs are the listed pairs in both orientations has a
Hamiltonian cycle. -/
theorem hasHamCycle_iff_dir {n : ℕ} (hn : 3 ≤ n) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ DHam.HasHamCycle n (symE E) := by
  rw [UHam.hasHamCycle_iff_list, DHam.hasHamCycle_iff_list]
  constructor
  · rintro (h | ⟨-, l, hl⟩)
    · omega
    · exact ⟨l, (hamList_adj_iff (by omega) E l).1 hl⟩
  · rintro ⟨l, hl⟩
    exact Or.inr ⟨hn, l, (hamList_adj_iff (by omega) E l).2 hl⟩

/-- A directed Hamiltonian cycle on at least three vertices is an undirected
one. -/
theorem hasHamCycle_of_dir {n : ℕ} (hn : 3 ≤ n) {E : List (ℕ × ℕ)}
    (h : DHam.HasHamCycle n E) : HasHamCycle n E := by
  rw [hasHamCycle_iff_dir hn]
  obtain ⟨s, hnd, hmem, hch⟩ := h
  exact ⟨s, hnd, hmem, hch.imp fun a b hab => (mem_symE E a b).2 (Or.inl hab)⟩

/-- Only the adjacency between vertices matters. -/
theorem hasHamCycle_congr {n : ℕ} {E E' : List (ℕ × ℕ)}
    (h : ∀ u v, u < n → v < n → (Adj E u v ↔ Adj E' u v)) :
    HasHamCycle n E ↔ HasHamCycle n E' := by
  rw [UHam.hasHamCycle_iff_list, UHam.hasHamCycle_iff_list]
  exact or_congr Iff.rfl (and_congr_right fun _ => exists_congr fun l => hamList_congr h)

/-- Pairs with a number that is not a vertex can be dropped. -/
theorem hasHamCycle_filter (n : ℕ) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ HasHamCycle n (E.filter fun e => decide (e.1 < n ∧ e.2 < n)) :=
  hasHamCycle_congr fun u v hu hv => by
    unfold Adj
    refine and_congr_right fun _ => or_congr ?_ ?_
    · rw [List.mem_filter]
      exact ⟨fun h => ⟨h, decide_eq_true ⟨hu, hv⟩⟩, fun h => h.1⟩
    · rw [List.mem_filter]
      exact ⟨fun h => ⟨h, decide_eq_true ⟨hv, hu⟩⟩, fun h => h.1⟩

/-- Loops can be dropped. -/
theorem hasHamCycle_noLoop (n : ℕ) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ HasHamCycle n (E.filter fun e => decide (e.1 ≠ e.2)) :=
  hasHamCycle_congr fun u v _ _ => by
    unfold Adj
    refine and_congr_right fun hne => or_congr ?_ ?_
    · rw [List.mem_filter]
      exact ⟨fun h => ⟨h, decide_eq_true hne⟩, fun h => h.1⟩
    · rw [List.mem_filter]
      exact ⟨fun h => ⟨h, decide_eq_true hne.symm⟩, fun h => h.1⟩

/-- The orientation of the listed pairs does not matter. -/
theorem hasHamCycle_swap (n : ℕ) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ HasHamCycle n (E.map Prod.swap) :=
  hasHamCycle_congr fun u v _ _ => by
    unfold Adj
    refine and_congr_right fun _ => ?_
    rw [us_mem_swap, us_mem_swap]
    exact or_comm

/-- Repeated pairs can be dropped. -/
theorem hasHamCycle_dedup (n : ℕ) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ HasHamCycle n E.dedup :=
  hasHamCycle_congr fun u v _ _ => by
    unfold Adj
    rw [List.mem_dedup, List.mem_dedup]

/-- The order of the listed pairs does not matter. -/
theorem hasHamCycle_perm {n : ℕ} {E E' : List (ℕ × ℕ)} (hE : E.Perm E') :
    HasHamCycle n E ↔ HasHamCycle n E' :=
  hasHamCycle_congr fun u v _ _ => by
    unfold Adj
    rw [hE.mem_iff, hE.mem_iff]

/-- Listing more pairs keeps a Hamiltonian graph Hamiltonian. -/
theorem hasHamCycle_mono {n : ℕ} {E E' : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ E')
    (h : HasHamCycle n E) : HasHamCycle n E' := by
  rcases h with h | ⟨h3, s, hnd, hmem, hch⟩
  · exact Or.inl h
  · exact Or.inr ⟨h3, s, hnd, hmem,
      hch.imp fun a b hab => ⟨hab.1, hab.2.imp (hE _) (hE _)⟩⟩

/-! ### Necessary conditions: two neighbours, connectedness -/

/-- In a Hamiltonian graph with at least three vertices every vertex has two
different neighbours. -/
theorem hasHamCycle_two_neighbours {n : ℕ} {E : List (ℕ × ℕ)} (h : HasHamCycle n E)
    (hn : 3 ≤ n) : ∀ v < n, ∃ a < n, ∃ b < n, a ≠ b ∧ Adj E v a ∧ Adj E v b := by
  rcases (UHam.hasHamCycle_iff_list n E).1 h with h1 | ⟨-, l, hl⟩
  · omega
  · have hlen := hamList_length_lt hl
    obtain ⟨nx, pv, H⟩ := hamList_succ hl (by omega)
    intro v hv
    obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := H v hv
    refine ⟨nx v, h1, pv v, h2, fun heq => ?_, h3, adj_symm h4⟩
    have h8 := (H (pv v) h2).2.2.2.2.2.2
    rw [h6] at h8
    exact h8 heq

/-- A Hamiltonian graph is connected: a property of vertices that is passed
on to neighbours and holds for one vertex holds for all vertices. -/
theorem hasHamCycle_closed {n : ℕ} {E : List (ℕ × ℕ)} (h : HasHamCycle n E)
    (P : ℕ → Prop) (hP : ∀ u v, u < n → v < n → Adj E u v → P u → P v)
    {a : ℕ} (ha : a < n) (hPa : P a) : ∀ b < n, P b := by
  rcases (UHam.hasHamCycle_iff_list n E).1 h with h1 | ⟨h3, l, hl⟩
  · intro b hb
    have hab : a = b := by omega
    rw [← hab]
    exact hPa
  · have hlen := hamList_length_lt hl
    obtain ⟨-, hmem, hch⟩ := hl
    have hpos : 0 < l.length := by omega
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem a).2 ha)
    have key : ∀ k : ℕ, P (l[(i + k) % l.length]'(Nat.mod_lt _ hpos)) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hi]
        exact hPa
      | succ k ih =>
        have hj : (i + k) % l.length < l.length := Nat.mod_lt _ hpos
        have h1 := hs_chain_getElem hch ((i + k) % l.length) hj
        have h2 : ((i + k) % l.length + 1) % l.length = (i + (k + 1)) % l.length := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        simp only [h2] at h1
        exact hP _ _ ((hmem _).1 (List.getElem_mem _)) ((hmem _).1 (List.getElem_mem _)) h1 ih
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem b).2 hb)
    have h1 : (i + (j + (l.length - i))) % l.length = j := by
      rw [show i + (j + (l.length - i)) = j + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    have h2 := key (j + (l.length - i))
    simp only [h1] at h2
    exact h2

/-! ### The cyclic arrangement alone, for fewer than three vertices

The case distinction in `HasHamCycle` is what makes it agree with Mathlib for
fewer than three vertices: the condition on the cyclic arrangement alone
holds for the graph without vertices, it fails for one vertex, and for two
vertices it holds exactly when they are joined by an edge. -/

/-- For the graph without vertices the empty arrangement satisfies the
condition on the cyclic arrangement, whatever is listed. -/
theorem arrangement_zero (E : List (ℕ × ℕ)) :
    ∃ s : Cycle ℕ, s.Nodup ∧ (∀ v, v ∈ s ↔ v < 0) ∧ s.Chain (Adj E) :=
  ⟨(([] : List ℕ) : Cycle ℕ), Cycle.nodup_coe_iff.2 List.nodup_nil,
    fun v => ⟨fun h => absurd (Cycle.mem_coe_iff.1 h) List.not_mem_nil,
      fun h => absurd h (Nat.not_lt_zero v)⟩, Cycle.Chain.nil _⟩

/-- For two vertices some arrangement satisfies the condition on the cyclic
arrangement exactly when the two vertices are joined by an edge. -/
theorem arrangement_two (E : List (ℕ × ℕ)) :
    (∃ s : Cycle ℕ, s.Nodup ∧ (∀ v, v ∈ s ↔ v < 2) ∧ s.Chain (Adj E)) ↔ Adj E 0 1 := by
  constructor
  · rintro ⟨s, hnd, hmem, hch⟩
    obtain ⟨l, rfl⟩ := Quot.exists_rep s
    have hl : HamList (Adj E) (fun v => v < 2) l :=
      ⟨Cycle.nodup_coe_iff.1 hnd, fun v => Cycle.mem_coe_iff.symm.trans (hmem v), hch⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (hamList_length_lt hl)
    obtain ⟨hnd2, hmem2, hch2⟩ := hl
    have ha : a < 2 := (hmem2 a).1 (by simp)
    have hb : b < 2 := (hmem2 b).1 (by simp)
    have hab : a ≠ b := by simpa using hnd2
    rw [Cycle.chain_coe_cons] at hch2
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch2
    obtain ⟨h1, h2, -⟩ := hch2
    have hcases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact h2
  · intro h
    refine ⟨(([0, 1] : List ℕ) : Cycle ℕ), Cycle.nodup_coe_iff.2 (by decide), fun v => ?_, ?_⟩
    · rw [Cycle.mem_coe_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rw [Cycle.chain_coe_cons]
      show List.IsChain _ [0, 1, 0]
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨h, adj_symm h⟩

/-- For one vertex no arrangement satisfies the condition on the cyclic
arrangement, whatever is listed: a vertex is not adjacent to itself. -/
theorem not_arrangement_one (E : List (ℕ × ℕ)) :
    ¬ ∃ s : Cycle ℕ, s.Nodup ∧ (∀ v, v ∈ s ↔ v < 1) ∧ s.Chain (Adj E) := by
  rintro ⟨s, hnd, hmem, hch⟩
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  have hl : HamList (Adj E) (fun v => v < 1) l :=
    ⟨Cycle.nodup_coe_iff.1 hnd, fun v => Cycle.mem_coe_iff.symm.trans (hmem v), hch⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (hamList_length_lt hl)
  exact ((Cycle.chain_singleton _ _).1 hl.2.2).1 rfl

/-! ### The acceptance predicate of the verifier -/

/-- The acceptance predicate of the verifier holds exactly when there is one
vertex, or there are at least three vertices and the list is a Hamiltonian
cycle for the adjacency relation. -/
theorem uAccB_iff (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) :
    uAccB E n vs = true ↔ n = 1 ∨ (3 ≤ n ∧ HamList (Adj E) (fun v => v < n) vs) := by
  unfold uAccB
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, accB_iff]
  exact or_congr Iff.rfl (and_congr_right fun h3 => (hamList_adj_iff (by omega) E vs).symm)

/-- A list that the acceptance predicate accepts shows that the graph is
Hamiltonian. -/
theorem hasHamCycle_of_uAccB {n : ℕ} {E : List (ℕ × ℕ)} {vs : List ℕ}
    (h : uAccB E n vs = true) : HasHamCycle n E := by
  rcases (uAccB_iff E n vs).1 h with h1 | ⟨h3, hl⟩
  · exact (UHam.hasHamCycle_iff_list n E).2 (Or.inl h1)
  · exact (UHam.hasHamCycle_iff_list n E).2 (Or.inr ⟨h3, vs, hl⟩)

/-! ### Soundness of the code, the small cases and sanity examples -/

/-- Soundness of the code: the code of `(E, n, k)` is a member exactly when
the graph `(n, E)` is Hamiltonian. -/
theorem encodeIS_mem_undirHamCycle (E : List (ℕ × ℕ)) (n k : ℕ) :
    encodeIS E n k ∈ UndirHamCycle ↔ HasHamCycle n E := by
  show HasHamCycle (decodeIS (encodeIS E n k)).2.1 (decodeIS (encodeIS E n k)).1 ↔ _
  rw [decodeIS_encodeIS]

/-- A string that decodes to a graph with one vertex is a member. -/
theorem mem_undirHamCycle_of_one (w : List Bool) (h : (decodeIS w).2.1 = 1) :
    w ∈ UndirHamCycle :=
  Or.inl h

/-- A string that decodes to a graph without vertices is not a member. -/
theorem notMem_undirHamCycle_of_zero (w : List Bool) (h : (decodeIS w).2.1 = 0) :
    w ∉ UndirHamCycle := by
  intro hw
  have hw2 : HasHamCycle (decodeIS w).2.1 (decodeIS w).1 := hw
  rw [h] at hw2
  exact not_hasHamCycle_zero _ hw2

/-- A string that decodes to a graph with two vertices is not a member. -/
theorem notMem_undirHamCycle_of_two (w : List Bool) (h : (decodeIS w).2.1 = 2) :
    w ∉ UndirHamCycle := by
  intro hw
  have hw2 : HasHamCycle (decodeIS w).2.1 (decodeIS w).1 := hw
  rw [h] at hw2
  exact not_hasHamCycle_two _ hw2

/-- The empty string is not a member: it decodes to the graph without
vertices. -/
theorem nil_notMem_undirHamCycle : ([] : List Bool) ∉ UndirHamCycle :=
  notMem_undirHamCycle_of_zero [] rfl

/-- The graph with one vertex is a member, whatever is listed. -/
theorem oneVertex_mem_undirHamCycle (E : List (ℕ × ℕ)) (k : ℕ) :
    encodeIS E 1 k ∈ UndirHamCycle :=
  (encodeIS_mem_undirHamCycle E 1 k).2 (hasHamCycle_one E)

/-- Two vertices joined by an edge, listed in both orientations, are not a
member. -/
theorem twoVertices_notMem_undirHamCycle : encodeIS [(0, 1), (1, 0)] 2 0 ∉ UndirHamCycle :=
  fun h => not_hasHamCycle_two _ ((encodeIS_mem_undirHamCycle _ 2 0).1 h)

/-- The triangle is a member. Its pairs are listed in orientations that do
not form a directed cycle (the same string is not in `DirHamCycle`,
`DHam.reversed_notMem_dirHamCycle`). -/
theorem triangle_mem_undirHamCycle : encodeIS [(0, 1), (2, 1), (2, 0)] 3 0 ∈ UndirHamCycle :=
  (encodeIS_mem_undirHamCycle _ 3 0).2 (hasHamCycle_of_uAccB (vs := [0, 1, 2]) (by decide +kernel))

/-- The path on three vertices is not a member: the vertex `0` has only one
neighbour. -/
theorem path_notMem_undirHamCycle : encodeIS [(0, 1), (1, 2)] 3 0 ∉ UndirHamCycle := by
  rw [encodeIS_mem_undirHamCycle]
  intro h
  obtain ⟨a, -, b, -, hab, ha, hb⟩ := hasHamCycle_two_neighbours h (by norm_num) 0 (by norm_num)
  unfold Adj at ha hb
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha hb
  omega

/-- The cycle on four vertices is a member. -/
theorem fourCycle_mem_undirHamCycle :
    encodeIS [(0, 1), (1, 2), (2, 3), (3, 0)] 4 0 ∈ UndirHamCycle :=
  (encodeIS_mem_undirHamCycle _ 4 0).2
    (hasHamCycle_of_uAccB (vs := [0, 1, 2, 3]) (by decide +kernel))

/-- The star with three leaves is not a member: the leaf `1` has only one
neighbour. -/
theorem star_notMem_undirHamCycle : encodeIS [(0, 1), (0, 2), (0, 3)] 4 0 ∉ UndirHamCycle := by
  rw [encodeIS_mem_undirHamCycle]
  intro h
  obtain ⟨a, -, b, -, hab, ha, hb⟩ := hasHamCycle_two_neighbours h (by norm_num) 1 (by norm_num)
  unfold Adj at ha hb
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha hb
  omega

/-- Two disjoint triangles are not a member, although every vertex has two
neighbours: no edge leaves the triangle `0, 1, 2`. -/
theorem twoTriangles_notMem_undirHamCycle :
    encodeIS [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)] 6 0 ∉ UndirHamCycle := by
  rw [encodeIS_mem_undirHamCycle]
  intro h
  have h3 : (3 : ℕ) < 3 := hasHamCycle_closed h (fun v => v < 3) (by
    intro u v _ _ huv hu
    show v < 3
    have hu2 : u < 3 := hu
    unfold Adj at huv
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
    omega) (a := 0) (by norm_num) (by norm_num) 3 (by norm_num)
  omega

/-- The complete graph on four vertices without the edge between `0` and `2`
is a member. -/
theorem k4MinusEdge_mem_undirHamCycle :
    encodeIS [(0, 1), (1, 2), (2, 3), (3, 0), (1, 3)] 4 0 ∈ UndirHamCycle :=
  (encodeIS_mem_undirHamCycle _ 4 0).2
    (hasHamCycle_of_uAccB (vs := [0, 1, 2, 3]) (by decide +kernel))

/-- The language is not empty. -/
theorem undirHamCycle_ne_zero : UndirHamCycle ≠ (0 : Language Bool) := fun h => by
  have := triangle_mem_undirHamCycle
  rw [h] at this
  exact this

/-- The language is not everything. -/
theorem undirHamCycle_ne_top : UndirHamCycle ≠ (⊤ : Language Bool) := fun h =>
  nil_notMem_undirHamCycle (h ▸ trivial)

end UHam

end

/-! ## Part 3. The pure reduction theorem: the split graph (no machines) -/

section

open Turing Computability

namespace UHam

open CnfS ISet Clq DHam

/-! ### The pure reduction theorem: vertex splitting

A directed graph `(n, E)` with at least one vertex has a Hamiltonian cycle iff its split
graph is Hamiltonian (`split_pos`). The vertex `v` becomes the path `3 v, 3 v + 1, 3 v + 2`
(entry, middle, exit) and the arc `(u, v)` becomes the edge between the exit of `u` and the
entry of `v`. For the graph without vertices, which has the empty Hamiltonian cycle, the
machine writes a triangle (`split_zero`, `split_iff`). -/

/-- The triangle on `0, 1, 2` is Hamiltonian, whatever else is listed. -/
theorem split_zero (X : List (ℕ × ℕ)) : HasHamCycle 3 (X ++ [(0, 1), (1, 2), (2, 0)]) := by
  have hA : ∀ u v : ℕ, u ≠ v → (u, v) ∈ [((0 : ℕ), (1 : ℕ)), (1, 2), (2, 0)] →
      Adj (X ++ [(0, 1), (1, 2), (2, 0)]) u v := fun u v huv h =>
    ⟨huv, Or.inl (List.mem_append_right X h)⟩
  refine Or.inr ⟨le_refl 3, (([0, 1, 2] : List ℕ) : Cycle ℕ), by decide, fun v => ?_, ?_⟩
  · rw [Cycle.mem_coe_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rw [Cycle.chain_coe_cons]
    show List.IsChain _ [0, 1, 2, 0]
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hA 0 1 (by decide) (by decide), hA 1 2 (by decide) (by decide),
      hA 2 0 (by decide) (by decide)⟩

/-- Membership in the list of the images of the arcs. -/
theorem up_mem_sE (E : List (ℕ × ℕ)) (x y : ℕ) :
    (x, y) ∈ sE E ↔ ∃ u v, (u, v) ∈ E ∧ x = 3 * u + 2 ∧ y = 3 * v := by
  unfold sE
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨u, v⟩, he, heq⟩
    rw [Prod.mk.injEq] at heq
    exact ⟨u, v, he, heq.1.symm, heq.2.symm⟩
  · rintro ⟨u, v, he, rfl, rfl⟩
    exact ⟨(u, v), he, rfl⟩

/-- Membership in the list of the fixed edges of the triples. -/
theorem up_mem_sTri (n x y : ℕ) :
    (x, y) ∈ sTri n ↔
      ∃ v < n, (x = 3 * v ∧ y = 3 * v + 1) ∨ (x = 3 * v + 1 ∧ y = 3 * v + 2) := by
  unfold sTri
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hm⟩
    refine ⟨v, List.mem_range.1 hv, ?_⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    exact hm
  · rintro ⟨v, hv, hm⟩
    refine ⟨v, List.mem_range.2 hv, ?_⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    exact hm

/-- Adjacency in the split graph. -/
theorem adj_split_iff (E : List (ℕ × ℕ)) (n x y : ℕ) :
    Adj (sE E ++ sTri n) x y ↔
      (∃ v < n, (x = 3 * v ∧ y = 3 * v + 1) ∨ (x = 3 * v + 1 ∧ y = 3 * v) ∨
        (x = 3 * v + 1 ∧ y = 3 * v + 2) ∨ (x = 3 * v + 2 ∧ y = 3 * v + 1)) ∨
      ∃ u v, (u, v) ∈ E ∧ ((x = 3 * u + 2 ∧ y = 3 * v) ∨ (x = 3 * v ∧ y = 3 * u + 2)) := by
  unfold Adj
  simp only [List.mem_append, up_mem_sE, up_mem_sTri]
  constructor
  · rintro ⟨-, (⟨u, v, he, hx, hy⟩ | ⟨v, hv, h⟩) | (⟨u, v, he, hx, hy⟩ | ⟨v, hv, h⟩)⟩
    · exact Or.inr ⟨u, v, he, Or.inl ⟨hx, hy⟩⟩
    · refine Or.inl ⟨v, hv, ?_⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr ⟨u, v, he, Or.inr ⟨hy, hx⟩⟩
    · refine Or.inl ⟨v, hv, ?_⟩
      rcases h with h | h
      · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
  · rintro (⟨v, hv, h⟩ | ⟨u, v, he, h⟩)
    · refine ⟨by omega, ?_⟩
      rcases h with h | h | h | h
      · exact Or.inl (Or.inr ⟨v, hv, Or.inl h⟩)
      · exact Or.inr (Or.inr ⟨v, hv, Or.inl ⟨h.2, h.1⟩⟩)
      · exact Or.inl (Or.inr ⟨v, hv, Or.inr h⟩)
      · exact Or.inr (Or.inr ⟨v, hv, Or.inr ⟨h.2, h.1⟩⟩)
    · refine ⟨by omega, ?_⟩
      rcases h with h | h
      · exact Or.inl (Or.inl ⟨u, v, he, h.1, h.2⟩)
      · exact Or.inr (Or.inl ⟨u, v, he, h.2, h.1⟩)

/-! #### Completeness: from a directed Hamiltonian cycle to one of the split graph -/

/-- In the split graph the entry of a vertex is adjacent to its middle vertex. -/
theorem up_adj_entry_mid (E : List (ℕ × ℕ)) {n v : ℕ} (hv : v < n) :
    Adj (sE E ++ sTri n) (3 * v) (3 * v + 1) :=
  (adj_split_iff E n _ _).2 (Or.inl ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩)

/-- In the split graph the middle vertex of a vertex is adjacent to its exit. -/
theorem up_adj_mid_exit (E : List (ℕ × ℕ)) {n v : ℕ} (hv : v < n) :
    Adj (sE E ++ sTri n) (3 * v + 1) (3 * v + 2) :=
  (adj_split_iff E n _ _).2 (Or.inl ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)

/-- In the split graph the exit of the tail of an arc is adjacent to the entry of its head. -/
theorem up_adj_exit_entry {E : List (ℕ × ℕ)} (n : ℕ) {u v : ℕ} (h : (u, v) ∈ E) :
    Adj (sE E ++ sTri n) (3 * u + 2) (3 * v) :=
  (adj_split_iff E n _ _).2 (Or.inr ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩)

/-- A chain of arcs from `a` through the vertices of `m` to `b`, with `a` and the entries of
`m` below `n`, gives a chain in the split graph: the triples of `a` and of the entries of `m`,
followed by the entry of `b`. -/
theorem up_chain_flat (E : List (ℕ × ℕ)) (n b : ℕ) (m : List ℕ) :
    ∀ a : ℕ, List.IsChain (fun u v => (u, v) ∈ E) (a :: (m ++ [b])) → (∀ v ∈ a :: m, v < n) →
      List.IsChain (Adj (sE E ++ sTri n))
        (3 * a :: (3 * a + 1) :: (3 * a + 2) ::
          (m.flatMap (fun v => [3 * v, 3 * v + 1, 3 * v + 2]) ++ [3 * b])) := by
  induction m with
  | nil =>
    intro a h hlt
    have ha : a < n := hlt a List.mem_cons_self
    rw [List.nil_append, List.isChain_cons_cons] at h
    simp only [List.flatMap_nil, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    exact ⟨up_adj_entry_mid E ha, up_adj_mid_exit E ha, up_adj_exit_entry n h.1⟩
  | cons c m ih =>
    intro a h hlt
    have ha : a < n := hlt a List.mem_cons_self
    rw [List.cons_append, List.isChain_cons_cons] at h
    have h1 := ih c h.2 fun v hv => hlt v (List.mem_cons_of_mem a hv)
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨up_adj_entry_mid E ha, up_adj_mid_exit E ha, up_adj_exit_entry n h.1, h1⟩

/-- A directed Hamiltonian cycle gives one of the split graph: every vertex is replaced by its
triple. -/
theorem split_complete {n : ℕ} (E : List (ℕ × ℕ)) {l : List ℕ}
    (h : HamList (fun u v => (u, v) ∈ E) (fun v => v < n) l) :
    HamList (Adj (sE E ++ sTri n)) (fun x => x < 3 * n)
      (l.flatMap fun v => [3 * v, 3 * v + 1, 3 * v + 2]) := by
  obtain ⟨hnd, hmem, hch⟩ := h
  refine ⟨?_, fun x => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun v _ => ?_, hnd.imp fun {a b} hab => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true]
      omega
    · intro x hx hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      omega
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hx⟩
      have hvn := (hmem v).1 hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · intro hx
      refine ⟨x / 3, (hmem _).2 (by omega), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  · cases l with
    | nil => exact Cycle.Chain.nil _
    | cons a m =>
      rw [Cycle.chain_coe_cons] at hch
      have h1 := up_chain_flat E n a m a hch fun v hv => (hmem v).1 hv
      rw [List.flatMap_cons]
      show Cycle.Chain _ ((3 * a :: ((3 * a + 1) :: (3 * a + 2) ::
        m.flatMap fun v => [3 * v, 3 * v + 1, 3 * v + 2]) : List ℕ) : Cycle ℕ)
      rw [Cycle.chain_coe_cons]
      exact h1

/-! #### Soundness: from a Hamiltonian cycle of the split graph to a directed one

The cycle is turned into its successor permutation `τ` of `Fin (3 n)`. A middle vertex has
only the two neighbours in its triple, so every triple is passed from the entry to the exit or
from the exit to the entry. After replacing `τ` by its inverse if necessary, the triple of the
vertex `0` is passed from the entry to the exit; then so is every triple, and the map that sends
`v` to the vertex whose entry follows the exit of `v` is a permutation of `Fin n` along the arcs
with a single orbit. -/


/-- A neighbour of a middle vertex is the entry or the exit of the same triple. -/
theorem up_adj_mid {E : List (ℕ × ℕ)} {n x y : ℕ} (h : Adj (sE E ++ sTri n) x y)
    (hx : x % 3 = 1) : y + 1 = x ∨ y = x + 1 := by
  rcases (adj_split_iff E n x y).1 h with ⟨v, -, h1⟩ | ⟨u, v, -, h1⟩ <;> omega

/-- A neighbour of an exit is the middle vertex of the same triple or the entry of the head of
an arc that leaves the vertex of the triple. -/
theorem up_adj_exit {E : List (ℕ × ℕ)} {n x y : ℕ} (h : Adj (sE E ++ sTri n) x y)
    (hx : x % 3 = 2) : y + 1 = x ∨ (y % 3 = 0 ∧ (x / 3, y / 3) ∈ E) := by
  rcases (adj_split_iff E n x y).1 h with ⟨v, -, h1⟩ | ⟨u, v, he, h1⟩
  · omega
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inr ⟨by omega, ?_⟩
      have h2 : (3 * u + 2) / 3 = u := by omega
      have h3 : 3 * v / 3 = v := by omega
      rw [h2, h3]
      exact he
    · omega

/-- A permutation undoes its inverse. -/
theorem up_apply_inv {α : Type} (τ : Equiv.Perm α) (x : α) : τ (τ⁻¹ x) = x :=
  τ.apply_symm_apply x

/-- The inverse of a permutation undoes the permutation. -/
theorem up_inv_apply {α : Type} (τ : Equiv.Perm α) (x : α) : τ⁻¹ (τ x) = x :=
  τ.symm_apply_apply x

/-- The successor map of a Hamiltonian cycle with at least three entries through all the
elements of a type is a permutation along the arcs with a single orbit, under which no element
returns after two steps. -/
theorem up_perm_of_hamList {α : Type} [DecidableEq α] {r : α → α → Prop} {l : List α}
    (h : HamList r (fun _ => True) l) (h3 : 3 ≤ l.length) :
    ∃ σ : Equiv.Perm α, (∀ v, r v (σ v)) ∧ (∀ u v : α, ∃ k : ℕ, (σ ^ k) u = v) ∧
      ∀ v, σ (σ v) ≠ v := by
  obtain ⟨hnd, hmem, hch⟩ := h
  have hm : ∀ v, v ∈ l := fun v => (hmem v).2 trivial
  let σ : Equiv.Perm α := ⟨fun v => l.next v (hm v), fun v => l.prev v (hm v),
    fun v => List.prev_next l hnd v (hm v), fun v => List.next_prev l hnd v (hm v)⟩
  have hσ : ∀ v, σ v = l.next v (hm v) := fun v => rfl
  have key : ∀ (k i : ℕ) (hi : i < l.length),
      (σ ^ k) l[i] = l[(i + k) % l.length]'(Nat.mod_lt _ (by omega)) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero, Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro i hi
      rw [pow_succ', Equiv.Perm.mul_apply, ih i hi, hσ, List.next_getElem l hnd]
      simp only [Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨σ, fun v => hs_next_arc hnd hch v (hm v), fun u v => ?_, fun v => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hm u)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hm v)
    refine ⟨j + (l.length - i), ?_⟩
    rw [key _ i hi]
    have h1 : i + (j + (l.length - i)) = j + l.length := by omega
    have h2 : (i + (j + (l.length - i))) % l.length = j := by
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    simp only [h2]
  · exact hs_next_next_ne hnd h3 v (hm v)

/-- Induction along the orbit of a point under a permutation, when the orbit is everything. -/
theorem up_orbit_ind {α : Type} (τ : Equiv.Perm α) (P : α → Prop) (x : α) (h0 : P x)
    (hs : ∀ y, P y → P (τ y)) (htr : ∀ y, ∃ k : ℕ, (τ ^ k) x = y) (y : α) : P y := by
  have key : ∀ k : ℕ, P ((τ ^ k) x) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Equiv.Perm.one_apply]
      exact h0
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hs _ ih
  obtain ⟨k, rfl⟩ := htr y
  exact key k

/-- If a cycle of the split graph goes from a middle vertex to the exit of its triple, then it
comes to the middle vertex from the entry. -/
theorem up_fwd_entry {n : ℕ} {E : List (ℕ × ℕ)} {τ : Equiv.Perm (Fin (3 * n))}
    (hadj : ∀ x : Fin (3 * n), Adj (sE E ++ sTri n) (x : ℕ) (τ x : ℕ)) (h2c : ∀ x, τ (τ x) ≠ x)
    (x y : Fin (3 * n)) (hx : (x : ℕ) % 3 = 1) (hf : (τ x : ℕ) = x + 1)
    (hy : (y : ℕ) + 1 = x) : τ y = x := by
  have h1 := hadj (τ⁻¹ x)
  rw [up_apply_inv] at h1
  rcases up_adj_mid (adj_symm h1) hx with h | h
  · have h2 : τ⁻¹ x = y := Fin.ext (by omega)
    rw [← h2, up_apply_inv]
  · exfalso
    have h2 : τ⁻¹ x = τ x := Fin.ext (by omega)
    apply h2c x
    rw [← h2, up_apply_inv]

/-- If a cycle of the split graph goes from a middle vertex to the exit of its triple, then it
leaves the exit along the image of an arc. -/
theorem up_fwd_exit {n : ℕ} {E : List (ℕ × ℕ)} {τ : Equiv.Perm (Fin (3 * n))}
    (hadj : ∀ x : Fin (3 * n), Adj (sE E ++ sTri n) (x : ℕ) (τ x : ℕ)) (h2c : ∀ x, τ (τ x) ≠ x)
    (x : Fin (3 * n)) (hx : (x : ℕ) % 3 = 1) (hf : (τ x : ℕ) = x + 1) :
    (τ (τ x) : ℕ) % 3 = 0 ∧ ((x : ℕ) / 3, (τ (τ x) : ℕ) / 3) ∈ E := by
  rcases up_adj_exit (hadj (τ x)) (by omega) with h | ⟨h, he⟩
  · exact absurd (Fin.ext (by omega)) (h2c x)
  · refine ⟨h, ?_⟩
    have h1 : ((τ x : Fin (3 * n)) : ℕ) / 3 = (x : ℕ) / 3 := by omega
    rw [← h1]
    exact he

/-- If a cycle of the split graph goes from a middle vertex to the exit of its triple, then it
also goes from the middle vertex of the triple that it enters next to the exit of that triple. -/
theorem up_fwd_next {n : ℕ} {E : List (ℕ × ℕ)} {τ : Equiv.Perm (Fin (3 * n))}
    (hadj : ∀ x : Fin (3 * n), Adj (sE E ++ sTri n) (x : ℕ) (τ x : ℕ)) (h2c : ∀ x, τ (τ x) ≠ x)
    (x z : Fin (3 * n)) (hx : (x : ℕ) % 3 = 1) (hf : (τ x : ℕ) = x + 1)
    (hz : (z : ℕ) = (τ (τ x) : ℕ) + 1) : (τ z : ℕ) = z + 1 := by
  have h0 := (up_fwd_exit hadj h2c x hx hf).1
  rcases up_adj_mid (hadj z) (by omega) with h | h
  · exfalso
    have h3 : τ z = τ (τ x) := Fin.ext (by omega)
    have h4 : z = τ x := τ.injective h3
    have h5 : (z : ℕ) = (τ x : ℕ) := by rw [h4]
    omega
  · exact h

/-- If a cycle of the split graph goes from the middle vertex of the triple of the vertex `0`
to its exit, then it goes from every middle vertex to the exit of its triple. -/
theorem up_fwd_all {n : ℕ} {E : List (ℕ × ℕ)} {τ : Equiv.Perm (Fin (3 * n))}
    (hadj : ∀ x : Fin (3 * n), Adj (sE E ++ sTri n) (x : ℕ) (τ x : ℕ))
    (htr : ∀ x y, ∃ k : ℕ, (τ ^ k) x = y) (h2c : ∀ x, τ (τ x) ≠ x)
    (h1 : ∀ x : Fin (3 * n), (x : ℕ) = 1 → (τ x : ℕ) = 2)
    (x : Fin (3 * n)) (hx : (x : ℕ) % 3 = 1) : (τ x : ℕ) = x + 1 := by
  have hxlt := x.isLt
  have key : ∀ y z : Fin (3 * n), (z : ℕ) = 3 * ((y : ℕ) / 3) + 1 → (τ z : ℕ) = z + 1 := by
    refine up_orbit_ind τ
      (fun y => ∀ z : Fin (3 * n), (z : ℕ) = 3 * ((y : ℕ) / 3) + 1 → (τ z : ℕ) = z + 1)
      (⟨1, by omega⟩ : Fin (3 * n)) ?_ ?_ (htr _)
    · intro z hz
      have hz2 : (z : ℕ) = 3 * (1 / 3) + 1 := hz
      have hz1 : (z : ℕ) = 1 := by omega
      rw [h1 z hz1, hz1]
    · intro y hP z hz
      have hylt := y.isLt
      have hf := hP ⟨3 * ((y : ℕ) / 3) + 1, by omega⟩ rfl
      have hf2 : (τ ⟨3 * ((y : ℕ) / 3) + 1, by omega⟩ : ℕ) = 3 * ((y : ℕ) / 3) + 1 + 1 := hf
      have hm3 : (3 * ((y : ℕ) / 3) + 1) % 3 = 1 := by omega
      have hcase : (y : ℕ) % 3 = 0 ∨ (y : ℕ) % 3 = 1 ∨ (y : ℕ) % 3 = 2 := by omega
      rcases hcase with hc | hc | hc
      · have h3 := up_fwd_entry hadj h2c ⟨3 * ((y : ℕ) / 3) + 1, by omega⟩ y hm3 hf
          (by show (y : ℕ) + 1 = 3 * ((y : ℕ) / 3) + 1; omega)
        rw [h3] at hz
        have hz2 : (z : ℕ) = 3 * ((3 * ((y : ℕ) / 3) + 1) / 3) + 1 := hz
        exact hP z (by omega)
      · have h3 := hP y (by omega)
        exact hP z (by omega)
      · have h3 : y = τ ⟨3 * ((y : ℕ) / 3) + 1, by omega⟩ := Fin.ext (by omega)
        have h4 := up_fwd_exit hadj h2c ⟨3 * ((y : ℕ) / 3) + 1, by omega⟩ hm3 hf
        refine up_fwd_next hadj h2c ⟨3 * ((y : ℕ) / 3) + 1, by omega⟩ z hm3 hf ?_
        rw [← h3]
        rw [← h3] at h4
        omega
  exact key x x (by omega)

/-- A cycle of the split graph that goes from every middle vertex to the exit of its triple
goes from every entry to the middle vertex of its triple. -/
theorem up_fwd_zero {n : ℕ} {E : List (ℕ × ℕ)} {τ : Equiv.Perm (Fin (3 * n))}
    (hadj : ∀ x : Fin (3 * n), Adj (sE E ++ sTri n) (x : ℕ) (τ x : ℕ)) (h2c : ∀ x, τ (τ x) ≠ x)
    (hfw : ∀ x : Fin (3 * n), (x : ℕ) % 3 = 1 → (τ x : ℕ) = x + 1)
    (y : Fin (3 * n)) (hy : (y : ℕ) % 3 = 0) : (τ y : ℕ) = y + 1 := by
  have hylt := y.isLt
  have hm3 : ((y : ℕ) + 1) % 3 = 1 := by omega
  have h3 := up_fwd_entry hadj h2c ⟨(y : ℕ) + 1, by omega⟩ y hm3
    (hfw ⟨(y : ℕ) + 1, by omega⟩ hm3) rfl
  rw [h3]

/-- A cycle of the split graph that goes from every middle vertex to the exit of its triple
leaves every exit along the image of an arc that leaves the vertex of the triple. -/
theorem up_fwd_two {n : ℕ} {E : List (ℕ × ℕ)} {τ : Equiv.Perm (Fin (3 * n))}
    (hadj : ∀ x : Fin (3 * n), Adj (sE E ++ sTri n) (x : ℕ) (τ x : ℕ)) (h2c : ∀ x, τ (τ x) ≠ x)
    (hfw : ∀ x : Fin (3 * n), (x : ℕ) % 3 = 1 → (τ x : ℕ) = x + 1)
    (e : Fin (3 * n)) (he : (e : ℕ) % 3 = 2) :
    (τ e : ℕ) % 3 = 0 ∧ ((e : ℕ) / 3, (τ e : ℕ) / 3) ∈ E := by
  have helt := e.isLt
  have hm3 : ((e : ℕ) - 1) % 3 = 1 := by omega
  have hf := hfw ⟨(e : ℕ) - 1, by omega⟩ hm3
  have hf2 : (τ ⟨(e : ℕ) - 1, by omega⟩ : ℕ) = (e : ℕ) - 1 + 1 := hf
  have h3 : τ ⟨(e : ℕ) - 1, by omega⟩ = e := Fin.ext (by omega)
  have h4 := up_fwd_exit hadj h2c ⟨(e : ℕ) - 1, by omega⟩ hm3 hf
  rw [h3] at h4
  have h5 : ((e : ℕ) - 1) / 3 = (e : ℕ) / 3 := by omega
  have h6 : (((e : ℕ) - 1) / 3, (τ e : ℕ) / 3) ∈ E := h4.2
  rw [h5] at h6
  exact ⟨h4.1, h6⟩

/-- A cycle of the split graph that goes from every middle vertex to the exit of its triple
induces a permutation of the vertices of the directed graph along its arcs, with a single
orbit. -/
theorem up_perm_exists {n : ℕ} (hn : 0 < n) {E : List (ℕ × ℕ)} {τ : Equiv.Perm (Fin (3 * n))}
    (hadj : ∀ x : Fin (3 * n), Adj (sE E ++ sTri n) (x : ℕ) (τ x : ℕ))
    (htr : ∀ x y, ∃ k : ℕ, (τ ^ k) x = y) (h2c : ∀ x, τ (τ x) ≠ x)
    (hfw : ∀ x : Fin (3 * n), (x : ℕ) % 3 = 1 → (τ x : ℕ) = x + 1) :
    ∃ σ : Equiv.Perm (Fin n), (∀ v : Fin n, ((v : ℕ), ((σ v : Fin n) : ℕ)) ∈ E) ∧
      ∀ v : Fin n, ∃ m : ℕ, (σ ^ m) ⟨0, hn⟩ = v := by
  have hex : ∀ v : Fin n, ∃ w : Fin n, ∀ e : Fin (3 * n), (e : ℕ) = 3 * (v : ℕ) + 2 →
      (τ e : ℕ) = 3 * (w : ℕ) := by
    intro v
    have hvlt := v.isLt
    have hm3 : (3 * (v : ℕ) + 2) % 3 = 2 := by omega
    have h2 := (up_fwd_two hadj h2c hfw ⟨3 * (v : ℕ) + 2, by omega⟩ hm3).1
    have hlt := (τ ⟨3 * (v : ℕ) + 2, by omega⟩).isLt
    refine ⟨⟨(τ ⟨3 * (v : ℕ) + 2, by omega⟩ : ℕ) / 3, by omega⟩, fun e he => ?_⟩
    have he2 : e = ⟨3 * (v : ℕ) + 2, by omega⟩ := Fin.ext he
    rw [he2]
    show (τ ⟨3 * (v : ℕ) + 2, _⟩ : ℕ) = 3 * ((τ ⟨3 * (v : ℕ) + 2, _⟩ : ℕ) / 3)
    omega
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro v w hvw
    have hvlt := v.isLt
    have hwlt := w.isLt
    have h1 := hf v ⟨3 * (v : ℕ) + 2, by omega⟩ rfl
    have h2 := hf w ⟨3 * (w : ℕ) + 2, by omega⟩ rfl
    rw [hvw, ← h2] at h1
    have h3 := τ.injective (Fin.ext h1)
    have h4 : 3 * (v : ℕ) + 2 = 3 * (w : ℕ) + 2 := congrArg Fin.val h3
    exact Fin.ext (by omega)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ v, σ v = f v :=
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun v => rfl⟩
  refine ⟨σ, fun v => ?_, ?_⟩
  · have hvlt := v.isLt
    have hm3 : (3 * (v : ℕ) + 2) % 3 = 2 := by omega
    have h1 := hf v ⟨3 * (v : ℕ) + 2, by omega⟩ rfl
    have h2 := (up_fwd_two hadj h2c hfw ⟨3 * (v : ℕ) + 2, by omega⟩ hm3).2
    rw [h1] at h2
    have h3 : (3 * (v : ℕ) + 2) / 3 = v := by omega
    have h4 : 3 * (f v : ℕ) / 3 = f v := by omega
    have h5 : ((3 * (v : ℕ) + 2) / 3, 3 * (f v : ℕ) / 3) ∈ E := h2
    rw [h3, h4] at h5
    rw [hσ]
    exact h5
  · have key : ∀ y : Fin (3 * n), ∃ m : ℕ, (((σ ^ m) ⟨0, hn⟩ : Fin n) : ℕ) = (y : ℕ) / 3 := by
      refine up_orbit_ind τ (fun y => ∃ m : ℕ, (((σ ^ m) ⟨0, hn⟩ : Fin n) : ℕ) = (y : ℕ) / 3)
        (⟨0, by omega⟩ : Fin (3 * n)) ⟨0, ?_⟩ ?_ (htr _)
      · rw [pow_zero, Equiv.Perm.one_apply]
        exact (Nat.zero_div 3).symm
      · rintro y ⟨m, hm⟩
        have hylt := y.isLt
        have hcase : (y : ℕ) % 3 = 0 ∨ (y : ℕ) % 3 = 1 ∨ (y : ℕ) % 3 = 2 := by omega
        rcases hcase with hc | hc | hc
        · refine ⟨m, ?_⟩
          rw [hm, up_fwd_zero hadj h2c hfw y hc]
          omega
        · refine ⟨m, ?_⟩
          rw [hm, hfw y hc]
          omega
        · refine ⟨m + 1, ?_⟩
          have h1 := hf ((σ ^ m) ⟨0, hn⟩) y (by rw [hm]; omega)
          rw [pow_succ', Equiv.Perm.mul_apply, hσ, h1]
          omega
    intro v
    have hvlt := v.isLt
    obtain ⟨m, hm⟩ := key ⟨3 * (v : ℕ), by omega⟩
    refine ⟨m, Fin.ext ?_⟩
    rw [hm]
    show 3 * (v : ℕ) / 3 = v
    omega

/-- The core of the soundness: a permutation of the vertices of the split graph along its
edges, with a single orbit, under which no vertex returns after two steps and which sends the
middle vertex of the triple of the vertex `0` to its exit, gives a directed Hamiltonian cycle. -/
theorem up_core {n : ℕ} (hn : 0 < n) (E : List (ℕ × ℕ)) (τ : Equiv.Perm (Fin (3 * n)))
    (hadj : ∀ x : Fin (3 * n), Adj (sE E ++ sTri n) (x : ℕ) (τ x : ℕ))
    (htr : ∀ x y, ∃ k : ℕ, (τ ^ k) x = y) (h2c : ∀ x, τ (τ x) ≠ x)
    (h1 : ∀ x : Fin (3 * n), (x : ℕ) = 1 → (τ x : ℕ) = 2) :
    ∃ l : List ℕ, HamList (fun u v => (u, v) ∈ E) (fun v => v < n) l := by
  obtain ⟨σ, hr, ht⟩ := up_perm_exists hn hadj htr h2c (up_fwd_all hadj htr h2c h1)
  obtain ⟨k, hk⟩ := ht (σ⁻¹ ⟨0, hn⟩)
  obtain ⟨l, h⟩ := hs_hamList_of_perm (r := fun u v : Fin n => ((u : ℕ), (v : ℕ)) ∈ E)
    σ ⟨0, hn⟩ hr ht ⟨k + 1, Nat.succ_pos k, by
      rw [pow_succ', Equiv.Perm.mul_apply, hk, up_apply_inv]⟩
  refine ⟨l.map Fin.val, hamList_map Fin.val ?_ ?_ ?_ h⟩
  · intro a b _ _ hab
    exact Fin.ext hab
  · intro b
    exact ⟨fun hb => ⟨⟨b, hb⟩, trivial, rfl⟩, by
      rintro ⟨a, -, rfl⟩
      exact a.2⟩
  · intro a b _ _ hab
    exact hab

/-- A Hamiltonian cycle of the split graph gives a directed one. -/
theorem split_sound {n : ℕ} (hn : 0 < n) (E : List (ℕ × ℕ)) {L : List ℕ}
    (h : HamList (Adj (sE E ++ sTri n)) (fun x => x < 3 * n) L) :
    ∃ l : List ℕ, HamList (fun u v => (u, v) ∈ E) (fun v => v < n) l := by
  have h0 : 0 < 3 * n := by omega
  have h13 : 1 < 3 * n := by omega
  have hlen := hamList_length_lt h
  have h1 : HamList (fun u v : Fin (3 * n) => Adj (sE E ++ sTri n) (u : ℕ) (v : ℕ))
      (fun _ => True)
      (L.map fun v => if hv : v < 3 * n then (⟨v, hv⟩ : Fin (3 * n)) else ⟨0, h0⟩) := by
    refine hamList_map _ ?_ ?_ ?_ h
    · intro a b ha hb hab
      simp only [dite_eq_left ha, dite_eq_left hb] at hab
      exact Fin.mk.inj hab
    · intro b
      refine ⟨fun _ => ⟨b.1, b.2, ?_⟩, fun _ => trivial⟩
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    · intro a b ha hb hab
      simpa only [dite_eq_left ha, dite_eq_left hb] using hab
  obtain ⟨τ, hadj, htr, h2c⟩ := up_perm_of_hamList h1 (by rw [List.length_map]; omega)
  have hm1 : ((⟨1, h13⟩ : Fin (3 * n)) : ℕ) % 3 = 1 := rfl
  rcases up_adj_mid (hadj ⟨1, h13⟩) hm1 with hb | hf
  · have hb2 : (τ ⟨1, h13⟩ : ℕ) + 1 = 1 := hb
    refine up_core hn E τ⁻¹ (fun x => ?_) (fun x y => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · have h2 := hadj (τ⁻¹ x)
      rw [up_apply_inv] at h2
      exact adj_symm h2
    · obtain ⟨k, hk⟩ := htr y x
      exact ⟨k, by rw [inv_pow, ← hk, up_inv_apply]⟩
    · apply h2c (τ⁻¹ (τ⁻¹ x))
      rw [up_apply_inv, up_apply_inv]
      exact hx.symm
    · have hx1 : x = ⟨1, h13⟩ := Fin.ext hx
      rw [hx1]
      have h2 := hadj (τ⁻¹ ⟨1, h13⟩)
      rw [up_apply_inv] at h2
      rcases up_adj_mid (adj_symm h2) hm1 with h3 | h3
      · exfalso
        have h5 : (τ⁻¹ ⟨1, h13⟩ : ℕ) + 1 = 1 := h3
        have h4 : τ⁻¹ ⟨1, h13⟩ = τ ⟨1, h13⟩ := Fin.ext (by omega)
        apply h2c ⟨1, h13⟩
        rw [← h4, up_apply_inv]
      · exact h3
  · exact up_core hn E τ hadj htr h2c fun x hx => by
      have hx1 : x = ⟨1, h13⟩ := Fin.ext hx
      rw [hx1]
      exact hf

/-- A directed graph with at least one vertex has a Hamiltonian cycle iff its split graph, on
three times as many vertices, is Hamiltonian. -/
theorem split_pos {n : ℕ} (hn : 0 < n) (E : List (ℕ × ℕ)) :
    DHam.HasHamCycle n E ↔ HasHamCycle (3 * n) (sE E ++ sTri n) := by
  rw [DHam.hasHamCycle_iff_list, UHam.hasHamCycle_iff_list]
  constructor
  · rintro ⟨l, h⟩
    exact Or.inr ⟨by omega, _, split_complete E h⟩
  · rintro (h | ⟨-, L, h⟩)
    · omega
    · exact split_sound hn E h

/-- The pure reduction theorem, for the map that the machine computes. -/
theorem split_iff (n : ℕ) (E J : List (ℕ × ℕ)) (hJ : J = [] ∨ n = 0) :
    DHam.HasHamCycle n E ↔ HasHamCycle (sN n) (sE (E ++ J) ++ sT n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : sN 0 = 3 := rfl
    have h2 : sT 0 = [(0, 1), (1, 2), (2, 0)] := rfl
    rw [h1, h2]
    exact ⟨fun _ => split_zero _, fun _ => DHam.hasHamCycle_zero E⟩
  · have hJ0 : J = [] := hJ.resolve_right (by omega)
    subst hJ0
    have h1 : sN n = 3 * n := ite_eq_right (by omega)
    have h2 : sT n = sTri n := ite_eq_right (by omega)
    rw [List.append_nil, h1, h2]
    exact split_pos hn E

end UHam

end

/-! ## Part 4. The verifier machine: classifier, packer, two rounds, writer -/

section

open Turing Computability

namespace UHam

open CnfS ISet Clq DHam

/-! ### The classifier of the number of vertices -/

/-- From a finished state the classifier writes the verdict of that state, whatever
follows. -/
theorem uv_cl_dn (k : Fin 4) (l : List (Bool ⊕ Bool)) :
    Universal.trRun ncδ ncFin (.dn k) l = ncOut k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (ncδ (.dn k) a).2 ++ Universal.trRun ncδ ncFin (ncδ (.dn k) a).1 l = ncOut k
    rcases a with (_ | _) | _ <;> exact ih

/-- On certificate letters alone the classifier writes the end-of-input output of the state
it starts in. -/
theorem uv_cl_cert (q : NQ) (c : List Bool) :
    Universal.trRun ncδ ncFin q (c.map Sum.inr) = ncFin q := by
  cases c with
  | nil => rfl
  | cons b c =>
    cases q with
    | e0 => exact uv_cl_dn 0 _
    | eu => exact uv_cl_dn 0 _
    | ev => exact uv_cl_dn 0 _
    | nn k => exact uv_cl_dn k _
    | dn k => exact uv_cl_dn k _

/-- In the run of the number of vertices, started with `a` units counted, the classifier
writes the verdict of the class of `a` plus the number of vertices that `decN` finds. -/
theorem uv_cl_nn (x c : List Bool) (a : ℕ) :
    Universal.trRun ncδ ncFin (.nn (cls a)) (x.map Sum.inl ++ c.map Sum.inr) =
      ncOut (cls (a + (decN x).1)) := by
  induction x generalizing a with
  | nil => exact uv_cl_cert (.nn (cls a)) c
  | cons b x ih =>
    cases b with
    | true =>
      show Universal.trRun ncδ ncFin (.nn (clsInc (cls a))) (x.map Sum.inl ++ c.map Sum.inr) =
        ncOut (cls (a + ((decN x).1 + 1)))
      rw [rd_clsInc, ih, Nat.add_right_comm, Nat.add_assoc]
    | false => exact uv_cl_dn (cls a) _

/-- The state of the classifier in a mode of the decoder of the pair list. -/
def uv_nq : DMode → NQ
  | .e0 => .e0
  | .eu _ => .eu
  | .ev _ _ => .ev

/-- In the pair list the classifier follows the total decoder: started in the state of a
decoder mode, it writes the verdict of the class of the number of vertices that the decoder
finds. -/
theorem uv_cl_run (x c : List Bool) (m : DMode) :
    Universal.trRun ncδ ncFin (uv_nq m) (x.map Sum.inl ++ c.map Sum.inr) =
      ncOut (cls (decG m x).2.1) := by
  induction x generalizing m with
  | nil =>
    show Universal.trRun ncδ ncFin (uv_nq m) (c.map Sum.inr) = _
    rw [uv_cl_cert]
    cases m <;> rfl
  | cons b x ih =>
    cases m with
    | e0 =>
      cases b with
      | true => exact ih (.eu 0)
      | false =>
        have h := uv_cl_nn x c 0
        rw [Nat.zero_add] at h
        exact h
    | eu u =>
      cases b with
      | true => exact ih (.eu (u + 1))
      | false => exact ih (.ev u 0)
    | ev u v =>
      cases b with
      | true => exact ih (.ev u (v + 1))
      | false => exact ih .e0

/-- The classifier writes the class of the decoded number of vertices. -/
theorem uCl_spec (x c : List Bool) : uCl (x, c) = ncOut (cls (decodeIS x).2.1) :=
  uv_cl_run x c .e0

/-! ### The writer: from marked words to lists of end letters -/

/-- The state of the writer after a list of end letters. -/
def uv_st : VS × Bool → List (Option (Option (VT × Fin 4) × Fin 4)) → VS × Bool
  | s, [] => s
  | s, g :: G => uv_st (uwδ s (some (.e g))).1 G

/-- The output of the writer on a list of end letters. -/
def uv_fold : VS × Bool → List (Option (Option (VT × Fin 4) × Fin 4)) → List Bool
  | _, [] => []
  | s, g :: G => (uwδ s (some (.e g))).2 ++ uv_fold (uwδ s (some (.e g))).1 G

/-- The output of the writer on a concatenation of two lists of end letters. -/
theorem uv_fold_append (G H : List (Option (Option (VT × Fin 4) × Fin 4))) (s : VS × Bool) :
    uv_fold s (G ++ H) = uv_fold s G ++ uv_fold (uv_st s G) H := by
  induction G generalizing s with
  | nil => rfl
  | cons g G ih =>
    show (uwδ s (some (.e g))).2 ++ uv_fold (uwδ s (some (.e g))).1 (G ++ H) =
      ((uwδ s (some (.e g))).2 ++ uv_fold (uwδ s (some (.e g))).1 G) ++
        uv_fold (uv_st (uwδ s (some (.e g))).1 G) H
    rw [ih, List.append_assoc]

/-- Blocks of end letters whose output does not depend on the state are handled one by
one. -/
theorem uv_fold_flat {α : Type} (f : α → List (Option (Option (VT × Fin 4) × Fin 4)))
    (o : α → List Bool) (h : ∀ a s, uv_fold s (f a) = o a) (l : List α) (s : VS × Bool) :
    uv_fold s (l.flatMap f) = l.flatMap o := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, uv_fold_append, h, ih, List.flatMap_cons]

/-- The writer ignores marks. -/
theorem uv_wr_filter (z : List (Option (Lt (Option (Option (VT × Fin 4) × Fin 4)))))
    (s : VS × Bool) :
    Universal.trRun uwδ (fun _ => []) s z =
      Universal.trRun uwδ (fun _ => []) s ((z.filterMap id).map some) := by
  induction z generalizing s with
  | nil => rfl
  | cons a z ih =>
    cases a with
    | none =>
      obtain ⟨s, b⟩ := s
      exact ih (s, b)
    | some a =>
      show (uwδ s (some a)).2 ++ Universal.trRun uwδ (fun _ => []) (uwδ s (some a)).1 z =
        (uwδ s (some a)).2 ++
          Universal.trRun uwδ (fun _ => []) (uwδ s (some a)).1 ((z.filterMap id).map some)
      rw [ih]

/-- The writer ignores units. -/
theorem uv_wr_units (s : VS × Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (VT × Fin 4) × Fin 4))))) :
    Universal.trRun uwδ (fun _ => []) s (List.replicate x (some Lt.u) ++ rest) =
      Universal.trRun uwδ (fun _ => []) s rest := by
  obtain ⟨s, b⟩ := s
  induction x with
  | zero => rfl
  | succ x ih =>
    show [] ++ Universal.trRun uwδ (fun _ => []) (s, b) (List.replicate x (some Lt.u) ++ rest) = _
    exact ih

/-- The writer on the word of a list of runs depends on the tags only. -/
theorem uv_wr_wd (R : List (Option (Option (VT × Fin 4) × Fin 4) × ℕ)) (s : VS × Bool) :
    Universal.trRun uwδ (fun _ => []) s ((wd R).map some) = uv_fold s (R.map Prod.fst) := by
  induction R generalizing s with
  | nil => rfl
  | cons r R ih =>
    obtain ⟨g, x⟩ := r
    have h := wr_wd_cons g x R []
    simp only [List.append_nil] at h
    rw [h, uv_wr_units]
    show (uwδ s (some (Lt.e g))).2 ++
      Universal.trRun uwδ (fun _ => []) (uwδ s (some (Lt.e g))).1 ((wd R).map some) = _
    rw [ih]
    rfl

/-! ### The writer on one copy -/

/-- A rearrangement of four Booleans under `||`. -/
theorem uv_or_swap (a b p q : Bool) : ((a || b) || (p || q)) = ((a || p) || (b || q)) := by
  cases a <;> cases b <;> cases p <;> cases q <;> rfl

/-- Some listed pair is `(i, j)` or `(j, i)` exactly when some pair of the symmetrised list
is `(i, j)`, as Boolean tests. -/
theorem uv_any_sym (i j : ℕ) (E : List (ℕ × ℕ)) :
    E.any (fun e => (decide (i = e.1) && decide (j = e.2)) ||
        (decide (j = e.1) && decide (i = e.2))) =
      (symE E).any (fun e => decide (i = e.1) && decide (j = e.2)) := by
  have h : ∀ L : List (ℕ × ℕ),
      L.any (fun e => (decide (i = e.1) && decide (j = e.2)) ||
        (decide (j = e.1) && decide (i = e.2))) =
      (L.any (fun e => decide (i = e.1) && decide (j = e.2)) ||
        L.any (fun e => decide (i = e.2) && decide (j = e.1))) := by
    intro L
    induction L with
    | nil => rfl
    | cons e L ih =>
      rw [List.any_cons, List.any_cons, List.any_cons, ih, uv_or_swap,
        Bool.and_comm (decide (j = e.1))]
  unfold symE
  rw [List.any_append, List.any_map]
  exact h E

/-- The writer on the runs of the pairs in the copy `(j, i)`: it finds the pair `(i, j)` in
one of the two orientations. The additional bit of the state is kept if there is no pair,
and is `false` otherwise. -/
theorem uv_wr_arcs (i j : ℕ) (E : List (ℕ × ℕ)) (arc b : Bool)
    (G : List (Option (Option (VT × Fin 4) × Fin 4))) :
    uv_fold (⟨false, arc, false, false, false, false, false, false, 0⟩, b)
        (vm_tags (vm_arcs E) i j ++ G) =
      uv_fold (⟨false, arc || E.any (fun e => (decide (i = e.1) && decide (j = e.2)) ||
        (decide (j = e.1) && decide (i = e.2))), false, false, false, false, false, false, 0⟩,
        E.isEmpty && b) G := by
  induction E generalizing arc b with
  | nil =>
    show uv_fold (⟨false, arc, false, false, false, false, false, false, 0⟩, b) G =
      uv_fold (⟨false, arc || false, false, false, false, false, false, false, 0⟩, b) G
    rw [Bool.or_false]
  | cons e E ih =>
    obtain ⟨a, c⟩ := e
    show uv_fold (⟨false, arc || ((decide ((cls (i + 1 - a)).val = 1) &&
        decide ((cls (j + 1 - c)).val = 1)) || (decide ((cls (j + 1 - a)).val = 1) &&
        decide ((cls (i + 1 - c)).val = 1))), false, false, false, false, false, false, 0⟩, false)
        (vm_tags (vm_arcs E) i j ++ G) = _
    rw [ih, vm_dec_one, vm_dec_one, vm_dec_one, vm_dec_one, List.any_cons, Bool.or_assoc,
      Bool.and_false]
    rfl

/-- The writer on the runs of the entries in the copy `(j, i)`: it acts as the directed
writer and keeps the additional bit of the state. -/
theorem uv_wr_ents (i j : ℕ) (vs : List ℕ) (s : VS) (b : Bool)
    (G : List (Option (Option (VT × Fin 4) × Fin 4))) :
    uv_fold (s, b) (vm_tags (vm_ents vs) i j ++ G) = uv_fold (vs.foldl (vm_ent i j) s, b) G := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    show [] ++ uv_fold (vm_ent i j s v, b) (vm_tags (vm_ents vs) i j ++ G) =
      uv_fold (vs.foldl (vm_ent i j) (vm_ent i j s v), b) G
    exact ih (vm_ent i j s v)

/-- The writer on the copy `(j, i)`, from any state: it writes the verdict of the state that
the directed writer reaches for the symmetrised pair list. -/
theorem uv_copy_run (E : List (ℕ × ℕ)) (n k : ℕ) (vs : List ℕ) (r i j : ℕ) (s : VS × Bool) :
    uv_fold s (vm_tags ((VT.g T0.rz, 0) :: vm_tail E n k vs r) i j) =
      [vErr (vs.foldl (vm_ent i j) ⟨false,
        (symE E).any (fun e => decide (i = e.1) && decide (j = e.2)), decide (i = n), false, false,
        false, false, false, 0⟩)] := by
  obtain ⟨s, b⟩ := s
  rw [vm_tags_tail]
  show uv_fold (⟨false, false, false, false, false, false, false, false, 0⟩, b)
    (vm_tags (vm_arcs E) i j ++ _) = _
  rw [uv_wr_arcs]
  show uv_fold (⟨false, false || E.any (fun e => (decide (i = e.1) && decide (j = e.2)) ||
      (decide (j = e.1) && decide (i = e.2))),
      decide ((cls (i + 1 - n)).val = 1), false, false, false, false, false, 0⟩, E.isEmpty && b)
    (vm_tags (vm_ents vs) i j ++ _) = _
  rw [uv_wr_ents, vm_dec_one, Bool.false_or, uv_any_sym]
  rfl

/-- The writer on the copy `(j, i)`, from any state, writes the error bit of the copy for
the symmetrised pair list. -/
theorem uv_copy (E : List (ℕ × ℕ)) (n k : ℕ) (vs : List ℕ) (r i j : ℕ) (s : VS × Bool) :
    uv_fold s (vm_tags ((VT.g T0.rz, 0) :: vm_tail E n k vs r) i j) =
      [errAt (symE E) n vs i j] := by
  rw [uv_copy_run, vm_verdict]

/-! ### The writer on all copies -/

/-- The writer, applied to a marked word whose letters spell the runs of a pair after two
rounds, writes the error bits of all copies for the symmetrised pair list. -/
theorem uv_writer (E : List (ℕ × ℕ)) (n k : ℕ) (vs : List ℕ) (r : ℕ)
    (z : List (Option (Lt (Option (Option (VT × Fin 4) × Fin 4)))))
    (hz : z.filterMap id =
      wd (rnd (n + 1) vSel1 (rnd (n + 1) vSel0 ((VT.g T0.rz, 0) :: vm_tail E n k vs r)))) :
    Universal.trRun uwδ (fun _ => []) (vsInit, false) z =
      (List.range (n + 1)).flatMap fun j => (List.range (n + 1)).flatMap fun i =>
        [errAt (symE E) n vs i j] := by
  rw [uv_wr_filter, hz, uv_wr_wd, vm_rnd_tags]
  exact uv_fold_flat _ _
    (fun j s => uv_fold_flat _ _ (fun i s => uv_copy E n k vs r i j s) _ s) _ _

/-! ### The specification of the error test -/

/-- The error test computes the acceptance predicate of the directed verifier on the
symmetrised pair list (the decoded list, except possibly when the number of vertices is
`0`). -/
theorem uVe_spec (x c : List Bool) :
    ∃ E' : List (ℕ × ℕ), (E' = (decodeIS x).1 ∨ (decodeIS x).2.1 = 0) ∧
      (!uVe (x, c)) = accB (symE E') (decodeIS x).2.1 (certList c) := by
  obtain ⟨E', k, r, h1, h2, h3⟩ := vm_pack_spec x c
  refine ⟨E', h3, ?_⟩
  have h4 := vm_rounds _ _ _ h1 h2 (vm_tail_ne _ _ _ _ _)
  have h5 := uv_writer E' _ k (certList c) r _ h4
  unfold uVe
  rw [h5]
  exact vm_acc (symE E') _ (certList c)

/-! ### The specification of the verifier -/

/-- The verdict of the classifier contains `false` exactly when there is one vertex. -/
theorem uv_out_one (n : ℕ) : (ncOut (cls n)).any (fun b => !b) = decide (n = 1) := by
  have hv : (cls n).val = min n 3 := rfl
  unfold ncOut
  rw [hv]
  by_cases h1 : n = 1
  · subst h1
    rfl
  · have h2 : ¬ min n 3 = 1 := by omega
    rw [ite_eq_right h2, decide_eq_false h1]
    by_cases h3 : min n 3 = 3
    · rw [ite_eq_left h3]
      rfl
    · rw [ite_eq_right h3]
      rfl

/-- The verdict of the classifier contains `true` exactly when there are at least three
vertices. -/
theorem uv_out_three (n : ℕ) : (ncOut (cls n)).any id = decide (3 ≤ n) := by
  have hv : (cls n).val = min n 3 := rfl
  unfold ncOut
  rw [hv]
  by_cases h1 : n = 1
  · subst h1
    rfl
  · have h2 : ¬ min n 3 = 1 := by omega
    rw [ite_eq_right h2]
    by_cases h3 : min n 3 = 3
    · have h4 : 3 ≤ n := by omega
      rw [ite_eq_left h3, decide_eq_true h4]
      rfl
    · have h4 : ¬ 3 ≤ n := by omega
      rw [ite_eq_right h3, decide_eq_false h4]
      rfl

/-- The verifier computes the machine-free acceptance predicate, for every pair. -/
theorem uV_spec (x c : List Bool) :
    uV (x, c) = uAccB (decodeIS x).1 (decodeIS x).2.1 (certList c) := by
  obtain ⟨E', hE, h⟩ := uVe_spec x c
  unfold uV uAccB
  rw [uCl_spec, uv_out_one, uv_out_three, h]
  rcases hE with rfl | h0
  · rfl
  · rw [h0]
    rfl

/-! ### The verifier is computable in polynomial time -/

/-- A scan of the output of the classifier is computable in polynomial time. -/
theorem uv_cl_computable (pred : Bool → Bool) :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool (fun p => (uCl p).any pred)) := by
  have h1 : Nonempty (TM2ComputableInPolyTime encodePair (id : List Bool → List Bool)
      (fun p => Universal.trRun ncδ ncFin .e0 (encodePair p))) :=
    ⟨Universal.transducerComputable encodePair ncδ ncFin .e0⟩
  have h2 : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun l => (id l).any pred)) :=
    ⟨anyComputableInPolyTime (id : List Bool → _) pred⟩
  have h := LTSRone.ptComp h1 h2
  refine (congrArg (fun f => Nonempty (TM2ComputableInPolyTime encodePair encodeBool f)) ?_).mp h
  funext p
  simp only [Function.comp_apply, id_eq, uCl]

/-- The error test is computable in polynomial time: the packer, two rounds, the writer, a
scan. -/
theorem uv_uVe_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool uVe) := by
  have h1 : Nonempty (TM2ComputableInPolyTime encodePair
      (id : List (Option (Lt VT)) → List (Option (Lt VT)))
      (fun p => Universal.trRun vpδ vpFin (.s0, false) (encodePair p))) :=
    ⟨Universal.transducerComputable encodePair vpδ vpFin (.s0, false)⟩
  have h2 := Clq.round_computable vTk0 vSel0
  have h3 := Clq.round_computable vTk1 vSel1
  have h4 : Nonempty (TM2ComputableInPolyTime
      (id : List (Option (Lt (Option (Option (VT × Fin 4) × Fin 4)))) → _)
      (id : List Bool → List Bool)
      (fun z => Universal.trRun uwδ (fun _ => []) (vsInit, false) (id z))) :=
    ⟨Universal.transducerComputable
      (id : List (Option (Lt (Option (Option (VT × Fin 4) × Fin 4)))) → _) uwδ
      (fun _ => []) (vsInit, false)⟩
  have h5 : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun l => (id l).any id)) :=
    ⟨anyComputableInPolyTime (id : List Bool → _) id⟩
  have h := LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp h1 h2) h3) h4) h5
  refine (congrArg (fun f => Nonempty (TM2ComputableInPolyTime encodePair encodeBool f)) ?_).mp h
  funext p
  simp only [Function.comp_apply, id_eq, uVe]

/-- The verifier is computable in polynomial time. -/
theorem uV_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool uV) := by
  obtain ⟨h1⟩ := uv_cl_computable (fun b => !b)
  obtain ⟨h2⟩ := uv_cl_computable id
  obtain ⟨h3⟩ := uv_uVe_computable
  exact ⟨bothComputableInPolyTime (fun u v => u || v) h1
    (bothComputableInPolyTime (fun u v => u && v) h2 (notComputableInPolyTime h3))⟩

/-! ### Sanity checks of the verifier (evaluated by the kernel) -/

/-- The verifier accepts the triangle, given by the pairs `(0, 1)`, `(2, 1)`, `(2, 0)`, with
the certificate `0, 1, 2`: the pairs are used in both orientations. -/
theorem uV_accepts_triangle :
    uV (encodeIS [(0, 1), (2, 1), (2, 0)] 3 0, encCert [0, 1, 2]) = true := by
  decide +kernel

/-- The verifier accepts the triangle with the reversed certificate `2, 1, 0`. -/
theorem uV_accepts_reversed :
    uV (encodeIS [(0, 1), (2, 1), (2, 0)] 3 0, encCert [2, 1, 0]) = true := by
  decide +kernel

/-- A repeated vertex is rejected. -/
theorem uV_rejects_repeated :
    uV (encodeIS [(0, 1), (2, 1), (2, 0)] 3 0, encCert [0, 1, 1]) = false := by
  decide +kernel

/-- A missing vertex is rejected. -/
theorem uV_rejects_missing :
    uV (encodeIS [(0, 1), (2, 1), (2, 0)] 3 0, encCert [0, 1]) = false := by
  decide +kernel

/-- A step that is not an edge is rejected: in the cycle on four vertices the vertices `0`
and `2` are not adjacent. -/
theorem uV_rejects_nonEdge :
    uV (encodeIS [(0, 1), (1, 2), (2, 3), (3, 0)] 4 0, encCert [0, 2, 1, 3]) = false := by
  decide +kernel

/-- A wrong closing step is rejected: on the path `0 - 1 - 2` the list `0, 1, 2` fails only
at the step from the last entry to the first. -/
theorem uV_rejects_closing : uV (encodeIS [(0, 1), (2, 1)] 3 0, encCert [0, 1, 2]) = false := by
  decide +kernel

/-- The graph with one vertex is accepted, with the empty certificate. -/
theorem uV_accepts_one : uV (encodeIS [] 1 0, []) = true := by
  decide +kernel

/-- A graph with two vertices is rejected, even with both pairs between them. -/
theorem uV_rejects_two : uV (encodeIS [(0, 1), (1, 0)] 2 0, encCert [0, 1]) = false := by
  decide +kernel

/-- The empty string, an instance without vertices, is rejected. -/
theorem uV_rejects_zero : uV ([], []) = false := by
  decide +kernel

end UHam

end

/-! ## Part 5. The reduction machine: one transducer and the counter machine -/

section

open Turing Computability

namespace UHam

open CnfS ISet Clq DHam

/-! ### The counter machine on the instruction blocks of the transducer -/

/-- The block `trI`, run with the counter `c`, writes the codes of the pairs `(c, c + 1)` and
`(c + 1, c + 2)` and adds three to the counter. -/
theorem um_trI (r : List AbsI) (c t : ℕ) :
    absF (trI ++ r) c t =
      encEdge (c, c + 1) ++ (encEdge (c + 1, c + 2) ++ absF r (c + 3) t) := by
  rw [trI, List.append_assoc, hq_arc (hq_numC 0 c t) (hq_numC 1 c t), List.append_assoc,
    hq_arc (hq_numC 1 c t) (hq_numC 2 c t)]
  rfl

/-- The block `lpI` writes the code of the pair `(2, 0)` and leaves the counters unchanged. -/
theorem um_lpI (r : List AbsI) (c t : ℕ) :
    absF (lpI ++ r) c t = encEdge (2, 0) ++ absF r c t :=
  rfl

/-- The block `enI`, run with the counter `c`, writes `false`, `true ^ c`, `false` and leaves
the counters unchanged. -/
theorem um_enI (r : List AbsI) (c t : ℕ) :
    absF (enI ++ r) c t = false :: (List.replicate c true ++ false :: absF r c t) :=
  rfl

/-- The block `trI ++ (lpI ++ enI)`, run with the counter `0`, writes the codes of the pairs of
the triangle, then `false`, `true ^ 3`, `false`, and leaves the counter `3`. -/
theorem um_tri (r : List AbsI) (t : ℕ) :
    absF ((trI ++ (lpI ++ enI)) ++ r) 0 t =
      encEdge (0, 1) ++ (encEdge (1, 2) ++ (encEdge (2, 0) ++
        false :: (List.replicate 3 true ++ false :: absF r 3 t))) := by
  rw [List.append_assoc, um_trI, List.append_assoc, um_lpI, um_enI]

/-- The block `trI ++ (lpI ++ enI)`, run with both counters `0`, writes the code of the
triangle: the pairs `(0, 1)`, `(1, 2)`, `(2, 0)`, three vertices, third component `0`. -/
theorem um_tri0 : absF (trI ++ (lpI ++ enI)) 0 0 = encodeIS [(0, 1), (1, 2), (2, 0)] 3 0 := by
  decide +kernel

/-! ### The states after the pair list -/

/-- In the final state the transducer writes nothing. -/
theorem um_dd (w : List Bool) : Universal.trRun sδ sFin .dd w = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- In the state of the third component the output is one `true` for every leading `true` of
the input, whatever the counters are. -/
theorem um_kk (w : List Bool) (c t : ℕ) :
    absF (Universal.trRun sδ sFin .kk w) c t = List.replicate (decK w) true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | false =>
      show absF (Universal.trRun sδ sFin .dd w) c t = _
      rw [um_dd]
      rfl
    | true =>
      show true :: absF (Universal.trRun sδ sFin .kk w) c t = _
      rw [ih]
      rfl

/-- The two fixed edges of the triples of the vertices `m, …, m + n - 1`. -/
def um_tr (m n : ℕ) : List (ℕ × ℕ) :=
  (List.range' m n).flatMap fun v => [(3 * v, 3 * v + 1), (3 * v + 1, 3 * v + 2)]

/-- The fixed edges of the vertices `m, …, m + n`: the two of the vertex `m`, then those of
the vertices `m + 1, …, m + n`. -/
theorem um_tr_succ (m n : ℕ) :
    um_tr m (n + 1) = (3 * m, 3 * m + 1) :: (3 * m + 1, 3 * m + 2) :: um_tr (m + 1) n := rfl

/-- The list `sTri n` is the list of the fixed edges of the vertices `0, …, n - 1`. -/
theorem um_sTri (n : ℕ) : sTri n = um_tr 0 n := by
  rw [sTri, um_tr, List.range_eq_range']

/-- In the run of the number of vertices, with the counter `3 m`: every further unit writes the
two fixed edges of a triple, the end of the run writes the counter, and the third component is
copied. -/
theorem um_nn (w : List Bool) : ∀ m t : ℕ,
    absF (Universal.trRun sδ sFin .nn w) (3 * m) t =
      (um_tr m (decN w).1).flatMap encEdge ++
        false :: (List.replicate (3 * (m + (decN w).1)) true ++
          false :: List.replicate (decN w).2 true) := by
  induction w with
  | nil =>
    intro m t
    rfl
  | cons a w ih =>
    intro m t
    cases a with
    | false =>
      show absF (enI ++ Universal.trRun sδ sFin .kk w) (3 * m) t = _
      rw [um_enI, um_kk]
      rfl
    | true =>
      show absF (trI ++ Universal.trRun sδ sFin .nn w) (3 * m) t =
        (um_tr m ((decN w).1 + 1)).flatMap encEdge ++
          false :: (List.replicate (3 * (m + ((decN w).1 + 1))) true ++
            false :: List.replicate (decN w).2 true)
      rw [um_trI, show 3 * m + 3 = 3 * (m + 1) from by omega, ih, um_tr_succ,
        List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
        show m + 1 + (decN w).1 = m + ((decN w).1 + 1) from by omega]

/-- Before the first unit of the number of vertices: the fixed part of the split graph is
written, then the number of its vertices, and the third component is copied. -/
theorem um_n0 (w : List Bool) :
    absF (Universal.trRun sδ sFin .n0 w) 0 0 =
      (sT (decN w).1).flatMap encEdge ++
        false :: (List.replicate (sN (decN w).1) true ++
          false :: List.replicate (decN w).2 true) := by
  cases w with
  | nil => decide +kernel
  | cons a w =>
    cases a with
    | false =>
      show absF ((trI ++ (lpI ++ enI)) ++ Universal.trRun sδ sFin .kk w) 0 0 = _
      rw [um_tri, um_kk]
      rfl
    | true =>
      show absF (trI ++ Universal.trRun sδ sFin .nn w) 0 0 =
        (sT ((decN w).1 + 1)).flatMap encEdge ++
          false :: (List.replicate (sN ((decN w).1 + 1)) true ++
            false :: List.replicate (decN w).2 true)
      rw [um_trI, show 0 + 3 = 3 * 1 from rfl, um_nn, sT, sN,
        ite_eq_right (Nat.add_one_ne_zero _), ite_eq_right (Nat.add_one_ne_zero _), um_sTri,
        um_tr_succ, List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
        show 1 + (decN w).1 = (decN w).1 + 1 from by omega]

/-! ### The pair list -/

/-- The transducer state of a decoder state. -/
def um_st : DMode → SQ
  | .e0 => .e0
  | .eu _ => .eu
  | .ev _ _ => .ev

/-- The part of the code of the current pair that the transducer has already written when the
decoder of the input is in the given state. -/
def um_pre : DMode → List Bool
  | .e0 => []
  | .eu u => true :: List.replicate (3 * u) true
  | .ev u v => true :: (List.replicate (3 * u + 2) true ++ false :: List.replicate (3 * v) true)

/-- Three more units: `true ^ (3 n)` followed by three `true`s is `true ^ (3 (n + 1))`. -/
theorem um_rep3 (n : ℕ) (l : List Bool) :
    List.replicate (3 * n) true ++ true :: true :: true :: l =
      List.replicate (3 * (n + 1)) true ++ l := by
  rw [show 3 * (n + 1) = 3 * n + 3 from by omega, List.replicate_add, List.append_assoc]
  rfl

/-- The code of the pair `(a, b)` is the unfinished pair `true`, `true ^ a`, `false`,
`true ^ b` followed by the closing `false`. -/
theorem um_edge (a b : ℕ) (l : List Bool) :
    true :: (List.replicate a true ++ false :: List.replicate b true) ++ false :: l =
      encEdge (a, b) ++ l := by
  simp only [encEdge, List.cons_append, List.append_assoc, List.nil_append]

/-- The code of an instance with one more pair in front: the code of the pair, then the code
of the instance. -/
theorem um_encodeIS_cons (e : ℕ × ℕ) (E : List (ℕ × ℕ)) (n k : ℕ) :
    encodeIS (e :: E) n k = encEdge e ++ encodeIS E n k := by
  rw [encodeIS, List.flatMap_cons, List.append_assoc]
  rfl

/-- The output of the reduction from any state of the pair list: together with the part of the
current pair that is already written, it is the code of the split instance, in which the pair
that the input ends inside of is closed. -/
theorem um_run (w : List Bool) : ∀ m : DMode,
    um_pre m ++ absF (Universal.trRun sδ sFin (um_st m) w) 0 0 =
      encodeIS (sE ((decG m w).1 ++ opG m w) ++ sT (decG m w).2.1) (sN (decG m w).2.1)
        (decG m w).2.2 := by
  induction w with
  | nil =>
    intro m
    cases m with
    | e0 => exact um_tri0
    | eu u =>
      show true :: (List.replicate (3 * u) true ++
          true :: true :: false :: false :: absF (trI ++ (lpI ++ enI)) 0 0) =
        encodeIS ((3 * u + 2, 3 * 0) :: [(0, 1), (1, 2), (2, 0)]) 3 0
      rw [um_encodeIS_cons, um_tri0, ← um_edge, List.replicate_add, List.cons_append,
        List.append_assoc, List.append_assoc]
      rfl
    | ev u v =>
      show um_pre (.ev u v) ++ false :: absF (trI ++ (lpI ++ enI)) 0 0 =
        encodeIS ((3 * u + 2, 3 * v) :: [(0, 1), (1, 2), (2, 0)]) 3 0
      rw [um_encodeIS_cons, um_tri0]
      exact um_edge _ _ _
  | cons a w ih =>
    intro m
    cases m with
    | e0 =>
      cases a with
      | true => exact ih (.eu 0)
      | false =>
        show absF (Universal.trRun sδ sFin .n0 w) 0 0 =
          encodeIS (sE ([] ++ []) ++ sT (decN w).1) (sN (decN w).1) (decN w).2
        rw [um_n0]
        rfl
    | eu u =>
      cases a with
      | true =>
        refine Eq.trans ?_ (ih (.eu (u + 1)))
        show true :: (List.replicate (3 * u) true ++
            true :: true :: true :: absF (Universal.trRun sδ sFin .eu w) 0 0) =
          true :: (List.replicate (3 * (u + 1)) true ++
            absF (Universal.trRun sδ sFin .eu w) 0 0)
        rw [um_rep3]
      | false =>
        refine Eq.trans ?_ (ih (.ev u 0))
        show true :: (List.replicate (3 * u) true ++
            true :: true :: false :: absF (Universal.trRun sδ sFin .ev w) 0 0) =
          true :: ((List.replicate (3 * u + 2) true ++ false :: List.replicate (3 * 0) true) ++
            absF (Universal.trRun sδ sFin .ev w) 0 0)
        rw [List.replicate_add, List.append_assoc, List.append_assoc]
        rfl
    | ev u v =>
      cases a with
      | true =>
        refine Eq.trans ?_ (ih (.ev u (v + 1)))
        show true :: ((List.replicate (3 * u + 2) true ++ false :: List.replicate (3 * v) true) ++
            true :: true :: true :: absF (Universal.trRun sδ sFin .ev w) 0 0) =
          true :: ((List.replicate (3 * u + 2) true ++
            false :: List.replicate (3 * (v + 1)) true) ++
              absF (Universal.trRun sδ sFin .ev w) 0 0)
        rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append, um_rep3]
      | false =>
        show um_pre (.ev u v) ++ false :: absF (Universal.trRun sδ sFin .e0 w) 0 0 =
          encodeIS ((3 * u + 2, 3 * v) ::
            (sE ((decG .e0 w).1 ++ opG .e0 w) ++ sT (decG .e0 w).2.1))
            (sN (decG .e0 w).2.1) (decG .e0 w).2.2
        rw [um_encodeIS_cons, ← ih .e0]
        exact um_edge _ _ _

/-! ### The pair that the input ends inside of -/

/-- From any state of the decoder: if the decoded number of vertices is not zero, the input
does not end inside a pair. -/
theorem um_opG_nil (w : List Bool) : ∀ m : DMode, (decG m w).2.1 ≠ 0 → opG m w = [] := by
  induction w with
  | nil =>
    intro m h
    cases m <;> exact absurd rfl h
  | cons a w ih =>
    intro m h
    cases m with
    | e0 =>
      cases a with
      | true => exact ih (.eu 0) h
      | false => rfl
    | eu u =>
      cases a with
      | true => exact ih (.eu (u + 1)) h
      | false => exact ih (.ev u 0) h
    | ev u v =>
      cases a with
      | true => exact ih (.ev u (v + 1)) h
      | false => exact ih .e0 h

/-- From any state of the decoder: at most one pair is closed. -/
theorem um_opG_len (w : List Bool) : ∀ m : DMode, (opG m w).length ≤ 1 := by
  induction w with
  | nil =>
    intro m
    cases m with
    | e0 => exact Nat.zero_le 1
    | eu u => exact Nat.le_refl 1
    | ev u v => exact Nat.le_refl 1
  | cons a w ih =>
    intro m
    cases m with
    | e0 =>
      cases a with
      | true => exact ih (.eu 0)
      | false => exact Nat.zero_le 1
    | eu u =>
      cases a with
      | true => exact ih (.eu (u + 1))
      | false => exact ih (.ev u 0)
    | ev u v =>
      cases a with
      | true => exact ih (.ev u (v + 1))
      | false => exact ih .e0

/-- Inside a first number, the rest `true ^ a`, `false` of the number leads to the start of
the second number. -/
theorem um_opG_eu (a : ℕ) (w : List Bool) : ∀ u : ℕ,
    opG (.eu u) (List.replicate a true ++ false :: w) = opG (.ev (u + a) 0) w := by
  induction a with
  | zero => intro u; rfl
  | succ a ih =>
    intro u
    rw [List.replicate_succ, List.cons_append, opG, ih]
    congr 2
    omega

/-- Inside a second number, the rest `true ^ a`, `false` of the number leads to a pair
boundary. -/
theorem um_opG_ev (a u : ℕ) (w : List Bool) : ∀ v : ℕ,
    opG (.ev u v) (List.replicate a true ++ false :: w) = opG .e0 w := by
  induction a with
  | zero => intro v; rfl
  | succ a ih =>
    intro v
    rw [List.replicate_succ, List.cons_append, opG, ih]

/-! ### The specification of the reduction and its computability -/

/-- If the decoded number of vertices is not zero, the string does not end inside a pair:
the list `uOpen w` is empty. -/
theorem uOpen_eq_nil (w : List Bool) (h : (decodeIS w).2.1 ≠ 0) : uOpen w = [] :=
  um_opG_nil w .e0 h

/-- At most one pair is closed at the end of the input. -/
theorem uOpen_length_le (w : List Bool) : (uOpen w).length ≤ 1 :=
  um_opG_len w .e0

/-- The code of an instance does not end inside a pair. -/
theorem uOpen_encodeIS (E : List (ℕ × ℕ)) (n k : ℕ) : uOpen (encodeIS E n k) = [] := by
  unfold uOpen encodeIS
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨u, v⟩ := e
    have h : List.flatMap encEdge ((u, v) :: E) ++
        false :: (List.replicate n true ++ false :: List.replicate k true) =
        true :: (List.replicate u true ++ false :: (List.replicate v true ++ false ::
          (List.flatMap encEdge E ++
            false :: (List.replicate n true ++ false :: List.replicate k true)))) := by
      simp only [encEdge, List.flatMap_cons, List.cons_append, List.append_assoc,
        List.nil_append]
    rw [h, opG, um_opG_eu, um_opG_ev, ih]

/-- The specification of the reduction, for EVERY bitstring. -/
theorem uRed_spec (w : List Bool) :
    uRed w = encodeIS (sE ((decodeIS w).1 ++ uOpen w) ++ sT (decodeIS w).2.1)
      (sN (decodeIS w).2.1) (decodeIS w).2.2 :=
  um_run w .e0

/-- On the code of an instance `(E, n, k)` the reduction yields the code of the instance
`(sE E ++ sT n, sN n, k)`, the split instance. -/
theorem uRed_encodeIS (E : List (ℕ × ℕ)) (n k : ℕ) :
    uRed (encodeIS E n k) = encodeIS (sE E ++ sT n) (sN n) k := by
  rw [uRed_spec, decodeIS_encodeIS, uOpen_encodeIS, List.append_nil]

/-- The reduction is computable in polynomial time. -/
theorem uRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits uRed) := by
  obtain ⟨h2⟩ := absComputable
  have h1 := Universal.transducerComputable (id : List Bool → List Bool) sδ sFin .e0
  exact ⟨compComputableInPolyTime h1 h2⟩

/-- The reduction maps the empty string to the code of the triangle. -/
theorem uRed_nil : uRed [] = encodeIS [(0, 1), (1, 2), (2, 0)] 3 0 := by
  decide +kernel

/-- The reduction maps the code of one vertex with a loop to a code of the triangle: the
image `(2, 0)` of the loop and the path `0, 1, 2` of the vertex. -/
theorem uRed_loop : uRed (encodeIS [(0, 0)] 1 0) = encodeIS [(2, 0), (0, 1), (1, 2)] 3 0 := by
  decide +kernel

/-- The reduction maps the code of the directed cycle on two vertices to a code of the cycle
`0, 1, 2, 3, 4, 5` on six vertices. -/
theorem uRed_twoCycle :
    uRed (encodeIS [(0, 1), (1, 0)] 2 0) =
      encodeIS [(2, 3), (5, 0), (0, 1), (1, 2), (3, 4), (4, 5)] 6 0 := by
  decide +kernel

/-- A string that ends inside the first number of a pair: the pair `(1, 0)` is closed, and
its image `(5, 0)` and the triangle are written. -/
theorem uRed_open : uRed [true, true] = encodeIS [(5, 0), (0, 1), (1, 2), (2, 0)] 3 0 := by
  decide +kernel

end UHam

end

/-! ## Part 6. Assembly: membership in NP, the reduction and the theorems -/

section

open Turing Computability

namespace UHam

open CnfS ISet Clq DHam

/-! ### Membership in NP -/

/-- The verifier accepts the pair `(x, c)` exactly when the instance decoded
from `x` has exactly one vertex, or has at least three vertices and the
entries of the certificate `c` list a Hamiltonian cycle of it. -/
theorem uV_iff (x c : List Bool) :
    uV (x, c) = true ↔ (decodeIS x).2.1 = 1 ∨ (3 ≤ (decodeIS x).2.1 ∧
      HamList (Adj (decodeIS x).1) (fun v => v < (decodeIS x).2.1) (certList c)) := by
  rw [uV_spec, uAccB_iff]

/-- Soundness of the verifier, for every certificate. -/
theorem uV_sound (x c : List Bool) (h : uV (x, c) = true) : x ∈ UndirHamCycle := by
  rcases (uV_iff x c).1 h with h1 | ⟨h3, hl⟩
  · exact (hasHamCycle_iff_list _ _).2 (Or.inl h1)
  · exact (hasHamCycle_iff_list _ _).2 (Or.inr ⟨h3, certList c, hl⟩)

/-- Completeness of the verifier: a member has an accepted certificate of
length at most `|x| ^ 2`: the empty certificate if there is one vertex, and
otherwise the list of the vertices of a Hamiltonian cycle. -/
theorem uV_complete (x : List Bool) (h : x ∈ UndirHamCycle) :
    ∃ c : List Bool, c.length ≤ x.length * x.length ∧ uV (x, c) = true := by
  rcases (hasHamCycle_iff_list _ _).1 h with h1 | ⟨h3, l, hl⟩
  · exact ⟨[], Nat.zero_le _, (uV_iff x []).2 (Or.inl h1)⟩
  · refine ⟨encCert l, ?_, ?_⟩
    · have h1 := encCert_length_le l (decodeIS x).2.1 fun v hv => (hl.2.1 v).1 hv
      have h2 : l.length = (decodeIS x).2.1 := hamList_length_lt hl
      have h4 : (decodeIS x).2.1 ≤ x.length := vf_decG_le x .e0
      rw [h2] at h1
      exact h1.trans (Nat.mul_le_mul h4 h4)
    · rw [uV_iff, certList_encCert]
      exact Or.inr ⟨h3, hl⟩

/-- Correctness of the verifier. -/
theorem uV_correct (x : List Bool) :
    x ∈ UndirHamCycle ↔ ∃ c : List Bool, c.length ≤ x.length * x.length ∧ uV (x, c) = true :=
  ⟨uV_complete x, fun ⟨c, _, h⟩ => uV_sound x c h⟩

/-! ### The reduction -/

/-- What the total decoder reads from the output of the reduction, for every
bitstring: the images of the decoded pairs and of the pair that the input
ends inside of, the fixed part of the split graph, its number of vertices
and the third component of the input. -/
theorem decodeIS_uRed (w : List Bool) :
    decodeIS (uRed w) = (sE ((decodeIS w).1 ++ uOpen w) ++ sT (decodeIS w).2.1,
      sN (decodeIS w).2.1, (decodeIS w).2.2) := by
  rw [uRed_spec, decodeIS_encodeIS]

/-- An input whose decoded number of vertices is `0`, in particular an input
that ends inside the pair list, is mapped to a code of a graph on three
vertices whose pair list ends with the triangle. -/
theorem decodeIS_uRed_zero (w : List Bool) (h : (decodeIS w).2.1 = 0) :
    decodeIS (uRed w) =
      (sE ((decodeIS w).1 ++ uOpen w) ++ [(0, 1), (1, 2), (2, 0)], 3, (decodeIS w).2.2) := by
  rw [decodeIS_uRed, h]
  rfl

/-- The pair list of the split graph has no loop. -/
theorem split_noLoop (E : List (ℕ × ℕ)) (n : ℕ) : ∀ e ∈ sE E ++ sT n, e.1 ≠ e.2 := by
  rintro ⟨x, y⟩ he
  show x ≠ y
  rcases List.mem_append.1 he with he | he
  · obtain ⟨u, v, -, rfl, rfl⟩ := (up_mem_sE E x y).1 he
    omega
  · unfold sT at he
    split at he
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
      omega
    · obtain ⟨v, -, h | h⟩ := (up_mem_sTri n x y).1 he <;> omega

/-- Correctness of the reduction, for every bitstring. -/
theorem uRed_mem (w : List Bool) : w ∈ DirHamCycle ↔ uRed w ∈ UndirHamCycle := by
  rw [uRed_spec, encodeIS_mem_undirHamCycle]
  refine split_iff _ _ _ ?_
  by_cases h : (decodeIS w).2.1 = 0
  · exact Or.inr h
  · exact Or.inl (uOpen_eq_nil w h)

/-! ### Strings that end inside the pair list or inside the run for `n`

What the total decoder reads from such a string, what the reduction writes
for it, and that it is not a member of `UndirHamCycle` if it ends inside the
pair list. -/

/-- The total decoder on a string that begins with the codes of the pairs of
`E`: these pairs, followed by what is decoded from the rest. -/
theorem decodeIS_pairs_append (E : List (ℕ × ℕ)) (w : List Bool) :
    decodeIS (E.flatMap encEdge ++ w) = (E ++ (decodeIS w).1, (decodeIS w).2) := by
  unfold decodeIS
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.flatMap_cons, List.append_assoc, decG_encEdge, ih]
    rfl

/-- The decoder inside a first number, on units alone: no pair and no
vertex. -/
theorem uc_decG_eu (a : ℕ) : ∀ u : ℕ, decG (.eu u) (List.replicate a true) = ([], 0, 0) := by
  induction a with
  | zero => intro u; rfl
  | succ a ih =>
    intro u
    rw [List.replicate_succ]
    exact ih (u + 1)

/-- The decoder inside a second number, on units alone: no pair and no
vertex. -/
theorem uc_decG_ev (a u : ℕ) :
    ∀ v : ℕ, decG (.ev u v) (List.replicate a true) = ([], 0, 0) := by
  induction a with
  | zero => intro v; rfl
  | succ a ih =>
    intro v
    rw [List.replicate_succ]
    exact ih (v + 1)

/-- The decoder of the number of vertices on units alone: their number, and
the third component `0`. -/
theorem uc_decN (m : ℕ) : decN (List.replicate m true) = (m, 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    show ((decN (List.replicate m true)).1 + 1, (decN (List.replicate m true)).2) = _
    rw [ih]

/-- A string that ends at a pair boundary of the pair list decodes to the
pairs read and to no vertex. -/
theorem decodeIS_cut_boundary (E : List (ℕ × ℕ)) : decodeIS (E.flatMap encEdge) = (E, 0, 0) := by
  have h := decodeIS_pairs_append E []
  rw [List.append_nil] at h
  rw [h]
  show (E ++ [], 0, 0) = _
  rw [List.append_nil]

/-- A string that ends inside the first number of a pair decodes to the
complete pairs read and to no vertex. -/
theorem decodeIS_cut_first (E : List (ℕ × ℕ)) (a : ℕ) :
    decodeIS (E.flatMap encEdge ++ true :: List.replicate a true) = (E, 0, 0) := by
  rw [decodeIS_pairs_append]
  show (E ++ (decG (.eu 0) (List.replicate a true)).1,
    (decG (.eu 0) (List.replicate a true)).2) = _
  rw [uc_decG_eu, List.append_nil]

/-- A string that ends inside the second number of a pair decodes to the
complete pairs read and to no vertex. -/
theorem decodeIS_cut_second (E : List (ℕ × ℕ)) (u a : ℕ) :
    decodeIS (E.flatMap encEdge ++
      true :: (List.replicate u true ++ false :: List.replicate a true)) = (E, 0, 0) := by
  rw [decodeIS_pairs_append]
  show (E ++ (decG (.eu 0) (List.replicate u true ++ false :: List.replicate a true)).1,
    (decG (.eu 0) (List.replicate u true ++ false :: List.replicate a true)).2) = _
  rw [decG_eu_replicate, uc_decG_ev, List.append_nil]

/-- A string that ends inside the run for the number of vertices decodes to
the pairs read, to the number of units read so far as the number of vertices,
and to the third component `0`. -/
theorem decodeIS_cut_run (E : List (ℕ × ℕ)) (m : ℕ) :
    decodeIS (E.flatMap encEdge ++ false :: List.replicate m true) = (E, m, 0) := by
  rw [decodeIS_pairs_append]
  show (E ++ [], decN (List.replicate m true)) = _
  rw [uc_decN, List.append_nil]

/-- A string that ends at a pair boundary of the pair list is not a member. -/
theorem cut_boundary_notMem_undirHamCycle (E : List (ℕ × ℕ)) :
    E.flatMap encEdge ∉ UndirHamCycle :=
  notMem_undirHamCycle_of_zero _ (by rw [decodeIS_cut_boundary])

/-- A string that ends inside the first number of a pair is not a member. -/
theorem cut_first_notMem_undirHamCycle (E : List (ℕ × ℕ)) (a : ℕ) :
    E.flatMap encEdge ++ true :: List.replicate a true ∉ UndirHamCycle :=
  notMem_undirHamCycle_of_zero _ (by rw [decodeIS_cut_first])

/-- A string that ends inside the second number of a pair is not a member. -/
theorem cut_second_notMem_undirHamCycle (E : List (ℕ × ℕ)) (u a : ℕ) :
    E.flatMap encEdge ++ true :: (List.replicate u true ++ false :: List.replicate a true) ∉
      UndirHamCycle :=
  notMem_undirHamCycle_of_zero _ (by rw [decodeIS_cut_second])

/-- The codes of complete pairs in front of a string do not change the pair
that the string ends inside of. -/
theorem uc_opG_pairs (E : List (ℕ × ℕ)) (w : List Bool) :
    opG .e0 (E.flatMap encEdge ++ w) = opG .e0 w := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨u, v⟩ := e
    have h : List.flatMap encEdge ((u, v) :: E) ++ w =
        true :: (List.replicate u true ++ false :: (List.replicate v true ++ false ::
          (List.flatMap encEdge E ++ w))) := by
      simp only [encEdge, List.flatMap_cons, List.cons_append, List.append_assoc,
        List.nil_append]
    rw [h, opG, um_opG_eu, um_opG_ev, ih]

/-- Inside a first number, on units alone: the pair is closed with the second
number `0`. -/
theorem uc_opG_eu (a : ℕ) : ∀ u : ℕ, opG (.eu u) (List.replicate a true) = [(u + a, 0)] := by
  induction a with
  | zero => intro u; rfl
  | succ a ih =>
    intro u
    have e : u + 1 + a = u + (a + 1) := by omega
    rw [List.replicate_succ, opG, ih, e]

/-- Inside a second number, on units alone: the pair is closed. -/
theorem uc_opG_ev (a u : ℕ) :
    ∀ v : ℕ, opG (.ev u v) (List.replicate a true) = [(u, v + a)] := by
  induction a with
  | zero => intro v; rfl
  | succ a ih =>
    intro v
    have e : v + 1 + a = v + (a + 1) := by omega
    rw [List.replicate_succ, opG, ih, e]

/-- A string that ends at a pair boundary does not end inside a pair. -/
theorem uOpen_cut_boundary (E : List (ℕ × ℕ)) : uOpen (E.flatMap encEdge) = [] := by
  have h := uc_opG_pairs E []
  rw [List.append_nil] at h
  exact h

/-- A string whose pair list is closed does not end inside a pair. -/
theorem uOpen_closed (E : List (ℕ × ℕ)) (w : List Bool) :
    uOpen (E.flatMap encEdge ++ false :: w) = [] := by
  unfold uOpen
  rw [uc_opG_pairs]
  rfl

/-- A string that ends inside the first number of a pair, after `a` units of
it: the closed pair is `(a, 0)`. -/
theorem uOpen_cut_first (E : List (ℕ × ℕ)) (a : ℕ) :
    uOpen (E.flatMap encEdge ++ true :: List.replicate a true) = [(a, 0)] := by
  unfold uOpen
  rw [uc_opG_pairs]
  show opG (.eu 0) (List.replicate a true) = _
  rw [uc_opG_eu, Nat.zero_add]

/-- A string that ends inside the second number of a pair with the first
number `u`, after `a` units of the second number: the closed pair is
`(u, a)`. -/
theorem uOpen_cut_second (E : List (ℕ × ℕ)) (u a : ℕ) :
    uOpen (E.flatMap encEdge ++
      true :: (List.replicate u true ++ false :: List.replicate a true)) = [(u, a)] := by
  unfold uOpen
  rw [uc_opG_pairs]
  show opG (.eu 0) (List.replicate u true ++ false :: List.replicate a true) = _
  rw [um_opG_eu, uc_opG_ev, Nat.zero_add, Nat.zero_add]

/-- The reduction on a string that ends at a pair boundary of the pair list:
the images of the pairs read, the triangle, three vertices. -/
theorem uRed_cut_boundary (E : List (ℕ × ℕ)) :
    uRed (E.flatMap encEdge) = encodeIS (sE E ++ [(0, 1), (1, 2), (2, 0)]) 3 0 := by
  rw [uRed_spec, decodeIS_cut_boundary, uOpen_cut_boundary, List.append_nil]
  rfl

/-- The reduction on a string that ends inside the first number of a pair,
after `a` units of it: the images of the complete pairs read and of the pair
`(a, 0)`, the triangle, three vertices. -/
theorem uRed_cut_first (E : List (ℕ × ℕ)) (a : ℕ) :
    uRed (E.flatMap encEdge ++ true :: List.replicate a true) =
      encodeIS (sE (E ++ [(a, 0)]) ++ [(0, 1), (1, 2), (2, 0)]) 3 0 := by
  rw [uRed_spec, decodeIS_cut_first, uOpen_cut_first]
  rfl

/-- The reduction on a string that ends inside the second number of a pair
with the first number `u`, after `a` units of the second number: the images
of the complete pairs read and of the pair `(u, a)`, the triangle, three
vertices. -/
theorem uRed_cut_second (E : List (ℕ × ℕ)) (u a : ℕ) :
    uRed (E.flatMap encEdge ++
      true :: (List.replicate u true ++ false :: List.replicate a true)) =
      encodeIS (sE (E ++ [(u, a)]) ++ [(0, 1), (1, 2), (2, 0)]) 3 0 := by
  rw [uRed_spec, decodeIS_cut_second, uOpen_cut_second]
  rfl

/-- The reduction on a string that ends inside the run for the number of
vertices, after `m` units of it: the code of the split graph of the pairs
read on `m` vertices (with the triangle on three vertices if `m = 0`), third
component `0`. -/
theorem uRed_cut_run (E : List (ℕ × ℕ)) (m : ℕ) :
    uRed (E.flatMap encEdge ++ false :: List.replicate m true) =
      encodeIS (sE E ++ sT m) (sN m) 0 := by
  rw [uRed_spec, decodeIS_cut_run, uOpen_closed, List.append_nil]

end UHam

/-! ### The theorems -/

/-- Undirected Hamiltonian Cycle is in NP. -/
theorem inNP_undirHamCycle : InNP UndirHamCycle :=
  ⟨UHam.uV, Polynomial.X * Polynomial.X, UHam.uV_computable, fun x => by
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    exact UHam.uV_correct x⟩

/-- Directed Hamiltonian Cycle reduces to Undirected Hamiltonian Cycle in polynomial
time, by splitting every vertex into a path of three vertices. -/
theorem dirHamCycle_reducible_undirHamCycle : PolyTimeReducible DirHamCycle UndirHamCycle :=
  ⟨UHam.uRed, UHam.uRed_computable, UHam.uRed_mem⟩

/-- Undirected Hamiltonian Cycle is NP-hard. -/
theorem npHard_undirHamCycle : NPHard UndirHamCycle :=
  npHard_of_reducible npHard_dirHamCycle dirHamCycle_reducible_undirHamCycle

/-- Undirected Hamiltonian Cycle is NP-complete. -/
theorem undirHamCycle_npComplete : NPComplete UndirHamCycle :=
  ⟨inNP_undirHamCycle, npHard_undirHamCycle⟩

/-- P = NP exactly when Undirected Hamiltonian Cycle is in P. -/
theorem pEqNP_iff_inP_undirHamCycle : PEqNP ↔ InP UndirHamCycle :=
  pEqNP_iff_npComplete_inP undirHamCycle_npComplete

end

#print axioms inNP_undirHamCycle
#print axioms dirHamCycle_reducible_undirHamCycle
#print axioms npHard_undirHamCycle
#print axioms undirHamCycle_npComplete
#print axioms pEqNP_iff_inP_undirHamCycle
#print axioms UHam.hasHamCycle_iff_list
#print axioms UHam.not_hasHamCycle_zero
#print axioms UHam.hasHamCycle_one
#print axioms UHam.not_hasHamCycle_two
#print axioms UHam.ub_walk_of_chain
#print axioms UHam.ub_support_closed
#print axioms UHam.ub_walk_of_hamList
#print axioms UHam.ub_hamList_of_walk
#print axioms UHam.ub_fromRel_adj
#print axioms UHam.ub_hamList_fin_of_nat
#print axioms UHam.ub_hamList_nat_of_fin
#print axioms UHam.hasHamCycle_iff_walk
#print axioms UHam.hasHamCycle_iff_isHamiltonian
#print axioms UHam.us_hamList_ne
#print axioms UHam.us_mem_swap
#print axioms UHam.mem_symE
#print axioms UHam.adj_iff_symE
#print axioms UHam.adj_symm
#print axioms UHam.hamList_adj_iff
#print axioms UHam.hasHamCycle_iff_dir
#print axioms UHam.hasHamCycle_of_dir
#print axioms UHam.hasHamCycle_congr
#print axioms UHam.hasHamCycle_filter
#print axioms UHam.hasHamCycle_noLoop
#print axioms UHam.hasHamCycle_swap
#print axioms UHam.hasHamCycle_dedup
#print axioms UHam.hasHamCycle_perm
#print axioms UHam.hasHamCycle_mono
#print axioms UHam.hasHamCycle_two_neighbours
#print axioms UHam.hasHamCycle_closed
#print axioms UHam.arrangement_zero
#print axioms UHam.arrangement_two
#print axioms UHam.not_arrangement_one
#print axioms UHam.uAccB_iff
#print axioms UHam.hasHamCycle_of_uAccB
#print axioms UHam.encodeIS_mem_undirHamCycle
#print axioms UHam.mem_undirHamCycle_of_one
#print axioms UHam.notMem_undirHamCycle_of_zero
#print axioms UHam.notMem_undirHamCycle_of_two
#print axioms UHam.nil_notMem_undirHamCycle
#print axioms UHam.oneVertex_mem_undirHamCycle
#print axioms UHam.twoVertices_notMem_undirHamCycle
#print axioms UHam.triangle_mem_undirHamCycle
#print axioms UHam.path_notMem_undirHamCycle
#print axioms UHam.fourCycle_mem_undirHamCycle
#print axioms UHam.star_notMem_undirHamCycle
#print axioms UHam.twoTriangles_notMem_undirHamCycle
#print axioms UHam.k4MinusEdge_mem_undirHamCycle
#print axioms UHam.undirHamCycle_ne_zero
#print axioms UHam.undirHamCycle_ne_top
#print axioms UHam.split_zero
#print axioms UHam.up_mem_sE
#print axioms UHam.up_mem_sTri
#print axioms UHam.adj_split_iff
#print axioms UHam.up_adj_entry_mid
#print axioms UHam.up_adj_mid_exit
#print axioms UHam.up_adj_exit_entry
#print axioms UHam.up_chain_flat
#print axioms UHam.split_complete
#print axioms UHam.up_adj_mid
#print axioms UHam.up_adj_exit
#print axioms UHam.up_apply_inv
#print axioms UHam.up_inv_apply
#print axioms UHam.up_perm_of_hamList
#print axioms UHam.up_orbit_ind
#print axioms UHam.up_fwd_entry
#print axioms UHam.up_fwd_exit
#print axioms UHam.up_fwd_next
#print axioms UHam.up_fwd_all
#print axioms UHam.up_fwd_zero
#print axioms UHam.up_fwd_two
#print axioms UHam.up_perm_exists
#print axioms UHam.up_core
#print axioms UHam.split_sound
#print axioms UHam.split_pos
#print axioms UHam.split_iff
#print axioms UHam.uv_cl_dn
#print axioms UHam.uv_cl_cert
#print axioms UHam.uv_cl_nn
#print axioms UHam.uv_cl_run
#print axioms UHam.uCl_spec
#print axioms UHam.uv_fold_append
#print axioms UHam.uv_fold_flat
#print axioms UHam.uv_wr_filter
#print axioms UHam.uv_wr_units
#print axioms UHam.uv_wr_wd
#print axioms UHam.uv_or_swap
#print axioms UHam.uv_any_sym
#print axioms UHam.uv_wr_arcs
#print axioms UHam.uv_wr_ents
#print axioms UHam.uv_copy_run
#print axioms UHam.uv_copy
#print axioms UHam.uv_writer
#print axioms UHam.uVe_spec
#print axioms UHam.uv_out_one
#print axioms UHam.uv_out_three
#print axioms UHam.uV_spec
#print axioms UHam.uv_cl_computable
#print axioms UHam.uv_uVe_computable
#print axioms UHam.uV_computable
#print axioms UHam.uV_accepts_triangle
#print axioms UHam.uV_accepts_reversed
#print axioms UHam.uV_rejects_repeated
#print axioms UHam.uV_rejects_missing
#print axioms UHam.uV_rejects_nonEdge
#print axioms UHam.uV_rejects_closing
#print axioms UHam.uV_accepts_one
#print axioms UHam.uV_rejects_two
#print axioms UHam.uV_rejects_zero
#print axioms UHam.um_trI
#print axioms UHam.um_lpI
#print axioms UHam.um_enI
#print axioms UHam.um_tri
#print axioms UHam.um_tri0
#print axioms UHam.um_dd
#print axioms UHam.um_kk
#print axioms UHam.um_tr_succ
#print axioms UHam.um_sTri
#print axioms UHam.um_nn
#print axioms UHam.um_n0
#print axioms UHam.um_rep3
#print axioms UHam.um_edge
#print axioms UHam.um_encodeIS_cons
#print axioms UHam.um_run
#print axioms UHam.um_opG_nil
#print axioms UHam.um_opG_len
#print axioms UHam.um_opG_eu
#print axioms UHam.um_opG_ev
#print axioms UHam.uOpen_eq_nil
#print axioms UHam.uOpen_length_le
#print axioms UHam.uOpen_encodeIS
#print axioms UHam.uRed_spec
#print axioms UHam.uRed_encodeIS
#print axioms UHam.uRed_computable
#print axioms UHam.uRed_nil
#print axioms UHam.uRed_loop
#print axioms UHam.uRed_twoCycle
#print axioms UHam.uRed_open
#print axioms UHam.uV_iff
#print axioms UHam.uV_sound
#print axioms UHam.uV_complete
#print axioms UHam.uV_correct
#print axioms UHam.decodeIS_uRed
#print axioms UHam.decodeIS_uRed_zero
#print axioms UHam.split_noLoop
#print axioms UHam.uRed_mem
#print axioms UHam.decodeIS_pairs_append
#print axioms UHam.uc_decG_eu
#print axioms UHam.uc_decG_ev
#print axioms UHam.uc_decN
#print axioms UHam.decodeIS_cut_boundary
#print axioms UHam.decodeIS_cut_first
#print axioms UHam.decodeIS_cut_second
#print axioms UHam.decodeIS_cut_run
#print axioms UHam.cut_boundary_notMem_undirHamCycle
#print axioms UHam.cut_first_notMem_undirHamCycle
#print axioms UHam.cut_second_notMem_undirHamCycle
#print axioms UHam.uc_opG_pairs
#print axioms UHam.uc_opG_eu
#print axioms UHam.uc_opG_ev
#print axioms UHam.uOpen_cut_boundary
#print axioms UHam.uOpen_closed
#print axioms UHam.uOpen_cut_first
#print axioms UHam.uOpen_cut_second
#print axioms UHam.uRed_cut_boundary
#print axioms UHam.uRed_cut_first
#print axioms UHam.uRed_cut_second
#print axioms UHam.uRed_cut_run

end PvsNpCertificates
