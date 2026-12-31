module

public import PvsNpCertificates.Clique
public import PvsNpCertificates.Complement
public import Mathlib.Data.List.Cycle
import Mathlib.Tactic

/-!
NP-completeness of DIRECTED HAMILTONIAN CYCLE, for the classes of
`Statement.lean`:

    theorem inNP_dirHamCycle : InNP DirHamCycle
    theorem cnfSat_reducible_dirHamCycle : PolyTimeReducible CnfSat DirHamCycle
    theorem npHard_dirHamCycle : NPHard DirHamCycle
    theorem dirHamCycle_npComplete : NPComplete DirHamCycle
    theorem pEqNP_iff_inP_dirHamCycle : PEqNP ↔ InP DirHamCycle

All five are proved unconditionally in this file, on top of
`npHard_cnfSat` (`CnfSat.lean`). Every stage is complete: (i) the semantics,
the soundness of the code and sanity checks; (ii) membership in NP by a
verifier, with a machine-free acceptance predicate, its soundness for every
certificate, its completeness with certificates of length at most `|x| ^ 2`,
and the proof that the verifier is a polynomial-time machine computing that
predicate; (iii) the graph of a formula and the proof, without machines,
that it has a Hamiltonian cycle exactly when the formula is satisfiable;
(iv) the reduction as a polynomial-time function with its specification for
every bitstring. Nothing is conditional and nothing is left unproved. This
is classical material (Karp 1972; the reduction is the textbook one from
satisfiability, Sipser, "Introduction to the Theory of Computation",
Theorem 7.46, closed into a cycle and with subdivided vertices, see below).
Nothing here bears on whether P = NP.

Only the DIRECTED problem is treated in this file. The undirected
Hamiltonian cycle problem is treated in `UndirHamCycle.lean`, by a reduction
from the problem of this file. The Hamiltonian path problems and the
travelling salesman problem are not formalized.

## The language

Semantic objects (`namespace DHam`). As in `IndependentSet.lean` a graph is
a number `n` of vertices, named `0, …, n - 1`, and a list `E : List (ℕ × ℕ)`;
here a listed pair `(u, v)` is an ARC from `u` to `v`.

    def HasHamCycle (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
      ∃ s : Cycle ℕ, s.Nodup ∧ (∀ v, v ∈ s ↔ v < n) ∧
        s.Chain fun u v => (u, v) ∈ E

`Cycle ℕ` is Mathlib's type of lists up to rotation
(`Mathlib/Data/List/Cycle.lean`). So `HasHamCycle n E` says: some cyclic
arrangement contains every vertex below `n` exactly once and nothing else,
and every entry has a listed arc to the entry after it, the last one to the
first. The equivalent list form uses

    def HamList {α : Type} (r : α → α → Prop) (S : α → Prop) (l : List α) :
        Prop :=
      l.Nodup ∧ (∀ v, v ∈ l ↔ S v) ∧ Cycle.Chain r (l : Cycle α)

(`Cycle.Chain r ↑(a :: m)` is `List.IsChain r (a :: (m ++ [a]))`):
`DHam.hasHamCycle_iff_list : HasHamCycle n E ↔ ∃ l : List ℕ,
HamList (fun u v => (u, v) ∈ E) (fun v => v < n) l`. `DHam.hamList_iff_chain`
spells `HamList` out as a duplicate-free list of exactly the vertices with
arcs between consecutive entries and a closing arc from the last entry to
the first, and `DHam.hamList_iff_getElem` as arcs from the entry `i` to the
entry `(i + 1) % l.length`. For `n ≥ 2`, `DHam.hasHamCycle_iff_perm` is the
permutation form: a permutation `σ` of `Fin n` with `(v, σ v) ∈ E` for all
`v` in which every vertex is reached from every vertex by iterating `σ`.

The code format and the total decoder are those of Independent Set
(`ISet.encodeIS`, `ISet.decodeIS`): the codes of the listed pairs, `false`,
`true ^ n`, `false`, `true ^ k`, all numbers in unary, a pair `(u, v)` being
`true`, `true ^ u`, `false`, `true ^ v`, `false`. The third component `k` of
the code has no meaning here and is ignored.

    def DirHamCycle : Language Bool :=
      {w | DHam.HasHamCycle (ISet.decodeIS w).2.1 (ISet.decodeIS w).1}

Soundness with respect to the semantics: for every `E`, `n`, `k`,
`encodeIS E n k ∈ DirHamCycle ↔ HasHamCycle n E`
(`DHam.encodeIS_mem_dirHamCycle`).

Conventions a reader must know.

* `n = 0`: the empty arrangement is a Hamiltonian cycle
  (`DHam.hasHamCycle_zero`), so every string whose decoded number of
  vertices is `0` is a member (`DHam.mem_dirHamCycle_of_zero`).
* `n = 1`: the graph is a member exactly when the loop `(0, 0)` is listed
  (`DHam.hasHamCycle_one`). `n = 2`: exactly when both `(0, 1)` and `(1, 0)`
  are listed (`DHam.hasHamCycle_two`); a single pair is not a cycle.
* For `n ≥ 2` loops are irrelevant (`DHam.hasHamCycle_noLoop`).
* An arc with an endpoint `≥ n` is permitted in a code and cannot be used;
  repeated arcs and the order of the list do not matter
  (`DHam.hasHamCycle_congr`, `DHam.hasHamCycle_filter`). The orientation
  matters: `(u, v)` does not give `(v, u)`
  (`DHam.reversed_notMem_dirHamCycle`).
* In a member every vertex has a listed arc to a vertex and from a vertex
  (`DHam.hasHamCycle_out`).
* Membership of an ill-formed string is membership of the instance that the
  total decoder returns. A string that ends inside the list of pairs decodes
  to `n = 0` and is a member, in particular the empty string
  (`DHam.nil_mem_dirHamCycle`). A string that ends inside the run for `n`
  decodes to the pairs read and, as `n`, to the number of `true`s read so
  far. Whatever follows the `false` after the run for `n` is the ignored
  component `k` or is ignored by the decoder.
* All numbers are unary; the binary variant is not formalized.

Sanity checks: the directed triangle is a member
(`DHam.triangle_mem_dirHamCycle`); the triangle with one arc reversed, two
disjoint 2-cycles and a directed path are not
(`DHam.reversed_notMem_dirHamCycle`, `DHam.twoCycles_notMem_dirHamCycle`,
`DHam.path_notMem_dirHamCycle`); the language is neither empty nor full
(`DHam.dirHamCycle_ne_zero`, `DHam.dirHamCycle_ne_top`).

## Membership in NP

The certificate is the list of the vertices in the order of the cycle, each
written in unary and closed by `false` (`DHam.encCert`; the decoder
`DHam.certList` reads the lengths of the runs of `true` that are closed by
`false` and drops units after the last `false`). The first vertex is not
repeated at the end.

    theorem hV_iff (x c : List Bool) :
        hV (x, c) = true ↔ HamList (fun u v => (u, v) ∈ (decodeIS x).1)
          (fun v => v < (decodeIS x).2.1) (certList c)
    theorem hV_sound (x c : List Bool) (h : hV (x, c) = true) :
        x ∈ DirHamCycle
    theorem hV_complete (x : List Bool) (h : x ∈ DirHamCycle) :
        ∃ c : List Bool, c.length ≤ x.length * x.length ∧ hV (x, c) = true
    theorem hV_computable :
        Nonempty (TM2ComputableInPolyTime encodePair encodeBool hV)

`hV_iff` and `hV_sound` hold for every instance string and every
certificate, with no side hypothesis. No new Turing machine is written; the
verifier `DHam.hV` composes machines proved earlier:

1. The packer `DHam.vpδ` (a transducer on `encodePair (x, c)`): on the
   instance it is the reader `Clq.t0δ` of `Clique.lean`, which writes the
   word of the runs of the instance and `n + 1` marks; then every entry of
   the certificate becomes a run, and a last run marks the end.
2. Two rounds of `Clique.lean` (`Clq.roundF`): for every pair `(j, i)` of
   numbers `≤ n` there is a copy of the word in which every run carries the
   comparison of its length with `i` and with `j`.
3. The writer `DHam.vwδ` (a transducer) emits one bit per copy, `true` for
   an error. In the copy `(j, i)` it checks: if `i = n`, no entry is `≥ n`;
   otherwise exactly one entry equals `i`; and if two cyclically adjacent
   entries are `(i, j)` (the last and the first entry count as adjacent),
   then some listed arc is `(i, j)`.
4. A scan for an error bit (`anyComputableInPolyTime`) and a negation
   (`notComputableInPolyTime`).

The machine-free form of the test is `DHam.accB E n vs` (the conjunction
over all copies of the negation of `DHam.errAt E n vs i j`).
`DHam.hV_spec`: `hV (x, c) = accB E' n (certList c)` where `n` is the decoded
number of vertices and `E'` is the decoded list of pairs, except possibly
when `n = 0` (the reader closes an unfinished last pair, which then does
not matter). `DHam.accB_iff`: `accB E n vs = true ↔ HamList … vs`. The
kernel evaluates the verifier on examples: `DHam.hV_accepts_triangle`,
`DHam.hV_rejects_repeated`, `DHam.hV_rejects_missing`,
`DHam.hV_rejects_nonArc`, `DHam.hV_rejects_closing`.

## The graph of a formula

For a formula `f` with `K` clauses and a number `L` of rows (one row for
each variable index below `L`) the graph has `3 (K + 1) (L + 1)` vertices
(`DHam.hcN L f`) and the arc list `DHam.hcE L f`. It is described on an
abstract vertex type (`DHam.HV`, the existing vertices `DHam.GValid L K`,
the arcs `DHam.GArc L K P N`, where `P i q` / `N i q` say that the variable
`i` occurs positively / negatively in the clause number `q`; for a formula
these are `DHam.hcPos f` and `DHam.hcNeg f`, see `DHam.hasHam_hcE`):

* the hub path `h0 → h1 → h2`;
* for every clause `q < K` the clause path `ci q → cm q → co q`;
* for every row `i < L`: an entry `tin i`, an exit `tout i`, and the row
  proper, a path with arcs in both directions between neighbours,
  `sep i 0, va i 0, vb i 0, sep i 1, va i 1, vb i 1, …, sep i K`; the arcs
  `tin i → sep i 0`, `tin i → sep i K`, `sep i 0 → tout i`,
  `sep i K → tout i`;
* `h2 → tin 0`; `tout i → tin (i + 1)` for `i + 1 < L`; `tout (L - 1) → h0`
  (if `L = 0`: `h2 → h0`, so that the hub path is a triangle);
* if the literal `x_i` occurs in the clause `q`: `va i q → ci q` and
  `co q → vb i q`; if `¬x_i` occurs: `vb i q → ci q` and `co q → va i q`.

    theorem gad_iff (L K : ℕ) (P N : ℕ → ℕ → Prop) :
        (∃ l : List HV, HamList (GArc L K P N) (GValid L K) l) ↔
          ∃ d : ℕ → Bool, ∀ q < K, ∃ i < L,
            (d i = true ∧ P i q) ∨ (d i = false ∧ N i q)
    theorem hcE_correct (L : ℕ) (f : Cnf)
        (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L) :
        HasHamCycle (hcN L f) (hcE L f) ↔ Satisfiable f

`gad_iff` is proved in two parts. `DHam.gad_complete`: the row `i` is run
through from left to right if `d i` is true and from right to left
otherwise, and every clause path is visited by a detour from one chosen row
that satisfies the clause. `DHam.gad_sound`: from the successor and the
predecessor map of a Hamiltonian cycle (`DHam.hamList_succ`; no vertex is
its own second successor because there are at least three vertices) a local
argument shows that every row is run through in one direction and that a
clause path can only be entered from a row whose direction agrees with the
occurrence. `hcE_correct` holds for every clause width, with repeated
literals and with clauses containing a variable in both signs; an empty
clause gives a clause path that cannot be entered, hence a no-instance; a
row whose variable does not occur has no detour and is run through in
either direction; the hypothesis `hv` (all variables are below `L`) is
needed.

The numbering `DHam.gnum K` is a bijection from the existing vertices onto
the numbers below `3 (K + 1) (L + 1)` (`DHam.gnum_inj`, `DHam.gnum_lt`,
`DHam.gnum_surj`), in blocks of `3 (K + 1)` numbers: block `0` holds
`ci q, cm q, co q` at `3 q, 3 q + 1, 3 q + 2` and `h0, h1, h2` at
`3 K, 3 K + 1, 3 K + 2`; block `i + 1` holds `tin i` at offset `0`,
`sep i q, va i q, vb i q` at offsets `3 q + 1, 3 q + 2, 3 q + 3` and
`tout i` at offset `3 K + 2`. `DHam.mem_hcE`: the pairs of `hcE L f` are
exactly the images of the arcs. So `hcE L f` has no loop and no pair out of
range (`DHam.hcE_noLoop`, `DHam.hcE_lt`). It can list an arc twice: for a
formula without clauses `sep i 0` and `sep i K` are the same vertex, and
the arcs `tin i → sep i 0` and `sep i 0 → tout i` are listed twice in every
row. `DHam.hcE_example` shows the list for `x₀ ∨ ¬x₀`.

Differences from the textbook construction, chosen for the convenience of
the machine (every vertex number is then a sum of the two counters of the
counter machine and a constant): the junction between two consecutive rows
is the pair `tout i → tin (i + 1)` instead of one vertex; the closing arc
is replaced by the path `tout (L - 1) → h0 → h1 → h2 → tin 0` (the textbook
theorem is about Hamiltonian paths; the closing arc is what turns its graph
into an instance of the cycle problem); a clause vertex is replaced by the
path `ci q → cm q → co q`, entered at `ci q` and left at `co q`; the row has
no end vertices of its own (the textbook row has two more vertices, outside
its first and last separator): `tin i` leads directly to `sep i 0` and
`sep i K`, and these lead to `tout i`.

## The reduction

    theorem hcRed_spec (w : List Bool) :
        hcRed w = encodeIS (hcE w.length (decodeCnf w))
          (hcN w.length (decodeCnf w)) 0
    theorem hcRed_computable :
        Nonempty (TM2ComputableInPolyTime encodeBits encodeBits hcRed)
    theorem hcRed_mem (w : List Bool) : w ∈ CnfSat ↔ hcRed w ∈ DirHamCycle

`hcRed_spec` holds for EVERY bitstring `w`: the output is exactly the code
of the graph of the decoded formula with `L = |w|` rows (every variable of
`decodeCnf w` is below `|w|`, `CnfS.decode_var_lt`) and third component
`0`. There is no junk: the literals after the last end of a clause and an
index cut short by the end of the input, which `decodeCnf` drops, are read
and produce no output. So the graph has one row for each index below `|w|`,
most of them without detours, and one clause path for each clause of the
decoded formula; the empty string is mapped to the code of the directed
triangle (`DHam.hcRed_nil`).

No new Turing machine is written. `DHam.hcRed` is a composition of

1. the reader `DHam.hrδ` (a transducer following the tokeniser
   `CnfS.toks`): it writes `|w| + 1` marks and the word of the runs of the
   code: an empty first run, a run of length `v` tagged with the sign for
   every literal with the index `v`, an empty run for every end of a clause;
2. ONE round of `Clique.lean` (`Clq.roundF`): the word is repeated once per
   mark, and in the copy `y` every run carries the comparison of its length
   with `y`;
3. the writer `DHam.hwδ` (a transducer writing instructions for the counter
   machine): the copy `0` writes the clause paths; the copy `y ≥ 1` is the
   row of the variable `y - 1`: at the end of every clause it knows whether
   that variable has occurred in it positively and negatively and writes
   the arcs of the clause in this row; the arcs at the two ends of a row are
   written at the start of the next copy or at the end of the input;
4. the counter machine `CnfS.absF` of `CnfSat.lean`, which writes the unary
   numbers: in the copy `0` its first counter is three times the number of
   the clauses read; in a later copy its first counter is the start of the
   block of the row and its second counter three times the number of the
   clauses read in the copy.

## Hypotheses of helper theorems, and conventions chosen for the proof

Helper theorems with hypotheses: `DHam.hcE_correct` and `DHam.sat_iff_dir`
need all variables of the formula below the number `L` of rows;
`DHam.hamList_succ` needs a list of length at least three;
`DHam.hasHamCycle_noLoop` and `DHam.hasHamCycle_iff_perm` need `2 ≤ n`;
`DHam.encCert_length_le` needs the entries below `n`; `DHam.gad_sound`
takes the successor and predecessor maps with their properties as a
hypothesis; `DHam.gnum_inj`, `DHam.gnum_lt` are about existing vertices
(`GValid`). The headline theorems and `hV_iff`, `hV_sound`, `hV_spec`,
`hcRed_spec`, `hcRed_mem` have no side hypothesis.

Chosen for the convenience of the proof: the graph code of
`IndependentSet.lean` with its third component ignored; membership of the
graph without vertices; the certificate format (unary entries closed by
`false`, units after the last `false` dropped, the first vertex not
repeated); the subdivided junction and clause vertices and the block
numbering of the graph of a formula; one row for every index below the
length of the input instead of one row for every variable that occurs.

## What is not proved

In this file: the undirected Hamiltonian cycle problem (it is proved
NP-complete in `UndirHamCycle.lean`, where its definition is also compared
with Mathlib's `SimpleGraph.IsHamiltonian`). Anywhere in the repository:
Hamiltonian path (directed or undirected); the travelling salesman problem;
and, for the two Hamiltonian cycle problems, a strict format in which only
canonical codes are members (the outputs of the reduction are canonical
codes of loop-free graphs with all arcs in range, but no strict language is
defined here), binary vertex numbers and any restriction to special graph
classes. No comparison with a Mathlib notion of Hamiltonian digraph is made
(Mathlib's `SimpleGraph.IsHamiltonian` is about undirected simple graphs).

Design alternatives that were rejected: the pair table (variable, clause)
of two rounds with clause numbers written by a preliminary pass of the
counter machine (one round suffices when a row is written clause by
clause); junction and clause vertices numbered by the round index (the
row vertices would then need a counter that starts at an offset depending
on the input); a certificate with the first vertex repeated at the end (the
writer remembers whether the first entry is `j`); a certificate that marks
the arcs of the cycle in the instance (connectedness would still need the
order).
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. Hamiltonian cycles, the language, the graph of a formula, the machines -/

section

open Turing Computability

namespace DHam

/-! ### Semantics -/

/-- `l` is a Hamiltonian cycle, in list form, of the directed graph with
vertex set `S` and arc relation `r`: the list has no repetition, its entries
are exactly the vertices, every entry has an arc to the next one and the
last entry has an arc to the first (`Cycle.Chain r ↑(a :: m)` unfolds to
`List.IsChain r (a :: m ++ [a])`; it holds for the empty list). -/
def HamList {α : Type} (r : α → α → Prop) (S : α → Prop) (l : List α) : Prop :=
  l.Nodup ∧ (∀ v, v ∈ l ↔ S v) ∧ Cycle.Chain r (l : Cycle α)

/-- The directed graph with vertices `0, …, n - 1` and arc list `E` (a pair
`(u, v)` is an arc from `u` to `v`) has a Hamiltonian cycle: a cyclic
arrangement of all the vertices, each exactly once, in which every vertex is
followed by one it has an arc to. -/
def HasHamCycle (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∃ s : Cycle ℕ, s.Nodup ∧ (∀ v, v ∈ s ↔ v < n) ∧ s.Chain fun u v => (u, v) ∈ E

end DHam

/-- DIRECTED HAMILTONIAN CYCLE: the bitstrings whose decoded instance
`(E, n, k)` (the code format and the total decoder of `IndependentSet`; the
pairs of `E` are arcs, the number `k` is ignored) has a Hamiltonian cycle. -/
def DirHamCycle : Language Bool :=
  {w | DHam.HasHamCycle (ISet.decodeIS w).2.1 (ISet.decodeIS w).1}

namespace DHam

open CnfS ISet Clq

/-! ### The graph of a formula: abstract vertices -/

/-- The vertices of the graph of a formula with `K` clauses and `L` rows
(one row for each variable below `L`): the hub path `h0 → h1 → h2`; for the
clause `q` the path `ci q → cm q → co q`; for the row `i` the entry `tin i`,
the separators `sep i q` (`q ≤ K`), the two vertices `va i q`, `vb i q` of
the clause `q` (`q < K`), and the exit `tout i`. -/
inductive HV
  | h0
  | h1
  | h2
  | ci (q : ℕ)
  | cm (q : ℕ)
  | co (q : ℕ)
  | tin (i : ℕ)
  | sep (i q : ℕ)
  | va (i q : ℕ)
  | vb (i q : ℕ)
  | tout (i : ℕ)
  deriving DecidableEq

/-- The vertices that exist for `L` rows and `K` clauses. -/
def GValid (L K : ℕ) : HV → Prop
  | .h0 => True
  | .h1 => True
  | .h2 => True
  | .ci q => q < K
  | .cm q => q < K
  | .co q => q < K
  | .tin i => i < L
  | .sep i q => i < L ∧ q ≤ K
  | .va i q => i < L ∧ q < K
  | .vb i q => i < L ∧ q < K
  | .tout i => i < L

/-- The arcs. `P i q`: the variable `i` occurs positively in the clause `q`;
`N i q`: it occurs negatively. The row `i` is the two-way path
`sep i 0, va i 0, vb i 0, sep i 1, …, sep i K`; it is entered from `tin i`
at either end and left to `tout i` at either end; the exits lead to the next
entry and the last exit to the hub path, which leads to the first entry
(without rows the hub path is closed to a triangle). A positive occurrence
gives the detour `va i q → ci q`, `co q → vb i q`, a negative one the detour
`vb i q → ci q`, `co q → va i q`. -/
inductive GArc (L K : ℕ) (P N : ℕ → ℕ → Prop) : HV → HV → Prop
  | h01 : GArc L K P N .h0 .h1
  | h12 : GArc L K P N .h1 .h2
  | h2t (h : 0 < L) : GArc L K P N .h2 (.tin 0)
  | h20 (h : L = 0) : GArc L K P N .h2 .h0
  | cim (q : ℕ) (hq : q < K) : GArc L K P N (.ci q) (.cm q)
  | cmo (q : ℕ) (hq : q < K) : GArc L K P N (.cm q) (.co q)
  | tl (i : ℕ) (hi : i < L) : GArc L K P N (.tin i) (.sep i 0)
  | tr (i : ℕ) (hi : i < L) : GArc L K P N (.tin i) (.sep i K)
  | lt (i : ℕ) (hi : i < L) : GArc L K P N (.sep i 0) (.tout i)
  | rt (i : ℕ) (hi : i < L) : GArc L K P N (.sep i K) (.tout i)
  | tt (i : ℕ) (hi : i + 1 < L) : GArc L K P N (.tout i) (.tin (i + 1))
  | th (i : ℕ) (hi : i + 1 = L) : GArc L K P N (.tout i) .h0
  | sa (i q : ℕ) (hi : i < L) (hq : q < K) : GArc L K P N (.sep i q) (.va i q)
  | as (i q : ℕ) (hi : i < L) (hq : q < K) : GArc L K P N (.va i q) (.sep i q)
  | ab (i q : ℕ) (hi : i < L) (hq : q < K) : GArc L K P N (.va i q) (.vb i q)
  | ba (i q : ℕ) (hi : i < L) (hq : q < K) : GArc L K P N (.vb i q) (.va i q)
  | bs (i q : ℕ) (hi : i < L) (hq : q < K) : GArc L K P N (.vb i q) (.sep i (q + 1))
  | sb (i q : ℕ) (hi : i < L) (hq : q < K) : GArc L K P N (.sep i (q + 1)) (.vb i q)
  | pin (i q : ℕ) (hi : i < L) (hq : q < K) (h : P i q) : GArc L K P N (.va i q) (.ci q)
  | pout (i q : ℕ) (hi : i < L) (hq : q < K) (h : P i q) : GArc L K P N (.co q) (.vb i q)
  | nin (i q : ℕ) (hi : i < L) (hq : q < K) (h : N i q) : GArc L K P N (.vb i q) (.ci q)
  | nout (i q : ℕ) (hi : i < L) (hq : q < K) (h : N i q) : GArc L K P N (.co q) (.va i q)

/-- The number of a vertex. Block `0` (the numbers below `3 (K + 1)`) holds
the clause paths and the hub path; block `i + 1` holds the row `i`. -/
def gnum (K : ℕ) : HV → ℕ
  | .h0 => 3 * K
  | .h1 => 3 * K + 1
  | .h2 => 3 * K + 2
  | .ci q => 3 * q
  | .cm q => 3 * q + 1
  | .co q => 3 * q + 2
  | .tin i => 3 * (K + 1) * (i + 1)
  | .sep i q => 3 * (K + 1) * (i + 1) + 3 * q + 1
  | .va i q => 3 * (K + 1) * (i + 1) + 3 * q + 2
  | .vb i q => 3 * (K + 1) * (i + 1) + 3 * q + 3
  | .tout i => 3 * (K + 1) * (i + 1) + 3 * K + 2

/-! ### The graph of a formula: the arc list -/

/-- The variable `i` occurs positively in the clause number `q` of `f`. -/
def hcPos (f : Cnf) (i q : ℕ) : Prop := ∃ c, f[q]? = some c ∧ (true, i) ∈ c

/-- The variable `i` occurs negatively in the clause number `q` of `f`. -/
def hcNeg (f : Cnf) (i q : ℕ) : Prop := ∃ c, f[q]? = some c ∧ (false, i) ∈ c

/-- Whether the literal `(s, i)` occurs in the clause `c`. -/
def hcOcc (s : Bool) (i : ℕ) (c : Clause) : Bool := c.any fun l => decide (l.2 = i) && (l.1 == s)

/-- The arcs of the clause paths. -/
def hcCl (K : ℕ) : List (ℕ × ℕ) :=
  (List.range K).flatMap fun q => [(3 * q, 3 * q + 1), (3 * q + 1, 3 * q + 2)]

/-- The arcs of the hub path; its last arc leads to the first row, or back
to the start of the hub path if there is no row. -/
def hcHub (L K : ℕ) : List (ℕ × ℕ) :=
  [(3 * K, 3 * K + 1), (3 * K + 1, 3 * K + 2), (3 * K + 2, if L = 0 then 3 * K else 3 * K + 3)]

/-- The arcs of the clause `q` in the row whose block starts at `B`: the
two-way path through the separator, the two clause vertices and the next
separator, and the detours. -/
def hcSlot (B q : ℕ) (pos neg : Bool) : List (ℕ × ℕ) :=
  [(B + 3 * q + 1, B + 3 * q + 2), (B + 3 * q + 2, B + 3 * q + 1),
    (B + 3 * q + 2, B + 3 * q + 3), (B + 3 * q + 3, B + 3 * q + 2),
    (B + 3 * q + 3, B + 3 * q + 4), (B + 3 * q + 4, B + 3 * q + 3)] ++
  ((if pos then [(B + 3 * q + 2, 3 * q), (3 * q + 2, B + 3 * q + 3)] else []) ++
    (if neg then [(B + 3 * q + 3, 3 * q), (3 * q + 2, B + 3 * q + 2)] else []))

/-- The arcs of the clauses `q, q + 1, …` in the row `i` with block start `B`. -/
def hcSlots (B i : ℕ) : ℕ → Cnf → List (ℕ × ℕ)
  | _, [] => []
  | q, c :: f => hcSlot B q (hcOcc true i c) (hcOcc false i c) ++ hcSlots B i (q + 1) f

/-- The arcs of the row `i`. -/
def hcRow (L : ℕ) (f : Cnf) (i : ℕ) : List (ℕ × ℕ) :=
  (3 * (f.length + 1) * (i + 1), 3 * (f.length + 1) * (i + 1) + 1) ::
    (hcSlots (3 * (f.length + 1) * (i + 1)) i 0 f ++
      [(3 * (f.length + 1) * (i + 1), 3 * (f.length + 1) * (i + 1) + 3 * f.length + 1),
        (3 * (f.length + 1) * (i + 1) + 1, 3 * (f.length + 1) * (i + 1) + 3 * f.length + 2),
        (3 * (f.length + 1) * (i + 1) + 3 * f.length + 1,
          3 * (f.length + 1) * (i + 1) + 3 * f.length + 2),
        (3 * (f.length + 1) * (i + 1) + 3 * f.length + 2,
          if i + 1 = L then 3 * f.length
          else 3 * (f.length + 1) * (i + 1) + 3 * f.length + 3)])

/-- The arc list of the graph of the formula `f` with `L` rows. -/
def hcE (L : ℕ) (f : Cnf) : List (ℕ × ℕ) :=
  hcCl f.length ++ (hcHub L f.length ++ (List.range L).flatMap (hcRow L f))

/-- The number of vertices of the graph of the formula `f` with `L` rows. -/
def hcN (L : ℕ) (f : Cnf) : ℕ := 3 * (f.length + 1) * (L + 1)

/-! ### The reduction: reader, one round, writer, counter machine -/

/-- The tags of the runs of a formula code: the initial empty run, the end
of the index of a literal with its sign, the end of a clause. -/
inductive HG
  | z
  | l (s : Bool)
  | c
  deriving DecidableEq

instance hg_fintype : Fintype HG :=
  ⟨{.z, .l false, .l true, .c}, fun x => by
    cases x with
    | l s => cases s <;> simp
    | _ => simp⟩

def hgIdx : HG → ℕ
  | .z => 0
  | .l false => 1
  | .l true => 2
  | .c => 3

def hgDec : ℕ → Option HG
  | 0 => some .z
  | 1 => some (.l false)
  | 2 => some (.l true)
  | 3 => some .c
  | _ => none

theorem hgIdx_lt (g : HG) : hgIdx g < 4 := by
  cases g with
  | l s => cases s <;> decide
  | _ => decide

theorem hgDec_idx (g : HG) : hgDec (hgIdx g) = some g := by
  cases g with
  | l s => cases s <;> rfl
  | _ => rfl

instance hg_tagCode : TagCode HG := ⟨hgIdx, hgDec, 4, hgIdx_lt, hgDec_idx⟩

/-- The states of the reader of a formula code: start, and the three states
of the tokeniser `CnfS.toks`. -/
inductive HRQ
  | s0
  | tok
  | sign
  | run (s : Bool)
  deriving DecidableEq

instance hrq_fintype : Fintype HRQ :=
  ⟨{.s0, .tok, .sign, .run false, .run true}, fun x => by
    cases x with
    | run s => cases s <;> simp
    | _ => simp⟩

/-- The reader of a formula code. It writes one mark for every bit, the
initial empty run, a unit for every mark of an index, the end of a literal
with its sign, and an empty run for the end of a clause. -/
def hrδ : HRQ → Bool → HRQ × List (Option (Lt HG))
  | .s0, false => (.tok, [some (.e .z), none, some (.e .c)])
  | .s0, true => (.sign, [some (.e .z), none])
  | .tok, false => (.tok, [none, some (.e .c)])
  | .tok, true => (.sign, [none])
  | .sign, s => (.run s, [none])
  | .run s, true => (.run s, [none, some .u])
  | .run s, false => (.tok, [none, some (.e (.l s))])

/-- The end-of-input output of the reader: one more mark; an index cut short
is closed. -/
def hrFin : HRQ → List (Option (Lt HG))
  | .s0 => [some (.e .z), none]
  | .tok => [none]
  | .sign => [none]
  | .run s => [some (.e (.l s)), none]

def hTk : HG → Bool
  | .z => true
  | _ => false

def hSel : HG → Bool := fun _ => false

/-- Instructions writing the number `c + t + g` (the two counters of the
counter machine plus a constant). -/
def numI (g : ℕ) : List AbsI := [AbsI.emitC, AbsI.emitT] ++ List.replicate g (AbsI.lit true)

/-- Instructions writing the number `t + g`. -/
def numT (g : ℕ) : List AbsI := AbsI.emitT :: List.replicate g (AbsI.lit true)

/-- Instructions writing the number `c + g`. -/
def numC (g : ℕ) : List AbsI := AbsI.emitC :: List.replicate g (AbsI.lit true)

/-- Instructions writing the code of an arc whose endpoints are written by
`u` and `v`. -/
def arcI (u v : List AbsI) : List AbsI :=
  AbsI.lit true :: (u ++ AbsI.lit false :: (v ++ [AbsI.lit false]))

/-- In the first copy: the path of a clause, then three new numbers. -/
def hwCl : List AbsI :=
  arcI (numI 0) (numI 1) ++ (arcI (numI 1) (numI 2) ++ [.tick, .tick, .tick])

/-- At the start of the second copy: the hub path and its arc to the first
row, then three new numbers. -/
def hwHub : List AbsI :=
  arcI (numI 0) (numI 1) ++ (arcI (numI 1) (numI 2) ++ (arcI (numI 2) (numI 3) ++
    [.tick, .tick, .tick]))

/-- At the start of a row: the arc from the entry to the first separator. -/
def hwStart : List AbsI := arcI (numI 0) (numI 1)

/-- At the end of a clause in a row: the arcs of the clause in this row,
then three new numbers on the second counter. -/
def hwSlot (pos neg : Bool) : List AbsI :=
  arcI (numI 1) (numI 2) ++ (arcI (numI 2) (numI 1) ++ (arcI (numI 2) (numI 3) ++
    (arcI (numI 3) (numI 2) ++ (arcI (numI 3) (numI 4) ++ (arcI (numI 4) (numI 3) ++
    ((if pos then arcI (numI 2) (numT 0) ++ arcI (numT 2) (numI 3) else []) ++
    ((if neg then arcI (numI 3) (numT 0) ++ arcI (numT 2) (numI 2) else []) ++
    [.tick, .down, .tick, .down, .tick, .down])))))))

/-- At the end of a row: the arcs from the entry to the last separator and
from the two ends of the row to the exit. -/
def hwEnd : List AbsI :=
  arcI (numC 0) (numI 1) ++ (arcI (numC 1) (numI 2) ++ arcI (numI 1) (numI 2))

/-- After a row that is not the last one: the arc from the exit to the next
entry; then the second counter is moved back and three new numbers follow. -/
def hwNext : List AbsI := arcI (numI 2) (numI 3) ++ [.up, .tick, .tick, .tick]

/-- The end of the code: `false`, the number of vertices, `false`, and an
empty third component. -/
def hwTrail : List AbsI := AbsI.lit false :: (numI 3 ++ [AbsI.lit false])

/-- The phases of the writer: before the first run, in the first copy, in a
later copy (a row). -/
inductive WP
  | ini
  | dum
  | row
  deriving DecidableEq

instance wp_fintype : Fintype WP :=
  ⟨{.ini, .dum, .row}, fun x => by cases x <;> simp⟩

/-- The writer. It reads the word of the runs after one round; the first
copy writes the clause paths, and the copy `y ≥ 1` is the row of the variable
`y - 1`. The two bits of the state record whether the variable of the row
has occurred positively and negatively in the current clause. -/
def hwδ : WP × Bool × Bool → Option (Lt (Option (HG × Fin 4))) →
    (WP × Bool × Bool) × List AbsI
  | _, some (.e (some (.z, r))) =>
    if r.val = 1 then ((.dum, false, false), [])
    else if r.val = 2 then ((.row, false, false), hwHub ++ hwStart)
    else ((.row, false, false), hwEnd ++ (hwNext ++ hwStart))
  | (ph, p, n), some (.e (some (.l s, r))) =>
    if r.val = 2 then ((ph, p || s, n || !s), []) else ((ph, p, n), [])
  | (.dum, _, _), some (.e (some (.c, _))) => ((.dum, false, false), hwCl)
  | (.row, p, n), some (.e (some (.c, _))) => ((.row, false, false), hwSlot p n)
  | s, _ => (s, [])

/-- The end-of-input output of the writer: after the last row its end, the
arc from its exit to the hub path and the end of the code; if there is no
row, the hub path closed to a cycle and the end of the code. -/
def hwFin : WP × Bool × Bool → List AbsI
  | (.ini, _, _) => []
  | (.dum, _, _) =>
    arcI (numI 0) (numI 1) ++ (arcI (numI 1) (numI 2) ++ (arcI (numI 2) (numI 0) ++ hwTrail))
  | (.row, _, _) => hwEnd ++ (arcI (numI 2) (numT 0) ++ hwTrail)

/-- The reduction from formula codes to graph codes. -/
def hcRed (w : List Bool) : List Bool :=
  absF (Universal.trRun hwδ hwFin (.ini, false, false)
    (roundF hTk hSel (Universal.trRun hrδ hrFin .s0 w))) 0 0

/-! ### The verifier: packer, two rounds, writer, scan -/

/-- The tags of the runs of a pair (instance, certificate): the tags of the
runs of the instance, an entry of the certificate, the end. -/
inductive VT
  | g (t : T0)
  | en
  | fi
  deriving DecidableEq

instance vt_fintype : Fintype VT :=
  ⟨{.g .rz, .g .ra, .g .rb, .g .re, .g .rf, .g .rn, .g .rg, .g .rk, .en, .fi}, fun x => by
    cases x with
    | g t => cases t <;> simp
    | _ => simp⟩

def vtIdx : VT → ℕ
  | .g t => t0Idx t
  | .en => 8
  | .fi => 9

def vtDec : ℕ → Option VT
  | 0 => some (.g .rz)
  | 1 => some (.g .ra)
  | 2 => some (.g .rb)
  | 3 => some (.g .re)
  | 4 => some (.g .rf)
  | 5 => some (.g .rn)
  | 6 => some (.g .rg)
  | 7 => some (.g .rk)
  | 8 => some .en
  | 9 => some .fi
  | _ => none

theorem vtIdx_lt (g : VT) : vtIdx g < 10 := by
  cases g with
  | g t => cases t <;> decide
  | _ => decide

theorem vtDec_idx (g : VT) : vtDec (vtIdx g) = some g := by
  cases g with
  | g t => cases t <;> rfl
  | _ => rfl

instance vt_tagCode : TagCode VT := ⟨vtIdx, vtDec, 10, vtIdx_lt, vtDec_idx⟩

/-- A letter of the reader of `Clique.lean` as a letter of the packer. -/
def vLift : Option (Lt T0) → Option (Lt VT)
  | none => none
  | some .u => some .u
  | some (.e t) => some (.e (.g t))

/-- The letter of a certificate bit: a unit, or the end of an entry. -/
def vCert (b : Bool) : Option (Lt VT) := if b then some .u else some (.e .en)

/-- The packer. On the instance it is the reader `Clq.t0δ`; at the first
certificate bit the word of the instance is closed as `Clq.t0Fin` does; the
certificate is a list of unary entries, each closed by `false`. -/
def vpδ : Q0 × Bool → Bool ⊕ Bool → (Q0 × Bool) × List (Option (Lt VT))
  | (q, false), .inl b => (((t0δ q b).1, false), (t0δ q b).2.map vLift)
  | (q, false), .inr b => ((q, true), (t0Fin q).map vLift ++ [vCert b])
  | (q, true), .inr b => ((q, true), [vCert b])
  | (q, true), .inl _ => ((q, true), [])

/-- The end-of-input output of the packer: the run of the end; units after
the last closed entry belong to it. -/
def vpFin : Q0 × Bool → List (Option (Lt VT))
  | (q, false) => (t0Fin q).map vLift ++ [some (.e .fi)]
  | (_, true) => [some (.e .fi)]

def vTk0 : VT → Bool
  | .g .rz => true
  | _ => false

def vSel0 : VT → Bool := fun _ => false

def vTk1 : Option (VT × Fin 4) → Bool
  | some (.g .rz, r) => decide (r.val = 1)
  | _ => false

def vSel1 : Option (VT × Fin 4) → Bool := fun _ => false

/-- The state of the writer of the verifier in the copy `(j, i)`: the tail
of the current arc is `i`; some arc is `(i, j)`; `i` is the number of
vertices; an entry is greater than `i`; an entry has been read; the first
entry is `j`; the last entry read is `i`; two adjacent entries are `(i, j)`;
the number of entries equal to `i`, up to two. -/
structure VS where
  pa : Bool
  arc : Bool
  isN : Bool
  gt : Bool
  seen : Bool
  fj : Bool
  pi : Bool
  adj : Bool
  cnt : Fin 3
  deriving DecidableEq

def vsEquiv : VS ≃ Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Fin 3 where
  toFun s := (s.pa, s.arc, s.isN, s.gt, s.seen, s.fj, s.pi, s.adj, s.cnt)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := rfl

instance vs_fintype : Fintype VS := Fintype.ofEquiv _ vsEquiv.symm

def vsInit : VS := ⟨false, false, false, false, false, false, false, false, 0⟩

/-- Counting up to two. -/
def vCnt (c : Fin 3) (b : Bool) : Fin 3 := if b then (if c.val = 0 then 1 else 2) else c

/-- The verdict of a copy: `true` is an error. In the copy `i = n` no entry
may be `≥ n`; in every other copy exactly one entry is `i`; and if two
cyclically adjacent entries are `(i, j)`, some arc is `(i, j)`. -/
def vErr (s : VS) : Bool :=
  (if s.isN then decide (s.cnt.val ≠ 0) || s.gt else decide (s.cnt.val ≠ 1)) ||
    ((s.adj || (s.seen && (s.pi && s.fj))) && !s.arc)

/-- The writer of the verifier: one bit for every copy. -/
def vwδ : VS → Option (Lt (Option (Option (VT × Fin 4) × Fin 4))) → VS × List Bool
  | _, some (.e (some (some (.g .rz, _), _))) => (vsInit, [])
  | s, some (.e (some (some (.g .ra, ri), _))) => ({ s with pa := decide (ri.val = 1) }, [])
  | s, some (.e (some (some (.g .rb, _), rj))) =>
    ({ s with pa := false, arc := s.arc || (s.pa && decide (rj.val = 1)) }, [])
  | s, some (.e (some (some (.g .rn, ri), _))) => ({ s with isN := decide (ri.val = 1) }, [])
  | s, some (.e (some (some (.en, ri), rj))) =>
    ({ s with
        cnt := vCnt s.cnt (decide (ri.val = 1))
        gt := s.gt || decide (ri.val = 0)
        seen := true
        fj := if s.seen then s.fj else decide (rj.val = 1)
        adj := s.adj || (s.seen && (s.pi && decide (rj.val = 1)))
        pi := decide (ri.val = 1) }, [])
  | s, some (.e (some (some (.fi, _), _))) => (s, [vErr s])
  | s, _ => (s, [])

/-- The error test of the verifier, as computed: `true` when some copy
reports an error. -/
def hVe (p : List Bool × List Bool) : Bool :=
  (Universal.trRun vwδ (fun _ => []) vsInit
    (roundF vTk1 vSel1 (roundF vTk0 vSel0
      (Universal.trRun vpδ vpFin (.s0, false) (encodePair p))))).any id

/-- The verifier. -/
def hV (p : List Bool × List Bool) : Bool := !hVe p

/-! ### The certificate and the machine-free acceptance predicate -/

/-- The entries of a certificate: the lengths of the runs of `true` that are
closed by `false`. Units after the last `false` are dropped. -/
def certAux : ℕ → List Bool → List ℕ
  | _, [] => []
  | k, true :: c => certAux (k + 1) c
  | k, false :: c => k :: certAux 0 c

def certList (c : List Bool) : List ℕ := certAux 0 c

/-- The certificate of a list of vertices. -/
def encCert (l : List ℕ) : List Bool := l.flatMap fun v => List.replicate v true ++ [false]

/-- The pairs of cyclically adjacent entries of a list. -/
def cycPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => (a :: l).zip (l ++ [a])

/-- The error of the copy `(j, i)`, without machines. -/
def errAt (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) (i j : ℕ) : Bool :=
  (if i = n then decide (vs.count i ≠ 0) || vs.any (fun v => decide (i < v))
    else decide (vs.count i ≠ 1)) ||
    (decide ((i, j) ∈ cycPairs vs) && !decide ((i, j) ∈ E))

/-- The acceptance predicate of the verifier, without machines. -/
def accB (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) : Bool :=
  (List.range (n + 1)).all fun j => (List.range (n + 1)).all fun i => !errAt E n vs i j

end DHam

end

/-! ## Part 2. Semantics: list forms, successor maps, transport, conventions and sanity checks -/

section

open Turing Computability

namespace DHam

open CnfS ISet Clq

/-! ### The semantic toolkit for DIRECTED HAMILTONIAN CYCLE

Pure facts about lists and cycles: the list forms of the semantics, the
successor and predecessor maps of a Hamiltonian cycle, transport along a
bijection, the soundness of the code together with a few examples, and the
permutation form of the semantics. -/

/-! #### The cyclic chain condition for a list -/

/-- A list is cyclically chained iff it is a chain and its last entry is
related to its first one. -/
theorem hs_chain_iff {α : Type} (r : α → α → Prop) (l : List α) :
    Cycle.Chain r (l : Cycle α) ↔
      List.IsChain r l ∧ ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, r a b := by
  cases l with
  | nil => simp
  | cons a m =>
    rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_append]
    simp

/-- The cyclic chain condition in index form: every entry is related to the
entry at the next position modulo the length. -/
theorem hs_chain_iff_getElem {α : Type} (r : α → α → Prop) (l : List α) :
    Cycle.Chain r (l : Cycle α) ↔
      ∀ i, i < l.length → ∀ a b, l[i]? = some a → l[(i + 1) % l.length]? = some b → r a b := by
  rw [hs_chain_iff, List.isChain_iff_getElem]
  constructor
  · rintro ⟨h1, h2⟩ i hi a b ha hb
    by_cases hlt : i + 1 < l.length
    · rw [Nat.mod_eq_of_lt hlt] at hb
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 ha
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hb
      exact h1 i hlt
    · have hi1 : i + 1 = l.length := by omega
      rw [hi1, Nat.mod_self] at hb
      refine h2 a ?_ b ?_
      · have hi2 : l.length - 1 = i := by omega
        rw [Option.mem_def, List.getLast?_eq_getElem?, hi2]
        exact ha
      · rw [Option.mem_def, List.head?_eq_getElem?]
        exact hb
  · intro h
    refine ⟨fun i hi => h i (by omega) _ _ (List.getElem?_eq_getElem (by omega)) ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt hi]
      exact List.getElem?_eq_getElem hi
    · intro a ha b hb
      rw [Option.mem_def, List.getLast?_eq_getElem?] at ha
      rw [Option.mem_def, List.head?_eq_getElem?] at hb
      obtain ⟨hpos, -⟩ := List.getElem?_eq_some_iff.1 hb
      refine h (l.length - 1) (by omega) a b ha ?_
      have hl : l.length - 1 + 1 = l.length := by omega
      rw [hl, Nat.mod_self]
      exact hb

/-- The index form with total indexing. -/
theorem hs_chain_getElem {α : Type} {r : α → α → Prop} {l : List α}
    (h : Cycle.Chain r (l : Cycle α)) (i : ℕ) (hi : i < l.length) :
    r l[i] (l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) :=
  (hs_chain_iff_getElem r l).1 h i hi _ _ (List.getElem?_eq_getElem hi)
    (List.getElem?_eq_getElem _)

/-- Monotonicity of the cyclic chain condition, for a relation that is only
known between members of the list. -/
theorem hs_chain_imp_mem {α : Type} {r r' : α → α → Prop} {l : List α}
    (H : ∀ a b, a ∈ l → b ∈ l → r a b → r' a b) (h : Cycle.Chain r (l : Cycle α)) :
    Cycle.Chain r' (l : Cycle α) := by
  rw [hs_chain_iff_getElem] at h ⊢
  intro i hi a b ha hb
  exact H a b (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) (h i hi a b ha hb)

/-! #### The two usual list forms -/

/-- chain form -/
theorem hamList_iff_chain {α : Type} (r : α → α → Prop) (S : α → Prop) (l : List α) :
    HamList r S l ↔ l.Nodup ∧ (∀ v, v ∈ l ↔ S v) ∧ List.IsChain r l ∧
      ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, r a b := by
  unfold HamList
  rw [hs_chain_iff]

/-- index form -/
theorem hamList_iff_getElem {α : Type} (r : α → α → Prop) (S : α → Prop) (l : List α) :
    HamList r S l ↔ l.Nodup ∧ (∀ v, v ∈ l ↔ S v) ∧
      ∀ i, i < l.length → ∀ a b, l[i]? = some a → l[(i + 1) % l.length]? = some b → r a b := by
  unfold HamList
  rw [hs_chain_iff_getElem]

/-! #### The list form of the semantics -/

/-- list form of the semantics -/
theorem hasHamCycle_iff_list (n : ℕ) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ ∃ l : List ℕ, HamList (fun u v => (u, v) ∈ E) (fun v => v < n) l := by
  constructor
  · rintro ⟨s, hnd, hmem, hch⟩
    obtain ⟨l, rfl⟩ := Quot.exists_rep s
    exact ⟨l, Cycle.nodup_coe_iff.1 hnd, fun v => Cycle.mem_coe_iff.symm.trans (hmem v), hch⟩
  · rintro ⟨l, hnd, hmem, hch⟩
    exact ⟨(l : Cycle ℕ), Cycle.nodup_coe_iff.2 hnd,
      fun v => Cycle.mem_coe_iff.trans (hmem v), hch⟩

/-! #### Successor and predecessor -/

/-- every entry has an arc to its successor -/
theorem hs_next_arc {α : Type} [DecidableEq α] {r : α → α → Prop} {l : List α}
    (hnd : l.Nodup) (h : Cycle.Chain r (l : Cycle α)) (v : α) (hv : v ∈ l) :
    r v (l.next v hv) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [List.next_getElem l hnd i hi]
  exact hs_chain_getElem h i hi

/-- every entry has an arc from its predecessor -/
theorem hs_prev_arc {α : Type} [DecidableEq α] {r : α → α → Prop} {l : List α}
    (hnd : l.Nodup) (h : Cycle.Chain r (l : Cycle α)) (v : α) (hv : v ∈ l) :
    r (l.prev v hv) v := by
  have h1 := hs_next_arc hnd h (l.prev v hv) (List.prev_mem l v hv)
  rwa [List.next_prev l hnd v hv] at h1

/-- two steps forward on a cycle of length at least three do not return -/
theorem hs_mod_succ_succ_ne {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) :
    ((i + 1) % n + 1) % n ≠ i := by
  rcases Nat.lt_or_ge (i + 2) n with h | h
  · rw [Nat.mod_eq_of_lt (by omega : i + 1 < n), Nat.mod_eq_of_lt h]
    omega
  · rcases Nat.lt_or_ge (i + 1) n with h1 | h1
    · have h2 : i + 1 + 1 = n := by omega
      rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self]
      omega
    · have h2 : i + 1 = n := by omega
      rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 0 + 1 < n)]
      omega

/-- the successor of the successor is a different entry -/
theorem hs_next_next_ne {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (h3 : 3 ≤ l.length) (v : α) (hv : v ∈ l) :
    l.next (l.next v hv) (List.next_mem l v hv) ≠ v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hj : (i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have key : ∀ w (hw : w ∈ l), w = l[(i + 1) % l.length] → l.next w hw ≠ l[i] := by
    rintro w hw rfl
    rw [List.next_getElem l hnd _ hj, Ne, hnd.getElem_inj_iff]
    exact hs_mod_succ_succ_ne h3 hi
  exact key _ _ (List.next_getElem l hnd i hi)

/-- successor / predecessor structure of a Hamiltonian cycle with at least
three vertices -/
theorem hamList_succ {α : Type} [DecidableEq α] {r : α → α → Prop} {S : α → Prop} {l : List α}
    (h : HamList r S l) (h3 : 3 ≤ l.length) :
    ∃ nx pv : α → α, ∀ v, S v → S (nx v) ∧ S (pv v) ∧ r v (nx v) ∧ r (pv v) v ∧
      pv (nx v) = v ∧ nx (pv v) = v ∧ nx (nx v) ≠ v := by
  obtain ⟨hnd, hmem, hch⟩ := h
  refine ⟨fun v => if hv : v ∈ l then l.next v hv else v,
    fun v => if hv : v ∈ l then l.prev v hv else v, fun v hS => ?_⟩
  have hv : v ∈ l := (hmem v).2 hS
  have hn : l.next v hv ∈ l := List.next_mem l v hv
  have hp : l.prev v hv ∈ l := List.prev_mem l v hv
  simp only [dite_eq_left hv, dite_eq_left hn, dite_eq_left hp]
  exact ⟨(hmem _).1 hn, (hmem _).1 hp, hs_next_arc hnd hch v hv, hs_prev_arc hnd hch v hv,
    List.prev_next l hnd v hv, List.next_prev l hnd v hv, hs_next_next_ne hnd h3 v hv⟩

/-! #### Congruence, transport and length -/

/-- only the arcs between vertices matter -/
theorem hamList_congr {α : Type} {r r' : α → α → Prop} {S : α → Prop} {l : List α}
    (h : ∀ a b, S a → S b → (r a b ↔ r' a b)) : HamList r S l ↔ HamList r' S l := by
  constructor
  · rintro ⟨hnd, hmem, hch⟩
    exact ⟨hnd, hmem, hs_chain_imp_mem
      (fun a b ha hb => (h a b ((hmem a).1 ha) ((hmem b).1 hb)).1) hch⟩
  · rintro ⟨hnd, hmem, hch⟩
    exact ⟨hnd, hmem, hs_chain_imp_mem
      (fun a b ha hb => (h a b ((hmem a).1 ha) ((hmem b).1 hb)).2) hch⟩

/-- transport along a bijection between the vertex sets -/
theorem hamList_map {α β : Type} {r : α → α → Prop} {S : α → Prop} {r' : β → β → Prop}
    {S' : β → Prop} (f : α → β) (hinj : ∀ a b, S a → S b → f a = f b → a = b)
    (hS : ∀ b, S' b ↔ ∃ a, S a ∧ f a = b) (hr : ∀ a b, S a → S b → r a b → r' (f a) (f b))
    {l : List α} (h : HamList r S l) : HamList r' S' (l.map f) := by
  obtain ⟨hnd, hmem, hch⟩ := h
  refine ⟨hnd.map_on fun x hx y hy => hinj x y ((hmem x).1 hx) ((hmem y).1 hy),
    fun v => ?_, ?_⟩
  · rw [List.mem_map, hS]
    exact exists_congr fun a => and_congr_left fun _ => hmem a
  · rw [← Cycle.map_coe, Cycle.chain_map]
    exact hs_chain_imp_mem (fun a b ha hb => hr a b ((hmem a).1 ha) ((hmem b).1 hb)) hch

/-- the length of a Hamiltonian cycle is the number of vertices -/
theorem hamList_length_lt {r : ℕ → ℕ → Prop} {n : ℕ} {l : List ℕ}
    (h : HamList r (fun v => v < n) l) : l.length = n := by
  obtain ⟨hnd, hmem, -⟩ := h
  have hp : l.Perm (List.range n) :=
    (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 fun v => by
      rw [hmem, List.mem_range]
  rw [hp.length_eq, List.length_range]

/-! #### Soundness of the code and conventions -/

/-- soundness of the code -/
theorem encodeIS_mem_dirHamCycle (E : List (ℕ × ℕ)) (n k : ℕ) :
    encodeIS E n k ∈ DirHamCycle ↔ HasHamCycle n E := by
  show HasHamCycle (decodeIS (encodeIS E n k)).2.1 (decodeIS (encodeIS E n k)).1 ↔ _
  rw [decodeIS_encodeIS]

/-- the graph without vertices has the empty Hamiltonian cycle -/
theorem hasHamCycle_zero (E : List (ℕ × ℕ)) : HasHamCycle 0 E :=
  (hasHamCycle_iff_list 0 E).2 ⟨[], List.nodup_nil, fun v => by simp, Cycle.Chain.nil _⟩

/-- one vertex: the loop -/
theorem hasHamCycle_one (E : List (ℕ × ℕ)) : HasHamCycle 1 E ↔ (0, 0) ∈ E := by
  rw [hasHamCycle_iff_list]
  constructor
  · rintro ⟨l, h⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (hamList_length_lt h)
    obtain ⟨-, hmem, hch⟩ := h
    have ha : a = 0 := by
      have := (hmem a).1 (by simp)
      omega
    subst ha
    exact (Cycle.chain_singleton _ _).1 hch
  · intro h
    exact ⟨[0], by simp, fun v => by simp, (Cycle.chain_singleton _ _).2 h⟩

/-- two vertices: both arcs -/
theorem hasHamCycle_two (E : List (ℕ × ℕ)) : HasHamCycle 2 E ↔ (0, 1) ∈ E ∧ (1, 0) ∈ E := by
  rw [hasHamCycle_iff_list]
  constructor
  · rintro ⟨l, h⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (hamList_length_lt h)
    obtain ⟨hnd, hmem, hch⟩ := h
    have ha : a < 2 := (hmem a).1 (by simp)
    have hb : b < 2 := (hmem b).1 (by simp)
    have hab : a ≠ b := by simpa using hnd
    rw [Cycle.chain_coe_cons] at hch
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
    obtain ⟨h1, h2, -⟩ := hch
    have hcases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨[0, 1], by decide, fun v => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rw [Cycle.chain_coe_cons]
      simp [h1, h2]

/-- only the arcs between vertices matter -/
theorem hasHamCycle_congr {n : ℕ} {E E' : List (ℕ × ℕ)}
    (h : ∀ u v, u < n → v < n → ((u, v) ∈ E ↔ (u, v) ∈ E')) :
    HasHamCycle n E ↔ HasHamCycle n E' := by
  rw [hasHamCycle_iff_list, hasHamCycle_iff_list]
  exact exists_congr fun l => hamList_congr h

/-- arcs with an endpoint outside the range can be dropped -/
theorem hasHamCycle_filter (n : ℕ) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ HasHamCycle n (E.filter fun e => decide (e.1 < n ∧ e.2 < n)) :=
  hasHamCycle_congr fun u v hu hv => by simp [hu, hv]

/-- one step forward on a cycle of length at least two does not stay -/
theorem hs_mod_succ_ne {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) : (i + 1) % n ≠ i := by
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have h2 : i + 1 = n := by omega
    rw [h2, Nat.mod_self]
    omega

/-- loops can be dropped when there are at least two vertices -/
theorem hasHamCycle_noLoop {n : ℕ} (hn : 2 ≤ n) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ HasHamCycle n (E.filter fun e => decide (e.1 ≠ e.2)) := by
  rw [hasHamCycle_iff_list, hasHamCycle_iff_list]
  refine exists_congr fun l => ?_
  constructor
  · intro h
    have hlen := hamList_length_lt h
    rw [hamList_iff_getElem] at h ⊢
    obtain ⟨hnd, hmem, hch⟩ := h
    refine ⟨hnd, hmem, fun i hi a b ha hb => ?_⟩
    have hab : a ≠ b := by
      rintro rfl
      have hii := (hnd.getElem?_inj hi).1 (ha.trans hb.symm)
      exact hs_mod_succ_ne (by omega) hi hii.symm
    simp [hch i hi a b ha hb, hab]
  · rintro ⟨hnd, hmem, hch⟩
    exact ⟨hnd, hmem, hch.imp fun a b hab => (List.mem_filter.1 hab).1⟩

/-- every vertex has an out-arc and an in-arc inside the range -/
theorem hasHamCycle_out {n : ℕ} {E : List (ℕ × ℕ)} (h : HasHamCycle n E) :
    ∀ v < n, (∃ u < n, (v, u) ∈ E) ∧ ∃ u < n, (u, v) ∈ E := by
  obtain ⟨l, hnd, hmem, hch⟩ := (hasHamCycle_iff_list n E).1 h
  intro v hv
  have hvl : v ∈ l := (hmem v).2 hv
  exact ⟨⟨l.next v hvl, (hmem _).1 (List.next_mem l v hvl), hs_next_arc hnd hch v hvl⟩,
    ⟨l.prev v hvl, (hmem _).1 (List.prev_mem l v hvl), hs_prev_arc hnd hch v hvl⟩⟩

/-- a string that decodes to a graph without vertices is a member -/
theorem mem_dirHamCycle_of_zero (w : List Bool) (h : (decodeIS w).2.1 = 0) :
    w ∈ DirHamCycle := by
  show HasHamCycle (decodeIS w).2.1 (decodeIS w).1
  rw [h]
  exact hasHamCycle_zero _

/-- the empty string is a member -/
theorem nil_mem_dirHamCycle : ([] : List Bool) ∈ DirHamCycle :=
  mem_dirHamCycle_of_zero [] rfl

/-! #### Sanity examples -/

/-- the directed triangle -/
theorem triangle_mem_dirHamCycle : encodeIS [(0, 1), (1, 2), (2, 0)] 3 0 ∈ DirHamCycle := by
  rw [encodeIS_mem_dirHamCycle, hasHamCycle_iff_list]
  refine ⟨[0, 1, 2], by decide, fun v => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rw [Cycle.chain_coe_cons]
    simp

/-- the triangle with one arc reversed: the vertex `1` has no out-arc -/
theorem reversed_notMem_dirHamCycle : encodeIS [(0, 1), (2, 1), (2, 0)] 3 0 ∉ DirHamCycle := by
  rw [encodeIS_mem_dirHamCycle]
  intro h
  obtain ⟨⟨u, -, hu⟩, -⟩ := hasHamCycle_out h 1 (by norm_num)
  simp at hu

/-- two disjoint 2-cycles -/
theorem twoCycles_notMem_dirHamCycle :
    encodeIS [(0, 1), (1, 0), (2, 3), (3, 2)] 4 0 ∉ DirHamCycle := by
  rw [encodeIS_mem_dirHamCycle, hasHamCycle_iff_list]
  rintro ⟨l, h⟩
  have hlen := hamList_length_lt h
  obtain ⟨nx, pv, hnx⟩ := hamList_succ h (by omega)
  have h0 := hnx 0 (by norm_num)
  have h1 := hnx 1 (by norm_num)
  have e0 : nx 0 = 1 := by simpa using h0.2.2.1
  have e1 : nx 1 = 0 := by simpa using h1.2.2.1
  have h2 := h0.2.2.2.2.2.2
  rw [e0, e1] at h2
  exact h2 rfl

/-- a directed path: the vertex `2` has no out-arc -/
theorem path_notMem_dirHamCycle : encodeIS [(0, 1), (1, 2)] 3 0 ∉ DirHamCycle := by
  rw [encodeIS_mem_dirHamCycle]
  intro h
  obtain ⟨⟨u, -, hu⟩, -⟩ := hasHamCycle_out h 2 (by norm_num)
  simp at hu

/-- the language is not empty -/
theorem dirHamCycle_ne_zero : DirHamCycle ≠ (0 : Language Bool) := fun h => by
  have := nil_mem_dirHamCycle
  rw [h] at this
  exact this

/-- the language is not everything -/
theorem dirHamCycle_ne_top : DirHamCycle ≠ (⊤ : Language Bool) := fun h =>
  path_notMem_dirHamCycle (h ▸ trivial)

/-! #### The permutation form -/

/-- The successor map of a Hamiltonian cycle through all the elements of a
type is a permutation with a single orbit. -/
theorem hs_perm_of_hamList {α : Type} [DecidableEq α] {r : α → α → Prop} {l : List α}
    (h : HamList r (fun _ => True) l) :
    ∃ σ : Equiv.Perm α, (∀ v, r v (σ v)) ∧ ∀ u v : α, ∃ k : ℕ, (σ ^ k) u = v := by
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
      simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro i hi
      rw [pow_succ', Equiv.Perm.mul_apply, ih i hi, hσ, List.next_getElem l hnd]
      simp only [Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨σ, fun v => hs_next_arc hnd hch v (hm v), fun u v => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hm u)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hm v)
  refine ⟨j + (l.length - i), ?_⟩
  rw [key _ i hi]
  have h1 : i + (j + (l.length - i)) = j + l.length := by omega
  have h2 : (i + (j + (l.length - i))) % l.length = j := by
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simp only [h2]

/-- A permutation along the arcs whose orbit of `x` is everything gives a
Hamiltonian cycle: the orbit of `x`, listed up to its minimal period. -/
theorem hs_hamList_of_perm {α : Type} {r : α → α → Prop} (σ : Equiv.Perm α) (x : α)
    (hr : ∀ v, r v (σ v)) (ht : ∀ v : α, ∃ k : ℕ, (σ ^ k) x = v)
    (hper : ∃ k : ℕ, 0 < k ∧ (σ ^ k) x = x) :
    ∃ l : List α, HamList r (fun _ => True) l := by
  obtain ⟨k0, hk0, hk0x⟩ := hper
  have hdpos : 0 < Function.minimalPeriod σ x := by
    refine Function.IsPeriodicPt.minimalPeriod_pos hk0 ?_
    show (σ : α → α)^[k0] x = x
    rw [Equiv.Perm.iterate_eq_pow]
    exact hk0x
  have hmod : ∀ k, (σ ^ (k % Function.minimalPeriod σ x)) x = (σ ^ k) x := fun k => by
    rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_mod_minimalPeriod_eq
  refine ⟨(List.range (Function.minimalPeriod σ x)).map fun k => (σ ^ k) x, ?_⟩
  rw [hamList_iff_getElem]
  refine ⟨?_, fun v => ?_, ?_⟩
  · refine List.nodup_range.map_on fun i hi j hj hij => ?_
    refine Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := x)
      (List.mem_range.1 hi) (List.mem_range.1 hj) ?_
    show (σ : α → α)^[i] x = (σ : α → α)^[j] x
    rw [Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow]
    exact hij
  · refine ⟨fun _ => trivial, fun _ => ?_⟩
    obtain ⟨k, rfl⟩ := ht v
    exact List.mem_map.2 ⟨k % Function.minimalPeriod σ x,
      List.mem_range.2 (Nat.mod_lt _ hdpos), hmod k⟩
  · intro i hi a b ha hb
    rw [List.length_map, List.length_range] at hi hb
    rw [List.getElem?_map, List.getElem?_range hi] at ha
    rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hdpos)] at hb
    simp only [Option.map_some, Option.some.injEq] at ha hb
    subst ha
    subst hb
    rw [hmod, pow_succ', Equiv.Perm.mul_apply]
    exact hr _

/-- the permutation form of the semantics -/
theorem hasHamCycle_iff_perm {n : ℕ} (hn : 2 ≤ n) (E : List (ℕ × ℕ)) :
    HasHamCycle n E ↔ ∃ σ : Equiv.Perm (Fin n),
      (∀ v : Fin n, ((v : ℕ), ((σ v : Fin n) : ℕ)) ∈ E) ∧
      ∀ u v : Fin n, ∃ k : ℕ, (σ ^ k) u = v := by
  have h0 : 0 < n := by omega
  rw [hasHamCycle_iff_list]
  constructor
  · rintro ⟨l, h⟩
    have h1 : HamList (fun u v : Fin n => ((u : ℕ), (v : ℕ)) ∈ E) (fun _ => True)
        (l.map fun v => if hv : v < n then (⟨v, hv⟩ : Fin n) else ⟨0, h0⟩) := by
      refine hamList_map _ ?_ ?_ ?_ h
      · intro a b ha hb hab
        simp only [dite_eq_left ha, dite_eq_left hb] at hab
        exact Fin.mk.inj hab
      · intro b
        refine ⟨fun _ => ⟨b.1, b.2, ?_⟩, fun _ => trivial⟩
        simp
      · intro a b ha hb hab
        simpa only [dite_eq_left ha, dite_eq_left hb] using hab
    exact hs_perm_of_hamList h1
  · rintro ⟨σ, hr, ht⟩
    obtain ⟨k, hk⟩ := ht (σ ⟨0, h0⟩) ⟨0, h0⟩
    obtain ⟨l, h⟩ := hs_hamList_of_perm (r := fun u v : Fin n => ((u : ℕ), (v : ℕ)) ∈ E)
      σ ⟨0, h0⟩ hr (ht _) ⟨k + 1, Nat.succ_pos k, by
        rw [pow_succ, Equiv.Perm.mul_apply]
        exact hk⟩
    refine ⟨l.map Fin.val, hamList_map Fin.val ?_ ?_ ?_ h⟩
    · intro a b _ _ hab
      exact Fin.ext hab
    · intro b
      exact ⟨fun hb => ⟨⟨b, hb⟩, trivial, rfl⟩, by
        rintro ⟨a, -, rfl⟩
        exact a.2⟩
    · intro a b _ _ hab
      exact hab

end DHam

end

/-! ## Part 3. The gadget graph: from a Hamiltonian cycle to a satisfying assignment -/

section

open Turing Computability

namespace DHam

open CnfS ISet Clq

/-! ### The gadget graph: a Hamiltonian cycle gives a satisfying assignment -/

/-- The hypothesis on a successor function `nx` and a predecessor function
`pv` of the gadget graph: they map vertices to vertices along arcs, they are
inverse to each other, and no vertex is its own second successor. -/
def gs_Hyp (L K : ℕ) (P N : ℕ → ℕ → Prop) (nx pv : HV → HV) : Prop :=
  ∀ v, GValid L K v → GValid L K (nx v) ∧ GValid L K (pv v) ∧
    GArc L K P N v (nx v) ∧ GArc L K P N (pv v) v ∧ pv (nx v) = v ∧ nx (pv v) = v ∧
    nx (nx v) ≠ v

theorem gs_vsep {L K i q : ℕ} (hi : i < L) (hq : q ≤ K) : GValid L K (.sep i q) :=
  And.intro hi hq

theorem gs_vva {L K i q : ℕ} (hi : i < L) (hq : q < K) : GValid L K (.va i q) :=
  And.intro hi hq

theorem gs_vvb {L K i q : ℕ} (hi : i < L) (hq : q < K) : GValid L K (.vb i q) :=
  And.intro hi hq

/-! #### Neighbours -/

theorem gs_out_tin {L K : ℕ} {P N : ℕ → ℕ → Prop} {i : ℕ} {w : HV}
    (h : GArc L K P N (.tin i) w) : w = .sep i 0 ∨ w = .sep i K := by
  cases h with
  | tl _ _ => exact Or.inl rfl
  | tr _ _ => exact Or.inr rfl

theorem gs_in_ci {L K : ℕ} {P N : ℕ → ℕ → Prop} {q : ℕ} {w : HV}
    (h : GArc L K P N w (.ci q)) :
    (∃ i, i < L ∧ P i q ∧ w = .va i q) ∨ ∃ i, i < L ∧ N i q ∧ w = .vb i q := by
  cases h with
  | pin i _ hi _ h => exact Or.inl ⟨i, hi, h, rfl⟩
  | nin i _ hi _ h => exact Or.inr ⟨i, hi, h, rfl⟩

theorem gs_out_sep {L K : ℕ} {P N : ℕ → ℕ → Prop} {i q : ℕ} {w : HV}
    (h : GArc L K P N (.sep i q) w) :
    (w = .va i q ∧ q < K) ∨ (0 < q ∧ w = .vb i (q - 1)) ∨
      (w = .tout i ∧ (q = 0 ∨ q = K)) := by
  cases h with
  | lt _ _ => exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  | rt _ _ => exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
  | sa _ _ _ hq => exact Or.inl ⟨rfl, hq⟩
  | sb _ r _ _ => exact Or.inr (Or.inl ⟨Nat.succ_pos r, rfl⟩)

theorem gs_in_sep {L K : ℕ} {P N : ℕ → ℕ → Prop} {i q : ℕ} {w : HV}
    (h : GArc L K P N w (.sep i q)) :
    (w = .va i q ∧ q < K) ∨ (0 < q ∧ w = .vb i (q - 1)) ∨
      (w = .tin i ∧ (q = 0 ∨ q = K)) := by
  cases h with
  | tl _ _ => exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  | tr _ _ => exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
  | as _ _ _ hq => exact Or.inl ⟨rfl, hq⟩
  | bs _ r _ _ => exact Or.inr (Or.inl ⟨Nat.succ_pos r, rfl⟩)

theorem gs_out_va {L K : ℕ} {P N : ℕ → ℕ → Prop} {i q : ℕ} {w : HV}
    (h : GArc L K P N (.va i q) w) : w = .sep i q ∨ w = .vb i q ∨ w = .ci q := by
  cases h with
  | as _ _ _ _ => exact Or.inl rfl
  | ab _ _ _ _ => exact Or.inr (Or.inl rfl)
  | pin _ _ _ _ _ => exact Or.inr (Or.inr rfl)

theorem gs_out_vb {L K : ℕ} {P N : ℕ → ℕ → Prop} {i q : ℕ} {w : HV}
    (h : GArc L K P N (.vb i q) w) : w = .va i q ∨ w = .sep i (q + 1) ∨ w = .ci q := by
  cases h with
  | ba _ _ _ _ => exact Or.inl rfl
  | bs _ _ _ _ => exact Or.inr (Or.inl rfl)
  | nin _ _ _ _ _ => exact Or.inr (Or.inr rfl)

/-! #### Consequences of the hypothesis -/

theorem gs_arc {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {v : HV} (hv : GValid L K v) : GArc L K P N v (nx v) :=
  (H v hv).2.2.1

theorem gs_arcp {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {v : HV} (hv : GValid L K v) : GArc L K P N (pv v) v :=
  (H v hv).2.2.2.1

/-- A predecessor relation gives a successor relation. -/
theorem gs_np {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {v w : HV} (hv : GValid L K v) (h : pv v = w) :
    nx w = v := by
  subst h
  exact (H v hv).2.2.2.2.2.1

/-- A successor relation gives a predecessor relation. -/
theorem gs_pn {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {v w : HV} (hv : GValid L K v) (h : nx v = w) :
    pv w = v := by
  subst h
  exact (H v hv).2.2.2.2.1

/-- There is no cycle of length two. -/
theorem gs_two {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {v w : HV} (hv : GValid L K v) (h1 : nx v = w)
    (h2 : nx w = v) : False := by
  apply (H v hv).2.2.2.2.2.2
  rw [h1, h2]

/-- Two vertices with the same successor are equal. -/
theorem gs_inj {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {u v w : HV} (hu : GValid L K u) (hv : GValid L K v)
    (h1 : nx u = w) (h2 : nx v = w) : u = v :=
  (gs_pn H hu h1).symm.trans (gs_pn H hv h2)

theorem gs_nx_tin {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i : ℕ} (hi : i < L) :
    nx (.tin i) = .sep i 0 ∨ nx (.tin i) = .sep i K :=
  gs_out_tin (gs_arc H (v := .tin i) hi)

theorem gs_pv_ci {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {q : ℕ} (hq : q < K) :
    (∃ i, i < L ∧ P i q ∧ pv (.ci q) = .va i q) ∨
      ∃ i, i < L ∧ N i q ∧ pv (.ci q) = .vb i q :=
  gs_in_ci (gs_arcp H (v := .ci q) hq)

theorem gs_nx_sep {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q ≤ K) :
    (nx (.sep i q) = .va i q ∧ q < K) ∨ (0 < q ∧ nx (.sep i q) = .vb i (q - 1)) ∨
      (nx (.sep i q) = .tout i ∧ (q = 0 ∨ q = K)) :=
  gs_out_sep (gs_arc H (gs_vsep hi hq))

theorem gs_pv_sep {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q ≤ K) :
    (pv (.sep i q) = .va i q ∧ q < K) ∨ (0 < q ∧ pv (.sep i q) = .vb i (q - 1)) ∨
      (pv (.sep i q) = .tin i ∧ (q = 0 ∨ q = K)) :=
  gs_in_sep (gs_arcp H (gs_vsep hi hq))

theorem gs_nx_va {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q < K) :
    nx (.va i q) = .sep i q ∨ nx (.va i q) = .vb i q ∨ nx (.va i q) = .ci q :=
  gs_out_va (gs_arc H (gs_vva hi hq))

theorem gs_nx_vb {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q < K) :
    nx (.vb i q) = .va i q ∨ nx (.vb i q) = .sep i (q + 1) ∨ nx (.vb i q) = .ci q :=
  gs_out_vb (gs_arc H (gs_vvb hi hq))

/-! #### A row entered at its first separator is traversed rightwards -/

/-- The first separator of a rightward row is left to its clause vertex:
otherwise it is left to the exit, and the last separator is a dead end. -/
theorem gs_r_first {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i : ℕ} (hi : i < L) (hK : 0 < K)
    (h0 : nx (.tin i) = .sep i 0) : nx (.sep i 0) = .va i 0 := by
  have w0 : GValid L K (.sep i 0) := gs_vsep hi (Nat.zero_le K)
  have wK : GValid L K (.sep i K) := gs_vsep hi (Nat.le_refl K)
  rcases gs_nx_sep H hi (Nat.zero_le K) with h | h | h
  · exact h.1
  · exact absurd h.1 (Nat.lt_irrefl 0)
  · exfalso
    rcases gs_pv_sep H hi (Nat.le_refl K) with h1 | h1 | h1
    · exact Nat.lt_irrefl K h1.2
    · rcases gs_nx_sep H hi (Nat.le_refl K) with h2 | h2 | h2
      · exact Nat.lt_irrefl K h2.2
      · exact gs_two H wK h2.2 (gs_np H wK h1.2)
      · have h3 := HV.sep.inj (gs_inj H wK w0 h2.1 h.1)
        omega
    · have h3 := HV.sep.inj ((gs_np H wK h1.1).symm.trans h0)
      omega

/-- In a rightward row a separator reached from the left is left to the
right. -/
theorem gs_r_sep {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q + 1 < K)
    (h : nx (.vb i q) = .sep i (q + 1)) : nx (.sep i (q + 1)) = .va i (q + 1) := by
  rcases gs_nx_sep H hi (Nat.le_of_lt hq) with h1 | h1 | h1
  · exact h1.1
  · exact (gs_two H (gs_vvb hi (Nat.lt_of_succ_lt hq)) h h1.2).elim
  · omega

/-- In a rightward row the clause `q` is passed from its separator to the
next one, directly or through the clause path. -/
theorem gs_r_vb {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q < K)
    (h0 : nx (.tin i) = .sep i 0) (hs : nx (.sep i q) = .va i q) :
    nx (.vb i q) = .sep i (q + 1) := by
  have ws : GValid L K (.sep i q) := gs_vsep hi (Nat.le_of_lt hq)
  have ws1 : GValid L K (.sep i (q + 1)) := gs_vsep hi hq
  have wa : GValid L K (.va i q) := gs_vva hi hq
  have wb : GValid L K (.vb i q) := gs_vvb hi hq
  rcases gs_nx_va H hi hq with h1 | h1 | h1
  · exact (gs_two H ws hs h1).elim
  · rcases gs_nx_vb H hi hq with h2 | h2 | h2
    · exact (gs_two H wa h1 h2).elim
    · exact h2
    · exfalso
      rcases gs_pv_sep H hi (Nat.succ_le_of_lt hq) with h3 | h3 | h3
      · rcases gs_nx_sep H hi (Nat.succ_le_of_lt hq) with h4 | h4 | h4
        · exact gs_two H ws1 h4.1 (gs_np H ws1 h3.1)
        · cases gs_inj H ws1 wa h4.2 h1
        · omega
      · cases (gs_np H ws1 h3.2).symm.trans h2
      · have h4 := HV.sep.inj ((gs_np H ws1 h3.1).symm.trans h0)
        omega
  · rcases gs_nx_vb H hi hq with h2 | h2 | h2
    · cases gs_inj H wb ws h2 hs
    · exact h2
    · cases gs_inj H wb wa h2 h1

theorem gs_r_all {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i : ℕ} (hi : i < L) (h0 : nx (.tin i) = .sep i 0)
    (q : ℕ) (hq : q < K) :
    nx (.sep i q) = .va i q ∧ nx (.vb i q) = .sep i (q + 1) := by
  induction q with
  | zero =>
    have h := gs_r_first H hi hq h0
    exact ⟨h, gs_r_vb H hi hq h0 h⟩
  | succ q ih =>
    have h := gs_r_sep H hi hq (ih (Nat.lt_of_succ_lt hq)).2
    exact ⟨h, gs_r_vb H hi hq h0 h⟩

/-- In a rightward row no second clause vertex is left to a clause path. -/
theorem gs_right {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q < K)
    (h0 : nx (.tin i) = .sep i 0) : nx (.vb i q) = .sep i (q + 1) :=
  (gs_r_all H hi h0 q hq).2

/-! #### A row entered at its last separator is traversed leftwards -/

/-- The last separator of a leftward row is left to its clause vertex:
otherwise it is left to the exit, and the first separator is a dead end. -/
theorem gs_l_last {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q + 1 = K)
    (h0 : nx (.tin i) = .sep i K) : nx (.sep i (q + 1)) = .vb i q := by
  subst hq
  have w0 : GValid L (q + 1) (.sep i 0) := gs_vsep hi (Nat.zero_le _)
  have wK : GValid L (q + 1) (.sep i (q + 1)) := gs_vsep hi (Nat.le_refl _)
  rcases gs_nx_sep H hi (Nat.le_refl (q + 1)) with h | h | h
  · exact absurd h.2 (Nat.lt_irrefl _)
  · exact h.2
  · exfalso
    rcases gs_pv_sep H hi (Nat.zero_le (q + 1)) with h1 | h1 | h1
    · rcases gs_nx_sep H hi (Nat.zero_le (q + 1)) with h2 | h2 | h2
      · exact gs_two H w0 h2.1 (gs_np H w0 h1.1)
      · exact Nat.lt_irrefl 0 h2.1
      · have h3 := HV.sep.inj (gs_inj H w0 wK h2.1 h.1)
        omega
    · exact Nat.lt_irrefl 0 h1.1
    · have h3 := HV.sep.inj ((gs_np H w0 h1.1).symm.trans h0)
      omega

/-- In a leftward row a separator reached from the right is left to the
left. -/
theorem gs_l_sep {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q + 1 < K)
    (h : nx (.va i (q + 1)) = .sep i (q + 1)) : nx (.sep i (q + 1)) = .vb i q := by
  rcases gs_nx_sep H hi (Nat.le_of_lt hq) with h1 | h1 | h1
  · exact (gs_two H (gs_vva hi hq) h h1.1).elim
  · exact h1.2
  · omega

/-- In a leftward row the clause `q` is passed from the next separator to
its own one, directly or through the clause path. -/
theorem gs_l_va {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q < K)
    (h0 : nx (.tin i) = .sep i K) (hs : nx (.sep i (q + 1)) = .vb i q) :
    nx (.va i q) = .sep i q := by
  have ws : GValid L K (.sep i q) := gs_vsep hi (Nat.le_of_lt hq)
  have ws1 : GValid L K (.sep i (q + 1)) := gs_vsep hi hq
  have wa : GValid L K (.va i q) := gs_vva hi hq
  have wb : GValid L K (.vb i q) := gs_vvb hi hq
  rcases gs_nx_vb H hi hq with h1 | h1 | h1
  · rcases gs_nx_va H hi hq with h2 | h2 | h2
    · exact h2
    · exact (gs_two H wb h1 h2).elim
    · exfalso
      rcases gs_pv_sep H hi (Nat.le_of_lt hq) with h3 | h3 | h3
      · cases (gs_np H ws h3.1).symm.trans h2
      · rcases gs_nx_sep H hi (Nat.le_of_lt hq) with h4 | h4 | h4
        · cases gs_inj H ws wb h4.1 h1
        · exact gs_two H ws h4.2 (gs_np H ws h3.2)
        · omega
      · have h4 := HV.sep.inj ((gs_np H ws h3.1).symm.trans h0)
        omega
  · exact (gs_two H ws1 hs h1).elim
  · rcases gs_nx_va H hi hq with h2 | h2 | h2
    · exact h2
    · cases gs_inj H wa ws1 h2 hs
    · cases gs_inj H wa wb h2 h1

theorem gs_l_all {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i : ℕ} (hi : i < L) (h0 : nx (.tin i) = .sep i K)
    (m q : ℕ) (hq : q + 1 + m = K) :
    nx (.sep i (q + 1)) = .vb i q ∧ nx (.va i q) = .sep i q := by
  induction m generalizing q with
  | zero =>
    have h := gs_l_last H hi (q := q) (by omega) h0
    exact ⟨h, gs_l_va H hi (by omega) h0 h⟩
  | succ m ih =>
    have h := gs_l_sep H hi (q := q) (by omega) (ih (q + 1) (by omega)).2
    exact ⟨h, gs_l_va H hi (by omega) h0 h⟩

/-- In a leftward row no first clause vertex is left to a clause path. -/
theorem gs_left {L K : ℕ} {P N : ℕ → ℕ → Prop} {nx pv : HV → HV}
    (H : gs_Hyp L K P N nx pv) {i q : ℕ} (hi : i < L) (hq : q < K)
    (h0 : nx (.tin i) = .sep i K) : nx (.va i q) = .sep i q :=
  (gs_l_all H hi h0 (K - 1 - q) q (by omega)).2

/-! #### The assignment -/

/-- A successor structure of a Hamiltonian cycle of the gadget graph gives a
satisfying assignment: a variable is true when its row is traversed
rightwards. The predecessor of the first vertex of a clause path is a clause
vertex of some row, of the kind that fits the direction of the row. -/
theorem gad_sound (L K : ℕ) (P N : ℕ → ℕ → Prop) (nx pv : HV → HV)
    (H : ∀ v, GValid L K v → GValid L K (nx v) ∧ GValid L K (pv v) ∧
      GArc L K P N v (nx v) ∧ GArc L K P N (pv v) v ∧ pv (nx v) = v ∧ nx (pv v) = v ∧
      nx (nx v) ≠ v) :
    ∃ d : ℕ → Bool, ∀ q < K, ∃ i < L, (d i = true ∧ P i q) ∨ (d i = false ∧ N i q) := by
  have H1 : gs_Hyp L K P N nx pv := H
  refine ⟨fun i => decide (nx (.tin i) = .sep i 0), fun q hq => ?_⟩
  have wc : GValid L K (.ci q) := hq
  rcases gs_pv_ci H1 hq with ⟨i, hi, hP, h⟩ | ⟨i, hi, hN, h⟩
  · refine ⟨i, hi, Or.inl ⟨?_, hP⟩⟩
    rcases gs_nx_tin H1 hi with h0 | h0
    · exact decide_eq_true h0
    · cases (gs_left H1 hi hq h0).symm.trans (gs_np H1 wc h)
  · refine ⟨i, hi, Or.inr ⟨?_, hN⟩⟩
    refine decide_eq_false fun h0 => ?_
    cases (gs_right H1 hi hq h0).symm.trans (gs_np H1 wc h)

end DHam

end

/-! ## Part 4. The gadget graph: from a satisfying assignment to a Hamiltonian cycle -/

section

open Turing Computability

namespace DHam

open CnfS ISet Clq

/-! ### From a satisfying assignment to a Hamiltonian cycle of the gadget graph

Every clause `q` chooses a row `ρ q` whose variable satisfies it. The cycle is
`h1, h2`, then the rows `0, …, L - 1` one after the other, then `h0`. The row
`i` is run through from left to right if the variable `i` is true and from
right to left otherwise; between the two vertices of a clause `q` with
`ρ q = i` it makes the detour through the path of the clause. -/

/-- The detour through the path of the clause `q`; it is made in the row
`ρ q` only. -/
def gc_det (ρ : ℕ → ℕ) (i q : ℕ) : List HV :=
  if ρ q = i then [HV.ci q, HV.cm q, HV.co q] else []

/-- The row `i` from left to right, after the separator `q`: `k` clauses,
then the list `t`. -/
def gc_fwd (ρ : ℕ → ℕ) (i : ℕ) : ℕ → ℕ → List HV → List HV
  | _, 0, t => t
  | q, k + 1, t =>
    HV.va i q :: (gc_det ρ i q ++ HV.vb i q :: HV.sep i (q + 1) :: gc_fwd ρ i (q + 1) k t)

/-- The row `i` from right to left, after the separator `k`: `k` clauses,
then the list `t`. -/
def gc_bwd (ρ : ℕ → ℕ) (i : ℕ) : ℕ → List HV → List HV
  | 0, t => t
  | k + 1, t => HV.vb i k :: (gc_det ρ i k ++ HV.va i k :: HV.sep i k :: gc_bwd ρ i k t)

/-- The rows `i, …, i + k - 1`, each in the direction given by `d`, then the
list `t`. -/
def gc_rows (d : ℕ → Bool) (ρ : ℕ → ℕ) (K : ℕ) : ℕ → ℕ → List HV → List HV
  | _, 0, t => t
  | i, k + 1, t => HV.tin i ::
      (if d i = true then
        HV.sep i 0 :: gc_fwd ρ i 0 K (HV.tout i :: gc_rows d ρ K (i + 1) k t)
      else HV.sep i K :: gc_bwd ρ i K (HV.tout i :: gc_rows d ρ K (i + 1) k t))

theorem gc_fwd_succ (ρ : ℕ → ℕ) (i q k : ℕ) (t : List HV) :
    gc_fwd ρ i q (k + 1) t =
      HV.va i q ::
        (gc_det ρ i q ++ HV.vb i q :: HV.sep i (q + 1) :: gc_fwd ρ i (q + 1) k t) :=
  rfl

theorem gc_bwd_succ (ρ : ℕ → ℕ) (i k : ℕ) (t : List HV) :
    gc_bwd ρ i (k + 1) t =
      HV.vb i k :: (gc_det ρ i k ++ HV.va i k :: HV.sep i k :: gc_bwd ρ i k t) :=
  rfl

theorem gc_rows_succ (d : ℕ → Bool) (ρ : ℕ → ℕ) (K i k : ℕ) (t : List HV) :
    gc_rows d ρ K i (k + 1) t = HV.tin i ::
      (if d i = true then
        HV.sep i 0 :: gc_fwd ρ i 0 K (HV.tout i :: gc_rows d ρ K (i + 1) k t)
      else HV.sep i K :: gc_bwd ρ i K (HV.tout i :: gc_rows d ρ K (i + 1) k t)) :=
  rfl

/-! #### Appending to the tail -/

theorem gc_fwd_append (ρ : ℕ → ℕ) (i : ℕ) (m : List HV) :
    ∀ k q t, gc_fwd ρ i q k t ++ m = gc_fwd ρ i q k (t ++ m)
  | 0, _, _ => rfl
  | k + 1, q, t => by
    rw [gc_fwd_succ, gc_fwd_succ, ← gc_fwd_append ρ i m k (q + 1) t]
    simp only [List.cons_append, List.append_assoc]

theorem gc_bwd_append (ρ : ℕ → ℕ) (i : ℕ) (m : List HV) :
    ∀ k t, gc_bwd ρ i k t ++ m = gc_bwd ρ i k (t ++ m)
  | 0, _ => rfl
  | k + 1, t => by
    rw [gc_bwd_succ, gc_bwd_succ, ← gc_bwd_append ρ i m k t]
    simp only [List.cons_append, List.append_assoc]

theorem gc_rows_append (d : ℕ → Bool) (ρ : ℕ → ℕ) (K : ℕ) (m : List HV) :
    ∀ k i t, gc_rows d ρ K i k t ++ m = gc_rows d ρ K i k (t ++ m)
  | 0, _, _ => rfl
  | k + 1, i, t => by
    rw [gc_rows_succ, gc_rows_succ, ← gc_rows_append d ρ K m k (i + 1) t]
    by_cases hd : d i = true
    · rw [ite_eq_left hd, ite_eq_left hd, ← List.cons_append, ← gc_fwd_append]
      simp only [List.cons_append]
    · rw [ite_eq_right hd, ite_eq_right hd, ← List.cons_append, ← gc_bwd_append]
      simp only [List.cons_append]

/-! #### The arcs -/

/-- A clause in a row run through from left to right. -/
theorem gc_det_chain_fwd {L K : ℕ} {P N : ℕ → ℕ → Prop} {ρ : ℕ → ℕ} {i q : ℕ}
    (hi : i < L) (hq : q < K) (hP : ρ q = i → P i q) {m : List HV}
    (hm : List.IsChain (GArc L K P N) (HV.vb i q :: m)) :
    List.IsChain (GArc L K P N) (HV.va i q :: (gc_det ρ i q ++ HV.vb i q :: m)) := by
  unfold gc_det
  split_ifs with h
  · exact List.isChain_cons_cons.2 ⟨.pin i q hi hq (hP h), List.isChain_cons_cons.2
      ⟨.cim q hq, List.isChain_cons_cons.2 ⟨.cmo q hq, List.isChain_cons_cons.2
        ⟨.pout i q hi hq (hP h), hm⟩⟩⟩⟩
  · exact List.isChain_cons_cons.2 ⟨.ab i q hi hq, hm⟩

/-- A clause in a row run through from right to left. -/
theorem gc_det_chain_bwd {L K : ℕ} {P N : ℕ → ℕ → Prop} {ρ : ℕ → ℕ} {i q : ℕ}
    (hi : i < L) (hq : q < K) (hN : ρ q = i → N i q) {m : List HV}
    (hm : List.IsChain (GArc L K P N) (HV.va i q :: m)) :
    List.IsChain (GArc L K P N) (HV.vb i q :: (gc_det ρ i q ++ HV.va i q :: m)) := by
  unfold gc_det
  split_ifs with h
  · exact List.isChain_cons_cons.2 ⟨.nin i q hi hq (hN h), List.isChain_cons_cons.2
      ⟨.cim q hq, List.isChain_cons_cons.2 ⟨.cmo q hq, List.isChain_cons_cons.2
        ⟨.nout i q hi hq (hN h), hm⟩⟩⟩⟩
  · exact List.isChain_cons_cons.2 ⟨.ba i q hi hq, hm⟩

theorem gc_fwd_chain {L K : ℕ} {P N : ℕ → ℕ → Prop} {ρ : ℕ → ℕ} {i : ℕ} (hi : i < L)
    (hP : ∀ q < K, ρ q = i → P i q) (t : List HV)
    (ht : List.IsChain (GArc L K P N) (HV.sep i K :: t)) :
    ∀ k q, q + k = K → List.IsChain (GArc L K P N) (HV.sep i q :: gc_fwd ρ i q k t)
  | 0, q, hq => by
    have hqK : q = K := by omega
    rw [hqK]
    exact ht
  | k + 1, q, hq => by
    have hqK : q < K := by omega
    rw [gc_fwd_succ]
    exact List.isChain_cons_cons.2 ⟨.sa i q hi hqK, gc_det_chain_fwd hi hqK (hP q hqK)
      (List.isChain_cons_cons.2 ⟨.bs i q hi hqK, gc_fwd_chain hi hP t ht k (q + 1) (by omega)⟩)⟩

theorem gc_bwd_chain {L K : ℕ} {P N : ℕ → ℕ → Prop} {ρ : ℕ → ℕ} {i : ℕ} (hi : i < L)
    (hN : ∀ q < K, ρ q = i → N i q) (t : List HV)
    (ht : List.IsChain (GArc L K P N) (HV.sep i 0 :: t)) :
    ∀ k, k ≤ K → List.IsChain (GArc L K P N) (HV.sep i k :: gc_bwd ρ i k t)
  | 0, _ => ht
  | k + 1, hk => by
    have hkK : k < K := by omega
    rw [gc_bwd_succ]
    exact List.isChain_cons_cons.2 ⟨.sb i k hi hkK, gc_det_chain_bwd hi hkK (hN k hkK)
      (List.isChain_cons_cons.2 ⟨.as i k hi hkK, gc_bwd_chain hi hN t ht k (by omega)⟩)⟩

theorem gc_rows_chain {L K : ℕ} {P N : ℕ → ℕ → Prop} {d : ℕ → Bool} {ρ : ℕ → ℕ}
    (hρ : ∀ q < K, (d (ρ q) = true ∧ P (ρ q) q) ∨ (d (ρ q) = false ∧ N (ρ q) q))
    (t : List HV) (hend : ∀ j, j + 1 = L → List.IsChain (GArc L K P N) (HV.tout j :: t)) :
    ∀ k i x, i + k = L → (0 < k → GArc L K P N x (HV.tin i)) →
      (k = 0 → List.IsChain (GArc L K P N) (x :: t)) →
      List.IsChain (GArc L K P N) (x :: gc_rows d ρ K i k t)
  | 0, _, _, _, _, h0 => h0 rfl
  | k + 1, i, x, hik, hx, _ => by
    have hi : i < L := by omega
    have hrest : List.IsChain (GArc L K P N) (HV.tout i :: gc_rows d ρ K (i + 1) k t) :=
      gc_rows_chain hρ t hend k (i + 1) (HV.tout i) (by omega) (fun hk => .tt i (by omega))
        (fun hk => hend i (by omega))
    rw [gc_rows_succ]
    refine List.isChain_cons_cons.2 ⟨hx (Nat.succ_pos k), ?_⟩
    by_cases hd : d i = true
    · rw [ite_eq_left hd]
      refine List.isChain_cons_cons.2 ⟨.tl i hi, gc_fwd_chain hi (fun q hq hqi => ?_) _
        (List.isChain_cons_cons.2 ⟨.rt i hi, hrest⟩) K 0 (by omega)⟩
      rcases hρ q hq with h | h
      · rw [hqi] at h
        exact h.2
      · rw [hqi, hd] at h
        exact absurd h.1 (by decide)
    · rw [ite_eq_right hd]
      refine List.isChain_cons_cons.2 ⟨.tr i hi, gc_bwd_chain hi (fun q hq hqi => ?_) _
        (List.isChain_cons_cons.2 ⟨.lt i hi, hrest⟩) K le_rfl⟩
      rcases hρ q hq with h | h
      · rw [hqi] at h
        exact absurd h.1 hd
      · rw [hqi] at h
        exact h.2

/-! #### The vertices -/

/-- The vertices of `gc_det ρ i q`. -/
def gc_inD (ρ : ℕ → ℕ) (i q : ℕ) : HV → Prop
  | .ci p => p = q ∧ ρ p = i
  | .cm p => p = q ∧ ρ p = i
  | .co p => p = q ∧ ρ p = i
  | _ => False

/-- The vertices that `gc_fwd ρ i q k` puts before its tail. -/
def gc_inF (ρ : ℕ → ℕ) (i q k : ℕ) : HV → Prop
  | .sep j p => j = i ∧ q < p ∧ p ≤ q + k
  | .va j p => j = i ∧ q ≤ p ∧ p < q + k
  | .vb j p => j = i ∧ q ≤ p ∧ p < q + k
  | .ci p => ρ p = i ∧ q ≤ p ∧ p < q + k
  | .cm p => ρ p = i ∧ q ≤ p ∧ p < q + k
  | .co p => ρ p = i ∧ q ≤ p ∧ p < q + k
  | _ => False

/-- The vertices that `gc_bwd ρ i k` puts before its tail. -/
def gc_inB (ρ : ℕ → ℕ) (i k : ℕ) : HV → Prop
  | .sep j p => j = i ∧ p < k
  | .va j p => j = i ∧ p < k
  | .vb j p => j = i ∧ p < k
  | .ci p => ρ p = i ∧ p < k
  | .cm p => ρ p = i ∧ p < k
  | .co p => ρ p = i ∧ p < k
  | _ => False

/-- The vertices that `gc_rows d ρ K i k` puts before its tail. -/
def gc_inR (ρ : ℕ → ℕ) (K i k : ℕ) : HV → Prop
  | .tin j => i ≤ j ∧ j < i + k
  | .tout j => i ≤ j ∧ j < i + k
  | .sep j p => (i ≤ j ∧ j < i + k) ∧ p ≤ K
  | .va j p => (i ≤ j ∧ j < i + k) ∧ p < K
  | .vb j p => (i ≤ j ∧ j < i + k) ∧ p < K
  | .ci p => (i ≤ ρ p ∧ ρ p < i + k) ∧ p < K
  | .cm p => (i ≤ ρ p ∧ ρ p < i + k) ∧ p < K
  | .co p => (i ≤ ρ p ∧ ρ p < i + k) ∧ p < K
  | _ => False

theorem gc_det_mem (ρ : ℕ → ℕ) (i q : ℕ) (v : HV) : v ∈ gc_det ρ i q ↔ gc_inD ρ i q v := by
  unfold gc_det
  split_ifs with h
  · cases v <;> simp [gc_inD] <;> rintro rfl <;> exact h
  · cases v <;> simp [gc_inD] <;> rintro rfl <;> exact h

theorem gc_inF_zero (ρ : ℕ → ℕ) (i q : ℕ) (v : HV) : ¬ gc_inF ρ i q 0 v := by
  cases v <;> simp [gc_inF]

theorem gc_inF_succ (ρ : ℕ → ℕ) (i q k : ℕ) (v : HV) :
    gc_inF ρ i q (k + 1) v ↔
      (v = HV.va i q ∨ gc_inD ρ i q v ∨ v = HV.vb i q ∨ v = HV.sep i (q + 1)) ∨
        gc_inF ρ i (q + 1) k v := by
  cases v <;> simp [gc_inF, gc_inD] <;> omega

theorem gc_inB_zero (ρ : ℕ → ℕ) (i : ℕ) (v : HV) : ¬ gc_inB ρ i 0 v := by
  cases v <;> simp [gc_inB]

theorem gc_inB_succ (ρ : ℕ → ℕ) (i k : ℕ) (v : HV) :
    gc_inB ρ i (k + 1) v ↔
      (v = HV.vb i k ∨ gc_inD ρ i k v ∨ v = HV.va i k ∨ v = HV.sep i k) ∨
        gc_inB ρ i k v := by
  cases v <;> simp [gc_inB, gc_inD] <;> omega

theorem gc_inR_zero (ρ : ℕ → ℕ) (K i : ℕ) (v : HV) : ¬ gc_inR ρ K i 0 v := by
  cases v <;> simp [gc_inR]

theorem gc_inR_succ_fwd (ρ : ℕ → ℕ) (K i k : ℕ) (v : HV) :
    gc_inR ρ K i (k + 1) v ↔
      (v = HV.tin i ∨ v = HV.sep i 0 ∨ gc_inF ρ i 0 K v ∨ v = HV.tout i) ∨
        gc_inR ρ K (i + 1) k v := by
  cases v <;> simp [gc_inR, gc_inF] <;> omega

theorem gc_inR_succ_bwd (ρ : ℕ → ℕ) (K i k : ℕ) (v : HV) :
    gc_inR ρ K i (k + 1) v ↔
      (v = HV.tin i ∨ v = HV.sep i K ∨ gc_inB ρ i K v ∨ v = HV.tout i) ∨
        gc_inR ρ K (i + 1) k v := by
  cases v <;> simp [gc_inR, gc_inB] <;> omega

theorem gc_inR_not_inF (ρ : ℕ → ℕ) (K i k : ℕ) (v : HV) (h : gc_inR ρ K (i + 1) k v) :
    ¬ gc_inF ρ i 0 K v := by
  cases v <;> simp [gc_inR, gc_inF] at h ⊢ <;> omega

theorem gc_inR_not_inB (ρ : ℕ → ℕ) (K i k : ℕ) (v : HV) (h : gc_inR ρ K (i + 1) k v) :
    ¬ gc_inB ρ i K v := by
  cases v <;> simp [gc_inR, gc_inB] at h ⊢ <;> omega

theorem gc_fwd_mem (ρ : ℕ → ℕ) (i : ℕ) (v : HV) :
    ∀ k q t, v ∈ gc_fwd ρ i q k t ↔ v ∈ t ∨ gc_inF ρ i q k v
  | 0, q, t => by simp [gc_fwd, gc_inF_zero]
  | k + 1, q, t => by
    rw [gc_fwd_succ, gc_inF_succ]
    simp only [List.mem_cons, List.mem_append, gc_det_mem, gc_fwd_mem ρ i v k (q + 1) t]
    tauto

theorem gc_bwd_mem (ρ : ℕ → ℕ) (i : ℕ) (v : HV) :
    ∀ k t, v ∈ gc_bwd ρ i k t ↔ v ∈ t ∨ gc_inB ρ i k v
  | 0, t => by simp [gc_bwd, gc_inB_zero]
  | k + 1, t => by
    rw [gc_bwd_succ, gc_inB_succ]
    simp only [List.mem_cons, List.mem_append, gc_det_mem, gc_bwd_mem ρ i v k t]
    tauto

theorem gc_rows_mem (d : ℕ → Bool) (ρ : ℕ → ℕ) (K : ℕ) (v : HV) :
    ∀ k i t, v ∈ gc_rows d ρ K i k t ↔ v ∈ t ∨ gc_inR ρ K i k v
  | 0, i, t => by simp [gc_rows, gc_inR_zero]
  | k + 1, i, t => by
    rw [gc_rows_succ]
    by_cases hd : d i = true
    · rw [ite_eq_left hd, gc_inR_succ_fwd]
      simp only [List.mem_cons, gc_fwd_mem, gc_rows_mem d ρ K v k (i + 1) t]
      tauto
    · rw [ite_eq_right hd, gc_inR_succ_bwd]
      simp only [List.mem_cons, gc_bwd_mem, gc_rows_mem d ρ K v k (i + 1) t]
      tauto

/-! #### No repetition -/

theorem gc_fwd_nodup (ρ : ℕ → ℕ) (i : ℕ) :
    ∀ k q t, t.Nodup → (∀ v ∈ t, ¬ gc_inF ρ i q k v) → (gc_fwd ρ i q k t).Nodup
  | 0, _, _, h, _ => h
  | k + 1, q, t, h, hd => by
    have ih := gc_fwd_nodup ρ i k (q + 1) t h
      (fun v hv hin => hd v hv ((gc_inF_succ ρ i q k v).2 (Or.inr hin)))
    have h1 : HV.va i q ∉ t := fun hv => hd _ hv (by simp [gc_inF])
    have h2 : HV.vb i q ∉ t := fun hv => hd _ hv (by simp [gc_inF])
    have h3 : HV.sep i (q + 1) ∉ t := fun hv => hd _ hv (by simp [gc_inF])
    rw [gc_fwd_succ]
    by_cases hρ : ρ q = i
    · have h4 : HV.ci q ∉ t := fun hv => hd _ hv (by simp [gc_inF, hρ])
      have h5 : HV.cm q ∉ t := fun hv => hd _ hv (by simp [gc_inF, hρ])
      have h6 : HV.co q ∉ t := fun hv => hd _ hv (by simp [gc_inF, hρ])
      simp [gc_det, hρ, gc_fwd_mem, gc_inF, ih, h1, h2, h3, h4, h5, h6]
    · simp [gc_det, hρ, gc_fwd_mem, gc_inF, ih, h1, h2, h3]

theorem gc_bwd_nodup (ρ : ℕ → ℕ) (i : ℕ) :
    ∀ k t, t.Nodup → (∀ v ∈ t, ¬ gc_inB ρ i k v) → (gc_bwd ρ i k t).Nodup
  | 0, _, h, _ => h
  | k + 1, t, h, hd => by
    have ih := gc_bwd_nodup ρ i k t h
      (fun v hv hin => hd v hv ((gc_inB_succ ρ i k v).2 (Or.inr hin)))
    have h1 : HV.va i k ∉ t := fun hv => hd _ hv (by simp [gc_inB])
    have h2 : HV.vb i k ∉ t := fun hv => hd _ hv (by simp [gc_inB])
    have h3 : HV.sep i k ∉ t := fun hv => hd _ hv (by simp [gc_inB])
    rw [gc_bwd_succ]
    by_cases hρ : ρ k = i
    · have h4 : HV.ci k ∉ t := fun hv => hd _ hv (by simp [gc_inB, hρ])
      have h5 : HV.cm k ∉ t := fun hv => hd _ hv (by simp [gc_inB, hρ])
      have h6 : HV.co k ∉ t := fun hv => hd _ hv (by simp [gc_inB, hρ])
      simp [gc_det, hρ, gc_bwd_mem, gc_inB, ih, h1, h2, h3, h4, h5, h6]
    · simp [gc_det, hρ, gc_bwd_mem, gc_inB, ih, h1, h2, h3]

theorem gc_rows_nodup (d : ℕ → Bool) (ρ : ℕ → ℕ) (K : ℕ) :
    ∀ k i t, t.Nodup → (∀ v ∈ t, ¬ gc_inR ρ K i k v) → (gc_rows d ρ K i k t).Nodup
  | 0, _, _, h, _ => h
  | k + 1, i, t, h, hd => by
    have ih := gc_rows_nodup d ρ K k (i + 1) t h
      (fun v hv hin => hd v hv ((gc_inR_succ_fwd ρ K i k v).2 (Or.inr hin)))
    have h1 : HV.tin i ∉ t := fun hv => hd _ hv (by simp [gc_inR])
    have h2 : HV.tout i ∉ t := fun hv => hd _ hv (by simp [gc_inR])
    have h3 : (HV.tout i :: gc_rows d ρ K (i + 1) k t).Nodup :=
      List.nodup_cons.2 ⟨by simp [gc_rows_mem, gc_inR, h2], ih⟩
    rw [gc_rows_succ]
    by_cases hdi : d i = true
    · rw [ite_eq_left hdi]
      have h4 : HV.sep i 0 ∉ t := fun hv => hd _ hv (by simp [gc_inR])
      have h5 : (gc_fwd ρ i 0 K (HV.tout i :: gc_rows d ρ K (i + 1) k t)).Nodup := by
        refine gc_fwd_nodup ρ i K 0 _ h3 (fun v hv hin => ?_)
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hin
        · rcases (gc_rows_mem d ρ K v k (i + 1) t).1 hv with hv | hv
          · exact hd v hv ((gc_inR_succ_fwd ρ K i k v).2 (Or.inl (Or.inr (Or.inr (Or.inl hin)))))
          · exact gc_inR_not_inF ρ K i k v hv hin
      simp [gc_fwd_mem, gc_rows_mem, gc_inF, gc_inR, h1, h4, h5]
    · rw [ite_eq_right hdi]
      have h4 : HV.sep i K ∉ t := fun hv => hd _ hv (by simp [gc_inR])
      have h5 : (gc_bwd ρ i K (HV.tout i :: gc_rows d ρ K (i + 1) k t)).Nodup := by
        refine gc_bwd_nodup ρ i K _ h3 (fun v hv hin => ?_)
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hin
        · rcases (gc_rows_mem d ρ K v k (i + 1) t).1 hv with hv | hv
          · exact hd v hv ((gc_inR_succ_bwd ρ K i k v).2 (Or.inl (Or.inr (Or.inr (Or.inl hin)))))
          · exact gc_inR_not_inB ρ K i k v hv hin
      simp [gc_bwd_mem, gc_rows_mem, gc_inB, gc_inR, h1, h4, h5]

/-! #### The cycle -/

/-- A satisfying assignment `d` gives a Hamiltonian cycle of the graph. -/
theorem gad_complete (L K : ℕ) (P N : ℕ → ℕ → Prop) (d : ℕ → Bool)
    (h : ∀ q < K, ∃ i < L, (d i = true ∧ P i q) ∨ (d i = false ∧ N i q)) :
    ∃ l : List HV, HamList (GArc L K P N) (GValid L K) l := by
  choose! ρ hρL hρ using h
  refine ⟨HV.h1 :: HV.h2 :: gc_rows d ρ K 0 L [HV.h0], ?_, fun v => ?_, ?_⟩
  · have h1 : (gc_rows d ρ K 0 L [HV.h0]).Nodup :=
      gc_rows_nodup d ρ K L 0 _ (List.nodup_singleton _) (by simp [gc_inR])
    simp [gc_rows_mem, gc_inR, h1]
  · simp only [List.mem_cons, gc_rows_mem]
    cases v with
    | ci q =>
      have hq := hρL q
      simp [gc_inR, GValid]
      omega
    | cm q =>
      have hq := hρL q
      simp [gc_inR, GValid]
      omega
    | co q =>
      have hq := hρL q
      simp [gc_inR, GValid]
      omega
    | _ => simp [gc_inR, GValid]
  · rw [Cycle.chain_coe_cons, List.cons_append, gc_rows_append]
    refine List.isChain_cons_cons.2 ⟨.h12, gc_rows_chain hρ _ (fun j hj => ?_) L 0 HV.h2
      (by omega) (fun hL => .h2t hL) (fun hL => ?_)⟩
    · exact List.isChain_cons_cons.2 ⟨.th j hj, List.isChain_cons_cons.2
        ⟨.h01, List.isChain_singleton _⟩⟩
    · exact List.isChain_cons_cons.2 ⟨.h20 hL, List.isChain_cons_cons.2
        ⟨.h01, List.isChain_singleton _⟩⟩

end DHam

end

/-! ## Part 5. The numbering of the vertices and the arc list of a formula -/

section

open Turing Computability

namespace DHam

open CnfS ISet Clq

/-! ### The numbering of the vertices is a bijection

With `K` clauses, every block has `3 (K + 1)` numbers. The block `0` holds
the clause paths (`ci q`, `cm q`, `co q` at the offsets `3 q`, `3 q + 1`,
`3 q + 2`) and the hub path (offsets `3 K`, `3 K + 1`, `3 K + 2`); the block
`i + 1` holds the row `i`: `tin i` at the offset `0`, `sep i q`, `va i q`,
`vb i q` at the offsets `3 q + 1`, `3 q + 2`, `3 q + 3`, and `tout i` at the
offset `3 K + 2`. -/

/-- The block of a vertex: `0` for the hub path and the clause paths,
`i + 1` for the row `i`. -/
def gn_blk : HV → ℕ
  | .h0 => 0
  | .h1 => 0
  | .h2 => 0
  | .ci _ => 0
  | .cm _ => 0
  | .co _ => 0
  | .tin i => i + 1
  | .sep i _ => i + 1
  | .va i _ => i + 1
  | .vb i _ => i + 1
  | .tout i => i + 1

/-- The offset of a vertex in its block. -/
def gn_off (K : ℕ) : HV → ℕ
  | .h0 => 3 * K
  | .h1 => 3 * K + 1
  | .h2 => 3 * K + 2
  | .ci q => 3 * q
  | .cm q => 3 * q + 1
  | .co q => 3 * q + 2
  | .tin _ => 0
  | .sep _ q => 3 * q + 1
  | .va _ q => 3 * q + 2
  | .vb _ q => 3 * q + 3
  | .tout _ => 3 * K + 2

/-- The number of a vertex is given by its block and its offset. -/
theorem gn_num (K : ℕ) (a : HV) : gnum K a = 3 * (K + 1) * gn_blk a + gn_off K a := by
  cases a <;> simp only [gnum, gn_blk, gn_off] <;> omega

theorem gn_off_lt {L K : ℕ} {a : HV} (h : GValid L K a) : gn_off K a < 3 * (K + 1) := by
  cases a <;> simp only [GValid, gn_off] at * <;> omega

theorem gn_blk_le {L K : ℕ} {a : HV} (h : GValid L K a) : gn_blk a ≤ L := by
  cases a <;> simp only [GValid, gn_blk] at * <;> omega

/-- Block and offset are determined by the number. -/
theorem gn_blk_off {D b1 o1 b2 o2 : ℕ} (h1 : o1 < D) (h2 : o2 < D)
    (h : D * b1 + o1 = D * b2 + o2) : b1 = b2 ∧ o1 = o2 := by
  have hD : 0 < D := by omega
  have e1 : (D * b1 + o1) / D = b1 := by
    rw [Nat.mul_add_div hD, Nat.div_eq_of_lt h1, Nat.add_zero]
  have e2 : (D * b2 + o2) / D = b2 := by
    rw [Nat.mul_add_div hD, Nat.div_eq_of_lt h2, Nat.add_zero]
  have hb : b1 = b2 := by rw [← e1, ← e2, h]
  subst hb
  exact ⟨rfl, by omega⟩

/-- Arcs join vertices that exist. -/
theorem garc_valid {L K : ℕ} {P N : ℕ → ℕ → Prop} {a b : HV} (h : GArc L K P N a b) :
    GValid L K a ∧ GValid L K b := by
  cases h <;> simp only [GValid, true_and, and_true] <;> omega

/-- The number of a vertex is below the number `3 (K + 1) (L + 1)` of
vertices. -/
theorem gnum_lt {L K : ℕ} {a : HV} (h : GValid L K a) : gnum K a < 3 * (K + 1) * (L + 1) := by
  rw [gn_num]
  have h1 := gn_off_lt h
  have h2 := gn_blk_le h
  calc 3 * (K + 1) * gn_blk a + gn_off K a
      < 3 * (K + 1) * gn_blk a + 3 * (K + 1) := by omega
    _ = 3 * (K + 1) * (gn_blk a + 1) := by ring
    _ ≤ 3 * (K + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)

/-- Different vertices have different numbers. -/
theorem gnum_inj {L K : ℕ} {a b : HV} (ha : GValid L K a) (hb : GValid L K b)
    (h : gnum K a = gnum K b) : a = b := by
  rw [gn_num, gn_num] at h
  obtain ⟨h1, h2⟩ := gn_blk_off (gn_off_lt ha) (gn_off_lt hb) h
  cases a <;> cases b <;>
    simp only [gn_blk, gn_off, GValid, HV.ci.injEq, HV.cm.injEq, HV.co.injEq, HV.tin.injEq,
      HV.sep.injEq, HV.va.injEq, HV.vb.injEq, HV.tout.injEq, reduceCtorEq] at h1 h2 ha hb ⊢ <;>
    omega

theorem gn_surj_zero {K p : ℕ} (hp : p < 3 * (K + 1)) (L : ℕ) :
    ∃ a, GValid L K a ∧ gnum K a = p := by
  by_cases hq : p / 3 < K
  · have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · exact ⟨.ci (p / 3), hq, by simp only [gnum]; omega⟩
    · exact ⟨.cm (p / 3), hq, by simp only [gnum]; omega⟩
    · exact ⟨.co (p / 3), hq, by simp only [gnum]; omega⟩
  · have h3 : p = 3 * K ∨ p = 3 * K + 1 ∨ p = 3 * K + 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · exact ⟨.h0, trivial, rfl⟩
    · exact ⟨.h1, trivial, rfl⟩
    · exact ⟨.h2, trivial, rfl⟩

theorem gn_surj_succ {L K p i : ℕ} (hp : p < 3 * (K + 1)) (hi : i < L) :
    ∃ a, GValid L K a ∧ gnum K a = 3 * (K + 1) * (i + 1) + p := by
  by_cases h0 : p = 0
  · subst h0
    exact ⟨.tin i, hi, rfl⟩
  · by_cases h1 : p = 3 * K + 2
    · subst h1
      exact ⟨.tout i, hi, rfl⟩
    · have h3 : (p - 1) % 3 = 0 ∨ (p - 1) % 3 = 1 ∨ (p - 1) % 3 = 2 := by omega
      rcases h3 with h3 | h3 | h3
      · have hq : (p - 1) / 3 ≤ K := by omega
        exact ⟨.sep i ((p - 1) / 3), And.intro hi hq, by simp only [gnum]; omega⟩
      · have hq : (p - 1) / 3 < K := by omega
        exact ⟨.va i ((p - 1) / 3), And.intro hi hq, by simp only [gnum]; omega⟩
      · have hq : (p - 1) / 3 < K := by omega
        exact ⟨.vb i ((p - 1) / 3), And.intro hi hq, by simp only [gnum]; omega⟩

/-- Every number below `3 (K + 1) (L + 1)` is the number of a vertex. -/
theorem gnum_surj {L K u : ℕ} (h : u < 3 * (K + 1) * (L + 1)) :
    ∃ a, GValid L K a ∧ gnum K a = u := by
  have hD : 0 < 3 * (K + 1) := by omega
  have hp : u % (3 * (K + 1)) < 3 * (K + 1) := Nat.mod_lt _ hD
  have hy : u / (3 * (K + 1)) < L + 1 := by
    rw [Nat.div_lt_iff_lt_mul hD, Nat.mul_comm (L + 1)]
    exact h
  have hu : 3 * (K + 1) * (u / (3 * (K + 1))) + u % (3 * (K + 1)) = u := Nat.div_add_mod u _
  generalize u / (3 * (K + 1)) = y at hy hu
  generalize u % (3 * (K + 1)) = p at hp hu
  subst hu
  cases y with
  | zero =>
    obtain ⟨a, ha, he⟩ := gn_surj_zero hp L
    exact ⟨a, ha, by rw [he]; omega⟩
  | succ i => exact gn_surj_succ hp (by omega)

/-! ### Occurrences, and satisfiability as a choice of directions -/

/-- `hcOcc s i c` decides whether the literal `(s, i)` occurs in `c`. -/
theorem hcOcc_iff (s : Bool) (i : ℕ) (c : Clause) : hcOcc s i c = true ↔ (s, i) ∈ c := by
  unfold hcOcc
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨s2, i2⟩, hl, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hl
  · intro h
    exact ⟨(s, i), h, by simp only [decide_true, BEq.rfl, Bool.and_self]⟩

/-- A formula whose variables are below `L` is satisfiable if and only if
the rows `i < L` can be given directions `d i` such that every clause
contains a variable `i < L` positively with `d i = true` or negatively with
`d i = false`. -/
theorem sat_iff_dir (L : ℕ) (f : Cnf) (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L) :
    Satisfiable f ↔ ∃ d : ℕ → Bool, ∀ q < f.length, ∃ i < L,
      (d i = true ∧ hcPos f i q) ∨ (d i = false ∧ hcNeg f i q) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun q hq => ?_⟩
    have hc : f[q] ∈ f := List.getElem_mem hq
    have h1 : clauseEval σ f[q] = true := List.all_eq_true.mp hσ _ hc
    obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp h1
    have hle2 : σ l.2 = l.1 := by simpa only [litEval, beq_iff_eq] using hle
    refine ⟨l.2, hv _ hc l hl, ?_⟩
    obtain ⟨s, i⟩ := l
    cases s
    · exact Or.inr ⟨hle2, f[q], List.getElem?_eq_getElem hq, hl⟩
    · exact Or.inl ⟨hle2, f[q], List.getElem?_eq_getElem hq, hl⟩
  · rintro ⟨d, hd⟩
    refine ⟨d, List.all_eq_true.mpr fun c hc => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨i, -, h⟩ := hd q hq
    refine List.any_eq_true.mpr ?_
    rcases h with ⟨hdi, c2, hc2, hm⟩ | ⟨hdi, c2, hc2, hm⟩
    · rw [List.getElem?_eq_getElem hq, Option.some.injEq] at hc2
      subst hc2
      exact ⟨(true, i), hm, by simp only [litEval, hdi, BEq.rfl]⟩
    · rw [List.getElem?_eq_getElem hq, Option.some.injEq] at hc2
      subst hc2
      exact ⟨(false, i), hm, by simp only [litEval, hdi, BEq.rfl]⟩

/-! ### The arc list is the image of the arc relation

First the members of the parts of the arc list (`gn_mem_…`), then every
listed pair is the image of an arc (`gn_…_img`), then the image of every arc
is listed (`gn_…_sub`, `gn_arc_mem`). -/

theorem gn_mem_E (L : ℕ) (f : Cnf) (e : ℕ × ℕ) :
    e ∈ hcE L f ↔ e ∈ hcCl f.length ∨ e ∈ hcHub L f.length ∨ ∃ i < L, e ∈ hcRow L f i := by
  simp only [hcE, List.mem_append, List.mem_flatMap, List.mem_range]

theorem gn_mem_cl (K : ℕ) (e : ℕ × ℕ) :
    e ∈ hcCl K ↔ ∃ q < K, e = (3 * q, 3 * q + 1) ∨ e = (3 * q + 1, 3 * q + 2) := by
  simp only [hcCl, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]

theorem gn_mem_hub (L K : ℕ) (e : ℕ × ℕ) :
    e ∈ hcHub L K ↔ e = (3 * K, 3 * K + 1) ∨ e = (3 * K + 1, 3 * K + 2) ∨
      e = (3 * K + 2, if L = 0 then 3 * K else 3 * K + 3) := by
  simp only [hcHub, List.mem_cons, List.not_mem_nil, or_false]

theorem gn_mem_slot (B q : ℕ) (pos neg : Bool) (e : ℕ × ℕ) :
    e ∈ hcSlot B q pos neg ↔
      e = (B + 3 * q + 1, B + 3 * q + 2) ∨ e = (B + 3 * q + 2, B + 3 * q + 1) ∨
      e = (B + 3 * q + 2, B + 3 * q + 3) ∨ e = (B + 3 * q + 3, B + 3 * q + 2) ∨
      e = (B + 3 * q + 3, B + 3 * q + 4) ∨ e = (B + 3 * q + 4, B + 3 * q + 3) ∨
      (pos = true ∧ (e = (B + 3 * q + 2, 3 * q) ∨ e = (3 * q + 2, B + 3 * q + 3))) ∨
      (neg = true ∧ (e = (B + 3 * q + 3, 3 * q) ∨ e = (3 * q + 2, B + 3 * q + 2))) := by
  unfold hcSlot
  cases pos <;> cases neg <;>
    simp only [↓reduceIte, Bool.false_eq_true, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, false_and, true_and, false_or, or_assoc]

theorem gn_mem_slots (B i : ℕ) (e : ℕ × ℕ) (f : Cnf) (q : ℕ) :
    e ∈ hcSlots B i q f ↔ ∃ j c, f[j]? = some c ∧
      e ∈ hcSlot B (q + j) (hcOcc true i c) (hcOcc false i c) := by
  induction f generalizing q with
  | nil =>
    simp only [hcSlots, List.not_mem_nil, List.getElem?_nil, reduceCtorEq, false_and,
      exists_false]
  | cons c f ih =>
    simp only [hcSlots, List.mem_append, ih]
    constructor
    · rintro (h | ⟨j, c2, hj, h⟩)
      · exact ⟨0, c, rfl, h⟩
      · exact ⟨j + 1, c2, hj, by rwa [Nat.add_assoc, Nat.add_comm 1 j] at h⟩
    · rintro ⟨j, c2, hj, h⟩
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact Or.inl h
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        exact Or.inr ⟨j, c2, hj, by rwa [Nat.add_assoc, Nat.add_comm 1 j]⟩

theorem gn_mem_row (L : ℕ) (f : Cnf) (i : ℕ) (e : ℕ × ℕ) :
    e ∈ hcRow L f i ↔
      e = (3 * (f.length + 1) * (i + 1), 3 * (f.length + 1) * (i + 1) + 1) ∨
      e ∈ hcSlots (3 * (f.length + 1) * (i + 1)) i 0 f ∨
      e = (3 * (f.length + 1) * (i + 1), 3 * (f.length + 1) * (i + 1) + 3 * f.length + 1) ∨
      e = (3 * (f.length + 1) * (i + 1) + 1,
        3 * (f.length + 1) * (i + 1) + 3 * f.length + 2) ∨
      e = (3 * (f.length + 1) * (i + 1) + 3 * f.length + 1,
        3 * (f.length + 1) * (i + 1) + 3 * f.length + 2) ∨
      e = (3 * (f.length + 1) * (i + 1) + 3 * f.length + 2,
        if i + 1 = L then 3 * f.length
        else 3 * (f.length + 1) * (i + 1) + 3 * f.length + 3) := by
  simp only [hcRow, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]

theorem gn_tin_zero (K : ℕ) : gnum K (.tin 0) = 3 * K + 3 := by
  simp only [gnum]
  omega

theorem gn_tin_succ (K i : ℕ) :
    gnum K (.tin (i + 1)) = 3 * (K + 1) * (i + 1) + 3 * K + 3 := by
  simp only [gnum]
  ring

theorem gn_sep_succ (K i q : ℕ) :
    gnum K (.sep i (q + 1)) = 3 * (K + 1) * (i + 1) + 3 * q + 4 := by
  simp only [gnum]
  omega

/-- The pair `e` is the image of an arc of the graph of `f` with `L` rows. -/
def gn_Img (L : ℕ) (f : Cnf) (e : ℕ × ℕ) : Prop :=
  ∃ a b, GArc L f.length (hcPos f) (hcNeg f) a b ∧
    gnum f.length a = e.1 ∧ gnum f.length b = e.2

theorem gn_cl_img {L : ℕ} {f : Cnf} {e : ℕ × ℕ} (h : e ∈ hcCl f.length) : gn_Img L f e := by
  rw [gn_mem_cl] at h
  obtain ⟨q, hq, rfl | rfl⟩ := h
  · exact ⟨_, _, .cim q hq, rfl, rfl⟩
  · exact ⟨_, _, .cmo q hq, rfl, rfl⟩

theorem gn_hub_img {L : ℕ} {f : Cnf} {e : ℕ × ℕ} (h : e ∈ hcHub L f.length) :
    gn_Img L f e := by
  rw [gn_mem_hub] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨_, _, .h01, rfl, rfl⟩
  · exact ⟨_, _, .h12, rfl, rfl⟩
  · by_cases hL : L = 0
    · exact ⟨_, _, .h20 hL, rfl, by simp only [gnum, hL, ↓reduceIte]⟩
    · exact ⟨_, _, .h2t (Nat.pos_of_ne_zero hL), rfl,
        by simp only [gn_tin_zero, hL, ↓reduceIte]⟩

theorem gn_slot_img {L : ℕ} {f : Cnf} {i q : ℕ} {c : Clause} (hi : i < L)
    (hc : f[q]? = some c) {e : ℕ × ℕ}
    (h : e ∈ hcSlot (3 * (f.length + 1) * (i + 1)) q (hcOcc true i c) (hcOcc false i c)) :
    gn_Img L f e := by
  have hq : q < f.length := (List.getElem?_eq_some_iff.mp hc).1
  rw [gn_mem_slot] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hp, rfl | rfl⟩ | ⟨hn, rfl | rfl⟩
  · exact ⟨_, _, .sa i q hi hq, rfl, rfl⟩
  · exact ⟨_, _, .as i q hi hq, rfl, rfl⟩
  · exact ⟨_, _, .ab i q hi hq, rfl, rfl⟩
  · exact ⟨_, _, .ba i q hi hq, rfl, rfl⟩
  · exact ⟨_, _, .bs i q hi hq, rfl, gn_sep_succ _ i q⟩
  · exact ⟨_, _, .sb i q hi hq, gn_sep_succ _ i q, rfl⟩
  · exact ⟨_, _, .pin i q hi hq ⟨c, hc, (hcOcc_iff _ _ _).mp hp⟩, rfl, rfl⟩
  · exact ⟨_, _, .pout i q hi hq ⟨c, hc, (hcOcc_iff _ _ _).mp hp⟩, rfl, rfl⟩
  · exact ⟨_, _, .nin i q hi hq ⟨c, hc, (hcOcc_iff _ _ _).mp hn⟩, rfl, rfl⟩
  · exact ⟨_, _, .nout i q hi hq ⟨c, hc, (hcOcc_iff _ _ _).mp hn⟩, rfl, rfl⟩

theorem gn_row_img {L : ℕ} {f : Cnf} {i : ℕ} (hi : i < L) {e : ℕ × ℕ}
    (h : e ∈ hcRow L f i) : gn_Img L f e := by
  rw [gn_mem_row] at h
  rcases h with rfl | h | rfl | rfl | rfl | rfl
  · exact ⟨_, _, .tl i hi, rfl, rfl⟩
  · rw [gn_mem_slots] at h
    obtain ⟨j, c, hc, h⟩ := h
    rw [Nat.zero_add] at h
    exact gn_slot_img hi hc h
  · exact ⟨_, _, .tr i hi, rfl, rfl⟩
  · exact ⟨_, _, .lt i hi, rfl, rfl⟩
  · exact ⟨_, _, .rt i hi, rfl, rfl⟩
  · by_cases hL : i + 1 = L
    · exact ⟨_, _, .th i hL, rfl, by simp only [gnum, hL, ↓reduceIte]⟩
    · exact ⟨_, _, .tt i (by omega), rfl, by simp only [gn_tin_succ, hL, ↓reduceIte]⟩

theorem gn_cl_sub {L : ℕ} {f : Cnf} {e : ℕ × ℕ} (h : e ∈ hcCl f.length) : e ∈ hcE L f :=
  (gn_mem_E L f e).mpr (Or.inl h)

theorem gn_hub_sub {L : ℕ} {f : Cnf} {e : ℕ × ℕ} (h : e ∈ hcHub L f.length) : e ∈ hcE L f :=
  (gn_mem_E L f e).mpr (Or.inr (Or.inl h))

theorem gn_row_sub {L : ℕ} {f : Cnf} {i : ℕ} {e : ℕ × ℕ} (hi : i < L)
    (h : e ∈ hcRow L f i) : e ∈ hcE L f :=
  (gn_mem_E L f e).mpr (Or.inr (Or.inr ⟨i, hi, h⟩))

theorem gn_slot_sub {L : ℕ} {f : Cnf} {i q : ℕ} {c : Clause} (hi : i < L)
    (hc : f[q]? = some c) {e : ℕ × ℕ}
    (h : e ∈ hcSlot (3 * (f.length + 1) * (i + 1)) q (hcOcc true i c) (hcOcc false i c)) :
    e ∈ hcE L f := by
  refine gn_row_sub hi ((gn_mem_row L f i e).mpr (Or.inr (Or.inl ?_)))
  refine (gn_mem_slots _ _ _ _ _).mpr ⟨q, c, hc, ?_⟩
  rw [Nat.zero_add]
  exact h

/-- The image of an arc is in the arc list. -/
theorem gn_arc_mem {L : ℕ} {f : Cnf} {a b : HV}
    (h : GArc L f.length (hcPos f) (hcNeg f) a b) :
    (gnum f.length a, gnum f.length b) ∈ hcE L f := by
  cases h with
  | h01 => exact gn_hub_sub ((gn_mem_hub _ _ _).mpr (Or.inl rfl))
  | h12 => exact gn_hub_sub ((gn_mem_hub _ _ _).mpr (Or.inr (Or.inl rfl)))
  | h2t h =>
    have hL : L ≠ 0 := Nat.ne_of_gt h
    refine gn_hub_sub ((gn_mem_hub _ _ _).mpr (Or.inr (Or.inr ?_)))
    rw [gn_tin_zero]
    simp only [gnum, hL, ↓reduceIte]
  | h20 h =>
    refine gn_hub_sub ((gn_mem_hub _ _ _).mpr (Or.inr (Or.inr ?_)))
    simp only [gnum, h, ↓reduceIte]
  | cim q hq => exact gn_cl_sub ((gn_mem_cl _ _).mpr ⟨q, hq, Or.inl rfl⟩)
  | cmo q hq => exact gn_cl_sub ((gn_mem_cl _ _).mpr ⟨q, hq, Or.inr rfl⟩)
  | tl i hi => exact gn_row_sub hi ((gn_mem_row _ _ _ _).mpr (Or.inl rfl))
  | tr i hi =>
    exact gn_row_sub hi ((gn_mem_row _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  | lt i hi =>
    exact gn_row_sub hi ((gn_mem_row _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | rt i hi =>
    exact gn_row_sub hi
      ((gn_mem_row _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | tt i hi =>
    have hL : i + 1 ≠ L := Nat.ne_of_lt hi
    refine gn_row_sub (Nat.lt_of_succ_lt hi)
      ((gn_mem_row _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
    rw [gn_tin_succ]
    simp only [gnum, hL, ↓reduceIte]
  | th i hi =>
    refine gn_row_sub (Nat.lt_of_succ_le (Nat.le_of_eq hi))
      ((gn_mem_row _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
    simp only [gnum, hi, ↓reduceIte]
  | sa i q hi hq =>
    exact gn_slot_sub hi (List.getElem?_eq_getElem hq)
      ((gn_mem_slot _ _ _ _ _).mpr (Or.inl rfl))
  | as i q hi hq =>
    exact gn_slot_sub hi (List.getElem?_eq_getElem hq)
      ((gn_mem_slot _ _ _ _ _).mpr (Or.inr (Or.inl rfl)))
  | ab i q hi hq =>
    exact gn_slot_sub hi (List.getElem?_eq_getElem hq)
      ((gn_mem_slot _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  | ba i q hi hq =>
    exact gn_slot_sub hi (List.getElem?_eq_getElem hq)
      ((gn_mem_slot _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | bs i q hi hq =>
    rw [gn_sep_succ]
    exact gn_slot_sub hi (List.getElem?_eq_getElem hq)
      ((gn_mem_slot _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | sb i q hi hq =>
    rw [gn_sep_succ]
    exact gn_slot_sub hi (List.getElem?_eq_getElem hq)
      ((gn_mem_slot _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | pin i q hi hq h =>
    obtain ⟨c, hc, hm⟩ := h
    exact gn_slot_sub hi hc ((gn_mem_slot _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨(hcOcc_iff _ _ _).mpr hm, Or.inl rfl⟩))))))))
  | pout i q hi hq h =>
    obtain ⟨c, hc, hm⟩ := h
    exact gn_slot_sub hi hc ((gn_mem_slot _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨(hcOcc_iff _ _ _).mpr hm, Or.inr rfl⟩))))))))
  | nin i q hi hq h =>
    obtain ⟨c, hc, hm⟩ := h
    exact gn_slot_sub hi hc ((gn_mem_slot _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨(hcOcc_iff _ _ _).mpr hm, Or.inl rfl⟩))))))))
  | nout i q hi hq h =>
    obtain ⟨c, hc, hm⟩ := h
    exact gn_slot_sub hi hc ((gn_mem_slot _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨(hcOcc_iff _ _ _).mpr hm, Or.inr rfl⟩))))))))

/-- The arc list of the graph of `f` with `L` rows consists exactly of the
pairs of numbers of the arcs of the abstract graph with `L` rows, `f.length`
clauses and the occurrence relations of `f`. -/
theorem mem_hcE (L : ℕ) (f : Cnf) (u v : ℕ) :
    (u, v) ∈ hcE L f ↔ ∃ a b, GArc L f.length (hcPos f) (hcNeg f) a b ∧
      gnum f.length a = u ∧ gnum f.length b = v := by
  constructor
  · intro h
    rcases (gn_mem_E L f (u, v)).mp h with h | h | ⟨i, hi, h⟩
    · exact gn_cl_img h
    · exact gn_hub_img h
    · exact gn_row_img hi h
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact gn_arc_mem h

end DHam

end

/-! ## Part 6. The certificate and the acceptance predicate of the verifier (no machines) -/

section

open Turing Computability

namespace DHam

open CnfS ISet Clq

/-! ### The certificate code -/

/-- A run of `v` units closed by `false` adds `v` to the counter and emits it. -/
theorem vq_certAux_run (v k : ℕ) (c : List Bool) :
    certAux k (List.replicate v true ++ false :: c) = (k + v) :: certAux 0 c := by
  induction v generalizing k with
  | zero => rfl
  | succ v ih =>
    show certAux (k + 1) (List.replicate v true ++ false :: c) = _
    rw [ih, Nat.add_assoc, Nat.add_comm 1 v]

theorem vq_encCert_cons (v : ℕ) (l : List ℕ) :
    encCert (v :: l) = List.replicate v true ++ false :: encCert l := by
  simp only [encCert, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- Decoding the certificate of a list of numbers gives the list back. -/
theorem certList_encCert (l : List ℕ) : certList (encCert l) = l := by
  show certAux 0 (encCert l) = l
  induction l with
  | nil => rfl
  | cons v l ih => rw [vq_encCert_cons, vq_certAux_run, ih, Nat.zero_add]

/-- The certificate of a list of numbers below `n` has at most `n` bits per entry. -/
theorem encCert_length_le (l : List ℕ) (n : ℕ) (h : ∀ v ∈ l, v < n) :
    (encCert l).length ≤ l.length * n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons v l ih =>
    have h1 := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h2 := h v List.mem_cons_self
    rw [vq_encCert_cons, List.length_append, List.length_replicate, List.length_cons,
      List.length_cons, Nat.succ_mul]
    omega

/-! ### Cyclic chains and the pairs of cyclically adjacent entries -/

/-- A chain, as a statement on the pairs of adjacent entries. -/
theorem vq_isChain_zip {α : Type} (r : α → α → Prop) (a : α) (m : List α) :
    List.IsChain r (a :: m) ↔ ∀ p ∈ (a :: m).zip m, r p.1 p.2 := by
  induction m generalizing a with
  | nil =>
    simp only [List.IsChain.singleton, List.zip_nil_right, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true]
  | cons b m ih =>
    rw [List.isChain_cons_cons, ih b, List.zip_cons_cons]
    simp only [List.mem_cons, forall_eq_or_imp]

/-- Zipping stops at the shorter list. -/
theorem vq_zip_snoc {α : Type} (a b : α) (l : List α) :
    (a :: (l ++ [b])).zip (l ++ [b]) = (a :: l).zip (l ++ [b]) := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih =>
    show (a, c) :: (c :: (l ++ [b])).zip (l ++ [b]) = (a, c) :: (c :: l).zip (l ++ [b])
    rw [ih]

/-- A cyclic chain, as a statement on the pairs of cyclically adjacent entries. -/
theorem vq_chain_iff (r : ℕ → ℕ → Prop) (vs : List ℕ) :
    Cycle.Chain r (vs : Cycle ℕ) ↔ ∀ p ∈ cycPairs vs, r p.1 p.2 := by
  cases vs with
  | nil =>
    simp only [Cycle.coe_nil, Cycle.Chain.nil, cycPairs, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true]
  | cons a l =>
    rw [Cycle.chain_coe_cons, vq_isChain_zip, vq_zip_snoc]
    rfl

/-- Both entries of a pair of cyclically adjacent entries are entries. -/
theorem vq_mem_cycPairs (vs : List ℕ) (i j : ℕ) (h : (i, j) ∈ cycPairs vs) :
    i ∈ vs ∧ j ∈ vs := by
  cases vs with
  | nil => exact absurd h List.not_mem_nil
  | cons a l =>
    have h1 : i ∈ a :: l ∧ j ∈ l ++ [a] := List.of_mem_zip h
    refine ⟨h1.1, ?_⟩
    rcases List.mem_append.1 h1.2 with h2 | h2
    · exact List.mem_cons_of_mem _ h2
    · rw [List.mem_singleton.1 h2]
      exact List.mem_cons_self

/-! ### The acceptance predicate -/

theorem vq_accB_iff_err (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) :
    accB E n vs = true ↔ ∀ j ≤ n, ∀ i ≤ n, errAt E n vs i j = false := by
  simp only [accB, List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true']

/-- No error at a copy `(j, i)` with `i ≠ n`. -/
theorem vq_errAt_ne (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) (i j : ℕ) (hi : i ≠ n) :
    errAt E n vs i j = false ↔
      vs.count i = 1 ∧ ((i, j) ∈ cycPairs vs → (i, j) ∈ E) := by
  simp only [errAt, hi, ↓reduceIte, ne_eq, decide_not, Bool.or_eq_false_iff,
    Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq, Bool.and_eq_false_imp]

/-- No error at a copy `(j, n)`. -/
theorem vq_errAt_eq (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) (j : ℕ) :
    errAt E n vs n j = false ↔
      (vs.count n = 0 ∧ ∀ v ∈ vs, ¬ n < v) ∧ ((n, j) ∈ cycPairs vs → (n, j) ∈ E) := by
  simp only [errAt, ↓reduceIte, ne_eq, decide_not, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
    Bool.not_false, decide_eq_true_eq, List.any_eq_false, not_lt, Bool.and_eq_false_imp]

/-- The acceptance predicate of the verifier holds exactly for the lists of
vertices that are Hamiltonian cycles. -/
theorem accB_iff (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) :
    accB E n vs = true ↔ HamList (fun u v => (u, v) ∈ E) (fun v => v < n) vs := by
  rw [vq_accB_iff_err]
  constructor
  · intro h
    have ha : ∀ i < n, vs.count i = 1 := fun i hi =>
      ((vq_errAt_ne E n vs i 0 hi.ne).1 (h 0 (Nat.zero_le n) i hi.le)).1
    have hb : vs.count n = 0 ∧ ∀ v ∈ vs, ¬ n < v :=
      ((vq_errAt_eq E n vs 0).1 (h 0 (Nat.zero_le n) n le_rfl)).1
    have hlt : ∀ v ∈ vs, v < n := by
      intro v hv
      have h1 := hb.2 v hv
      have h2 : v ≠ n := by
        rintro rfl
        exact List.count_eq_zero.1 hb.1 hv
      omega
    refine ⟨List.nodup_iff_count_le_one.2 fun a => ?_,
      fun v => ⟨hlt v, fun hv => List.count_pos_iff.1 ?_⟩, (vq_chain_iff _ vs).2 ?_⟩
    · by_cases hm : a ∈ vs
      · rw [ha a (hlt a hm)]
      · rw [List.count_eq_zero_of_not_mem hm]
        exact Nat.zero_le 1
    · rw [ha v hv]
      exact Nat.one_pos
    · rintro ⟨i, j⟩ hp
      obtain ⟨hi, hj⟩ := vq_mem_cycPairs vs i j hp
      have hi1 := hlt i hi
      have hj1 := hlt j hj
      exact ((vq_errAt_ne E n vs i j hi1.ne).1 (h j hj1.le i hi1.le)).2 hp
  · rintro ⟨hnd, hmem, hch⟩ j _ i hi
    have hc : (i, j) ∈ cycPairs vs → (i, j) ∈ E := fun hp => (vq_chain_iff _ vs).1 hch (i, j) hp
    by_cases hin : i = n
    · subst hin
      refine (vq_errAt_eq E i vs j).2 ⟨⟨List.count_eq_zero.2 fun hm => ?_, fun v hv hlt => ?_⟩, hc⟩
      · exact Nat.lt_irrefl i ((hmem i).1 hm)
      · exact Nat.lt_asymm hlt ((hmem v).1 hv)
    · exact (vq_errAt_ne E n vs i j hin).2
        ⟨List.count_eq_one_of_mem hnd ((hmem i).2 (Nat.lt_of_le_of_ne hi hin)), hc⟩

end DHam

end

/-! ## Part 7. The verifier machine: packer, two rounds, writer -/

section

open Turing Computability

namespace DHam

open CnfS ISet Clq

/-! ### The verifier machine

`hV_spec`: the verifier `hV` (packer, two rounds, writer, scan) computes the machine-free
acceptance predicate `accB` on the decoded instance and the entries of the certificate.
`hV_computable`: it is computable in polynomial time. -/

/-! ### The packer -/

/-- A letter of the reader of `Clique.lean` as a letter of the packer, without marks. -/
def vm_lift : Lt T0 → Lt VT
  | .u => .u
  | .e t => .e (.g t)

/-- The number of units after the last `false` of a certificate. -/
def vm_rest : ℕ → List Bool → ℕ
  | k, [] => k
  | k, true :: c => vm_rest (k + 1) c
  | _, false :: c => vm_rest 0 c

/-- The runs of the arcs. -/
def vm_arcs (E : List (ℕ × ℕ)) : List (VT × ℕ) :=
  E.flatMap fun e => [(VT.g T0.ra, e.1), (VT.g T0.rb, e.2)]

/-- The runs of the entries of the certificate. -/
def vm_ents (vs : List ℕ) : List (VT × ℕ) := vs.map fun v => (VT.en, v)

/-- The runs of a pair (instance, certificate) after the first run. -/
def vm_tail (E : List (ℕ × ℕ)) (n k : ℕ) (vs : List ℕ) (r : ℕ) : List (VT × ℕ) :=
  vm_arcs E ++ ((VT.g T0.re, 0) :: (VT.g T0.rf, 0) :: (VT.g T0.rn, n) :: (VT.g T0.rg, 0) ::
    (VT.g T0.rk, k) :: (vm_ents vs ++ [(VT.fi, r)]))

/-- The packer on the certificate. -/
theorem vm_cert_run (q : Q0) (c : List Bool) :
    Universal.trRun vpδ vpFin (q, true) (c.map Sum.inr) = c.map vCert ++ [some (.e .fi)] := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    show [vCert b] ++ Universal.trRun vpδ vpFin (q, true) (c.map Sum.inr) = _
    rw [ih]
    rfl

/-- The packer on a pair: the lifted output of the reader, then the letters of the
certificate and the end letter. -/
theorem vm_pack_run (x c : List Bool) (q : Q0) :
    Universal.trRun vpδ vpFin (q, false) (x.map Sum.inl ++ c.map Sum.inr) =
      (Universal.trRun t0δ t0Fin q x).map vLift ++ (c.map vCert ++ [some (.e .fi)]) := by
  induction x generalizing q with
  | nil =>
    cases c with
    | nil => rfl
    | cons b c =>
      show ((t0Fin q).map vLift ++ [vCert b]) ++
        Universal.trRun vpδ vpFin (q, true) (c.map Sum.inr) = _
      rw [vm_cert_run, List.append_assoc]
      rfl
  | cons b x ih =>
    show (t0δ q b).2.map vLift ++
      Universal.trRun vpδ vpFin ((t0δ q b).1, false) (x.map Sum.inl ++ c.map Sum.inr) = _
    rw [ih]
    show _ = ((t0δ q b).2 ++ Universal.trRun t0δ t0Fin (t0δ q b).1 x).map vLift ++ _
    rw [List.map_append, List.append_assoc]

theorem vm_lift_letters (l : List (Option (Lt T0))) :
    (l.map vLift).filterMap id = (l.filterMap id).map vm_lift := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with _ | (_ | t)
    · exact ih
    · show Lt.u :: (l.map vLift).filterMap id = vm_lift Lt.u :: (l.filterMap id).map vm_lift
      rw [ih]
      rfl
    · show Lt.e (VT.g t) :: (l.map vLift).filterMap id =
        vm_lift (Lt.e t) :: (l.filterMap id).map vm_lift
      rw [ih]
      rfl

theorem vm_lift_marks (l : List (Option (Lt T0))) :
    (l.map vLift).countP Option.isNone = l.countP Option.isNone := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with _ | (_ | t) <;> simp [vLift, ih]

theorem vm_lift_wd (R : List (T0 × ℕ)) :
    (wd R).map vm_lift = wd (R.map fun r => (VT.g r.1, r.2)) := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    show (List.replicate r.2 Lt.u ++ [Lt.e r.1] ++ wd R).map vm_lift =
      List.replicate r.2 Lt.u ++ [Lt.e (VT.g r.1)] ++ wd (R.map fun r => (VT.g r.1, r.2))
    rw [List.map_append, ih, List.map_append, List.map_replicate]
    rfl

theorem vm_cert_marks (c : List Bool) :
    (c.map vCert ++ [some (Lt.e VT.fi)]).countP Option.isNone = 0 := by
  induction c with
  | nil => rfl
  | cons b c ih => cases b <;> exact ih

/-- The letters of the certificate spell the runs of its entries and the run of the end;
`k` units have been read since the last closed entry. -/
theorem vm_cert_letters (c : List Bool) (k : ℕ) :
    List.replicate k Lt.u ++ (c.map vCert ++ [some (Lt.e VT.fi)]).filterMap id =
      wd ((certAux k c).map (fun v => (VT.en, v)) ++ [(VT.fi, vm_rest k c)]) := by
  induction c generalizing k with
  | nil => simp [certAux, vm_rest, wd]
  | cons b c ih =>
    cases b with
    | true =>
      have h := ih (k + 1)
      rw [List.replicate_succ', List.append_assoc] at h
      exact h
    | false =>
      have h := ih 0
      show List.replicate k Lt.u ++ (Lt.e VT.en ::
          (List.replicate 0 Lt.u ++ (c.map vCert ++ [some (Lt.e VT.fi)]).filterMap id)) =
        (List.replicate k Lt.u ++ [Lt.e VT.en]) ++
          wd ((certAux 0 c).map (fun v => (VT.en, v)) ++ [(VT.fi, vm_rest 0 c)])
      rw [h, List.append_assoc]
      rfl

theorem vm_wd_append {G : Type} (L₁ L₂ : List (G × ℕ)) : wd (L₁ ++ L₂) = wd L₁ ++ wd L₂ := by
  simp [wd]

theorem vm_runs_eq (E : List (ℕ × ℕ)) (n k : ℕ) (vs : List ℕ) (r : ℕ) :
    (runs0 E n k).map (fun t => (VT.g t.1, t.2)) ++ (vs.map (fun v => (VT.en, v)) ++ [(VT.fi, r)]) =
      (VT.g T0.rz, 0) :: vm_tail E n k vs r := by
  simp [runs0, vm_tail, vm_arcs, vm_ents, List.map_flatMap]

/-- The packer writes the marked word of the runs of the instance, followed by the runs of
the entries of the certificate and the run of the end. -/
theorem vm_pack_spec (x c : List Bool) :
    ∃ E' : List (ℕ × ℕ), ∃ k r : ℕ,
      (Universal.trRun vpδ vpFin (.s0, false) (encodePair (x, c))).filterMap id =
        wd ((VT.g T0.rz, 0) :: vm_tail E' (decodeIS x).2.1 k (certList c) r) ∧
      (Universal.trRun vpδ vpFin (.s0, false) (encodePair (x, c))).countP Option.isNone =
        (decodeIS x).2.1 + 1 ∧
      (E' = (decodeIS x).1 ∨ (decodeIS x).2.1 = 0) := by
  obtain ⟨E', h1, h2, h3⟩ := reader_spec x
  refine ⟨E', (decodeIS x).2.2, vm_rest 0 c, ?_, ?_, h3⟩
  · show (Universal.trRun vpδ vpFin (.s0, false) (x.map Sum.inl ++ c.map Sum.inr)).filterMap id = _
    have hc : (c.map vCert ++ [some (Lt.e VT.fi)]).filterMap id =
        wd ((certList c).map (fun v => (VT.en, v)) ++ [(VT.fi, vm_rest 0 c)]) :=
      vm_cert_letters c 0
    rw [vm_pack_run, List.filterMap_append, vm_lift_letters, h1, vm_lift_wd, hc, ← vm_wd_append,
      vm_runs_eq]
  · show (Universal.trRun vpδ vpFin (.s0, false) (x.map Sum.inl ++ c.map Sum.inr)).countP
      Option.isNone = _
    rw [vm_pack_run, List.countP_append, vm_lift_marks, h2, vm_cert_marks]

/-! ### The two rounds -/

theorem vm_tail_ne (E : List (ℕ × ℕ)) (n k : ℕ) (vs : List ℕ) (r : ℕ) :
    ∀ t ∈ vm_tail E n k vs r, t.1 ≠ VT.g T0.rz := by
  intro t ht
  simp only [vm_tail, vm_arcs, vm_ents, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.mem_map, List.not_mem_nil, or_false] at ht
  rcases ht with ⟨e, -, rfl | rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨v, -, rfl⟩ | rfl <;> simp

theorem vm_tk0 (g : VT) (h : g ≠ VT.g T0.rz) : vTk0 g = false := by
  cases g with
  | g t => cases t <;> first | rfl | exact absurd rfl h
  | en => rfl
  | fi => rfl

theorem vm_tk1 (g : VT) (r : Fin 4) (h : g ≠ VT.g T0.rz ∨ r.val ≠ 1) :
    vTk1 (some (g, r)) = false := by
  cases g with
  | g t =>
    cases t with
    | rz =>
      rcases h with h | h
      · exact absurd rfl h
      · simp [vTk1, h]
    | _ => rfl
  | en => rfl
  | fi => rfl

/-- Two rounds on the marked word of a pair. -/
theorem vm_rounds (z : List (Option (Lt VT))) (n : ℕ) (L' : List (VT × ℕ))
    (hz : z.filterMap id = wd ((VT.g T0.rz, 0) :: L')) (hm : z.countP Option.isNone = n + 1)
    (hL : ∀ t ∈ L', t.1 ≠ VT.g T0.rz) :
    (roundF vTk1 vSel1 (roundF vTk0 vSel0 z)).filterMap id =
      wd (rnd (n + 1) vSel1 (rnd (n + 1) vSel0 ((VT.g T0.rz, 0) :: L'))) := by
  obtain ⟨a1, a2⟩ := round_spec vTk0 vSel0 z (n + 1) (VT.g T0.rz) L' hz hm rfl
    (fun t ht => vm_tk0 _ (hL t ht))
  have hh := as_rnd_head n vSel0 (VT.g T0.rz) L' rfl
  have a1' := a1
  rw [hh] at a1'
  obtain ⟨b1, -⟩ := round_spec vTk1 vSel1 _ (n + 1) _ _ a1' a2 rfl (by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r', hr', hr⟩ := List.mem_flatMap.mp hr
      rcases as_mem_blk hr with rfl | rfl
      · exact vm_tk1 _ _ (Or.inl (hL r' hr'))
      · rfl
    · obtain ⟨i, -, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨r', hr', hr⟩ := List.mem_flatMap.mp hr
      rcases as_mem_blk hr with rfl | rfl
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact vm_tk1 _ _ (Or.inr (as_cls_ne i))
        · exact vm_tk1 _ _ (Or.inl (hL r' hr'))
      · rfl)
  rw [← hh] at b1
  exact b1

/-! ### The writer: from marked words to lists of end letters -/

/-- The state of the writer after a list of end letters. -/
def vm_st : VS → List (Option (Option (VT × Fin 4) × Fin 4)) → VS
  | s, [] => s
  | s, g :: G => vm_st (vwδ s (some (.e g))).1 G

/-- The output of the writer on a list of end letters. -/
def vm_fold : VS → List (Option (Option (VT × Fin 4) × Fin 4)) → List Bool
  | _, [] => []
  | s, g :: G => (vwδ s (some (.e g))).2 ++ vm_fold (vwδ s (some (.e g))).1 G

theorem vm_fold_append (G H : List (Option (Option (VT × Fin 4) × Fin 4))) (s : VS) :
    vm_fold s (G ++ H) = vm_fold s G ++ vm_fold (vm_st s G) H := by
  induction G generalizing s with
  | nil => rfl
  | cons g G ih =>
    show (vwδ s (some (.e g))).2 ++ vm_fold (vwδ s (some (.e g))).1 (G ++ H) =
      ((vwδ s (some (.e g))).2 ++ vm_fold (vwδ s (some (.e g))).1 G) ++
        vm_fold (vm_st (vwδ s (some (.e g))).1 G) H
    rw [ih, List.append_assoc]

/-- Blocks of end letters whose output does not depend on the state are handled one by
one. -/
theorem vm_fold_flat {α : Type} (f : α → List (Option (Option (VT × Fin 4) × Fin 4)))
    (o : α → List Bool) (h : ∀ a s, vm_fold s (f a) = o a) (l : List α) (s : VS) :
    vm_fold s (l.flatMap f) = l.flatMap o := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, vm_fold_append, h, ih, List.flatMap_cons]

/-- The writer ignores marks. -/
theorem vm_wr_filter (z : List (Option (Lt (Option (Option (VT × Fin 4) × Fin 4))))) (s : VS) :
    Universal.trRun vwδ (fun _ => []) s z =
      Universal.trRun vwδ (fun _ => []) s ((z.filterMap id).map some) := by
  induction z generalizing s with
  | nil => rfl
  | cons a z ih =>
    cases a with
    | none => exact ih s
    | some a =>
      show (vwδ s (some a)).2 ++ Universal.trRun vwδ (fun _ => []) (vwδ s (some a)).1 z =
        (vwδ s (some a)).2 ++
          Universal.trRun vwδ (fun _ => []) (vwδ s (some a)).1 ((z.filterMap id).map some)
      rw [ih]

/-- The writer ignores units. -/
theorem vm_wr_units (s : VS) (x : ℕ)
    (rest : List (Option (Lt (Option (Option (VT × Fin 4) × Fin 4))))) :
    Universal.trRun vwδ (fun _ => []) s (List.replicate x (some Lt.u) ++ rest) =
      Universal.trRun vwδ (fun _ => []) s rest := by
  induction x with
  | zero => rfl
  | succ x ih =>
    show [] ++ Universal.trRun vwδ (fun _ => []) s (List.replicate x (some Lt.u) ++ rest) = _
    exact ih

/-- The writer on the word of a list of runs depends on the tags only. -/
theorem vm_wr_wd (R : List (Option (Option (VT × Fin 4) × Fin 4) × ℕ)) (s : VS) :
    Universal.trRun vwδ (fun _ => []) s ((wd R).map some) = vm_fold s (R.map Prod.fst) := by
  induction R generalizing s with
  | nil => rfl
  | cons r R ih =>
    obtain ⟨g, x⟩ := r
    have h := wr_wd_cons g x R []
    simp only [List.append_nil] at h
    rw [h, vm_wr_units]
    show (vwδ s (some (Lt.e g))).2 ++
      Universal.trRun vwδ (fun _ => []) (vwδ s (some (Lt.e g))).1 ((wd R).map some) = _
    rw [ih]
    rfl

/-! ### The end letters after two rounds -/

/-- The end letters of the runs `R` in the copy `(j, i)`. -/
def vm_tags (R : List (VT × ℕ)) (i j : ℕ) : List (Option (Option (VT × Fin 4) × Fin 4)) :=
  R.map fun r => some (some (r.1, cls (i + 1 - r.2)), cls (j + 1 - r.2))

theorem vm_rnd1 {G : Type} (sel : G → Bool) (hs : ∀ g, sel g = false) (i : ℕ)
    (R : List (G × ℕ)) :
    (R.flatMap fun r =>
      (some (r.1, cls (i + 1 - r.2)), r.2) :: (if sel r.1 then [(none, i)] else [])) =
      R.map fun r => (some (r.1, cls (i + 1 - r.2)), r.2) := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    rw [List.flatMap_cons, ih, hs]
    rfl

/-- The tags after two rounds: one block for every copy `(j, i)`. -/
theorem vm_rnd_tags (m : ℕ) (R : List (VT × ℕ)) :
    (rnd m vSel1 (rnd m vSel0 R)).map Prod.fst =
      (List.range m).flatMap fun j => (List.range m).flatMap fun i => vm_tags R i j := by
  unfold rnd
  rw [List.map_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.flatMap_assoc, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [vm_rnd1 vSel0 (fun _ => rfl), vm_rnd1 vSel1 (fun _ => rfl), List.map_map, List.map_map]
  rfl

/-! ### The writer on one copy -/

theorem vm_dec_one (i a : ℕ) : decide ((cls (i + 1 - a)).val = 1) = decide (i = a) := by
  rw [decide_eq_decide, wr_cls_one]
  omega

theorem vm_dec_zero (i a : ℕ) : decide ((cls (i + 1 - a)).val = 0) = decide (i < a) := by
  rw [decide_eq_decide]
  show min (i + 1 - a) 3 = 0 ↔ i < a
  omega

/-- The writer on the runs of the arcs in the copy `(j, i)`: it finds the arc `(i, j)`. -/
theorem vm_wr_arcs (i j : ℕ) (E : List (ℕ × ℕ)) (arc : Bool)
    (G : List (Option (Option (VT × Fin 4) × Fin 4))) :
    vm_fold ⟨false, arc, false, false, false, false, false, false, 0⟩
        (vm_tags (vm_arcs E) i j ++ G) =
      vm_fold ⟨false, arc || E.any (fun e => decide (i = e.1) && decide (j = e.2)), false, false,
        false, false, false, false, 0⟩ G := by
  induction E generalizing arc with
  | nil =>
    show vm_fold ⟨false, arc, false, false, false, false, false, false, 0⟩ G =
      vm_fold ⟨false, arc || false, false, false, false, false, false, false, 0⟩ G
    rw [Bool.or_false]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    show vm_fold ⟨false, arc || (decide ((cls (i + 1 - a)).val = 1) &&
        decide ((cls (j + 1 - b)).val = 1)), false, false, false, false, false, false, 0⟩
        (vm_tags (vm_arcs E) i j ++ G) = _
    rw [ih, vm_dec_one, vm_dec_one, List.any_cons, Bool.or_assoc]

/-- The state of the writer after an entry `v` in the copy `(j, i)`. -/
def vm_ent (i j : ℕ) (s : VS) (v : ℕ) : VS :=
  (vwδ s (some (.e (some (some (VT.en, cls (i + 1 - v)), cls (j + 1 - v)))))).1

/-- The writer on the runs of the entries in the copy `(j, i)`. -/
theorem vm_wr_ents (i j : ℕ) (vs : List ℕ) (s : VS)
    (G : List (Option (Option (VT × Fin 4) × Fin 4))) :
    vm_fold s (vm_tags (vm_ents vs) i j ++ G) = vm_fold (vs.foldl (vm_ent i j) s) G := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    show [] ++ vm_fold (vm_ent i j s v) (vm_tags (vm_ents vs) i j ++ G) =
      vm_fold (vs.foldl (vm_ent i j) (vm_ent i j s v)) G
    exact ih (vm_ent i j s v)

theorem vm_tags_tail (E : List (ℕ × ℕ)) (n k : ℕ) (vs : List ℕ) (r i j : ℕ) :
    vm_tags ((VT.g T0.rz, 0) :: vm_tail E n k vs r) i j =
      some (some (VT.g T0.rz, cls (i + 1 - 0)), cls (j + 1 - 0)) :: (vm_tags (vm_arcs E) i j ++
        (some (some (VT.g T0.re, cls (i + 1 - 0)), cls (j + 1 - 0)) ::
          some (some (VT.g T0.rf, cls (i + 1 - 0)), cls (j + 1 - 0)) ::
          some (some (VT.g T0.rn, cls (i + 1 - n)), cls (j + 1 - n)) ::
          some (some (VT.g T0.rg, cls (i + 1 - 0)), cls (j + 1 - 0)) ::
          some (some (VT.g T0.rk, cls (i + 1 - k)), cls (j + 1 - k)) ::
          (vm_tags (vm_ents vs) i j ++
            [some (some (VT.fi, cls (i + 1 - r)), cls (j + 1 - r))]))) := by
  unfold vm_tail vm_tags
  simp only [List.map_cons, List.map_append, List.map_nil]

/-- The writer on the copy `(j, i)`, from any state. -/
theorem vm_copy_run (E : List (ℕ × ℕ)) (n k : ℕ) (vs : List ℕ) (r i j : ℕ) (s : VS) :
    vm_fold s (vm_tags ((VT.g T0.rz, 0) :: vm_tail E n k vs r) i j) =
      [vErr (vs.foldl (vm_ent i j) ⟨false,
        E.any (fun e => decide (i = e.1) && decide (j = e.2)), decide (i = n), false, false,
        false, false, false, 0⟩)] := by
  rw [vm_tags_tail]
  show vm_fold ⟨false, false, false, false, false, false, false, false, 0⟩
    (vm_tags (vm_arcs E) i j ++ _) = _
  rw [vm_wr_arcs]
  show vm_fold ⟨false, false || E.any (fun e => decide (i = e.1) && decide (j = e.2)),
      decide ((cls (i + 1 - n)).val = 1), false, false, false, false, false, 0⟩
    (vm_tags (vm_ents vs) i j ++ _) = _
  rw [vm_wr_ents, vm_dec_one, Bool.false_or]
  rfl

/-! ### The verdict of a copy -/

theorem vm_ent_arc (i j : ℕ) (vs : List ℕ) (s : VS) :
    (vs.foldl (vm_ent i j) s).arc = s.arc := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih => exact ih (vm_ent i j s v)

theorem vm_ent_isN (i j : ℕ) (vs : List ℕ) (s : VS) :
    (vs.foldl (vm_ent i j) s).isN = s.isN := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih => exact ih (vm_ent i j s v)

theorem vm_ent_gt (i j : ℕ) (vs : List ℕ) (s : VS) :
    (vs.foldl (vm_ent i j) s).gt = (s.gt || vs.any fun v => decide (i < v)) := by
  induction vs generalizing s with
  | nil =>
    show s.gt = (s.gt || false)
    rw [Bool.or_false]
  | cons v vs ih =>
    show (vs.foldl (vm_ent i j) (vm_ent i j s v)).gt = _
    rw [ih, List.any_cons, ← Bool.or_assoc, ← vm_dec_zero]
    rfl

theorem vm_cnt_true (c : Fin 3) : (vCnt c true).val = min (c.val + 1) 2 := by
  have hc := c.isLt
  by_cases h : c.val = 0
  · show (if c.val = 0 then (1 : Fin 3) else 2).val = _
    rw [ite_eq_left h, h]
    rfl
  · show (if c.val = 0 then (1 : Fin 3) else 2).val = _
    rw [ite_eq_right h]
    show 2 = _
    omega

theorem vm_ent_cnt (i j : ℕ) (vs : List ℕ) (s : VS) :
    (vs.foldl (vm_ent i j) s).cnt.val = min (s.cnt.val + vs.count i) 2 := by
  induction vs generalizing s with
  | nil =>
    have hc := s.cnt.isLt
    show s.cnt.val = min (s.cnt.val + 0) 2
    omega
  | cons v vs ih =>
    show (vs.foldl (vm_ent i j) (vm_ent i j s v)).cnt.val = _
    rw [ih]
    show min ((vCnt s.cnt (decide ((cls (i + 1 - v)).val = 1))).val + vs.count i) 2 = _
    rw [vm_dec_one]
    by_cases h : i = v
    · subst h
      rw [decide_eq_true rfl, vm_cnt_true, List.count_cons_self]
      omega
    · rw [decide_eq_false h, List.count_cons_of_ne (fun e => h e.symm)]
      rfl

/-- Whether the pair `(i, j)` has been seen among the cyclically adjacent entries. -/
def vm_cyc (s : VS) : Bool := s.adj || (s.seen && (s.pi && s.fj))

theorem vm_dec_pair (i j b v : ℕ) (l : List (ℕ × ℕ)) :
    decide ((i, j) ∈ (b, v) :: l) =
      ((decide (i = b) && decide (j = v)) || decide ((i, j) ∈ l)) := by
  simp [List.mem_cons]

/-- After the first entry `a`: if the last entry read is `b`, reading the entries `vs` finds
the pair `(i, j)` among the adjacent pairs of `b :: vs` and the closing pair. -/
theorem vm_cyc_ents (i j a : ℕ) (vs : List ℕ) (s : VS) (b : ℕ) (hs : s.seen = true)
    (hp : s.pi = decide (i = b)) (hf : s.fj = decide (j = a)) :
    vm_cyc (vs.foldl (vm_ent i j) s) =
      (s.adj || decide ((i, j) ∈ (b :: vs).zip (vs ++ [a]))) := by
  induction vs generalizing s b with
  | nil =>
    show (s.adj || (s.seen && (s.pi && s.fj))) = (s.adj || decide ((i, j) ∈ (b, a) :: []))
    rw [hs, hp, hf, vm_dec_pair]
    simp
  | cons v vs ih =>
    have hf2 : (vm_ent i j s v).fj = decide (j = a) := by
      show (if s.seen then s.fj else decide ((cls (j + 1 - v)).val = 1)) = _
      rw [hs, hf]
      rfl
    show vm_cyc (vs.foldl (vm_ent i j) (vm_ent i j s v)) = _
    rw [ih (vm_ent i j s v) v rfl (vm_dec_one i v) hf2]
    show ((s.adj || (s.seen && (s.pi && decide ((cls (j + 1 - v)).val = 1)))) ||
      decide ((i, j) ∈ (v :: vs).zip (vs ++ [a]))) =
      (s.adj || decide ((i, j) ∈ (b, v) :: (v :: vs).zip (vs ++ [a])))
    rw [hs, hp, vm_dec_one, vm_dec_pair, Bool.true_and, Bool.or_assoc]

theorem vm_cyc_all (i j : ℕ) (vs : List ℕ) (s : VS) (hs : s.seen = false)
    (ha : s.adj = false) :
    vm_cyc (vs.foldl (vm_ent i j) s) = decide ((i, j) ∈ cycPairs vs) := by
  cases vs with
  | nil =>
    show (s.adj || (s.seen && (s.pi && s.fj))) = decide ((i, j) ∈ ([] : List (ℕ × ℕ)))
    rw [hs, ha]
    simp
  | cons a l =>
    have h1 : (vm_ent i j s a).seen = true := rfl
    have h2 : (vm_ent i j s a).pi = decide (i = a) := vm_dec_one i a
    have h3 : (vm_ent i j s a).fj = decide (j = a) := by
      show (if s.seen then s.fj else decide ((cls (j + 1 - a)).val = 1)) = _
      rw [hs, vm_dec_one]
      rfl
    have h4 : (vm_ent i j s a).adj = false := by
      show (s.adj || (s.seen && (s.pi && decide ((cls (j + 1 - a)).val = 1)))) = false
      rw [hs, ha]
      rfl
    show vm_cyc (l.foldl (vm_ent i j) (vm_ent i j s a)) =
      decide ((i, j) ∈ (a :: l).zip (l ++ [a]))
    rw [vm_cyc_ents i j a l _ a h1 h2 h3, h4, Bool.false_or]

theorem vm_any_mem (i j : ℕ) (E : List (ℕ × ℕ)) :
    E.any (fun e => decide (i = e.1) && decide (j = e.2)) = decide ((i, j) ∈ E) := by
  induction E with
  | nil => simp
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [List.any_cons, ih, vm_dec_pair]

/-- The verdict of a state that records the facts of the copy `(j, i)`. -/
theorem vm_err_eq (s : VS) (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) (i j : ℕ)
    (h1 : s.isN = decide (i = n)) (h2 : s.arc = decide ((i, j) ∈ E))
    (h3 : s.gt = vs.any fun v => decide (i < v)) (h4 : s.cnt.val = min (vs.count i) 2)
    (h5 : vm_cyc s = decide ((i, j) ∈ cycPairs vs)) :
    vErr s = errAt E n vs i j := by
  have h6 : decide (s.cnt.val ≠ 0) = decide (vs.count i ≠ 0) := by
    rw [h4, decide_eq_decide]
    omega
  have h7 : decide (s.cnt.val ≠ 1) = decide (vs.count i ≠ 1) := by
    rw [h4, decide_eq_decide]
    omega
  show ((if s.isN then decide (s.cnt.val ≠ 0) || s.gt else decide (s.cnt.val ≠ 1)) ||
    (vm_cyc s && !s.arc)) = _
  rw [h1, h2, h3, h5, h6, h7]
  unfold errAt
  by_cases h : i = n <;> simp [h]

theorem vm_verdict (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) (i j : ℕ) :
    vErr (vs.foldl (vm_ent i j) ⟨false, E.any (fun e => decide (i = e.1) && decide (j = e.2)),
      decide (i = n), false, false, false, false, false, 0⟩) = errAt E n vs i j :=
  vm_err_eq _ E n vs i j (vm_ent_isN i j vs _) ((vm_ent_arc i j vs _).trans (vm_any_mem i j E))
    ((vm_ent_gt i j vs _).trans (Bool.false_or _))
    ((vm_ent_cnt i j vs _).trans (by
      show min (0 + vs.count i) 2 = _
      rw [Nat.zero_add]))
    (vm_cyc_all i j vs _ rfl rfl)

/-- The writer on the copy `(j, i)`, from any state, writes the error bit of the copy. -/
theorem vm_copy (E : List (ℕ × ℕ)) (n k : ℕ) (vs : List ℕ) (r i j : ℕ) (s : VS) :
    vm_fold s (vm_tags ((VT.g T0.rz, 0) :: vm_tail E n k vs r) i j) = [errAt E n vs i j] := by
  rw [vm_copy_run, vm_verdict]

/-! ### The writer on all copies -/

/-- The writer, applied to a marked word whose letters spell the runs of a pair after two
rounds, writes the error bits of all copies. -/
theorem vm_writer (E : List (ℕ × ℕ)) (n k : ℕ) (vs : List ℕ) (r : ℕ)
    (z : List (Option (Lt (Option (Option (VT × Fin 4) × Fin 4)))))
    (hz : z.filterMap id =
      wd (rnd (n + 1) vSel1 (rnd (n + 1) vSel0 ((VT.g T0.rz, 0) :: vm_tail E n k vs r)))) :
    Universal.trRun vwδ (fun _ => []) vsInit z =
      (List.range (n + 1)).flatMap fun j => (List.range (n + 1)).flatMap fun i =>
        [errAt E n vs i j] := by
  rw [vm_wr_filter, hz, vm_wr_wd, vm_rnd_tags]
  exact vm_fold_flat _ _
    (fun j s => vm_fold_flat _ _ (fun i s => vm_copy E n k vs r i j s) _ s) _ _

theorem vm_acc (E : List (ℕ × ℕ)) (n : ℕ) (vs : List ℕ) :
    (!((List.range (n + 1)).flatMap fun j => (List.range (n + 1)).flatMap fun i =>
      [errAt E n vs i j]).any id) = accB E n vs := by
  simp [accB, List.any_flatMap, List.not_any_eq_all_not]

/-! ### The specification of the verifier -/

/-- The verifier computes the machine-free acceptance predicate on the decoded instance; the
arc list is the decoded one, except possibly when the number of vertices is `0`. -/
theorem hV_spec (x c : List Bool) :
    ∃ E' : List (ℕ × ℕ), (E' = (decodeIS x).1 ∨ (decodeIS x).2.1 = 0) ∧
      hV (x, c) = accB E' (decodeIS x).2.1 (certList c) := by
  obtain ⟨E', k, r, h1, h2, h3⟩ := vm_pack_spec x c
  refine ⟨E', h3, ?_⟩
  have h4 := vm_rounds _ _ _ h1 h2 (vm_tail_ne _ _ _ _ _)
  have h5 := vm_writer E' _ k (certList c) r _ h4
  unfold hV hVe
  rw [h5]
  exact vm_acc E' _ (certList c)

/-! ### The verifier is computable in polynomial time -/

/-- The error test: the packer, two rounds, the writer, a scan. -/
theorem vm_hVe_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool hVe) := by
  have h1 : Nonempty (TM2ComputableInPolyTime encodePair
      (id : List (Option (Lt VT)) → List (Option (Lt VT)))
      (fun p => Universal.trRun vpδ vpFin (.s0, false) (encodePair p))) :=
    ⟨Universal.transducerComputable encodePair vpδ vpFin (.s0, false)⟩
  have h2 := Clq.round_computable vTk0 vSel0
  have h3 := Clq.round_computable vTk1 vSel1
  have h4 : Nonempty (TM2ComputableInPolyTime
      (id : List (Option (Lt (Option (Option (VT × Fin 4) × Fin 4)))) → _)
      (id : List Bool → List Bool)
      (fun z => Universal.trRun vwδ (fun _ => []) vsInit (id z))) :=
    ⟨Universal.transducerComputable
      (id : List (Option (Lt (Option (Option (VT × Fin 4) × Fin 4)))) → _) vwδ
      (fun _ => []) vsInit⟩
  have h5 : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun l => (id l).any id)) :=
    ⟨anyComputableInPolyTime (id : List Bool → _) id⟩
  have h := LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp (LTSRone.ptComp h1 h2) h3) h4) h5
  refine (congrArg (fun f => Nonempty (TM2ComputableInPolyTime encodePair encodeBool f)) ?_).mp h
  funext p
  simp only [Function.comp_apply, id_eq, hVe]

/-- The verifier is computable in polynomial time. -/
theorem hV_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool hV) := by
  obtain ⟨h⟩ := vm_hVe_computable
  exact ⟨notComputableInPolyTime h⟩

end DHam

end

/-! ## Part 8. The reduction machine: reader, one round, writer, counter machine -/

section

open Turing Computability

namespace DHam

open CnfS ISet Clq

/-! ### The reader: the runs of a formula code -/

/-- The runs of the literals of a clause. -/
def hq_lits (c : Clause) : List (HG × ℕ) := c.map fun l => (HG.l l.1, l.2)

/-- The runs of the clauses of a formula. -/
def hq_runs (f : Cnf) : List (HG × ℕ) := f.flatMap fun c => hq_lits c ++ [(HG.c, 0)]

/-- The state of the reader in a mode of the tokeniser. -/
def hq_st : Mode → HRQ
  | .tok => .tok
  | .sign => .sign
  | .run s _ => .run s

/-- The units of an index that is not closed yet. -/
def hq_pend : Mode → List (Lt HG)
  | .run _ k => List.replicate k Lt.u
  | _ => []

theorem hq_lits_snoc (cur : Clause) (s : Bool) (k : ℕ) :
    wd (hq_lits (cur ++ [(s, k)])) =
      wd (hq_lits cur) ++ (List.replicate k Lt.u ++ [Lt.e (HG.l s)]) := by
  simp [hq_lits, wd]

theorem hq_runs_cons (c : Clause) (f : Cnf) (R : List (HG × ℕ)) :
    wd (hq_runs (c :: f) ++ R) = wd (hq_lits c) ++ (Lt.e HG.c :: wd (hq_runs f ++ R)) := by
  simp [hq_runs, wd]

/-- The letters written by the reader, started in the state of a mode of the tokeniser with the
current clause `cur`: the runs of the clauses that are closed, then the runs of the literals that
are left over. -/
theorem hq_reader (w : List Bool) : ∀ (m : Mode) (cur : Clause),
    ∃ J : Clause,
      wd (hq_lits cur) ++ (hq_pend m ++ (Universal.trRun hrδ hrFin (hq_st m) w).filterMap id) =
        wd (hq_runs (grp cur (toks m w)) ++ hq_lits J) := by
  induction w with
  | nil =>
    intro m cur
    cases m with
    | tok => exact ⟨cur, by simp [hq_pend, hq_st, Universal.trRun, hrFin, toks, grp, hq_runs]⟩
    | sign => exact ⟨cur, by simp [hq_pend, hq_st, Universal.trRun, hrFin, toks, grp, hq_runs]⟩
    | run s k =>
      refine ⟨cur ++ [(s, k)], ?_⟩
      show _ = wd (hq_lits (cur ++ [(s, k)]))
      rw [hq_lits_snoc]
      rfl
  | cons a w ih =>
    intro m cur
    cases m with
    | tok =>
      cases a with
      | false =>
        obtain ⟨J, h⟩ := ih .tok []
        refine ⟨J, ?_⟩
        have e : grp cur (toks .tok (false :: w)) = cur :: grp [] (toks .tok w) := rfl
        have h2 : (Universal.trRun hrδ hrFin .tok w).filterMap id =
            wd (hq_runs (grp [] (toks .tok w)) ++ hq_lits J) := h
        rw [e, hq_runs_cons, ← h2]
        rfl
      | true =>
        obtain ⟨J, h⟩ := ih .sign cur
        exact ⟨J, h⟩
    | sign =>
      obtain ⟨J, h⟩ := ih (.run a 0) cur
      cases a <;> exact ⟨J, h⟩
    | run s k =>
      cases a with
      | true =>
        obtain ⟨J, h⟩ := ih (.run s (k + 1)) cur
        refine ⟨J, Eq.trans ?_ h⟩
        show _ ++ (List.replicate k Lt.u ++
          (Lt.u :: (Universal.trRun hrδ hrFin (.run s) w).filterMap id)) =
          _ ++ (List.replicate (k + 1) Lt.u ++ (Universal.trRun hrδ hrFin (.run s) w).filterMap id)
        rw [List.replicate_succ']
        simp
      | false =>
        obtain ⟨J, h⟩ := ih .tok (cur ++ [(s, k)])
        refine ⟨J, Eq.trans ?_ h⟩
        rw [hq_lits_snoc]
        show _ ++ (List.replicate k Lt.u ++
          (Lt.e (HG.l s) :: (Universal.trRun hrδ hrFin .tok w).filterMap id)) =
          (_ ++ _) ++ ([] ++ (Universal.trRun hrδ hrFin .tok w).filterMap id)
        simp

theorem hq_s0 (w : List Bool) :
    Universal.trRun hrδ hrFin .s0 w = some (Lt.e HG.z) :: Universal.trRun hrδ hrFin .tok w := by
  cases w with
  | nil => rfl
  | cons a w => cases a <;> rfl

/-- The letters written by the reader. -/
theorem hq_letters (w : List Bool) :
    ∃ J : Clause, (Universal.trRun hrδ hrFin .s0 w).filterMap id =
      wd ((HG.z, 0) :: (hq_runs (decodeCnf w) ++ hq_lits J)) := by
  obtain ⟨J, h⟩ := hq_reader w .tok []
  have h2 : (Universal.trRun hrδ hrFin .tok w).filterMap id =
      wd (hq_runs (decodeCnf w) ++ hq_lits J) := h
  refine ⟨J, ?_⟩
  rw [hq_s0, rd_wd_cons, ← h2]
  rfl

/-- The reader writes one mark for every bit and one at the end. -/
theorem hq_marks (w : List Bool) : ∀ q : HRQ,
    (Universal.trRun hrδ hrFin q w).countP Option.isNone = w.length + 1 := by
  induction w with
  | nil => intro q; cases q <;> rfl
  | cons a w ih =>
    intro q
    show ((hrδ q a).2 ++ Universal.trRun hrδ hrFin (hrδ q a).1 w).countP Option.isNone = _
    rw [List.countP_append, ih, List.length_cons]
    have e : (hrδ q a).2.countP Option.isNone = 1 := by cases q <;> cases a <;> rfl
    omega

theorem hq_tk (f : Cnf) (J : Clause) : ∀ r ∈ hq_runs f ++ hq_lits J, hTk r.1 = false := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hr
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hc
      rfl
    · rw [List.mem_singleton.1 hc]
      rfl
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
    rfl

/-! ### The writer on words of runs -/

/-- The run of the writer on a list of tags (the end letters of a word of runs). -/
def hq_fold : WP × Bool × Bool → List (Option (HG × Fin 4)) → List AbsI
  | s, [] => hwFin s
  | s, g :: G => (hwδ s (some (.e g))).2 ++ hq_fold (hwδ s (some (.e g))).1 G

theorem hq_none (s : WP × Bool × Bool) : hwδ s none = (s, []) := by
  obtain ⟨ph, p, n⟩ := s
  cases ph <;> rfl

theorem hq_unit (s : WP × Bool × Bool) : hwδ s (some Lt.u) = (s, []) := by
  obtain ⟨ph, p, n⟩ := s
  cases ph <;> rfl

theorem hq_filter (z : List (Option (Lt (Option (HG × Fin 4))))) (s : WP × Bool × Bool) :
    Universal.trRun hwδ hwFin s z = Universal.trRun hwδ hwFin s ((z.filterMap id).map some) := by
  induction z generalizing s with
  | nil => rfl
  | cons a z ih =>
    cases a with
    | none =>
      show (hwδ s none).2 ++ Universal.trRun hwδ hwFin (hwδ s none).1 z = _
      rw [hq_none]
      exact ih s
    | some a =>
      show (hwδ s (some a)).2 ++ Universal.trRun hwδ hwFin (hwδ s (some a)).1 z =
        (hwδ s (some a)).2 ++
          Universal.trRun hwδ hwFin (hwδ s (some a)).1 ((z.filterMap id).map some)
      rw [ih]

theorem hq_units (s : WP × Bool × Bool) (x : ℕ)
    (rest : List (Option (Lt (Option (HG × Fin 4))))) :
    Universal.trRun hwδ hwFin s (List.replicate x (some Lt.u) ++ rest) =
      Universal.trRun hwδ hwFin s rest := by
  induction x with
  | zero => rfl
  | succ x ih =>
    show (hwδ s (some Lt.u)).2 ++ Universal.trRun hwδ hwFin (hwδ s (some Lt.u)).1
      (List.replicate x (some Lt.u) ++ rest) = _
    rw [hq_unit]
    exact ih

/-- The writer on the word of a list of runs only depends on the tags. -/
theorem hq_wd_run (R : List (Option (HG × Fin 4) × ℕ)) : ∀ s : WP × Bool × Bool,
    Universal.trRun hwδ hwFin s ((wd R).map some) = hq_fold s (R.map Prod.fst) := by
  induction R with
  | nil => intro s; rfl
  | cons r R ih =>
    intro s
    obtain ⟨g, x⟩ := r
    have e := wr_wd_cons g x R []
    rw [List.append_nil, List.append_nil] at e
    rw [e, hq_units]
    show (hwδ s (some (.e g))).2 ++
      Universal.trRun hwδ hwFin (hwδ s (some (.e g))).1 ((wd R).map some) = _
    rw [ih]
    rfl

/-- The tags of a list of runs in the copy `y`. -/
def hq_tags (y : ℕ) (R : List (HG × ℕ)) : List (Option (HG × Fin 4)) :=
  R.map fun r => some (r.1, cls (y + 1 - r.2))

theorem hq_rnd_fst (m : ℕ) (R : List (HG × ℕ)) :
    (rnd m hSel R).map Prod.fst = (List.range m).flatMap fun y => hq_tags y R := by
  have e : ∀ y : ℕ, (R.flatMap fun r => (some (r.1, cls (y + 1 - r.2)), r.2) ::
      (if hSel r.1 then [(none, y)] else [])).map Prod.fst = hq_tags y R := by
    intro y
    induction R with
    | nil => rfl
    | cons r R ih =>
      rw [List.flatMap_cons, List.map_append, ih]
      rfl
  rw [rnd, List.map_flatMap]
  simp only [e]

/-! #### The steps of the writer -/

theorem hq_fold_z1 (s : WP × Bool × Bool) (r : Fin 4) (h : r.val = 1)
    (G : List (Option (HG × Fin 4))) :
    hq_fold s (some (HG.z, r) :: G) = hq_fold (.dum, false, false) G := by
  have e : hwδ s (some (.e (some (HG.z, r)))) = ((.dum, false, false), []) := by
    simp [hwδ, h]
  show (hwδ s (some (.e (some (HG.z, r))))).2 ++
    hq_fold (hwδ s (some (.e (some (HG.z, r))))).1 G = _
  rw [e]
  rfl

theorem hq_fold_z2 (s : WP × Bool × Bool) (r : Fin 4) (h : r.val = 2)
    (G : List (Option (HG × Fin 4))) :
    hq_fold s (some (HG.z, r) :: G) = (hwHub ++ hwStart) ++ hq_fold (.row, false, false) G := by
  have e : hwδ s (some (.e (some (HG.z, r)))) = ((.row, false, false), hwHub ++ hwStart) := by
    simp [hwδ, h]
  show (hwδ s (some (.e (some (HG.z, r))))).2 ++
    hq_fold (hwδ s (some (.e (some (HG.z, r))))).1 G = _
  rw [e]

theorem hq_fold_z3 (s : WP × Bool × Bool) (r : Fin 4) (h : r.val = 3)
    (G : List (Option (HG × Fin 4))) :
    hq_fold s (some (HG.z, r) :: G) =
      (hwEnd ++ (hwNext ++ hwStart)) ++ hq_fold (.row, false, false) G := by
  have e : hwδ s (some (.e (some (HG.z, r)))) =
      ((.row, false, false), hwEnd ++ (hwNext ++ hwStart)) := by
    simp [hwδ, h]
  show (hwδ s (some (.e (some (HG.z, r))))).2 ++
    hq_fold (hwδ s (some (.e (some (HG.z, r))))).1 G = _
  rw [e]

theorem hq_fold_l (ph : WP) (p n s : Bool) (r : Fin 4) (G : List (Option (HG × Fin 4))) :
    hq_fold (ph, p, n) (some (HG.l s, r) :: G) =
      hq_fold (if r.val = 2 then (ph, p || s, n || !s) else (ph, p, n)) G := by
  have e : hwδ (ph, p, n) (some (.e (some (HG.l s, r)))) =
      if r.val = 2 then ((ph, p || s, n || !s), []) else ((ph, p, n), []) := by
    cases ph <;> rfl
  show (hwδ (ph, p, n) (some (.e (some (HG.l s, r))))).2 ++
    hq_fold (hwδ (ph, p, n) (some (.e (some (HG.l s, r))))).1 G = _
  rw [e]
  split <;> rfl

theorem hq_fold_c_dum (p n : Bool) (r : Fin 4) (G : List (Option (HG × Fin 4))) :
    hq_fold (.dum, p, n) (some (HG.c, r) :: G) = hwCl ++ hq_fold (.dum, false, false) G := rfl

theorem hq_fold_c_row (p n : Bool) (r : Fin 4) (G : List (Option (HG × Fin 4))) :
    hq_fold (.row, p, n) (some (HG.c, r) :: G) =
      hwSlot p n ++ hq_fold (.row, false, false) G := rfl

/-! ### The counter machine on the blocks of the writer -/

/-- The instructions `u`, run with the counters `c` and `t`, write the number `a` and leave the
counters unchanged. -/
def hq_Wr (u : List AbsI) (c t a : ℕ) : Prop :=
  ∀ r : List AbsI, absF (u ++ r) c t = List.replicate a true ++ absF r c t

theorem hq_numI (g c t : ℕ) : hq_Wr (numI g) c t (c + t + g) := by
  intro r
  show List.replicate c true ++ (List.replicate t true ++
    absF (List.replicate g (AbsI.lit true) ++ r) c t) = _
  rw [rd_abs_lits, List.replicate_add, List.replicate_add, List.append_assoc, List.append_assoc]

theorem hq_numT (g c t : ℕ) : hq_Wr (numT g) c t (t + g) := by
  intro r
  show List.replicate t true ++ absF (List.replicate g (AbsI.lit true) ++ r) c t = _
  rw [rd_abs_lits, List.replicate_add, List.append_assoc]

theorem hq_numC (g c t : ℕ) : hq_Wr (numC g) c t (c + g) := by
  intro r
  show List.replicate c true ++ absF (List.replicate g (AbsI.lit true) ++ r) c t = _
  rw [rd_abs_lits, List.replicate_add, List.append_assoc]

theorem hq_arc {u v : List AbsI} {c t a b : ℕ} (hu : hq_Wr u c t a) (hv : hq_Wr v c t b)
    (r : List AbsI) : absF (arcI u v ++ r) c t = encEdge (a, b) ++ absF r c t := by
  have e : arcI u v ++ r =
      AbsI.lit true :: (u ++ (AbsI.lit false :: (v ++ (AbsI.lit false :: r)))) := by
    simp [arcI]
  rw [e]
  show true :: absF (u ++ _) c t = _
  rw [hu]
  show true :: (List.replicate a true ++ false :: absF (v ++ _) c t) = _
  rw [hv]
  show true :: (List.replicate a true ++ false :: (List.replicate b true ++
    false :: absF r c t)) = _
  simp [encEdge]

theorem hq_arc_II (g h : ℕ) (r : List AbsI) (c t : ℕ) :
    absF (arcI (numI g) (numI h) ++ r) c t = encEdge (c + t + g, c + t + h) ++ absF r c t :=
  hq_arc (hq_numI g c t) (hq_numI h c t) r

theorem hq_arc_IT (g h : ℕ) (r : List AbsI) (c t : ℕ) :
    absF (arcI (numI g) (numT h) ++ r) c t = encEdge (c + t + g, t + h) ++ absF r c t :=
  hq_arc (hq_numI g c t) (hq_numT h c t) r

theorem hq_arc_TI (g h : ℕ) (r : List AbsI) (c t : ℕ) :
    absF (arcI (numT g) (numI h) ++ r) c t = encEdge (t + g, c + t + h) ++ absF r c t :=
  hq_arc (hq_numT g c t) (hq_numI h c t) r

theorem hq_arc_CI (g h : ℕ) (r : List AbsI) (c t : ℕ) :
    absF (arcI (numC g) (numI h) ++ r) c t = encEdge (c + g, c + t + h) ++ absF r c t :=
  hq_arc (hq_numC g c t) (hq_numI h c t) r

theorem hq_abs_cl (r : List AbsI) (c t : ℕ) :
    absF (hwCl ++ r) c t =
      encEdge (c + t, c + t + 1) ++ (encEdge (c + t + 1, c + t + 2) ++ absF r (c + 3) t) := by
  rw [hwCl, List.append_assoc, hq_arc_II, List.append_assoc, hq_arc_II]
  rfl

theorem hq_abs_hub (r : List AbsI) (c t : ℕ) :
    absF (hwHub ++ r) c t =
      encEdge (c + t, c + t + 1) ++ (encEdge (c + t + 1, c + t + 2) ++
        (encEdge (c + t + 2, c + t + 3) ++ absF r (c + 3) t)) := by
  rw [hwHub, List.append_assoc, hq_arc_II, List.append_assoc, hq_arc_II, List.append_assoc,
    hq_arc_II]
  rfl

theorem hq_abs_start (r : List AbsI) (c t : ℕ) :
    absF (hwStart ++ r) c t = encEdge (c + t, c + t + 1) ++ absF r c t := by
  rw [hwStart, hq_arc_II]
  rfl

theorem hq_abs_slot (pos neg : Bool) (r : List AbsI) (B q : ℕ) :
    absF (hwSlot pos neg ++ r) B (3 * q) =
      (hcSlot B q pos neg).flatMap encEdge ++ absF r B (3 * (q + 1)) := by
  cases pos <;> cases neg <;>
    simp only [hwSlot, hcSlot, List.append_assoc, hq_arc_II, hq_arc_IT, hq_arc_TI,
      List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, List.cons_append,
      Nat.add_zero, ite_true, Bool.false_eq_true, ite_false] <;> rfl

theorem hq_abs_end (r : List AbsI) (c t : ℕ) :
    absF (hwEnd ++ r) c t =
      encEdge (c, c + t + 1) ++ (encEdge (c + 1, c + t + 2) ++
        (encEdge (c + t + 1, c + t + 2) ++ absF r c t)) := by
  rw [hwEnd, List.append_assoc, hq_arc_CI, List.append_assoc, hq_arc_CI, hq_arc_II]
  rfl

theorem hq_abs_next (r : List AbsI) (c t : ℕ) :
    absF (hwNext ++ r) c t = encEdge (c + t + 2, c + t + 3) ++ absF r (c + t + 3) 0 := by
  rw [hwNext, List.append_assoc, hq_arc_II]
  rfl

theorem hq_abs_trail (c t : ℕ) :
    absF hwTrail c t = false :: (List.replicate (c + t + 3) true ++ [false]) := by
  show false :: absF (numI 3 ++ [AbsI.lit false]) c t = _
  rw [hq_numI 3 c t]
  rfl

theorem hq_abs_fin_dum (p n : Bool) (c t : ℕ) :
    absF (hwFin (.dum, p, n)) c t =
      encEdge (c + t, c + t + 1) ++ (encEdge (c + t + 1, c + t + 2) ++
        (encEdge (c + t + 2, c + t) ++
          (false :: (List.replicate (c + t + 3) true ++ [false])))) := by
  show absF (arcI (numI 0) (numI 1) ++ (arcI (numI 1) (numI 2) ++
    (arcI (numI 2) (numI 0) ++ hwTrail))) c t = _
  rw [hq_arc_II, hq_arc_II, hq_arc_II, hq_abs_trail]
  rfl

theorem hq_abs_fin_row (p n : Bool) (c t : ℕ) :
    absF (hwFin (.row, p, n)) c t =
      encEdge (c, c + t + 1) ++ (encEdge (c + 1, c + t + 2) ++
        (encEdge (c + t + 1, c + t + 2) ++ (encEdge (c + t + 2, t) ++
          (false :: (List.replicate (c + t + 3) true ++ [false]))))) := by
  show absF (hwEnd ++ (arcI (numI 2) (numT 0) ++ hwTrail)) c t = _
  rw [hq_abs_end, hq_arc_IT, hq_abs_trail]
  rfl

/-! ### The copies -/

theorem hq_fold_nil (s : WP × Bool × Bool) : hq_fold s [] = hwFin s := rfl

theorem hq_tags_lits_cons (y : ℕ) (s : Bool) (v : ℕ) (c : Clause) :
    hq_tags y (hq_lits ((s, v) :: c)) =
      some (HG.l s, cls (y + 1 - v)) :: hq_tags y (hq_lits c) := rfl

theorem hq_tags_append (y : ℕ) (A B : List (HG × ℕ)) :
    hq_tags y (A ++ B) = hq_tags y A ++ hq_tags y B := List.map_append

theorem hq_tags_runs_cons (y : ℕ) (c : Clause) (f : Cnf) :
    hq_tags y (hq_runs (c :: f)) =
      hq_tags y (hq_lits c) ++ some (HG.c, cls (y + 1)) :: hq_tags y (hq_runs f) := by
  simp [hq_tags, hq_runs]

/-- The step of the writer on the first run of a copy does not depend on the state. -/
theorem hq_fold_z (s s2 : WP × Bool × Bool) (r : Fin 4) (G : List (Option (HG × Fin 4))) :
    hq_fold s (some (HG.z, r) :: G) = hq_fold s2 (some (HG.z, r) :: G) := by
  have e : hwδ s (some (.e (some (HG.z, r)))) = hwδ s2 (some (.e (some (HG.z, r)))) := by
    simp [hwδ]
  show (hwδ s (some (.e (some (HG.z, r))))).2 ++
      hq_fold (hwδ s (some (.e (some (HG.z, r))))).1 G =
    (hwδ s2 (some (.e (some (HG.z, r))))).2 ++
      hq_fold (hwδ s2 (some (.e (some (HG.z, r))))).1 G
  rw [e]

/-- The runs of literals only change the flags: before a list of tags on which the flags have
no effect they can be dropped. -/
theorem hq_junk (ph : WP) (y : ℕ) (G : List (Option (HG × Fin 4)))
    (hG : ∀ p n : Bool, hq_fold (ph, p, n) G = hq_fold (ph, false, false) G) :
    ∀ (J : Clause) (p n : Bool),
      hq_fold (ph, p, n) (hq_tags y (hq_lits J) ++ G) = hq_fold (ph, false, false) G := by
  intro J
  induction J with
  | nil => exact hG
  | cons l J ih =>
    intro p n
    obtain ⟨s, v⟩ := l
    rw [hq_tags_lits_cons, List.cons_append, hq_fold_l]
    split
    · exact ih _ _
    · exact ih _ _

/-- In the first copy the flags have no effect. -/
theorem hq_dum_flags (G : List (Option (HG × Fin 4))) : ∀ p n : Bool,
    hq_fold (.dum, p, n) G = hq_fold (.dum, false, false) G := by
  induction G with
  | nil => intro p n; rfl
  | cons g G ih =>
    intro p n
    cases g with
    | none => exact ih p n
    | some gr =>
      obtain ⟨g, r⟩ := gr
      cases g with
      | z => exact hq_fold_z _ _ _ _
      | l s =>
        rw [hq_fold_l, hq_fold_l]
        split
        · exact (ih _ _).trans (ih _ _).symm
        · exact ih p n
      | c => rfl

/-- The first copy: the paths of the clauses. -/
theorem hq_dum_body (y : ℕ) (G : List (Option (HG × Fin 4))) : ∀ (f : Cnf) (q : ℕ),
    absF (hq_fold (.dum, false, false) (hq_tags y (hq_runs f) ++ G)) (3 * q) 0 =
      ((List.range' q f.length).flatMap fun q =>
        [(3 * q, 3 * q + 1), (3 * q + 1, 3 * q + 2)]).flatMap encEdge ++
        absF (hq_fold (.dum, false, false) G) (3 * (q + f.length)) 0 := by
  intro f
  induction f with
  | nil => intro q; rfl
  | cons c f ih =>
    intro q
    have h := ih (q + 1)
    rw [show q + 1 + f.length = q + (f.length + 1) by omega] at h
    rw [hq_tags_runs_cons, List.append_assoc, hq_junk .dum y _ (hq_dum_flags _),
      List.cons_append, hq_fold_c_dum, hq_abs_cl, show 3 * q + 3 = 3 * (q + 1) by omega, h]
    simp [List.range'_succ]

theorem hq_dum_copy (y : ℕ) (f : Cnf) (J : Clause) (G : List (Option (HG × Fin 4))) :
    absF (hq_fold (.dum, false, false) (hq_tags y (hq_runs f ++ hq_lits J) ++ G)) 0 0 =
      (hcCl f.length).flatMap encEdge ++
        absF (hq_fold (.dum, false, false) G) (3 * f.length) 0 := by
  have h := hq_dum_body y (hq_tags y (hq_lits J) ++ G) f 0
  rw [hq_junk .dum y G (hq_dum_flags G), Nat.zero_add, ← List.range_eq_range'] at h
  rw [hq_tags_append, List.append_assoc]
  exact h

/-- In the copy `i + 1` the runs of the literals of a clause set the flags to the occurrences of
the variable `i`. -/
theorem hq_row_lits (ph : WP) (i : ℕ) (G : List (Option (HG × Fin 4))) :
    ∀ (c : Clause) (p n : Bool),
      hq_fold (ph, p, n) (hq_tags (i + 1) (hq_lits c) ++ G) =
        hq_fold (ph, p || hcOcc true i c, n || hcOcc false i c) G := by
  intro c
  induction c with
  | nil =>
    intro p n
    show hq_fold (ph, p, n) G = hq_fold (ph, p || false, n || false) G
    rw [Bool.or_false, Bool.or_false]
  | cons l c ih =>
    intro p n
    obtain ⟨s, v⟩ := l
    rw [hq_tags_lits_cons, List.cons_append, hq_fold_l]
    have hv : (cls (i + 1 + 1 - v)).val = 2 ↔ v = i := by
      rw [wr_cls_two]
      omega
    by_cases h : v = i
    · rw [ite_eq_left (hv.2 h), ih]
      subst h
      cases s <;> simp [hcOcc]
    · rw [ite_eq_right (mt hv.1 h), ih]
      simp [hcOcc, h]

/-- A row copy: the arcs of the clauses in the row. -/
theorem hq_row_body (i B : ℕ) (G : List (Option (HG × Fin 4))) : ∀ (f : Cnf) (q : ℕ),
    absF (hq_fold (.row, false, false) (hq_tags (i + 1) (hq_runs f) ++ G)) B (3 * q) =
      (hcSlots B i q f).flatMap encEdge ++
        absF (hq_fold (.row, false, false) G) B (3 * (q + f.length)) := by
  intro f
  induction f with
  | nil => intro q; rfl
  | cons c f ih =>
    intro q
    have h := ih (q + 1)
    rw [show q + 1 + f.length = q + (f.length + 1) by omega] at h
    rw [hq_tags_runs_cons, List.append_assoc, hq_row_lits, List.cons_append, hq_fold_c_row,
      hq_abs_slot, h, Bool.false_or, Bool.false_or]
    show _ = (hcSlot B q (hcOcc true i c) (hcOcc false i c) ++
      hcSlots B i (q + 1) f).flatMap encEdge ++ _
    rw [List.flatMap_append, List.append_assoc]
    rfl

theorem hq_row_copy (i B : ℕ) (f : Cnf) (J : Clause) (G : List (Option (HG × Fin 4)))
    (hG : ∀ p n : Bool, hq_fold (.row, p, n) G = hq_fold (.row, false, false) G) :
    absF (hq_fold (.row, false, false) (hq_tags (i + 1) (hq_runs f ++ hq_lits J) ++ G)) B 0 =
      (hcSlots B i 0 f).flatMap encEdge ++
        absF (hq_fold (.row, false, false) G) B (3 * f.length) := by
  have h := hq_row_body i B (hq_tags (i + 1) (hq_lits J) ++ G) f 0
  rw [hq_junk .row (i + 1) G hG, Nat.zero_add] at h
  rw [hq_tags_append, List.append_assoc]
  exact h

theorem hq_cls3 (i : ℕ) : (cls (i + 3)).val = 3 := by
  show min (i + 3) 3 = 3
  omega

/-- The rows `i, i + 1, …, L - 1`, from the first arc of the row `i` to the end of the code. -/
theorem hq_rows (f : Cnf) (J : Clause) (L : ℕ) : ∀ (k i : ℕ), i + 1 + k = L →
    absF (hwStart ++ hq_fold (.row, false, false)
        (hq_tags (i + 1) (hq_runs f ++ hq_lits J) ++
          (List.range' (i + 2) k).flatMap fun y =>
            hq_tags y ((HG.z, 0) :: (hq_runs f ++ hq_lits J))))
      (3 * (f.length + 1) * (i + 1)) 0 =
      ((List.range' i (k + 1)).flatMap (hcRow L f)).flatMap encEdge ++
        false :: (List.replicate (hcN L f) true ++ [false]) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have eN : hcN L f = 3 * (f.length + 1) * (i + 1) + 3 * f.length + 3 := by
      rw [hcN, ← hi]
      ring
    rw [hq_abs_start, List.range'_zero, List.flatMap_nil,
      hq_row_copy i _ f J [] (fun _ _ => rfl), hq_fold_nil, hq_abs_fin_row, eN, List.range'_one,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hcRow, ite_eq_left hi]
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_assoc,
      List.append_nil, Nat.add_zero]
  | succ k ih =>
    intro i hi
    have hne : ¬ i + 1 = L := by omega
    have eB : 3 * (f.length + 1) * (i + 1 + 1) =
        3 * (f.length + 1) * (i + 1) + 3 * f.length + 3 := by ring
    have h := ih (i + 1) (by omega)
    rw [eB] at h
    have eT : ((List.range' (i + 2) (k + 1)).flatMap fun y =>
        hq_tags y ((HG.z, 0) :: (hq_runs f ++ hq_lits J))) =
        some (HG.z, cls (i + 3)) :: (hq_tags (i + 1 + 1) (hq_runs f ++ hq_lits J) ++
          (List.range' (i + 1 + 2) k).flatMap fun y =>
            hq_tags y ((HG.z, 0) :: (hq_runs f ++ hq_lits J))) := rfl
    rw [hq_abs_start, eT, hq_row_copy i _ f J _ (fun _ _ => hq_fold_z _ _ _ _),
      hq_fold_z3 _ _ (hq_cls3 i), List.append_assoc, hq_abs_end, List.append_assoc, hq_abs_next,
      h, List.range'_succ (s := i) (n := k + 1), List.flatMap_cons, List.flatMap_append, hcRow,
      ite_eq_right hne]
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_assoc,
      List.append_nil, Nat.add_zero]

/-- The writer and the counter machine on all the copies. -/
theorem hq_main (f : Cnf) (J : Clause) (L : ℕ) :
    absF (hq_fold (.ini, false, false) ((List.range (L + 1)).flatMap fun y =>
      hq_tags y ((HG.z, 0) :: (hq_runs f ++ hq_lits J)))) 0 0 =
      encodeIS (hcE L f) (hcN L f) 0 := by
  have e0 : ((List.range (L + 1)).flatMap fun y =>
      hq_tags y ((HG.z, 0) :: (hq_runs f ++ hq_lits J))) =
      some (HG.z, cls 1) :: (hq_tags 0 (hq_runs f ++ hq_lits J) ++
        (List.range' 1 L).flatMap fun y =>
          hq_tags y ((HG.z, 0) :: (hq_runs f ++ hq_lits J))) := by
    rw [List.range_eq_range', List.range'_succ]
    rfl
  rw [e0, hq_fold_z1 _ _ rfl, hq_dum_copy]
  cases L with
  | zero =>
    rw [List.range'_zero, List.flatMap_nil, hq_fold_nil, hq_abs_fin_dum, encodeIS, hcE, hcHub,
      ite_eq_left rfl, hcN, show 3 * (f.length + 1) * (0 + 1) = 3 * f.length + 0 + 3 by omega]
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_assoc,
      List.append_nil, Nat.add_zero, List.range_zero, List.replicate_zero]
  | succ L =>
    have e1 : ((List.range' 1 (L + 1)).flatMap fun y =>
        hq_tags y ((HG.z, 0) :: (hq_runs f ++ hq_lits J))) =
        some (HG.z, cls 2) :: (hq_tags (0 + 1) (hq_runs f ++ hq_lits J) ++
          (List.range' (0 + 2) L).flatMap fun y =>
            hq_tags y ((HG.z, 0) :: (hq_runs f ++ hq_lits J))) := rfl
    have h := hq_rows f J (L + 1) L 0 (by omega)
    rw [show 3 * (f.length + 1) * (0 + 1) = 3 * f.length + 3 by omega] at h
    rw [e1, hq_fold_z2 _ _ rfl, List.append_assoc, hq_abs_hub, h, encodeIS, hcE, hcHub,
      ite_eq_right (Nat.succ_ne_zero L), List.range_eq_range']
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_assoc,
      List.append_nil, Nat.add_zero, List.replicate_zero]

/-! ### The specification of the reduction and its computability -/

/-- The reduction maps every bitstring `w` to the code of the graph of the formula decoded from
`w`, with one row for each of the variables below `|w|`. -/
theorem hcRed_spec (w : List Bool) :
    hcRed w = encodeIS (hcE w.length (decodeCnf w)) (hcN w.length (decodeCnf w)) 0 := by
  obtain ⟨J, hJ⟩ := hq_letters w
  obtain ⟨h1, -⟩ := round_spec hTk hSel _ (w.length + 1) HG.z
    (hq_runs (decodeCnf w) ++ hq_lits J) hJ (hq_marks w .s0) rfl (hq_tk _ J)
  rw [hcRed, hq_filter, h1, hq_wd_run, hq_rnd_fst]
  exact hq_main _ _ _

theorem hcRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits hcRed) := by
  have h1 := Universal.transducerComputable (id : List Bool → List Bool) hrδ hrFin .s0
  obtain ⟨h2⟩ := round_computable hTk hSel
  have h3 := Universal.transducerComputable
    (id : List (Option (Lt (Option (HG × Fin 4)))) → _) hwδ hwFin (.ini, false, false)
  obtain ⟨h4⟩ := absComputable
  exact CSat.computable_congr
    (compComputableInPolyTime (compComputableInPolyTime (compComputableInPolyTime h1 h2) h3) h4)
    fun _ => rfl

end DHam

end

/-! ## Part 9. Assembly: membership in NP, the pure reduction theorem and the theorems -/

section

open Turing Computability

namespace DHam

open CnfS ISet Clq

/-! ### Membership in NP -/

/-- The verifier accepts the pair `(x, c)` exactly when the entries of the
certificate `c` list a Hamiltonian cycle of the instance decoded from `x`. -/
theorem hV_iff (x c : List Bool) :
    hV (x, c) = true ↔ HamList (fun u v => (u, v) ∈ (decodeIS x).1)
      (fun v => v < (decodeIS x).2.1) (certList c) := by
  obtain ⟨E', hE, h⟩ := hV_spec x c
  rw [h, accB_iff]
  rcases hE with rfl | h0
  · exact Iff.rfl
  · rw [h0]
    exact hamList_congr fun a _ ha _ => absurd ha (Nat.not_lt_zero a)

/-- Soundness of the verifier, for every certificate. -/
theorem hV_sound (x c : List Bool) (h : hV (x, c) = true) : x ∈ DirHamCycle :=
  (hasHamCycle_iff_list _ _).2 ⟨certList c, (hV_iff x c).1 h⟩

/-- Completeness of the verifier: a member has an accepted certificate of
length at most `|x| ^ 2`, the list of the vertices of a Hamiltonian cycle. -/
theorem hV_complete (x : List Bool) (h : x ∈ DirHamCycle) :
    ∃ c : List Bool, c.length ≤ x.length * x.length ∧ hV (x, c) = true := by
  obtain ⟨l, hl⟩ := (hasHamCycle_iff_list _ _).1 h
  refine ⟨encCert l, ?_, ?_⟩
  · have h1 := encCert_length_le l (decodeIS x).2.1 fun v hv => (hl.2.1 v).1 hv
    have h2 : l.length = (decodeIS x).2.1 := hamList_length_lt hl
    have h3 : (decodeIS x).2.1 ≤ x.length := vf_decG_le x .e0
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul h3 h3)
  · rw [hV_iff, certList_encCert]
    exact hl

/-- Correctness of the verifier. -/
theorem hV_correct (x : List Bool) :
    x ∈ DirHamCycle ↔ ∃ c : List Bool, c.length ≤ x.length * x.length ∧ hV (x, c) = true :=
  ⟨hV_complete x, fun ⟨c, _, h⟩ => hV_sound x c h⟩

/-! ### Sanity checks of the verifier (evaluated by the kernel) -/

/-- The verifier accepts the directed triangle with the certificate
`0, 1, 2`. -/
theorem hV_accepts_triangle :
    hV (encodeIS [(0, 1), (1, 2), (2, 0)] 3 0, encCert [0, 1, 2]) = true := by
  decide +kernel

/-- A repeated vertex is rejected. -/
theorem hV_rejects_repeated :
    hV (encodeIS [(0, 1), (1, 2), (2, 0)] 3 0, encCert [0, 1, 1]) = false := by
  decide +kernel

/-- A missing vertex is rejected. -/
theorem hV_rejects_missing :
    hV (encodeIS [(0, 1), (1, 2), (2, 0)] 3 0, encCert [0, 1]) = false := by
  decide +kernel

/-- A step that is not an arc is rejected: the list `0, 2, 1` runs against
the arcs of the triangle. -/
theorem hV_rejects_nonArc :
    hV (encodeIS [(0, 1), (1, 2), (2, 0)] 3 0, encCert [0, 2, 1]) = false := by
  decide +kernel

/-- A wrong closing step is rejected: on the path `0 → 1 → 2` the list
`0, 1, 2` fails only at the step from the last entry to the first. -/
theorem hV_rejects_closing :
    hV (encodeIS [(0, 1), (1, 2)] 3 0, encCert [0, 1, 2]) = false := by
  decide +kernel

/-! ### The pure reduction theorem -/

/-- The gadget graph with `L` rows and `K` clauses has a Hamiltonian cycle
exactly when the rows can be given directions such that every clause has a
row whose direction agrees with an occurrence. -/
theorem gad_iff (L K : ℕ) (P N : ℕ → ℕ → Prop) :
    (∃ l : List HV, HamList (GArc L K P N) (GValid L K) l) ↔
      ∃ d : ℕ → Bool, ∀ q < K, ∃ i < L, (d i = true ∧ P i q) ∨ (d i = false ∧ N i q) := by
  constructor
  · rintro ⟨l, hl⟩
    have hsub : [HV.h0, HV.h1, HV.h2].Subperm l := by
      refine List.subperm_of_subset (by decide) fun v hv => (hl.2.1 v).2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> exact trivial
    have h3 : 3 ≤ l.length := hsub.length_le
    obtain ⟨nx, pv, H⟩ := hamList_succ hl h3
    exact gad_sound L K P N nx pv H
  · rintro ⟨d, h⟩
    exact gad_complete L K P N d h

/-- The graph `(hcN L f, hcE L f)` is the gadget graph of the formula `f`,
renumbered. -/
theorem hasHam_hcE (L : ℕ) (f : Cnf) :
    HasHamCycle (hcN L f) (hcE L f) ↔
      ∃ l : List HV, HamList (GArc L f.length (hcPos f) (hcNeg f)) (GValid L f.length) l := by
  rw [hasHamCycle_iff_list]
  constructor
  · rintro ⟨l, hl⟩
    have hex : ∀ u, u < hcN L f → ∃ a, GValid L f.length a ∧ gnum f.length a = u :=
      fun u hu => gnum_surj hu
    have hne : Nonempty HV := ⟨HV.h0⟩
    choose! g hg using hex
    refine ⟨l.map g, hamList_map g ?_ ?_ ?_ hl⟩
    · intro a b ha hb hab
      have e := congrArg (gnum f.length) hab
      rw [(hg a ha).2, (hg b hb).2] at e
      exact e
    · intro v
      constructor
      · intro hv
        have hlt : gnum f.length v < hcN L f := gnum_lt hv
        exact ⟨gnum f.length v, hlt, gnum_inj (hg _ hlt).1 hv (hg _ hlt).2⟩
      · rintro ⟨a, ha, rfl⟩
        exact (hg a ha).1
    · intro a b ha hb hab
      obtain ⟨x, y, hxy, hx, hy⟩ := (mem_hcE L f a b).1 hab
      have vx := (garc_valid hxy).1
      have vy := (garc_valid hxy).2
      have ex : g a = x := gnum_inj (hg a ha).1 vx ((hg a ha).2.trans hx.symm)
      have ey : g b = y := gnum_inj (hg b hb).1 vy ((hg b hb).2.trans hy.symm)
      rw [ex, ey]
      exact hxy
  · rintro ⟨l, hl⟩
    refine ⟨l.map (gnum f.length),
      hamList_map (gnum f.length) (fun a b ha hb h => gnum_inj ha hb h) ?_ ?_ hl⟩
    · intro u
      constructor
      · intro hu
        exact gnum_surj hu
      · rintro ⟨a, ha, rfl⟩
        exact gnum_lt ha
    · intro a b _ _ hab
      exact (mem_hcE L f _ _).2 ⟨a, b, hab, rfl, rfl⟩

/-- The pure reduction theorem: for a formula `f` all of whose variables are
below `L`, the graph with `hcN L f` vertices and the arc list `hcE L f` has
a Hamiltonian cycle exactly when `f` is satisfiable. -/
theorem hcE_correct (L : ℕ) (f : Cnf) (hv : ∀ c ∈ f, ∀ l ∈ c, l.2 < L) :
    HasHamCycle (hcN L f) (hcE L f) ↔ Satisfiable f := by
  rw [hasHam_hcE, gad_iff, sat_iff_dir L f hv]

/-- Every arc of the graph of a formula joins two vertices. -/
theorem hcE_lt (L : ℕ) (f : Cnf) : ∀ e ∈ hcE L f, e.1 < hcN L f ∧ e.2 < hcN L f := by
  rintro ⟨u, v⟩ he
  obtain ⟨a, b, hab, rfl, rfl⟩ := (mem_hcE L f u v).1 he
  exact ⟨gnum_lt (garc_valid hab).1, gnum_lt (garc_valid hab).2⟩

/-- The graph of a formula has no loop. -/
theorem hcE_noLoop (L : ℕ) (f : Cnf) : ∀ e ∈ hcE L f, e.1 ≠ e.2 := by
  rintro ⟨u, v⟩ he huv
  obtain ⟨a, b, hab, rfl, rfl⟩ := (mem_hcE L f u v).1 he
  have e := gnum_inj (garc_valid hab).1 (garc_valid hab).2 huv
  subst e
  cases hab

/-! ### The reduction -/

/-- The reduction maps the empty string to the code of the directed
triangle. -/
theorem hcRed_nil : hcRed [] = encodeIS [(0, 1), (1, 2), (2, 0)] 3 0 := by
  decide +kernel

/-- The graph of the formula `x₀ ∨ ¬x₀` with one row: the clause path
`0 → 1 → 2`, the hub path `3 → 4 → 5`, the entry `6`, the row `7, 8, 9, 10`
and the exit `11`. -/
theorem hcE_example :
    hcE 1 [[(true, 0), (false, 0)]] =
      [(0, 1), (1, 2), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 7), (8, 9), (9, 8),
        (9, 10), (10, 9), (8, 0), (2, 9), (9, 0), (2, 8), (6, 10), (7, 11), (10, 11),
        (11, 3)] := by
  decide +kernel

/-- Correctness of the reduction, for every bitstring. -/
theorem hcRed_mem (w : List Bool) : w ∈ CnfSat ↔ hcRed w ∈ DirHamCycle := by
  rw [hcRed_spec, encodeIS_mem_dirHamCycle]
  exact (hcE_correct w.length (decodeCnf w) (decode_var_lt w)).symm

end DHam

/-! ### The theorems -/

/-- Directed Hamiltonian Cycle is in NP. -/
theorem inNP_dirHamCycle : InNP DirHamCycle :=
  ⟨DHam.hV, Polynomial.X * Polynomial.X, DHam.hV_computable, fun x => by
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    exact DHam.hV_correct x⟩

theorem cnfSat_reducible_dirHamCycle : PolyTimeReducible CnfSat DirHamCycle :=
  ⟨DHam.hcRed, DHam.hcRed_computable, DHam.hcRed_mem⟩

theorem npHard_dirHamCycle : NPHard DirHamCycle :=
  npHard_of_reducible npHard_cnfSat cnfSat_reducible_dirHamCycle

theorem dirHamCycle_npComplete : NPComplete DirHamCycle :=
  ⟨inNP_dirHamCycle, npHard_dirHamCycle⟩

theorem pEqNP_iff_inP_dirHamCycle : PEqNP ↔ InP DirHamCycle :=
  pEqNP_iff_npComplete_inP dirHamCycle_npComplete

end

#print axioms inNP_dirHamCycle
#print axioms cnfSat_reducible_dirHamCycle
#print axioms npHard_dirHamCycle
#print axioms dirHamCycle_npComplete
#print axioms pEqNP_iff_inP_dirHamCycle
#print axioms DHam.hgIdx_lt
#print axioms DHam.hgDec_idx
#print axioms DHam.vtIdx_lt
#print axioms DHam.vtDec_idx
#print axioms DHam.hs_chain_iff
#print axioms DHam.hs_chain_iff_getElem
#print axioms DHam.hs_chain_getElem
#print axioms DHam.hs_chain_imp_mem
#print axioms DHam.hamList_iff_chain
#print axioms DHam.hamList_iff_getElem
#print axioms DHam.hasHamCycle_iff_list
#print axioms DHam.hs_next_arc
#print axioms DHam.hs_prev_arc
#print axioms DHam.hs_mod_succ_succ_ne
#print axioms DHam.hs_next_next_ne
#print axioms DHam.hamList_succ
#print axioms DHam.hamList_congr
#print axioms DHam.hamList_map
#print axioms DHam.hamList_length_lt
#print axioms DHam.encodeIS_mem_dirHamCycle
#print axioms DHam.hasHamCycle_zero
#print axioms DHam.hasHamCycle_one
#print axioms DHam.hasHamCycle_two
#print axioms DHam.hasHamCycle_congr
#print axioms DHam.hasHamCycle_filter
#print axioms DHam.hs_mod_succ_ne
#print axioms DHam.hasHamCycle_noLoop
#print axioms DHam.hasHamCycle_out
#print axioms DHam.mem_dirHamCycle_of_zero
#print axioms DHam.nil_mem_dirHamCycle
#print axioms DHam.triangle_mem_dirHamCycle
#print axioms DHam.reversed_notMem_dirHamCycle
#print axioms DHam.twoCycles_notMem_dirHamCycle
#print axioms DHam.path_notMem_dirHamCycle
#print axioms DHam.dirHamCycle_ne_zero
#print axioms DHam.dirHamCycle_ne_top
#print axioms DHam.hs_perm_of_hamList
#print axioms DHam.hs_hamList_of_perm
#print axioms DHam.hasHamCycle_iff_perm
#print axioms DHam.gs_vsep
#print axioms DHam.gs_vva
#print axioms DHam.gs_vvb
#print axioms DHam.gs_out_tin
#print axioms DHam.gs_in_ci
#print axioms DHam.gs_out_sep
#print axioms DHam.gs_in_sep
#print axioms DHam.gs_out_va
#print axioms DHam.gs_out_vb
#print axioms DHam.gs_arc
#print axioms DHam.gs_arcp
#print axioms DHam.gs_np
#print axioms DHam.gs_pn
#print axioms DHam.gs_two
#print axioms DHam.gs_inj
#print axioms DHam.gs_nx_tin
#print axioms DHam.gs_pv_ci
#print axioms DHam.gs_nx_sep
#print axioms DHam.gs_pv_sep
#print axioms DHam.gs_nx_va
#print axioms DHam.gs_nx_vb
#print axioms DHam.gs_r_first
#print axioms DHam.gs_r_sep
#print axioms DHam.gs_r_vb
#print axioms DHam.gs_r_all
#print axioms DHam.gs_right
#print axioms DHam.gs_l_last
#print axioms DHam.gs_l_sep
#print axioms DHam.gs_l_va
#print axioms DHam.gs_l_all
#print axioms DHam.gs_left
#print axioms DHam.gad_sound
#print axioms DHam.gc_fwd_succ
#print axioms DHam.gc_bwd_succ
#print axioms DHam.gc_rows_succ
#print axioms DHam.gc_fwd_append
#print axioms DHam.gc_bwd_append
#print axioms DHam.gc_rows_append
#print axioms DHam.gc_det_chain_fwd
#print axioms DHam.gc_det_chain_bwd
#print axioms DHam.gc_fwd_chain
#print axioms DHam.gc_bwd_chain
#print axioms DHam.gc_rows_chain
#print axioms DHam.gc_det_mem
#print axioms DHam.gc_inF_zero
#print axioms DHam.gc_inF_succ
#print axioms DHam.gc_inB_zero
#print axioms DHam.gc_inB_succ
#print axioms DHam.gc_inR_zero
#print axioms DHam.gc_inR_succ_fwd
#print axioms DHam.gc_inR_succ_bwd
#print axioms DHam.gc_inR_not_inF
#print axioms DHam.gc_inR_not_inB
#print axioms DHam.gc_fwd_mem
#print axioms DHam.gc_bwd_mem
#print axioms DHam.gc_rows_mem
#print axioms DHam.gc_fwd_nodup
#print axioms DHam.gc_bwd_nodup
#print axioms DHam.gc_rows_nodup
#print axioms DHam.gad_complete
#print axioms DHam.gn_num
#print axioms DHam.gn_off_lt
#print axioms DHam.gn_blk_le
#print axioms DHam.gn_blk_off
#print axioms DHam.garc_valid
#print axioms DHam.gnum_lt
#print axioms DHam.gnum_inj
#print axioms DHam.gn_surj_zero
#print axioms DHam.gn_surj_succ
#print axioms DHam.gnum_surj
#print axioms DHam.hcOcc_iff
#print axioms DHam.sat_iff_dir
#print axioms DHam.gn_mem_E
#print axioms DHam.gn_mem_cl
#print axioms DHam.gn_mem_hub
#print axioms DHam.gn_mem_slot
#print axioms DHam.gn_mem_slots
#print axioms DHam.gn_mem_row
#print axioms DHam.gn_tin_zero
#print axioms DHam.gn_tin_succ
#print axioms DHam.gn_sep_succ
#print axioms DHam.gn_cl_img
#print axioms DHam.gn_hub_img
#print axioms DHam.gn_slot_img
#print axioms DHam.gn_row_img
#print axioms DHam.gn_cl_sub
#print axioms DHam.gn_hub_sub
#print axioms DHam.gn_row_sub
#print axioms DHam.gn_slot_sub
#print axioms DHam.gn_arc_mem
#print axioms DHam.mem_hcE
#print axioms DHam.vq_certAux_run
#print axioms DHam.vq_encCert_cons
#print axioms DHam.certList_encCert
#print axioms DHam.encCert_length_le
#print axioms DHam.vq_isChain_zip
#print axioms DHam.vq_zip_snoc
#print axioms DHam.vq_chain_iff
#print axioms DHam.vq_mem_cycPairs
#print axioms DHam.vq_accB_iff_err
#print axioms DHam.vq_errAt_ne
#print axioms DHam.vq_errAt_eq
#print axioms DHam.accB_iff
#print axioms DHam.vm_cert_run
#print axioms DHam.vm_pack_run
#print axioms DHam.vm_lift_letters
#print axioms DHam.vm_lift_marks
#print axioms DHam.vm_lift_wd
#print axioms DHam.vm_cert_marks
#print axioms DHam.vm_cert_letters
#print axioms DHam.vm_wd_append
#print axioms DHam.vm_runs_eq
#print axioms DHam.vm_pack_spec
#print axioms DHam.vm_tail_ne
#print axioms DHam.vm_tk0
#print axioms DHam.vm_tk1
#print axioms DHam.vm_rounds
#print axioms DHam.vm_fold_append
#print axioms DHam.vm_fold_flat
#print axioms DHam.vm_wr_filter
#print axioms DHam.vm_wr_units
#print axioms DHam.vm_wr_wd
#print axioms DHam.vm_rnd1
#print axioms DHam.vm_rnd_tags
#print axioms DHam.vm_dec_one
#print axioms DHam.vm_dec_zero
#print axioms DHam.vm_wr_arcs
#print axioms DHam.vm_wr_ents
#print axioms DHam.vm_tags_tail
#print axioms DHam.vm_copy_run
#print axioms DHam.vm_ent_arc
#print axioms DHam.vm_ent_isN
#print axioms DHam.vm_ent_gt
#print axioms DHam.vm_cnt_true
#print axioms DHam.vm_ent_cnt
#print axioms DHam.vm_dec_pair
#print axioms DHam.vm_cyc_ents
#print axioms DHam.vm_cyc_all
#print axioms DHam.vm_any_mem
#print axioms DHam.vm_err_eq
#print axioms DHam.vm_verdict
#print axioms DHam.vm_copy
#print axioms DHam.vm_writer
#print axioms DHam.vm_acc
#print axioms DHam.hV_spec
#print axioms DHam.vm_hVe_computable
#print axioms DHam.hV_computable
#print axioms DHam.hq_lits_snoc
#print axioms DHam.hq_runs_cons
#print axioms DHam.hq_reader
#print axioms DHam.hq_s0
#print axioms DHam.hq_letters
#print axioms DHam.hq_marks
#print axioms DHam.hq_tk
#print axioms DHam.hq_none
#print axioms DHam.hq_unit
#print axioms DHam.hq_filter
#print axioms DHam.hq_units
#print axioms DHam.hq_wd_run
#print axioms DHam.hq_rnd_fst
#print axioms DHam.hq_fold_z1
#print axioms DHam.hq_fold_z2
#print axioms DHam.hq_fold_z3
#print axioms DHam.hq_fold_l
#print axioms DHam.hq_fold_c_dum
#print axioms DHam.hq_fold_c_row
#print axioms DHam.hq_numI
#print axioms DHam.hq_numT
#print axioms DHam.hq_numC
#print axioms DHam.hq_arc
#print axioms DHam.hq_arc_II
#print axioms DHam.hq_arc_IT
#print axioms DHam.hq_arc_TI
#print axioms DHam.hq_arc_CI
#print axioms DHam.hq_abs_cl
#print axioms DHam.hq_abs_hub
#print axioms DHam.hq_abs_start
#print axioms DHam.hq_abs_slot
#print axioms DHam.hq_abs_end
#print axioms DHam.hq_abs_next
#print axioms DHam.hq_abs_trail
#print axioms DHam.hq_abs_fin_dum
#print axioms DHam.hq_abs_fin_row
#print axioms DHam.hq_fold_nil
#print axioms DHam.hq_tags_lits_cons
#print axioms DHam.hq_tags_append
#print axioms DHam.hq_tags_runs_cons
#print axioms DHam.hq_fold_z
#print axioms DHam.hq_junk
#print axioms DHam.hq_dum_flags
#print axioms DHam.hq_dum_body
#print axioms DHam.hq_dum_copy
#print axioms DHam.hq_row_lits
#print axioms DHam.hq_row_body
#print axioms DHam.hq_row_copy
#print axioms DHam.hq_cls3
#print axioms DHam.hq_rows
#print axioms DHam.hq_main
#print axioms DHam.hcRed_spec
#print axioms DHam.hcRed_computable
#print axioms DHam.hV_iff
#print axioms DHam.hV_sound
#print axioms DHam.hV_complete
#print axioms DHam.hV_correct
#print axioms DHam.hV_accepts_triangle
#print axioms DHam.hV_rejects_repeated
#print axioms DHam.hV_rejects_missing
#print axioms DHam.hV_rejects_nonArc
#print axioms DHam.hV_rejects_closing
#print axioms DHam.gad_iff
#print axioms DHam.hasHam_hcE
#print axioms DHam.hcE_correct
#print axioms DHam.hcE_lt
#print axioms DHam.hcE_noLoop
#print axioms DHam.hcRed_nil
#print axioms DHam.hcE_example
#print axioms DHam.hcRed_mem

end PvsNpCertificates
