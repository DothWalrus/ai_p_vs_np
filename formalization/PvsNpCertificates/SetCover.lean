module

public import PvsNpCertificates.HittingSet
import Mathlib.Tactic

/-!
NP-completeness of SET COVER, for the classes of `Statement.lean`:

    theorem hittingSet_reducible_setCover : PolyTimeReducible HittingSet SetCover
    theorem inNP_setCover : InNP SetCover
    theorem npHard_setCover : NPHard SetCover
    theorem setCover_npComplete : NPComplete SetCover
    theorem pEqNP_iff_inP_setCover : PEqNP ↔ InP SetCover

All five are proved unconditionally in this file, on top of
`hittingSet_npComplete` (`HittingSet.lean`). Every stage is complete: the
semantics and the soundness of the code format, the combinatorial correctness
of the transposition in both directions, the transposition as a
polynomial-time function with its specification for every bitstring,
hardness, and membership in NP by a verifier. Nothing is conditional and
nothing is left unproved. This is classical material (Karp 1972). Nothing
here bears on whether P = NP.

Three further statements, `cnfSat_reducible_setCover`,
`threeSat_reducible_setCover` and `setCover_reducible_hittingSet`, are
corollaries of NP-hardness and membership in NP: their reductions pass
through the generic chain of `Universal.lean` and `CircuitSat.lean`. They are
generic, not gadget reductions. In particular the reduction from Set Cover to
Hitting Set by transposition is not formalized as a map between the two code
formats (the element code of `HittingSet.lean` writes a parity bit before the
units of a number, which a finite-state writer cannot produce from a unary
run); membership in NP is proved by a verifier instead, whose formula is the
same transposition.

## The language

Semantic objects. A family is a list of lists of natural numbers,
`G : List (List ℕ)`; a universe is `{0, …, n - 1}`; the predicate is the one
of `HittingSet.lean`:

    def HSet.HasSetCover (G : List (List ℕ)) (n k : ℕ) : Prop :=
      ∃ I : Finset ℕ, I.card ≤ k ∧ (∀ i ∈ I, i < G.length) ∧
        ∀ u < n, ∃ i ∈ I, u ∈ G.getD i []

`I` is the set of the positions of the chosen sets. Equivalent forms:
`SCov.hasSetCover_iff_biUnion` (the universe is contained in the union of
the chosen sets, as finite sets) and `SCov.hasSetCover_iff_subfamily` (some
list of at most `k` members of the family covers the universe).

The code format (`namespace SCov`). The budget in unary, `false`, the size of
the universe in unary, `false`, then the family in the code format of
formulas of `CnfSat.lean`, a set being written as a clause and the element
`u` as the positive literal of the variable `u`:

    def encodeSC (G : List (List ℕ)) (n k : ℕ) : List Bool :=
      List.replicate k true ++ false :: (List.replicate n true ++ false ::
        encodeCnf (G.map (List.map fun u => (true, u))))

So the element `u` is written `true`, `true`, `true ^ u`, `false`; a set is
the codes of its elements followed by `false`; the family is the
concatenation of the codes of its sets. The total decoder:

    def decodeSC (w : List Bool) : List (List ℕ) × ℕ × ℕ :=
      ((decodeCnf (hsTl (hsTl w))).map (List.map Prod.snd), hsK (hsTl w), hsK w)

    def SetCover : Language Bool :=
      {w | HSet.HasSetCover (SCov.decodeSC w).1 (SCov.decodeSC w).2.1 (SCov.decodeSC w).2.2}

(`HSet.hsK` is the length of the leading run of `true`, `HSet.hsTl` is what
follows the first `false`.) Soundness with respect to the semantics:
`decodeSC (encodeSC G n k) = (G, n, k)` (`SCov.decodeSC_encodeSC`), hence
`encodeSC G n k ∈ SetCover ↔ HasSetCover G n k`
(`SCov.encodeSC_mem_setCover`), and the code is injective
(`SCov.encodeSC_injective`).

Conventions a reader must know.

* The universe is explicit: `{0, …, n - 1}` with `n` written in the code. It
  is not the union of the family. Elements `≥ n` may occur in the sets and
  have no effect, as have the order of the elements and repetitions inside a
  set (`SCov.hasSetCover_congr_sets`). A repeated set does not help
  (`SCov.hasSetCover_append_dup`); the chosen positions are distinct but two
  of them may hold equal sets.
* The empty universe is covered by no set at all, for every family and
  budget (`SCov.hasSetCover_zero_universe`); with budget `0` only the empty
  universe is covered (`SCov.hasSetCover_zero_budget`). An element of the
  universe that lies in no set makes a no-instance
  (`SCov.not_hasSetCover_of_uncovered`). When the budget is at least the
  number of sets, the instance is a yes-instance exactly when every element
  of the universe lies in some set (`SCov.hasSetCover_of_length_le`).
* All numbers are unary; binary variants are not formalized. The code differs
  from the one of `HittingSet.lean`, where an element is written with a
  parity bit and half of the number: here an element is a plain unary number
  after the two bits `true`, `true`.
* Membership of an ill-formed string is membership of the instance that the
  total decoder returns. A string without `false` has `n = 0` and is in the
  language (`SCov.replicate_mem_setCover`), in particular the empty string
  (`SCov.nil_mem_setCover`). A string with exactly one `false` has the empty
  family and is in the language exactly when no `true` follows that `false`.
  After the second `false` the string is read by `CnfS.decodeCnf`: the second
  bit of an element (the sign bit of a literal) is ignored, so it may be
  `false` (`SCov.decodeSC_sign`), and whatever follows the last complete set
  is dropped, so an unfinished last set, with its complete and incomplete
  elements, is ignored.

## Outline of the proof

One function, the transposition `SCov.scT hs`, serves hardness and
membership. No new Turing machine is written: it is a composition of
finite-state transducers (`Universal.transducerComputable`), the counter
machine of `CnfSat.lean` (`CnfS.absF`, `CnfS.absComputable`) and one round of
`Clique.lean` (`Clq.roundF`, `Clq.round_spec`).

1. The incidence list (Part 3, `SCov.scQ hs`, `SCov.scQ_spec`, for every
   bitstring). A transducer and the counter machine rewrite a code as the
   code of a graph (`ISet.encodeIS`): an edge `(0, 0)` for every unit of the
   budget; an edge `(e + 1, j)` for every element `e` of the set number `j`
   (the counter holds `j`); the number of vertices `n'`; and as last run the
   number `m` of complete sets. With `hs = false` the input is a Set Cover
   code and `n' = n`. With `hs = true` the input is a Hitting Set code:
   there is no universe, the element is `HSet.litEl` of the literal, and
   `n' = 2 |v|` where `v` is the family part of the string, a bound on the
   elements. An unfinished last set leaves junk edges `(a, m)` with `a ≥ 1`;
   they are the list `J` in the statements below.
2. The round and the writer (Part 4). Clique's reader `Clq.t0δ` turns the
   graph code into a word of runs and `n' + 1` marks (`SCov.sw_reader`, for
   every edge list; `Clq.reader_spec` is not enough when `n' = 0`). One round
   repeats the word once per mark and compares every run with the copy index
   `i`. The writer `SCov.sδ` writes in copy `0` a unit for every edge with
   first endpoint `0`, `false`, the last run, `false`; in a copy `i ≥ 1` the
   clause of the positive literals of the second endpoints of the edges with
   first endpoint `i`; and after the last copy, if `n' ≥ 1`, the clause
   `¬ m`. So (`SCov.scT_spec`, for every bitstring)

       scT hs w = true ^ k, false, true ^ m, false,
                  encodeCnf (trCnf (the edges) n' m)

   where clause number `u < n'` of `SCov.trCnf` lists the sets containing
   `u`.
3. Hardness (Part 2 and Part 5). `SCov.scRed = SCov.scT true`. For a Hitting
   Set instance `(F, k)` the output decodes (`SCov.scRed_decode`) to the
   budget `k`, the universe `{0, …, |F| - 1}` of the positions of the sets of
   `F`, and the family whose set number `e < 2 |v|` lists the positions of
   the sets of `F` containing `e`, followed by junk: possibly the element
   `|F|` in some sets, and one last set `{|F|}`; the junk lies outside the
   universe. `SCov.sp_hard`: this instance has a cover with at most `k` sets
   exactly when `F` has a hitting set with at most `k` elements; it rests on
   `HSet.hasHit_iff_hasSetCover_dual` and on `SCov.sp_congr`. An empty set of
   `F` gives a universe element lying in no set, a no-instance on both sides.
   `SCov.scRed_mem`: `w ∈ HittingSet ↔ scRed w ∈ SetCover` for every
   bitstring.
4. Membership in NP (Part 2 and Part 5). A certificate `c` marks the set
   number `i` at position `i`. The verifier `SCov.scV` is the conjunction
   (`bothComputableInPolyTime`) of two tests. (a) The formula
   `SCov.scForm x`, which is `scT false x` without its two leading runs
   (`SCov.scForm_spec`), holds for `c`; its value is computed through
   `CnfS.ccRed` and `CSat.evalCode` (`CnfS.cc_eval`). Its clause `u < n`
   says that a marked set contains `u`, and its last clause that position
   `m` is not marked, which neutralizes the junk edges. (b) At most `k`
   positions are marked: the test `HSet.hsVB` of `HittingSet.lean`, since
   both codes start with the budget. `SCov.sp_cert` is the combinatorial
   statement and `SCov.scV_correct`: `x ∈ SetCover` exactly when some
   certificate of length at most `|x|` is accepted. The bound is honest
   because the number of complete sets is at most `|x|`
   (`SCov.sp_decode_length_le`).
5. Soundness of the code format, sanity checks
   (`SCov.chain_mem_setCover`, `SCov.disjoint_notMem_setCover`,
   `SCov.emptyFamily_notMem_setCover`, `SCov.setCover_ne_zero`,
   `SCov.setCover_ne_top`) and the theorems (Part 5).

Hypotheses of helper theorems: `SCov.sp_hard` and `SCov.sp_cert` take the
junk list `J` with the hypothesis that every junk edge has second endpoint
the number of clauses, `sp_hard` also a bound `N` on the elements, `sp_cert`
a bound `L` on the number of clauses; `SCov.sw_spec` takes the hypothesis
that the letters of the word spell the runs after one round. The
specifications `scQ_spec`, `scT_spec`, `scRed_decode`, `scForm_spec` supply
these for every bitstring, with `J` existentially quantified.

## What is not proved

* The variant in which the universe is the union of the family (Karp's
  formulation) is not formalized as a language, nor is its equivalence with
  the explicit universe as a reduction.
* No strict format is treated: ill-formed strings are members or not as
  described above. No binary encoding is treated.
* The transposition is not shown to be an involution on codes, and the
  textbook reductions from Vertex Cover or 3-SAT to Set Cover are not
  formalized as machines.

## Rejected alternatives

* The code of `HittingSet.lean` for the family (parity bit, then half of the
  number): the writer would have to announce the parity of a set number
  before copying its units.
* The universe as the union of the family: a Hitting Set instance with an
  empty set is a no-instance for every budget, while such a Set Cover
  instance is a yes-instance for a large budget, and the budget precedes the
  family in the code.
* A code that lists, for every element, the sets containing it: this would
  be Hitting Set renamed.
* A reduction from Dominating Set (closed neighbourhoods): an edge must be
  used from both endpoints, and the first endpoint has been read when the
  second is compared with the copy index.
* Membership in NP by a reduction to Hitting Set (see above), and a
  certificate aligned with the instance.
-/

@[expose] public section

namespace PvsNpCertificates

/-! ## Part 1. The language and the definitions of the machines -/

section

open Turing Computability

namespace SCov

open CnfS ISet Clq HSet

/-! ### The code format -/

/-- The code of an instance: the budget `k` in unary, `false`, the size `n`
of the universe in unary, `false`, and the family written as a formula code,
the element `u` being the positive literal of the variable `u`. -/
def encodeSC (G : List (List ℕ)) (n k : ℕ) : List Bool :=
  List.replicate k true ++ false :: (List.replicate n true ++ false ::
    encodeCnf (G.map (List.map fun u => (true, u))))

/-- The total decoder: (family, size of the universe, budget). The sign bit
of an element is ignored. -/
def decodeSC (w : List Bool) : List (List ℕ) × ℕ × ℕ :=
  ((decodeCnf (hsTl (hsTl w))).map (List.map Prod.snd), hsK (hsTl w), hsK w)

end SCov

/-- SET COVER: the bitstrings whose decoded universe `{0, …, n - 1}` is
covered by at most `k` sets of the decoded family. -/
def SetCover : Language Bool :=
  {w | HSet.HasSetCover (SCov.decodeSC w).1 (SCov.decodeSC w).2.1 (SCov.decodeSC w).2.2}

namespace SCov

open CnfS ISet Clq HSet

/-! ### The incidence list -/

/-- The states of the first transducer: the budget, the size of the
universe, and the three states of the tokeniser of the family. -/
inductive PQ
  | K
  | N
  | tok
  | sign
  | run
  deriving DecidableEq

instance pq_fintype : Fintype PQ :=
  ⟨{.K, .N, .tok, .sign, .run}, fun x => by cases x <;> simp⟩

/-- In a Hitting Set code every bit of the family adds two to the second
counter. -/
def qBump (hs : Bool) : List AbsI := if hs then [.tick, .down, .tick, .down] else []

/-- The end of the incidence list: the second counter, then the number of
complete sets. -/
def qTrail : List AbsI := [.lit false, .emitT, .lit false, .emitC]

/-- The first transducer. It writes instructions for the counter machine
whose output is the code of a graph: an edge `(0, 0)` for every unit of the
budget and an edge `(e + 1, j)` for every element `e` of the set number `j`.
With `hs = false` the input is a Set Cover code; with `hs = true` it is a
Hitting Set code (no universe, elements written with a parity bit). -/
def qδ (hs : Bool) : PQ → Bool → PQ × List AbsI
  | .K, true => (.K, [.lit true, .lit false, .lit false])
  | .K, false => (if hs then .tok else .N, [])
  | .N, true => (.N, [.tick, .down])
  | .N, false => (.tok, [])
  | .tok, false => (.tok, qBump hs ++ [.tick])
  | .tok, true => (.sign, qBump hs)
  | .sign, s => (.run, qBump hs ++ (.lit true :: .lit true ::
      (if hs && !s then [.lit true] else [])))
  | .run, true => (.run, qBump hs ++ (.lit true :: (if hs then [.lit true] else [])))
  | .run, false => (.tok, qBump hs ++ [.lit false, .emitC, .lit false])

/-- The end-of-input output: an unfinished element is closed. -/
def qFin : PQ → List AbsI
  | .run => .lit false :: .emitC :: .lit false :: qTrail
  | _ => qTrail

/-- The incidence list of a code, as the code of a graph. -/
def scQ (hs : Bool) (w : List Bool) : List Bool :=
  absF (Universal.trRun (qδ hs) qFin .K w) 0 0

/-! ### The transposed family -/

/-- No run is followed by the copy index. -/
def selN : T0 → Bool := fun _ => false

/-- The states of the writer. In the first copy: the edges (`H0`, `HB`), the
number of vertices (`HN`), the last run (`HK`). In the other copies: the
first endpoint (`A`), the second endpoint (`B0` ignored, `B1` copied), the
rest (`Z`), and in the last copy the rest (`L`, `LK`). -/
inductive SQ
  | H0
  | HB
  | HN
  | HK
  | A
  | B0
  | B1
  | Z
  | L
  | LK
  deriving DecidableEq

instance sq_fintype : Fintype SQ :=
  ⟨{.H0, .HB, .HN, .HK, .A, .B0, .B1, .Z, .L, .LK}, fun x => by cases x <;> simp⟩

/-- The writer. In the copy `0` it writes a unit for every edge whose first
endpoint is `0`, `false`, the last run, `false`. In a copy `i ≥ 1` it writes
the clause of the positive literals of the second endpoints of the edges
whose first endpoint is `i`. After the last copy, if it is not the copy `0`,
it writes the clause consisting of the negative literal of the last run. -/
def sδ : SQ → Option (Lt (Option (T0 × Fin 4))) → SQ × List Bool
  | s, none => (s, [])
  | _, some (.e (some (.rz, r))) => (if r.val = 1 then .H0 else .A, [])
  | .H0, some (.e (some (.ra, r))) => (.HB, if r.val = 1 then [true] else [])
  | .HB, some (.e (some (.rb, _))) => (.H0, [])
  | .H0, some (.e (some (.re, _))) => (.HN, [false])
  | .HN, some (.e (some (.rg, _))) => (.HK, [])
  | .HK, some .u => (.HK, [true])
  | .HK, some (.e (some (.rk, _))) => (.Z, [false])
  | .A, some (.e (some (.ra, r))) => if r.val = 1 then (.B1, [true, true]) else (.B0, [])
  | .B1, some .u => (.B1, [true])
  | .B1, some (.e (some (.rb, _))) => (.A, [false])
  | .B0, some (.e (some (.rb, _))) => (.A, [])
  | .A, some (.e (some (.re, _))) => (.Z, [false])
  | .Z, some (.e (some (.rn, r))) => (if r.val = 1 then .L else .Z, [])
  | .L, some (.e (some (.rg, _))) => (.LK, [true, false])
  | .LK, some .u => (.LK, [true])
  | .LK, some (.e (some (.rk, _))) => (.Z, [false, false])
  | s, _ => (s, [])

/-- The transposition of a code. -/
def scT (hs : Bool) (w : List Bool) : List Bool :=
  Universal.trRun sδ (fun _ => []) .Z
    (roundF tk0 selN (Universal.trRun t0δ t0Fin .s0 (scQ hs w)))

/-- The clause of the vertex `i`: the positive literals of the second
endpoints of the edges whose first endpoint is `i`. -/
def trCl (E : List (ℕ × ℕ)) (i : ℕ) : Clause :=
  (E.filter fun e => decide (e.1 = i)).map fun e => (true, e.2)

/-- The clauses written by the writer for the graph `(E, n)` with last run
`m`. -/
def trCnf (E : List (ℕ × ℕ)) (n m : ℕ) : Cnf :=
  (List.range n).map (fun u => trCl E (u + 1)) ++ (if n = 0 then [] else [[(false, m)]])

/-- The edges of the sets of a formula code, numbered from `j`. -/
def incE (val : Lit → ℕ) : ℕ → Cnf → List (ℕ × ℕ)
  | _, [] => []
  | j, c :: f => c.map (fun l => (val l + 1, j)) ++ incE val (j + 1) f

/-- The element named by a literal: in a Hitting Set code `litEl`, in a Set
Cover code the index. -/
def qVal (hs : Bool) (l : Lit) : ℕ := if hs then litEl l else l.2

/-! ### The reduction and the verifier -/

/-- The reduction from Hitting Set. -/
def scRed (w : List Bool) : List Bool := scT true w

/-- The transducer dropping the budget and the size of the universe. -/
def tlδ : Option Bool → Bool → Option Bool × List Bool
  | none, true => (none, [])
  | none, false => (some false, [])
  | some false, true => (some false, [])
  | some false, false => (some true, [])
  | some true, b => (some true, [b])

/-- The formula of the verifier. -/
def scForm (x : List Bool) : List Bool :=
  Universal.trRun tlδ (fun _ => []) none (scT false x)

/-- The first test: the formula holds for the certificate. -/
def scV1 (p : List Bool × List Bool) : Bool := CSat.evalCode (ccRed (scForm p.1)) p.2

/-- The verifier: the formula holds and at most `k` positions are marked. -/
def scV (p : List Bool × List Bool) : Bool :=
  (fun a b : Bool => a && !b) (scV1 p) (hsVB p)

end SCov

end

/-! ## Part 2. Set covers and the transposed family (no machines) -/

section

open Turing Computability

namespace SCov

open CnfS ISet Clq HSet

/-- Set covers transfer along a map of incidences on the universe. -/
theorem sp_congr {G G' : List (List ℕ)} {n k : ℕ}
    (h : ∀ u < n, ∀ i, i < G.length → u ∈ G.getD i [] →
      i < G'.length ∧ u ∈ G'.getD i []) :
    HasSetCover G n k → HasSetCover G' n k := by
  rintro ⟨I, hk, hI, hc⟩
  refine ⟨I.filter (· < G'.length), (Finset.card_filter_le _ _).trans hk,
    fun i hi => (Finset.mem_filter.1 hi).2, fun u hu => ?_⟩
  obtain ⟨i, hi, hui⟩ := hc u hu
  obtain ⟨h1, h2⟩ := h u hu i (hI i hi) hui
  exact ⟨i, Finset.mem_filter.2 ⟨hi, h1⟩, h2⟩

theorem sp_mem_incE (val : Lit → ℕ) (f : Cnf) (j a b : ℕ) :
    (a, b) ∈ incE val j f ↔
      ∃ i, i < f.length ∧ b = j + i ∧ ∃ l ∈ f.getD i [], a = val l + 1 := by
  induction f generalizing j with
  | nil => simp [incE]
  | cons c f ih =>
    rw [incE, List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, hi, hb, l, hl, ha⟩)
      · obtain ⟨l, hl, he⟩ := List.mem_map.1 h
        rw [Prod.mk.injEq] at he
        exact ⟨0, by simp, by omega, l, by simpa using hl, he.1.symm⟩
      · exact ⟨i + 1, by simp; omega, by omega, l, by simpa using hl, ha⟩
    · rintro ⟨i, hi, hb, l, hl, ha⟩
      cases i with
      | zero =>
        left
        refine List.mem_map.2 ⟨l, by simpa using hl, ?_⟩
        rw [Prod.mk.injEq]
        exact ⟨ha.symm, by omega⟩
      | succ i =>
        right
        exact ⟨i, by simpa using hi, by omega, l, by simpa using hl, ha⟩

theorem sp_toks_length_le (m : Mode) (w : List Bool) : (toks m w).length ≤ w.length := by
  induction w generalizing m with
  | nil => cases m <;> simp [toks]
  | cons b w ih =>
    cases m with
    | tok =>
      cases b
      · simpa [toks] using ih .tok
      · have := ih .sign
        simp only [toks, List.length_cons]
        omega
    | sign =>
      have := ih (.run b 0)
      simp only [toks, List.length_cons]
      omega
    | run s k =>
      cases b
      · simpa [toks] using ih .tok
      · have := ih (.run s (k + 1))
        simp only [toks, List.length_cons]
        omega

theorem sp_grp_length_le (cur : Clause) (l : List Tok) : (grp cur l).length ≤ l.length := by
  induction l generalizing cur with
  | nil => simp [grp]
  | cons t l ih =>
    cases t with
    | none => simpa [grp] using ih []
    | some x =>
      have := ih (cur ++ [x])
      simp only [grp, List.length_cons]
      omega

/-- The number of complete clauses of a string is at most its length. -/
theorem sp_decode_length_le (w : List Bool) : (decodeCnf w).length ≤ w.length :=
  (sp_grp_length_le [] _).trans (sp_toks_length_le .tok w)

theorem sp_getD_map {α β : Type} (f : α → β) (L : List (List α)) (i : ℕ) :
    (L.map (List.map f)).getD i [] = (L.getD i []).map f := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> rfl

theorem sp_mem_trCl (E : List (ℕ × ℕ)) (i : ℕ) (l : Lit) :
    l ∈ trCl E i ↔ l.1 = true ∧ (i, l.2) ∈ E := by
  obtain ⟨s, b⟩ := l
  unfold trCl
  constructor
  · intro h
    obtain ⟨e, he, hl⟩ := List.mem_map.1 h
    obtain ⟨he1, he2⟩ := List.mem_filter.1 he
    rw [Prod.mk.injEq] at hl
    have e1 : e.1 = i := of_decide_eq_true he2
    have e3 : e = (i, b) := Prod.ext e1 hl.2
    exact ⟨hl.1.symm, e3 ▸ he1⟩
  · rintro ⟨h1, h2⟩
    exact List.mem_map.2 ⟨(i, b), List.mem_filter.2 ⟨h2, by simp⟩, by
      rw [Prod.mk.injEq]; exact ⟨h1.symm, rfl⟩⟩

theorem sp_trFam_length (E : List (ℕ × ℕ)) (N m : ℕ) :
    ((trCnf E N m).map (List.map Prod.snd)).length = N + (if N = 0 then 0 else 1) := by
  unfold trCnf
  split <;> simp

theorem sp_trFam_getD (E : List (ℕ × ℕ)) (N m i u : ℕ) :
    u ∈ ((trCnf E N m).map (List.map Prod.snd)).getD i [] ↔
      (i < N ∧ (i + 1, u) ∈ E) ∨ (i = N ∧ N ≠ 0 ∧ u = m) := by
  rw [sp_getD_map, List.mem_map, List.getD_eq_getElem?_getD]
  unfold trCnf
  rcases lt_trichotomy i N with h | h | h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp only [List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact Or.inl ⟨h, ((sp_mem_trCl E (i + 1) l).1 hl).2⟩
    · rintro (⟨-, he⟩ | ⟨rfl, -⟩)
      · exact ⟨(true, u), (sp_mem_trCl E (i + 1) (true, u)).2 ⟨rfl, he⟩, rfl⟩
      · omega
  · subst h
    rw [List.getElem?_append_right (by simp)]
    by_cases h0 : i = 0
    · subst h0
      simp
    · simp only [h0, ↓reduceIte, List.length_map, List.length_range, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, List.mem_singleton]
      constructor
      · rintro ⟨l, rfl, rfl⟩
        exact Or.inr ⟨trivial, h0, rfl⟩
      · rintro (⟨h, -⟩ | ⟨-, -, rfl⟩)
        · omega
        · exact ⟨(false, u), rfl, rfl⟩
  · rw [List.getElem?_eq_none (by split <;> simp <;> omega)]
    simp only [Option.getD_none, List.not_mem_nil, false_and, exists_false, false_iff]
    omega

theorem sp_eval (σ : ℕ → Bool) (E : List (ℕ × ℕ)) (n m : ℕ) :
    cnfEval σ (trCnf E n m) = true ↔
      (∀ u < n, ∃ b, (u + 1, b) ∈ E ∧ σ b = true) ∧ (n ≠ 0 → σ m = false) := by
  unfold cnfEval trCnf
  rw [List.all_append, Bool.and_eq_true]
  refine and_congr ?_ ?_
  · rw [List.all_eq_true]
    constructor
    · intro h u hu
      have h1 := h _ (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩)
      unfold clauseEval at h1
      obtain ⟨l, hl, hv⟩ := List.any_eq_true.1 h1
      obtain ⟨h2, h3⟩ := (sp_mem_trCl E (u + 1) l).1 hl
      refine ⟨l.2, h3, ?_⟩
      unfold litEval at hv
      rw [h2] at hv
      simpa using hv
    · intro h c hc
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hc
      obtain ⟨b, hb, hσ⟩ := h u (List.mem_range.1 hu)
      unfold clauseEval
      exact List.any_eq_true.2 ⟨(true, b), (sp_mem_trCl E (u + 1) (true, b)).2 ⟨rfl, hb⟩, by
        simp [litEval, hσ]⟩
  · by_cases h0 : n = 0
    · simp [h0]
    · simp [h0, clauseEval, litEval]

theorem sp_mem_edges (val : Lit → ℕ) (C : Cnf) (k : ℕ) (J : List (ℕ × ℕ)) (u b : ℕ) :
    (u + 1, b) ∈ List.replicate k (0, 0) ++ (incE val 0 C ++ J) ↔
      (b < C.length ∧ ∃ l ∈ C.getD b [], u = val l) ∨ (u + 1, b) ∈ J := by
  rw [List.mem_append, List.mem_append, sp_mem_incE]
  constructor
  · rintro (h | ⟨i, hi, hb, l, hl, ha⟩ | h)
    · have := (List.mem_replicate.1 h).2
      rw [Prod.mk.injEq] at this
      omega
    · have e : b = i := by omega
      subst e
      exact Or.inl ⟨hi, l, hl, by omega⟩
    · exact Or.inr h
  · rintro (⟨hb, l, hl, ha⟩ | h)
    · exact Or.inr (Or.inl ⟨b, hb, by omega, l, hl, by omega⟩)
    · exact Or.inr (Or.inr h)

/-- Hardness: the transposed family of a Hitting Set instance. `J` are junk edges. -/
theorem sp_hard (C : Cnf) (k N : ℕ) (J : List (ℕ × ℕ)) (hJ : ∀ e ∈ J, e.2 = C.length)
    (hN : ∀ c ∈ C, ∀ l ∈ c, litEl l < N) :
    HasHit (C.map (List.map litEl)) k ↔
      HasSetCover ((trCnf (List.replicate k (0, 0) ++ (incE (qVal true) 0 C ++ J)) N
        C.length).map (List.map Prod.snd)) C.length k := by
  have hN' : ∀ S ∈ C.map (List.map litEl), ∀ e ∈ S, e < N := by
    intro S hS e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hS
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
    exact hN c hc l hl
  have hd := hasHit_iff_hasSetCover_dual (C.map (List.map litEl)) N k hN'
  rw [List.length_map] at hd
  have hlen : (dualFam (C.map (List.map litEl)) N).length = N := by simp [dualFam]
  have hq : ∀ l, qVal true l = litEl l := fun l => by simp [qVal]
  rw [hd]
  constructor
  · refine sp_congr fun u hu i hi hui => ?_
    rw [hlen] at hi
    have h1 := (dualFam_getD _ N i u hi).1 hui
    rw [sp_getD_map] at h1
    obtain ⟨l, hl, hli⟩ := List.mem_map.1 h1.2
    rw [sp_trFam_length, sp_trFam_getD, sp_mem_edges]
    refine ⟨by omega, Or.inl ⟨hi, Or.inl ⟨hu, l, hl, ?_⟩⟩⟩
    rw [hq, hli]
  · refine sp_congr fun u hu i _ hui => ?_
    rw [sp_trFam_getD, sp_mem_edges] at hui
    rcases hui with ⟨hi, ⟨-, l, hl, hli⟩ | hj⟩ | ⟨-, -, hm⟩
    · rw [hlen]
      refine ⟨hi, (dualFam_getD _ N i u hi).2 ⟨by simpa using hu, ?_⟩⟩
      rw [sp_getD_map]
      exact List.mem_map.2 ⟨l, hl, by rw [hli, hq]⟩
    · have := hJ _ hj
      simp only at this
      omega
    · omega

/-- Membership: certificates of the formula of the verifier. -/
theorem sp_cert (C : Cnf) (n k L : ℕ) (J : List (ℕ × ℕ)) (hJ : ∀ e ∈ J, e.2 = C.length)
    (hL : C.length ≤ L) :
    HasSetCover (C.map (List.map Prod.snd)) n k ↔
      ∃ c : List Bool, c.length ≤ L ∧
        cnfEval (fun v => c.getD v false)
          (trCnf (List.replicate k (0, 0) ++ (incE (qVal false) 0 C ++ J)) n C.length) = true ∧
        c.count true ≤ k := by
  have hq : ∀ l, qVal false l = l.2 := fun l => by simp [qVal]
  constructor
  · rintro ⟨I, hk, hI, hc⟩
    have hget : ∀ v, ((List.range C.length).map fun i => decide (i ∈ I)).getD v false
        = decide (v < C.length ∧ v ∈ I) := by
      intro v
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      by_cases hv : v < C.length
      · simp [hv]
      · rw [List.getElem?_eq_none (by simpa using hv)]
        simp [hv]
    refine ⟨(List.range C.length).map fun i => decide (i ∈ I), by simpa using hL, ?_, ?_⟩
    · rw [sp_eval]
      refine ⟨fun u hu => ?_, fun _ => ?_⟩
      · obtain ⟨i, hi, hui⟩ := hc u hu
        have hiC : i < C.length := by simpa using hI i hi
        rw [sp_getD_map] at hui
        obtain ⟨l, hl, hlu⟩ := List.mem_map.1 hui
        refine ⟨i, (sp_mem_edges _ C k J u i).2 (Or.inl ⟨hiC, l, hl, by rw [hq, hlu]⟩), ?_⟩
        rw [hget]
        simp [hiC, hi]
      · rw [hget]
        simp
    · have h := vf_card ((List.range C.length).map fun i => decide (i ∈ I)) C.length
      rw [List.take_of_length_le (by simp)] at h
      have e : ((Finset.range C.length).filter fun v =>
          ((List.range C.length).map fun i => decide (i ∈ I)).getD v false = true) = I := by
        ext v
        rw [Finset.mem_filter, hget, Finset.mem_range]
        constructor
        · intro h
          exact (of_decide_eq_true h.2).2
        · intro h
          have hv : v < C.length := by simpa using hI v h
          exact ⟨hv, decide_eq_true ⟨hv, h⟩⟩
      rw [e] at h
      rw [← h]
      exact hk
  · rintro ⟨c, -, hV, hk⟩
    rw [sp_eval] at hV
    obtain ⟨h1, h2⟩ := hV
    refine ⟨(Finset.range C.length).filter fun i => c.getD i false = true, ?_,
      fun i hi => by simpa using (Finset.mem_filter.1 hi).1, fun u hu => ?_⟩
    · rw [vf_card]
      exact ((List.take_sublist _ _).count_le true).trans hk
    · obtain ⟨b, hb, hσ⟩ := h1 u hu
      rcases (sp_mem_edges _ C k J u b).1 hb with ⟨hbC, l, hl, hlu⟩ | hj
      · refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 hbC, hσ⟩, ?_⟩
        rw [sp_getD_map]
        exact List.mem_map.2 ⟨l, hl, by rw [hlu, hq]⟩
      · have e := hJ _ hj
        simp only at e
        rw [e, h2 (by omega)] at hσ
        exact absurd hσ (by simp)

end SCov

end

/-! ## Part 3. The incidence list -/

section

open Turing Computability

namespace SCov

open CnfS ISet Clq HSet

/-- The state of the first transducer for a state of the tokeniser. -/
def qSt : Mode → PQ
  | .tok => .tok
  | .sign => .sign
  | .run _ _ => .run

/-- The bits of the current edge that are already written. -/
def qPre (hs : Bool) : Mode → List Bool
  | .run s x => true :: List.replicate (qVal hs (s, x) + 1) true
  | _ => []

/-- The edges of a list of tokens, the sets being numbered from `j`. -/
def tokE (val : Lit → ℕ) : ℕ → List Tok → List (ℕ × ℕ)
  | _, [] => []
  | j, none :: l => tokE val (j + 1) l
  | j, some x :: l => (val x + 1, j) :: tokE val j l

/-- The number of complete sets of a list of tokens. -/
def tokN : List Tok → ℕ
  | [] => 0
  | none :: l => tokN l + 1
  | some _ :: l => tokN l

/-- What a bit of the family adds to the second counter. -/
def qB (hs : Bool) : ℕ := if hs then 2 else 0

/-- The family part of a code. -/
def qTl (hs : Bool) (w : List Bool) : List Bool := if hs then hsTl w else hsTl (hsTl w)

/-- The number of vertices of the incidence list. -/
def qN (hs : Bool) (w : List Bool) : ℕ := if hs then 2 * (hsTl w).length else hsK (hsTl w)

theorem sq_bump (hs : Bool) (r : List AbsI) (c t : ℕ) :
    absF (qBump hs ++ r) c t = absF r c (t + qB hs) := by
  cases hs <;> rfl

theorem sq_rep (a : ℕ) (X : List Bool) :
    List.replicate a true ++ true :: X = List.replicate (a + 1) true ++ X := by
  rw [List.replicate_succ', List.append_assoc]
  rfl

theorem sq_val_zero (hs s : Bool) (X : List Bool) :
    true :: true :: ((if hs && !s then [true] else []) ++ X) =
      true :: (List.replicate (qVal hs (s, 0) + 1) true ++ X) := by
  cases hs <;> cases s <;> simp [qVal, litEl, List.replicate_succ]

theorem sq_val_succ (hs s : Bool) (x : ℕ) :
    qVal hs (s, x + 1) = qVal hs (s, x) + (if hs then 2 else 1) := by
  cases hs
  · rfl
  · simp only [qVal, litEl, ite_true]
    omega

theorem sq_run (hs : Bool) (v : List Bool) : ∀ (m : Mode) (j t : ℕ), ∃ J : List (ℕ × ℕ),
    (∀ e ∈ J, 1 ≤ e.1 ∧ e.2 = j + tokN (toks m v)) ∧
    qPre hs m ++ absF (Universal.trRun (qδ hs) qFin (qSt m) v) j t =
      (tokE (qVal hs) j (toks m v) ++ J).flatMap encEdge ++
        false :: (List.replicate (t + qB hs * v.length) true ++
          false :: List.replicate (j + tokN (toks m v)) true) := by
  induction v with
  | nil =>
    intro m j t
    cases m with
    | tok =>
      exact ⟨[], by simp,
        by simp [qPre, qSt, Universal.trRun, qFin, qTrail, absF, toks, tokE, tokN]⟩
    | sign =>
      exact ⟨[], by simp,
        by simp [qPre, qSt, Universal.trRun, qFin, qTrail, absF, toks, tokE, tokN]⟩
    | run s x =>
      refine ⟨[(qVal hs (s, x) + 1, j)], by simp [toks, tokN], ?_⟩
      simp [qPre, qSt, Universal.trRun, qFin, qTrail, absF, toks, tokE, tokN, encEdge]
  | cons a v ih =>
    intro m j t
    have hlen : t + qB hs + qB hs * v.length = t + qB hs * (a :: v).length := by
      rw [List.length_cons]; ring
    cases m with
    | tok =>
      cases a with
      | false =>
        obtain ⟨J, h1, h2⟩ := ih .tok (j + 1) (t + qB hs)
        refine ⟨J, fun e he => ?_, ?_⟩
        · have := h1 e he
          show 1 ≤ e.1 ∧ e.2 = j + (tokN (toks .tok v) + 1)
          omega
        · show [] ++ absF ((qBump hs ++ [.tick]) ++ Universal.trRun (qδ hs) qFin .tok v) j t = _
          rw [List.append_assoc, sq_bump]
          have h2' : absF (Universal.trRun (qδ hs) qFin .tok v) (j + 1) (t + qB hs) = _ := h2
          show absF (Universal.trRun (qδ hs) qFin .tok v) (j + 1) (t + qB hs) = _
          rw [h2', hlen]
          show _ = (tokE (qVal hs) (j + 1) (toks .tok v) ++ J).flatMap encEdge ++
            false :: (List.replicate (t + qB hs * (false :: v).length) true ++
              false :: List.replicate (j + (tokN (toks .tok v) + 1)) true)
          rw [Nat.add_assoc j 1, Nat.add_comm 1]
      | true =>
        obtain ⟨J, h1, h2⟩ := ih .sign j (t + qB hs)
        refine ⟨J, h1, ?_⟩
        show [] ++ absF (qBump hs ++ Universal.trRun (qδ hs) qFin .sign v) j t = _
        rw [sq_bump]
        have h2' : absF (Universal.trRun (qδ hs) qFin .sign v) j (t + qB hs) = _ := h2
        rw [List.nil_append, h2', hlen]
        rfl
    | sign =>
      obtain ⟨J, h1, h2⟩ := ih (.run a 0) j (t + qB hs)
      have hT : toks .sign (a :: v) = toks (.run a 0) v := by cases a <;> rfl
      rw [hT]
      refine ⟨J, h1, ?_⟩
      show [] ++ absF ((qBump hs ++ (.lit true :: .lit true ::
        (if hs && !a then [.lit true] else []))) ++ Universal.trRun (qδ hs) qFin .run v) j t = _
      rw [List.append_assoc, sq_bump, ← hlen, ← h2, List.nil_append]
      refine Eq.trans ?_ (sq_val_zero hs a _)
      cases hs <;> cases a <;> rfl
    | run s x =>
      cases a with
      | false =>
        obtain ⟨J, h1, h2⟩ := ih .tok j (t + qB hs)
        have hT : toks (.run s x) (false :: v) = some (s, x) :: toks .tok v := rfl
        rw [hT]
        refine ⟨J, h1, ?_⟩
        show qPre hs (.run s x) ++ absF ((qBump hs ++ [.lit false, .emitC, .lit false]) ++
          Universal.trRun (qδ hs) qFin .tok v) j t = _
        rw [List.append_assoc, sq_bump]
        have h2' : absF (Universal.trRun (qδ hs) qFin .tok v) j (t + qB hs) = _ := h2
        show qPre hs (.run s x) ++ (false :: (List.replicate j true ++
          false :: absF (Universal.trRun (qδ hs) qFin .tok v) j (t + qB hs))) = _
        rw [h2', hlen]
        show _ = (((qVal hs (s, x) + 1, j) :: tokE (qVal hs) j (toks .tok v)) ++ J).flatMap encEdge
          ++ false :: (List.replicate (t + qB hs * (false :: v).length) true ++
            false :: List.replicate (j + tokN (toks .tok v)) true)
        simp [qPre, encEdge]
      | true =>
        obtain ⟨J, h1, h2⟩ := ih (.run s (x + 1)) j (t + qB hs)
        have hT : toks (.run s x) (true :: v) = toks (.run s (x + 1)) v := rfl
        rw [hT]
        refine ⟨J, h1, ?_⟩
        show qPre hs (.run s x) ++ absF ((qBump hs ++ (.lit true ::
          (if hs then [.lit true] else []))) ++ Universal.trRun (qδ hs) qFin .run v) j t = _
        rw [List.append_assoc, sq_bump, ← hlen, ← h2]
        simp only [qPre, sq_val_succ]
        cases hs
        · show true :: (List.replicate (qVal false (s, x) + 1) true ++ true :: _) = _
          rw [sq_rep]
          rfl
        · show true :: (List.replicate (qVal true (s, x) + 1) true ++ true :: true :: _) = _
          rw [sq_rep, sq_rep]
          rfl

theorem sq_tokE (val : Lit → ℕ) (l : List Tok) : ∀ (cur : Clause) (j : ℕ),
    ∃ J' : List (ℕ × ℕ),
    (∀ e ∈ J', 1 ≤ e.1 ∧ e.2 = j + (grp cur l).length) ∧ tokN l = (grp cur l).length ∧
    cur.map (fun x => (val x + 1, j)) ++ tokE val j l = incE val j (grp cur l) ++ J' := by
  induction l with
  | nil =>
    intro cur j
    refine ⟨cur.map (fun x => (val x + 1, j)), fun e he => ?_, rfl, by simp [tokE, grp, incE]⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    exact ⟨Nat.le_add_left _ _, rfl⟩
  | cons a l ih =>
    intro cur j
    cases a with
    | none =>
      obtain ⟨J', h1, h2, h3⟩ := ih [] (j + 1)
      refine ⟨J', fun e he => ?_, ?_, ?_⟩
      · have := h1 e he
        show 1 ≤ e.1 ∧ e.2 = j + ((grp [] l).length + 1)
        omega
      · show tokN l + 1 = (grp [] l).length + 1
        rw [h2]
      · show cur.map (fun x => (val x + 1, j)) ++ tokE val (j + 1) l =
          (cur.map (fun x => (val x + 1, j)) ++ incE val (j + 1) (grp [] l)) ++ J'
        rw [List.append_assoc, ← h3]
        rfl
    | some x =>
      obtain ⟨J', h1, h2, h3⟩ := ih (cur ++ [x]) j
      refine ⟨J', h1, h2, ?_⟩
      show cur.map (fun x => (val x + 1, j)) ++ (val x + 1, j) :: tokE val j l =
        incE val j (grp (cur ++ [x]) l) ++ J'
      rw [← h3]
      simp

theorem sq_N (v : List Bool) : ∀ t : ℕ,
    absF (Universal.trRun (qδ false) qFin .N v) 0 t =
      absF (Universal.trRun (qδ false) qFin .tok (hsTl v)) 0 (t + hsK v) := by
  induction v with
  | nil => intro t; rfl
  | cons a v ih =>
    intro t
    cases a with
    | false => rfl
    | true =>
      show absF (Universal.trRun (qδ false) qFin .N v) 0 (t + 1) = _
      rw [ih]
      show _ = absF (Universal.trRun (qδ false) qFin .tok (hsTl v)) 0 (t + (hsK v + 1))
      rw [Nat.add_assoc, Nat.add_comm 1]

theorem sq_K (hs : Bool) (w : List Bool) :
    absF (Universal.trRun (qδ hs) qFin .K w) 0 0 =
      (List.replicate (hsK w) ((0 : ℕ), (0 : ℕ))).flatMap encEdge ++
        absF (Universal.trRun (qδ hs) qFin (if hs then .tok else .N) (hsTl w)) 0 0 := by
  induction w with
  | nil => cases hs <;> rfl
  | cons a w ih =>
    cases a with
    | false => rfl
    | true =>
      show true :: false :: false :: absF (Universal.trRun (qδ hs) qFin .K w) 0 0 = _
      rw [ih]
      show _ = (List.replicate (hsK w + 1) ((0 : ℕ), (0 : ℕ))).flatMap encEdge ++
        absF (Universal.trRun (qδ hs) qFin (if hs then .tok else .N) (hsTl w)) 0 0
      simp [List.replicate_succ, encEdge]

/-- The incidence list, for every bitstring: an edge `(0, 0)` for every unit
of the budget, the edges `(e + 1, j)` of the complete sets, and junk edges
with second endpoint the number of complete sets. -/
theorem scQ_spec (hs : Bool) (w : List Bool) : ∃ J : List (ℕ × ℕ),
    (∀ e ∈ J, 1 ≤ e.1 ∧ e.2 = (decodeCnf (qTl hs w)).length) ∧
    scQ hs w = encodeIS (List.replicate (hsK w) (0, 0) ++
      (incE (qVal hs) 0 (decodeCnf (qTl hs w)) ++ J)) (qN hs w) (decodeCnf (qTl hs w)).length := by
  have key : ∀ (v : List Bool) (t : ℕ), ∃ J : List (ℕ × ℕ),
      (∀ e ∈ J, 1 ≤ e.1 ∧ e.2 = (decodeCnf v).length) ∧
      absF (Universal.trRun (qδ hs) qFin .tok v) 0 t =
        (incE (qVal hs) 0 (decodeCnf v) ++ J).flatMap encEdge ++
          false :: (List.replicate (t + qB hs * v.length) true ++
            false :: List.replicate (decodeCnf v).length true) := by
    intro v t
    obtain ⟨J, h1, h2⟩ := sq_run hs v .tok 0 t
    obtain ⟨J', g1, g2, g3⟩ := sq_tokE (qVal hs) (toks .tok v) [] 0
    have h2' : absF (Universal.trRun (qδ hs) qFin .tok v) 0 t = _ := h2
    refine ⟨J' ++ J, fun e he => ?_, ?_⟩
    · rcases List.mem_append.1 he with he | he
      · have := g1 e he
        exact ⟨this.1, by rw [this.2, Nat.zero_add]; rfl⟩
      · have := h1 e he
        exact ⟨this.1, by rw [this.2, Nat.zero_add, g2]; rfl⟩
    · have g3' : tokE (qVal hs) 0 (toks .tok v) = incE (qVal hs) 0 (decodeCnf v) ++ J' := g3
      rw [h2', g3', g2, Nat.zero_add, List.append_assoc]
      rfl
  unfold scQ
  rw [sq_K]
  cases hs
  · rw [show (if false = true then PQ.tok else PQ.N) = PQ.N from rfl, sq_N]
    obtain ⟨J, h1, h2⟩ := key (hsTl (hsTl w)) (0 + hsK (hsTl w))
    refine ⟨J, h1, ?_⟩
    rw [h2]
    simp [encodeIS, qTl, qN, qB]
  · obtain ⟨J, h1, h2⟩ := key (hsTl w) 0
    refine ⟨J, h1, ?_⟩
    rw [show (if true = true then PQ.tok else PQ.N) = PQ.tok from rfl, h2]
    simp [encodeIS, qTl, qN, qB]

end SCov

end

/-! ## Part 4. The reader on a graph code and the writer -/

section

open Turing Computability

namespace SCov

open CnfS ISet Clq HSet

/-! ### The reader on the code of a graph -/

theorem sw_rd_eu (u : ℕ) (r : List Bool) :
    Universal.trRun t0δ t0Fin .eu (List.replicate u true ++ false :: r) =
      List.replicate u (some Lt.u) ++ some (Lt.e .ra) :: Universal.trRun t0δ t0Fin .ev r := by
  induction u with
  | zero => rfl
  | succ u ih =>
    show some Lt.u :: Universal.trRun t0δ t0Fin .eu (List.replicate u true ++ false :: r) = _
    rw [ih]
    rfl

theorem sw_rd_ev (v : ℕ) (r : List Bool) :
    Universal.trRun t0δ t0Fin .ev (List.replicate v true ++ false :: r) =
      List.replicate v (some Lt.u) ++ some (Lt.e .rb) :: Universal.trRun t0δ t0Fin .e0 r := by
  induction v with
  | zero => rfl
  | succ v ih =>
    show some Lt.u :: Universal.trRun t0δ t0Fin .ev (List.replicate v true ++ false :: r) = _
    rw [ih]
    rfl

theorem sw_rd_edges (r : List Bool) : ∀ E : List (ℕ × ℕ),
    rr_out (Universal.trRun t0δ t0Fin .e0 (E.flatMap encEdge ++ r)) =
        rr_we E ++ rr_out (Universal.trRun t0δ t0Fin .e0 r) ∧
      (Universal.trRun t0δ t0Fin .e0 (E.flatMap encEdge ++ r)).countP Option.isNone =
        (Universal.trRun t0δ t0Fin .e0 r).countP Option.isNone := by
  intro E
  induction E with
  | nil => exact ⟨rfl, rfl⟩
  | cons e E ih =>
    have h : Universal.trRun t0δ t0Fin .e0 ((e :: E).flatMap encEdge ++ r) =
        List.replicate e.1 (some Lt.u) ++ some (Lt.e .ra) :: (List.replicate e.2 (some Lt.u) ++
          some (Lt.e .rb) :: Universal.trRun t0δ t0Fin .e0 (E.flatMap encEdge ++ r)) := by
      rw [List.flatMap_cons, List.append_assoc]
      show Universal.trRun t0δ t0Fin .eu (List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ [false]) ++ (E.flatMap encEdge ++ r)) = _
      rw [List.append_assoc, List.cons_append, sw_rd_eu, List.append_assoc, List.cons_append,
        sw_rd_ev]
      rfl
    rw [h]
    refine ⟨?_, ?_⟩
    · have := ih.1
      simp only [rr_out] at this ⊢
      rw [List.filterMap_append, rd_fm_rep, List.filterMap_cons_some (f := id) rfl,
        List.filterMap_append, rd_fm_rep, List.filterMap_cons_some (f := id) rfl, this]
      simp [rr_we]
    · simp only [List.countP_append, List.countP_cons, rd_cnt_rep]
      rw [ih.2]
      simp

/-- The reader on the code of a graph: the word of its runs and `n + 1`
marks, for every edge list. -/
theorem sw_reader (E : List (ℕ × ℕ)) (n k : ℕ) :
    (Universal.trRun t0δ t0Fin .s0 (encodeIS E n k)).filterMap id = wd (runs0 E n k) ∧
      (Universal.trRun t0δ t0Fin .s0 (encodeIS E n k)).countP Option.isNone = n + 1 := by
  have h0 : ∀ (a : Bool) (x : List Bool), Universal.trRun t0δ t0Fin .s0 (a :: x) =
      some (Lt.e .rz) :: Universal.trRun t0δ t0Fin .e0 (a :: x) := by
    intro a x
    cases a <;> rfl
  have hne : ∃ a x, encodeIS E n k = a :: x := by
    cases E with
    | nil => exact ⟨_, _, rfl⟩
    | cons e E => exact ⟨_, _, rfl⟩
  obtain ⟨a, x, hx⟩ := hne
  rw [hx, h0, ← hx]
  have h1 := sw_rd_edges (false :: (List.replicate n true ++ false :: List.replicate k true)) E
  have h2 : Universal.trRun t0δ t0Fin .e0
      (false :: (List.replicate n true ++ false :: List.replicate k true)) =
      some (Lt.e .re) :: some (Lt.e .rf) :: Universal.trRun t0δ t0Fin .nn
        (List.replicate n true ++ false :: List.replicate k true) := rfl
  have h3 := rr_nn (List.replicate n true ++ false :: List.replicate k true)
  rw [decN_replicate] at h3
  rw [h2] at h1
  refine ⟨?_, ?_⟩
  · rw [rr_wd_runs0]
    show Lt.e T0.rz :: rr_out (Universal.trRun t0δ t0Fin .e0 (encodeIS E n k)) = _
    rw [show encodeIS E n k = E.flatMap encEdge ++ false ::
      (List.replicate n true ++ false :: List.replicate k true) from rfl, h1.1]
    simp only [rr_out_some, h3.1, rr_tl]
  · rw [List.countP_cons]
    rw [show encodeIS E n k = E.flatMap encEdge ++ false ::
      (List.replicate n true ++ false :: List.replicate k true) from rfl, h1.2]
    simp [h3.2]

/-! ### The writer -/

/-- The run of the writer. -/
abbrev swR (s : SQ) (z : List (Option (Lt (Option (T0 × Fin 4))))) : List Bool :=
  Universal.trRun sδ (fun _ => []) s z

theorem sw_none (s : SQ) : sδ s none = (s, []) := by
  cases s <;> rfl

theorem sw_filter (z : List (Option (Lt (Option (T0 × Fin 4))))) (s : SQ) :
    swR s z = swR s ((z.filterMap id).map some) := by
  induction z generalizing s with
  | nil => rfl
  | cons a z ih =>
    cases a with
    | none =>
      show (sδ s none).2 ++ swR (sδ s none).1 z = _
      rw [sw_none]
      exact ih s
    | some a =>
      show (sδ s (some a)).2 ++ swR (sδ s (some a)).1 z =
        (sδ s (some a)).2 ++ swR (sδ s (some a)).1 ((z.filterMap id).map some)
      rw [ih]

/-- Whether the writer copies units in a state. -/
def swOn : SQ → Bool
  | .HK => true
  | .B1 => true
  | .LK => true
  | _ => false

theorem sw_units (s : SQ) (x : ℕ) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    swR s (List.replicate x (some Lt.u) ++ rest) =
      List.replicate (if swOn s then x else 0) true ++ swR s rest := by
  induction x with
  | zero => cases s <;> rfl
  | succ x ih =>
    rw [List.replicate_succ, List.cons_append]
    cases s
    case HK =>
      show true :: swR .HK _ = _
      rw [ih]
      simp [swOn, List.replicate_succ]
    case B1 =>
      show true :: swR .B1 _ = _
      rw [ih]
      simp [swOn, List.replicate_succ]
    case LK =>
      show true :: swR .LK _ = _
      rw [ih]
      simp [swOn, List.replicate_succ]
    all_goals
      refine Eq.trans (b := swR _ (List.replicate x (some Lt.u) ++ rest)) rfl (ih.trans ?_)
      simp [swOn]

theorem sw_rz (s : SQ) (r : Fin 4) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    swR s (some (Lt.e (some (T0.rz, r))) :: rest) = swR (if r.val = 1 then .H0 else .A) rest := by
  cases s <;> rfl

/-! #### The copy `0` -/

theorem sw_edge0 (e : ℕ × ℕ) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    swR .H0 ((wd (DSet.dwEr 0 e)).map some ++ rest) =
      (if e.1 = 0 then [true] else []) ++ swR .H0 rest := by
  unfold DSet.dwEr
  rw [wr_wd_cons, wr_wd_cons, wr_wd_nil, sw_units]
  show _ ++ ((if (cls (0 + 1 - e.1)).val = 1 then [true] else []) ++
    swR .HB (List.replicate e.2 (some Lt.u) ++ some (Lt.e (some (T0.rb, cls (0 + 1 - e.2)))) ::
      rest)) = _
  rw [sw_units]
  show _ ++ ((if (cls (0 + 1 - e.1)).val = 1 then [true] else []) ++ (_ ++ swR .H0 rest)) = _
  simp only [DSet.dw_cls, swOn]
  simp

theorem sw_edges0 (rest : List (Option (Lt (Option (T0 × Fin 4))))) : ∀ E : List (ℕ × ℕ),
    swR .H0 ((wd (E.flatMap (DSet.dwEr 0))).map some ++ rest) =
      List.replicate (E.filter fun e => decide (e.1 = 0)).length true ++ swR .H0 rest := by
  intro E
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.flatMap_cons, wr_wd_append, sw_edge0, ih]
    by_cases h : e.1 = 0
    · simp [h, List.replicate_succ]
    · simp [h]

/-- The runs of copy `i`. -/
def swCp (E : List (ℕ × ℕ)) (n m i : ℕ) : List (Option (T0 × Fin 4) × ℕ) :=
  (some (T0.rz, cls (i + 1 - 0)), 0) :: (E.flatMap (DSet.dwEr i) ++
    [(some (T0.re, cls (i + 1 - 0)), 0), (some (T0.rf, cls (i + 1 - 0)), 0),
      (some (T0.rn, cls (i + 1 - n)), n), (some (T0.rg, cls (i + 1 - 0)), 0),
      (some (T0.rk, cls (i + 1 - m)), m)])

theorem sw_rnd (E : List (ℕ × ℕ)) (n m k : ℕ) :
    rnd k selN (runs0 E n m) = (List.range k).flatMap (swCp E n m) := by
  unfold rnd runs0
  congr 1
  funext i
  simp [selN, swCp, List.flatMap_append, List.flatMap_assoc]
  rfl

theorem sw_tail0 (r1 r2 r3 r4 r5 : Fin 4) (n m : ℕ)
    (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    swR .H0 ((wd [(some (T0.re, r1), 0), (some (T0.rf, r2), 0), (some (T0.rn, r3), n),
      (some (T0.rg, r4), 0), (some (T0.rk, r5), m)]).map some ++ rest) =
      false :: (List.replicate m true ++ false :: swR .Z rest) := by
  rw [wr_wd_cons, wr_wd_cons, wr_wd_cons, wr_wd_cons, wr_wd_cons, wr_wd_nil]
  show false :: swR .HN (some (Lt.e (some (T0.rf, r2))) :: _) = _
  show false :: swR .HN (List.replicate n (some Lt.u) ++ _) = _
  rw [sw_units]
  show false :: (_ ++ swR .HK (List.replicate m (some Lt.u) ++ _)) = _
  rw [sw_units]
  simp [swOn]
  rfl

theorem sw_copy0 (E : List (ℕ × ℕ)) (n m : ℕ) (s : SQ)
    (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    swR s ((wd (swCp E n m 0)).map some ++ rest) =
      List.replicate (E.filter fun e => decide (e.1 = 0)).length true ++
        false :: (List.replicate m true ++ false :: swR .Z rest) := by
  unfold swCp
  rw [wr_wd_cons, wr_wd_append, List.replicate_zero, List.nil_append, sw_rz]
  show swR .H0 _ = _
  rw [sw_edges0, sw_tail0]

/-! #### The copies `i ≥ 1` -/

theorem sw_edge (i : ℕ) (e : ℕ × ℕ) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    swR .A ((wd (DSet.dwEr i e)).map some ++ rest) =
      (if e.1 = i then encLit (true, e.2) else []) ++ swR .A rest := by
  unfold DSet.dwEr
  rw [wr_wd_cons, wr_wd_cons, wr_wd_nil, sw_units]
  by_cases h : e.1 = i
  · have hc : (cls (i + 1 - e.1)).val = 1 := (DSet.dw_cls i e.1).2 h
    have h1 : swR .A (some (Lt.e (some (T0.ra, cls (i + 1 - e.1)))) ::
        (List.replicate e.2 (some Lt.u) ++ some (Lt.e (some (T0.rb, cls (i + 1 - e.2)))) ::
          rest)) = true :: true :: swR .B1 (List.replicate e.2 (some Lt.u) ++
            some (Lt.e (some (T0.rb, cls (i + 1 - e.2)))) :: rest) := by
      show (sδ .A (some (Lt.e (some (T0.ra, cls (i + 1 - e.1)))))).2 ++
        swR (sδ .A (some (Lt.e (some (T0.ra, cls (i + 1 - e.1)))))).1 _ = _
      simp only [sδ, hc, ite_true]
      rfl
    rw [h1, sw_units]
    show _ ++ (true :: true :: (_ ++ false :: swR .A rest)) = _
    simp [h, swOn, encLit]
  · have hc : ¬ (cls (i + 1 - e.1)).val = 1 := fun hc => h ((DSet.dw_cls i e.1).1 hc)
    have h1 : swR .A (some (Lt.e (some (T0.ra, cls (i + 1 - e.1)))) ::
        (List.replicate e.2 (some Lt.u) ++ some (Lt.e (some (T0.rb, cls (i + 1 - e.2)))) ::
          rest)) = swR .B0 (List.replicate e.2 (some Lt.u) ++
            some (Lt.e (some (T0.rb, cls (i + 1 - e.2)))) :: rest) := by
      show (sδ .A (some (Lt.e (some (T0.ra, cls (i + 1 - e.1)))))).2 ++
        swR (sδ .A (some (Lt.e (some (T0.ra, cls (i + 1 - e.1)))))).1 _ = _
      simp only [sδ, hc, ite_false]
      rfl
    rw [h1, sw_units]
    show _ ++ (_ ++ swR .A rest) = _
    simp [h, swOn]

theorem sw_edges (i : ℕ) (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    ∀ E : List (ℕ × ℕ),
      swR .A ((wd (E.flatMap (DSet.dwEr i))).map some ++ rest) =
        (trCl E i).flatMap encLit ++ swR .A rest := by
  intro E
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.flatMap_cons, wr_wd_append, sw_edge, ih]
    by_cases h : e.1 = i
    · simp [trCl, h]
    · simp [trCl, h]

theorem sw_tail (r1 r2 r3 r4 r5 : Fin 4) (n m : ℕ)
    (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    swR .A ((wd [(some (T0.re, r1), 0), (some (T0.rf, r2), 0), (some (T0.rn, r3), n),
      (some (T0.rg, r4), 0), (some (T0.rk, r5), m)]).map some ++ rest) =
      false :: ((if r3.val = 1 then encClause [(false, m)] else []) ++ swR .Z rest) := by
  rw [wr_wd_cons, wr_wd_cons, wr_wd_cons, wr_wd_cons, wr_wd_cons, wr_wd_nil]
  show false :: swR .Z (some (Lt.e (some (T0.rf, r2))) :: _) = _
  show false :: swR .Z (List.replicate n (some Lt.u) ++ _) = _
  rw [sw_units]
  by_cases h : r3.val = 1
  · have h1 : ∀ X, swR .Z (some (Lt.e (some (T0.rn, r3))) :: X) = swR .L X := by
      intro X
      show (sδ .Z (some (Lt.e (some (T0.rn, r3))))).2 ++
        swR (sδ .Z (some (Lt.e (some (T0.rn, r3))))).1 X = _
      simp only [sδ, h, ite_true]
      rfl
    rw [h1]
    show false :: (_ ++ (true :: false :: swR .LK (List.replicate m (some Lt.u) ++ _))) = _
    rw [sw_units]
    show false :: (_ ++ (true :: false :: (_ ++ false :: false :: swR .Z rest))) = _
    simp [h, swOn, encClause, encLit]
  · have h1 : ∀ X, swR .Z (some (Lt.e (some (T0.rn, r3))) :: X) = swR .Z X := by
      intro X
      show (sδ .Z (some (Lt.e (some (T0.rn, r3))))).2 ++
        swR (sδ .Z (some (Lt.e (some (T0.rn, r3))))).1 X = _
      simp only [sδ, h, ite_false]
      rfl
    rw [h1]
    show false :: (_ ++ swR .Z (List.replicate m (some Lt.u) ++ _)) = _
    rw [sw_units]
    show false :: (_ ++ (_ ++ swR .Z rest)) = _
    simp [h, swOn]

theorem sw_copy (E : List (ℕ × ℕ)) (n m i : ℕ) (s : SQ)
    (rest : List (Option (Lt (Option (T0 × Fin 4))))) :
    swR s ((wd (swCp E n m (i + 1))).map some ++ rest) =
      encClause (trCl E (i + 1)) ++
        ((if i + 1 = n then encClause [(false, m)] else []) ++ swR .Z rest) := by
  unfold swCp
  rw [wr_wd_cons, wr_wd_append, List.replicate_zero, List.nil_append, sw_rz]
  simp only [as_cls_ne i, ↓reduceIte]
  rw [sw_edges, sw_tail]
  have hc : (cls (i + 1 + 1 - n)).val = 1 ↔ i + 1 = n := by
    rw [DSet.dw_cls]
    exact eq_comm
  simp only [hc, encClause, List.append_assoc, List.cons_append, List.nil_append]

theorem sw_all (E : List (ℕ × ℕ)) (n m : ℕ) : ∀ I : List ℕ,
    swR .Z ((wd (I.flatMap fun i => swCp E n m (i + 1))).map some) =
      I.flatMap fun i => encClause (trCl E (i + 1)) ++
        if i + 1 = n then encClause [(false, m)] else [] := by
  intro I
  induction I with
  | nil => rfl
  | cons i I ih =>
    have h := sw_copy E n m i .Z ((wd (I.flatMap fun i => swCp E n m (i + 1))).map some)
    have e := wr_wd_append (swCp E n m (i + 1)) (I.flatMap fun i => swCp E n m (i + 1)) []
    simp only [List.append_nil] at e
    rw [List.flatMap_cons, e, h, ih, List.flatMap_cons, List.append_assoc]

theorem sw_cnf (E : List (ℕ × ℕ)) (n m : ℕ) :
    ((List.range n).flatMap fun i => encClause (trCl E (i + 1)) ++
      if i + 1 = n then encClause [(false, m)] else []) = encodeCnf (trCnf E n m) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := wr_sum_last n (fun i => encClause (trCl E (i + 1))) True (encClause [(false, m)])
    simp only [and_true, ite_true] at h
    have e : ((List.range (n + 1)).flatMap fun i => encClause (trCl E (i + 1)) ++
        if i + 1 = n + 1 then encClause [(false, m)] else []) =
        (List.range (n + 1)).flatMap fun i => encClause (trCl E (i + 1)) ++
          if i = n then encClause [(false, m)] else [] := by
      refine List.flatMap_congr fun i _ => ?_
      simp
    rw [e, h]
    simp [trCnf, encodeCnf, List.flatMap_append, List.flatMap_map]

/-- The writer, on a word spelling the runs of all copies of the graph
`(E, n)` with last run `m`. -/
theorem sw_spec (E : List (ℕ × ℕ)) (n m : ℕ) (z : List (Option (Lt (Option (T0 × Fin 4)))))
    (hz : z.filterMap id = wd (rnd (n + 1) selN (runs0 E n m))) :
    swR .Z z = List.replicate (E.filter fun e => decide (e.1 = 0)).length true ++
      false :: (List.replicate m true ++ false :: encodeCnf (trCnf E n m)) := by
  rw [sw_filter, hz, sw_rnd, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have e := wr_wd_append (swCp E n m 0)
    ((List.range n).flatMap fun i => swCp E n m (i + 1)) []
  simp only [List.append_nil] at e
  show swR .Z (List.map some (wd (swCp E n m 0 ++
    (List.range n).flatMap fun i => swCp E n m (i + 1)))) = _
  rw [e, sw_copy0, sw_all, sw_cnf]

end SCov

end

/-! ## Part 5. Soundness of the code format, sanity checks and the assembly -/

section

open Turing Computability

namespace SCov

open CnfS ISet Clq HSet

/-! ### Soundness of the code format -/

/-- Decoding a header followed by a formula code. -/
theorem sc_decode_fmt (f : Cnf) (m k : ℕ) :
    decodeSC (List.replicate k true ++ false :: (List.replicate m true ++ false :: encodeCnf f)) =
      (f.map (List.map Prod.snd), m, k) := by
  unfold decodeSC
  rw [hs_K_replicate, hs_Tl_replicate, hs_K_replicate, hs_Tl_replicate, decodeCnf_encodeCnf]

/-- Decoding inverts encoding. -/
theorem decodeSC_encodeSC (G : List (List ℕ)) (n k : ℕ) :
    decodeSC (encodeSC G n k) = (G, n, k) := by
  unfold encodeSC
  rw [sc_decode_fmt]
  simp [Function.comp_def]

/-- Soundness of the code format: the code of `(G, n, k)` is in the language
exactly when `{0, …, n - 1}` is covered by at most `k` sets of `G`. -/
theorem encodeSC_mem_setCover (G : List (List ℕ)) (n k : ℕ) :
    encodeSC G n k ∈ SetCover ↔ HasSetCover G n k := by
  show HasSetCover (decodeSC (encodeSC G n k)).1 (decodeSC (encodeSC G n k)).2.1
    (decodeSC (encodeSC G n k)).2.2 ↔ _
  rw [decodeSC_encodeSC]

/-- The code is injective. -/
theorem encodeSC_injective {G G' : List (List ℕ)} {n n' k k' : ℕ}
    (h : encodeSC G n k = encodeSC G' n' k') : G = G' ∧ n = n' ∧ k = k' := by
  have h' := congrArg decodeSC h
  rw [decodeSC_encodeSC, decodeSC_encodeSC] at h'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
  exact ⟨h1, Prod.ext_iff.1 h2⟩

/-! ### The semantics is the standard one -/

theorem ss_getD_lt {G : List (List ℕ)} {i : ℕ} (h : i < G.length) : G.getD i [] = G[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem ss_getD_mem {G : List (List ℕ)} {i : ℕ} (h : i < G.length) : G.getD i [] ∈ G := by
  rw [ss_getD_lt h]
  exact List.getElem_mem h

theorem ss_getD_idxOf {G : List (List ℕ)} {S : List ℕ} (h : S ∈ G) :
    G.getD (G.idxOf S) [] = S := by
  have hl : G.idxOf S < G.length := List.idxOf_lt_length_of_mem h
  rw [ss_getD_lt hl]
  exact List.getElem_idxOf hl

/-- In terms of finite sets. -/
theorem hasSetCover_iff_biUnion (G : List (List ℕ)) (n k : ℕ) :
    HasSetCover G n k ↔ ∃ I : Finset ℕ, I ⊆ Finset.range G.length ∧ I.card ≤ k ∧
      Finset.range n ⊆ I.biUnion fun i => (G.getD i []).toFinset := by
  constructor
  · rintro ⟨I, hk, hI, hc⟩
    refine ⟨I, fun i hi => Finset.mem_range.2 (hI i hi), hk, fun u hu => ?_⟩
    obtain ⟨i, hi, hui⟩ := hc u (Finset.mem_range.1 hu)
    exact Finset.mem_biUnion.2 ⟨i, hi, List.mem_toFinset.2 hui⟩
  · rintro ⟨I, hI, hk, hc⟩
    refine ⟨I, hk, fun i hi => Finset.mem_range.1 (hI hi), fun u hu => ?_⟩
    obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.1 (hc (Finset.mem_range.2 hu))
    exact ⟨i, hi, List.mem_toFinset.1 hui⟩

/-- In terms of a list of at most `k` members of the family. -/
theorem hasSetCover_iff_subfamily (G : List (List ℕ)) (n k : ℕ) :
    HasSetCover G n k ↔ ∃ T : List (List ℕ), (∀ S ∈ T, S ∈ G) ∧ T.length ≤ k ∧
      ∀ u < n, ∃ S ∈ T, u ∈ S := by
  constructor
  · rintro ⟨I, hk, hI, hc⟩
    refine ⟨I.toList.map fun i => G.getD i [], fun S hS => ?_, by simpa using hk,
      fun u hu => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hS
      exact ss_getD_mem (hI i (Finset.mem_toList.1 hi))
    · obtain ⟨i, hi, hui⟩ := hc u hu
      exact ⟨G.getD i [], List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩, hui⟩
  · rintro ⟨T, hT, hk, hc⟩
    refine ⟨(T.map fun S => G.idxOf S).toFinset,
      le_trans (List.toFinset_card_le _) (by simpa using hk), fun i hi => ?_, fun u hu => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
      exact List.idxOf_lt_length_of_mem (hT S hS)
    · obtain ⟨S, hS, huS⟩ := hc u hu
      refine ⟨G.idxOf S, List.mem_toFinset.2 (List.mem_map.2 ⟨S, hS, rfl⟩), ?_⟩
      rw [ss_getD_idxOf (hT S hS)]
      exact huS

/-! ### Sanity checks -/

theorem hasSetCover_mono {G : List (List ℕ)} {n k k' : ℕ} (h : k ≤ k') :
    HasSetCover G n k → HasSetCover G n k' :=
  fun ⟨I, hk, hI⟩ => ⟨I, le_trans hk h, hI⟩

/-- The empty universe is covered by no set at all. -/
theorem hasSetCover_zero_universe (G : List (List ℕ)) (k : ℕ) : HasSetCover G 0 k :=
  ⟨∅, by simp, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩

/-- With budget `0` only the empty universe is covered. -/
theorem hasSetCover_zero_budget (G : List (List ℕ)) (n : ℕ) : HasSetCover G n 0 ↔ n = 0 := by
  constructor
  · rintro ⟨I, hk, -, hc⟩
    have hI0 : I = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨i, hi, -⟩ := hc 0 (Nat.succ_pos n)
      rw [hI0] at hi
      simp at hi
  · rintro rfl
    exact hasSetCover_zero_universe G 0

/-- An element of the universe that lies in no set makes a no-instance. -/
theorem not_hasSetCover_of_uncovered {G : List (List ℕ)} {n u : ℕ} (k : ℕ) (hu : u < n)
    (h : ∀ S ∈ G, u ∉ S) : ¬ HasSetCover G n k := by
  rintro ⟨I, -, hI, hc⟩
  obtain ⟨i, hi, hui⟩ := hc u hu
  exact h _ (ss_getD_mem (hI i hi)) hui

/-- If the budget allows all sets, the instance is a yes-instance exactly
when every element of the universe lies in some set. -/
theorem hasSetCover_of_length_le {G : List (List ℕ)} {n k : ℕ} (hk : G.length ≤ k) :
    HasSetCover G n k ↔ ∀ u < n, ∃ S ∈ G, u ∈ S := by
  constructor
  · rintro ⟨I, -, hI, hc⟩ u hu
    obtain ⟨i, hi, hui⟩ := hc u hu
    exact ⟨_, ss_getD_mem (hI i hi), hui⟩
  · intro h
    refine ⟨Finset.range G.length, by simpa using hk, fun i hi => Finset.mem_range.1 hi,
      fun u hu => ?_⟩
    obtain ⟨S, hS, huS⟩ := h u hu
    refine ⟨G.idxOf S, Finset.mem_range.2 (List.idxOf_lt_length_of_mem hS), ?_⟩
    rw [ss_getD_idxOf hS]
    exact huS

/-- Elements outside the universe, the order of the elements and repetitions
inside a set do not matter. -/
theorem hasSetCover_congr_sets {G G' : List (List ℕ)} {n k : ℕ} (hl : G.length = G'.length)
    (h : ∀ i, ∀ u < n, u ∈ G.getD i [] ↔ u ∈ G'.getD i []) :
    HasSetCover G n k ↔ HasSetCover G' n k := by
  refine exists_congr fun I => and_congr_right fun _ => and_congr (by rw [hl]) ?_
  refine forall₂_congr fun u hu => exists_congr fun i => and_congr_right fun _ => h i u hu

/-- A repeated set does not help: appending a copy of a member of the family
changes nothing. -/
theorem hasSetCover_append_dup {G : List (List ℕ)} {S : List ℕ} (n k : ℕ) (hS : S ∈ G) :
    HasSetCover (G ++ [S]) n k ↔ HasSetCover G n k := by
  have hleft : ∀ i, i < G.length → (G ++ [S]).getD i [] = G.getD i [] := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  constructor
  · rintro ⟨I, hk, hI, hc⟩
    refine ⟨I.image fun i => if i < G.length then i else G.idxOf S,
      le_trans Finset.card_image_le hk, fun j hj => ?_, fun u hu => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      split
      · assumption
      · exact List.idxOf_lt_length_of_mem hS
    · obtain ⟨i, hi, hui⟩ := hc u hu
      refine ⟨_, Finset.mem_image.2 ⟨i, hi, rfl⟩, ?_⟩
      by_cases hlt : i < G.length
      · simp only [hlt, ↓reduceIte]
        rw [← hleft i hlt]
        exact hui
      · simp only [hlt, ↓reduceIte]
        rw [ss_getD_idxOf hS]
        have hlen := hI i hi
        have hi' : i = G.length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega
        subst hi'
        simpa [List.getD_eq_getElem?_getD] using hui
  · rintro ⟨I, hk, hI, hc⟩
    refine ⟨I, hk, fun i hi => ?_, fun u hu => ?_⟩
    · have := hI i hi
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · obtain ⟨i, hi, hui⟩ := hc u hu
      exact ⟨i, hi, by rw [hleft i (hI i hi)]; exact hui⟩

theorem nil_mem_setCover : ([] : List Bool) ∈ SetCover := hasSetCover_zero_universe [] 0

theorem ss_K_all (k : ℕ) : hsK (List.replicate k true) = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

theorem ss_Tl_all (k : ℕ) : hsTl (List.replicate k true) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem ss_decode_all (k : ℕ) : decodeSC (List.replicate k true) = ([], 0, k) := by
  unfold decodeSC
  rw [ss_K_all, ss_Tl_all]
  rfl

/-- A string without `false` has the empty family and the empty universe: it
is in the language. -/
theorem replicate_mem_setCover (k : ℕ) : List.replicate k true ∈ SetCover := by
  show HasSetCover (decodeSC (List.replicate k true)).1 (decodeSC (List.replicate k true)).2.1
    (decodeSC (List.replicate k true)).2.2
  rw [ss_decode_all]
  exact hasSetCover_zero_universe [] k

/-- A non-empty universe and the empty family: not in the language. -/
theorem emptyFamily_notMem_setCover (n k : ℕ) : encodeSC [] (n + 1) k ∉ SetCover := by
  rw [encodeSC_mem_setCover]
  exact not_hasSetCover_of_uncovered k (Nat.succ_pos n) (fun S hS => absurd hS (by simp))

theorem chain_mem_setCover : encodeSC [[0, 1], [1, 2], [2]] 3 2 ∈ SetCover := by
  rw [encodeSC_mem_setCover]
  refine ⟨{0, 1}, by simp, fun i hi => ?_, fun u hu => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  · interval_cases u
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩

theorem disjoint_notMem_setCover : encodeSC [[0], [1]] 2 1 ∉ SetCover := by
  rw [encodeSC_mem_setCover]
  rintro ⟨I, hk, hI, hc⟩
  obtain ⟨a, haI, ha⟩ := hc 0 (by omega)
  obtain ⟨b, hbI, hb⟩ := hc 1 (by omega)
  have ha2 : a < 2 := hI a haI
  have hb2 : b < 2 := hI b hbI
  have ha0 : a = 0 := by
    interval_cases a
    · rfl
    · simp at ha
  have hb1 : b = 1 := by
    interval_cases b
    · simp at hb
    · rfl
  subst ha0 hb1
  have : ({0, 1} : Finset ℕ).card ≤ I.card :=
    Finset.card_le_card fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  simp at this
  omega

/-- The sign bit of an element is ignored by the decoder: an ill-formed
string. -/
theorem decodeSC_sign :
    decodeSC [true, false, true, false, true, false, false, false] = ([[0]], 1, 1) := by
  decide +kernel

theorem setCover_ne_zero : SetCover ≠ (0 : Language Bool) := fun h => by
  have := nil_mem_setCover
  rw [h] at this
  exact this

theorem setCover_ne_top : SetCover ≠ (⊤ : Language Bool) := fun h =>
  emptyFamily_notMem_setCover 0 0 (h ▸ trivial)

end SCov

end

section

open Turing Computability

namespace SCov

open CnfS ISet Clq HSet

/-! ### The specification of the transposition -/

theorem sa_filter_incE (val : Lit → ℕ) (f : Cnf) (j : ℕ) :
    (incE val j f).filter (fun e => decide (e.1 = 0)) = [] := by
  rw [List.filter_eq_nil_iff]
  rintro ⟨a, b⟩ h
  obtain ⟨i, -, -, l, -, rfl⟩ := (sp_mem_incE val f j a b).1 h
  simp

/-- The transposition, for every bitstring: the budget, the number of
complete sets, and the clauses of the incidence list. `J` are junk edges
coming from an unfinished last set. -/
theorem scT_spec (hs : Bool) (w : List Bool) : ∃ J : List (ℕ × ℕ),
    (∀ e ∈ J, e.2 = (decodeCnf (qTl hs w)).length) ∧
    scT hs w = List.replicate (hsK w) true ++ false ::
      (List.replicate (decodeCnf (qTl hs w)).length true ++ false ::
        encodeCnf (trCnf (List.replicate (hsK w) (0, 0) ++
          (incE (qVal hs) 0 (decodeCnf (qTl hs w)) ++ J)) (qN hs w)
          (decodeCnf (qTl hs w)).length)) := by
  obtain ⟨J, hJ, hQ⟩ := scQ_spec hs w
  refine ⟨J, fun e he => (hJ e he).2, ?_⟩
  generalize (decodeCnf (qTl hs w)).length = m at hJ hQ ⊢
  generalize hE : List.replicate (hsK w) ((0 : ℕ), (0 : ℕ)) ++
    (incE (qVal hs) 0 (decodeCnf (qTl hs w)) ++ J) = E at hQ ⊢
  obtain ⟨h1, h2⟩ := sw_reader E (qN hs w) m
  obtain ⟨a1, -⟩ := round_spec tk0 selN _ (qN hs w + 1) T0.rz _ h1 h2 rfl
    (fun r hr => as_tk0 _ (as_tail0 E _ _ r hr))
  have a1' : (roundF tk0 selN
      (Universal.trRun t0δ t0Fin .s0 (encodeIS E (qN hs w) m))).filterMap id =
      wd (rnd (qN hs w + 1) selN (runs0 E (qN hs w) m)) := a1
  have hc : (E.filter fun e => decide (e.1 = 0)).length = hsK w := by
    have hJ0 : J.filter (fun e => decide (e.1 = 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have := (hJ e he).1
      simp
      omega
    rw [← hE, List.filter_append, List.filter_append, sa_filter_incE, hJ0]
    simp
  show swR .Z (roundF tk0 selN (Universal.trRun t0δ t0Fin .s0 (scQ hs w))) = _
  rw [hQ, sw_spec E (qN hs w) m _ a1', hc]

theorem scQ_computable (hs : Bool) :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (scQ hs)) := by
  obtain ⟨h2⟩ := absComputable
  have h1 := Universal.transducerComputable (id : List Bool → List Bool) (qδ hs) qFin .K
  exact CSat.computable_congr (compComputableInPolyTime h1 h2) fun _ => rfl

theorem scT_computable (hs : Bool) :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (scT hs)) := by
  obtain ⟨h0⟩ := scQ_computable hs
  have h1 := Universal.transducerComputable (id : List Bool → List Bool) t0δ t0Fin .s0
  obtain ⟨h2⟩ := round_computable tk0 selN
  have h4 := Universal.transducerComputable
    (id : List (Option (Lt (Option (T0 × Fin 4)))) → _) sδ (fun _ => []) .Z
  exact CSat.computable_congr
    (compComputableInPolyTime (compComputableInPolyTime (compComputableInPolyTime h0 h1) h2) h4)
    fun _ => rfl

/-! ### The reduction from Hitting Set -/

theorem scRed_decode (w : List Bool) : ∃ J : List (ℕ × ℕ),
    (∀ e ∈ J, e.2 = (decodeCnf (hsTl w)).length) ∧
    decodeSC (scRed w) = ((trCnf (List.replicate (hsK w) (0, 0) ++
      (incE (qVal true) 0 (decodeCnf (hsTl w)) ++ J)) (2 * (hsTl w).length)
      (decodeCnf (hsTl w)).length).map (List.map Prod.snd), (decodeCnf (hsTl w)).length,
      hsK w) := by
  obtain ⟨J, hJ, h⟩ := scT_spec true w
  exact ⟨J, hJ, by rw [scRed, h, sc_decode_fmt]; rfl⟩

/-- Correctness of the reduction, for every bitstring. -/
theorem scRed_mem (w : List Bool) : w ∈ HittingSet ↔ scRed w ∈ SetCover := by
  obtain ⟨J, hJ, h⟩ := scRed_decode w
  show HasHit (decodeHS w).1 (decodeHS w).2 ↔
    HasSetCover (decodeSC (scRed w)).1 (decodeSC (scRed w)).2.1 (decodeSC (scRed w)).2.2
  rw [h]
  refine sp_hard (decodeCnf (hsTl w)) (hsK w) (2 * (hsTl w).length) J hJ fun c hc l hl => ?_
  have h1 := decode_var_lt (hsTl w) c hc l hl
  have h3 : litEl l ≤ 2 * l.2 + 1 := by
    unfold litEl
    split <;> omega
  omega

theorem scRed_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits scRed) :=
  scT_computable true

/-! ### The verifier -/

theorem sa_tl_copy (x : List Bool) :
    Universal.trRun tlδ (fun _ => []) (some true) x = x := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (List.cons a) ih

theorem sa_tl_mid (x : List Bool) :
    Universal.trRun tlδ (fun _ => []) (some false) x = hsTl x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases a
    · exact sa_tl_copy x
    · exact ih

theorem sa_tl (x : List Bool) :
    Universal.trRun tlδ (fun _ => []) none x = hsTl (hsTl x) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases a
    · exact sa_tl_mid x
    · exact ih

/-- The formula of the verifier, for every bitstring. -/
theorem scForm_spec (x : List Bool) : ∃ J : List (ℕ × ℕ),
    (∀ e ∈ J, e.2 = (decodeCnf (hsTl (hsTl x))).length) ∧
    scForm x = encodeCnf (trCnf (List.replicate (hsK x) (0, 0) ++
      (incE (qVal false) 0 (decodeCnf (hsTl (hsTl x))) ++ J)) (hsK (hsTl x))
      (decodeCnf (hsTl (hsTl x))).length) := by
  obtain ⟨J, hJ, h⟩ := scT_spec false x
  refine ⟨J, hJ, ?_⟩
  rw [scForm, sa_tl, h, hs_Tl_replicate, hs_Tl_replicate]
  rfl

theorem scForm_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits scForm) := by
  obtain ⟨h1⟩ := scT_computable false
  have h2 := Universal.transducerComputable (id : List Bool → List Bool) tlδ (fun _ => []) none
  exact CSat.computable_congr (compComputableInPolyTime h1 h2) fun _ => rfl

theorem scV1_eq (x c : List Bool) :
    scV1 (x, c) = cnfEval (fun v => c.getD v false) (decodeCnf (scForm x)) := by
  unfold scV1 ccRed
  rw [cc_eval]

theorem scV1_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool scV1) := by
  obtain ⟨h1⟩ := scForm_computable
  obtain ⟨h2⟩ := ccRed_computable
  obtain ⟨h3⟩ := CSat.evalComputable
  exact ⟨compComputableInPolyTime
    (pairMapComputableInPolyTime (compComputableInPolyTime h1 h2)) h3⟩

theorem scV_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBool scV) := by
  obtain ⟨h1⟩ := scV1_computable
  obtain ⟨h2⟩ := hv_B_computable
  exact ⟨bothComputableInPolyTime (fun a b : Bool => a && !b) h1 h2⟩

theorem scV_iff (x c : List Bool) : scV (x, c) = true ↔
    cnfEval (fun v => c.getD v false) (decodeCnf (scForm x)) = true ∧ c.count true ≤ hsK x := by
  show (scV1 (x, c) && !hsVB (x, c)) = true ↔ _
  rw [Bool.and_eq_true, scV1_eq, hv_B_eq]
  simp

/-- Correctness of the verifier, with certificates of length at most `|x|`:
the certificate marks the positions of the chosen sets. -/
theorem scV_correct (x : List Bool) :
    x ∈ SetCover ↔ ∃ c : List Bool, c.length ≤ x.length ∧ scV (x, c) = true := by
  obtain ⟨J, hJ, h⟩ := scForm_spec x
  have hL : (decodeCnf (hsTl (hsTl x))).length ≤ x.length :=
    le_trans (sp_decode_length_le _) (le_trans (hs_Tl_le _) (hs_Tl_le _))
  have key := sp_cert (decodeCnf (hsTl (hsTl x))) (hsK (hsTl x)) (hsK x) x.length J hJ hL
  show HasSetCover (decodeSC x).1 (decodeSC x).2.1 (decodeSC x).2.2 ↔ _
  refine key.trans (exists_congr fun c => and_congr_right fun _ => ?_)
  rw [scV_iff, h, decodeCnf_encodeCnf]

end SCov

/-! ### The theorems -/

theorem hittingSet_reducible_setCover : PolyTimeReducible HittingSet SetCover :=
  ⟨SCov.scRed, SCov.scRed_computable, SCov.scRed_mem⟩

/-- Set Cover is in NP. -/
theorem inNP_setCover : InNP SetCover :=
  ⟨SCov.scV, Polynomial.X, SCov.scV_computable, fun x => by
    rw [Polynomial.eval_X]
    exact SCov.scV_correct x⟩

theorem npHard_setCover : NPHard SetCover :=
  npHard_of_reducible npHard_hittingSet hittingSet_reducible_setCover

theorem setCover_npComplete : NPComplete SetCover :=
  ⟨inNP_setCover, npHard_setCover⟩

theorem pEqNP_iff_inP_setCover : PEqNP ↔ InP SetCover :=
  pEqNP_iff_npComplete_inP setCover_npComplete

theorem cnfSat_reducible_setCover : PolyTimeReducible CnfSat SetCover :=
  npHard_setCover CnfSat inNP_cnfSat

theorem threeSat_reducible_setCover : PolyTimeReducible ThreeSat SetCover :=
  npHard_setCover ThreeSat inNP_threeSat

theorem setCover_reducible_hittingSet : PolyTimeReducible SetCover HittingSet :=
  npHard_hittingSet SetCover inNP_setCover

end

#print axioms hittingSet_reducible_setCover
#print axioms inNP_setCover
#print axioms npHard_setCover
#print axioms setCover_npComplete
#print axioms pEqNP_iff_inP_setCover
#print axioms cnfSat_reducible_setCover
#print axioms threeSat_reducible_setCover
#print axioms setCover_reducible_hittingSet
#print axioms SCov.sp_congr
#print axioms SCov.sp_mem_incE
#print axioms SCov.sp_toks_length_le
#print axioms SCov.sp_grp_length_le
#print axioms SCov.sp_decode_length_le
#print axioms SCov.sp_getD_map
#print axioms SCov.sp_mem_trCl
#print axioms SCov.sp_trFam_length
#print axioms SCov.sp_trFam_getD
#print axioms SCov.sp_eval
#print axioms SCov.sp_mem_edges
#print axioms SCov.sp_hard
#print axioms SCov.sp_cert
#print axioms SCov.sq_bump
#print axioms SCov.sq_rep
#print axioms SCov.sq_val_zero
#print axioms SCov.sq_val_succ
#print axioms SCov.sq_run
#print axioms SCov.sq_tokE
#print axioms SCov.sq_N
#print axioms SCov.sq_K
#print axioms SCov.scQ_spec
#print axioms SCov.sw_rd_eu
#print axioms SCov.sw_rd_ev
#print axioms SCov.sw_rd_edges
#print axioms SCov.sw_reader
#print axioms SCov.sw_none
#print axioms SCov.sw_filter
#print axioms SCov.sw_units
#print axioms SCov.sw_rz
#print axioms SCov.sw_edge0
#print axioms SCov.sw_edges0
#print axioms SCov.sw_rnd
#print axioms SCov.sw_tail0
#print axioms SCov.sw_copy0
#print axioms SCov.sw_edge
#print axioms SCov.sw_edges
#print axioms SCov.sw_tail
#print axioms SCov.sw_copy
#print axioms SCov.sw_all
#print axioms SCov.sw_cnf
#print axioms SCov.sw_spec
#print axioms SCov.sc_decode_fmt
#print axioms SCov.decodeSC_encodeSC
#print axioms SCov.encodeSC_mem_setCover
#print axioms SCov.encodeSC_injective
#print axioms SCov.ss_getD_lt
#print axioms SCov.ss_getD_mem
#print axioms SCov.ss_getD_idxOf
#print axioms SCov.hasSetCover_iff_biUnion
#print axioms SCov.hasSetCover_iff_subfamily
#print axioms SCov.hasSetCover_mono
#print axioms SCov.hasSetCover_zero_universe
#print axioms SCov.hasSetCover_zero_budget
#print axioms SCov.not_hasSetCover_of_uncovered
#print axioms SCov.hasSetCover_of_length_le
#print axioms SCov.hasSetCover_congr_sets
#print axioms SCov.hasSetCover_append_dup
#print axioms SCov.nil_mem_setCover
#print axioms SCov.ss_K_all
#print axioms SCov.ss_Tl_all
#print axioms SCov.ss_decode_all
#print axioms SCov.replicate_mem_setCover
#print axioms SCov.emptyFamily_notMem_setCover
#print axioms SCov.chain_mem_setCover
#print axioms SCov.disjoint_notMem_setCover
#print axioms SCov.decodeSC_sign
#print axioms SCov.setCover_ne_zero
#print axioms SCov.setCover_ne_top
#print axioms SCov.sa_filter_incE
#print axioms SCov.scT_spec
#print axioms SCov.scQ_computable
#print axioms SCov.scT_computable
#print axioms SCov.scRed_decode
#print axioms SCov.scRed_mem
#print axioms SCov.scRed_computable
#print axioms SCov.sa_tl_copy
#print axioms SCov.sa_tl_mid
#print axioms SCov.sa_tl
#print axioms SCov.scForm_spec
#print axioms SCov.scForm_computable
#print axioms SCov.scV1_eq
#print axioms SCov.scV1_computable
#print axioms SCov.scV_computable
#print axioms SCov.scV_iff
#print axioms SCov.scV_correct

end PvsNpCertificates
