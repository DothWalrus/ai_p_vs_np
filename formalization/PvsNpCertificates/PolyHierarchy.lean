module

public import PvsNpCertificates.CoNP
public import PvsNpCertificates.LeftToSolveR1
import Mathlib.Tactic

/-!
The polynomial hierarchy for the classes `InP` and `InNP` of `Statement.lean`,
and its collapse to P under the hypothesis `PEqNP`:

    theorem sigmaP_one_iff (L : Language Bool) : SigmaP 1 L ↔ InNP L
    theorem sigmaP_subset_inP_of_pEqNP (h : PEqNP) :
        ∀ (k : ℕ) (L : Language Bool), SigmaP k L → InP L
    theorem pEqNP_iff_inPH_subset_inP : PEqNP ↔ ∀ L : Language Bool, InPH L → InP L
    theorem pNeNP_of_sigmaP_not_inP :
        (∃ (k : ℕ) (L : Language Bool), SigmaP k L ∧ ¬ InP L) → PNeNP
    theorem sigmaP_iff_alt (k : ℕ) (L : Language Bool) :
        SigmaP k L ↔ ∃ (R : Language Bool) (q : Polynomial ℕ), InP R ∧
          ∀ x, x ∈ L ↔ Alt R (q.eval x.length) k true x

Every statement of this file is proved in it. The material is classical: the
hierarchy is due to Meyer and Stockmeyer (1972) and Stockmeyer (1976), and
its description by polynomially bounded quantifiers, which is used here as
the definition, to Stockmeyer (1976) and Wrathall (1976). No collapse and no
separation is proved: every collapse result is an implication from a
hypothesis written in its statement (`PEqNP`, `NPEqCoNP`, an inclusion
between two levels, or that an NP-complete language is in P or in coNP).
Whether the hierarchy is proper, that is, whether all its levels are
distinct, is open, and nothing in this file decides it (that `Σ_0` and `Σ_1`
differ is `PNeNP`, by `sigmaP_zero` and `sigmaP_one_iff`). Neither `PEqNP`
nor `PNeNP` is proved here, and neither is assumed other than as an explicit
hypothesis of a theorem; nothing in this file bears on which of them holds.

## Definitions

Helper declarations are in the helper namespace `PH`.

    def PH.pairCode (x y : List Bool) : List Bool :=
      x.flatMap (fun b => [true, b]) ++ false :: y
    def PH.unpair : List Bool → List Bool × List Bool
      | [] => ([], [])
      | false :: r => ([], r)
      | [true] => ([], [])
      | true :: b :: r => (b :: (unpair r).1, (unpair r).2)

    def PH.ExP (C : Language Bool → Prop) (L : Language Bool) : Prop :=
      ∃ (B : Language Bool) (p : Polynomial ℕ), C B ∧
        ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ pairCode x y ∈ B
    def PH.Co (C : Language Bool → Prop) (L : Language Bool) : Prop := C (complement L)

    def SigmaP : ℕ → Language Bool → Prop
      | 0 => InP
      | k + 1 => PH.ExP (PH.Co (SigmaP k))
    def PiP (k : ℕ) (L : Language Bool) : Prop := SigmaP k (complement L)
    def InPH (L : Language Bool) : Prop := ∃ k, SigmaP k L

In words: `Σ_0` is P. A language `L` is in `Σ_(k+1)` when there are a language
`B` whose complement is in `Σ_k` and a polynomial `p` such that `x ∈ L` holds
exactly when some witness `y` of length at most `p(|x|)` puts the pair code of
`(x, y)` in `B`. `Π_k` consists of the complements of the languages of `Σ_k`,
and the hierarchy is the union of the levels `Σ_k`.

For the description by alternating quantifiers:

    def PH.Alt (R : Language Bool) (N : ℕ) : ℕ → Bool → List Bool → Prop
      | 0, _, w => w ∈ R
      | k + 1, true, w => ∃ y : List Bool, y.length ≤ N ∧ Alt R N k false (pairCode w y)
      | k + 1, false, w => ∀ y : List Bool, y.length ≤ N → Alt R N k true (pairCode w y)

`Alt R N k true x` says: there is `y₁` such that for all `y₂` there is `y₃`
and so on, `k` quantifiers over bitstrings of length at most `N`, such that
the nested pair code `⟨…⟨⟨x, y₁⟩, y₂⟩…, y_k⟩` is in `R`; with `false` the first
quantifier is universal (`PH.alt_one_true`, `PH.alt_two_true`,
`PH.alt_three_true` spell out the first cases).

## Conventions

* The pair code. Every bit `b` of `x` is written as the two bits `true, b`;
  then comes one `false`; then `y`, unchanged. The length is `2 |x| + 1 + |y|`
  (`PH.pairCode_length`), the code is injective (`PH.pairCode_injective`),
  and it is the pair encoding `LTS.encodeBitPair` of `LeftToSolve.lean`
  (`PH.pairCode_eq_encodeBitPair`).
* The decoder `PH.unpair` is total and inverts the code
  (`PH.unpair_pairCode`). Every bitstring is a pair code, or a string of
  flagged bits `x.flatMap (fun b => [true, b])` that lacks the terminating
  `false`, or such a string followed by one more `true`
  (`PH.pairCode_or_open`). The last two kinds are not pair codes
  (`PH.flatMap_ne_pairCode`, `PH.flatMap_true_ne_pairCode`), and they decode
  to `(x, [])`, as does the pair code of `(x, [])` (`PH.unpair_flatMap`,
  `PH.unpair_flatMap_true`); a dangling `true` is dropped. In particular the
  empty string and the string `[true]` decode to `([], [])`. So `unpair` is
  not injective, and `pairCode (unpair w).1 (unpair w).2 = w` holds exactly
  when `w` is a pair code (`PH.pairCode_unpair_iff`). Decoding never
  lengthens (`PH.unpair_length`). The pair codes are recognised by the
  Boolean test `PH.isCode` (`PH.isCode_iff`) and form a language of P
  (`PH.inP_codes`).
* The maps `PH.fstOf`, `PH.mapFst r` and `PH.assoc` are defined on every
  bitstring through `unpair`: a string that is not a pair code is treated as
  its decoding. The values of `PH.mapFst r` and `PH.assoc` are pair codes by
  definition. Likewise membership of a string in `PH.lenLang p` or in
  `PH.verLang V` depends only on its decoding. `PH.lift k D` consists of the
  strings `w` for which `fstOf`, applied `k` times to `w`, is in `D`
  (`PH.mem_lift`).
* Level `k + 1` is defined with one existential quantifier, one polynomial
  bound on the length of the witness, evaluated at the length of `x`, and the
  particular pair code above. As in `InNP`, the witness is bounded only in
  the quantifier: the language `B` may contain pair codes whose second
  component is longer than the bound, and strings that are not pair codes.
  The pair code, the total decoder and these choices were made for the
  convenience of the proofs. They are harmless only to the extent proved
  here: every level is closed under polynomial-time reductions
  (`sigmaP_of_reducible`); the language `B` can be chosen to consist of pair
  codes without over-long witnesses (`sigmaP_succ_strict`); two bounded
  existential quantifiers merge into one (`exP_sigmaP_succ`); every level is
  described by alternating quantifiers with a common bound
  (`sigmaP_iff_alt`); and in the step from `Π_k` to `Σ_(k+1)` the pair code
  may be replaced by any code that is translated into this one and back by
  polynomial-time maps (`sigmaP_succ_iff_of_recode`, with the reversed pair
  code as an instance, `sigmaP_succ_iff_reverse`). A hierarchy that uses
  another pair code at every level is not defined here, and no general
  statement about arbitrary pairing functions is proved. In `sigmaP_iff_alt`
  tuples are coded by nested pair codes, the first component innermost.
* `Π_k` is defined by complementation, `Σ_0 = Π_0 = P` (`sigmaP_zero`,
  `piP_zero`), and `InPH` is the union of the `Σ_k`, which is also the union
  of the `Π_k` (`inPH_iff_exists_piP`).
* This is the definition by bounded quantifiers. It is proved equivalent to
  the usual explicit forms: `Σ_1` is `InNP` (`sigmaP_one_iff`), `Π_1` is
  `InCoNP` (`piP_one_iff`), and for every `k` the level `Σ_k` (`Π_k`)
  consists of the languages defined by `k` alternating quantifiers, the first
  existential (universal), over bitstrings of length at most `q(|x|)`, in
  front of a language of P (`sigmaP_iff_alt`, `piP_iff_alt`). The definition
  by oracle machines, the classes `Δ_k` and alternating machines are not
  formalized.

## What is proved

Part 1, the pair code, and Part 2, the machine facts.

* `PH.pairCode_computable` (M1): `fun q => pairCode q.1 q.2` is computable in
  polynomial time from the tagged pair encoding `encodePair` to bitstrings.
* `PH.unpair_computable` (M2): `unpair` is computable in polynomial time from
  bitstrings to `encodePair`; the transducer is correct on every bitstring
  (`PH.ofBit_unpair`).
* `PH.fst_computable`, `PH.fstOf_computable`: the first projection of a
  tagged pair, and of the decoding of a bitstring. `PH.mapFst_computable`:
  for a polynomial-time `r`, the map `mapFst r`, which applies `r` to the
  first component of the decoding. `PH.isCode_computable`: the test for
  pair codes (`PH.pc_run`: the recogniser is correct on every bitstring).

Part 3, languages of P read through the decoder: `PH.inP_preimage_fstOf`
(for `D` in P), `PH.inP_lenLang`, `PH.inP_codes`, `PH.inP_verLang` (for a
polynomial-time verifier), and `PH.reducible_preimage` (for a
polynomial-time map).

Part 4, the operators: `PH.exP_mono`, `PH.exP_congr`, and the key lemma with
its converse,

    theorem PH.exP_inP_imp_inNP {L : Language Bool} : ExP InP L → InNP L
    theorem PH.inNP_imp_exP_inP {L : Language Bool} : InNP L → ExP InP L

The first runs M1 and then the decider; the second uses the language
`PH.verLang verify` of the strings whose decoding the verifier accepts,
decided by M2 followed by the verifier.

Part 5, the low levels: `sigmaP_zero`, `piP_zero`, `sigmaP_one_iff`,
`piP_one_iff`, `sigmaP_two_iff` (a bounded existential quantifier over a
language of coNP), `piP_two_iff`, `sigmaP_succ_iff`, `piP_succ_iff`.

Part 6, the collapse under P = NP: `sigmaP_subset_inP_of_pEqNP` (by induction
on `k`, from the key lemma and closure of P under complement),
`piP_subset_inP_of_pEqNP`, `inPH_subset_inP_of_pEqNP`,
`pEqNP_iff_inPH_subset_inP`, the contrapositives `pNeNP_of_sigmaP_not_inP`,
`pNeNP_of_piP_not_inP`, `pNeNP_of_inPH_not_inP`, the inclusions `inPH_of_inP`
and `inPH_of_inNP`, and `inPH_subset_inP_iff_of_npComplete`,
`inPH_subset_inP_iff_inP_cnfSat` (the hierarchy is contained in P exactly
when a given NP-complete language, for instance `CnfSat`, is in P). More
generally `sigmaP_collapse`: if `Σ_(k+1) ⊆ Σ_k` then every `Σ_(k+m)` is
contained in `Σ_k`.

Part 7, closure and nesting. `sigmaP_inf_inP`, `sigmaP_sup_inP`,
`piP_inf_inP`, `piP_sup_inP`: each level is closed under intersection and
union with a language of P. `sigmaP_succ_strict`: the strict form mentioned
above. `sigmaP_of_reducible`, `piP_of_reducible`, `inPH_of_reducible`: closure
downwards under polynomial-time many-one reductions; the induction step
applies the reduction to the first component of a pair code
(`PH.mapFst_computable`) and uses the polynomial bound on the output length
of a reduction (`reduction_length` of `Closure.lean`) and the strict form.
`sigmaP_succ_of_piP`, `sigmaP_succ_of_sigmaP`, `piP_succ_of_sigmaP`,
`piP_succ_of_piP`, collected in `sigmaP_piP_subset_succ`:
`Σ_k ∪ Π_k ⊆ Σ_(k+1) ∩ Π_(k+1)` (a dummy quantifier); hence `sigmaP_mono`,
`piP_mono`, `sigmaP_of_inP`, `piP_of_inP`, `inPH_of_inCoNP`,
`inPH_complement_iff`. With these, `sigmaP_iff_inP_of_pEqNP`,
`piP_iff_inP_of_pEqNP`, `inPH_iff_inP_of_pEqNP`, `pEqNP_iff_inPH_iff_inP`, and
`inPH_iff_sigmaP_of_collapse`, `sigmaP_iff_piP_of_collapse` (if
`Σ_(k+1) ⊆ Σ_k` then the hierarchy equals `Σ_k`, and `Σ_k = Π_k`).

Part 8, two explicit quantifiers with separate bounds:

    theorem sigmaP_two_iff_exists_forall (L : Language Bool) :
        SigmaP 2 L ↔ ∃ (R : Language Bool) (p q : Polynomial ℕ), InP R ∧
          ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧
            ∀ z : List Bool, z.length ≤ q.eval x.length →
              pairCode (pairCode x y) z ∈ R

and the dual `piP_two_iff_forall_exists`.

Part 9, alternating quantifiers for every level: `sigmaP_iff_alt` (above) and
`piP_iff_alt`. One direction is `sigmaP_altLang` (hypotheses: `R` in P, and
the bound is `q` of the length of `g w` for a polynomial-time map `g` that
does not lengthen; the theorem is used with `g = id`); the other is
`sigmaP_alt_aux`, whose statement is generalised for the induction (strings
of length at most `m n`, any bound `N ≥ q₀ n`). They rest on `PH.alt_not`
(negation exchanges the quantifiers and complements `R`) and
`PH.alt_inf_lift` (a test on the string to which the quantified strings are
attached can be moved out of the quantifiers), with `PH.inP_lift`.

Part 10, sanity: `countable_sigmaP`, `countable_piP`, `countable_inPH`,
`exists_not_inPH` (some language is in no level; a counting argument that
exhibits no language), `exists_not_sigmaP`, `exists_not_piP`, and
`sigmaP_empty`, `sigmaP_univ`, `piP_empty`, `piP_univ`.

Part 11 goes beyond the collapse under P = NP. `exP_sigmaP_succ`: a bounded
existential quantifier over a language of `Σ_(k+1)` gives a language of
`Σ_(k+1)` (the two witnesses are packed into one pair code and unpacked by
the reassociation map `PH.assoc`, `PH.assoc_computable`); `exP_inNP` is the
case of NP, `piP_succ_of_forall` the dual. `sigmaP_inf`, `sigmaP_sup`,
`piP_inf`, `piP_sup`, `inPH_inf`, `inPH_sup`: every level and the hierarchy
are closed under intersection and union. `inPH_iff_sigmaP_of_piP_subset`: if
`Π_(k+1) ⊆ Σ_(k+1)` then the hierarchy equals `Σ_(k+1)`;
`inPH_iff_inNP_of_npEqCoNP`, `npEqCoNP_iff_inPH_subset_inNP` (NP = coNP
exactly when the hierarchy is contained in NP), the contrapositive
`not_npEqCoNP_of_inPH_not_inNP`, and the instances
`inPH_iff_inNP_of_npComplete_inCoNP`, `inPH_iff_inNP_of_inNP_compl_cnfSat`
(if CNF unsatisfiability is in NP then the hierarchy equals NP). Finally,
another pair code in one step of the recursion: `PH.exP_iff_of_recode` (for
a class closed under reductions and a code translated into `pairCode` and
back by polynomial-time maps), `sigmaP_succ_iff_of_recode`,
`sigmaP_succ_iff_reverse`.

## What is not proved

* No collapse and no separation. Every collapse theorem has its hypothesis in
  the statement. No language is shown to lie in one level and not in a lower
  one; `exists_not_inPH` is a counting argument about languages outside the
  whole hierarchy.
* Nothing about the hierarchy and space or exponential time: the inclusion
  of the hierarchy in PSPACE (or in EXP) is not proved here.
* No complete problems for the levels `Σ_k`, `Π_k` with `k ≥ 2`, no oracle
  machines, no classes `Δ_k`, no alternating machines. In particular the
  equivalence of the definition used here with the definition by oracle
  machines (`Σ_(k+1)` as NP with an oracle from `Σ_k`) is not proved; it is
  taken from the literature.
* The collapse to level `k` from `Σ_k = Π_k` is proved for `k ≥ 1` only
  (`inPH_iff_sigmaP_of_piP_subset`); for `k = 0` the hypothesis `Σ_0 = Π_0`
  always holds (`piP_zero`), so nothing follows from it.
* Converses are proved only for the collapse to P and to NP
  (`pEqNP_iff_inPH_subset_inP`, `npEqCoNP_iff_inPH_subset_inNP` and their
  variants). A collapse of the hierarchy to a level `Σ_k` with `k ≥ 2` is not
  known to imply `PEqNP` or `NPEqCoNP`, and no such implication is claimed.

## Machines

No new Turing machine is defined. The machine facts are instances of the
generic finite-state transducer machine (`Universal.transducerComputable`),
composed with `compComputableInPolyTime`, `pairMapComputableInPolyTime`,
`anyComputableInPolyTime` and `lenLe_computable` (`Composition.lean`,
`Closure.lean`), through the combinators `LTSRone.ptComp` and
`LTSRone.ptReenc` of `LeftToSolveR1.lean`. M1 and M2 use the transition
tables `LTSAux.toBitδ` and `LTSAux.ofBitδ` of `LeftToSolve.lean`; for M2 the
table is proved correct here on all bitstrings, not only on pair codes.
Three transition tables are new: `PH.fstδ` (one state), `PH.pcδ` (three
states) and `PH.asδ` (five states). `sigmaP_succ_iff_reverse` uses the
reversal machine `CSat.revComputable` of `CircuitSat.lean`, and
`sigmaP_iff_alt` uses Mathlib's identity machine.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

namespace PH

/-! ## Part 1. The pair code (no machines) -/

/-- The pair code of two bitstrings: every bit `b` of `x` is written
`true, b`; then `false`; then `y` unchanged. -/
def pairCode (x y : List Bool) : List Bool := x.flatMap (fun b => [true, b]) ++ false :: y

/-- The total decoder: `true, b` contributes `b` to the first component;
after the first `false` in flag position everything belongs to the second
component. If the string ends before such a `false` (the empty string, or a
dangling flag `true`), the second component is empty and a dangling flag is
dropped. -/
def unpair : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: r => ([], r)
  | [true] => ([], [])
  | true :: b :: r => (b :: (unpair r).1, (unpair r).2)

theorem pairCode_nil (y : List Bool) : pairCode [] y = false :: y := rfl

theorem pairCode_cons (b : Bool) (x y : List Bool) :
    pairCode (b :: x) y = true :: b :: pairCode x y := rfl

/-- Decoding inverts coding. -/
theorem unpair_pairCode (x y : List Bool) : unpair (pairCode x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    show (b :: (unpair (pairCode x y)).1, (unpair (pairCode x y)).2) = _
    rw [ih]

/-- The pair code is injective. -/
theorem pairCode_injective {x y x' y' : List Bool} (h : pairCode x y = pairCode x' y') :
    x = x' ∧ y = y' := by
  have h' := congrArg unpair h
  rw [unpair_pairCode, unpair_pairCode] at h'
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- The length of a pair code. -/
theorem pairCode_length (x y : List Bool) :
    (pairCode x y).length = 2 * x.length + 1 + y.length := by
  induction x with
  | nil =>
    show y.length + 1 = 2 * 0 + 1 + y.length
    omega
  | cons b x ih =>
    rw [pairCode_cons, List.length_cons, List.length_cons, ih, List.length_cons]
    omega

/-- The components of the decoding are no longer than the string. -/
theorem unpair_length : ∀ w : List Bool,
    2 * (unpair w).1.length + (unpair w).2.length ≤ w.length
  | [] => Nat.le_refl _
  | false :: r => by
    show 2 * 0 + r.length ≤ r.length + 1
    omega
  | [true] => by decide
  | true :: b :: r => by
    have h := unpair_length r
    show 2 * ((unpair r).1.length + 1) + (unpair r).2.length ≤ r.length + 1 + 1
    omega

/-- A string is a pair code exactly when coding its decoding gives it back.
The strings that are not pair codes are those that end before a `false` in
flag position. -/
theorem pairCode_unpair_iff (w : List Bool) :
    pairCode (unpair w).1 (unpair w).2 = w ↔ ∃ x y, w = pairCode x y := by
  constructor
  · intro h
    exact ⟨_, _, h.symm⟩
  · rintro ⟨x, y, rfl⟩
    rw [unpair_pairCode]

/-- A string of flagged bits without terminator decodes like the pair code
with empty second component. -/
theorem unpair_flatMap (x : List Bool) :
    unpair (x.flatMap fun b => [true, b]) = (x, []) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    show (b :: (unpair (x.flatMap fun b => [true, b])).1,
      (unpair (x.flatMap fun b => [true, b])).2) = _
    rw [ih]

/-- A dangling flag `true` is dropped by the decoder. -/
theorem unpair_flatMap_true (x : List Bool) :
    unpair (x.flatMap (fun b => [true, b]) ++ [true]) = (x, []) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    show (b :: (unpair (x.flatMap (fun b => [true, b]) ++ [true])).1,
      (unpair (x.flatMap (fun b => [true, b]) ++ [true])).2) = _
    rw [ih]

/-- Every bitstring is a pair code, or a string of flagged bits without
terminator, or such a string followed by one dangling flag `true`. -/
theorem pairCode_or_open : ∀ w : List Bool,
    (∃ x y, w = pairCode x y) ∨ (∃ x : List Bool, w = x.flatMap fun b => [true, b]) ∨
      ∃ x : List Bool, w = x.flatMap (fun b => [true, b]) ++ [true]
  | [] => Or.inr (Or.inl ⟨[], rfl⟩)
  | false :: r => Or.inl ⟨[], r, rfl⟩
  | [true] => Or.inr (Or.inr ⟨[], rfl⟩)
  | true :: b :: r => by
    rcases pairCode_or_open r with ⟨x, y, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨b :: x, y, rfl⟩
    · exact Or.inr (Or.inl ⟨b :: x, rfl⟩)
    · exact Or.inr (Or.inr ⟨b :: x, rfl⟩)

/-- The length of a string of flagged bits. -/
theorem flatMap_flag_length (x : List Bool) :
    (x.flatMap fun b => [true, b]).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    show (x.flatMap fun b => [true, b]).length + 1 + 1 = 2 * (x.length + 1)
    omega

/-- A string of flagged bits without terminator is not a pair code. -/
theorem flatMap_ne_pairCode (x x' y' : List Bool) :
    (x.flatMap fun b => [true, b]) ≠ pairCode x' y' := by
  intro h
  have hl := congrArg List.length h
  have h' := congrArg unpair h
  rw [unpair_flatMap, unpair_pairCode] at h'
  have hx : x = x' := congrArg Prod.fst h'
  have hy : [] = y' := congrArg Prod.snd h'
  rw [pairCode_length, flatMap_flag_length, ← hx, ← hy, List.length_nil] at hl
  omega

/-- A string of flagged bits followed by a dangling flag is not a pair code. -/
theorem flatMap_true_ne_pairCode (x x' y' : List Bool) :
    x.flatMap (fun b => [true, b]) ++ [true] ≠ pairCode x' y' := by
  intro h
  have h' := congrArg unpair h
  rw [unpair_flatMap_true, unpair_pairCode] at h'
  have hx : x = x' := congrArg Prod.fst h'
  have hy : [] = y' := congrArg Prod.snd h'
  subst hx
  subst hy
  have h3 : x.flatMap (fun b => [true, b]) ++ [true] =
      x.flatMap (fun b => [true, b]) ++ [false] := h
  have h4 := List.append_cancel_left h3
  exact Bool.noConfusion (List.head_eq_of_cons_eq h4)

/-- The test "is a pair code": a `false` occurs in flag position. -/
def isCode : List Bool → Bool
  | [] => false
  | false :: _ => true
  | [true] => false
  | true :: _ :: r => isCode r

theorem isCode_pairCode (x y : List Bool) : isCode (pairCode x y) = true := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

theorem exists_of_isCode : ∀ w : List Bool, isCode w = true → ∃ x y, w = pairCode x y
  | [], h => Bool.noConfusion h
  | false :: r, _ => ⟨[], r, rfl⟩
  | [true], h => Bool.noConfusion h
  | true :: b :: r, h => by
    obtain ⟨x, y, rfl⟩ := exists_of_isCode r h
    exact ⟨b :: x, y, rfl⟩

/-- `isCode` recognises exactly the pair codes. -/
theorem isCode_iff (w : List Bool) : isCode w = true ↔ ∃ x y, w = pairCode x y :=
  ⟨exists_of_isCode w, fun ⟨x, y, h⟩ => h ▸ isCode_pairCode x y⟩

/-- The pair code is the pair encoding `LTS.encodeBitPair` of
`LeftToSolve.lean`. -/
theorem pairCode_eq_encodeBitPair (x y : List Bool) :
    pairCode x y = LTS.encodeBitPair (x, y) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    show true :: b :: pairCode x y = true :: b :: LTS.encodeBitPair (x, y)
    rw [ih]

/-! ## Part 2. The machine facts -/

/-- M1: the pair code is computable in polynomial time from the tagged pair
(the transducer `LTSAux.toBitδ` of `LeftToSolve.lean`). -/
theorem pairCode_computable :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBits
      (fun q : List Bool × List Bool => pairCode q.1 q.2)) :=
  LTSRone.ptReenc
    ⟨Universal.transducerComputable encodePair LTSAux.toBitδ LTSAux.toBitFin false⟩
    (fun q => (LTSAux.toBit_eq q).trans (pairCode_eq_encodeBitPair q.1 q.2).symm)

/-- The transducer `LTSAux.ofBitδ` of `LeftToSolve.lean`, with empty output
at the end of the input, computes the tagged form of `unpair w` on EVERY
bitstring `w`. -/
theorem ofBit_unpair : ∀ w : List Bool,
    Universal.trRun LTSAux.ofBitδ (fun _ => []) none w = encodePair (unpair w)
  | [] => rfl
  | false :: r => by
    show [] ++ Universal.trRun LTSAux.ofBitδ (fun _ => []) (some true) r = encodePair ([], r)
    rw [LTSAux.ofBit_cert]
    rfl
  | [true] => rfl
  | true :: b :: r => by
    show [] ++ ([Sum.inl b] ++ Universal.trRun LTSAux.ofBitδ (fun _ => []) none r) =
      encodePair (b :: (unpair r).1, (unpair r).2)
    rw [ofBit_unpair r]
    rfl

/-- M2: the total decoder is computable in polynomial time, from a bitstring
to the tagged pair. -/
theorem unpair_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodePair unpair) :=
  LTSRone.ptReenc
    ⟨Universal.transducerComputable encodeBits LTSAux.ofBitδ (fun _ => []) none⟩ ofBit_unpair

/-- The transducer that keeps the first component of a tagged pair. -/
def fstδ (s : Unit) : Bool ⊕ Bool → Unit × List Bool
  | .inl b => (s, [b])
  | .inr _ => (s, [])

theorem fst_run (q : List Bool × List Bool) :
    Universal.trRun fstδ (fun _ => []) () (encodePair q) = q.1 := by
  obtain ⟨x, y⟩ := q
  show Universal.trRun fstδ (fun _ => []) () (x.map Sum.inl ++ y.map Sum.inr) = x
  induction x with
  | nil =>
    induction y with
    | nil => rfl
    | cons b y ih => exact ih
  | cons b x ih => exact congrArg (List.cons b) ih

/-- The first projection of a tagged pair is computable in polynomial time. -/
theorem fst_computable :
    Nonempty (TM2ComputableInPolyTime encodePair encodeBits
      (fun q : List Bool × List Bool => q.1)) :=
  LTSRone.ptReenc ⟨Universal.transducerComputable encodePair fstδ (fun _ => []) ()⟩ fst_run

/-- The transducer that recognises pair codes. State `some false`: a flag is
expected; `some true`: the bit after a flag `true` is expected; `none`: the
terminating `false` has been read. Nothing is written before the end of the
input. -/
def pcδ : Option Bool → Bool → Option Bool × List Bool
  | some false, true => (some true, [])
  | some false, false => (none, [])
  | some true, _ => (some false, [])
  | none, _ => (none, [])

/-- End-of-input output of the recogniser: the verdict. -/
def pcFin : Option Bool → List Bool
  | none => [true]
  | some _ => [false]

theorem pc_copy (z : List Bool) : Universal.trRun pcδ pcFin none z = [true] := by
  induction z with
  | nil => rfl
  | cons b z ih => exact ih

/-- The recogniser writes the verdict `isCode w` on EVERY bitstring `w`. -/
theorem pc_run : ∀ w : List Bool,
    Universal.trRun pcδ pcFin (some false) w = [isCode w]
  | [] => rfl
  | false :: r => pc_copy r
  | [true] => rfl
  | true :: _ :: r => pc_run r

/-- `isCode` is computable in polynomial time. -/
theorem isCode_computable :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool isCode) :=
  LTSRone.ptReenc
    (LTSRone.ptComp ⟨Universal.transducerComputable encodeBits pcδ pcFin (some false)⟩
      ⟨anyComputableInPolyTime (id : List Bool → List Bool) id⟩)
    (fun w => by
      show encodeBool ((Universal.trRun pcδ pcFin (some false) w).any id) = _
      rw [pc_run]
      simp)

/-- The first component of the decoding. -/
def fstOf (w : List Bool) : List Bool := (unpair w).1

/-- Apply `r` to the first component of the decoding, keep the second, and
code the pair again. -/
def mapFst (r : List Bool → List Bool) (w : List Bool) : List Bool :=
  pairCode (r (unpair w).1) (unpair w).2

theorem fstOf_pairCode (x y : List Bool) : fstOf (pairCode x y) = x := by
  unfold fstOf
  rw [unpair_pairCode]

theorem mapFst_pairCode (r : List Bool → List Bool) (x y : List Bool) :
    mapFst r (pairCode x y) = pairCode (r x) y := by
  unfold mapFst
  rw [unpair_pairCode]

/-- The first component of the decoding is computable in polynomial time. -/
theorem fstOf_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits fstOf) :=
  LTSRone.ptComp unpair_computable fst_computable

/-- Applying a polynomial-time map to the first component of a pair code is
computable in polynomial time, on every bitstring (read through `unpair`). -/
theorem mapFst_computable {r : List Bool → List Bool}
    (hr : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits r)) :
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (mapFst r)) := by
  obtain ⟨R⟩ := hr
  exact LTSRone.ptComp unpair_computable
    (LTSRone.ptComp ⟨pairMapComputableInPolyTime R⟩ pairCode_computable)

/-! ## Part 3. Languages read through the decoder -/

/-- The preimage of a language under a map of bitstrings. -/
def preimage (f : List Bool → List Bool) (L : Language Bool) : Language Bool := {w | f w ∈ L}

theorem mem_preimage (f : List Bool → List Bool) (L : Language Bool) (w : List Bool) :
    w ∈ preimage f L ↔ f w ∈ L := Iff.rfl

theorem complement_preimage (f : List Bool → List Bool) (L : Language Bool) :
    complement (preimage f L) = preimage f (complement L) := rfl

/-- The preimage of a language under a polynomial-time map reduces to it. -/
theorem reducible_preimage {f : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits f)) (L : Language Bool) :
    PolyTimeReducible (preimage f L) L :=
  ⟨f, hf, fun _ => Iff.rfl⟩

theorem pairCode_mem_preimage_fstOf (D : Language Bool) (x y : List Bool) :
    pairCode x y ∈ preimage fstOf D ↔ x ∈ D := by
  rw [mem_preimage, fstOf_pairCode]

/-- "The first component of the decoding is in `D`" is in P when `D` is. -/
theorem inP_preimage_fstOf {D : Language Bool} (hD : InP D) : InP (preimage fstOf D) :=
  inP_of_reducible (reducible_preimage fstOf_computable D) hD

/-- The strings whose decoding `(x, y)` satisfies `|y| ≤ p(|x|)`. -/
def lenLang (p : Polynomial ℕ) : Language Bool :=
  {w | (unpair w).2.length ≤ p.eval (unpair w).1.length}

theorem pairCode_mem_lenLang (p : Polynomial ℕ) (x y : List Bool) :
    pairCode x y ∈ lenLang p ↔ y.length ≤ p.eval x.length := by
  show (unpair (pairCode x y)).2.length ≤ p.eval (unpair (pairCode x y)).1.length ↔ _
  rw [unpair_pairCode]

/-- The length test is in P (`lenLe_computable` of `Closure.lean` after the
decoder). -/
theorem inP_lenLang (p : Polynomial ℕ) : InP (lenLang p) :=
  ⟨fun w => decide ((unpair w).2.length ≤ p.eval (unpair w).1.length),
    fun w => (decide_eq_true_iff (p := (unpair w).2.length ≤ p.eval (unpair w).1.length)).symm,
    LTSRone.ptComp unpair_computable (lenLe_computable p)⟩

/-- The language of all pair codes. -/
def codes : Language Bool := {w | ∃ x y, w = pairCode x y}

theorem pairCode_mem_codes (x y : List Bool) : pairCode x y ∈ codes := ⟨x, y, rfl⟩

/-- The pair codes form a language of P. -/
theorem inP_codes : InP codes :=
  ⟨isCode, fun w => (isCode_iff w).symm, isCode_computable⟩

/-- The strings whose decoding is accepted by a verifier. -/
def verLang (V : List Bool × List Bool → Bool) : Language Bool := {w | V (unpair w) = true}

theorem pairCode_mem_verLang (V : List Bool × List Bool → Bool) (x y : List Bool) :
    pairCode x y ∈ verLang V ↔ V (x, y) = true := by
  show V (unpair (pairCode x y)) = true ↔ _
  rw [unpair_pairCode]

/-- A polynomial-time verifier, read through the decoder, decides a language
of P. -/
theorem inP_verLang {V : List Bool × List Bool → Bool}
    (hV : Nonempty (TM2ComputableInPolyTime encodePair encodeBool V)) : InP (verLang V) :=
  ⟨V ∘ unpair, fun _ => Iff.rfl, LTSRone.ptComp unpair_computable hV⟩

/-- The language obtained from `B` by a bounded existential quantifier. -/
def exLang (B : Language Bool) (p : Polynomial ℕ) : Language Bool :=
  {x | ∃ y : List Bool, y.length ≤ p.eval x.length ∧ pairCode x y ∈ B}

theorem mem_exLang (B : Language Bool) (p : Polynomial ℕ) (x : List Bool) :
    x ∈ exLang B p ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ pairCode x y ∈ B :=
  Iff.rfl

/-! ## Part 4. The two operators on classes -/

/-- `ExP C`: the languages obtained from a language `B` of the class `C` by
one existential quantifier over a witness `y` of length at most `p(|x|)`,
where instance and witness are handed to `B` as the pair code. -/
def ExP (C : Language Bool → Prop) (L : Language Bool) : Prop :=
  ∃ (B : Language Bool) (p : Polynomial ℕ), C B ∧
    ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ pairCode x y ∈ B

/-- `Co C`: the languages whose complement is in `C`. -/
def Co (C : Language Bool → Prop) (L : Language Bool) : Prop := C (complement L)

/-- `ExP` is monotone in the class. -/
theorem exP_mono {C D : Language Bool → Prop} (h : ∀ B, C B → D B) {L : Language Bool} :
    ExP C L → ExP D L := by
  rintro ⟨B, p, hB, hL⟩
  exact ⟨B, p, h B hB, hL⟩

/-- `ExP` respects equality of classes. -/
theorem exP_congr {C D : Language Bool → Prop} (h : ∀ B, C B ↔ D B) (L : Language Bool) :
    ExP C L ↔ ExP D L :=
  ⟨exP_mono fun B => (h B).mp, exP_mono fun B => (h B).mpr⟩

/-- The languages `exLang B p` with `B` in `C` are in `ExP C`. -/
theorem exP_exLang {C : Language Bool → Prop} {B : Language Bool} (hB : C B)
    (p : Polynomial ℕ) : ExP C (exLang B p) :=
  ⟨B, p, hB, fun _ => Iff.rfl⟩

/-- `ExP C` consists exactly of the languages `exLang B p` with `B` in `C`. -/
theorem exP_iff (C : Language Bool → Prop) (L : Language Bool) :
    ExP C L ↔ ∃ (B : Language Bool) (p : Polynomial ℕ), C B ∧ L = exLang B p := by
  constructor
  · rintro ⟨B, p, hB, hL⟩
    exact ⟨B, p, hB, Set.ext hL⟩
  · rintro ⟨B, p, hB, rfl⟩
    exact exP_exLang hB p

/-- The key lemma: a polynomially bounded existential quantifier over a
language of P gives a language of NP. The verifier computes the pair code
(M1) and runs the decider. -/
theorem exP_inP_imp_inNP {L : Language Bool} : ExP InP L → InNP L := by
  rintro ⟨B, p, ⟨d, hd, hD⟩, hL⟩
  refine ⟨d ∘ (fun q : List Bool × List Bool => pairCode q.1 q.2), p,
    LTSRone.ptComp pairCode_computable hD, fun x => ?_⟩
  rw [hL x]
  exact exists_congr fun y => and_congr_right fun _ => hd (pairCode x y)

/-- Conversely every language of NP is of that form: the language of P is
`verLang verify`, decided by decoding (M2) and running the verifier. -/
theorem inNP_imp_exP_inP {L : Language Bool} : InNP L → ExP InP L := by
  rintro ⟨V, p, hV, hL⟩
  refine ⟨verLang V, p, inP_verLang hV, fun x => ?_⟩
  rw [hL x]
  exact exists_congr fun y => and_congr_right fun _ => (pairCode_mem_verLang V x y).symm

/-- NP is exactly `ExP` of P. -/
theorem exP_inP_iff_inNP (L : Language Bool) : ExP InP L ↔ InNP L :=
  ⟨exP_inP_imp_inNP, inNP_imp_exP_inP⟩

end PH

open PH

/-! ## Part 5. The hierarchy -/

/-- The levels `Σ_k` of the polynomial hierarchy: `Σ_0` is P, and `Σ_(k+1)`
consists of the languages obtained by one polynomially bounded existential
quantifier from a language whose complement is in `Σ_k`. -/
def SigmaP : ℕ → Language Bool → Prop
  | 0 => InP
  | k + 1 => PH.ExP (PH.Co (SigmaP k))

/-- The levels `Π_k`: the complement is in `Σ_k`. -/
def PiP (k : ℕ) (L : Language Bool) : Prop := SigmaP k (complement L)

/-- The polynomial hierarchy: the union of the levels `Σ_k`. -/
def InPH (L : Language Bool) : Prop := ∃ k, SigmaP k L

/-- `Σ_0` is P. -/
theorem sigmaP_zero (L : Language Bool) : SigmaP 0 L ↔ InP L := Iff.rfl

/-- The recursion equation of the levels. -/
theorem sigmaP_succ (k : ℕ) (L : Language Bool) :
    SigmaP (k + 1) L ↔ PH.ExP (PH.Co (SigmaP k)) L := Iff.rfl

/-- `Σ_(k+1)` spelled out: a bounded existential quantifier over a language of
`Π_k`. -/
theorem sigmaP_succ_iff (k : ℕ) (L : Language Bool) :
    SigmaP (k + 1) L ↔ ∃ (B : Language Bool) (p : Polynomial ℕ), PiP k B ∧
      ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ pairCode x y ∈ B :=
  Iff.rfl

/-- `Π_k` of a complement is `Σ_k`. -/
theorem piP_complement_iff (k : ℕ) (L : Language Bool) : PiP k (complement L) ↔ SigmaP k L := by
  unfold PiP
  rw [complement_complement]

/-- `Π_0` is P. -/
theorem piP_zero (L : Language Bool) : PiP 0 L ↔ InP L := inP_complement_iff L

/-- `Π_(k+1)` spelled out: a bounded universal quantifier over a language of
`Σ_k`. -/
theorem piP_succ_iff (k : ℕ) (L : Language Bool) :
    PiP (k + 1) L ↔ ∃ (B : Language Bool) (p : Polynomial ℕ), SigmaP k B ∧
      ∀ x, x ∈ L ↔ ∀ y : List Bool, y.length ≤ p.eval x.length → pairCode x y ∈ B := by
  constructor
  · rintro ⟨B, p, hB, hL⟩
    refine ⟨complement B, p, hB, fun x => ?_⟩
    have h := hL x
    constructor
    · intro hx y hy hxy
      exact (h.mpr ⟨y, hy, hxy⟩) hx
    · intro hx
      by_contra hxL
      obtain ⟨y, hy, hxy⟩ := h.mp hxL
      exact hx y hy hxy
  · rintro ⟨B, p, hB, hL⟩
    refine ⟨complement B, p, (piP_complement_iff k B).mpr hB, fun x => ?_⟩
    have h := hL x
    constructor
    · intro hx
      by_contra hcon
      apply hx
      refine h.mpr fun y hy => ?_
      by_contra hxy
      exact hcon ⟨y, hy, hxy⟩
    · rintro ⟨y, hy, hxy⟩ hx
      exact hxy (h.mp hx y hy)

/-- `Σ_1` is NP. -/
theorem sigmaP_one_iff (L : Language Bool) : SigmaP 1 L ↔ InNP L :=
  (exP_congr inP_complement_iff L).trans (exP_inP_iff_inNP L)

/-- `Π_1` is coNP. -/
theorem piP_one_iff (L : Language Bool) : PiP 1 L ↔ InCoNP L := sigmaP_one_iff (complement L)

/-- `Σ_2`: a bounded existential quantifier over a language of coNP. -/
theorem sigmaP_two_iff (L : Language Bool) :
    SigmaP 2 L ↔ ∃ (B : Language Bool) (p : Polynomial ℕ), InCoNP B ∧
      ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ pairCode x y ∈ B :=
  exP_congr (fun B => sigmaP_one_iff (complement B)) L

/-- `Π_2`: a bounded universal quantifier over a language of NP. -/
theorem piP_two_iff (L : Language Bool) :
    PiP 2 L ↔ ∃ (B : Language Bool) (p : Polynomial ℕ), InNP B ∧
      ∀ x, x ∈ L ↔ ∀ y : List Bool, y.length ≤ p.eval x.length → pairCode x y ∈ B := by
  rw [piP_succ_iff]
  constructor
  · rintro ⟨B, p, hB, hL⟩
    exact ⟨B, p, (sigmaP_one_iff B).mp hB, hL⟩
  · rintro ⟨B, p, hB, hL⟩
    exact ⟨B, p, (sigmaP_one_iff B).mpr hB, hL⟩

/-! ## Part 6. The collapse under P = NP -/

/-- If P = NP then every level `Σ_k` is contained in P. -/
theorem sigmaP_subset_inP_of_pEqNP (h : PEqNP) :
    ∀ (k : ℕ) (L : Language Bool), SigmaP k L → InP L := by
  intro k
  induction k with
  | zero => exact fun L hL => hL
  | succ k ih =>
    intro L hL
    exact h L (exP_inP_imp_inNP
      (exP_mono (fun B hB => (inP_complement_iff B).mp (ih (complement B) hB)) hL))

/-- If P = NP then every level `Π_k` is contained in P. -/
theorem piP_subset_inP_of_pEqNP (h : PEqNP) :
    ∀ (k : ℕ) (L : Language Bool), PiP k L → InP L :=
  fun k L hL => (inP_complement_iff L).mp (sigmaP_subset_inP_of_pEqNP h k (complement L) hL)

/-- If P = NP then the polynomial hierarchy is contained in P. -/
theorem inPH_subset_inP_of_pEqNP (h : PEqNP) : ∀ L : Language Bool, InPH L → InP L :=
  fun L ⟨k, hL⟩ => sigmaP_subset_inP_of_pEqNP h k L hL

/-- P is contained in the hierarchy. -/
theorem inPH_of_inP {L : Language Bool} (h : InP L) : InPH L := ⟨0, h⟩

/-- NP is contained in the hierarchy. -/
theorem inPH_of_inNP {L : Language Bool} (h : InNP L) : InPH L := ⟨1, (sigmaP_one_iff L).mpr h⟩

/-- "P = NP if and only if PH = P": `PEqNP` holds exactly when the hierarchy
is contained in P. -/
theorem pEqNP_iff_inPH_subset_inP : PEqNP ↔ ∀ L : Language Bool, InPH L → InP L :=
  ⟨inPH_subset_inP_of_pEqNP, fun h L hL => h L (inPH_of_inNP hL)⟩

/-- Contrapositive: a language in some level of the hierarchy and outside P
witnesses P ≠ NP. -/
theorem pNeNP_of_sigmaP_not_inP :
    (∃ (k : ℕ) (L : Language Bool), SigmaP k L ∧ ¬ InP L) → PNeNP := by
  rintro ⟨k, L, hL, hP⟩
  exact pNeNP_iff_not_pEqNP.mpr fun h => hP (sigmaP_subset_inP_of_pEqNP h k L hL)

/-- The same for the levels `Π_k`. -/
theorem pNeNP_of_piP_not_inP :
    (∃ (k : ℕ) (L : Language Bool), PiP k L ∧ ¬ InP L) → PNeNP := by
  rintro ⟨k, L, hL, hP⟩
  exact pNeNP_iff_not_pEqNP.mpr fun h => hP (piP_subset_inP_of_pEqNP h k L hL)

/-- The same for the whole hierarchy. -/
theorem pNeNP_of_inPH_not_inP : (∃ L : Language Bool, InPH L ∧ ¬ InP L) → PNeNP := by
  rintro ⟨L, ⟨k, hL⟩, hP⟩
  exact pNeNP_of_sigmaP_not_inP ⟨k, L, hL, hP⟩

/-- For an NP-complete `B`: the hierarchy is contained in P exactly when `B`
is in P. -/
theorem inPH_subset_inP_iff_of_npComplete {B : Language Bool} (hB : NPComplete B) :
    (∀ L : Language Bool, InPH L → InP L) ↔ InP B :=
  pEqNP_iff_inPH_subset_inP.symm.trans (pEqNP_iff_npComplete_inP hB)

/-- The hierarchy is contained in P exactly when CNF satisfiability is in P. -/
theorem inPH_subset_inP_iff_inP_cnfSat :
    (∀ L : Language Bool, InPH L → InP L) ↔ InP CnfSat :=
  inPH_subset_inP_iff_of_npComplete cnfSat_npComplete

/-- If every language of `Σ_(k+1)` is already in `Σ_k`, then every higher
level is contained in `Σ_k`. (For `k = 0` the hypothesis is `PEqNP`, by
`sigmaP_one_iff`.) -/
theorem sigmaP_collapse {k : ℕ} (h : ∀ L : Language Bool, SigmaP (k + 1) L → SigmaP k L) :
    ∀ (m : ℕ) (L : Language Bool), SigmaP (k + m) L → SigmaP k L := by
  intro m
  induction m with
  | zero => exact fun L hL => hL
  | succ m ih =>
    intro L hL
    exact h L (exP_mono (fun B hB => ih (complement B) hB) hL)

/-! ## Part 7. Closure properties; the levels are nested -/

/-- Each level `Σ_k` is closed under intersection and union with a language
of P. -/
theorem sigmaP_inf_sup_inP (k : ℕ) : ∀ L D : Language Bool, SigmaP k L → InP D →
    SigmaP k (L ⊓ D) ∧ SigmaP k (L ⊔ D) := by
  induction k with
  | zero => exact fun L D hL hD => ⟨inP_inf hL hD, inP_sup hL hD⟩
  | succ k ih =>
    rintro L D ⟨B, p, hB, hL⟩ hD
    have hc : InP (complement (preimage fstOf D)) :=
      inP_complement _ (inP_preimage_fstOf hD)
    have key := pairCode_mem_preimage_fstOf D
    constructor
    · refine ⟨B ⊓ preimage fstOf D, p, ?_, fun x => ?_⟩
      · show SigmaP k (complement (B ⊓ preimage fstOf D))
        rw [complement_inf]
        exact (ih _ _ hB hc).2
      · rw [mem_inf_iff, hL x]
        constructor
        · rintro ⟨⟨y, hy, hxy⟩, hxD⟩
          exact ⟨y, hy, (mem_inf_iff _ _ _).mpr ⟨hxy, (key x y).mpr hxD⟩⟩
        · rintro ⟨y, hy, hmem⟩
          have h' := (mem_inf_iff _ _ _).mp hmem
          exact ⟨⟨y, hy, h'.1⟩, (key x y).mp h'.2⟩
    · refine ⟨B ⊔ preimage fstOf D, p, ?_, fun x => ?_⟩
      · show SigmaP k (complement (B ⊔ preimage fstOf D))
        rw [complement_sup]
        exact (ih _ _ hB hc).1
      · rw [mem_sup_iff, hL x]
        constructor
        · rintro (⟨y, hy, hxy⟩ | hxD)
          · exact ⟨y, hy, (mem_sup_iff _ _ _).mpr (Or.inl hxy)⟩
          · exact ⟨[], Nat.zero_le _, (mem_sup_iff _ _ _).mpr (Or.inr ((key x []).mpr hxD))⟩
        · rintro ⟨y, hy, hmem⟩
          rcases (mem_sup_iff _ _ _).mp hmem with hxy | hxD
          · exact Or.inl ⟨y, hy, hxy⟩
          · exact Or.inr ((key x y).mp hxD)

/-- `Σ_k` is closed under intersection with a language of P. -/
theorem sigmaP_inf_inP {k : ℕ} {L D : Language Bool} (hL : SigmaP k L) (hD : InP D) :
    SigmaP k (L ⊓ D) := (sigmaP_inf_sup_inP k L D hL hD).1

/-- `Σ_k` is closed under union with a language of P. -/
theorem sigmaP_sup_inP {k : ℕ} {L D : Language Bool} (hL : SigmaP k L) (hD : InP D) :
    SigmaP k (L ⊔ D) := (sigmaP_inf_sup_inP k L D hL hD).2

/-- `Π_k` is closed under intersection with a language of P. -/
theorem piP_inf_inP {k : ℕ} {L D : Language Bool} (hL : PiP k L) (hD : InP D) :
    PiP k (L ⊓ D) := by
  show SigmaP k (complement (L ⊓ D))
  rw [complement_inf]
  exact sigmaP_sup_inP hL (inP_complement D hD)

/-- `Π_k` is closed under union with a language of P. -/
theorem piP_sup_inP {k : ℕ} {L D : Language Bool} (hL : PiP k L) (hD : InP D) :
    PiP k (L ⊔ D) := by
  show SigmaP k (complement (L ⊔ D))
  rw [complement_sup]
  exact sigmaP_inf_inP hL (inP_complement D hD)

/-- Every language of `Σ_(k+1)` has a defining language of `Π_k` that contains
only pair codes, none of them with a second component longer than the witness
bound. (The definition bounds the witness only in the quantifier, and puts no
condition on the strings of the defining language that are not pair codes.) -/
theorem sigmaP_succ_strict {k : ℕ} {L : Language Bool} (h : SigmaP (k + 1) L) :
    ∃ (B : Language Bool) (p : Polynomial ℕ), PiP k B ∧
      (∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ pairCode x y ∈ B) ∧
      (∀ x y : List Bool, pairCode x y ∈ B → y.length ≤ p.eval x.length) ∧
      ∀ w : List Bool, w ∈ B → ∃ x y, w = pairCode x y := by
  obtain ⟨B, p, hB, hL⟩ := h
  have key : ∀ x y : List Bool,
      pairCode x y ∈ B ⊓ lenLang p ⊓ codes ↔
        pairCode x y ∈ B ∧ y.length ≤ p.eval x.length := by
    intro x y
    rw [mem_inf_iff, mem_inf_iff, pairCode_mem_lenLang]
    exact and_iff_left (pairCode_mem_codes x y)
  refine ⟨B ⊓ lenLang p ⊓ codes, p,
    piP_inf_inP (piP_inf_inP hB (inP_lenLang p)) inP_codes, fun x => ?_,
    fun x y hxy => ((key x y).mp hxy).2, fun w hw => ((mem_inf_iff _ _ _).mp hw).2⟩
  rw [hL x]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, hy, (key x y).mpr ⟨hxy, hy⟩⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, hy, ((key x y).mp hxy).1⟩

/-- Every level `Σ_k` is closed downwards under polynomial-time many-one
reductions. -/
theorem sigmaP_of_reducible (k : ℕ) :
    ∀ {A B : Language Bool}, PolyTimeReducible A B → SigmaP k B → SigmaP k A := by
  induction k with
  | zero => exact fun h hB => inP_of_reducible h hB
  | succ k ih =>
    rintro A B ⟨r, ⟨R⟩, hr⟩ hB
    obtain ⟨B', p, hB', hB, hstrict, -⟩ := sigmaP_succ_strict hB
    have hlen : ∀ x : List Bool, p.eval (r x).length ≤
        (p.comp (Polynomial.X + Polynomial.C (Composition.pushBound R.tm) * R.time)).eval
          x.length := by
      intro x
      rw [Polynomial.eval_comp]
      refine PSubsetNP.eval_mono p ?_
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C] using reduction_length R x
    have key : ∀ x y : List Bool,
        pairCode x y ∈ preimage (mapFst r) B' ↔ pairCode (r x) y ∈ B' := by
      intro x y
      rw [mem_preimage, mapFst_pairCode]
    refine ⟨preimage (mapFst r) B',
      p.comp (Polynomial.X + Polynomial.C (Composition.pushBound R.tm) * R.time), ?_,
      fun x => ?_⟩
    · show SigmaP k (complement (preimage (mapFst r) B'))
      rw [complement_preimage]
      exact ih (reducible_preimage (mapFst_computable ⟨R⟩) (complement B')) hB'
    · rw [hr x, hB (r x)]
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy.trans (hlen x), (key x y).mpr hxy⟩
      · rintro ⟨y, -, hxy⟩
        exact ⟨y, hstrict _ _ ((key x y).mp hxy), (key x y).mp hxy⟩

/-- Every level `Π_k` is closed downwards under polynomial-time many-one
reductions. -/
theorem piP_of_reducible (k : ℕ) {A B : Language Bool} (h : PolyTimeReducible A B)
    (hB : PiP k B) : PiP k A :=
  sigmaP_of_reducible k (polyTimeReducible_complement h) hB

/-- `Π_k ⊆ Σ_(k+1)`: a dummy quantifier. -/
theorem sigmaP_succ_of_piP {k : ℕ} {L : Language Bool} (h : PiP k L) : SigmaP (k + 1) L := by
  refine ⟨preimage fstOf L, 0, ?_, fun x => ?_⟩
  · show SigmaP k (complement (preimage fstOf L))
    rw [complement_preimage]
    exact sigmaP_of_reducible k (reducible_preimage fstOf_computable (complement L)) h
  · constructor
    · intro hx
      exact ⟨[], Nat.zero_le _, (pairCode_mem_preimage_fstOf L x []).mpr hx⟩
    · rintro ⟨y, -, hy⟩
      exact (pairCode_mem_preimage_fstOf L x y).mp hy

/-- `Σ_k ⊆ Σ_(k+1)`. -/
theorem sigmaP_succ_of_sigmaP (k : ℕ) :
    ∀ {L : Language Bool}, SigmaP k L → SigmaP (k + 1) L := by
  induction k with
  | zero =>
    intro L hL
    exact sigmaP_succ_of_piP ((piP_zero L).mpr hL)
  | succ k ih =>
    intro L hL
    exact exP_mono (fun B hB => ih hB) hL

/-- `Σ_k ⊆ Π_(k+1)`. -/
theorem piP_succ_of_sigmaP {k : ℕ} {L : Language Bool} (h : SigmaP k L) : PiP (k + 1) L :=
  sigmaP_succ_of_piP ((piP_complement_iff k L).mpr h)

/-- `Π_k ⊆ Π_(k+1)`. -/
theorem piP_succ_of_piP {k : ℕ} {L : Language Bool} (h : PiP k L) : PiP (k + 1) L :=
  sigmaP_succ_of_sigmaP k h

/-- The four inclusions in one statement: `Σ_k ∪ Π_k ⊆ Σ_(k+1) ∩ Π_(k+1)`. -/
theorem sigmaP_piP_subset_succ {k : ℕ} {L : Language Bool} (h : SigmaP k L ∨ PiP k L) :
    SigmaP (k + 1) L ∧ PiP (k + 1) L := by
  rcases h with h | h
  · exact ⟨sigmaP_succ_of_sigmaP k h, piP_succ_of_sigmaP h⟩
  · exact ⟨sigmaP_succ_of_piP h, piP_succ_of_piP h⟩

/-- The levels `Σ_k` increase with `k`. -/
theorem sigmaP_mono {k m : ℕ} (hkm : k ≤ m) {L : Language Bool} (h : SigmaP k L) :
    SigmaP m L := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact sigmaP_succ_of_sigmaP m ih

/-- The levels `Π_k` increase with `k`. -/
theorem piP_mono {k m : ℕ} (hkm : k ≤ m) {L : Language Bool} (h : PiP k L) : PiP m L :=
  sigmaP_mono hkm h

/-- `Π_k ⊆ Σ_m` for `k < m`. -/
theorem sigmaP_of_piP_of_lt {k m : ℕ} (hkm : k < m) {L : Language Bool} (h : PiP k L) :
    SigmaP m L :=
  sigmaP_mono hkm (sigmaP_succ_of_piP h)

/-- `Σ_k ⊆ Π_m` for `k < m`. -/
theorem piP_of_sigmaP_of_lt {k m : ℕ} (hkm : k < m) {L : Language Bool} (h : SigmaP k L) :
    PiP m L :=
  piP_mono hkm (piP_succ_of_sigmaP h)

/-- P is contained in every level `Σ_k`. -/
theorem sigmaP_of_inP (k : ℕ) {L : Language Bool} (h : InP L) : SigmaP k L :=
  sigmaP_mono (Nat.zero_le k) h

/-- P is contained in every level `Π_k`. -/
theorem piP_of_inP (k : ℕ) {L : Language Bool} (h : InP L) : PiP k L :=
  piP_mono (Nat.zero_le k) ((piP_zero L).mpr h)

/-- coNP is contained in the hierarchy (in `Σ_2`). -/
theorem inPH_of_inCoNP {L : Language Bool} (h : InCoNP L) : InPH L :=
  ⟨2, sigmaP_succ_of_piP ((piP_one_iff L).mpr h)⟩

/-- The hierarchy is also the union of the levels `Π_k`. -/
theorem inPH_iff_exists_piP (L : Language Bool) : InPH L ↔ ∃ k, PiP k L :=
  ⟨fun ⟨k, h⟩ => ⟨k + 1, piP_succ_of_sigmaP h⟩, fun ⟨k, h⟩ => ⟨k + 1, sigmaP_succ_of_piP h⟩⟩

/-- The hierarchy is closed under complement. -/
theorem inPH_complement {L : Language Bool} (h : InPH L) : InPH (complement L) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, piP_succ_of_sigmaP hk⟩

/-- A language is in the hierarchy exactly when its complement is. -/
theorem inPH_complement_iff (L : Language Bool) : InPH (complement L) ↔ InPH L := by
  refine ⟨fun h => ?_, inPH_complement⟩
  have h' := inPH_complement h
  rwa [complement_complement] at h'

/-- The hierarchy is closed downwards under polynomial-time many-one
reductions. -/
theorem inPH_of_reducible {A B : Language Bool} (h : PolyTimeReducible A B) :
    InPH B → InPH A :=
  fun ⟨k, hB⟩ => ⟨k, sigmaP_of_reducible k h hB⟩

/-- If P = NP then every level `Σ_k` equals P. -/
theorem sigmaP_iff_inP_of_pEqNP (h : PEqNP) (k : ℕ) (L : Language Bool) :
    SigmaP k L ↔ InP L :=
  ⟨sigmaP_subset_inP_of_pEqNP h k L, sigmaP_of_inP k⟩

/-- If P = NP then every level `Π_k` equals P. -/
theorem piP_iff_inP_of_pEqNP (h : PEqNP) (k : ℕ) (L : Language Bool) : PiP k L ↔ InP L :=
  ⟨piP_subset_inP_of_pEqNP h k L, piP_of_inP k⟩

/-- If P = NP then the hierarchy equals P. -/
theorem inPH_iff_inP_of_pEqNP (h : PEqNP) (L : Language Bool) : InPH L ↔ InP L :=
  ⟨inPH_subset_inP_of_pEqNP h L, inPH_of_inP⟩

/-- "P = NP if and only if PH = P", as an equality of classes. -/
theorem pEqNP_iff_inPH_iff_inP : PEqNP ↔ ∀ L : Language Bool, InPH L ↔ InP L :=
  ⟨inPH_iff_inP_of_pEqNP, fun h => pEqNP_iff_inPH_subset_inP.mpr fun L => (h L).mp⟩

/-- If `Σ_(k+1) ⊆ Σ_k` then the whole hierarchy equals `Σ_k`. -/
theorem inPH_iff_sigmaP_of_collapse {k : ℕ}
    (h : ∀ L : Language Bool, SigmaP (k + 1) L → SigmaP k L) (L : Language Bool) :
    InPH L ↔ SigmaP k L := by
  constructor
  · rintro ⟨j, hj⟩
    exact sigmaP_collapse h j L (sigmaP_mono (Nat.le_add_left j k) hj)
  · exact fun hL => ⟨k, hL⟩

/-- If `Σ_(k+1) ⊆ Σ_k` then `Σ_k = Π_k`. -/
theorem sigmaP_iff_piP_of_collapse {k : ℕ}
    (h : ∀ L : Language Bool, SigmaP (k + 1) L → SigmaP k L) (L : Language Bool) :
    SigmaP k L ↔ PiP k L :=
  ⟨fun hL => h _ (piP_succ_of_sigmaP hL), fun hL => h L (sigmaP_succ_of_piP hL)⟩

/-! ## Part 8. `Σ_2` and `Π_2` with two explicit quantifiers -/

/-- `Σ_2` in the form "there is `y` such that for all `z`": a language is
in `Σ_2` exactly when membership of `x` is of the form
`∃ y, |y| ≤ p(|x|) ∧ ∀ z, |z| ≤ q(|x|) → ⟨⟨x, y⟩, z⟩ ∈ R` for a language `R` of
P and polynomials `p`, `q`, where `⟨·, ·⟩` is the pair code. -/
theorem sigmaP_two_iff_exists_forall (L : Language Bool) :
    SigmaP 2 L ↔ ∃ (R : Language Bool) (p q : Polynomial ℕ), InP R ∧
      ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧
        ∀ z : List Bool, z.length ≤ q.eval x.length → pairCode (pairCode x y) z ∈ R := by
  rw [sigmaP_two_iff]
  constructor
  · rintro ⟨B, p, hB, hL⟩
    obtain ⟨V, q₀, hV, hB', hstrict⟩ := inNP_strict hB
    have key : ∀ w z : List Bool,
        pairCode w z ∈ complement (verLang V) ↔ ¬ V (w, z) = true :=
      fun w z => not_congr (pairCode_mem_verLang V w z)
    refine ⟨complement (verLang V), p,
      q₀.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p),
      inP_complement _ (inP_verLang hV), fun x => ?_⟩
    rw [hL x]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    have hq : q₀.eval (pairCode x y).length ≤
        (q₀.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p)).eval x.length := by
      rw [Polynomial.eval_comp]
      refine PSubsetNP.eval_mono q₀ ?_
      rw [pairCode_length]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      omega
    constructor
    · intro hw z _
      refine (key _ _).mpr fun hv => ?_
      exact ((hB' (pairCode x y)).mpr ⟨z, hstrict _ _ hv, hv⟩) hw
    · intro hall
      by_contra hw
      obtain ⟨z, hz, hv⟩ := (hB' (pairCode x y)).mp hw
      exact (key (pairCode x y) z).mp (hall z (hz.trans hq)) hv
  · rintro ⟨R, p, q, hR, hL⟩
    have hR' : InP (complement R ⊓ preimage (mapFst fstOf) (lenLang q)) :=
      inP_inf (inP_complement R hR)
        (inP_of_reducible (reducible_preimage (mapFst_computable fstOf_computable) _)
          (inP_lenLang q))
    have key2 : ∀ w z : List Bool,
        pairCode w z ∈ complement R ⊓ preimage (mapFst fstOf) (lenLang q) ↔
          pairCode w z ∉ R ∧ z.length ≤ q.eval (fstOf w).length := by
      intro w z
      rw [mem_inf_iff, mem_preimage, mapFst_pairCode, pairCode_mem_lenLang]
      exact Iff.rfl
    have key : ∀ x y : List Bool,
        pairCode x y ∈
            complement (exLang (complement R ⊓ preimage (mapFst fstOf) (lenLang q)) q) ↔
          ∀ z : List Bool, z.length ≤ q.eval x.length → pairCode (pairCode x y) z ∈ R := by
      intro x y
      rw [mem_complement_iff, mem_exLang]
      constructor
      · intro h z hz
        by_contra hzR
        refine h ⟨z, hz.trans (PSubsetNP.eval_mono q ?_), (key2 _ _).mpr ⟨hzR, ?_⟩⟩
        · rw [pairCode_length]
          omega
        · rw [fstOf_pairCode]
          exact hz
      · rintro h ⟨z, -, hz⟩
        obtain ⟨hzR, hzlen⟩ := (key2 _ _).mp hz
        rw [fstOf_pairCode] at hzlen
        exact hzR (h z hzlen)
    refine ⟨complement (exLang (complement R ⊓ preimage (mapFst fstOf) (lenLang q)) q), p,
      ?_, fun x => ?_⟩
    · show InNP (complement (complement
        (exLang (complement R ⊓ preimage (mapFst fstOf) (lenLang q)) q)))
      rw [complement_complement]
      exact exP_inP_imp_inNP (exP_exLang hR' q)
    · rw [hL x]
      exact exists_congr fun y => and_congr_right fun _ => (key x y).symm

/-- `Π_2` in the form "for all `y` there is `z`". -/
theorem piP_two_iff_forall_exists (L : Language Bool) :
    PiP 2 L ↔ ∃ (R : Language Bool) (p q : Polynomial ℕ), InP R ∧
      ∀ x, x ∈ L ↔ ∀ y : List Bool, y.length ≤ p.eval x.length →
        ∃ z : List Bool, z.length ≤ q.eval x.length ∧ pairCode (pairCode x y) z ∈ R := by
  show SigmaP 2 (complement L) ↔ _
  rw [sigmaP_two_iff_exists_forall]
  constructor
  · rintro ⟨R, p, q, hR, hL⟩
    refine ⟨complement R, p, q, inP_complement R hR, fun x => ?_⟩
    have h := hL x
    constructor
    · intro hx y hy
      by_contra hcon
      push Not at hcon
      refine (h.mpr ⟨y, hy, fun z hz => ?_⟩) hx
      by_contra hzR
      exact hcon z hz hzR
    · intro hall
      by_contra hx
      obtain ⟨y, hy, hz⟩ := h.mp hx
      obtain ⟨z, hz', hzR⟩ := hall y hy
      exact hzR (hz z hz')
  · rintro ⟨R, p, q, hR, hL⟩
    refine ⟨complement R, p, q, inP_complement R hR, fun x => ?_⟩
    have h := hL x
    constructor
    · intro hx
      by_contra hcon
      push Not at hcon
      apply hx
      refine h.mpr fun y hy => ?_
      obtain ⟨z, hz, hzR⟩ := hcon y hy
      exact ⟨z, hz, not_not.mp hzR⟩
    · rintro ⟨y, hy, hall⟩ hx
      obtain ⟨z, hz, hzR⟩ := h.mp hx y hy
      exact hall z hz hzR

/-! ## Part 9. Every level by alternating bounded quantifiers -/

namespace PH

/-- `Alt R N k e w`: `k` alternating quantifiers over bitstrings of length at
most `N`, the first one existential when `e = true` and universal when
`e = false`, in front of membership in `R`. The quantified strings are
attached to `w` one after the other by the pair code. -/
def Alt (R : Language Bool) (N : ℕ) : ℕ → Bool → List Bool → Prop
  | 0, _, w => w ∈ R
  | k + 1, true, w => ∃ y : List Bool, y.length ≤ N ∧ Alt R N k false (pairCode w y)
  | k + 1, false, w => ∀ y : List Bool, y.length ≤ N → Alt R N k true (pairCode w y)

theorem alt_zero (R : Language Bool) (N : ℕ) (e : Bool) (w : List Bool) :
    Alt R N 0 e w ↔ w ∈ R := Iff.rfl

theorem alt_succ_true (R : Language Bool) (N k : ℕ) (w : List Bool) :
    Alt R N (k + 1) true w ↔
      ∃ y : List Bool, y.length ≤ N ∧ Alt R N k false (pairCode w y) := Iff.rfl

theorem alt_succ_false (R : Language Bool) (N k : ℕ) (w : List Bool) :
    Alt R N (k + 1) false w ↔
      ∀ y : List Bool, y.length ≤ N → Alt R N k true (pairCode w y) := Iff.rfl

/-- One quantifier, spelled out. -/
theorem alt_one_true (R : Language Bool) (N : ℕ) (x : List Bool) :
    Alt R N 1 true x ↔ ∃ y : List Bool, y.length ≤ N ∧ pairCode x y ∈ R := Iff.rfl

/-- Two quantifiers, spelled out. -/
theorem alt_two_true (R : Language Bool) (N : ℕ) (x : List Bool) :
    Alt R N 2 true x ↔ ∃ y : List Bool, y.length ≤ N ∧
      ∀ z : List Bool, z.length ≤ N → pairCode (pairCode x y) z ∈ R := Iff.rfl

/-- Three quantifiers, spelled out. -/
theorem alt_three_true (R : Language Bool) (N : ℕ) (x : List Bool) :
    Alt R N 3 true x ↔ ∃ y : List Bool, y.length ≤ N ∧
      ∀ z : List Bool, z.length ≤ N →
        ∃ u : List Bool, u.length ≤ N ∧ pairCode (pairCode (pairCode x y) z) u ∈ R :=
  Iff.rfl

/-- Negation exchanges the two kinds of quantifiers and complements `R`. -/
theorem alt_not (R : Language Bool) (N : ℕ) : ∀ (k : ℕ) (e : Bool) (w : List Bool),
    ¬ Alt R N k e w ↔ Alt (complement R) N k (!e) w := by
  intro k
  induction k with
  | zero =>
    intro e w
    exact Iff.rfl
  | succ k ih =>
    intro e w
    cases e with
    | true =>
      show ¬ (∃ y : List Bool, y.length ≤ N ∧ Alt R N k false (pairCode w y)) ↔
        ∀ y : List Bool, y.length ≤ N → Alt (complement R) N k true (pairCode w y)
      constructor
      · intro h y hy
        exact (ih false _).mp fun hA => h ⟨y, hy, hA⟩
      · rintro h ⟨y, hy, hA⟩
        exact (ih false _).mpr (h y hy) hA
    | false =>
      show ¬ (∀ y : List Bool, y.length ≤ N → Alt R N k true (pairCode w y)) ↔
        ∃ y : List Bool, y.length ≤ N ∧ Alt (complement R) N k false (pairCode w y)
      constructor
      · intro h
        by_contra hcon
        exact h fun y hy => by_contra fun hA => hcon ⟨y, hy, (ih true _).mp hA⟩
      · rintro ⟨y, hy, hA⟩ h
        exact (ih true _).mpr hA (h y hy)

/-- The strings whose `k`-fold first component is in `D`. -/
def lift : ℕ → Language Bool → Language Bool
  | 0, D => D
  | k + 1, D => lift k (preimage fstOf D)

theorem inP_lift (k : ℕ) : ∀ {D : Language Bool}, InP D → InP (lift k D) := by
  induction k with
  | zero => exact fun hD => hD
  | succ k ih => exact fun hD => ih (inP_preimage_fstOf hD)

/-- Membership in `lift k D`: apply `fstOf` `k` times and test `D`. -/
theorem mem_lift (k : ℕ) : ∀ (D : Language Bool) (w : List Bool),
    w ∈ lift k D ↔ fstOf^[k] w ∈ D := by
  induction k with
  | zero => exact fun D w => Iff.rfl
  | succ k ih =>
    intro D w
    show w ∈ lift k (preimage fstOf D) ↔ _
    rw [ih, mem_preimage, Function.iterate_succ_apply']

/-- A condition on the string to which the quantified strings are attached
can be moved out of the quantifiers. -/
theorem alt_inf_lift (R : Language Bool) (N : ℕ) :
    ∀ (k : ℕ) (D : Language Bool) (e : Bool) (v : List Bool),
      Alt (R ⊓ lift k D) N k e v ↔ v ∈ D ∧ Alt R N k e v := by
  intro k
  induction k with
  | zero =>
    intro D e v
    show v ∈ R ⊓ D ↔ v ∈ D ∧ v ∈ R
    rw [mem_inf_iff]
    exact and_comm
  | succ k ih =>
    intro D e v
    cases e with
    | true =>
      show (∃ y : List Bool, y.length ≤ N ∧
          Alt (R ⊓ lift k (preimage fstOf D)) N k false (pairCode v y)) ↔
        v ∈ D ∧ ∃ y : List Bool, y.length ≤ N ∧ Alt R N k false (pairCode v y)
      constructor
      · rintro ⟨y, hy, hA⟩
        obtain ⟨h1, h2⟩ := (ih _ _ _).mp hA
        exact ⟨(pairCode_mem_preimage_fstOf D v y).mp h1, y, hy, h2⟩
      · rintro ⟨hv, y, hy, hA⟩
        exact ⟨y, hy, (ih _ _ _).mpr ⟨(pairCode_mem_preimage_fstOf D v y).mpr hv, hA⟩⟩
    | false =>
      show (∀ y : List Bool, y.length ≤ N →
          Alt (R ⊓ lift k (preimage fstOf D)) N k true (pairCode v y)) ↔
        v ∈ D ∧ ∀ y : List Bool, y.length ≤ N → Alt R N k true (pairCode v y)
      constructor
      · intro h
        refine ⟨?_, fun y hy => ((ih _ _ _).mp (h y hy)).2⟩
        exact (pairCode_mem_preimage_fstOf D v []).mp
          ((ih _ _ _).mp (h [] (Nat.zero_le N))).1
      · rintro ⟨hv, h⟩ y hy
        exact (ih _ _ _).mpr ⟨(pairCode_mem_preimage_fstOf D v y).mpr hv, h y hy⟩

/-- The language defined by `k` alternating quantifiers over `R` whose bound
is `q` of the length of `g w`. -/
def altLang (R : Language Bool) (q : Polynomial ℕ) (g : List Bool → List Bool) (k : ℕ)
    (e : Bool) : Language Bool :=
  {w | Alt R (q.eval (g w).length) k e w}

theorem complement_altLang (R : Language Bool) (q : Polynomial ℕ)
    (g : List Bool → List Bool) (k : ℕ) (e : Bool) :
    complement (altLang R q g k e) = altLang (complement R) q g k (!e) := by
  ext w
  exact alt_not R _ k e w

theorem fstOf_length_le (w : List Bool) : (fstOf w).length ≤ w.length := by
  have h := unpair_length w
  unfold fstOf
  omega

end PH

/-- A language defined by `k` alternating bounded quantifiers over a language
of P, starting with an existential one, is in `Σ_k`. The statement is
generalised for the induction: the bound is `q` of the length of `g w` for a
polynomial-time map `g` that does not lengthen. -/
theorem sigmaP_altLang (q : Polynomial ℕ) :
    ∀ (k : ℕ) (R : Language Bool) (g : List Bool → List Bool), InP R →
      Nonempty (TM2ComputableInPolyTime encodeBits encodeBits g) →
      (∀ w, (g w).length ≤ w.length) → SigmaP k (altLang R q g k true) := by
  intro k
  induction k with
  | zero =>
    rintro R g ⟨d, hd, hD⟩ _ _
    exact ⟨d, hd, hD⟩
  | succ k ih =>
    intro R g hR hg hlen
    have hg' : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (g ∘ fstOf)) :=
      LTSRone.ptComp fstOf_computable hg
    have hlen' : ∀ w, ((g ∘ fstOf) w).length ≤ w.length :=
      fun w => (hlen (fstOf w)).trans (fstOf_length_le w)
    have hB : PiP k (altLang R q (g ∘ fstOf) k false) := by
      show SigmaP k (complement (altLang R q (g ∘ fstOf) k false))
      rw [complement_altLang]
      exact ih (complement R) (g ∘ fstOf) (inP_complement R hR) hg' hlen'
    have hT : InP (preimage (mapFst g) (lenLang q)) :=
      inP_of_reducible (reducible_preimage (mapFst_computable hg) _) (inP_lenLang q)
    refine ⟨altLang R q (g ∘ fstOf) k false ⊓ preimage (mapFst g) (lenLang q), q,
      piP_inf_inP hB hT, fun w => ?_⟩
    have key : ∀ y : List Bool,
        pairCode w y ∈ altLang R q (g ∘ fstOf) k false ⊓ preimage (mapFst g) (lenLang q) ↔
          Alt R (q.eval (g w).length) k false (pairCode w y) ∧
            y.length ≤ q.eval (g w).length := by
      intro y
      rw [mem_inf_iff, mem_preimage, mapFst_pairCode, pairCode_mem_lenLang]
      show Alt R (q.eval (g (fstOf (pairCode w y))).length) k false (pairCode w y) ∧ _ ↔ _
      rw [fstOf_pairCode]
    show (∃ y : List Bool, y.length ≤ q.eval (g w).length ∧
      Alt R (q.eval (g w).length) k false (pairCode w y)) ↔ _
    constructor
    · rintro ⟨y, hy, hA⟩
      exact ⟨y, hy.trans (PSubsetNP.eval_mono q (hlen w)), (key y).mpr ⟨hA, hy⟩⟩
    · rintro ⟨y, -, hmem⟩
      obtain ⟨hA, hy⟩ := (key y).mp hmem
      exact ⟨y, hy, hA⟩

/-- Every language of `Σ_k` is defined by `k` alternating bounded quantifiers
over a language of P. The statement is generalised for the induction: the
equivalence holds for every string `w` of length at most `m n` and every
bound `N ≥ q₀ n`, for an arbitrary number `n`. -/
theorem sigmaP_alt_aux (k : ℕ) : ∀ L : Language Bool, SigmaP k L → ∀ m : Polynomial ℕ,
    ∃ (R : Language Bool) (q₀ : Polynomial ℕ), InP R ∧
      ∀ (n N : ℕ) (w : List Bool), w.length ≤ m.eval n → q₀.eval n ≤ N →
        (w ∈ L ↔ Alt R N k true w) := by
  induction k with
  | zero =>
    intro L hL m
    exact ⟨L, 0, hL, fun n N w _ _ => Iff.rfl⟩
  | succ k ih =>
    rintro L ⟨B, p, hB, hL⟩ m
    obtain ⟨R', q₀', hR', h'⟩ :=
      ih (complement B) hB (Polynomial.C 2 * m + Polynomial.C 1 + p.comp m)
    refine ⟨complement R' ⊓ lift k (lenLang p), q₀' + p.comp m,
      inP_inf (inP_complement R' hR') (inP_lift k (inP_lenLang p)), fun n N w hw hN => ?_⟩
    have hpm : p.eval w.length ≤ p.eval (m.eval n) := PSubsetNP.eval_mono p hw
    have hN' : q₀'.eval n ≤ N ∧ p.eval (m.eval n) ≤ N := by
      have e : (q₀' + p.comp m).eval n = q₀'.eval n + p.eval (m.eval n) := by
        rw [Polynomial.eval_add, Polynomial.eval_comp]
      omega
    have key : ∀ y : List Bool, y.length ≤ p.eval w.length →
        (pairCode w y ∈ B ↔ Alt (complement R') N k false (pairCode w y)) := by
      intro y hy
      have hlen : (pairCode w y).length ≤
          (Polynomial.C 2 * m + Polynomial.C 1 + p.comp m).eval n := by
        rw [pairCode_length]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp]
        omega
      have h1 := h' n N (pairCode w y) hlen hN'.1
      have h2 := alt_not R' N k true (pairCode w y)
      constructor
      · intro hb
        exact h2.mp fun hA => (h1.mpr hA) hb
      · intro hA
        by_contra hb
        exact (h2.mpr hA) (h1.mp hb)
    rw [hL w]
    show _ ↔ ∃ y : List Bool, y.length ≤ N ∧
      Alt (complement R' ⊓ lift k (lenLang p)) N k false (pairCode w y)
    constructor
    · rintro ⟨y, hy, hb⟩
      refine ⟨y, by omega, (alt_inf_lift _ N k _ _ _).mpr
        ⟨(pairCode_mem_lenLang p w y).mpr hy, (key y hy).mp hb⟩⟩
    · rintro ⟨y, -, hA⟩
      obtain ⟨h1, h2⟩ := (alt_inf_lift _ N k _ _ _).mp hA
      have hy := (pairCode_mem_lenLang p w y).mp h1
      exact ⟨y, hy, (key y hy).mpr h2⟩

/-- `Σ_k` by alternating quantifiers: a language is in `Σ_k` exactly when
membership of `x` is expressed by `k` alternating quantifiers, the first one
existential, over bitstrings of length at most `q(|x|)`, in front of
membership of the nested pair code of `x` and the quantified strings in a
language `R` of P. -/
theorem sigmaP_iff_alt (k : ℕ) (L : Language Bool) :
    SigmaP k L ↔ ∃ (R : Language Bool) (q : Polynomial ℕ), InP R ∧
      ∀ x, x ∈ L ↔ Alt R (q.eval x.length) k true x := by
  constructor
  · intro hL
    obtain ⟨R, q₀, hR, h⟩ := sigmaP_alt_aux k L hL Polynomial.X
    refine ⟨R, q₀, hR, fun x => h x.length _ x ?_ (Nat.le_refl _)⟩
    rw [Polynomial.eval_X]
  · rintro ⟨R, q, hR, hL⟩
    have e : L = altLang R q id k true := Set.ext hL
    rw [e]
    exact sigmaP_altLang q k R id hR ⟨idComputableInPolyTime encodeBits⟩
      (fun w => Nat.le_refl _)

/-- `Π_k` by alternating quantifiers, the first one universal. -/
theorem piP_iff_alt (k : ℕ) (L : Language Bool) :
    PiP k L ↔ ∃ (R : Language Bool) (q : Polynomial ℕ), InP R ∧
      ∀ x, x ∈ L ↔ Alt R (q.eval x.length) k false x := by
  show SigmaP k (complement L) ↔ _
  rw [sigmaP_iff_alt]
  constructor
  · rintro ⟨R, q, hR, h⟩
    refine ⟨complement R, q, inP_complement R hR, fun x => ?_⟩
    have h1 := h x
    have h2 := alt_not R (q.eval x.length) k true x
    constructor
    · intro hx
      exact h2.mp fun hA => (h1.mpr hA) hx
    · intro hA
      by_contra hx
      exact (h2.mpr hA) (h1.mp hx)
  · rintro ⟨R, q, hR, h⟩
    refine ⟨complement R, q, inP_complement R hR, fun x => ?_⟩
    have h1 := h x
    have h2 := alt_not R (q.eval x.length) k false x
    constructor
    · intro hx
      exact h2.mp fun hA => hx (h1.mpr hA)
    · intro hA hx
      exact (h2.mpr hA) (h1.mp hx)

/-! ## Part 10. Sanity: no level is empty or everything -/

namespace PH

/-- `ExP` of a countable class is countable. -/
theorem countable_exP {C : Language Bool → Prop}
    (hC : Set.Countable {B : Language Bool | C B}) :
    Set.Countable {L : Language Bool | ExP C L} := by
  have := NotAllInP.countable_polynomial_nat
  refine ((hC.prod (Set.countable_univ (α := Polynomial ℕ))).image
    (fun bp : Language Bool × Polynomial ℕ => exLang bp.1 bp.2)).mono ?_
  rintro L hL
  obtain ⟨B, p, hB, rfl⟩ := (exP_iff C L).mp hL
  exact ⟨(B, p), ⟨hB, Set.mem_univ p⟩, rfl⟩

/-- `Co` of a countable class is countable. -/
theorem countable_co {C : Language Bool → Prop}
    (hC : Set.Countable {B : Language Bool | C B}) :
    Set.Countable {L : Language Bool | Co C L} :=
  hC.preimage_of_injOn (f := complement) complement_injective.injOn

end PH

/-- Each level `Σ_k` has only countably many languages. -/
theorem countable_sigmaP (k : ℕ) : Set.Countable {L : Language Bool | SigmaP k L} := by
  induction k with
  | zero => exact countable_inP
  | succ k ih => exact countable_exP (countable_co ih)

/-- Each level `Π_k` has only countably many languages. -/
theorem countable_piP (k : ℕ) : Set.Countable {L : Language Bool | PiP k L} :=
  countable_co (countable_sigmaP k)

/-- The hierarchy has only countably many languages. -/
theorem countable_inPH : Set.Countable {L : Language Bool | InPH L} := by
  have h : {L : Language Bool | InPH L} = ⋃ k, {L : Language Bool | SigmaP k L} := by
    ext L
    simp [InPH]
  rw [h]
  exact Set.countable_iUnion countable_sigmaP

/-- Some language is in no level of the hierarchy (a counting argument; the
language is not explicit). -/
theorem exists_not_inPH : ∃ L : Language Bool, ¬ InPH L := by
  by_contra hcon
  push Not at hcon
  have hc : (Set.univ : Set (Set (List Bool))).Countable :=
    countable_inPH.mono fun L _ => hcon L
  have : Countable (Set (List Bool)) := Set.countable_univ_iff.mp hc
  obtain ⟨L, hL⟩ := NotAllInP.exists_not_mem_range (id : Set (List Bool) → Set (List Bool))
  exact hL ⟨L, rfl⟩

/-- No level `Σ_k` contains every language. -/
theorem exists_not_sigmaP (k : ℕ) : ∃ L : Language Bool, ¬ SigmaP k L := by
  obtain ⟨L, hL⟩ := exists_not_inPH
  exact ⟨L, fun h => hL ⟨k, h⟩⟩

/-- No level `Π_k` contains every language. -/
theorem exists_not_piP (k : ℕ) : ∃ L : Language Bool, ¬ PiP k L := by
  obtain ⟨L, hL⟩ := exists_not_inPH
  exact ⟨L, fun h => hL ⟨k + 1, sigmaP_succ_of_piP h⟩⟩

/-- The empty language is in every level `Σ_k`. -/
theorem sigmaP_empty (k : ℕ) : SigmaP k (0 : Language Bool) := sigmaP_of_inP k inP_empty

/-- The full language is in every level `Σ_k`. -/
theorem sigmaP_univ (k : ℕ) : SigmaP k (⊤ : Language Bool) := sigmaP_of_inP k inP_univ

/-- The empty language is in every level `Π_k`. -/
theorem piP_empty (k : ℕ) : PiP k (0 : Language Bool) := piP_of_inP k inP_empty

/-- The full language is in every level `Π_k`. -/
theorem piP_univ (k : ℕ) : PiP k (⊤ : Language Bool) := piP_of_inP k inP_univ

/-! ## Part 11. Merging quantifiers; unions and intersections; `Σ_k = Π_k` -/

namespace PH

/-- Reassociation of nested pair codes, defined on every bitstring: `v` is
decoded as `(x, u)` and `u` as `(y, z)`; the value is the code of
`(⟨x, y⟩, z)`. -/
def assoc (v : List Bool) : List Bool :=
  pairCode (pairCode (unpair v).1 (unpair (unpair v).2).1) (unpair (unpair v).2).2

theorem assoc_pairCode (x u : List Bool) :
    assoc (pairCode x u) = pairCode (pairCode x (unpair u).1) (unpair u).2 := by
  unfold assoc
  rw [unpair_pairCode]

theorem assoc_pairCode_pairCode (x y z : List Bool) :
    assoc (pairCode x (pairCode y z)) = pairCode (pairCode x y) z := by
  rw [assoc_pairCode, unpair_pairCode]

/-- The reassociation transducer. In state `some (s, f)` the bit `s` tells
whether the first component `x` is finished and `f` whether a flag `true` has
just been read; in state `none` the rest is copied. A bit `b` of `x` becomes
`true, true, true, b`, the end of `x` becomes `true, false`, and the code of
`(y, z)` is then copied. -/
def asδ : Option (Bool × Bool) → Bool → Option (Bool × Bool) × List Bool
  | some (false, false), true => (some (false, true), [])
  | some (false, false), false => (some (true, false), [true, false])
  | some (false, true), b => (some (false, false), [true, true, true, b])
  | some (true, false), true => (some (true, true), [])
  | some (true, false), false => (none, [false])
  | some (true, true), b => (some (true, false), [true, b])
  | none, b => (none, [b])

/-- End-of-input output of the reassociation transducer: the terminators that
the input lacks. -/
def asFin : Option (Bool × Bool) → List Bool
  | some (false, _) => [true, false, false]
  | some (true, _) => [false]
  | none => []

theorem as_copy (z : List Bool) : Universal.trRun asδ asFin none z = z := by
  induction z with
  | nil => rfl
  | cons b z ih => exact congrArg (List.cons b) ih

theorem as_norm : ∀ u : List Bool,
    Universal.trRun asδ asFin (some (true, false)) u = pairCode (unpair u).1 (unpair u).2
  | [] => rfl
  | false :: r => by
    show [false] ++ Universal.trRun asδ asFin none r = pairCode [] r
    rw [as_copy]
    rfl
  | [true] => rfl
  | true :: b :: r => by
    show [] ++ ([true, b] ++ Universal.trRun asδ asFin (some (true, false)) r) =
      pairCode (b :: (unpair r).1) (unpair r).2
    rw [as_norm r]
    rfl

/-- The transducer computes `assoc` on EVERY bitstring. -/
theorem as_run : ∀ v : List Bool,
    Universal.trRun asδ asFin (some (false, false)) v = assoc v
  | [] => rfl
  | false :: u => by
    show [true, false] ++ Universal.trRun asδ asFin (some (true, false)) u = _
    rw [as_norm]
    rfl
  | [true] => rfl
  | true :: b :: r => by
    show [] ++ ([true, true, true, b] ++
      Universal.trRun asδ asFin (some (false, false)) r) = _
    rw [as_run r]
    rfl

/-- Reassociation is computable in polynomial time. -/
theorem assoc_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits assoc) :=
  LTSRone.ptReenc
    ⟨Universal.transducerComputable encodeBits asδ asFin (some (false, false))⟩ as_run

end PH

/-- Two bounded existential quantifiers merge into one: a bounded existential
quantifier over a language of `Σ_(k+1)` gives a language of `Σ_(k+1)`. -/
theorem exP_sigmaP_succ {k : ℕ} {L : Language Bool} (h : ExP (SigmaP (k + 1)) L) :
    SigmaP (k + 1) L := by
  obtain ⟨B, p, hB, hL⟩ := h
  obtain ⟨B', q, hB', hBq, hstrict, -⟩ :=
    sigmaP_succ_strict (sigmaP_inf_inP hB (inP_lenLang p))
  refine ⟨preimage assoc B',
    Polynomial.C 2 * p + Polynomial.C 1 +
      q.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p), ?_, fun x => ?_⟩
  · show SigmaP k (complement (preimage assoc B'))
    rw [complement_preimage]
    exact sigmaP_of_reducible k (reducible_preimage assoc_computable (complement B')) hB'
  · rw [hL x]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨z, hz, hxyz⟩ := (hBq (pairCode x y)).mp
        ((mem_inf_iff _ _ _).mpr ⟨hxy, (pairCode_mem_lenLang p x y).mpr hy⟩)
      refine ⟨pairCode y z, ?_, ?_⟩
      · have h1 : q.eval (pairCode x y).length ≤
            q.eval (2 * x.length + 1 + p.eval x.length) := by
          refine PSubsetNP.eval_mono q ?_
          rw [pairCode_length]
          omega
        rw [pairCode_length]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_X]
        omega
      · rw [mem_preimage, assoc_pairCode_pairCode]
        exact hxyz
    · rintro ⟨u, -, hu⟩
      have h2 : pairCode (pairCode x (unpair u).1) (unpair u).2 ∈ B' := by
        have h' := (mem_preimage assoc B' (pairCode x u)).mp hu
        rwa [assoc_pairCode] at h'
      have h3 := (mem_inf_iff _ _ _).mp ((hBq _).mpr ⟨_, hstrict _ _ h2, h2⟩)
      exact ⟨(unpair u).1, (pairCode_mem_lenLang p x _).mp h3.2, h3.1⟩

/-- NP is closed under a bounded existential quantifier. -/
theorem exP_inNP {L : Language Bool} (h : ExP InNP L) : InNP L :=
  (sigmaP_one_iff L).mp (exP_sigmaP_succ (exP_mono (fun B hB => (sigmaP_one_iff B).mpr hB) h))

/-- Dually, two bounded universal quantifiers merge: a bounded universal
quantifier over a language of `Π_(k+1)` gives a language of `Π_(k+1)`. -/
theorem piP_succ_of_forall {k : ℕ} {L B : Language Bool} {p : Polynomial ℕ}
    (hB : PiP (k + 1) B)
    (hL : ∀ x, x ∈ L ↔ ∀ y : List Bool, y.length ≤ p.eval x.length → pairCode x y ∈ B) :
    PiP (k + 1) L := by
  refine exP_sigmaP_succ ⟨complement B, p, hB, fun x => ?_⟩
  have h := hL x
  constructor
  · intro hx
    by_contra hcon
    exact hx (h.mpr fun y hy => by_contra fun hxy => hcon ⟨y, hy, hxy⟩)
  · rintro ⟨y, hy, hxy⟩ hx
    exact hxy (h.mp hx y hy)

/-- Each level `Σ_k` is closed under intersection and union. -/
theorem sigmaP_inf_sup (k : ℕ) : ∀ A B : Language Bool, SigmaP k A → SigmaP k B →
    SigmaP k (A ⊓ B) ∧ SigmaP k (A ⊔ B) := by
  induction k with
  | zero => exact fun A B hA hB => ⟨inP_inf hA hB, inP_sup hA hB⟩
  | succ k ih =>
    intro A B hA hB
    constructor
    · obtain ⟨B₁, p₁, hB₁, hA'⟩ := hA
      obtain ⟨B₃, p₃, hB₃, hpre⟩ :=
        sigmaP_of_reducible (k + 1) (reducible_preimage fstOf_computable B) hB
      have hinner : SigmaP (k + 1) (B₁ ⊓ preimage fstOf B) := by
        refine ⟨preimage fstOf B₁ ⊓ B₃, p₃, ?_, fun w => ?_⟩
        · show SigmaP k (complement (preimage fstOf B₁ ⊓ B₃))
          rw [complement_inf, complement_preimage]
          exact (ih _ _
            (sigmaP_of_reducible k (reducible_preimage fstOf_computable _) hB₁) hB₃).2
        · rw [mem_inf_iff, hpre w]
          constructor
          · rintro ⟨hw, y, hy, hwy⟩
            exact ⟨y, hy,
              (mem_inf_iff _ _ _).mpr ⟨(pairCode_mem_preimage_fstOf B₁ w y).mpr hw, hwy⟩⟩
          · rintro ⟨y, hy, hmem⟩
            have h' := (mem_inf_iff _ _ _).mp hmem
            exact ⟨(pairCode_mem_preimage_fstOf B₁ w y).mp h'.1, y, hy, h'.2⟩
      refine exP_sigmaP_succ ⟨B₁ ⊓ preimage fstOf B, p₁, hinner, fun x => ?_⟩
      rw [mem_inf_iff, hA' x]
      constructor
      · rintro ⟨⟨y, hy, hxy⟩, hxB⟩
        exact ⟨y, hy,
          (mem_inf_iff _ _ _).mpr ⟨hxy, (pairCode_mem_preimage_fstOf B x y).mpr hxB⟩⟩
      · rintro ⟨y, hy, hmem⟩
        have h' := (mem_inf_iff _ _ _).mp hmem
        exact ⟨⟨y, hy, h'.1⟩, (pairCode_mem_preimage_fstOf B x y).mp h'.2⟩
    · obtain ⟨B₁, p₁, hB₁, hA', s₁, -⟩ := sigmaP_succ_strict hA
      obtain ⟨B₂, p₂, hB₂, hB', s₂, -⟩ := sigmaP_succ_strict hB
      refine ⟨B₁ ⊔ B₂, p₁ + p₂, ?_, fun x => ?_⟩
      · show SigmaP k (complement (B₁ ⊔ B₂))
        rw [complement_sup]
        exact (ih _ _ hB₁ hB₂).1
      · rw [mem_sup_iff, hA' x, hB' x]
        constructor
        · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
          · refine ⟨y, ?_, (mem_sup_iff _ _ _).mpr (Or.inl hxy)⟩
            rw [Polynomial.eval_add]
            omega
          · refine ⟨y, ?_, (mem_sup_iff _ _ _).mpr (Or.inr hxy)⟩
            rw [Polynomial.eval_add]
            omega
        · rintro ⟨y, -, hmem⟩
          rcases (mem_sup_iff _ _ _).mp hmem with hxy | hxy
          · exact Or.inl ⟨y, s₁ x y hxy, hxy⟩
          · exact Or.inr ⟨y, s₂ x y hxy, hxy⟩

/-- `Σ_k` is closed under intersection. -/
theorem sigmaP_inf {k : ℕ} {A B : Language Bool} (hA : SigmaP k A) (hB : SigmaP k B) :
    SigmaP k (A ⊓ B) := (sigmaP_inf_sup k A B hA hB).1

/-- `Σ_k` is closed under union. -/
theorem sigmaP_sup {k : ℕ} {A B : Language Bool} (hA : SigmaP k A) (hB : SigmaP k B) :
    SigmaP k (A ⊔ B) := (sigmaP_inf_sup k A B hA hB).2

/-- `Π_k` is closed under intersection. -/
theorem piP_inf {k : ℕ} {A B : Language Bool} (hA : PiP k A) (hB : PiP k B) :
    PiP k (A ⊓ B) := by
  show SigmaP k (complement (A ⊓ B))
  rw [complement_inf]
  exact sigmaP_sup hA hB

/-- `Π_k` is closed under union. -/
theorem piP_sup {k : ℕ} {A B : Language Bool} (hA : PiP k A) (hB : PiP k B) :
    PiP k (A ⊔ B) := by
  show SigmaP k (complement (A ⊔ B))
  rw [complement_sup]
  exact sigmaP_inf hA hB

/-- The hierarchy is closed under intersection. -/
theorem inPH_inf {A B : Language Bool} (hA : InPH A) (hB : InPH B) : InPH (A ⊓ B) := by
  obtain ⟨j, hj⟩ := hA
  obtain ⟨k, hk⟩ := hB
  exact ⟨max j k, sigmaP_inf (sigmaP_mono (le_max_left j k) hj)
    (sigmaP_mono (le_max_right j k) hk)⟩

/-- The hierarchy is closed under union. -/
theorem inPH_sup {A B : Language Bool} (hA : InPH A) (hB : InPH B) : InPH (A ⊔ B) := by
  obtain ⟨j, hj⟩ := hA
  obtain ⟨k, hk⟩ := hB
  exact ⟨max j k, sigmaP_sup (sigmaP_mono (le_max_left j k) hj)
    (sigmaP_mono (le_max_right j k) hk)⟩

/-- `Π_k ⊆ Σ_k` exactly when `Σ_k ⊆ Π_k`: either inclusion says `Σ_k = Π_k`. -/
theorem piP_subset_sigmaP_iff (k : ℕ) :
    (∀ L : Language Bool, PiP k L → SigmaP k L) ↔ ∀ L : Language Bool, SigmaP k L → PiP k L := by
  constructor
  · intro h L hL
    exact h (complement L) ((piP_complement_iff k L).mpr hL)
  · intro h L hL
    exact (piP_complement_iff k L).mp (h (complement L) hL)

/-- If `Π_(k+1) ⊆ Σ_(k+1)` then `Σ_(k+2) ⊆ Σ_(k+1)`. -/
theorem sigmaP_succ_subset_of_piP_subset {k : ℕ}
    (h : ∀ L : Language Bool, PiP (k + 1) L → SigmaP (k + 1) L) :
    ∀ L : Language Bool, SigmaP (k + 1 + 1) L → SigmaP (k + 1) L :=
  fun _ hL => exP_sigmaP_succ (exP_mono (fun B hB => h B hB) hL)

/-- If `Σ_(k+1) = Π_(k+1)` (stated as one inclusion) then the hierarchy
collapses to that level. -/
theorem inPH_iff_sigmaP_of_piP_subset {k : ℕ}
    (h : ∀ L : Language Bool, PiP (k + 1) L → SigmaP (k + 1) L) (L : Language Bool) :
    InPH L ↔ SigmaP (k + 1) L :=
  inPH_iff_sigmaP_of_collapse (sigmaP_succ_subset_of_piP_subset h) L

/-- If NP = coNP then the hierarchy equals NP. -/
theorem inPH_iff_inNP_of_npEqCoNP (h : NPEqCoNP) (L : Language Bool) : InPH L ↔ InNP L :=
  (inPH_iff_sigmaP_of_piP_subset (k := 0)
    (fun B hB => (sigmaP_one_iff B).mpr ((h B).mpr ((piP_one_iff B).mp hB))) L).trans
    (sigmaP_one_iff L)

/-- "NP = coNP if and only if PH = NP": `NPEqCoNP` holds exactly when the
hierarchy is contained in NP. -/
theorem npEqCoNP_iff_inPH_subset_inNP : NPEqCoNP ↔ ∀ L : Language Bool, InPH L → InNP L :=
  ⟨fun h L => (inPH_iff_inNP_of_npEqCoNP h L).mp,
    fun h => npEqCoNP_iff_coNP_subset_np.mpr fun L hL => h L (inPH_of_inCoNP hL)⟩

/-- Contrapositive: a language of the hierarchy outside NP shows that NP and
coNP differ. -/
theorem not_npEqCoNP_of_inPH_not_inNP :
    (∃ L : Language Bool, InPH L ∧ ¬ InNP L) → ¬ NPEqCoNP := by
  rintro ⟨L, hL, hNP⟩ h
  exact hNP ((inPH_iff_inNP_of_npEqCoNP h L).mp hL)

/-- If some NP-complete language is in coNP then the hierarchy equals NP. -/
theorem inPH_iff_inNP_of_npComplete_inCoNP {B : Language Bool} (hB : NPComplete B)
    (h : InCoNP B) (L : Language Bool) : InPH L ↔ InNP L :=
  inPH_iff_inNP_of_npEqCoNP (npEqCoNP_of_npComplete_inCoNP hB h) L

/-- If CNF unsatisfiability is in NP then the hierarchy equals NP. -/
theorem inPH_iff_inNP_of_inNP_compl_cnfSat (h : InNP CnfSatᶜ) (L : Language Bool) :
    InPH L ↔ InNP L :=
  inPH_iff_inNP_of_npEqCoNP (npEqCoNP_iff_inNP_compl_cnfSat.mpr h) L

/-! ### Another pair code in one step of the recursion -/

namespace PH

/-- Another pair code in the operator `ExP`. Let `c` be another way of coding
pairs that can be translated into `pairCode` and back by polynomial-time maps
`t` and `t'` (the maps need only be correct on codes). If the class `C` is
closed downwards under polynomial-time reductions, then `ExP C` is the same
class when it is defined with `c` in place of `pairCode`. -/
theorem exP_iff_of_recode {C : Language Bool → Prop}
    (hC : ∀ A B : Language Bool, PolyTimeReducible A B → C B → C A)
    {c : List Bool → List Bool → List Bool} {t t' : List Bool → List Bool}
    (ht : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits t))
    (ht' : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits t'))
    (h : ∀ x y, t (c x y) = pairCode x y) (h' : ∀ x y, t' (pairCode x y) = c x y)
    (L : Language Bool) :
    ExP C L ↔ ∃ (B : Language Bool) (p : Polynomial ℕ), C B ∧
      ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ c x y ∈ B := by
  constructor
  · rintro ⟨B, p, hB, hL⟩
    refine ⟨preimage t B, p, hC _ _ (reducible_preimage ht B) hB, fun x => ?_⟩
    rw [hL x]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [mem_preimage, h]
  · rintro ⟨B, p, hB, hL⟩
    refine ⟨preimage t' B, p, hC _ _ (reducible_preimage ht' B) hB, fun x => ?_⟩
    rw [hL x]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [mem_preimage, h']

end PH

/-- In the step from `Π_k` to `Σ_(k+1)` the pair code may be replaced by any
code `c` that is translated into it and back by polynomial-time maps. Here
`Π_k` is still the level defined with `pairCode`; a hierarchy that uses `c`
at every level is not defined in this file. -/
theorem sigmaP_succ_iff_of_recode (k : ℕ)
    {c : List Bool → List Bool → List Bool} {t t' : List Bool → List Bool}
    (ht : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits t))
    (ht' : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits t'))
    (h : ∀ x y, t (c x y) = pairCode x y) (h' : ∀ x y, t' (pairCode x y) = c x y)
    (L : Language Bool) :
    SigmaP (k + 1) L ↔ ∃ (B : Language Bool) (p : Polynomial ℕ), PiP k B ∧
      ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ c x y ∈ B :=
  exP_iff_of_recode (fun _ _ hAB hB => piP_of_reducible k hAB hB) ht ht' h h' L

/-- An instance: in the step from `Π_k` to `Σ_(k+1)` the pair may be coded by
the reversed pair code. -/
theorem sigmaP_succ_iff_reverse (k : ℕ) (L : Language Bool) :
    SigmaP (k + 1) L ↔ ∃ (B : Language Bool) (p : Polynomial ℕ), PiP k B ∧
      ∀ x, x ∈ L ↔
        ∃ y : List Bool, y.length ≤ p.eval x.length ∧ (pairCode x y).reverse ∈ B :=
  sigmaP_succ_iff_of_recode k (c := fun x y => (pairCode x y).reverse)
    (CSat.revComputable Bool) (CSat.revComputable Bool)
    (fun _ _ => List.reverse_reverse _) (fun _ _ => rfl) L

#print axioms PH.pairCode_nil
#print axioms PH.pairCode_cons
#print axioms PH.unpair_pairCode
#print axioms PH.pairCode_injective
#print axioms PH.pairCode_length
#print axioms PH.unpair_length
#print axioms PH.pairCode_unpair_iff
#print axioms PH.unpair_flatMap
#print axioms PH.unpair_flatMap_true
#print axioms PH.pairCode_or_open
#print axioms PH.flatMap_flag_length
#print axioms PH.flatMap_ne_pairCode
#print axioms PH.flatMap_true_ne_pairCode
#print axioms PH.isCode_pairCode
#print axioms PH.exists_of_isCode
#print axioms PH.isCode_iff
#print axioms PH.pairCode_eq_encodeBitPair
#print axioms PH.pairCode_computable
#print axioms PH.ofBit_unpair
#print axioms PH.unpair_computable
#print axioms PH.fst_run
#print axioms PH.fst_computable
#print axioms PH.pc_copy
#print axioms PH.pc_run
#print axioms PH.isCode_computable
#print axioms PH.fstOf_pairCode
#print axioms PH.mapFst_pairCode
#print axioms PH.fstOf_computable
#print axioms PH.mapFst_computable
#print axioms PH.mem_preimage
#print axioms PH.complement_preimage
#print axioms PH.reducible_preimage
#print axioms PH.pairCode_mem_preimage_fstOf
#print axioms PH.inP_preimage_fstOf
#print axioms PH.pairCode_mem_lenLang
#print axioms PH.inP_lenLang
#print axioms PH.pairCode_mem_codes
#print axioms PH.inP_codes
#print axioms PH.pairCode_mem_verLang
#print axioms PH.inP_verLang
#print axioms PH.mem_exLang
#print axioms PH.exP_mono
#print axioms PH.exP_congr
#print axioms PH.exP_exLang
#print axioms PH.exP_iff
#print axioms PH.exP_inP_imp_inNP
#print axioms PH.inNP_imp_exP_inP
#print axioms PH.exP_inP_iff_inNP
#print axioms sigmaP_zero
#print axioms sigmaP_succ
#print axioms sigmaP_succ_iff
#print axioms piP_complement_iff
#print axioms piP_zero
#print axioms piP_succ_iff
#print axioms sigmaP_one_iff
#print axioms piP_one_iff
#print axioms sigmaP_two_iff
#print axioms piP_two_iff
#print axioms sigmaP_subset_inP_of_pEqNP
#print axioms piP_subset_inP_of_pEqNP
#print axioms inPH_subset_inP_of_pEqNP
#print axioms inPH_of_inP
#print axioms inPH_of_inNP
#print axioms pEqNP_iff_inPH_subset_inP
#print axioms pNeNP_of_sigmaP_not_inP
#print axioms pNeNP_of_piP_not_inP
#print axioms pNeNP_of_inPH_not_inP
#print axioms inPH_subset_inP_iff_of_npComplete
#print axioms inPH_subset_inP_iff_inP_cnfSat
#print axioms sigmaP_collapse
#print axioms sigmaP_inf_sup_inP
#print axioms sigmaP_inf_inP
#print axioms sigmaP_sup_inP
#print axioms piP_inf_inP
#print axioms piP_sup_inP
#print axioms sigmaP_succ_strict
#print axioms sigmaP_of_reducible
#print axioms piP_of_reducible
#print axioms sigmaP_succ_of_piP
#print axioms sigmaP_succ_of_sigmaP
#print axioms piP_succ_of_sigmaP
#print axioms piP_succ_of_piP
#print axioms sigmaP_piP_subset_succ
#print axioms sigmaP_mono
#print axioms piP_mono
#print axioms sigmaP_of_piP_of_lt
#print axioms piP_of_sigmaP_of_lt
#print axioms sigmaP_of_inP
#print axioms piP_of_inP
#print axioms inPH_of_inCoNP
#print axioms inPH_iff_exists_piP
#print axioms inPH_complement
#print axioms inPH_complement_iff
#print axioms inPH_of_reducible
#print axioms sigmaP_iff_inP_of_pEqNP
#print axioms piP_iff_inP_of_pEqNP
#print axioms inPH_iff_inP_of_pEqNP
#print axioms pEqNP_iff_inPH_iff_inP
#print axioms inPH_iff_sigmaP_of_collapse
#print axioms sigmaP_iff_piP_of_collapse
#print axioms sigmaP_two_iff_exists_forall
#print axioms piP_two_iff_forall_exists
#print axioms PH.alt_zero
#print axioms PH.alt_succ_true
#print axioms PH.alt_succ_false
#print axioms PH.alt_one_true
#print axioms PH.alt_two_true
#print axioms PH.alt_three_true
#print axioms PH.alt_not
#print axioms PH.inP_lift
#print axioms PH.mem_lift
#print axioms PH.alt_inf_lift
#print axioms PH.complement_altLang
#print axioms PH.fstOf_length_le
#print axioms sigmaP_altLang
#print axioms sigmaP_alt_aux
#print axioms sigmaP_iff_alt
#print axioms piP_iff_alt
#print axioms PH.countable_exP
#print axioms PH.countable_co
#print axioms countable_sigmaP
#print axioms countable_piP
#print axioms countable_inPH
#print axioms exists_not_inPH
#print axioms exists_not_sigmaP
#print axioms exists_not_piP
#print axioms sigmaP_empty
#print axioms sigmaP_univ
#print axioms piP_empty
#print axioms piP_univ
#print axioms PH.assoc_pairCode
#print axioms PH.assoc_pairCode_pairCode
#print axioms PH.as_copy
#print axioms PH.as_norm
#print axioms PH.as_run
#print axioms PH.assoc_computable
#print axioms exP_sigmaP_succ
#print axioms exP_inNP
#print axioms piP_succ_of_forall
#print axioms sigmaP_inf_sup
#print axioms sigmaP_inf
#print axioms sigmaP_sup
#print axioms piP_inf
#print axioms piP_sup
#print axioms inPH_inf
#print axioms inPH_sup
#print axioms piP_subset_sigmaP_iff
#print axioms sigmaP_succ_subset_of_piP_subset
#print axioms inPH_iff_sigmaP_of_piP_subset
#print axioms inPH_iff_inNP_of_npEqCoNP
#print axioms npEqCoNP_iff_inPH_subset_inNP
#print axioms not_npEqCoNP_of_inPH_not_inNP
#print axioms inPH_iff_inNP_of_npComplete_inCoNP
#print axioms inPH_iff_inNP_of_inNP_compl_cnfSat
#print axioms PH.exP_iff_of_recode
#print axioms sigmaP_succ_iff_of_recode
#print axioms sigmaP_succ_iff_reverse

end PvsNpCertificates
