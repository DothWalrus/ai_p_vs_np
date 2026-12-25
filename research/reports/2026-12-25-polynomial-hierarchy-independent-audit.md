# Independent audit of `PolyHierarchy.lean`

Date: 2026-12-25. Reviewer: independent adversarial agent. Scope:

- [`PolyHierarchy.lean`](../../formalization/PvsNpCertificates/PolyHierarchy.lean)
  (2101 lines, 157 theorems, 24 definitions, SHA-256
  `bb419373…c018f4ca9`), at commit `4d6c003`, clean working tree; the file,
  its evidence and the passages discussed below are unchanged at `cfd8ddd`,
  which was committed during the review;
- its description in `docs/PROGRESS.md` (section "The polynomial hierarchy
  and its collapse if P = NP"), `docs/GUIDE.md`, `docs/LEAN_VERIFICATION.md`,
  `README.md`, and the header comment of the Lean file;
- sentences elsewhere in those documents that the file makes stale.

The definitions `InP`, `InNP`, `PEqNP`, `PNeNP`, `PolyTimeReducible`,
`NPComplete`, `complement`, `InCoNP`, `NPEqCoNP`, the language `CnfSat`, and
the earlier theorems this file uses (`inP_complement`, `inP_inf`, `inP_sup`,
`inP_of_reducible`, `inNP_strict`, `reduction_length`, `lenLe_computable`,
`Universal.transducerComputable`, `compComputableInPolyTime`,
`cnfSat_npComplete`, the `CoNP.lean` equivalences) were audited earlier. I
did not re-audit them; I confirmed that this file uses those same constants.

## Plain-language summary

The polynomial hierarchy is a tower of classes built on top of P: level 1 is
NP, and each further level allows one more alternation of "there is a short
string such that" and "for all short strings". The file defines this tower
for the repository's P and NP and proves the classical fact that the whole
tower falls down to P if P = NP. The kernel accepted the file. What a human
has to judge is whether the tower defined here is the polynomial hierarchy,
whether level 1 is really NP, whether any theorem quietly claims a collapse
or a separation, and whether the way pairs of strings are written as one
string can distort anything.

Outcome: **the theorems are as claimed and I found no flaw in them.**

- **It is the polynomial hierarchy, in its form with bounded quantifiers.**
  The recursion "`Σ_(k+1)` = one bounded existential quantifier over a
  language of `Π_k`" is the standard quantifier characterisation. The file
  proves (`sigmaP_iff_alt`, both directions, every `k`) that level `k` is
  exactly the class of languages `{x | ∃y₁ ∀y₂ ∃y₃ … R}` with `k`
  alternating quantifiers over strings of length at most `q(|x|)` and `R` in
  P. The definition by oracle machines is not formalized: that the two
  definitions agree is a theorem of the literature, not of this
  repository. The documents say that oracle machines are not formalized;
  they do not say in so many words that the equivalence is therefore taken
  on trust (D3).
- **Level 1 is NP**, in both directions and without hypothesis. The witness
  and its bound are literally the same on both sides.
- **Nothing is collapsed or separated.** Every collapse theorem is an
  implication from a hypothesis in its statement. No theorem has `NPEqCoNP`
  as a hypothesis and `PEqNP` as a conclusion. In each of the equivalences
  both directions are known theorems; none hides an open problem.
- **The pair code cannot distort anything.** The classes are defined with
  the encoder only. The lenient decoder occurs in no definition of a class,
  only in auxiliary languages inside proofs, and those are proved to be in
  P as languages of all bitstrings.
- **No level is empty or everything**; "some language is outside the
  hierarchy" is a counting argument only.

There is no defect of high or medium severity. Points a reader should know
(section 10):

1. The README lists the module but says nothing about what it proves (D1).
2. The equivalence with the oracle-machine definition rests on the
   literature; say so (D3).
3. In the alternating form, a tuple is a left-nested pair code in which the
   input `x` takes `2^k · |x|` bits. That is a constant factor at each
   level, but it is the reason why the statement is level by level (D4).
4. The helper `PH.lenLang` has the same short name as an older constant.
   This affects no statement, but makes the file's compilation depend on an
   import being private (D6).
5. "A hierarchy that uses another pair code at every level is not
   formalized" is true of the repository; the statement follows from a
   theorem of the file by a ten-line induction, which I checked in scratch
   (D7).

This is classical material. It says nothing about whether P = NP.

## Verification level

| Item | Level |
| --- | --- |
| The 157 theorems of `PolyHierarchy.lean` | kernel-checked (recompiled by me in about 8 s; output byte-identical to the stored evidence) |
| That `SigmaP`, `PiP`, `InPH` are the polynomial hierarchy in its bounded-quantifier form, and that the statements match the prose | independently reviewed written judgement (this report), resting on `sigmaP_iff_alt` (kernel-checked in the file) and on the scratch checks below |
| Equivalence of that form with the definition by oracle machines | **not formalized anywhere**; a theorem of the literature (Stockmeyer 1976, Wrathall 1976) |
| 8 definitional unfoldings (`SigmaP 0 = InP`, `SigmaP (k+1) = PH.ExP (PH.Co (SigmaP k))`, `PH.Co (SigmaP k) = PiP k`, levels 1 and 2 written out with `InP` only, …) and 11 headline theorems restated with fully qualified names | kernel-checked in scratch (`rfl` / `exact`); not in the repository |
| 29 statements about concrete strings: values of `PH.pairCode`, `PH.unpair`, `PH.isCode`, `PH.fstOf`, `PH.mapFst`, `PH.assoc`, collisions of the decoder | kernel-checked in scratch (`decide`) |
| A Boolean evaluator `altB` with `altB r N k e w = true ↔ PH.Alt {w \| r w = true} N k e w`, and 9 hand-built instances of `PH.Alt` | kernel-checked in scratch (`propext`, `Quot.sound`; three instances by `decide +kernel`) |
| `sigmaC_iff`: a hierarchy defined with another pair code at every level has the same levels, if the code is translated into `PH.pairCode` and back by polynomial-time maps; instance for the reversed code | kernel-checked in scratch (`propext`, `Classical.choice`, `Quot.sound`); not in the repository |
| 7 corollaries re-derived (the P = NP collapse as the case `k = 0` of `sigmaP_collapse`, the `CnfSat` equivalence as a composition, the converse of `inPH_iff_sigmaP_of_piP_subset`, `PNeNP ↔ Σ_1 ⊄ Σ_0`, …) | kernel-checked in scratch |
| Decoder, recogniser, auxiliary maps and five transducer tables against my own implementations on all 131 071 bitstrings of length ≤ 16 and all 65 025 pairs with components of length ≤ 7; `altB` against brute force in 288 cases, each with both kinds of first quantifier | numerical exploration by `#eval`, not proof (the general statements are kernel-checked in the file) |
| My re-derivations (sections 2, 3, 7) | informal arguments; the formal counterparts are named there |
| Attributions | bibliographic data of the three papers checked against public records; two points from memory only (section 10) |

I read the whole file once: the header, all 24 definitions, all 157
statements and the proofs, most of which are short. I did not verify tactic
steps; that is the kernel's job.

Scratch files (outside the repository, session-local, not kept): `S1.lean`
(statements), `S2*.lean` (name resolution, module constants), `S3.lean`
(pair code), `S4.lean` (`altB`, `sigmaC_iff`, corollaries), `S5.lean`
(direction listing), `S6.lean` (exploration of `Alt`). The essential
contents are reproduced below.

## 1. Exact statements

Printed by `#print` / `#check` with full names in a scratch file importing
the whole library (implicit binders such as `{k : ℕ}`, `{L : Language Bool}`
are omitted below; the recursive definitions are shown by their equations):

```lean
def PH.pairCode : List Bool → List Bool → List Bool :=
  fun x y => List.flatMap (fun b => [true, b]) x ++ false :: y
def PH.unpair : List Bool → List Bool × List Bool      -- structural recursion:
  -- [] ↦ ([], [])   false :: r ↦ ([], r)   [true] ↦ ([], [])
  -- true :: b :: r ↦ (b :: (unpair r).1, (unpair r).2)
def PH.ExP : (Language Bool → Prop) → Language Bool → Prop := fun C L =>
  ∃ B p, C B ∧ ∀ x, x ∈ L ↔ ∃ y, y.length ≤ Polynomial.eval x.length p ∧ PH.pairCode x y ∈ B
def PH.Co : (Language Bool → Prop) → Language Bool → Prop := fun C L => C (complement L)
def SigmaP : ℕ → Language Bool → Prop          -- 0 ↦ InP;  k + 1 ↦ PH.ExP (PH.Co (SigmaP k))
def PiP  : ℕ → Language Bool → Prop := fun k L => SigmaP k (complement L)
def InPH : Language Bool → Prop := fun L => ∃ k, SigmaP k L
def PH.Alt (R : Language Bool) (N : ℕ) : ℕ → Bool → List Bool → Prop
  -- 0, _, w ↦ w ∈ R
  -- k + 1, true,  w ↦ ∃ y, y.length ≤ N ∧ Alt R N k false (pairCode w y)
  -- k + 1, false, w ↦ ∀ y, y.length ≤ N → Alt R N k true (pairCode w y)

PH.unpair_pairCode    : ∀ x y, PH.unpair (PH.pairCode x y) = (x, y)
PH.pairCode_injective : PH.pairCode x y = PH.pairCode x' y' → x = x' ∧ y = y'
PH.pairCode_length    : (PH.pairCode x y).length = 2 * x.length + 1 + y.length
PH.pairCode_or_open   : ∀ w, (∃ x y, w = PH.pairCode x y) ∨
  (∃ x, w = List.flatMap (fun b => [true, b]) x) ∨ ∃ x, w = List.flatMap (fun b => [true, b]) x ++ [true]
PH.pairCode_computable : Nonempty (TM2ComputableInPolyTime encodePair encodeBits fun q => PH.pairCode q.1 q.2)
PH.unpair_computable   : Nonempty (TM2ComputableInPolyTime encodeBits encodePair PH.unpair)
PH.ofBit_unpair : ∀ w, Universal.trRun LTSAux.ofBitδ (fun x => []) none w = encodePair (PH.unpair w)
PH.exP_inP_imp_inNP : PH.ExP InP L → InNP L
PH.inNP_imp_exP_inP : InNP L → PH.ExP InP L

sigmaP_zero    : ∀ L, SigmaP 0 L ↔ InP L
piP_zero       : ∀ L, PiP 0 L ↔ InP L
sigmaP_one_iff : ∀ L, SigmaP 1 L ↔ InNP L
piP_one_iff    : ∀ L, PiP 1 L ↔ InCoNP L
sigmaP_two_iff : ∀ L, SigmaP 2 L ↔ ∃ B p, InCoNP B ∧
  ∀ x, x ∈ L ↔ ∃ y, y.length ≤ Polynomial.eval x.length p ∧ PH.pairCode x y ∈ B

sigmaP_subset_inP_of_pEqNP : PEqNP → ∀ (k : ℕ) (L : Language Bool), SigmaP k L → InP L
piP_subset_inP_of_pEqNP    : PEqNP → ∀ (k : ℕ) (L : Language Bool), PiP k L → InP L
inPH_subset_inP_of_pEqNP   : PEqNP → ∀ L, InPH L → InP L
pEqNP_iff_inPH_subset_inP  : PEqNP ↔ ∀ L, InPH L → InP L
pNeNP_of_sigmaP_not_inP    : (∃ k L, SigmaP k L ∧ ¬InP L) → PNeNP
inPH_subset_inP_iff_inP_cnfSat : (∀ L, InPH L → InP L) ↔ InP CnfSat
sigmaP_collapse : (∀ L, SigmaP (k + 1) L → SigmaP k L) → ∀ m L, SigmaP (k + m) L → SigmaP k L

sigmaP_of_reducible   : ∀ (k : ℕ) {A B}, PolyTimeReducible A B → SigmaP k B → SigmaP k A
piP_of_reducible      : ∀ (k : ℕ) {A B}, PolyTimeReducible A B → PiP k B → PiP k A
sigmaP_succ_of_sigmaP : SigmaP k L → SigmaP (k + 1) L
sigmaP_succ_of_piP    : PiP k L → SigmaP (k + 1) L
piP_succ_of_sigmaP    : SigmaP k L → PiP (k + 1) L
piP_succ_of_piP       : PiP k L → PiP (k + 1) L
sigmaP_mono           : k ≤ m → SigmaP k L → SigmaP m L
sigmaP_succ_strict    : SigmaP (k + 1) L → ∃ B p, PiP k B ∧
  (∀ x, x ∈ L ↔ ∃ y, y.length ≤ Polynomial.eval x.length p ∧ PH.pairCode x y ∈ B) ∧
  (∀ x y, PH.pairCode x y ∈ B → y.length ≤ Polynomial.eval x.length p) ∧ ∀ w ∈ B, ∃ x y, w = PH.pairCode x y

sigmaP_iff_alt : ∀ (k : ℕ) (L : Language Bool), SigmaP k L ↔
  ∃ R q, InP R ∧ ∀ x, x ∈ L ↔ PH.Alt R (Polynomial.eval x.length q) k true x
piP_iff_alt    : ∀ (k : ℕ) (L : Language Bool), PiP k L ↔
  ∃ R q, InP R ∧ ∀ x, x ∈ L ↔ PH.Alt R (Polynomial.eval x.length q) k false x
sigmaP_two_iff_exists_forall : ∀ L, SigmaP 2 L ↔ ∃ R p q, InP R ∧ ∀ x, x ∈ L ↔
  ∃ y, y.length ≤ Polynomial.eval x.length p ∧
    ∀ z, z.length ≤ Polynomial.eval x.length q → PH.pairCode (PH.pairCode x y) z ∈ R

exP_sigmaP_succ : PH.ExP (SigmaP (k + 1)) L → SigmaP (k + 1) L
inPH_iff_sigmaP_of_piP_subset : (∀ L, PiP (k + 1) L → SigmaP (k + 1) L) → ∀ L, InPH L ↔ SigmaP (k + 1) L
inPH_iff_inNP_of_npEqCoNP     : NPEqCoNP → ∀ L, InPH L ↔ InNP L
npEqCoNP_iff_inPH_subset_inNP : NPEqCoNP ↔ ∀ L, InPH L → InNP L
sigmaP_succ_iff_of_recode : ∀ (k : ℕ) {c : List Bool → List Bool → List Bool} {t t' : List Bool → List Bool},
  Nonempty (TM2ComputableInPolyTime encodeBits encodeBits t) →
  Nonempty (TM2ComputableInPolyTime encodeBits encodeBits t') →
  (∀ x y, t (c x y) = PH.pairCode x y) → (∀ x y, t' (PH.pairCode x y) = c x y) → ∀ L,
  SigmaP (k + 1) L ↔ ∃ B p, PiP k B ∧ ∀ x, x ∈ L ↔ ∃ y, y.length ≤ Polynomial.eval x.length p ∧ c x y ∈ B

countable_inPH : {L | InPH L}.Countable          exists_not_inPH : ∃ L, ¬InPH L
exists_not_sigmaP : ∀ k, ∃ L, ¬SigmaP k L        exists_not_piP : ∀ k, ∃ L, ¬PiP k L
sigmaP_empty : ∀ k, SigmaP k 0    sigmaP_univ : ∀ k, SigmaP k ⊤    piP_empty, piP_univ likewise
```

The headline theorems have no hypotheses other than those shown. `InP`,
`InNP`, `PEqNP`, `PNeNP`, `PolyTimeReducible`, `NPComplete`, `complement`,
`InCoNP`, `NPEqCoNP`, `CnfSat`, `encodeBits`, `encodePair` print as the
definitions of `Statement.lean`, `Composition.lean`, `Complement.lean`,
`Closure.lean`, `CoNP.lean` and `CnfSat.lean`. I restated eleven headline
theorems in a scratch file without any `open`, every name written in full
(`PvsNpCertificates.SigmaP 1 L ↔ PvsNpCertificates.InNP L`, and so on), and
each is closed by the repository's theorem.

Nothing is shadowed. A scratch program listed the constants that the module
adds to the environment: 157 theorems and 24 definitions, all under
`PvsNpCertificates` or `PvsNpCertificates.PH`, no axiom and no opaque
constant. No constant named `InP`, `InNP`, `PEqNP`, `PNeNP`, `InCoNP`,
`NPEqCoNP`, `complement`, `PolyTimeReducible`, `NPComplete`, `NPHard`,
`CnfSat`, `encodeBits`, `encodePair` or `Language` exists in the namespace
`PvsNpCertificates.PH`. One short name occurs twice in the library,
`lenLang`; it appears in no headline statement (D6).

## 2. Is this the polynomial hierarchy?

### (a) The recursion

Unfolded (kernel-checked `rfl` in scratch):

```
SigmaP 0 L       =  InP L
SigmaP (k+1) L   =  ∃ B p, PiP k B ∧ ∀ x, (x ∈ L ↔ ∃ y, |y| ≤ p(|x|) ∧ pairCode x y ∈ B)
PiP k L          =  SigmaP k Lᶜ
InPH L           =  ∃ k, SigmaP k L
```

So `Σ_0` is P, `Σ_(k+1)` consists of the languages obtained from a language
of `Π_k` by one existential quantifier over a witness of length at most a
polynomial in `|x|`, `Π_k` is the class of complements, and the hierarchy is
the union. This is the usual "`Σ_(k+1) = ∃ · Π_k`" form. Its features,
compared with textbook presentations:

- **Bound.** "Length at most `p(|x|)`", with `p : Polynomial ℕ`. Some
  textbooks ask for length exactly `p(|x|)`; the two are equivalent by
  padding. Polynomials with natural coefficients are monotone and dominate
  every polynomial bound.
- **Where the bound applies.** In the quantifier only, exactly as in
  `InNP`. `B` is an arbitrary language of `Π_k`; it may contain codes with
  an over-long second component and strings that are not codes. Those are
  never tested, and `sigmaP_succ_strict` shows that they can be removed.
- **Bounds of the inner levels.** `B` is a language of bitstrings; its own
  quantifiers are bounded by polynomials in the length of the code
  `pairCode x y`, which is `2|x| + 1 + |y|`, hence polynomial in `|x|`.
- **The pair.** Instance and witness are given to `B` as one string,
  `pairCode x y`. Only the encoder occurs in the definition.

There are two textbook definitions.

1. *Alternating bounded quantifiers over a polynomial-time predicate.* The
   file proves the equivalence with its recursion: `sigmaP_iff_alt`, for
   every `k`, in both directions, without hypothesis. See (b) and (c).
2. *Oracle machines* (`Σ_(k+1)` is NP with an oracle from `Σ_k`; to my
   knowledge the original definition, see section 10). Not formalized; the
   repository has no oracle machines. See (d).

### (b) What `PH.Alt` states

`PH.Alt R N k e w` is defined by recursion on `k`:

- `k = 0`: `w ∈ R`;
- `k + 1`, `e = true`: there is `y` with `|y| ≤ N` such that
  `Alt R N k false (pairCode w y)`;
- `k + 1`, `e = false`: for all `y` with `|y| ≤ N`,
  `Alt R N k true (pairCode w y)`.

So `Alt R N k true x` says

    ∃y₁ ∀y₂ ∃y₃ … Q y_k  (each of length ≤ N):   ⟨…⟨⟨x, y₁⟩, y₂⟩…, y_k⟩ ∈ R

and with `false` the first quantifier is universal. Exactly:

- **Nesting.** Each quantified string is attached as the *second* component
  of a new pair whose first component is everything so far:
  `pairCode (pairCode (pairCode x y₁) y₂) y₃` for `k = 3`. The input `x` is
  innermost. Since `pairCode` doubles its first component, the code has
  length `2^k |x| + Σ_i 2^(k-i) (|y_i| + 1)`; `x` takes `2^k |x|` bits. For
  each fixed `k` this is a constant factor, so "polynomial time in the
  length of the code" and "polynomial time in the lengths of the
  components" are the same thing. A statement uniform in `k` could not use
  this code; the file makes none.
- **Bound.** One number `N` for all `k` quantifiers, "at most". In
  `sigmaP_iff_alt` it is `q(|x|)` for the *original* `x`, not for the
  growing string.
- **Innermost predicate.** `R : Language Bool` with `InP R`: a language of
  P, tested on the nested code only. `R` and `q` are chosen once per
  language.

`sigmaP_iff_alt` therefore says: `L` is in `Σ_k` exactly when there are a
language `R` of P and a polynomial `q` with
`x ∈ L ↔ ∃y₁ ∀y₂ … (|y_i| ≤ q(|x|)) ⟨…⟨x, y₁⟩…, y_k⟩ ∈ R`. This is the
textbook definition by alternating quantifiers, with the tuple written as a
nested pair code and one common bound. Separate bounds for the individual
quantifiers are proved equivalent for `k = 2` only
(`sigmaP_two_iff_exists_forall`); the form with a common bound is itself a
standard definition, so nothing is lost. The translation between "a
language of P on nested codes" and "a polynomial-time predicate on tuples"
for some other tuple code is not formalized; the documents say "for tuples
written as nested pair codes".

### (c) The link, re-derived

*From quantifiers to the recursion* (`sigmaP_altLang`). Claim, by induction
on `k`, for `R` in P and a polynomial-time map `g` that does not lengthen:
`{w | Alt R (q(|g w|)) k true w}` is in `Σ_k`. Step: the language is
`{w | ∃y, |y| ≤ q(|g w|) ∧ Alt R (q(|g w|)) k false ⟨w, y⟩}`. Let `B` be the
set of strings `v` with `Alt R (q(|g (fst v)|)) k false v` and
`|snd v| ≤ q(|g (fst v)|)`. The first condition is the complement of
`{v | Alt Rᶜ (q(|g (fst v)|)) k true v}` (negation swaps the quantifiers
and complements `R`, `PH.alt_not`), which is in `Σ_k` by induction for `Rᶜ`
and `g ∘ fst`; the second is in P. So `B` is in `Π_k`, and `w ∈ L` iff some
`y` with `|y| ≤ q(|w|)` has `⟨w, y⟩ ∈ B`. The map `g` is needed because the
inner bounds must remain `q` of the length of the original input, which at
depth `j` is the `j`-fold first component.

*From the recursion to quantifiers* (`sigmaP_alt_aux`). Claim, by induction
on `k`: for `L` in `Σ_k` and a polynomial `m` there are `R` in P and `q₀`
such that `w ∈ L ↔ Alt R N k true w` whenever `|w| ≤ m(n)` and `N ≥ q₀(n)`.
Step: `L` is given by `B` in `Π_k` and `p`. A code `⟨w, y⟩` with
`|y| ≤ p(|w|)` has length at most `2 m(n) + 1 + p(m(n))`; apply the
induction hypothesis to `Bᶜ` with that polynomial, getting `R'`, `q₀'`. For
`N ≥ q₀'(n) + p(m(n))`: `w ∈ L` iff `∃y, |y| ≤ p(|w|) ∧ Alt R'ᶜ N k false
⟨w, y⟩`. The condition `|y| ≤ p(|w|)` is a condition on the string `⟨w, y⟩`
to which the remaining `k` strings are attached, so it can be moved into
`R` (`PH.alt_inf_lift`, with `PH.lift k`, which reads the `k`-fold first
component); the quantifier bound becomes the common `N`. With `m = X`,
`n = |x|`, `N = q₀(|x|)` this is `sigmaP_iff_alt`.

Both arguments are the standard ones. I found no gap.

### (d) The oracle form

Not formalized. The header says "The definition by oracle machines, the
classes `Δ_k` and alternating machines are not formalized"; PROGRESS and
GUIDE say the same. What none of them says outright is the consequence:
the claim "these are the classes that the oracle-machine definition gives"
rests on the theorem that the oracle definition and the quantifier
definition give the same classes, which is taken from the literature. Several
textbooks take the quantifier form as the definition, so this is a matter of
saying it, not a flaw (D3).

### (e) Hand-built instances of `PH.Alt` (kernel-checked in scratch)

With `altB`, a Boolean evaluator that enumerates the strings of length at
most `N`, and `altB_iff : altB r N k e w = true ↔ PH.Alt {w | r w = true} N
k e w`:

| Predicate on the nested code | Statement | Value |
| --- | --- | --- |
| `⟨⟨x, y⟩, z⟩ ↦ y = z` | `Alt … 1 2 true [true]` (∃y ∀z, bound 1) | false |
| same | `Alt … 1 2 false [true]` (∀y ∃z) | true |
| same | `Alt … 0 2 true [true]` (only the empty string) | true |
| `⟨x, y⟩ ↦ 2 ≤ \|y\|` | `Alt … 1 1 true []` | false |
| same | `Alt … 2 1 true []` | true |
| complement of it | `Alt … 1 1 false []` (∀y, bound 1) | true |
| `⟨⟨⟨x, y⟩, z⟩, u⟩ ↦ u = z ∧ y = x` | `Alt … 1 3 true [true, false]` | false |
| same | `Alt … 1 3 true [true]` | true |
| same | `Alt … 2 3 true [true, false]` | true |

These pin down that `true` starts with an existential quantifier, that the
bound limits both kinds of quantifier, and that `x` is the innermost
component (the statement for the last predicate holds exactly when
`|x| ≤ N`).

Exploration by `#eval` (not proof): `altB` against a direct evaluation of
`∃y ∀z r(x, y, z)` and `∀y ∃z r(x, y, z)`, decoding with my own decoder,
for 5 predicates, all `x` of length ≤ 3 and `N ≤ 2`: 225 cases each, no
mismatch; the two orders differ in 63 cases, so the test can tell them
apart. Three quantifiers, 3 predicates, `|x| ≤ 2`, `N ≤ 2`: 63 cases for
each first quantifier, no mismatch.

## 3. `sigmaP_one_iff`

`SigmaP 1 L` is, by `rfl`,
`∃ B p, InP Bᶜ ∧ ∀ x, (x ∈ L ↔ ∃ y, |y| ≤ p(|x|) ∧ pairCode x y ∈ B)`.
The proof is `(exP_congr inP_complement_iff L).trans (exP_inP_iff_inNP L)`.

- *To NP* (`PH.exP_inP_imp_inNP`). `B` is in P (complement), with decider
  `d`. Verifier `V (x, c) := d (pairCode x c)`, the same polynomial `p`.
  `V` is polynomial-time: compute the pair code from the tagged pair (M1),
  then run `d`. `x ∈ L ↔ ∃ c, |c| ≤ p(|x|) ∧ V (x, c) = true` holds with
  the same witness.
- *From NP* (`PH.inNP_imp_exP_inP`). Given a verifier `V` and `p`, let
  `B := {w | V (unpair w) = true}`. It is in P: decode (M2), then run `V`.
  `pairCode x y ∈ B ↔ V (x, y) = true` by `unpair_pairCode`. Same `p`, same
  witness.

Both directions are proved; the theorem has no hypothesis.

**The bound.** A verifier-style definition bounds `|c| ≤ p(|x|)`; `ExP`
bounds `|y| ≤ p(|x|)`. In both the bound is in the quantifier only, the
polynomial is evaluated at the length of the same `x`, and the two
quantifiers range over the same set of strings. So nothing has to be
enforced in either direction, and nothing is: the verifier may accept
over-long certificates, `B` may contain codes with an over-long second
component, and neither is ever asked. This is correct. (The strict forms
are needed elsewhere, where a bound changes: `sigmaP_of_reducible`, the
union in `sigmaP_inf_sup`, the merging of quantifiers.)

**Soundness.** I tried to find `x ∉ L` with an accepted certificate within
the bound. There is none: `V (x, c) = true` means `pairCode x c ∈ B`, and
with `|c| ≤ p(|x|)` that is the right-hand side of the defining equivalence
of `L`. The code is injective, so no two pairs share a code.

**Machine facts used** (from the source; the module system does not export
proof terms to a plain importer, so I could not list dependencies
mechanically):

- `PH.pairCode_computable` (M1): the table `LTSAux.toBitδ` on the generic
  transducer machine `Universal.transducerComputable`, correct on every
  tagged pair (`LTSAux.toBit_eq`);
- `PH.unpair_computable` (M2): the table `LTSAux.ofBitδ`, correct on
  **every** bitstring (`PH.ofBit_unpair`, proved in this file);
- composition of polynomial-time machines (`compComputableInPolyTime`,
  through `LTSRone.ptComp`), twice;
- closure of P under complement (`inP_complement`, through
  `inP_complement_iff`).

`LTSRone.ptReenc` only renames the output encoding (same strings). No
Turing machine is defined in the file: no `FinTM2`, `TM2.Stmt` or
`outputsFun` occurs in it.

## 4. Direction check

A scratch program printed every theorem of the module whose statement
mentions `PEqNP`, `PNeNP` or `NPEqCoNP`. There are 14:

| Theorem | Shape |
| --- | --- |
| `sigmaP_subset_inP_of_pEqNP`, `piP_subset_inP_of_pEqNP`, `inPH_subset_inP_of_pEqNP` | `PEqNP → (level ⊆ P)` |
| `sigmaP_iff_inP_of_pEqNP`, `piP_iff_inP_of_pEqNP`, `inPH_iff_inP_of_pEqNP` | `PEqNP → (level = P)` |
| `pEqNP_iff_inPH_subset_inP`, `pEqNP_iff_inPH_iff_inP` | `PEqNP ↔ (PH ⊆ P)`, `PEqNP ↔ (PH = P)` |
| `pNeNP_of_sigmaP_not_inP`, `pNeNP_of_piP_not_inP`, `pNeNP_of_inPH_not_inP` | `(∃ language in a level, not in P) → PNeNP` |
| `inPH_iff_inNP_of_npEqCoNP` | `NPEqCoNP → (PH = NP)` |
| `npEqCoNP_iff_inPH_subset_inNP` | `NPEqCoNP ↔ (PH ⊆ NP)` |
| `not_npEqCoNP_of_inPH_not_inNP` | `(∃ language in PH, not in NP) → ¬NPEqCoNP` |

The other collapse theorems have an inclusion between levels, or membership
of an NP-complete language in P or coNP, as hypothesis: `sigmaP_collapse`,
`inPH_iff_sigmaP_of_collapse`, `sigmaP_iff_piP_of_collapse`,
`sigmaP_succ_subset_of_piP_subset`, `inPH_iff_sigmaP_of_piP_subset`,
`inPH_iff_inNP_of_npComplete_inCoNP`, `inPH_iff_inNP_of_inNP_compl_cnfSat`.

Findings:

- **No unconditional collapse, no separation between levels.** The 13
  statements without any binder are six machine facts, `PH.inP_codes`,
  `countable_inPH`, `exists_not_inPH` and the equivalences
  `pEqNP_iff_inPH_subset_inP`, `pEqNP_iff_inPH_iff_inP`,
  `npEqCoNP_iff_inPH_subset_inNP`, `inPH_subset_inP_iff_inP_cnfSat`.
- **No converse of "P = NP implies NP = coNP".** No theorem has `NPEqCoNP`
  (or an equivalent: `PH ⊆ NP`, an NP-complete language in coNP) as a
  hypothesis and `PEqNP` (or `PH ⊆ P`, or `InP CnfSat`) as a conclusion.
  Combining the two equivalences gives only `PH ⊆ P → PH ⊆ NP`, that is,
  the known direction.
- **Every `↔`.** 56 statements contain `↔`. Those that relate open
  statements, and the general collapse for comparison:
  - `pEqNP_iff_inPH_subset_inP`: `←` because NP is in the hierarchy
    (`inPH_of_inNP`). Both directions are theorems.
  - `npEqCoNP_iff_inPH_subset_inNP`: `→` is the collapse to NP (needs the
    merging of quantifiers); `←` because coNP is in the hierarchy
    (`inPH_of_inCoNP`), so `PH ⊆ NP` gives `coNP ⊆ NP`, which is `NPEqCoNP`
    by `npEqCoNP_iff_coNP_subset_np`. Both are theorems.
  - `inPH_subset_inP_iff_inP_cnfSat` and
    `inPH_subset_inP_iff_of_npComplete`: both sides are forms of P = NP;
    the proof composes `pEqNP_iff_inPH_subset_inP` with
    `pEqNP_iff_npComplete_inP` (re-derived in scratch in one line).
  - `piP_subset_sigmaP_iff`: `Π_k ⊆ Σ_k ↔ Σ_k ⊆ Π_k`, by complementation.
  - `sigmaP_collapse` is an implication: if `Σ_(k+1) ⊆ Σ_k` then
    `Σ_(k+m) ⊆ Σ_k` for all `m`. A three-line induction that uses only that
    `ExP` is monotone. For `k = 0` it is the P = NP collapse (kernel-checked
    in scratch: `sigmaP_subset_inP_of_pEqNP` follows from it and
    `sigmaP_one_iff`).
  The remaining equivalences are characterisations (`sigmaP_one_iff`,
  `sigmaP_iff_alt`, the recoding theorems, …) or lemmas about the code.
- **True for a trivial reason?** Fourteen theorems are `rfl` or `Iff.rfl`
  (`pairCode_nil`, `pairCode_cons`, `mem_preimage`, `complement_preimage`,
  `mem_exLang`, `sigmaP_zero`, `sigmaP_succ`, `sigmaP_succ_iff`, the six
  `alt_*` unfoldings), and more than fifty others are one- or two-line
  term proofs from earlier theorems (mirror images for `Π`, special cases,
  contrapositives, packaging). The documents present none of them as
  substantive: the contrapositives are called contrapositives, the `CnfSat`
  form is given as a remark, and `exists_not_inPH` is called a counting
  argument. The statements with real content are `sigmaP_one_iff` (machine
  facts M1, M2), the collapse (induction), `sigmaP_of_reducible` (needs the
  strict form), `exP_sigmaP_succ` (merging), and `sigmaP_iff_alt`.

## 5. Vacuity

- Not empty: `sigmaP_empty`, `sigmaP_univ`, `piP_empty`, `piP_univ` (every
  level contains P, `sigmaP_of_inP`, `piP_of_inP`).
- Not everything: `exists_not_sigmaP k`, `exists_not_piP k`,
  `exists_not_inPH`.
- **`exists_not_inPH` is a counting argument only.** `countable_inPH`: each
  level is countable (`countable_inP`; `ExP` of a countable class is
  countable because a language of it is determined by a language of the
  class and a polynomial; complementation is injective), and a countable
  union is countable. Then Cantor's argument (`NotAllInP.exists_not_mem_range`)
  gives a language outside. No language is exhibited, and nothing is said
  about any decidable language. The documents say so.
- Not degenerate the other way either: by `sigmaP_one_iff` level 1 is
  exactly NP, and by `sigmaP_iff_alt` level `k` is exactly the
  `k`-quantifier class, whose collapse is open. No level is trivially equal
  to a lower one unless a statement equivalent to an open problem holds.

## 6. The pair code

`pairCode x y` writes each bit `b` of `x` as `true, b`, then `false`, then
`y` unchanged. `unpair` reads flag/bit pairs until a `false` in flag
position; what follows is the second component.

Kernel-checked in scratch by `decide` (29 statements), among them:

```lean
PH.pairCode [true, false] [false, true] = [true, true, true, false, false, false, true]
PH.unpair [true, true, true, false, false, false, true] = ([true, false], [false, true])
PH.unpair [] = ([], [])     PH.unpair [true] = ([], [])     PH.unpair [false] = ([], [])
PH.unpair [true, true] = ([true], [])   PH.unpair [true, true, true] = ([true], [])
PH.unpair [true, true, false] = ([true], [])
PH.isCode [true, false, true, false] = false     -- a `false` in a bit position does not terminate
PH.pairCode (PH.unpair [true, true]).1 (PH.unpair [true, true]).2 = [true, true, false]
PH.assoc (PH.pairCode [true] (PH.pairCode [false] [true, true]))
  = PH.pairCode (PH.pairCode [true] [false]) [true, true]
PH.assoc (PH.pairCode [true] [true, false]) = PH.pairCode (PH.pairCode [true] [false]) []
PH.pairCode (PH.pairCode [true] [false]) [true]
  = [true, true, true, true, true, false, true, false, false, true]
```

- **Decode after encode**: `PH.unpair_pairCode`, for all `x`, `y`; hence
  the encoder is injective (`PH.pairCode_injective`).
- **Total decoder, not injective.** Every string is a code, or flagged bits
  without terminator, or such a string plus one `true`
  (`PH.pairCode_or_open`). The last two kinds decode to `(x, [])`, like the
  code of `(x, [])`. So each pair `(x, [])` has three preimages and every
  other pair exactly one. Exploration confirmed this on all 8191 strings of
  length ≤ 12 (8001 codes, 190 others). The number of codes of length `n`
  is `2^n - 2^(n/2)` (integer division) for `n ≤ 16`: 0, 1, 2, 6, 12, 28,
  …, 65 280.
- **Does any theorem silently depend on well-formedness? No.**
  1. No definition of a class mentions `unpair`: `ExP`, `SigmaP`, `PiP`,
     `InPH` and `Alt` use `pairCode` only. Which languages are in a level
     cannot depend on how ill-formed strings are decoded.
  2. `unpair` occurs in auxiliary languages and maps inside proofs
     (`fstOf`, `mapFst`, `assoc`, `lenLang`, `verLang`, `lift`). Each is
     defined on all bitstrings, and each machine fact is proved for all
     bitstrings: `PH.ofBit_unpair`, `PH.pc_run`, `PH.as_run` are stated
     `∀ w`, `PH.fst_run` for all pairs. This matters, because a language
     `B` of `Π_k` must have its complement in `Σ_k` as a language of all
     strings, non-codes included.
  3. The only hypotheses restricted to codes are `h`, `h'` of
     `PH.exP_iff_of_recode` ("the maps need only be correct on codes"),
     stated openly, and sufficient because only codes are tested.

Exploration by `#eval` with my own implementations (an index-based encoder,
an array-based decoder, a recogniser "some even position holds `false` and
all earlier even positions hold `true`", my own reassociation); not proof:

- all 131 071 bitstrings of length ≤ 16: `PH.unpair`, `PH.isCode`,
  `PH.fstOf`, `PH.mapFst List.reverse`, `PH.assoc` equal mine; the runs of
  the tables `LTSAux.ofBitδ`, `PH.pcδ`, `PH.asδ` equal `encodePair` of my
  decoding, my verdict and my reassociation; re-encoding the decoding gives
  the string back exactly on codes; `2 |fst| + |snd| ≤ |w|`. Ten properties,
  no mismatch.
- all 65 025 pairs with both components of length ≤ 7: `PH.pairCode` equals
  mine, equals `LTS.encodeBitPair`, equals the run of `LTSAux.toBitδ` on the
  tagged pair; decoding returns the pair; the length formula; `PH.isCode`
  accepts; the run of `PH.fstδ` returns the first component. Seven
  properties, no mismatch.
- all 3375 triples with components of length ≤ 3:
  `assoc ⟨x, ⟨y, z⟩⟩ = ⟨⟨x, y⟩, z⟩`.

Not covered by the exploration: longer strings (covered by the theorems),
tuples with more than four components, and anything about running times
(the certificates `TM2ComputableInPolyTime` are kernel-checked and were not
re-examined).

## 7. The other arguments, re-derived

- **Collapse under P = NP.** Induction on `k`. `Σ_0 = P`. If `L` is in
  `Σ_(k+1)` through `B` and `p`, then `Bᶜ` is in `Σ_k ⊆ P` by induction,
  so `B` is in P, so `L` is in `ExP P = NP` (section 3), so in P by
  hypothesis. Uses nothing else. Matches the three-line proof term.
- **Closure under reductions.** `A ≤ B` by `r`, `B` in `Σ_(k+1)` through a
  *strict* `B'`, `p`. Take `B'' := {v | ⟨r (fst v), snd v⟩ ∈ B'}`; its
  complement reduces to `B'ᶜ` by the map `mapFst r`, defined on all
  strings, so it is in `Σ_k` by induction. New bound
  `p'(n) := p(n + c · time(n)) ≥ p(|r x|)` (`reduction_length`). If
  `|y| ≤ p(|r x|)` then `|y| ≤ p'(|x|)`. Conversely a witness with
  `|y| ≤ p'(|x|)` and `⟨r x, y⟩ ∈ B'` satisfies `|y| ≤ p(|r x|)` *because
  `B'` is strict*. Without the strict form the converse fails; this is the
  same gap as `inNP_strict` for NP, and the file closes it.
- **Inclusions.** `Π_k ⊆ Σ_(k+1)`: `B := {v | fst v ∈ L}`, bound 0, witness
  the empty string; `Bᶜ` reduces to `Lᶜ`. `Σ_k ⊆ Σ_(k+1)`: induction, base
  `P = Π_0 ⊆ Σ_1`, step by monotonicity of `ExP`. The other two by
  complement.
- **Merging two existential quantifiers.** `x ∈ L ↔ ∃y ⟨x, y⟩ ∈ B`, `B` in
  `Σ_(k+1)`, so `⟨x, y⟩ ∈ B ↔ ∃z ⟨⟨x, y⟩, z⟩ ∈ B'`. One witness
  `u = ⟨y, z⟩` and the language `{v | assoc v ∈ B'}`, where
  `assoc ⟨x, u⟩ = ⟨⟨x, fst u⟩, snd u⟩` for every `u`, code or not. Any `u`
  therefore yields witnesses `fst u`, `snd u`; their bounds are recovered
  from `B` cut with the length test and from strictness of `B'`. Correct,
  and correct for ill-formed `u`.
- **Collapse from `Π_(k+1) ⊆ Σ_(k+1)`.** `Σ_(k+2) = ExP Π_(k+1) ⊆
  ExP Σ_(k+1) ⊆ Σ_(k+1)` by merging; then `sigmaP_collapse`. Merging is
  available from level 1 on (for level 0 it would say NP ⊆ P), which is why
  the theorem is for `k ≥ 1`, as the documents say.

No circularity: the module is imported only by the root file; its imports
are `CoNP` and `LeftToSolveR1` (public) and `Mathlib.Tactic`. Nothing in the
NP-completeness chain depends on it, and `cnfSat_npComplete` is used only in
the two `CnfSat` corollaries.

## 8. Hole search

Text search of the file for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `#eval`, `partial`, `decreasing_by`,
`termination_by`, `import all`, `instance`, `class`, `attribute`, `private`,
`local`, `noncomputable`, `universe`, `variable`, `mutual`, `deriving`,
`csimp`, `irreducible`: no occurrence in code (`axiom` only in the 157
`#print axioms` lines; "instance" and "class" only in prose). The only
attribute is `@[expose] public section`. `decide` occurs as a tactic once,
on `2 * 0 + 0 ≤ 1` (in `unpair_length`), and as a Boolean function in
`inP_lenLang`. `open Turing Computability` and `open PH` are the only
`open`s. All recursive definitions are structural. The scratch program of
section 1 found no axiom and no opaque constant among the 241 constants
(including auxiliary ones) of the module.

## 9. Recompilation and axiom lines

```
cd formalization && ./lakew env lean PvsNpCertificates/PolyHierarchy.lean
```

Exit code 0, no warning, 157 output lines, byte-identical to
[`replay-PolyHierarchy.txt`](../../formalization/evidence/replay-PolyHierarchy.txt).
The file has 157 theorems and 157 `#print axioms` lines, one per theorem in
the order of the file, none missing and none duplicated; the replay tool's
name pattern matches all 157. 116 lines list
`[propext, Classical.choice, Quot.sound]`; 6 list `[propext, Quot.sound]`
(`PH.pairCode_length`, `PH.unpair_length`, `PH.flatMap_flag_length`,
`PH.flatMap_ne_pairCode`, `PH.mem_lift`, `PH.fstOf_length_le`); 1 lists
`[propext]` (`PH.pairCode_mem_preimage_fstOf`); 34 depend on no axiom (the
lemmas about the code, the transducer runs and the definitional
unfoldings). No other axiom. Every theorem named in PROGRESS, GUIDE,
LEAN_VERIFICATION and the header has a line. No check failed.

I did not run `lakew build` or the replay script (not permitted in this
review).

## 10. Documents

I compared every sentence of the PROGRESS section, the GUIDE row, the
LEAN_VERIFICATION entry and the header of the Lean file with the statements.
**I found no sentence that claims more than is proved.** In particular I
confirmed: the definitions as quoted; "about 2100 lines"; every theorem name
(all exist, with the stated content); "No new Turing machine is defined";
the state counts of the three new tables (`PH.fstδ` one, `PH.pcδ` three,
`PH.asδ` five); that M1 and M2 use `LTSAux.toBitδ` and `LTSAux.ofBitδ` of
`LeftToSolve.lean` and that M2 is proved correct on all bitstrings; where
the reused facts live (`Composition.lean`, `Closure.lean`,
`LeftToSolveR1.lean`, `CircuitSat.lean`, Mathlib's identity machine); the
description of the ill-formed strings; "the collapse from `Σ_k = Π_k` is
proved for `k ≥ 1` only"; "converses are proved only for the collapse to P
and to NP" (the converse of `inPH_iff_sigmaP_of_piP_subset` is easy,
kernel-checked in scratch, and not in the file); the remark that `Σ_0` and
`Σ_1` differ exactly when `PNeNP` (kernel-checked in scratch). The
LEAN_VERIFICATION entry lists ten names, all present, and the seven
theorems among them report exactly the three standard axioms.

### Attributions

"The hierarchy is due to Meyer and Stockmeyer (1972) and Stockmeyer (1976),
and its description by polynomially bounded quantifiers … to Stockmeyer
(1976) and Wrathall (1976)."

- Checked against public bibliographic records on 2026-12-25: A. R. Meyer
  and L. J. Stockmeyer, "The equivalence problem for regular expressions
  with squaring requires exponential space", 13th IEEE Symposium on
  Switching and Automata Theory, 1972, pp. 125–129, commonly cited as the
  paper that introduced the hierarchy
  ([Wikipedia, "Polynomial hierarchy"](https://en.wikipedia.org/wiki/Polynomial_hierarchy));
  L. J. Stockmeyer, "The polynomial-time hierarchy", Theoretical Computer
  Science 3(1), 1–22, October 1976
  ([TCS bibliography](https://ftp.math.utah.edu/pub/tex/bib/idx/tcs1975/3/1/1_22.html));
  C. Wrathall, "Complete sets and the polynomial-time hierarchy",
  Theoretical Computer Science 3(1), 23–33, 1976, whose abstract says that
  it characterises the classes of the hierarchy by polynomially bounded
  quantifiers
  ([record with abstract](https://lclem.github.io/bibliographer/articles/10.1016/0304-3975(76)90062-1)).
- **Not verified against the papers' text:** that Stockmeyer's 1976 paper
  also contains the quantifier characterisation (this is the usual joint
  attribution and agrees with my memory of the paper), and that the
  definition in the 1972 and 1976 papers is the one by oracle machines
  (likewise; the documents do not claim it, and my suggested wording avoids
  the word "original"). Some reference lists date the two 1976 papers 1977;
  the journal issue, volume 3 number 1, is dated October 1976.
- "If P = NP then the hierarchy collapses to P" carries no attribution
  beyond "classical"; that is accurate.

### Defects and suggested wording

No defect in the Lean statements. Replacement texts for D1 to D5 are in the
session file `replacements.json` handed to the coordinator.

**D1 (low; README).** The row "Composition, reductions, closure,
NP-completeness" lists `PolyHierarchy` among its modules, but its text does
not mention the hierarchy; the only structural consequence of P = NP it
names is "P = NP implies NP = coNP", and the last column has no caveat for
the hierarchy. Suggested: name the hierarchy in the row label; after
"unsatisfiability is coNP-complete" add

> the polynomial hierarchy is defined by polynomially bounded quantifiers
> (level 0 is P, level 1 is NP, and level `k` is the class given by `k`
> alternating bounded quantifiers over a language of P), every level is
> closed under reductions, if P = NP then every level is contained in P,
> and NP = coNP holds exactly when the hierarchy is contained in NP

and in the last column add

> whether the polynomial hierarchy collapses or is proper (every collapse
> result is an implication from a hypothesis such as P = NP); the
> equivalence of its quantifier definition with the definition by oracle
> machines

**D2 (informational; PROGRESS).** The status line can now read
"kernel-checked; independently audited" with a link to this report.

**D3 (low; PROGRESS, header).** "Not proved: … the definition by oracle
machines …" is accurate but leaves the consequence unsaid. Suggested:

> the definition by oracle machines (`Σ_(k+1)` as NP with an oracle from
> `Σ_k`), and so the equivalence of that definition with the one by bounded
> quantifiers used here, which is taken from the literature;

and the same sentence in the header's list "What is not proved".

**D4 (informational; PROGRESS).** "for tuples written as nested pair codes"
does not say how. Suggested addition: the code is
`⟨…⟨⟨x, y₁⟩, y₂⟩…, y_k⟩`, the first component innermost, so `x` takes
`2^k · |x|` bits, a constant factor at each level.

**D5 (informational; statements elsewhere).** None of these is wrong; each
is silent about the hierarchy now that it exists.

- PROGRESS, coNP section: "`npEqCoNP_of_pEqNP` … The converse is not known
  and not claimed" does not say that this is the only structural
  consequence, so it is not stale. A cross-reference helps: under `PEqNP`
  every level of the hierarchy is in P, and `NPEqCoNP` holds exactly when
  the hierarchy is contained in NP.
- GUIDE, `CoNP` row: "Only the implication from P = NP to NP = coNP is
  proved; nothing is decided" can be read as "the only consequence
  formalized". Suggested: "Between P = NP and NP = coNP only the
  implication from the first to the second is proved (the converse is
  open); nothing is decided."
- GUIDE, "A checked reference for definitions": add the polynomial
  hierarchy (by bounded quantifiers) to the list.
- `docs/RESEARCH_DIRECTION.md` does not list the hierarchy as open work;
  nothing to change. The synthesis reports are dated records and mention
  the hierarchy nowhere. PROGRESS, "What has not been done?", needs no
  change.
- Outside the scope, noticed in passing: the first line of PROGRESS still
  reads "Status as of 2026-12-24".

**D6 (informational; Lean source).** `PH.lenLang (p : Polynomial ℕ)` has
the same short name as `PvsNpCertificates.lenLang (S : Set ℕ)` of
`PPolySanity.lean`, a different language. Inside
`namespace PvsNpCertificates` with `open PH`, Lean resolves the short name
`lenLang` to the older constant and does not fall back to the helper
(checked in scratch: `#check @lenLang` gives `Set ℕ → Language Bool`, and
`(lenLang : Polynomial ℕ → Language Bool)` is a type error).
`PolyHierarchy.lean` uses the short name 12 times outside `namespace PH`
(lines 955 to 1479). It compiles because the older constant is not visible
there: on the only import path, `Diagonal.lean` imports `PPolySanity`
without `public`. No statement is affected: in this file the short name can
only mean `PH.lenLang` (the other constant is not in scope, and its argument
type would not fit), and no headline statement mentions either constant. The
cost is fragility: a public import of `PPolySanity` anywhere below this file
would make it fail to compile (an error, never a wrong theorem), and a
reader who opens `PH` gets the other language. Suggested: rename the helper,
or write `PH.lenLang` at those 12 places.

**D7 (informational; a short step that is missing).** "A hierarchy that
uses another pair code at every level is not formalized" is true of the
repository. The statement itself follows from `sigmaP_succ_iff_of_recode`
by induction on the level. Kernel-checked in scratch:

```lean
def SigmaC (c : List Bool → List Bool → List Bool) : ℕ → Language Bool → Prop
  | 0 => InP
  | k + 1 => fun L => ∃ (B : Language Bool) (p : Polynomial ℕ), SigmaC c k (complement B) ∧
      ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ c x y ∈ B

theorem sigmaC_iff {c : List Bool → List Bool → List Bool} {t t' : List Bool → List Bool}
    (ht : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits t))
    (ht' : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits t'))
    (h : ∀ x y, t (c x y) = PH.pairCode x y) (h' : ∀ x y, t' (PH.pairCode x y) = c x y) :
    ∀ (k : ℕ) (L : Language Bool), SigmaC c k L ↔ SigmaP k L := by
  intro k
  induction k with
  | zero => exact fun L => Iff.rfl
  | succ k ih =>
    intro L
    rw [sigmaP_succ_iff_of_recode k ht ht' h h' L]
    constructor
    · rintro ⟨B, p, hB, hL⟩
      exact ⟨B, p, (ih _).mp hB, hL⟩
    · rintro ⟨B, p, hB, hL⟩
      exact ⟨B, p, (ih _).mpr hB, hL⟩
```

with the reversed code as an instance. If this is added to the file, the
documents can say that the levels do not depend on the pair code, for codes
with polynomial-time translations. Until then their wording is correct.

## Non-standard conventions and my judgement

| Convention | Judgement |
| --- | --- |
| The hierarchy is defined by the recursion with one bounded existential quantifier, not by oracle machines | A standard definition, and the one of several textbooks. Its agreement with the oracle definition is a theorem of the literature and is not formalized; say so (D3). |
| Bound "at most `p(\|x\|)`", `p : Polynomial ℕ`, in the quantifier only | Standard; the same convention as `InNP`. Harmless (`sigmaP_succ_strict`). Documented. |
| The particular pair code (flag before each bit of `x`, terminator, `y` verbatim) | Injective, of linear length, computed and decoded by finite-state transducers. Chosen because the transducers already existed; the documents say "for the convenience of the proofs". The levels do not depend on it for codes with polynomial-time translations: one step in the file, every level in scratch (D7). |
| Total decoder; a string without terminator decodes to `(x, [])` | Occurs in no definition of a class, only in auxiliary languages inside proofs, all proved to be in P on all bitstrings. Harmless. Documented in detail. |
| `Π_k` by complement; the hierarchy as the union of the `Σ_k` | Standard (`inPH_iff_exists_piP` shows the union of the `Π_k` is the same). |
| Tuples as left-nested pair codes, `x` innermost, `2^k \|x\|` bits for `x` | Fine for each fixed level; could not be used uniformly in `k`, and the file does not. The documents name the nesting but not the factor (D4). |
| One common bound `q(\|x\|)` for all quantifiers of the alternating form | Standard and no loss of generality; separate bounds are proved equivalent for two quantifiers only. Documented. |
| Collapse results stated as inclusions between classes of languages | Faithful. |
| Helper name `PH.lenLang` equal to an older short name | Naming wart without effect on statements (D6). |

## Unresolved steps and next obligations

- Nothing in the theorems of the file is unresolved.
- Not formalized anywhere, and correctly reported as such: oracle machines
  and the equivalence with the oracle definition; the classes `Δ_k`;
  alternating machines; the inclusion of the hierarchy in PSPACE; complete
  problems for the levels from 2 on; the alternating form with separate
  bounds for three or more quantifiers, or with another tuple code.
- Short steps that could be added: `sigmaC_iff` (D7); the converse of
  `inPH_iff_sigmaP_of_piP_subset` (`PH = Σ_(k+1)` implies
  `Π_(k+1) ⊆ Σ_(k+1)`; one line).
- Optional: apply D1 to D5 (document wording) and D6 (a rename).

## Scope and outcome of this review

Performed: exact statements and name resolution; a reading of every
definition and statement of the file; the comparison of the recursion with
the two textbook definitions; kernel-checked scratch unfoldings, concrete
values of the code, a Boolean evaluator for `PH.Alt` with hand-built
instances, and the "another code at every level" lemma; independent
re-derivation of `sigmaP_one_iff`, the collapse, closure under reductions,
the inclusions, the merging of quantifiers and both directions of
`sigmaP_iff_alt`; `#eval` comparison of the decoder, the recogniser, the
auxiliary maps and five transducer tables with my own implementations on
131 071 strings and 65 025 pairs; the direction of every theorem that
mentions `PEqNP`, `PNeNP` or `NPEqCoNP` and of every equivalence; hole
search; recompilation and comparison with the evidence; every document
sentence about the file; the attributions against bibliographic records.

Not performed: line-by-line reading of tactic proofs (kernel-checked); a
re-audit of the dependencies (`Closure.lean`, `Composition.lean`,
`Universal.lean`, `LeftToSolve.lean`, `LeftToSolveR1.lean`, `CoNP.lean`,
`CnfSat.lean`, `CircuitSat.lean`), which have their own reports or rest on
the kernel; a mechanical listing of proof dependencies (the module system
does not export proof terms); a check of the two attribution points named
in section 10 against the papers; `lakew build` and the replay script (not
permitted in this review).

Verdict: **accepted. No high or medium defect.** The file defines the
polynomial hierarchy in its bounded-quantifier form, proves that level 1 is
NP and that every level is the corresponding alternating-quantifier class,
and proves the classical conditional collapses, each as an implication from
a stated hypothesis. Nothing in it decides, or bears on, whether the
hierarchy is proper or whether P = NP. Recommended document changes: D1 and
D3 (low), D2, D4, D5 (informational); source: D6, D7 (optional).
