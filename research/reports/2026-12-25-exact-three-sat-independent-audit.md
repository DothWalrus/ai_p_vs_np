# Independent audit of `ExactThreeSat.lean`

Date: 2026-12-25. Reviewer: independent adversarial agent. Scope:

- [`ExactThreeSat.lean`](../../formalization/PvsNpCertificates/ExactThreeSat.lean)
  (787 lines, 42 theorems, SHA-256 `f5fe8c9a…7b7b5d86`), added in commit
  `c145ed8`, at which the documents were also read;
- its description in `docs/PROGRESS.md` (section "3-SAT with exactly three
  literals per clause is NP-complete (Lean)"), `docs/GUIDE.md`,
  `docs/LEAN_VERIFICATION.md`, `README.md`, and the header comment of the
  Lean file;
- sentences elsewhere that the file makes out of date.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the languages `CnfSat`, `ThreeSat`, the semantics and the code
of `CnfSat.lean`, `inNP_inf` and the generic transducer machine
`Universal.transducerComputable` were audited earlier. I did not re-audit
them; I confirmed that this file uses those same constants, and I tested the
decoder again against my own.

## Plain-language summary

The repository already had a Lean proof that 3-SAT is NP-complete when every
clause has *at most* three literals. The file under audit claims the same
when every clause has *exactly* three. The kernel accepted the file. What a
reader has to judge is which "exactly three" is meant, whether the reduction
is one honest map that is right on every bitstring, and whether the
documents say what was and was not proved.

Outcome: **the theorems are as claimed and I found no flaw in them. The
result is the weakest of the usual "exactly three" variants, and the
documents say so.**

- **Which variant.** A clause is a list of literals and its width is the
  length of the list. A literal may be written twice or three times, and
  each copy counts. Read as a set, a clause of this language has between one
  and three literals. So what is proved is: 3-SAT stays NP-complete when
  every clause is written in exactly three slots. The stricter textbook
  variants (three pairwise different literals; three different variables)
  are not proved and do not follow.
- **The reduction never reaches the strict variants.** For every input, its
  output contains the clause `¬z ∨ ¬z ∨ ¬z`. I proved this in scratch from
  `E3S.e3Red_spec`. The documents state the caveat first and in capitals;
  they could add this one fact.
- **The reduction is one finite-state transducer and is right on every
  bitstring.** `E3S.e3Red_spec` and `E3S.e3Red_mem` are stated for all
  `w : List Bool`. My own implementation of the reduction, written from a
  parser and not as an automaton, agrees with `E3S.e3Red` bit for bit on all
  262 143 bitstrings of length at most 17, on 49 hand-built inputs and on
  75 000 pseudo-random ones; my own deciders agree with
  `w ∈ ThreeSat ↔ e3Red w ∈ ExactThreeSat` on all of them. No mismatch.
- **Membership in NP has no new verifier.** It is closure under intersection
  applied to a finite-state width test and to the existing `inNP_cnfSat`.
- **Documents.** Three low-severity points in the description of the file
  (D1 to D3); the README lists the module without its result (D5); five
  other places still say that the variant is not formalized (D4). The
  attributions to Karp 1972 and to Garey and Johnson 1979 are confirmed, at
  second hand.

## Verification level

| Item | Level |
| --- | --- |
| The 42 theorems of `ExactThreeSat.lean` | kernel-checked (recompiled by me in 39 s; output byte-identical to the stored evidence) |
| That the statements match the prose and which textbook variant they are | independently reviewed written judgement (this report) |
| `¬ ∀ c ∈ decodeCnf (e3Red w), c.Nodup` for every `w`, and the same for the variables of a clause | kernel-checked in scratch from `E3S.e3Red_spec` (axioms `propext`, `Quot.sound`); not in the repository |
| Every string that decodes to the empty formula is in `ExactThreeSat`; 11 membership statements on hand-written strings; 13 states; ten bits; five values of `padCl`; `e3Red (tsRed w) = encodeCnf (pad3 (tseitin (parse w)))` | kernel-checked in scratch |
| My re-derivation of `pad3_spec` (section 3) | informal argument; the formal counterparts are `E3S.pad3_width`, `E3S.cnfEval_pad3`, `E3S.sat_pad3` |
| `e3Red`, the decoder, the width automaton and the membership equivalence against my own implementations and deciders on 262 143 + 49 + 75 000 inputs | numerical exploration by `#eval`, not proof (the general statements are kernel-checked in the file) |
| The attributions | confirmed against secondary sources only (section 8) |
| Three pairwise different literals, three different variables, binary indices, a strict format | not formalized; the documents say so (the strict format is not mentioned in this section) |

I did not read tactic bodies line by line. I read the header, all
definitions, all 42 statements and the proof terms of the headline theorems.
Scratch files (outside the repository, session-local, not kept): `S1.lean`
(statements), `S2.lean` (all short bitstrings), `S3.lean` (hand-built and
random inputs), `S4.lean` (kernel-checked facts), `S5.lean` (formulas
without empty clauses, the composite reduction), `S6.lean` (name clashes).
The essential contents are reproduced below. No sub-agent was used.

Replay of the file:

```bash
cd formalization && ./lakew env lean PvsNpCertificates/ExactThreeSat.lean
```

## 1. Exact statements

Printed by `#check` and `#print` with full names in a scratch file that
imports `PvsNpCertificates` and opens nothing.

```lean
PvsNpCertificates.ExactThreeSat : Language Bool :=
  {w | (∀ c ∈ CnfS.decodeCnf w, List.length c = 3) ∧ CnfS.Satisfiable (CnfS.decodeCnf w)}
PvsNpCertificates.ExactWidth3 : Language Bool := {w | ∀ c ∈ CnfS.decodeCnf w, List.length c = 3}
exactThreeSat_npComplete         : NPComplete ExactThreeSat
pEqNP_iff_inP_exactThreeSat      : PEqNP ↔ InP ExactThreeSat
threeSat_reducible_exactThreeSat : PolyTimeReducible ThreeSat ExactThreeSat
inNP_exactThreeSat               : InNP ExactThreeSat
npHard_exactThreeSat             : NPHard ExactThreeSat
inP_exactWidth3                  : InP ExactWidth3
exactThreeSat_eq                 : ExactThreeSat = ExactWidth3 ⊓ CnfSat
exactThreeSat_subset_threeSat    : ExactThreeSat ≤ ThreeSat
exactThreeSat_ne_threeSat        : ExactThreeSat ≠ ThreeSat
E3S.pad3_spec  : ∀ f, (∀ c ∈ pad3 f, c.length = 3) ∧ Satisfiable (pad3 f) ↔
                      (∀ c ∈ f, c.length ≤ 3) ∧ Satisfiable f
E3S.sat_pad3   : ∀ f, Satisfiable (pad3 f) ↔ Satisfiable f
E3S.e3Red_spec : ∀ w : List Bool, decodeCnf (e3Red w) = pad3 (decodeCnf w)
E3S.e3Red_encodeCnf : ∀ f, e3Red (encodeCnf f) = encodeCnf (pad3 f)
E3S.e3Red_mem  : ∀ w : List Bool, w ∈ ThreeSat ↔ e3Red w ∈ ExactThreeSat
E3S.e3Red_computable : Nonempty (TM2ComputableInPolyTime encodeBits encodeBits e3Red)
E3S.encodeCnf_mem_exactThreeSat : ∀ f, encodeCnf f ∈ ExactThreeSat ↔
                      (∀ c ∈ f, c.length = 3) ∧ Satisfiable f
E3S.e3Red_not_canonical : ¬∃ g, e3Red (encLit (true, 2)) = encodeCnf g
```

All headline theorems are hypothesis-free. Four helper theorems carry a
hypothesis, exactly the four that the header lists: `E3S.clauseEval_padCl`
(`σ 0 = false`), `E3S.red_run` and `E3S.red_run_clause` (the counter is the
number of literals read, capped at three), `E3S.x_fold` (the same, capped at
four). `InP`, `InNP`, `PEqNP`, `NPHard`, `NPComplete`, `PolyTimeReducible`,
`ThreeSat`, `CnfSat`, `CnfS.Satisfiable`, `CnfS.decodeCnf`,
`CnfS.encodeCnf`, `encodeBits` (the identity) print as the definitions of
`Statement.lean`, `Composition.lean` and `CnfSat.lean`. Nothing is shadowed:
the only reused short names in the library are `Ph` and `redδ`, which live
in the namespaces `LTSRone` and `Universal`; there is no `Ph`, `redδ`,
`pad3`, `e3Red`, `xStep`, `cSucc` or `coreδ` in `PvsNpCertificates` or in
`CnfS`, and no root-level `ExactThreeSat`.

## 2. Is this the textbook notion?

### Which "exactly three"

There are three notions in use. (i) A clause is a set of three literals, so
the three are pairwise different; a variable may still occur in both signs.
(ii) The three literals are on three different variables. (iii) A clause is
a sequence of three literal occurrences and repetitions count. The file
formalizes (iii): `Clause` is `List Lit` and the condition is
`c.length = 3`. Under (iii) the clause `x₀ ∨ x₀ ∨ x₀` is a legal clause
(`E3S.repeated_mem_exactThreeSat`), and a formula of this language is, read
as sets, any formula whose clauses have between one and three literals. So
(iii) differs from "at most three" only in notation and in the exclusion of
the empty clause. It is the weakest of the three, and it is a convention
that the literature also uses: the Wikipedia article on the satisfiability
problem remarks that authors who want exactly `k` literals can pad a shorter
clause with repeated copies of its literals, and illustrates the reduction
to Clique with a formula that has the clause `x ∨ x ∨ y`.

The documents state this as the main caveat (header: "MAIN CAVEAT: repeated
literals count"; PROGRESS: "The main caveat: …"; GUIDE: the first words of
the caveat column) and say that (i) and (ii) are not formalized and do not
follow. I agree, and a stronger fact holds: no output of the reduction is an
instance of (i) or (ii), because `decodeCnf (e3Red w)` always begins with
`[zNeg, zNeg, zNeg]` (kernel-checked in scratch from `E3S.e3Red_spec`). In
addition `ThreeSat` itself admits inputs with repeated literals, which
padding leaves in place (`E3S.padCl [(false, 4), (true, 0), (true, 0)] =
[(false, 5), (true, 1), (true, 1)]`, by `decide`).

### Encoding and ill-formed strings

The code and the total decoder are those of `CnfSat.lean`. Decoding inverts
encoding (`CnfS.decodeCnf_encodeCnf`, earlier audit), hence
`E3S.encodeCnf_mem_exactThreeSat`. I wrote my own parser from the header's
description of the code (it returns the closed clauses, the literals of a
last clause that is never closed, and the bits of a literal that is cut
off); its closed clauses equal `CnfS.decodeCnf w` on every string tested
(section 3).

The empty string and every string without a clause-closing `false` decode to
the empty formula and are members; this is `E3S.nil_mem_exactThreeSat` and
`E3S.unterminated_mem_exactThreeSat`, and in scratch I proved the general
statement (`decodeCnf w = [] → w ∈ ExactThreeSat`) and checked `[true]`,
`[true, true]`, seventeen times `true`, and unclosed clauses of one, two and
four literals. Of the 262 143 strings of length at most 17, 20 512 are
members by my decider and 14 288 of these decode to the empty formula. The
same four literals followed by `false` are not a member; `[false]` is the
formula with one empty clause and is in neither language; a correct formula
followed by an unclosed clause of four literals is a member. Judgement: the
empty formula is satisfiable and vacuously of exact width three, which is
the standard reading; membership of ill-formed strings is the convenience
convention of `CnfSat.lean` (membership of the decoded formula), and both
documents state it, including that the width test does not see an unfinished
clause. One consequence a reader should know: deleting the last bit of the
code of a formula deletes its last clause, so a non-member can become a
member.

### Hand-built instances (my deciders; `#eval`)

| Input formula | in `ThreeSat` | in `ExactThreeSat` | widths of the output | output in `ExactThreeSat` |
| --- | --- | --- | --- | --- |
| empty formula | yes | yes | 3 | yes |
| one empty clause | no | no | 3, 3 | no |
| `x₀`; `¬x₀`; `x₀ ∨ x₁`; `x₅ ∨ ¬x₉`; `x₀ ∨ ¬x₀` | yes | no | 3, 3 | yes |
| `x₀ ∧ ¬x₀`; all four sign patterns on `x₀, x₁` | no | no | all 3 | no |
| `x₀ ∨ ¬x₁ ∨ x₂`; `x₀ ∨ x₀ ∨ x₀`; seven of the eight patterns on three variables | yes | yes | all 3 | yes |
| all eight patterns on `x₀, x₁, x₂`, and on `x₃, x₇, x₁₁` | no | no | all 3 | no |
| one clause of four, of five literals (satisfiable) | no | no | 3, 4 and 3, 5 | no |
| widths 1, 2, 3 mixed, satisfiable / unsatisfiable | yes / no | no | all 3 | yes / no |
| widths 0 to 5 in one formula | no | no | 3, 3, 3, 3, 3, 4, 5 | no |

28 formulas and 21 hand-written strings in all (a literal cut after its
first bit, after its sign, inside its index; an unclosed clause of one,
three, four and five literals, alone and after a correct formula; a stray
`false` before and after a correct formula; seventeen times `false`). For
each: `CnfS.encodeCnf f` equals my encoder, `E3S.pad3 f` equals my padding,
`E3S.e3Red` equals my reduction bit for bit, and the two memberships agree.

## 3. Is the reduction genuine?

### What it is

`threeSat_reducible_exactThreeSat` is the triple `⟨E3S.e3Red,
E3S.e3Red_computable, E3S.e3Red_mem⟩`: one function, one machine (the
generic transducer run on the table `E3S.redδ`, 13 states, checked by
`decide`), and correctness for every bitstring. No case distinction on
well-formed inputs, no existence statement.

### My re-derivation of `pad3_spec`

Let `z` be variable 0 and `pad3 f = (¬z ∨ ¬z ∨ ¬z) ∧ ⋀ padCl c`, where
`padCl c` is `c` with every index raised by one, followed by `3 ∸ |c|`
copies of `z`.

- Width. `|padCl c| = |c| + (3 ∸ |c|) = max |c| 3`. So all clauses of
  `pad3 f` have length 3 exactly when all clauses of `f` have length at most
  3. The empty clause becomes `z ∨ z ∨ z`; a clause of more than three
  literals keeps its length, so both sides of the specification are false.
- `z` is forced false: the first clause is three copies of `¬z`.
- Under `σ 0 = false` the appended copies of `z` are false, so `σ` satisfies
  `padCl c` exactly when it satisfies the shifted clause, that is, when
  `v ↦ σ (v + 1)` satisfies `c`. Hence `σ ⊨ pad3 f` exactly when
  `σ 0 = false` and the shift of `σ` satisfies `f`. From left to right take
  the shift; from right to left extend `τ` by `σ 0 = false`,
  `σ (v + 1) = τ v`. No hypothesis on the widths is used.
- The shift is needed: without it `x₀` would become
  `(¬x₀ ∨ ¬x₀ ∨ ¬x₀) ∧ (x₀ ∨ x₀ ∨ x₀)`, unsatisfiable (kernel-checked in
  scratch).

This is the content of `E3S.pad3_width`, `E3S.cnfEval_pad3` and
`E3S.sat_pad3`. For bitstrings: the transducer follows the phases of the
tokeniser, so a closed clause of the input is a closed, padded clause of the
output, and whatever the decoder drops at the end of the input (a literal
cut off, a clause never closed) is copied, without padding and without a
terminator, to the end of the output, where the decoder drops it again.
Writing `¬z ∨ ¬z ∨ ¬z` last would merge it with such a remainder, which is
the reason the header gives for writing it first.

### Exploration (`#eval`, not proof)

My implementations (no use of `CnfS.toks`, `CnfS.grp`, `E3S.pad3` or the
transducer):

```lean
def readUn : List Bool → Nat → Option (Nat × List Bool)
  | [], _ => none | false :: r, k => some (k, r) | true :: r, k => readUn r (k + 1)
def parse : Nat → List Bool → List L → List (List L) → List (List L) × List L × List Bool
  | 0, w, cur, acc => (acc.reverse, cur, w)
  | _ + 1, [], cur, acc => (acc.reverse, cur, [])
  | n + 1, false :: r, cur, acc => parse n r [] (cur :: acc)
  | _ + 1, [true], cur, acc => (acc.reverse, cur, [true])
  | n + 1, true :: s :: r, cur, acc =>
    match readUn r 0 with
    | none => (acc.reverse, cur, true :: s :: r)
    | some (k, r') => parse n r' (cur ++ [(s, k)]) acc
def myPadCl : List L → List L
  | [] => [(true, 0), (true, 0), (true, 0)]
  | [a] => myShift [a] ++ [(true, 0), (true, 0)]
  | [a, b] => myShift [a, b] ++ [(true, 0)]
  | c => myShift c
def myPad (f : F) : F := [(false, 0), (false, 0), (false, 0)] :: f.map myPadCl
def myTail : List Bool → List Bool
  | true :: s :: r => true :: s :: true :: r | t => t
def myRed (w : List Bool) : List Bool :=
  let p := myParse w
  myEnc (myPad p.1) ++ ((myShift p.2.1).map myEncLit).flatten ++ myTail p.2.2
def mySat (f : F) : Bool :=   -- brute force over the variables that occur
  let vs := vars f
  (List.range (2 ^ vs.length)).any fun m => evalF f fun v => m.testBit (idx vs v)
```

with `myThree`, `myExact` the width test (`≤ 3`, `= 3`) on the closed
clauses together with `mySat`.

All 262 143 bitstrings of length at most 17:

| Comparison | Mismatches |
| --- | --- |
| `CnfS.decodeCnf w` against my parser | 0 |
| `E3S.e3Red w` against `myRed w`, bit for bit | 0 |
| `CnfS.decodeCnf (e3Red w)` against `myPad (myDec w)`; `myDec (e3Red w)` against `E3S.pad3 (CnfS.decodeCnf w)` | 0, 0 |
| `myThree w` against `myExact (e3Red w)` | 0 |
| the automaton `E3S.xStep` against my exact-width test | 0 |
| `myExact w` implies `myThree w` | 0 violations |
| the output begins with the ten bits of `¬z ∨ ¬z ∨ ¬z`; `|e3Red w| ≤ 10 + 10 |w|` | 0, 0 |

Counts: 51 938 strings in `ThreeSat` and the same 51 938 with output in
`ExactThreeSat`; 20 512 in `ExactThreeSat`; 6 496 with a closed clause of
more than three literals, 2 860 of them satisfiable; 203 709 of width at
most three and unsatisfiable (mostly through an empty clause); widths up to
5 occur; 52 430 canonical codes. Two observations that the file does not
state: the output was a canonical code exactly when the input was (the
header says only that it "need not be" one), and the longest output had 180
bits, for seventeen times `false`.

Pseudo-random inputs: 60 000 strings from formulas with up to 15 clauses,
widths 0 to 5 and variables below 5, every third cut at a random position
and every fifth with one bit flipped (15 419 not canonical, 23 725 in
`ThreeSat`, 10 165 with a wide clause); and 15 000 formulas with 10 to 30
clauses of widths 1 to 3 and no empty clause (930 satisfiable, 14 070
unsatisfiable). No mismatch in any comparison.

## 4. Membership in NP

`inNP_exactThreeSat` is `inNP_inf (inP_imp_inNP _ inP_exactWidth3)
inNP_cnfSat`, and `exactThreeSat_eq` holds by `rfl`. There is no verifier
and no certificate format for this language in the file, and the documents
claim none; `inNP_cnfSat` is itself obtained through the reduction of
`CnfSat` to `CircuitSat`. The statement is the `InNP` of `Statement.lean`:
some polynomial-time `verify` and polynomial `p` with, for every bitstring
`x`, `x ∈ L ↔ ∃ c, |c| ≤ p(|x|) ∧ verify (x, c) = true`; soundness and
completeness are the two directions of that equivalence, for all `x`. There
is nothing explicit to attack. The one new computational ingredient is the
width automaton: `inP_exactWidth3` is `⟨_, E3S.x_decide, E3S.x_computable⟩`
with the decider `fun w => (w.foldl E3S.xStep (0, none, true)).2.2`, and
`E3S.xStep` is `CnfS.wStep` with the test `= 3` in place of `< 4`. It agreed
with my width test on every string of section 3. The PROGRESS section should
say that no verifier is written (D3).

## 5. Circularity

None. The file imports `CnfSat.lean` and `Mathlib.Tactic` only, and only the
root file `PvsNpCertificates.lean` imports it. Hardness is `npHard_threeSat`
(the Tseitin reduction from `CircuitSat`) followed by `e3Red`; membership
uses `inNP_cnfSat` and the new automaton. Neither proof uses the other.

## 6. Hole search

No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`,
`extern`, `opaque`, `set_option`, macro, notation, `#eval`, `partial`,
`decreasing_by`, `import all`, `private` or class, and no attribute other
than `@[expose]` on the `public section`, the module-system form used by the
other files. One instance, `E3S.ph_fintype : Fintype E3S.Ph` (three listed
elements, with a proof of completeness), and `deriving DecidableEq` on
`E3S.Ph`. Three uses of the `decide` tactic, all small:
`[(true, 0), (true, 1)].length ≤ 3`, the four values of
`E3S.e3Red_examples` (inputs of at most 11 bits), and the final step of
`E3S.e3Red_not_canonical` (a 5-bit input with a 16-bit output).

## 7. Recompilation and axiom lines

Exit code 0, no warnings, 42 output lines, byte-identical to
[`replay-ExactThreeSat.txt`](../../formalization/evidence/replay-ExactThreeSat.txt).
The file has 42 theorems and 42 `#print axioms` lines, one per theorem.
Every line lists a subset of `propext`, `Classical.choice`, `Quot.sound`.

## 8. The attributions

The author wrote them from memory. I checked them against secondary sources;
I did not see Karp's paper or the book of Garey and Johnson.

- Karp 1972, at most three literals: confirmed. The Wikipedia list of
  Karp's 21 problems names the problem "Satisfiability with at most 3
  literals per clause" and cites "Reducibility Among Combinatorial Problems"
  (1972) for the list.
- Garey and Johnson 1979, exactly three, clauses as sets: confirmed. A web
  search returned papers that reproduce their definition of 3SAT (every
  clause has exactly three elements; arXiv:2209.15410, and arXiv:1104.4490
  with the credit to the book) and their definition of a clause as a set of
  literals (arXiv:1109.1657). I read the search tool's extracts, not the
  papers.
- "padding short clauses is a standard exercise": supported by the remark
  in the Wikipedia article on the satisfiability problem described in
  section 2, which that article cites to Papadimitriou 1994 (not checked by
  me).

Recommendation: keep both attributions as they are. The sentence that
describes "the textbook reduction" should be reworded (D1).

## 9. Defects and document sentences

No defect in the Lean statements. Document points, all low:

**D1 (low, PROGRESS and Lean header; ambiguous and incomplete).** "the
textbook reduction to them uses fresh variables for every short clause and
writes a literal several times, which the transducer of this file does not
do". (i) "writes a literal several times" can be read as "repeats a literal
inside a clause", which is what this file does and what the strict variants
forbid; what is meant is that a short clause is replaced by two or four
clauses that all contain its literals. (ii) It gives only one of two reasons
why the strict variants do not follow. The other: `ThreeSat` itself allows a
clause to repeat a literal, and padding does not remove that. (iii) The fact
that makes "do not follow" exact is missing: every output contains
`¬z ∨ ¬z ∨ ¬z`. The sentence does not claim that a finite-state reduction to
the strict variants is impossible, and nothing of that kind is proved.

**D2 (low, PROGRESS and Lean header; can be read as stronger than proved).**
"repeated literals are allowed (this is what makes the reduction a single
finite-state transduction)". What is proved is that this reduction is a
finite-state transduction and that it uses repeated literals. That the
strict variants cannot be reached by a finite-state transduction is not
proved. The replacement says so.

**D3 (low, PROGRESS; omission).** The paragraph on membership in NP does not
say that no verifier and no certificate format are given for this language.

**D4 (low; sentences elsewhere that are out of date).**

- `docs/PROGRESS.md`, section on `CnfSat.lean`: "the exactly-three variant
  is not formalized".
- `docs/PROGRESS.md`, "What has not been done?": "exactly-3-literal 3-SAT
  are not formalized".
- `docs/PROGRESS.md`, section on `CnfSatBin.lean`, "Not proved": "the
  variant with exactly three literals in every clause" is still true for the
  binary code but now reads as if the variant were missing everywhere.
- `docs/RESEARCH_DIRECTION.md`: "exactly-3-literal 3-SAT" among the open
  obligations.
- `research/reports/2026-12-24-day-two-synthesis.md`: the row of
  `CnfSat.lean` and the list "Not formalized".

The same bullet of PROGRESS and the same sentence of RESEARCH_DIRECTION are
also out of date about Partition; I left that to the audit of
`Partition.lean` and kept my replacements off those words.

**D5 (low; README and GUIDE, incomplete).** `README.md` lists the module
`ExactThreeSat` in its table but describes only "3-SAT (at most three
literals per clause)", and its column of what is not established does not
name the strict variants. The row of `CnfSat` in `docs/GUIDE.md` has a
pointer to `CnfSatBin` and none to `ExactThreeSat`.

**D6 (information).** The attributions are confirmed at second hand only
(section 8).

Checked and found accurate: the definition displayed in PROGRESS; "about 790
lines"; the soundness statement; every named theorem in the four documents
exists with the stated content; "thirteen states"; "ten-bit code"; the
description of `pad3`, of the three kinds of step of the transducer and of
the output on ill-formed inputs (the last is not a theorem beyond the
decoded form and one example, as the text says; it held on every string of
section 3); the four hypotheses of helper theorems; the list of conventions
chosen for convenience; the entry in `docs/LEAN_VERIFICATION.md`; the row in
`docs/GUIDE.md`.

Replacements (15, in `replacements.json` of the session; 13 for documents, 2
for the Lean header, which the coordinator defers): the status line; D1 and
D2 in PROGRESS and in the header; D3; the five stale places of D4 (two
entries for the synthesis); the two README cells and the GUIDE pointer of
D5.

## Non-standard conventions and my judgement

| Convention | For convenience? | Documented? | Judgement |
| --- | --- | --- | --- |
| A clause is a list; a repeated literal counts | yes | yes, as the main caveat | Legitimate and in use, but the weakest "exactly three". The result adds little to `threeSat_npComplete`; the documents do not oversell it. |
| Padding variable 0, all variables shifted by one | yes | yes | Sound; the shift is necessary. |
| `¬z ∨ ¬z ∨ ¬z` first | yes | yes, with the reason | Sound. |
| The empty clause becomes `z ∨ z ∨ z`; wide clauses are only renamed | yes | yes | Sound: both sides are non-members. |
| An input of exact width three is still changed | yes | yes | Harmless. |
| Unary indices, total decoder, width tested on the decoded formula only | inherited | yes | As in `CnfSat.lean`. The empty string and unfinished clauses give members; stated. |
| No verifier | yes | not in PROGRESS (D3) | Harmless; say it. |

## What the tests did not cover

- Exhaustive testing stops at 17 bits: at most five literals in a clause and
  at most four different variables. Larger inputs are hand-built (up to 16
  clauses, indices up to 11) or pseudo-random (up to 30 clauses, variables
  below 5, so that brute force is feasible).
- My deciders share the reading of the code with the file. An error common
  to the header's description and to my parser would not show, except that
  my parser agrees with `CnfS.decodeCnf` on every string tested.
- No Turing machine was run. Polynomial-time computability rests on the
  kernel and on `Universal.transducerComputable`, audited earlier.
- The NP verifier is not explicit and was not tested.
- `CnfSat.lean`, `npHard_threeSat`, `inNP_cnfSat`, `inNP_inf` were not
  re-audited.
- The attributions were not checked against the original publications.
- `lakew build` and the replay script were not run (not permitted here).

## Unresolved steps and next obligations

1. Three pairwise different literals per clause, and three different
   variables per clause. Not formalized. Two things are needed: removing the
   repetitions that an input clause may contain (and, for different
   variables, clauses with both signs of a variable), and padding without
   repetition. For the second, fresh variables per clause are not the only
   way: three padding variables forced false by the seven clauses on them
   that contain a negative literal would again be a fixed prefix and a
   finite-state padding. I did not check this in Lean. The first needs a
   comparison of indices, or a proof that the outputs of the Tseitin
   reduction have no repetitions.
2. A strict format in which only canonical codes are members. Not formalized
   for any satisfiability language. The composite reduction from
   `CircuitSat` already writes canonical codes only (`e3Red (tsRed w) =
   encodeCnf (pad3 (tseitin (parse w)))`, two rewrites in scratch), so what
   is missing is a recogniser of canonical codes.
3. Exact width with binary indices. Not formalized.
4. Optional lemmas for the file. Proved in scratch in a few lines: some
   clause of every output of `e3Red` repeats a literal
   (`¬ ∀ c ∈ decodeCnf (e3Red w), c.Nodup`), and
   `decodeCnf w = [] → w ∈ ExactThreeSat`. Observed and not proved: the
   output is a canonical code exactly when the input is.

## Scope and outcome of this review

Performed: exact statements and definitions by `#check` and `#print`;
semantic reading of every definition and of which textbook variant is
formalized; kernel-checked scratch facts; independent re-derivation of the
padding argument; `#eval` comparison of the reduction, the decoder, the
width automaton and the membership equivalence with my own implementations
on about 337 000 inputs; hole search; circularity; recompilation and
comparison with the evidence; every sentence about the file in the four
documents and in the header; stale sentences elsewhere; the attributions,
against secondary sources.

Not performed: line-by-line reading of tactic proofs (kernel-checked); a
re-audit of imported files; `lakew build` and the replay script.

Verdict: **accepted. No high or medium defect.** `ExactThreeSat` is 3-SAT
with exactly three literal occurrences per clause, repetitions counted; it
is NP-complete as stated, by one finite-state reduction that is correct on
every bitstring. The variants with three pairwise different literals or
three different variables are not proved, and the documents say so.
Recommended document changes: D1 to D5.
