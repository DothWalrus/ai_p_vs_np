# Independent audit of `ExpTime.lean`, `FormalConjecturesBridge.lean` and `LeftToSolve.lean`

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:
[`ExpTime.lean`](../../formalization/PvsNpCertificates/ExpTime.lean) (1347
lines),
[`FormalConjecturesBridge.lean`](../../formalization/PvsNpCertificates/FormalConjecturesBridge.lean)
(778 lines),
[`LeftToSolve.lean`](../../formalization/PvsNpCertificates/LeftToSolve.lean)
(878 lines), and their descriptions in
[`docs/PROGRESS.md`](../../docs/PROGRESS.md) (sections "Agreement with other
formal statements" and "Exponential time"),
[`docs/LEAN_VERIFICATION.md`](../../docs/LEAN_VERIFICATION.md) and
[`README.md`](../../README.md). `InP`, `InNP`, `PNeNP`, `PEqNP`, `complement`,
`InCoNP`, `InPPoly`, `DecidableInTime`, `ComputesWithin`, `Universal.U`, the
transducer machine, `padPoly`, `expMachine` and the composition lemmas were
audited earlier (see the
[DiagonalUpper audit](2026-12-24-diagonal-upper-independent-audit.md) and the
reports it cites) and were not re-audited.

## Plain-language summary

Three files had been accepted by the Lean kernel but read by nobody other than
their author.

- `ExpTime.lean` defines the class EXP (decidable in time `2^(polynomial)`),
  proves P ⊆ EXP, NP ⊆ EXP, coNP ⊆ EXP, that some EXP language is not in P,
  and the disjunction "P ≠ NP or some EXP language is not in NP".
- `FormalConjecturesBridge.lean` contains a copy of the definitions of P, NP
  and coNP from Google DeepMind's `formal-conjectures` project and proves that
  the copied "P ≠ NP" is equivalent to this repository's `PNeNP`.
- `LeftToSolve.lean` does the same for the Left to Solve problem
  `opg-p-vs-np`, and proves one step (`R3.H3`) of a reduction posted there.

This audit checked what the kernel cannot: that the statements mean what the
documents say, that the copies really are copies, that nothing is true for a
silly reason, that nothing is hidden, and that the prose does not claim more
than is proved.

Outcome:

- **No Lean defect.** Every documented statement is exactly as documented,
  with no hidden hypotheses and no shadowed definitions. All three files
  recompile with exit 0 and no warnings, and each output is byte-identical to
  its recorded replay evidence.
- **The copies are faithful.** A line-by-line `diff` of each copied region
  against the upstream snapshot shows only deletions (omitted declarations,
  headers, `open` lines) and three added comment lines. The four git blob
  hashes quoted in the bridge file's header match the snapshot.
- **`InEXP` is textbook EXP**, it is not every language (scratch proof), and
  `inEXP_of_inNP` really is exhaustive search over exactly the certificates of
  length at most `p(n)`.
- **`LTS.R3_H3` matches the upstream step text** up to line breaks, is not
  vacuous, and its right-hand class is exactly EXP (scratch proof).
- **Eight low or low-to-medium documentation and evidence points** (section
  7). The two that matter most: PROGRESS calls the disjunction "a genuine
  theorem about the statement", which oversells a two-line corollary of
  P ≠ EXP; and it calls `R3_H3` "an open step", which reads as "open problem"
  when it means "listed as unsolved on the upstream site".

Nothing here bears on whether P equals NP.

## Verification level

| Item | Level |
| --- | --- |
| All 12 + 18 + 6 declarations with a `#print axioms` line in the three files | kernel-checked (recompiled for this audit, exit 0, no warnings, outputs identical to [`replay-ExpTime.txt`](../../formalization/evidence/replay-ExpTime.txt), [`replay-FormalConjecturesBridge.txt`](../../formalization/evidence/replay-FormalConjecturesBridge.txt), [`replay-LeftToSolve.txt`](../../formalization/evidence/replay-LeftToSolve.txt)) |
| `InEXP`, `FC.P`, `FC.NP`, `FC.coNP`, `LTS.PClass`, `LTS.NPClass`, `ExpTime.inc_cover`, `ExpTime.enTM`, `LTSAux.pd_run`, `pdComputes`, `fin_eq`, `expComputes_comp`, `expPoly_eval`, `decidableInTime_iff_computesWithin` | kernel-checked as part of the files; **no `#print axioms` line in the source**; printed in a scratch file (section 6) |
| Scratch lemmas of this audit (`exists_not_inEXP`, `p_ssubset_exp`, `p_ssubset_np_or_np_ssubset_exp`, `r3_class_iff`, `r3_class_ne_univ`, `r3_h3_repo`, `fc_P_ne_univ`, the `Lᶜ` examples, the elaboration of the upstream H3 text) | compiled against the pinned project in a scratch directory, exit 0, axioms `propext`, `Classical.choice`, `Quot.sound`; **not** in the repository, not registered, not replay evidence |
| "The copies are textually the upstream declarations" | checked by `diff` against a local snapshot of the upstream files; the snapshot's blob hashes match the hashes quoted in the file and the snapshot's tree listing |
| "The copies mean the same as upstream under upstream's toolchain and Mathlib" | **not checked by anyone**; needs upstream's Mathlib, which was not available |
| "`InEXP` is EXP", "the search covers exactly the certificates of length ≤ p(n)", fairness of the prose | written review, supported by the scratch lemmas where stated |
| "`R3.H3` is listed as unsolved upstream", "`R3.H1` is NEXP ⊄ EXP" | read from a snapshot of the upstream problem record taken 2026-12-24; the second is an informal reading |

I read the headers, all definitions, all bridge theorems and their proofs,
Part 1 and Parts 4 to 6 of `ExpTime.lean`, and the statements of the machine
lemmas. I did not re-verify the step lemmas of the two hand-written machines
(`enTM`, `pdMachine`) line by line; the kernel did. I did not run `lakew
build`, the replay script or the bootstrap, and edited no existing file.

Replay commands (from `formalization/`):

```sh
./lakew env lean PvsNpCertificates/ExpTime.lean
./lakew env lean PvsNpCertificates/FormalConjecturesBridge.lean
./lakew env lean PvsNpCertificates/LeftToSolve.lean
# compare each output with evidence/replay-<File>.txt
```

## 1. `ExpTime.lean`

### 1.1 Exact statements

Printed with `pp.fullNames` in a scratch file:

```text
def PvsNpCertificates.InEXP : Language Bool → Prop :=
fun L => ∃ p, PvsNpCertificates.DecidableInTime L fun n => 2 ^ Polynomial.eval n p
DecidableInTime.mono : ∀ {L : Language Bool} {T T' : ℕ → ℕ},
  DecidableInTime L T → (∀ (n : ℕ), T n ≤ T' n) → DecidableInTime L T'
inEXP_of_inP : ∀ {L : Language Bool}, InP L → InEXP L
inEXP_of_inNP : ∀ {L : Language Bool}, InNP L → InEXP L
inEXP_of_inCoNP : ∀ {L : Language Bool}, InCoNP L → InEXP L
inEXP_complement : ∀ {L : Language Bool}, InEXP L → InEXP (complement L)
exists_inEXP_not_inP : ∃ L, InEXP L ∧ ¬InP L
pNeNP_or_np_ne_exp : PNeNP ∨ ∃ L, InEXP L ∧ ¬InNP L
pNeNP_or_np_ssubset_exp :
  (∀ (L : Language Bool), InNP L → InEXP L) ∧ (PNeNP ∨ ∃ L, InEXP L ∧ ¬InNP L)
```

(all names in `PvsNpCertificates`). `InP`, `InNP`, `PNeNP`, `PEqNP` are those
of `Statement.lean`, `complement` that of `Complement.lean`, `InCoNP` that of
`Closure.lean`, `DecidableInTime` that of `DiagonalUpper.lean`. The file
declares none of these names, so nothing is shadowed. No theorem has a
hypothesis, implicit argument or type-class argument beyond those shown.

### 1.2 Is `InEXP` textbook EXP?

Yes. Textbook EXP is the union over `k` of DTIME(`2^(n^k)`), with DTIME
meaning "within `O(·)`". `InEXP L` is "some machine decides `L` and halts
within `2^(p(n))` steps for some polynomial `p` with natural coefficients".
A bound `c · 2^(n^k)` is at most `2^(n^k + c)` and `2^(p(n))` is at most
`2^(c · n^k + c)`, so the two unions are the same class. The previous audit
showed that `DecidableInTime L T` is "halts within `T(|x|)` steps on every
input" and is monotone in `T`; `DecidableInTime.mono` now makes monotonicity a
theorem of the repository. The machine-model conventions (several stacks, one
labelled statement per step) are those of `InP`.

**Not trivial.** Scratch, from `exists_not_tm2Decidable`:

```lean
theorem exists_not_inEXP : ∃ L : Language Bool, ¬ InEXP L := by
  obtain ⟨L, hL⟩ := exists_not_tm2Decidable
  refine ⟨L, ?_⟩
  rintro ⟨p, d, hd, M, -⟩
  exact hL ⟨d, hd, ⟨M.toTM2Computable⟩⟩
```

### 1.3 The disjunction

`pNeNP_or_np_ne_exp` is proved in five lines: case split on `PEqNP`. If it
holds, take the language of `exists_inEXP_not_inP`; it is in EXP, and were it
in NP it would be in P. If it fails, `PNeNP` holds by `pNeNP_iff_not_pEqNP`.

I confirm the author's remark: **this proof uses neither NP ⊆ EXP nor
P ⊆ NP.** It uses only "some EXP language is not in P". A scratch `example`
derives the same disjunction from that single hypothesis by pure logic.
Consequently the theorem is logically the implication

> if every EXP language is in NP, then P ≠ NP,

and it holds whichever way P versus NP turns out. It carries no information
about `PNeNP`.

What the second disjunct says: `∃ L, InEXP L ∧ ¬ InNP L` is "EXP ⊄ NP". That
implies "NP ≠ EXP" outright; the converse needs NP ⊆ EXP. So the name and the
gloss "P ≠ NP or NP ≠ EXP" are correct as a consequence, and are exactly
equivalent once `inEXP_of_inNP` is taken into account.

The docs' explanation, "Since P ⊆ NP ⊆ EXP and P ≠ EXP, at least one inclusion
is strict", is mathematically accurate and is proved by the repository, but
it is the explanation of a **different, slightly stronger packaging** than the
theorem it sits next to. "At least one inclusion is strict" needs both
inclusions; `pNeNP_or_np_ne_exp` contains neither. The right formal
counterpart is `pNeNP_or_np_ssubset_exp` (NP ⊆ EXP together with the
disjunction) plus `inP_imp_inNP`. `pNeNP_or_np_ssubset_exp` is in the file and
has an axiom line but **is named in no document**. In scratch I derived the
literal form from it:

```lean
theorem p_ssubset_np_or_np_ssubset_exp :
    {L : Language Bool | InP L} ⊂ {L | InNP L} ∨ {L : Language Bool | InNP L} ⊂ {L | InEXP L}
theorem p_ssubset_exp : {L : Language Bool | InP L} ⊂ {L | InEXP L}
```

So `pNeNP_or_np_ssubset_exp` is the right counterpart; it lacks only the
conjunct P ⊆ NP, which is `inP_imp_inNP`.

### 1.4 `inEXP_of_inNP`: is the search real?

Statements read (`enum_computes`, `search_computes`, `front_computes` printed
in scratch; `en_run`, `np_pass`, `np_iter`, `npAcc_iff`, `inc_cover`,
`dec_pad`, `dec_length`, `check_computes` read in source).

- **State.** `EState` = used fuel, unused fuel, instance `x`, counter `c`,
  flag; `encSt` writes it as one string. The counter denotes the certificate
  `dec c` (drop leading `false`s and one `true`).
- **Round.** `np_pass` proves that one pass of the finite-state map `upδ`
  started from `upIni (V (x, dec c))` turns `encSt b` into
  `encSt (npRound V b)`, where `npRound` uses one fuel mark, replaces `c` by
  `inc c`, and ors `V (x, dec c)` into the flag; the pass reports "last
  round" exactly when no unused fuel was left.
- **Machine.** `enum_computes` is a general combinator: given a machine for a
  Boolean `g` of states within `τ`, a round map `R` realised by a pass, and a
  proof that from `start a` round `k` is the first last one with
  `k + 1 ≤ N(length)`, the function `a ↦ R^[k+1] (start a)` is computed within
  `N n * (2 n + τ n + 3) + 2 n + 2`. Its hypotheses are discharged in
  `search_computes` with `k = 2^(P(n) + n)` (the amount of fuel) and
  `N = id` (the state is longer than the number of rounds). The embedded
  machine is the fixed machine of `hg`; it is re-run each round from its
  initial configuration, which is legitimate because Mathlib's halting
  configuration has empty work stacks and the initial internal state.
- **Result.** `np_iter` gives the flag after `j` rounds as `npAcc V x c₀ j`,
  and `npAcc_iff` identifies it with `∃ i < j, V (x, dec (inc^[i] c₀)) = true`.
  With `c₀` the zero counter of length `P(n) = p(n) + 1` and
  `j = 2^(P(n) + n) + 1`:
  - *Every short certificate is tried.* For `|c| ≤ p(n)` the counter
    `false^(p(n) − |c|) ++ true :: c` has length `P(n)` and decodes to `c`
    (`dec_pad`); `inc_cover` gives `i < 2^(P(n))` with `inc^[i] 0` equal to
    it; and `2^(P(n)) ≤ 2^(P(n)+n) < j`.
  - *Nothing else is tried.* `dec_length` and `inc_iter_length` give
    `|dec (inc^[i] c₀)| ≤ P(n) − 1 = p(n)` for every `i`.

  The last 25 lines of the proof are exactly these two directions, ending in
  `x ∈ L ↔ (npEnd V P x).flag = true` through the defining equivalence of
  `InNP`. So the decider computes `∃ c, |c| ≤ p(|x|) ∧ V (x, c)` and nothing
  weaker or stronger.

**Why `inNP_strict` is not needed.** `inNP_strict` normalises a verifier so
that it rejects over-long certificates. That is needed only when a search
over-approximates the certificate space (for example all strings of some
convenient length), because then an accepted over-long certificate would
give a false positive. Here the encoding "leading `true` marks the start" lets
counters of one fixed length `p(n) + 1` denote exactly the strings of length
at most `p(n)`, so the search space is exactly the quantifier range in the
definition of `InNP`, and the arbitrary given verifier can be used as it is.
The counter wraps around (there are more rounds than counter values) and the
all-`false` counter also denotes the empty certificate; both only repeat
tests of legitimate certificates.

**Time.** Each round costs the polynomial time of `check_computes` on a state
of length `2^(P(n)+n) + n + P(n) + 1`; bounds are tracked with `PB`
("polynomially bounded") and `EP` ("bounded by `2^poly`"), which are closed
under the operations used (`EP.add`, `EP.mul`, `EP.eval`). The three uses of
`ep_comp` each discharge their length and monotonicity side conditions by
proved lemmas. The exponent is not optimised and the docs do not claim it is.

## 2. `FormalConjecturesBridge.lean`

### 2.1 The copy versus upstream

Upstream originals (local snapshot): `BitstringEncoding.lean`,
`Complexity.lean`, `PvsNP.lean`, `ComplexityClasses.lean`. Their git blob
hashes, computed with `git hash-object`, are `ce319e3c…`, `9371e770…`,
`28d97415…`, `70aeafcc…`: **identical** to the four hashes quoted in the file
header and to the entries of the snapshot's tree listing (root tree
`5f2098d5…`). The snapshot's `lean-toolchain` is `leanprover/lean4:v4.36.0`.

`diff` of (upstream `BitstringEncoding.lean` followed by `Complexity.lean`)
against the text between `namespace FC` and `end FC`:

- **Lines in the copy that are not upstream: three**, all comments
  (`/-! ### From … BitstringEncoding.lean -/`, `/-! ### From … Complexity.lean -/`,
  `/-! End of the copied material. -/`).
- **Upstream lines absent from the copy** (every other hunk is a pure
  deletion):
  - licence comments, `module`, the `import` lines, both module docstrings,
    `@[expose] public section`;
  - `open Computability` (BitstringEncoding) and `open Computability Turing`
    (Complexity); the copy sits under this file's `open Turing Computability`;
  - `section BitstringEncodings` / `end BitstringEncodings`;
  - `namespace ComplexityTheory` / `end ComplexityTheory` (replaced by the
    enclosing `namespace FC`);
  - declarations: `ofLeftInverse`, the instances for `ℕ`, sigma types,
    `Multiset`, `Sym2`, `Finset`, `ℕ+`, `Fin n`, `ℤ`, `ℚ`, `SimpleGraph`, and
    `encodingOrder`, `ofSubtype`, `bitEncode_simpleGraph`, `BPP`.

This agrees with the file header's list of deviations. Every retained
declaration, including docstrings, proofs, the `@[simp]` attributes and one
`private theorem`, is textually identical. The definitions that matter
(`DecisionProblem`, `IsPolyTimeWithEncoding`, `IsPolyTime`, `P`, `NP`, `coNP`,
the class, the instances for `Bool`, `α × β`, `List α`, `delimit`) are all in
the identical part. None of the omitted declarations is used by `P`, `NP` or
`coNP`: these only need the encodings of `List Bool`, `List Bool × List Bool`
and `Bool`.

The elaborated forms (scratch, full names) resolve every identifier to the
expected constant: `Computability.Encoding`, `Turing.TM2ComputableInPolyTime`,
`Polynomial.eval`; the extra `open Turing` creates no ambiguity. The repository
has no other `P`, `NP`, `Encoding` or `delimit`.

### 2.2 Bridge statements

```text
fc_P_iff    : ∀ (L : FC.DecisionProblem), L ∈ FC.P    ↔ InP    {x | L x = true}
fc_NP_iff   : ∀ (L : FC.DecisionProblem), L ∈ FC.NP   ↔ InNP   {x | L x = true}
fc_coNP_iff : ∀ (L : FC.DecisionProblem), L ∈ FC.coNP ↔ InCoNP {x | L x = true}
fc_P_ne_NP_iff : FC.P ≠ FC.NP ↔ PNeNP
fc_P_eq_NP_iff : FC.P = FC.NP ↔ PEqNP
fc_P_subset_NP : FC.P ⊆ FC.NP
fc_coP_eq_P : {L | Lᶜ ∈ FC.P} = FC.P
fc_P_subset_coNP : FC.P ⊆ FC.coNP
fc_P_ne_NP_of_NP_ne_coNP : FC.NP ≠ FC.coNP → FC.P ≠ FC.NP
fc_P_ne_NP_iff_not_inP_U : FC.P ≠ FC.NP ↔ ¬InP Universal.U
fc_exists_npComplete : ∃ U ∈ FC.NP, ∀ L ∈ FC.NP, ∃ r, FC.IsPolyTime r ∧ ∀ x, L x = U (r x)
fc_P_eq_NP_of_complete_mem_P : ∀ {U : FC.DecisionProblem},
  (∀ L ∈ FC.NP, ∃ r, FC.IsPolyTime r ∧ ∀ x, L x = U (r x)) → U ∈ FC.P → FC.P = FC.NP
fc_P_ne_NP_of_not_inPPoly : (∃ L ∈ FC.NP, ¬InPPoly {x | L x = true}) → FC.P ≠ FC.NP
FCBridge.isPolyTime_decider_iff  : FC.IsPolyTime f ↔ Nonempty (TM2ComputableInPolyTime encodeBits encodeBool f)
FCBridge.isPolyTime_verifier_iff : FC.IsPolyTime R ↔ Nonempty (TM2ComputableInPolyTime encodePair encodeBool R)
FCBridge.isPolyTime_map_iff      : FC.IsPolyTime r ↔ Nonempty (TM2ComputableInPolyTime encodeBits encodeBits r)
```

No hidden hypotheses. Remarks:

- The upstream classes are sets of **functions** `List Bool → Bool`; the
  repository's are predicates on **sets** of strings. The translation
  `L ↦ {x | L x = true}` is a bijection (classically; `exists_decisionProblem`),
  and `fc_P_ne_NP_iff` uses it in both directions correctly: for "⇐" the NP
  language is replaced by its characteristic function before the classes are
  compared.
- `fc_NP_iff` is two lines because the two NP definitions have the same shape
  (`L x ↔ ∃ w, |w| ≤ p(|x|) ∧ R (x, w)`, with the Boolean coerced by `= true`);
  only the verifier's input encoding differs, which is
  `isPolyTime_verifier_iff`.
- The three statements that upstream's `ComplexityClasses.lean` lists as
  textbook facts (`P_subset_NP`, `coP_eq_P`, `P_subset_coNP`) have, as
  written upstream, exactly the forms of `fc_P_subset_NP`, `fc_coP_eq_P`,
  `fc_P_subset_coNP`.
- The classes are not trivial: scratch `fc_P_ne_univ : FC.P ≠ Set.univ`.

**Complement.** On `FC.DecisionProblem = List Bool → Bool`, `Lᶜ` is the
pointwise complement of the Pi instance over the Boolean algebra `Bool`,
that is pointwise `not`. Scratch:

```lean
example (L : FC.DecisionProblem) (x : List Bool) : Lᶜ x = !L x := rfl
example (L : FC.DecisionProblem) : Lᶜ = fun x => !L x := rfl
```

`fc_coNP_iff` and `fc_coP_eq_P` both prove
`{x | Lᶜ x = true} = complement {x | L x = true}` (by `change (!L x) = true ↔
¬ L x = true; simp`) and then use `InCoNP L = InNP (complement L)`,
respectively `inP_complement`. `fc_coP_eq_P` gets the reverse inclusion from
`compl_compl`. This is handled correctly.

### 2.3 The toolchain caveat

PROGRESS and the file header say that the copies are elaborated under Lean
v4.35.0 and this repository's Mathlib, that upstream is on v4.36.0, and that
equality of meaning "rests on reading the texts side by side, not on a machine
check". For `formal-conjectures` this is accurate and is the right caveat. It
is incomplete in one respect: the copied text is only half of the meaning. The
other half is Mathlib's `TM2ComputableInPolyTime`, `FinTM2`,
`Computability.Encoding`, `encodeBool` and `Polynomial`, which are taken from
the local pin (Mathlib rev `56a00585…`), not from upstream's. The header
asserts that these "have the same shape in both pins". I could not check that
(upstream's Mathlib was not available), and "reading the texts side by side"
does not cover it. See D4.

## 3. `LeftToSolve.lean`

### 3.1 The copy versus upstream

`diff` of upstream `opg-p-vs-np.lean` (inside `namespace OMA.S_opg_p_vs_np`)
against the first `namespace LTS … end LTS` block:

- upstream line `open Computability Turing` is absent (the copy sits under
  this file's `open Turing Computability`);
- upstream `theorem main : PClass ≠ NPClass := by sorry` and its docstring are
  absent (deliberately, and stated in the header).

Nothing else differs: the six definitions and their docstrings are identical.
Upstream has `import Mathlib`; this file imports specific modules. The
elaborated forms resolve to `Turing.TM2ComputableInPolyTime`,
`Computability.encodeBool`, root `id`, `Polynomial.eval`. The header does not
record an upstream commit or blob hash; the problem record in the snapshot
gives `upstreamCommit 9097e2f9…` and the snapshot file's blob hash is
`ef559cc5…` (D5).

### 3.2 `LTS.R3_H3`

Source statement:

```lean
theorem R3_H3 : ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTimeDecision D →
    (fun x : List Bool => D (encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true)) ∈
      {L : List Bool → Bool | ∃ (q : Polynomial ℕ) (c : Turing.TM2ComputableInTime id encodeBool L),
        ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}
```

Compared by program with the statement of step `opg-p-vs-np.R3.H3` in the
snapshot of the upstream problem record and with the text supplied for this
audit: **identical after normalising whitespace** (the only difference is
where one line is broken), so character-for-character modulo line breaks and
namespace. The upstream text also elaborates against the `LTS` copies to a
type that `LTS.R3_H3` inhabits (scratch `example … := LTS.R3_H3`).

One limit: upstream states H3 inside a reduction module
(`OMAReductions.R_opg_p_vs_np_R3`) whose `open` lines I did not have. If that
module resolved `encodeBool`, `id`, `IsPolyTimeDecision` or
`encodeBitsWithEnd` differently from `Computability.encodeBool`, root `id` and
the statement file's definitions, the match would fail; there is no reason to
expect that.

**Not vacuous, not trivially true.**

- `IsPolyTimeDecision D` is satisfiable: by `lts_PClass_iff` it is
  `InP {x | D x = true}`, and the repository has languages in P.
- Membership on the right cannot hold "because `c.time` is unconstrained".
  Mathlib's `TM2ComputableInTime` (printed in scratch) has a field
  `outputsFun : (a : α) → TM2OutputsInTime tm (…ea a) (some (…eb (f a))) (time (ea a).length)`,
  and `TM2OutputsInTime` is `EvalsToInTime`: a number `steps` with
  `steps ≤ time(|input|)` and a proof that `steps` iterations of the step
  function from the initial configuration give the halting configuration with
  the encoded output. So `c.time n ≤ 2^q(n)` really bounds the running time.
- The right-hand class is exactly EXP and is not everything. Scratch:

  ```lean
  theorem r3_class_iff (L : List Bool → Bool) :
      L ∈ {L | ∃ (q : Polynomial ℕ) (c : Turing.TM2ComputableInTime id encodeBool L),
            ∀ n, c.time n ≤ 2 ^ q.eval n} ↔ InEXP {x | L x = true}
  theorem r3_class_ne_univ : ∃ L : List Bool → Bool, L ∉ {L | ∃ q c, …}
  theorem r3_h3_repo (p : Polynomial ℕ) (D : List Bool → Bool) (hD : InP {x | D x = true}) :
      InEXP {x | D (LTS.encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true) = true}
  ```

  So in the repository's vocabulary `R3_H3` says: if `D` is in P then
  `x ↦ D(enc(x) 1^(2^p(|x|)))` is in EXP. That is the standard padding upper
  bound. It is easy mathematics and a real machine construction; it is not an
  open problem and has no bearing on `PClass ≠ NPClass`.

**Pipeline** (statements printed in scratch or read in source):

| Stage | Statement | Bound |
| --- | --- | --- |
| pad | `Universal.padPoly`: `x ↦ none^(p(n)) ++ x.map some` | polynomial |
| selective doubling | `pd_run`: `pdMachine t d` goes from `initList y` to `haltList (pdFun t d y)` in at most `4·2^n + 4n + 4` steps; `pdComputes` packages it as `ComputesWithin id id (pdFun t d) …`; `pdFun_padF`: with `d = Option.isNone` the result is `x.map some ++ none^(2^p(n))` | exponential |
| transducer | `fin_eq : trRun finδ finFin false (x.map some ++ replicate N none) = encodeBitsWithEnd x ++ replicate N true` | linear in its input |
| decider | the given machine for `D`, `ComputesWithin.of_poly` | polynomial in `2n + 1 + 2^p(n)` |

`expComputes_comp` composes a `2^poly` stage with a stage of monotone time
`T₂`, given a length bound `ℓ` with `ℓ` and `T₂ ∘ ℓ` both `ExpPoly`; each use
discharges these by `expPoly_add`, `expPoly_mul`, `expPoly_two_pow`,
`expPoly_eval`. `ExpPoly` is closed under the operations claimed
(`expPoly_add/mul/pow/eval` read; `expPoly_eval` is by polynomial induction).
The final line turns `ComputesWithin … T` with `T n ≤ 2^q(n)` into the
upstream set membership. This is the pipeline the header describes.

### 3.3 Bridge

```text
lts_PClass_iff  : ∀ (L : List Bool → Bool), L ∈ LTS.PClass  ↔ InP  {x | L x = true}
lts_NPClass_iff : ∀ (L : List Bool → Bool), L ∈ LTS.NPClass ↔ InNP {x | L x = true}
lts_PClass_subset_NPClass : LTS.PClass ⊆ LTS.NPClass
lts_main_iff : LTS.PClass ≠ LTS.NPClass ↔ PNeNP
lts_main_iff_not_inP_U : LTS.PClass ≠ LTS.NPClass ↔ ¬InP Universal.U
```

`IsPolyTimeDecision` is literally the machine condition of `InP`
(`encodeBits` is the identity), so `lts_PClass_iff` only identifies the
decider with `L`. For NP the pair encodings differ
(`encodeBitsWithEnd x ++ w` versus tagged symbols) and are translated by two
transducers (`toBit_eq`, `ofBit_eq`, `recode`). `lts_main_iff` has the same
structure as `fc_P_ne_NP_iff` and is correct in both directions. The header
rightly says the last two "are equivalences between unproved statements".

## 4. Holes

Text search of the three files for `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`,
`set_option`, `macro`, `notation`, `#eval`, `import all`, `partial`,
`decreasing_by`, `local`, `scoped`, `attribute`: **none** (the word "instance"
in prose and the `#print axioms` lines aside).

- Attributes: `@[expose] public section` (module system) in each file;
  `@[simp]` on three stack lemmas in `ExpTime.lean`; `@[simp]` on five lemmas
  inside the `FC` copy, as upstream.
- `private`: one, `FC.BitstringEncoding.undelimitBlocksAux_flatten_delimit`,
  copied from upstream.
- Instances: `Fintype` for the files' own finite enumerations (`EnPh`, `Sym`,
  `D3`, `D9`, `PdK`, `PdL`), by explicit lists; and the three copied
  `FC.BitstringEncoding` instances (`Bool`, `α × β`, `List α`). The latter are
  instances of a class that exists only in `FC`, so they cannot affect
  instance search elsewhere. The three files are imported only by the root
  module `PvsNpCertificates.lean`.
- `Classical`: `open Classical in` before `lts_main_iff`; `classical` in
  `exists_decisionProblem`; `by_cases`/`by_contra` in the disjunction and the
  bridge theorems. All are needed only to pass between a set of strings and
  its characteristic Boolean function, or for the case split on `PEqNP`.
- `noncomputable`: one, `LTSAux.pdMachine`.

**Does any machine depend on the input through choice?** No. As in the
previous audit, a value of `TM2ComputableInTime ea eb f` has one field
`tm : FinTM2` fixed before any input; the input appears only in the proof
field `outputsFun`. In `enum_computes` the machine is
`enTM Mg.tm A S …`, built from the one machine `Mg` of the hypothesis and
from `ini`, `δ`, `fin`; in `pdComputes` it is `pdMachine t d`. The
existential eliminations (`obtain ⟨V, p, ⟨hV⟩, hL⟩ := h` in `inEXP_of_inNP`,
`rintro p D ⟨hD⟩` in `R3_H3`) pick a verifier or decider once, depending on
the language only. `Nonempty.some`/`.some` is used to turn the existence of a
run on input `a` into the data field `outputsFun a` (in `enum_computes` and
`pdComputes`); that selects a step count, not a machine. Scratch axiom reports:
`pdProg`, `upδ`, `npRound`, `fin_eq` use no axioms; `enProg`, `enTM`,
`pdMachine` report the standard three through Mathlib's structures.

## 5. Recompilation

Each file recompiled with `./lakew env lean PvsNpCertificates/<File>.lean`:
exit 0, empty stderr, and `diff` against
`formalization/evidence/replay-<File>.txt` reports **no difference** for all
three (12, 18 and 6 lines, each `[propext, Classical.choice, Quot.sound]`).

## 6. Documented names and `#print axioms` lines

| Declaration | Named in | Line |
| --- | --- | --- |
| `InEXP` (definition) | PROGRESS, LEAN_VERIFICATION | **no** (scratch: standard three) |
| `inEXP_of_inP`, `inEXP_of_inNP`, `exists_inEXP_not_inP`, `pNeNP_or_np_ne_exp` | PROGRESS, LEAN_VERIFICATION | yes |
| `inEXP_of_inCoNP` | PROGRESS | yes |
| `DecidableInTime.mono`, `inEXP_complement`, `pNeNP_or_np_ssubset_exp` | file header only; **named in no document** | yes |
| `ExpTime.en_run`, `enum_computes`, `front_computes`, `search_computes` | file header | yes |
| `ExpTime.inc_cover`, `check_computes`, `np_pass`, `front_eq` | file header | **no** (`inc_cover` in scratch: standard three) |
| `fc_P_iff`, `fc_NP_iff`, `fc_P_ne_NP_iff` | PROGRESS, LEAN_VERIFICATION | yes |
| `fc_P_subset_NP`, `fc_coP_eq_P`, `fc_P_ne_NP_of_NP_ne_coNP`, `fc_exists_npComplete`, `fc_P_ne_NP_of_not_inPPoly` | PROGRESS | yes |
| `fc_coNP_iff`, `fc_P_eq_NP_iff`, `fc_P_subset_coNP`, `fc_P_ne_NP_iff_not_inP_U`, `fc_P_eq_NP_of_complete_mem_P`, `inP_iff_fc`, `inNP_iff_fc`, `FCBridge.isPolyTime_*_iff` | file header | yes |
| `FC.P`, `FC.NP`, `FC.coNP` (definitions) | PROGRESS | **no** (scratch: standard three) |
| `LTS.R3_H3`, `lts_PClass_iff`, `lts_NPClass_iff`, `lts_main_iff` | PROGRESS, LEAN_VERIFICATION | yes |
| `lts_PClass_subset_NPClass`, `lts_main_iff_not_inP_U` | file header | yes |
| `LTS.PClass`, `LTS.NPClass` (definitions) | PROGRESS | **no** (scratch: standard three) |
| `LTSAux.pd_run`, `fin_eq`, `expPoly_eval` | file header | **no** (scratch: standard three; `fin_eq` none) |

## 7. Defects and documentation

No Lean defect. Severity is for the documentation unless stated.

**D1 (low–medium). "A genuine theorem about the statement" oversells the
disjunction.** `docs/PROGRESS.md`: "This is a genuine theorem about the
statement, and a classical one; it does not say which inclusion is strict."
The theorem is true and unconditional, but (section 1.3) it is a five-line
case split on top of P ≠ EXP, it uses neither inclusion, it holds whichever
way P versus NP goes, and it is equivalent to "if EXP ⊆ NP then P ≠ NP".
"Genuine theorem about the statement" invites the reading that something has
been learned about `PNeNP`. Replace by:

> This is an unconditional theorem whose statement mentions `PNeNP`, but it is
> not information about `PNeNP`: it is a short corollary of P ≠ EXP (case
> split on `PEqNP`), equivalent to "if every EXP language is in NP then
> P ≠ NP", and it holds whichever way P versus NP is resolved. It is classical
> and does not say which alternative holds.

**D2 (low). The explanation belongs to `pNeNP_or_np_ssubset_exp`, which the
documents do not name.** `docs/PROGRESS.md`: "`pNeNP_or_np_ne_exp : PNeNP ∨ ∃
L, InEXP L ∧ ¬ InNP L`. In words: **P ≠ NP or NP ≠ EXP.** Since P ⊆ NP ⊆ EXP
and P ≠ EXP, at least one inclusion is strict." Accurate mathematics, proved
by the repository, but the named theorem contains neither inclusion and its
proof uses neither. Replace by:

> `pNeNP_or_np_ne_exp : PNeNP ∨ ∃ L, InEXP L ∧ ¬ InNP L`: P ≠ NP, or some EXP
> language is not in NP. Its proof uses only P ≠ EXP.
> `pNeNP_or_np_ssubset_exp` adds the inclusion NP ⊆ EXP, and with
> `inP_imp_inNP` this is the usual statement: in P ⊆ NP ⊆ EXP at least one
> inclusion is strict.

and add `pNeNP_or_np_ssubset_exp`, `inEXP_of_inCoNP`, `inEXP_complement` and
`DecidableInTime.mono` to the `ExpTime.lean` entry of
`docs/LEAN_VERIFICATION.md`. `README.md` ("P ⊆ NP ⊆ EXP with P ≠ EXP, so
P ≠ NP or NP ≠ EXP", in the row "Sanity checks on those definitions") is
accurate as worded and correctly placed.

**D3 (low–medium). "An open step of an upstream reduction".**
`docs/PROGRESS.md`: "It also proves `LTS.R3_H3`, an open step of an upstream
reduction of that problem: … That step is a machine-construction fact, not
progress on the problem; the reduction's remaining hypothesis is NEXP ⊄ EXP,
which is open." Three points. (a) "Open" here means "listed as unsolved on the
upstream site at the snapshot" (confirmed in the problem record: `R3.H3`
unsolved, `R3.H2` solved, `R3.H1` unsolved); next to "which is open" two lines
later it reads as "open problem", which it is not. (b) What is proved is the
statement for the local copies; the upstream reduction module is not copied
and the upstream checker has not seen this proof. (c) "NEXP ⊄ EXP" is an
informal reading of `R3.H1` (a polynomial-time verifier with witnesses of
length up to `2^p(|x|)`, and a language outside the EXP class of section
3.2); it is a fair reading but is not formalized. Replace by:

> It also proves `LTS.R3_H3`: the statement of step `opg-p-vs-np.R3.H3` of a
> reduction posted upstream, which the upstream site listed as not yet proved
> on 2026-12-24. The statement is proved here for the local copies of the
> definitions; it has not been submitted to or checked by upstream. It is the
> textbook padding bound (if `D` is in P then `x ↦ D(enc(x) 1^(2^p(|x|)))` is
> in EXP), a machine-construction fact and not progress on the problem. The
> other unproved step of that reduction, `R3.H1`, reads informally as
> NEXP ⊄ EXP, a well-known open problem.

**D4 (low). The toolchain caveat omits Mathlib's definitions and is vague for
Left to Solve.** `docs/PROGRESS.md`: "Caveat: the copies are elaborated under
this repository's Lean v4.35.0 and Mathlib, while upstream is on v4.36.0. That
the copies mean the same as the upstream declarations rests on reading the
texts side by side, not on a machine check." Accurate for `formal-conjectures`
(the snapshot's `lean-toolchain` is v4.36.0). But (i) side-by-side reading
covers only the copied text, not Mathlib's `TM2ComputableInPolyTime`,
`FinTM2`, `Encoding`, `encodeBool`, which come from the local pin; the file
header's assertion that these "have the same shape in both pins" was not
checked by this audit and is not evidenced in the repository; (ii) the
paragraph also covers `LeftToSolve.lean`, but the toolchain and Mathlib of the
Left to Solve repository are recorded nowhere (the snapshot's
`lean-toolchain` is the `formal-conjectures` one). Replace by:

> Caveat: the copies are elaborated under this repository's Lean v4.35.0 and
> Mathlib. `formal-conjectures` is on Lean v4.36.0 with a different Mathlib;
> the toolchain of the Left to Solve repository is not recorded here. The
> copied text was compared with upstream by `diff`
> ([audit](../research/reports/2026-12-24-exptime-bridges-independent-audit.md)).
> That Mathlib's machine definitions (`TM2ComputableInPolyTime`, `FinTM2`,
> `Encoding`) are the same in the upstream pins has not been checked. So the
> theorems are about the local copies; their transfer to the upstream
> declarations is not machine-checked.

The decisive check would be to compile the bridge against upstream's pin, or
to state the bridge in a fork of upstream.

**D5 (low). Provenance of the Left to Solve copy is not pinned.** The `FC`
header quotes tree and blob hashes (verified). The `LTS` header quotes none.
Add to the header of `LeftToSolve.lean` (comment-only): upstream commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` (from the problem record) and the
blob hash `ef559cc510e53095e2af9c24422a61301d12c77d` of
`statements/opg-p-vs-np.lean` (computed from the snapshot; to be confirmed
against the upstream repository).

**D6 (low). Two phrases in the PROGRESS description of the `FC` copy.**
(a) "with only the namespace changed and unneeded instances omitted": also
omitted are four non-instance declarations (`ofLeftInverse`, `encodingOrder`,
`ofSubtype`, `bitEncode_simpleGraph`), `BPP`, the file headers and `open`
lines, and three comment lines are added. The file header lists all of this
correctly. Replace by "with only the namespace changed and declarations not
needed for P, NP and coNP omitted (list in the file header)". (b) "(the
statement behind the Millennium-prize entry on Left to Solve)": I could not
confirm this from the materials available. The one Left to Solve record I saw
for P versus NP (`opg-p-vs-np`) has its own definitions, sourced from Open
Problem Garden, which is why `LeftToSolve.lean` exists. Either cite the entry
or replace by "(its `ComplexityTheory.P_ne_NP`, the Millennium-problem
statement of that project)".

**D7 (low, evidence). Definitions and some header-named lemmas have no
`#print axioms` line.** `docs/LEAN_VERIFICATION.md` lists `InEXP`; the replay
tool checks only declarations with a line. Add lines for `InEXP`, `FC.P`,
`FC.NP`, `FC.coNP`, `LTS.PClass`, `LTS.NPClass`, `ExpTime.inc_cover`,
`ExpTime.check_computes`, `LTSAux.pd_run`, `LTSAux.pdComputes`,
`LTSAux.fin_eq` (scratch result: standard three or fewer for those printed).
Same gap class as D4 of the previous audit.

**D8 (low, source comments).** (a) Docstring of
`fc_P_eq_NP_of_complete_mem_P`: "Upstream P = NP holds exactly when the
NP-complete problem is in upstream P" but the theorem is one implication.
Replace "holds exactly when" by "holds if" (the converse is immediate from
`U ∈ FC.NP` but is not stated). (b) Header of `LeftToSolve.lean`: "it
relativizes" is stated as fact; the repository has no oracle machines. Use the
wording adopted after the previous audit: "informally, a padding argument of
the kind that relativizes".

**Status lines to update** (not defects): `docs/PROGRESS.md` "Status:
**kernel-checked; not yet independently audited.**" in both sections, with a
link to this report.

**Sentences checked and found fair:**

- "The NP case builds one machine that enumerates every certificate up to the
  length bound with a binary counter and runs the verifier on each, driven by
  `2^(poly)` units of unary fuel." Accurate (section 1.4).
- "The two developments use the same machine notion and differ only in how
  inputs are encoded on the stacks; the proof translates encodings with
  finite-state transducers." Accurate.
- "definitions copied verbatim into the namespace `LTS`". Accurate (section
  3.1).
- "Nothing here proves or refutes P ≠ NP." Accurate.
- "Whether and how this is contributed upstream is the maintainer's decision;
  nothing has been submitted as of this writing." Not checkable by me; nothing
  in the repository contradicts it.
- `ExpTime.lean` header, "What this is and is not". Accurate, and better
  worded than PROGRESS on D1.

## Unresolved, and next concrete steps

1. **Meaning under upstream's pins** (D4). Not checked. Test: build
   `FormalConjecturesBridge.lean` Part 1 against upstream's Lean v4.36.0 and
   Mathlib, or `#print` `Turing.TM2ComputableInPolyTime`, `Turing.FinTM2` and
   `Computability.Encoding` in both pins and compare.
2. **Upstream reduction module for `R3`.** Obtain
   `OMAReductions.R_opg_p_vs_np_R3`, confirm that `H3` there elaborates to the
   same term (its `open` lines), and read `R3.H1` and the reduction theorem
   before repeating "the remaining hypothesis is NEXP ⊄ EXP".
3. **Line-by-line reading of the two hand-written machines** (`enTM`,
   `pdMachine`) was not done; their run lemmas are kernel-checked and their
   statements are as described.

## Appendix: scratch file

Compiled with `./lakew env lean <file>` from `formalization/` (plain
`import`s of the three audited modules, `NotAllInP` and `Mathlib.Tactic`),
exit 0. Not part of the repository. Core content:

```lean
open PvsNpCertificates Turing Computability

example (L : FC.DecisionProblem) (x : List Bool) : Lᶜ x = !L x := rfl

theorem exists_not_inEXP : ∃ L : Language Bool, ¬ InEXP L := by
  obtain ⟨L, hL⟩ := exists_not_tm2Decidable
  refine ⟨L, ?_⟩
  rintro ⟨p, d, hd, M, -⟩
  exact hL ⟨d, hd, ⟨M.toTM2Computable⟩⟩

theorem p_ssubset_exp : {L : Language Bool | InP L} ⊂ {L | InEXP L} := by
  refine ⟨fun L h => inEXP_of_inP h, fun h => ?_⟩
  obtain ⟨L, hL, hn⟩ := exists_inEXP_not_inP
  exact hn (h hL)

theorem p_ssubset_np_or_np_ssubset_exp :
    {L : Language Bool | InP L} ⊂ {L | InNP L} ∨ {L : Language Bool | InNP L} ⊂ {L | InEXP L} := by
  obtain ⟨hsub, h | h⟩ := pNeNP_or_np_ssubset_exp
  · left
    obtain ⟨L, hL, hn⟩ := h
    exact ⟨fun L h => inP_imp_inNP L h, fun hh => hn (hh hL)⟩
  · right
    obtain ⟨L, hL, hn⟩ := h
    exact ⟨fun L h => hsub L h, fun hh => hn (hh hL)⟩

-- the disjunction from P ≠ EXP alone
example (hdiag : ∃ L : Language Bool, InEXP L ∧ ¬ InP L) :
    PNeNP ∨ ∃ L : Language Bool, InEXP L ∧ ¬ InNP L := by
  by_cases h : PEqNP
  · obtain ⟨L, hL, hn⟩ := hdiag
    exact Or.inr ⟨L, hL, fun hNP => hn (h L hNP)⟩
  · exact Or.inl (pNeNP_iff_not_pEqNP.mpr h)

theorem r3_class_iff (L : List Bool → Bool) :
    L ∈ {L : List Bool → Bool | ∃ (q : Polynomial ℕ)
        (c : Turing.TM2ComputableInTime id encodeBool L), ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n} ↔
      InEXP {x | L x = true} := by
  constructor
  · rintro ⟨q, c, hc⟩
    exact ⟨q, (decidableInTime_iff_computesWithin _ _).mpr ⟨L, fun x => Iff.rfl, c, hc⟩⟩
  · rintro ⟨q, h⟩
    obtain ⟨d, hd, c, hc⟩ := (decidableInTime_iff_computesWithin _ _).mp h
    have e : d = L := by
      funext x
      have := hd x
      rw [Bool.eq_iff_iff]
      exact this.symm
    subst e
    exact ⟨q, c, hc⟩

theorem r3_class_ne_univ : ∃ L : List Bool → Bool,
    L ∉ {L : List Bool → Bool | ∃ (q : Polynomial ℕ)
        (c : Turing.TM2ComputableInTime id encodeBool L), ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n} := by
  classical
  obtain ⟨S, hS⟩ := exists_not_inEXP
  refine ⟨fun x => decide (x ∈ S), fun h => hS ?_⟩
  have := (r3_class_iff _).mp h
  have e : {x | (fun x => decide (x ∈ S)) x = true} = S := by
    ext x; exact decide_eq_true_iff
  rwa [e] at this

theorem r3_h3_repo (p : Polynomial ℕ) (D : List Bool → Bool) (hD : InP {x | D x = true}) :
    InEXP {x | D (LTS.encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true) = true} :=
  (r3_class_iff _).mp (LTS.R3_H3 p D ((lts_PClass_iff D).mpr hD))
```

All report `[propext, Classical.choice, Quot.sound]`.
