# An NP-complete language exists; closure properties; Shannon's bound

Date: 2026-12-24.

## Plain-language summary

Three further pieces were added to the Lean development around the statement
of P versus NP. None of them is progress on the question itself; all are
classical results, now machine-checked for this repository's definitions.

1. Some explicitly defined language `U` is NP-complete, and for it "P = NP" is
   the same as "`U` is in P". (That *some* language has the latter property
   would be trivial; the content is that `U` is NP-complete and explicit.)
2. P and NP have the usual closure properties, and P = NP would imply
   NP = coNP.
3. Shannon's counting argument: for every number of inputs, some Boolean
   function needs a large circuit.

## Exact statements

```lean
theorem exists_npComplete : ∃ B : Language Bool, NPComplete B
theorem exists_npComplete_pEqNP_iff : ∃ B : Language Bool, NPComplete B ∧ (PEqNP ↔ InP B)

theorem inNP_of_reducible {A B : Language Bool} : PolyTimeReducible A B → InNP B → InNP A
theorem inP_inf {A B : Language Bool} : InP A → InP B → InP (A ⊓ B)      -- also sup, and NP
theorem inNP_iff_inCoNP_of_pEqNP (h : PEqNP) (L : Language Bool) : InNP L ↔ InCoNP L
theorem pNeNP_of_inNP_ne_inCoNP {L : Language Bool} (h : ¬ (InNP L ↔ InCoNP L)) : PNeNP

theorem exists_computedBySize (n : ℕ) (f : (Fin n → Bool) → Bool) : ∃ s, ComputedBySize n s f
theorem exists_function_with_large_min_size (n : ℕ) (hn : 1 ≤ n) :
    ∃ (f : (Fin n → Bool) → Bool) (s : ℕ), 2 ^ n / (4 * n) < s ∧
      ComputedBySize n s f ∧ ∀ t, t < s → ¬ ComputedBySize n t f
```

Sources: [`Universal.lean`](../../formalization/PvsNpCertificates/Universal.lean),
[`Closure.lean`](../../formalization/PvsNpCertificates/Closure.lean),
[`Circuits.lean`](../../formalization/PvsNpCertificates/Circuits.lean),
[`CircuitsComplete.lean`](../../formalization/PvsNpCertificates/CircuitsComplete.lean).

## Verification level

- **Kernel-checked.** After a full `./formalization/lakew build`,
  `python3 scripts/verify_lean_certificates.py --no-build` passed 117 explicit
  axiom checks across 19 registered sources on 2026-12-24; every report lists
  at most `propext`, `Classical.choice`, `Quot.sound`. The tool rejects
  sources containing `sorry`, `admit`, `set_option` or `native_decide`.
- **Statement checks.** For `exists_npComplete` the synthesizing agent
  confirmed in a separate file that the statement elaborates to
  `∃ B, PvsNpCertificates.NPComplete B`, that `NPComplete` and `NPHard` unfold
  to the definitions of `Composition.lean`, and that `Universal.lean` defines
  no competing `NPComplete`, `NPHard`, `InNP`, `InP`, `PEqNP` or
  `PolyTimeReducible`.
- **Independent audits.** `Closure.lean`, `Circuits.lean` and `Counting.lean`:
  audited ([report](2026-12-24-closure-circuits-independent-audit.md)); one
  gap found and closed (completeness of the circuit model). `Universal.lean`:
  audited afterwards ([report](2026-12-24-np-complete-independent-audit.md)),
  no defect affecting the theorems. `CircuitsComplete.lean`: ported from that
  audit, not separately reviewed (update 2026-12-25: the source is Appendix A
  of the first of these two reports; the file was reviewed in
  [a later report](2026-12-25-reduction-sanity-circuits-complete-independent-audit.md)).

## How the NP-completeness proof goes

The witness `U` is a universal bounded-halting language. An instance carries,
in unary, a step budget, a tape-cell budget and the transition table of a
single-tape machine, then an input. It is in `U` when some certificate of
length at most the instance length makes the encoded machine halt and accept
within the budgets.

- *In NP:* a single hand-written eight-stack machine interprets transition
  tables in cubic time (`simComputable`); `simF_correct` proves its functional
  model agrees with Mathlib's `TM0` semantics on well-formed input.
- *NP-hard:* a language in NP has a single-tape verifier by `Equivalence.lean`.
  The reduction writes that verifier's table and pads with unary budgets,
  using a generic linear-time transducer construction and `padPoly`.
- The cell budget is used (an alternative would be to normalise the verifier
  with `inNP_strict`) for the same reason as `inNP_strict` in
  `Closure.lean`: the definition of NP does not constrain a verifier on
  over-long certificates, so the universal language must cap them itself.

The proof was assembled from seven separately compiled pieces written by
parallel agents. The coordinating agent did not read the sub-proofs line by
line; the kernel check of the merged file is what is relied on.

## Added later the same day: P ⊆ P/poly

[`PPoly.lean`](../../formalization/PvsNpCertificates/PPoly.lean) proves

```lean
theorem inPPoly_of_inP {L : Language Bool} : InP L → InPPoly L
theorem pNeNP_of_not_inPPoly {L : Language Bool} : InNP L → ¬ InPPoly L → PNeNP
```

by a tableau circuit built from a single-tape decider. Kernel-checked; the
replay then passed 140 explicit axiom checks across 20 sources. The
synthesizing agent confirmed the elaborated statements and the definition of
`InPPoly` in a separate file. Not yet independently audited when written.
This connects the circuit model to the statement but proves no lower bound.

## Corrections made along the way

- `docs/PROGRESS.md` lost its formula-size section in an edit on 2026-12-23
  and it was restored from Git history on 2026-12-24.
- An earlier sentence that the equivalence with single-tape machines shows
  "the question has been written down correctly" was withdrawn; see the
  equivalence audit.

## Unresolved

- No proof of `PEqNP` or `PNeNP`.
- SAT is not proved NP-complete; `U` is artificial.
- No circuit lower bound for any language in NP.
- No explicit language outside `InP`; no lower bound for an explicit function.
