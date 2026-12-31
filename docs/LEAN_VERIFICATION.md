# Lean verification

Lean checks formal proof terms against a precise theorem statement. A successful
build establishes that statement from its stated hypotheses and logical
foundations; it does not establish an unstated connection to Turing machines,
circuits, or complexity classes.

## Current status

The main source is
[`Statement.lean`](../formalization/PvsNpCertificates/Statement.lean). It
defines `InP`, `InNP`, `PEqNP` ("every language in NP is in P") and `PNeNP`
("some language in NP is not in P") for languages of bitstrings, using
Mathlib's `Turing.TM2ComputableInPolyTime`, and proves `PNeNP ↔ ¬ PEqNP`.

**Status: a statement, not a theorem.** Neither `PEqNP` nor `PNeNP` is proved.

The definitions use a multi-stack machine. [`Equivalence.lean`](../formalization/PvsNpCertificates/Equivalence.lean)
proves that they agree with single-tape definitions
([`SingleTape.lean`](../formalization/PvsNpCertificates/SingleTape.lean), on
Mathlib's `TM0`): `inP_iff_singleTapeInP`, `inNP_iff_singleTapeInNP`,
`pEqNP_iff_singleTapePEqNP`, `pNeNP_iff_singleTapePNeNP`. That the single-tape
definitions are the textbook ones is an independently reviewed written
judgement; see the audits in [`research/reports/`](../research/reports/).

Features of the multi-stack model worth knowing when building machines:

- only the input stack's alphabet is required to be finite, but finitely many
  internal states and a finite program mean only finitely many symbols can
  ever be pushed;
- one step executes a whole statement tree, a constant factor per machine;
- a machine must halt with every stack except the output stack empty, its
  internal state reset to the initial state, and exactly `[b]` on the output
  stack.

Supporting checked sources, each reporting only `propext`, `Classical.choice`
and `Quot.sound`:

- [`ConstantMachine.lean`](../formalization/PvsNpCertificates/ConstantMachine.lean):
  `inP_empty`, `inP_univ`, `inNP_empty`, `inNP_univ`.
- [`Determinism.lean`](../formalization/PvsNpCertificates/Determinism.lean):
  `halting_unique`, `output_unique`, `steps_pos`.
- [`Complement.lean`](../formalization/PvsNpCertificates/Complement.lean):
  `inP_complement`.
- [`PSubsetNP.lean`](../formalization/PvsNpCertificates/PSubsetNP.lean):
  `inP_imp_inNP`, `pEqNP_iff_classes_eq`, `verifierOfDecider`.
- [`FirstBit.lean`](../formalization/PvsNpCertificates/FirstBit.lean):
  `inP_firstBit`, `inNP_firstBit`, `firstBit_ne_empty`, `firstBit_ne_univ`.
- [`FunctionUnique.lean`](../formalization/PvsNpCertificates/FunctionUnique.lean):
  `fun_unique`, `same_tm_two_functions`.
- [`NotAllInP.lean`](../formalization/PvsNpCertificates/NotAllInP.lean):
  `countable_inP`, `countable_inNP`, `exists_not_inP`, `exists_not_inNP`,
  `exists_not_tm2Decidable`.
- [`ReductionSanity.lean`](../formalization/PvsNpCertificates/ReductionSanity.lean):
  `not_npHard_empty`, `not_npHard_univ`, `npHard_of_reducible`,
  `exists_not_inP_not_inNP`.
- [`SingleTape.lean`](../formalization/PvsNpCertificates/SingleTape.lean):
  definitions `SingleTapePolyTime`, `SingleTapeInP`, `SingleTapeInNP` on
  Mathlib's one-tape `TM0`; no equivalence with `InP`/`InNP` is claimed there.
- [`SingleTapeToStack.lean`](../formalization/PvsNpCertificates/SingleTapeToStack.lean):
  `tm2_of_singleTape`, `inP_of_singleTapeInP`, `inNP_of_singleTapeInNP`.
- [`StackToSingleTape.lean`](../formalization/PvsNpCertificates/StackToSingleTape.lean):
  `singleTape_of_tm2`, `singleTapeInP_of_inP`, `singleTapeInNP_of_inNP`.
- [`FormalConjecturesBridge.lean`](../formalization/PvsNpCertificates/FormalConjecturesBridge.lean):
  `fc_P_iff`, `fc_NP_iff`, `fc_P_ne_NP_iff` for a local copy (`FC`) of the
  `formal-conjectures` definitions.
- [`SubsetSumStrict.lean`](../formalization/PvsNpCertificates/SubsetSumStrict.lean):
  `SubsetSumCanon`, `SubsetSumStrict`, `inP_subsetSumCanon`,
  `subsetSum_reducible_subsetSumStrict`, `subsetSumStrict_npComplete`,
  `SSt.normF_spec`, `SSt.mem_subsetSumStrict`.
- [`CnfSatBin.lean`](../formalization/PvsNpCertificates/CnfSatBin.lean):
  `CnfSatBin`, `cnfSatBin_npComplete`, `cnfSat_reducible_cnfSatBin`,
  `inNP_cnfSatBin`, `threeSatBin_npComplete`, `CBin.u2b_spec`,
  `CBin.certOK_sound`, `CBin.bV_correct`, `CBin.encodeCnfB_mem_cnfSatBin`.
- [`PolyHierarchy.lean`](../formalization/PvsNpCertificates/PolyHierarchy.lean):
  `SigmaP`, `PiP`, `InPH`, `sigmaP_one_iff`, `sigmaP_subset_inP_of_pEqNP`,
  `pEqNP_iff_inPH_subset_inP`, `pNeNP_of_sigmaP_not_inP`,
  `sigmaP_of_reducible`, `sigmaP_iff_alt`, `npEqCoNP_iff_inPH_subset_inNP`.
- [`Partition.lean`](../formalization/PvsNpCertificates/Partition.lean):
  `Partition`, `partition_npComplete`, `threeSat_reducible_partition`,
  `inNP_partition`, `Part.ptRed_correct`, `Part.ptRed_spec`,
  `Part.pOK_sound`, `Part.ptV_correct`, `Part.encodeP_mem_partition`,
  `PartitionStrict`, `partitionStrict_npComplete`, `inP_partitionCanon`,
  `partition_reducible_partitionStrict`, `Part.normF_eq_encodeP`,
  `Part.mem_partitionStrict`.
- [`ExactThreeSat.lean`](../formalization/PvsNpCertificates/ExactThreeSat.lean):
  `ExactThreeSat`, `exactThreeSat_npComplete`,
  `threeSat_reducible_exactThreeSat`, `inNP_exactThreeSat`,
  `pEqNP_iff_inP_exactThreeSat`, `E3S.pad3_spec`, `E3S.e3Red_spec`,
  `E3S.e3Red_encodeCnf`, `E3S.encodeCnf_mem_exactThreeSat`.
- [`HardnessUnderPEqNP.lean`](../formalization/PvsNpCertificates/HardnessUnderPEqNP.lean):
  `polyTimeReducible_of_inP`, `polyTimeReducible_iff_of_inP`,
  `npHard_iff_nontrivial_of_pEqNP`, `npComplete_iff_of_pEqNP`,
  `pEqNP_iff_npHard_of_inP`, `pEqNP_iff_npHard_firstBitLanguage`,
  `pNeNP_iff_exists_nontrivial_inP_not_npHard`,
  `pNeNP_iff_forall_inP_not_npHard`, `coNPHard_iff_nontrivial_of_pEqNP`,
  `HPNP.two_valued_reduction`.
- [`HamCycle.lean`](../formalization/PvsNpCertificates/HamCycle.lean):
  `DirHamCycle`, `dirHamCycle_npComplete`, `inNP_dirHamCycle`,
  `cnfSat_reducible_dirHamCycle`, `DHam.hcE_correct`, `DHam.hcRed_spec`,
  `DHam.hV_iff`, `DHam.encodeIS_mem_dirHamCycle`.
- [`UndirHamCycle.lean`](../formalization/PvsNpCertificates/UndirHamCycle.lean):
  `UndirHamCycle`, `undirHamCycle_npComplete`, `inNP_undirHamCycle`,
  `dirHamCycle_reducible_undirHamCycle`,
  `UHam.hasHamCycle_iff_isHamiltonian`, `UHam.split_iff`, `UHam.uRed_spec`,
  `UHam.uV_iff`, `UHam.encodeIS_mem_undirHamCycle`.
- [`SubsetSum.lean`](../formalization/PvsNpCertificates/SubsetSum.lean):
  `SubsetSum`, `subsetSum_npComplete`, `threeSat_reducible_subsetSum`,
  `SSum.red_correct`, `SSum.ssV_correct`, `SSum.encodeSS_mem_subsetSum`.
- [`StrictGraphs.lean`](../formalization/PvsNpCertificates/StrictGraphs.lean):
  `StrictCode`, `inP_strictCode`, `independentSetStrict_npComplete`,
  `vertexCoverStrict_npComplete`, `cliqueStrict_npComplete`,
  `threeColorableStrict_npComplete`, `dominatingSetStrict_npComplete`.
- [`SetCover.lean`](../formalization/PvsNpCertificates/SetCover.lean):
  `SetCover`, `setCover_npComplete`, `hittingSet_reducible_setCover`,
  `SCov.sp_hard`, `SCov.encodeSC_mem_setCover`.
- [`HittingSet.lean`](../formalization/PvsNpCertificates/HittingSet.lean):
  `HittingSet`, `hittingSet_npComplete`, `cnfSat_reducible_hittingSet`,
  `HSet.hit_correct`, `HSet.encodeHS_mem_hittingSet`.
- [`CoNP.lean`](../formalization/PvsNpCertificates/CoNP.lean): `CoNPHard`,
  `CoNPComplete`, `NPEqCoNP`, `npEqCoNP_of_pEqNP`, `pNeNP_of_not_npEqCoNP`,
  `coNPComplete_complement_cnfSat`, `npEqCoNP_iff_inNP_compl_cnfSat`.
- [`DominatingSet.lean`](../formalization/PvsNpCertificates/DominatingSet.lean):
  `DominatingSet`, `dominatingSet_npComplete`,
  `cnfSat_reducible_dominatingSet`, `DSet.graph_correct`,
  `DSet.encodeIS_mem_dominatingSet`.
- [`ThreeColoring.lean`](../formalization/PvsNpCertificates/ThreeColoring.lean):
  `ThreeColorable`, `threeColorable_npComplete`,
  `threeSat_reducible_threeColorable`, `TCol.graph_correct`,
  `TCol.encodeIS_mem`.
- [`Clique.lean`](../formalization/PvsNpCertificates/Clique.lean): `Clique`,
  `clique_npComplete`, `independentSet_reducible_clique`,
  `Clq.encodeIS_mem_clique`, `Clq.cgRed_spec`.
- [`VertexCover.lean`](../formalization/PvsNpCertificates/VertexCover.lean):
  `VertexCover`, `vertexCover_npComplete`,
  `independentSet_reducible_vertexCover`, `VCov.encodeIS_mem_vertexCover`.
- [`IndependentSet.lean`](../formalization/PvsNpCertificates/IndependentSet.lean):
  `IndependentSet`, `independentSet_npComplete`,
  `threeSat_reducible_independentSet`, `ISet.encodeIS_mem`.
- [`CnfSat.lean`](../formalization/PvsNpCertificates/CnfSat.lean): `CnfSat`,
  `ThreeSat`, `cnfSat_npComplete`, `threeSat_npComplete`,
  `pEqNP_iff_inP_threeSat`, `CnfS.encodeCnf_mem_cnfSat`.
- [`CircuitSat.lean`](../formalization/PvsNpCertificates/CircuitSat.lean):
  `CircuitSat`, `circuitSat_npComplete`, `pEqNP_iff_inP_circuitSat`,
  `CSat.encCircuit_mem`.
- [`PSpace.lean`](../formalization/PvsNpCertificates/PSpace.lean):
  `InPSPACE`, `inPSPACE_of_inP`, `inPSPACE_of_inNP`, `inEXP_of_inPSPACE`,
  `p_np_pspace_exp_chain`, `inPSPACE_complement`.
- [`ExpTime.lean`](../formalization/PvsNpCertificates/ExpTime.lean): `InEXP`,
  `inEXP_of_inP`, `inEXP_of_inNP`, `inEXP_of_inCoNP`, `inEXP_complement`,
  `exists_inEXP_not_inP`, `pNeNP_or_np_ne_exp`, `pNeNP_or_np_ssubset_exp`,
  `DecidableInTime.mono`.
- [`LeftToSolveR1.lean`](../formalization/PvsNpCertificates/LeftToSolveR1.lean):
  `LTS.R1_H2_R1_H2`, for the local copy (`LTS`) of the Left to Solve
  definitions.
- [`LeftToSolve.lean`](../formalization/PvsNpCertificates/LeftToSolve.lean):
  `LTS.R3_H3`, `lts_PClass_iff`, `lts_NPClass_iff`, `lts_main_iff` for a local
  copy (`LTS`) of the Left to Solve `opg-p-vs-np` definitions.
- [`Universal.lean`](../formalization/PvsNpCertificates/Universal.lean):
  `exists_npComplete`, `exists_npComplete_pEqNP_iff`, `Universal.inNP_U`,
  `Universal.npHard_U`, `Universal.simF_correct`.
- [`Closure.lean`](../formalization/PvsNpCertificates/Closure.lean):
  `inP_inf`, `inP_sup`, `inNP_inf`, `inNP_sup`, `inNP_of_reducible`,
  `inNP_strict`, `inNP_iff_inCoNP_of_pEqNP`, `pNeNP_of_inNP_ne_inCoNP`.
- [`Composition.lean`](../formalization/PvsNpCertificates/Composition.lean):
  `compComputableInPolyTime`, `polyTimeReducible_refl`,
  `polyTimeReducible_trans`, `inP_of_reducible`, `pEqNP_of_npComplete_inP`,
  `pEqNP_iff_npComplete_inP`.
- [`Counting.lean`](../formalization/PvsNpCertificates/Counting.lean):
  `card_boolean_functions`, `exists_undescribed_function`.
- [`Circuits.lean`](../formalization/PvsNpCertificates/Circuits.lean):
  `card_circuit`, `shannon_lower_bound`, `exists_function_requiring_size`.
  Shannon's nonconstructive circuit lower bound; independent of the statement
  above.
- [`PPoly.lean`](../formalization/PvsNpCertificates/PPoly.lean): `InPPoly`,
  `inPPoly_of_inP`, `pNeNP_of_not_inPPoly`, `inPPoly_complement`.
- [`PPolySanity.lean`](../formalization/PvsNpCertificates/PPolySanity.lean):
  `exists_not_inPPoly`, `not_countable_inPPoly`, `exists_inPPoly_not_inP`.
- [`Khrapchenko.lean`](../formalization/PvsNpCertificates/Khrapchenko.lean):
  `khrapchenko`, `parity_formula_size`, `exists_formula`.
- [`LowerBoundSanity.lean`](../formalization/PvsNpCertificates/LowerBoundSanity.lean):
  `parity_three_formula`, `edges_card_sq_le_sq_mul`, `parity_formulaC_size`,
  `inP_ssubset_inPPoly`.
- [`Diagonal.lean`](../formalization/PvsNpCertificates/Diagonal.lean):
  `diagLanguage`, `diagLanguage_not_inP`.
- [`DiagonalUpper.lean`](../formalization/PvsNpCertificates/DiagonalUpper.lean):
  `DecidableInTime`, `inP_iff_decidableInTime`,
  `diagLanguage_decidableInTime`, `exists_expTime_not_polyTime`,
  `compComputable`.
- [`CircuitsComplete.lean`](../formalization/PvsNpCertificates/CircuitsComplete.lean):
  `exists_computedBySize`, `exists_function_with_large_min_size`.

No `sorry` or `admit` holes or additional mathematical axioms occur; this was
checked by text search, warning-free compilation, and the axiom report of each
explicitly printed declaration. The replay tool checks only declarations with
a `#print axioms` line, fails on any compiler warning that Lean prints, rejects
sources containing the tokens `sorry`, `admit`, `set_option` or
`native_decide`, and fails if a source
under `PvsNpCertificates/` is not registered from the root import file. It does
not tie theorem names in prose to those lines. Recorded
reports are in [`formalization/evidence/`](../formalization/evidence/). Re-run
the checks rather than treating a saved log as a certificate by itself. The
local packages directory is a link to an existing installation of the pinned
revisions; the bootstrap has not been exercised on a fresh clone.

## Automatic implicit variables are switched off

By default Lean turns an unknown identifier in a declaration's signature into
a new implicit variable. A misspelled name in a theorem statement could then
change what the theorem says without any error. `formalization/lakefile.toml`
therefore sets `autoImplicit = false` and `relaxedAutoImplicit = false` for
the whole library, so `lake build` rejects such a statement. On 2026-12-25
every registered file was also recompiled on its own with the option switched
off, without failure, so no existing statement relied on the default. The
option is applied by `lake build`; a file compiled on its own with
`lake env lean` does not receive it, which is one reason a result is only
accepted after the build.

## Install and build

Prerequisites are Git, curl, and Python 3.11 or newer. On a fresh clone, run from
the repository root:

```sh
./formalization/bootstrap.sh
```

This explicit setup command reuses an existing elan installation when possible.
Otherwise it downloads the official installer into the project's `.tools`
directory and installs there without editing shell profiles. It then installs
the pinned compiler, materializes pinned dependencies, downloads the official
Mathlib cache, and builds/checks the theorem. Initial downloads require network
access and several gigabytes of disk space. It does not install an editor.

The ordinary build command does not install a missing compiler or automatically
fetch missing dependency sources/build caches:

```sh
./formalization/lakew build
./formalization/lakew env lean PvsNpCertificates/Statement.lean
python3 scripts/verify_lean_certificates.py
```

The second command recompiles the source and prints its axiom report. The
Python command builds registered project modules, recompiles every reachable
project source, and checks its explicitly printed axiom declarations. It writes
fresh `formalization/evidence/replay-*.txt` reports. Registration is through the
project imports in `formalization/PvsNpCertificates.lean`; unregistered draft
sources are not silently treated as certificates. This tool does not replace
review of theorem statements or establish correspondence to unrelated prose.

`lakew` respects an explicitly configured `ELAN_HOME`, then checks a project-local
installation and a global elan installation. Other clients can also work from
`formalization/` using their ordinary `lake build`. The wrapper's dependency
preflight requires Python. Linux and macOS shell environments are supported;
Windows users can use a suitable shell or run the equivalent Lake commands.

## Pinned dependencies

- Lean: `leanprover/lean4:v4.35.0`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679` (release `v4.35.0`).
- Transitive revisions: [`formalization/lake-manifest.json`](../formalization/lake-manifest.json).

The toolchain, caches, and `.lake` build directories are intentionally excluded
from version control. Do not copy another contributor's installed toolchain
into the repository.

## Adding results

Each result must state its exact hypotheses and verification status:

1. **Kernel-checked:** successfully compiled with pinned dependencies, with no
   unfinished proofs or unproved mathematical assumptions hidden as axioms.
2. **Conditional kernel-checked:** a checked implication whose hypotheses are
   not yet established for the intended objects.
3. **Draft/not checked:** source exists but has not successfully compiled.
4. **Not yet formalized:** only a written argument or external computation exists.

For computer-assisted results, formalize the bridge from the computed data to
the mathematical claim, including why the search is exhaustive. A Python `PASS`
message is not a Lean proof. Review `#print axioms` output for each main theorem.

A definition is part of the claim. A theorem about a home-made notion of
"circuit" or "polynomial time" is only as meaningful as the reviewed argument
that the definition matches the standard one.

The current setup uses the ordinary Lean/Mathlib trust model, including official
precompiled library artifacts. The compiler and all upstream proofs were not
independently re-audited or rebuilt as part of this project.
