# Lean verification

Lean checks formal proof terms against a precise theorem statement. A successful
build establishes that statement from its stated hypotheses and logical
foundations; it does not establish an unstated connection to Turing machines,
circuits, or complexity classes.

## Current status

The only checked source is
[`Counting.lean`](../formalization/PvsNpCertificates/Counting.lean). It proves
`PvsNpCertificates.card_boolean_functions` and
`PvsNpCertificates.exists_undescribed_function`: the number of Boolean
functions of `n` inputs is `2 ^ 2 ^ n`, and fewer descriptions than that cannot
cover all of them.

**Status: kernel-checked, elementary, prior art.** These are counting facts.
No circuit model is defined, so Shannon's lower bound is not yet proved here,
and nothing about P or NP is formalized.

The reported axioms are `propext`, `Classical.choice`, and `Quot.sound`, standard
logical foundations used by Mathlib. No `sorry` or `admit` holes or additional
mathematical axioms occur. The recorded report is in
[`formalization/evidence/counting-axioms.txt`](../formalization/evidence/counting-axioms.txt).
It was produced by compiling this source against the same pinned Lean and
Mathlib revisions in an existing local installation; this repository's own
bootstrap and replay commands have not yet been run. Re-run the check rather
than treating a saved log as a certificate by itself.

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
./formalization/lakew env lean PvsNpCertificates/Counting.lean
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
