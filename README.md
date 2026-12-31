# AI-assisted P versus NP research

A collaborative research log, collection of reproducible finite checks, and
growing Lean formalization project centered on the P versus NP problem.

**This repository does not contain a proof that P ≠ NP or that P = NP. No new
lower bound, algorithm, or novel theorem is claimed.**

## The idea, without the technical background

Some problems are easy to *check* and seem hard to *solve*. Given a filled-in
Sudoku grid, confirming that it is correct takes moments; finding the solution
from a blank grid can take far longer. NP is the class of problems whose
solutions can be checked quickly. P is the class of problems that can be
solved quickly. The P versus NP question asks whether these are the same.

Most researchers expect that they differ, but nobody has proved it. Proving it
means showing that *no* fast method exists, including methods nobody has
thought of. Picture searching an endless library for a book that might not
exist: looking along one shelf tells you about that shelf only.

One concrete way to approach the question replaces programs by Boolean
circuits, networks of AND, OR and NOT gates. If some NP problem needs circuits
that grow faster than any polynomial, then P ≠ NP. This repository starts from
the smallest exactly checkable objects of that kind. Checking tiny cases is
useful for testing our tools, but it cannot establish a statement about all
input sizes.

Background reading: Cook's
[Clay problem description](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf)
and Aaronson's survey [P =? NP](https://www.scottaaronson.com/papers/pnp.pdf).

## What is currently here?

| Work | Status | What it does **not** establish |
| --- | --- | --- |
| Statement of P versus NP (`PvsNpCertificates.Statement`) | Lean definitions of P, NP, "P = NP" and "P ≠ NP" on Mathlib's multi-stack Turing machines, proved equivalent in Lean to the same definitions on Mathlib's single-tape machines (same encodings and certificate convention on both sides); definitions and theorem statements independently reviewed | A proof of either statement |
| Sanity checks on those definitions | Lean proofs: P ⊆ NP; P is closed under complement; the empty language, the full language and one explicit non-trivial language are in P and NP; a machine has at most one output and at most one halting time per input; only countably many languages are in P or NP, so some language is in neither; an explicit diagonal language is decidable in exponential time but not in polynomial time; P ⊆ NP ⊆ PSPACE ⊆ EXP with P ≠ EXP (PSPACE as defined for this machine model: polynomially many stack symbols, halting required) | The general time-hierarchy theorem; any natural hard language; any language in NP but not in P |
| Composition, reductions, closure, NP-completeness, coNP and the polynomial hierarchy (`PvsNpCertificates.Composition`, `Closure`, `Universal`, `CircuitSat`, `CnfSat`, `IndependentSet`, `VertexCover`, `Clique`, `ThreeColoring`, `DominatingSet`, `HittingSet`, `SetCover`, `StrictGraphs`, `SubsetSum`, `SubsetSumStrict`, `CnfSatBin`, `PolyHierarchy`, `Partition`, `ExactThreeSat`, `HardnessUnderPEqNP`, `HamCycle`, `UndirHamCycle`, `CoNP`) | Lean proofs: polynomial-time machines compose; reductions are reflexive and transitive and pull P and NP back; P and NP are closed under union and intersection; P = NP implies NP = coNP; a language in P reduces to every language that is neither empty nor full, so if P = NP every such language is NP-hard; an NP-complete language exists (an artificial universal bounded-halting language), and P = NP holds exactly when it is in P; circuit satisfiability, CNF-SAT, 3-SAT (at most three literals per clause; also exactly three, where a clause is a list and a repeated literal counts), Independent Set, Vertex Cover, Clique, 3-Colourability, Dominating Set, Hitting Set, Set Cover, Directed Hamiltonian Cycle and Undirected Hamiltonian Cycle (whose definition is proved equivalent to Mathlib's `SimpleGraph.IsHamiltonian`) are NP-complete, in total unary encodings, CNF-SAT and 3-SAT also with variable indices written in binary (one format with a total decoder), and Independent Set, Vertex Cover, Clique, 3-Colourability and Dominating Set also for a strict format of canonical codes of loop-free in-range edge lists; Subset Sum and Partition with numbers in binary are NP-complete, each also for a strict format in which only canonical codes are members; unsatisfiability is coNP-complete; the polynomial hierarchy is defined by polynomially bounded quantifiers (level 0 is P, level 1 is NP, and level `k` is the class given by `k` alternating bounded quantifiers over a language of P), every level is closed under reductions, if P = NP then every level is contained in P, and NP = coNP holds exactly when the hierarchy is contained in NP | Anything about whether an NP-complete language is in P; whether any language that is neither empty nor full fails to be NP-hard (that would be P ≠ NP); binary encodings of circuits and of the graph and set problems; Hamiltonian path and the travelling salesman problem; 3-SAT with three pairwise different literals or three different variables per clause; whether the polynomial hierarchy collapses or is proper (every collapse result is an implication from a hypothesis such as P = NP); the equivalence of its quantifier definition with the definition by oracle machines |
| Circuits meet machines (`PvsNpCertificates.PPoly`, `PPolySanity`) | Lean proofs: every language in P has polynomial-size circuits (P ⊆ P/poly), so an NP language without polynomial-size circuits would imply P ≠ NP; P/poly is strictly larger than P and is not all languages | Any circuit lower bound for a language in NP |
| Khrapchenko's theorem (`PvsNpCertificates.Khrapchenko`) | Lean proof: any De Morgan formula for the parity of `n` variables has at least `n²` leaves | Anything about circuits, or beyond a quadratic bound; prior art (1971) |
| Shannon's circuit lower bound (`PvsNpCertificates.Circuits`, `Counting`, `CircuitsComplete`) | Lean proof: Boolean circuits over AND, OR, NOT are defined and counted, every function has a circuit, and for every `n ≥ 1` some function of `n` inputs has no circuit with `2^n / (4n)` or fewer gates (integer division; input and constant gates counted) | Anything about an explicit function, NP, or P; the argument is nonconstructive and classical (Shannon 1949) |
| De Morgan formula sizes for at most 3 variables | Reproducible exhaustive computation with witness formulas and a Khrapchenko cross-check | Any asymptotic bound; anything about circuits or larger input sizes; a new value |
| Bridges to other projects (`PvsNpCertificates.FormalConjecturesBridge`, `LeftToSolve`, `LeftToSolveR1`) | Lean proofs: the statement of P ≠ NP in a local copy of the formal-conjectures project's definitions, and the statement of the Left to Solve problem `opg-p-vs-np`, are each equivalent to this repository's `PNeNP`; two steps of that problem's reduction trees are proved here, and four steps in all were merged upstream, with a fifth for a related problem of the same site ([details](docs/PROGRESS.md)); the one open step of the reduction that contains the first of them was read closely and is exactly the open problem EXP ≠ NEXP ([report](research/reports/2026-12-30-step-r3-h1-statement-reading.md)) | Anything about the upstream projects' own claims or their open steps; the copies are local and pinned to the versions named in the progress report |
| Research direction | Survey of known barriers and candidate first targets; **no route has been selected by the maintainer** | A proof strategy |

Read [the progress report](docs/PROGRESS.md) for the evidence and limitations,
or [the research direction](docs/RESEARCH_DIRECTION.md) for the known barriers
and the open choice of a first target.

New here? Start with [the reader's guide](docs/GUIDE.md).

## Run the Python checks

The core verification scripts use Python's standard library. Use Python 3.11
or newer.

From the repository root:

```bash
python3 research/formula_size.py
python3 -m unittest discover -s research -p 'test_*.py' -v
python3 -m unittest discover -s scripts -p 'test_*.py' -v
```

The scripts assert the properties they check. A successful run ends without an
assertion failure.

**Do not run the verification scripts with `python -O` or `PYTHONOPTIMIZE`.**
Their safety checks require assertions to remain enabled.

These are exhaustive finite computations, not Lean formalizations.

Optional notebook tools can be installed into a virtual environment with
`python3 -m pip install -e '.[notebook]'`. These tools do not add an interactive
Lean kernel, and no such kernel is required for the checks above.

## Check the Lean result

The project pins Lean and Mathlib rather than requiring the latest release.
The explicit bootstrap command installs the missing tools and dependencies;
it reuses an existing `elan` installation when possible. Lake, Lean's project
manager, is included with the selected Lean toolchain.

From the repository root:

```bash
./formalization/bootstrap.sh
./formalization/lakew build
./formalization/lakew env lean PvsNpCertificates/Statement.lean
```

See [the Lean verification guide](docs/LEAN_VERIFICATION.md) for the exact setup,
version pins, certificate scope, and axiom reports.

The first setup downloads the matching toolchain, dependencies, and precompiled
Mathlib files. It can require several gigabytes of storage. Do not copy someone
else's downloaded toolchain into the repository.

Replay all registered source and axiom checks with:

```bash
python3 scripts/verify_lean_certificates.py
```

The repository also includes a [manual verification workflow](.github/workflows/verify.yml).
After publication, a maintainer can start it from GitHub's **Actions** tab. It
does not run automatically on pushes. No hosted run has been performed as part
of preparing these files.

## Collaborate

Contributions can improve explanations, independently audit an argument,
reproduce a check, formalize a lemma in Lean, or investigate one precise open
step. Proposed changes should be reviewed before being merged. See
[CONTRIBUTING.md](CONTRIBUTING.md).

Keep large toolchains, caches, credentials, personal session logs, and publisher
PDFs out of commits. Link to third-party papers and preserve the provenance and
licenses of external inputs.

## License and attribution

The project's original code and documentation are provided under the
[Apache License 2.0](LICENSE), unless a file states otherwise. This license does
not relicense third-party papers, datasets, or dependencies. Cite the original
mathematical sources and retain required notices when adapting their material.
