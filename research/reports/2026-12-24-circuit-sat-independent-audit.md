# Independent audit of `CircuitSat.lean` (NP-completeness of circuit satisfiability)

Date: 2026-12-24. Reviewer: independent adversarial agent. Scope:
[`CircuitSat.lean`](../../formalization/PvsNpCertificates/CircuitSat.lean)
(3754 lines, SHA-256 `5d7c2135…588115` at the time of review) and the change of
[`CircuitsComplete.lean`](../../formalization/PvsNpCertificates/CircuitsComplete.lean)
to `@[expose] public section`. The definitions of `InP`, `InNP`,
`PolyTimeReducible`, `NPHard`, `NPComplete`, `SingleTapePolyTime` and the
circuit model of `Circuits.lean` were audited earlier and were not re-audited.
`docs/PROGRESS.md` has no section on this file yet; a draft is in section 7.

## Plain-language summary

The file claims a Lean proof that a language called `CircuitSat` is
NP-complete for the repository's definitions, and so that "P = NP" is the same
statement as "`CircuitSat` is in P". The Lean kernel accepted the file. This
audit checked what the kernel cannot: that the theorems say this, that
`CircuitSat` deserves its name, that the hardness proof does not let a machine
"know the answer", and that the prose is accurate.

Outcome:

- **The five theorems are as claimed and I found no flaw in them.** They take
  no arguments, every name resolves to the audited definition, and there are
  no holes, extra axioms, custom syntax or compiler-trust steps.
- **`CircuitSat` is the satisfiability problem for straight-line Boolean
  programs in one specific, total encoding.** Every bitstring is read as a
  list of gates over input, constant, NOT, AND, OR, NAND, XOR. I consider it
  fair to call this circuit satisfiability, provided the conventions in
  section 2 are stated. It is **not** literally "satisfiability of the
  `Circuit` type of `Circuits.lean`": the link to that type is one-directional
  (`encCircuit_mem`), and it needs the hypothesis `0 < s`, which cannot be
  dropped (counterexample in section 2).
- **Hardness is genuine.** The reduction is a fixed string transformation that
  depends on the language only through finitely many constants, and its
  polynomial-time computability is proved for *all* values of those constants.
- **Defects found are procedural or in the prose, not in the mathematics**:
  no replay evidence file exists yet; three lemmas named in the module
  docstring have no `#print axioms` line; three docstring sentences are
  imprecise; two documents will be stale once this result is recorded.

Nothing here bears on whether P equals NP.

## Verification level

| Item | Level |
| --- | --- |
| `inNP_circuitSat`, `npHard_circuitSat`, `circuitSat_npComplete`, `pEqNP_iff_inP_circuitSat`, `CSat.encCircuit_mem`, `CSat.circuitSat_iff`, `CSat.circuitSat_ne_zero`, `CSat.circuitSat_ne_top`, `CSat.evalComputable`, `CSat.ca_out`, `CSat.tableau_acc`, `CSat.inNP_exact`, `CSat.revComputable`, `CSat.repComputable`, `CSat.tabFun_computable`, `CSat.exists_lg` | kernel-checked; file recompiled for this audit (exit 0, no warnings, 16 axiom lines, each `propext`, `Classical.choice`, `Quot.sound` or a subset). **No `replay-CircuitSat.txt` exists to compare with.** |
| `CSat.ca_rep`, `CSat.tab_eval`, `CSat.reduction_exists` | kernel-checked, but **no `#print axioms` line in the source**; printed in a scratch file: `propext`, `Classical.choice`, `Quot.sound` |
| "Statements are the documented ones; no shadowing or hidden hypothesis" | checked by elaboration and an environment scan in a scratch file |
| Scratch lemmas of the appendix (`runGates_ext`, `evalCode_is_circuit`, `encCircuit_mem_fails_s0`, `encode_injective`, `mem_iff_parse`, hand-built instances) | compiled against the pinned project in a scratch directory; **not** in the repository, not replay evidence |
| "This language is fairly called circuit satisfiability"; remark on binary references | written judgement, not formalized |
| `InP`/`InNP`/reductions are the textbook notions | earlier reviewed arguments, not re-examined |

I did not read tactic bodies line by line, did not run `lakew build`, the
replay script or the bootstrap, and edited no existing file.

## 1. Exact statements

Printed with `pp.fullNames`:

```text
PvsNpCertificates.inNP_circuitSat : PvsNpCertificates.InNP PvsNpCertificates.CircuitSat
PvsNpCertificates.npHard_circuitSat : PvsNpCertificates.NPHard PvsNpCertificates.CircuitSat
PvsNpCertificates.circuitSat_npComplete : PvsNpCertificates.NPComplete PvsNpCertificates.CircuitSat
PvsNpCertificates.pEqNP_iff_inP_circuitSat :
  PvsNpCertificates.PEqNP ↔ PvsNpCertificates.InP PvsNpCertificates.CircuitSat
def PvsNpCertificates.CircuitSat : Language Bool :=
  {w | ∃ y, PvsNpCertificates.CSat.evalCode w y = true}
CSat.encCircuit_mem : ∀ {m s : ℕ}, 0 < s → ∀ (c : Circuit m s),
  CSat.encCircuit c ∈ CircuitSat ↔ ∃ x, c.eval x = true
CSat.circuitSat_iff : ∀ (w : List Bool),
  w ∈ CircuitSat ↔ ∃ y, y.length ≤ w.length ∧ CSat.evalCode w y = true
CSat.circuitSat_ne_zero : CircuitSat ≠ 0
CSat.circuitSat_ne_top : CircuitSat ≠ ⊤
def CSat.evalCode : List Bool → List Bool → Bool :=
  fun w y => (CSat.runGates (CSat.parse w) y []).headD false
def CSat.RGate.val : RGate → List Bool → List Bool → Bool :=
  fun g y v => CSat.gop g.o1 g.o2 g.o3 (y.headD false) (v.getD g.a false) (v.getD g.b false)
def CSat.encGate : RGate → List Bool :=
  fun g => [g.o1, g.o2, g.o3] ++ (List.replicate g.a true ++ false :: (List.replicate g.b true ++ [false]))
```

`gop`, `runGates` and `parse` print as the source definitions quoted in
section 2 (`parse` is `@[irreducible]`, by well-founded recursion on length).

- The four main theorems take **no arguments** (explicit, implicit or
  instance). All `variable` lines sit in sections closed before the final
  part.
- `NPComplete`, `NPHard`, `PolyTimeReducible` are declared in module
  `PvsNpCertificates.Composition`; `InNP`, `InP`, `PEqNP` in `Statement`;
  `Circuit`, `Circuit.eval` in `Circuits`; they print as those definitions.
- Environment scan for constants whose last name component is one of
  `NPComplete`, `NPHard`, `InNP`, `InP`, `PEqNP`, `PNeNP`,
  `PolyTimeReducible`, `encodeBits`, `encodePair`, `Circuit`, `Gate`,
  `CircuitSat`, `SingleTapePolyTime`, `TM2ComputableInPolyTime`, `FinTM2`,
  `Language`: exactly one of each (the only other hit is the unrelated
  `Lean.Compiler.LCNF.FixedParams.evalCode`). Nothing is shadowed inside
  `CSat`.

## 2. Is `CircuitSat` really circuit satisfiability?

### The definition

```lean
structure RGate where (o1 o2 o3 : Bool) (a b : ℕ)
def gop : Bool → Bool → Bool → Bool → Bool → Bool → Bool   -- opcode bits, input bit, two wire values
  | false, false, false, yv, _, _ => yv          -- 000 input
  | false, false, true, _, va, _ => !va          -- 001 NOT (first reference)
  | false, true, false, _, _, _ => false         -- 010 constant false
  | false, true, true, _, _, _ => true           -- 011 constant true
  | true, false, false, _, va, vb => va && vb    -- 100 AND
  | true, false, true, _, va, vb => va || vb     -- 101 OR
  | true, true, false, _, va, vb => !(va && vb)  -- 110 NAND
  | true, true, true, _, va, vb => xor va vb     -- 111 XOR
def runGates : List RGate → List Bool → List Bool → List Bool
  | [], _, v => v
  | g :: gs, y, v => runGates gs (if g.isInp then y.tail else y) (g.val y v :: v)
def parse : List Bool → List RGate
  | o1 :: o2 :: o3 :: w =>
    ⟨o1, o2, o3, (readRef w).1, (readRef (readRef w).2).1⟩ :: parse (readRef (readRef w).2).2
  | _ => []
```

`readRef` counts leading `true`s and consumes one `false` if present.

### (a) The link to the repository's `Circuit` type

`encCircuit c` is `m` input gates followed by the gates of `c`, with
`Gate.input j` translated to a copy (`AND a a`) of the corresponding input
wire and absolute wire indices turned into back-offsets. `encCircuit_mem`
gives, for every `c : Circuit m s` with `0 < s`,
`encCircuit c ∈ CircuitSat ↔ ∃ x, c.eval x = true`. So every satisfiable
circuit of positive size has a member code and every unsatisfiable one a
non-member code. That is adequate.

**The hypothesis `0 < s` is necessary.** A `Circuit m 0` evaluates to `false`
by definition, but its code is `m` input gates, whose last wire is the last
input. Proved in scratch:

```lean
theorem encCircuit_mem_fails_s0 :
    encCircuit (emptyCircuit 1) ∈ CircuitSat ∧
      ¬ ∃ x : Fin 1 → Bool, (emptyCircuit 1).eval x = true      -- axioms: propext, Quot.sound
```

This is an edge case of the translation, not of the language, and the theorem
states the hypothesis. The module docstring also states it. No defect.

### (b) The converse: what is the membership of an arbitrary string?

The file does not claim that every string codes a `Circuit`, and it does not
need to. By definition, `w ∈ CircuitSat` iff the gate list `parse w` has an
input on which its last wire is `true`. Two scratch lemmas make the status of
arbitrary strings precise:

```lean
theorem mem_iff_parse (w : List Bool) : w ∈ CircuitSat ↔ encode (parse w) ∈ CircuitSat
theorem encode_injective : Function.Injective encode            -- both: propext, Quot.sound
theorem runGates_ext : ∀ gs y y' v, (∀ j, y.getD j false = y'.getD j false) →
    runGates gs y v = runGates gs y' v
theorem evalCode_is_circuit (w : List Bool) :
    ∃ (s : ℕ) (c : Circuit w.length s), ∀ y : List Bool,
      evalCode w y = c.eval (fun j => y.getD j false)
```

So `parse` is a total surjection from strings onto gate lists with `encode` as
a section; a string and the canonical code of its gate list have the same
membership; and the function a string computes is an honest Boolean function
of finitely many inputs (short inputs padded with `false`), which some
repository circuit also computes. The last lemma uses the DNF completeness
theorem and gives **no size bound**; a linear-size translation
(NAND → AND, NOT; XOR → four gates; dangling reference → constant false) is
routine but is not formalized here or in the file.

Judgement: `CircuitSat` is exactly "satisfiability of the last wire of a
straight-line program over {input, false, true, NOT, AND, OR, NAND, XOR}, in a
total self-delimiting encoding". That is circuit satisfiability in the
ordinary sense, over a slightly richer basis and with error cases resolved by
convention instead of by a well-formedness predicate. Calling it `CircuitSat`
is fair. Calling it "the circuit satisfiability problem for the `Circuit` type
of this repository" would not be; the file does not do so.

### The non-standard conventions, each assessed

| Convention | Assessment |
| --- | --- |
| Input gates consume the bits of `y` in order; the number of inputs is the number of input gates | Harmless. Each input bit feeds one input gate, but that gate's wire may be referenced any number of times, so fan-out is unrestricted (tested: `[inp, AND 0 0, XOR 0 1]` is unsatisfiable, `x ∧ ¬x` is unsatisfiable, `encCircuit` relies on re-reading input wires). |
| Input gates may occur anywhere, interleaved with other gates | Harmless. |
| Missing input bits read `false`; surplus bits of `y` are ignored | Harmless for satisfiability: the witness set is closed under both (`runGates_ext`, `evalCode_take`). It is what makes `circuitSat_iff` (witness length ≤ `|w|`) true. |
| References are relative back-offsets; a reference past the first wire reads `false` | A dangling reference is a constant-false wire. Standard definitions reject such circuits; here they are legal. Does not affect hardness (the reduction and `encCircuit` never produce one) or membership in NP. A reader must know that `NOT` of a dangling reference is `true` (`encode [gNot 5] ∈ CircuitSat`, checked). |
| References in unary | Codes of circuits with `s` gates can have length of order `s²`. NP-hardness is unaffected because the reduction's output is produced by a polynomial-time machine. Membership in NP is, if anything, easier for a longer encoding. See the remark below. |
| Every gate carries two references even if the opcode ignores them (input, constants, second reference of NOT) | Codes are not unique per function; harmless. |
| Output is the last wire; the empty gate list evaluates to `false` | Harmless. Gates not feeding the last wire are dead code. |
| `parse` is total: fewer than three trailing bits are dropped; a gate whose references are cut off by the end of the string keeps the count read so far, a missing terminator being supplied (missing references are `0`) | This is the one convention with a visible effect on ill-formed strings: a stray tail can change the answer. `encode [gConst true] ++ [true, false] ∈ CircuitSat` (two stray bits dropped) but `encode [gConst true] ++ [false, true, false] ∉ CircuitSat` (the three bits parse as a constant-false gate, which becomes the output). Both proved in scratch. Legitimate for a total encoding; must be stated, and the docstring states it (with one imprecision, section 6). |
| No designated arity: `CircuitSat` asks for *some* `y` of any length | Equivalent to quantifying over assignments to the input gates, by the padding and truncation facts above. |

Density check by evaluation (not a proof): of the strings of length
0, 1, …, 8 the numbers in `CircuitSat` are 0, 0, 0, 4, 8, 16, 32, 64, 130.

**Remark on binary references (not a defect, not formalized).** With
references written in binary, a circuit with `s` gates has a code of length
`O(s log s)` instead of `O(s²)`. The binary-reference language is also
NP-complete, by an easy argument in both directions: a binary code of length
`n` has at most `n` gates and, after clamping references larger than the gate
count (they read `false` anyway), rewrites to a unary code of length `O(n²)`
in polynomial time; and a unary code rewrites to a binary one in linear time.
So the choice of unary does not change the complexity-theoretic content. It
would matter only for fine-grained statements (for example quasi-linear
reductions), which the file does not make.

### (c) Witness bound and hand-built instances

`circuitSat_iff` bounds the witness by `|w|`; this holds because a code of
length `n` has at most `n` gates (`parse_length`). It is what `inNP_circuitSat`
uses, with certificate polynomial `X` and verifier
`fun p => evalCode p.1 p.2`.

Instances (kernel-checked in scratch unless marked "eval"):

| Code | Result |
| --- | --- |
| `encode [gInp, gInp, gAnd 0 1]` = `00000 00000 1000 10` | in `CircuitSat`, witness `[true, true]`; eval: `[true,false] ↦ false`, `[true] ↦ false` (padding), `[true,true,false,true] ↦ true` (surplus ignored) |
| `encode [gInp, gNot 0, gAnd 0 1]` (`x ∧ ¬x`) | not in (the file's `contradiction_notMem_circuitSat`) |
| `encode [gConst true]`, `encode [gConst false]` | in, not in |
| `[]` | not in |
| `[true]` (fewer than three bits) | not in (eval) |
| `[false, true, true]` (constant-true opcode, references cut off) | in |
| `[false, false, false]` (input opcode, references cut off) | in |
| `encode [gConst true] ++ [true, false]` | in |
| `encode [gConst true] ++ [false, true, false]` | not in |
| `encode [gConst true] ++ 001111` | parses as `[const true, NOT 3 0]`; in (eval) |
| `encode [gNot 5]`, `encode [gAnd 3 4]` (dangling) | in, not in (first kernel-checked, second eval) |
| `[inp, inp, XOR 0 1]`, `[inp, NAND 0 0, AND 0 1]` | in, not in (eval over all inputs) |

All agree with the documented semantics.

## 3. Is hardness genuine?

**Statement.** `NPHard CircuitSat` unfolds to
`∀ A : Language Bool, InNP A → PolyTimeReducible A CircuitSat`; the proof
begins `intro A hA` and uses nothing else about `A`.

**The reduction function.**

```lean
noncomputable def tabFun (κ : ℕ) (lg : List RGate) (u0 : Fin κ → Bool)
    (sp0 sp1 : Option (Option Bool) → PCell κ) (P1 P2 : Polynomial ℕ) (x : List Bool) : List Bool :=
  encode (tabGates κ lg u0 sp0 sp1 P1 P2 x)
```

A transitive scan of the project constants it uses gives only `tabGates`,
`syms`, `headFirst`, `pcellGates`, `blockOf`, `inpBit`, `PCell`, `RGate`, the
gate constructors, `encGate`, `encode` and matchers. It mentions no
`Language`, no `InNP`, no machine, no `decide` and no choice principle applied
to anything depending on `x`. It is `noncomputable` only because Mathlib's
`Polynomial.eval` is. It depends on `A` through seven constants: a width `κ`,
a gate list `lg`, a blank cell `u0`, two finite tables `sp0`, `sp1` and two
polynomials.

**Computability is proved for all constants.**

```text
CSat.tabFun_computable :
  (∀ (A : Type) [Fintype A], Nonempty (TM2ComputableInPolyTime id id List.reverse)) →
  (∀ (A : Type) [Fintype A], Nonempty (TM2ComputableInPolyTime id id CSat.repFun)) →
  ∀ (κ : ℕ), 0 < κ → ∀ (lg : List RGate) (u0 : Fin κ → Bool)
    (sp0 sp1 : Option (Option Bool) → PCell κ) (P1 P2 : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBits (CSat.tabFun κ lg u0 sp0 sp1 P1 P2))
```

The two hypotheses are discharged by `revComputable` and `repComputable`,
which are unconditional. So although `lg` is obtained by `exists_lg` (an
existence statement about a finite local rule, itself defined with
`Function.invFun` on a finite encoding), no choice of constants could make the
reduction stronger than a polynomial-time machine. This is the same safeguard
the earlier audit found for `redFun` in `Universal.lean`.

**Correctness chain (statements read, arithmetic checked by hand).**

- `inNP_exact`: from `InNP A`, a single-tape verifier `V` and `p` with
  `x ∈ A ↔ ∃ d, |d| = 2·p(|x|) ∧ V (x, d) = true`. Exact length makes the
  verifier's input length, hence its time bound, a function of `|x|` alone.
- `tab_eval`: for every `x`, `y`,
  `evalCode (tabFun … P1 (2q + 8) x) y = V (x, first P1(|x|) bits of y, padded with false)`,
  under the run hypothesis of `SingleTapePolyTime` and `LgSpec … lg`. This is
  an equation of Boolean values for *every* `y`, not a statement about
  membership, so it cannot hold for a cheap reason.
- `reduction_exists` instantiates `P1 = 2p`. Forward: a certificate `d` of
  length `2p(|x|)` is its own witness `y`. Backward: any satisfying `y` gives
  the certificate "first `2p(|x|)` bits of `y`, padded", of exactly the
  required length. Both directions are right; the padding convention of the
  evaluator is exactly what the backward direction needs.
- `tableau_acc` requires `|zs| + 2T + 10 ≤ S` and `(T + 2)·S ≤ N`;
  `tab_eval` supplies `S = L + 2`, `N = (L + 2)²` with
  `L = |x| + P1 + 2q(|x| + P1) + 8`, `T = q(|x| + P1)`. Both inequalities hold.
- `npHard_circuitSat` discards two facts supplied by `SingleTapePolyTime`
  (injectivity of `embed` and `embed s ≠ default`). I checked that this is
  sound: the tableau's first row is literally `(encodePair (x, d)).map embed`
  followed by blanks, which is the machine's initial tape, so neither fact is
  needed.

**Consistency.** `CircuitSat ≠ 0` and `CircuitSat ≠ ⊤` are proved in the file
from concrete instances and also follow from `not_npHard_empty` /
`not_npHard_univ` (scratch, one line each).
`npComplete_reducible circuitSat_npComplete Universal.npComplete_U` gives
mutual reducibility with the earlier universal language (scratch, compiles).

## 4. Holes and tricks

Search of `CircuitSat.lean` for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `ofReduceBool`,
`trustCompiler`, `macro`, `elab`, `syntax`, `notation`, `run_cmd`, `#eval`,
`partial`, `import all`, `attribute`, `private`, `local`: **no occurrence**
(the words "instance" and "import" in comments and the import header aside). The only attribute
  is `@[expose]` on the file's single `public section`.

- `decreasing_by`: one, for `parse`. It proves
  `(readRef (readRef w).2).2.length < (o1 :: o2 :: o3 :: w).length` from
  `readRef_length` twice and `omega`. Honest.
- `instance`: five `Fintype` instances for the finite stack and label types
  (`IOStk`, `RepStk`, `RepLbl`, `EK`, `EL`), each an explicit finite list.
- `noncomputable`: `syms`, `tabGates`, `tabFun`, `padF`, `copyPoly`
  (polynomial evaluation); `encE`, `FbE` (`Fintype.equivFin`,
  `Function.invFun`, used only to define the finite local rule);
  `unpComputable`; and the machines `drainMachine`, `revMachine`,
  `repMachine`, `eTM`.
- Machine programs: `drainProg`, `revProg`, `repProg`, `eProg` are ordinary
  `def`s by pattern matching on labels; the machines are `noncomputable` only
  through their `Fintype` fields. `Classical.choice` enters through
  `(h : Nonempty (TM2OutputsInTime …)).some`, i.e. choosing a *run witness*
  for a fixed machine and input from a proof that one exists, and through
  `choose` in `exists_lg` (a finite choice of wire indices). In no case does a
  program, a transition table or a time polynomial depend on the input.
- `decide` occurs only in `encE` (equality in `Fin`), not on any proposition
  about a language.
- Imports: `public import` of `Universal`, `PPoly`, `CircuitsComplete`, and
  `import Mathlib.Tactic`. No `import all`.

**The `@[expose]` change to `CircuitsComplete.lean`.** It makes the bodies of
four definitions (`emptyCircuit`, `xorCircuit`, `Circuit.Has`, `Addable`)
visible to importers; theorems are unaffected. `CircuitSat.lean` needs this
to unpack `Circuit.Has` in `exists_lg`. Recompiling `CircuitsComplete.lean`
and its other importer `PPoly.lean` gives output byte-identical to
`replay-CircuitsComplete.txt` and `replay-PPoly.txt`. Exposing definition
bodies cannot change what is provable about already-compiled statements and
adds no axiom. No bad effect.

## 5. Recompilation and evidence

```sh
cd formalization && ./lakew env lean PvsNpCertificates/CircuitSat.lean
```

Exit 0, about 22 seconds, no warnings, 16 lines (the items of the first row
of the verification table), each
`[propext, Classical.choice, Quot.sound]` except `CSat.circuitSat_ne_zero`
(`[propext, Quot.sound]`).

**`formalization/evidence/replay-CircuitSat.txt` does not exist**, although
`scripts/verify_lean_certificates.py` expects one report per source file.
There was therefore nothing to compare with. The coordinator must generate it
by the normal replay procedure before the result is recorded.

Named theorems and their axiom lines:

| Theorem | `#print axioms` in source |
| --- | --- |
| `inNP_circuitSat`, `npHard_circuitSat`, `circuitSat_npComplete`, `pEqNP_iff_inP_circuitSat` | yes |
| `CSat.encCircuit_mem`, `CSat.circuitSat_iff`, `CSat.circuitSat_ne_zero`, `CSat.circuitSat_ne_top` | yes |
| `CSat.evalComputable`, `CSat.inNP_exact`, `CSat.tableau_acc`, `CSat.ca_out`, `CSat.exists_lg`, `CSat.revComputable`, `CSat.repComputable`, `CSat.tabFun_computable` | yes |
| `CSat.ca_rep`, `CSat.tab_eval`, `CSat.reduction_exists` (all named in the module docstring) | **no**; scratch output: `propext`, `Classical.choice`, `Quot.sound` |

Since the four main theorems depend on these three, their axioms are already
covered transitively; the missing lines are a matter of the repository's own
convention.

## 6. The module docstring

Accurate on: the two headline theorems; "classical material (Cook 1971, Levin
1973)"; "Nothing here bears on whether P = NP"; the opcode table; unary
back-references; sequential inputs; missing inputs and early references read
`false`; the output convention; "membership of an ill-formed string is
whatever the total evaluator returns"; `encCircuit_mem` with `0 < s`; the
converse not being claimed; the quadratic blow-up; six stacks and linear time
for the evaluator (`EK` has six constructors, time `6N + 9`); certificates of
length exactly `2p(|x|)`; the non-constructive origin of `lg`. I did not
verify the index formula `i = t·S + j + 3` of step 3 beyond its consistency
with `caStep` and `pre0`.

Imprecise or overstated:

1. "The Cook–Levin theorem for circuit satisfiability". Cook and Levin proved
   completeness of propositional satisfiability and related problems, not of
   this language. Replacement: "NP-completeness of circuit satisfiability
   (the circuit form of the Cook–Levin theorem), for one specific total
   encoding of circuits".
2. "A gate cut short by the end of the string is completed with empty
   references". Not exact: a reference that has started keeps the `true`s
   read so far (`001111` parses as NOT with first reference 3). Replacement:
   "A gate cut short by the end of the string is completed as if the missing
   terminators were present: a reference keeps the count read so far, and a
   reference that has not started is `0`."
3. "The converse statement, that every bitstring is the code of some
   `Circuit`, is not claimed." True but leaves the reader unsure what an
   arbitrary string means. Add: "Every bitstring has the same membership as
   the canonical code `encode (parse w)` of its gate list. A gate list may
   use NAND and XOR, may place input gates anywhere and may contain
   references before the first wire (read as `false`), so it is a
   straight-line program over a slightly larger basis than `Circuit`, not a
   `Circuit`. For `s = 0` the statement `encCircuit_mem` is false when
   `m > 0`."
4. Missing: that a non-empty stray tail of three or more bits is parsed as a
   further gate and so can change the output (section 2). One sentence
   suffices.

Documents that become stale when this result is recorded (not part of this
file): `docs/PROGRESS.md` ("SAT is not proved NP-complete (no Cook–Levin
theorem); the NP-complete language exhibited is an artificial universal one",
and the sentence near line 194) and `docs/RESEARCH_DIRECTION.md` ("the
Cook–Levin theorem for SAT … reducing it to SAT, or to circuit satisfiability
… is the natural next step"). Suggested replacement for the first: "Formula
satisfiability (CNF-SAT, 3-SAT) is not proved NP-complete; circuit
satisfiability is, in one encoding (`CircuitSat.lean`)."

## 7. Draft paragraph for `docs/PROGRESS.md`

> ### Circuit satisfiability is NP-complete (Lean)
>
> Status: **kernel-checked; classical result (the circuit form of the
> Cook–Levin theorem); independently audited
> ([report](../research/reports/2026-12-24-circuit-sat-independent-audit.md)).**
>
> [`CircuitSat.lean`](../formalization/PvsNpCertificates/CircuitSat.lean)
> proves `circuitSat_npComplete : NPComplete CircuitSat` and
> `pEqNP_iff_inP_circuitSat : PEqNP ↔ InP CircuitSat` for the classes of
> `Statement.lean`. `CircuitSat` is the set of bitstrings `w` for which some
> input `y` makes `CSat.evalCode w y` true. The evaluator is total: it reads
> every bitstring as a list of gates (input, constants, NOT, AND, OR, NAND,
> XOR; three opcode bits and two back-references in unary) and returns the
> last wire. Input gates take the bits of `y` in order; missing inputs and
> references before the first wire read `false`; a truncated final gate is
> completed and up to two stray bits are dropped. Membership of an ill-formed
> string is whatever these conventions give. The link to the `Circuit` type of
> `Circuits.lean` is one-directional: `CSat.encCircuit_mem` shows that a
> circuit with at least one gate is satisfiable exactly when its code is in
> `CircuitSat`; not every string is the code of a `Circuit`, and no
> size-preserving translation back is proved. Unary references make codes up
> to quadratically longer than a binary description; the binary-reference
> variant is not formalized. Hardness is by a tableau of a single-tape
> verifier; the reduction's gate list is obtained from an existence statement,
> but its polynomial-time computability is proved for every choice of its
> constants. Formula satisfiability (CNF-SAT, 3-SAT) is not formalized. The
> result is classical and says nothing about whether `CircuitSat` is in P.

## Defects, by severity

| # | Severity | Defect | Action |
| --- | --- | --- | --- |
| 1 | medium (procedural) | No `formalization/evidence/replay-CircuitSat.txt` | generate by the normal replay; expected content is the 16 lines above |
| 2 | low | `CSat.ca_rep`, `CSat.tab_eval`, `CSat.reduction_exists` are named in the docstring but have no `#print axioms` line | add three lines |
| 3 | low | Docstring items 1–4 of section 6 | reword |
| 4 | low | `docs/PROGRESS.md` and `docs/RESEARCH_DIRECTION.md` will be stale; PROGRESS has no section yet | section 7 and the replacement in section 6 |
| 5 | note | No theorem states what an arbitrary string means; `mem_iff_parse`, `runGates_ext` and a size-preserving translation to `Circuit` would close the gap between "circuits in this encoding" and "the repository's circuits" | optional; first two are proved in the appendix |

No defect affects the truth of any theorem in the file.

## Unresolved step and next obligation

- Unresolved: the link from arbitrary gate lists back to `Circuit` with a
  polynomial (in fact linear) size bound. Next concrete obligation: prove
  `∀ gs, ∃ s ≤ 4 * gs.length + 1, ∃ c : Circuit (gs.countP RGate.isInp) s,
  ∀ y, (runGates gs y []).headD false = c.eval (fun j => y.getD j false)`.
- Not formalized: CNF-SAT / 3-SAT (a Tseitin transformation from
  `CircuitSat`), and the binary-reference encoding.

## Residual trust assumptions

- The Lean 4.35.0 kernel, the pinned Mathlib, and the three standard axioms.
- That `InP`, `InNP`, `PolyTimeReducible` and `SingleTapePolyTime` are the
  intended notions (earlier audits; not re-examined).
- That the built `.olean` files of the imports correspond to their sources (I
  recompiled `CircuitSat.lean`, `CircuitsComplete.lean` and `PPoly.lean`
  only, against the existing build).
- Tactic bodies were not read; soundness of the proofs rests on the kernel.
- The judgement that the language is fairly named is a human-style
  judgement, supported by section 2 but not a theorem.

## Appendix: scratch files (not in the repository)

Compiled with `cd formalization && ./lakew env lean <file>` in a scratch
directory; one file contained a deliberate `sorry` placeholder that was
replaced by the proof below before the results were recorded.

```lean
import PvsNpCertificates.CircuitSat
import Mathlib.Tactic
open PvsNpCertificates PvsNpCertificates.CSat

theorem runGates_ext : ∀ (gs : List RGate) (y y' v : List Bool),
    (∀ j, y.getD j false = y'.getD j false) → runGates gs y v = runGates gs y' v
  | [], _, _, _, _ => rfl
  | g :: gs, y, y', v, h => by
    have h0 : y.headD false = y'.headD false := by
      have := h 0
      cases y <;> cases y' <;> simpa using this
    have ht : ∀ j, y.tail.getD j false = y'.tail.getD j false := by
      intro j
      have := h (j + 1)
      cases y <;> cases y' <;> simpa using this
    show runGates gs _ (gop _ _ _ _ _ _ :: v) = runGates gs _ (gop _ _ _ _ _ _ :: v)
    rw [h0]
    cases g.isInp
    · exact runGates_ext gs _ _ _ h
    · exact runGates_ext gs _ _ _ ht

theorem evalCode_is_circuit (w : List Bool) :
    ∃ (s : ℕ) (c : Circuit w.length s), ∀ y : List Bool,
      evalCode w y = c.eval (fun j => y.getD j false) := by
  obtain ⟨s, c, hc⟩ := exists_computedBySize w.length (fun x => evalCode w (List.ofFn x))
  refine ⟨s, c, fun y => ?_⟩
  rw [hc]
  show _ = evalCode w (List.ofFn fun j : Fin w.length => y.getD j false)
  rw [evalCode_take w y]
  unfold evalCode
  rw [runGates_ext]
  intro j
  by_cases hj : j < w.length
  · simp [List.getD_eq_getElem?_getD, hj, List.getElem?_take]
  · simp [List.getD_eq_getElem?_getD, hj, List.getElem?_take]

theorem encCircuit_mem_fails_s0 :
    encCircuit (emptyCircuit 1) ∈ CircuitSat ∧
      ¬ ∃ x : Fin 1 → Bool, (emptyCircuit 1).eval x = true := by
  constructor
  · refine ⟨[true], ?_⟩
    unfold encCircuit
    rw [evalCode_encode]
    rfl
  · rintro ⟨x, hx⟩
    simp [Circuit.eval] at hx

theorem encode_injective : Function.Injective encode := fun a b h => by
  have := congrArg parse h
  rwa [parse_encode, parse_encode] at this

theorem mem_iff_parse (w : List Bool) : w ∈ CircuitSat ↔ encode (parse w) ∈ CircuitSat := by
  show (∃ y, evalCode w y = true) ↔ ∃ y, evalCode (encode (parse w)) y = true
  simp only [evalCode, parse_encode]

theorem and_mem : encode [gInp, gInp, gAnd 0 1] ∈ CircuitSat :=
  ⟨[true, true], by rw [evalCode_encode]; rfl⟩
theorem trunc_const_true : [false, true, true] ∈ CircuitSat := by
  refine ⟨[], ?_⟩
  unfold evalCode
  rw [parse_cons3]
  simp [readRef, parse_nil, runGates, RGate.val, gop, RGate.isInp]
theorem trunc_input : [false, false, false] ∈ CircuitSat := by
  refine ⟨[true], ?_⟩
  unfold evalCode
  rw [parse_cons3]
  simp [readRef, parse_nil, runGates, RGate.val, gop, RGate.isInp]
theorem malformed_tail : encode [gConst true] ++ [true, false] ∈ CircuitSat := by
  refine ⟨[], ?_⟩
  unfold evalCode
  have : encode [gConst true] ++ [true, false] = encGate (gConst true) ++ [true, false] := by
    simp [encode]
  rw [this, parse_encGate_append, parse_two]
  rfl
theorem garbage_flips : encode [gConst true] ++ [false, true, false] ∉ CircuitSat := by
  rintro ⟨y, hy⟩
  unfold evalCode at hy
  have : encode [gConst true] ++ [false, true, false] =
      encGate (gConst true) ++ [false, true, false] := by simp [encode]
  rw [this, parse_encGate_append, parse_cons3] at hy
  simp [readRef, parse_nil, runGates, RGate.val, gop, RGate.isInp] at hy
theorem dangling_not : encode [gNot 5] ∈ CircuitSat := ⟨[], by rw [evalCode_encode]; rfl⟩

example : PolyTimeReducible CircuitSat Universal.U ∧ PolyTimeReducible Universal.U CircuitSat :=
  npComplete_reducible circuitSat_npComplete Universal.npComplete_U
example : CircuitSat ≠ 0 := fun h => not_npHard_empty (h ▸ npHard_circuitSat)
example : CircuitSat ≠ ⊤ := fun h => not_npHard_univ (h ▸ npHard_circuitSat)
```

The last three examples additionally import `PvsNpCertificates.Closure` and
`PvsNpCertificates.ReductionSanity`. Rows marked "eval" in section 2 were
obtained with `#eval` of a brute-force search over all inputs of length
`|w|`; they are exploration, not proof.
