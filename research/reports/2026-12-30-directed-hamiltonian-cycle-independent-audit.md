# Independent audit of `HamCycle.lean`

Date: 2026-12-30. Reviewer: independent adversarial agent. Scope:

- [`HamCycle.lean`](../../formalization/PvsNpCertificates/HamCycle.lean)
  (4343 lines, 261 theorems, SHA-256 `523e4509…d47885c5d6`), committed in
  `fa50a8e` and unchanged since; reviewed at head `3b5cb06`;
- its description in `docs/PROGRESS.md` (section "Directed Hamiltonian Cycle
  is NP-complete (Lean)"), the `HamCycle` row of `docs/GUIDE.md`, its entry
  in `docs/LEAN_VERIFICATION.md`, `README.md`, and the header comment of the
  Lean file. These texts were drafted by the proof agent and had not been
  reviewed;
- statements elsewhere in `docs/PROGRESS.md`, `docs/GUIDE.md`,
  `docs/RESEARCH_DIRECTION.md` and `README.md` that the file makes out of
  date or incomplete.

The definitions `InP`, `InNP`, `PEqNP`, `PolyTimeReducible`, `NPHard`,
`NPComplete`, the language `CnfSat` with the formula code `CnfS.decodeCnf`
and the theorem `npHard_cnfSat`, the graph code `ISet.encodeIS` /
`ISet.decodeIS`, the round `Clq.roundF`, the counter machine `CnfS.absF`,
the generic transducer machine, the scan `anyComputableInPolyTime` and the
negation `notComputableInPolyTime` were audited earlier
([statement](2026-12-23-statement-independent-audit.md),
[composition](2026-12-23-composition-counting-independent-audit.md),
[SAT](2026-12-24-sat-and-step-r1-independent-audit.md),
[Independent Set](2026-12-24-independent-set-independent-audit.md),
[Clique](2026-12-24-clique-independent-audit.md),
[universal language](2026-12-24-np-complete-independent-audit.md),
[closure](2026-12-24-closure-circuits-independent-audit.md),
[sanity checks](2026-12-23-sanity-checks-independent-audit.md)). I did not
re-audit them; I confirmed that this file uses those same constants.

## Plain-language summary

A directed graph has a Hamiltonian cycle if one can walk along its arcs, in
their direction, through every vertex exactly once and arrive back at the
start. The file claims a Lean proof that deciding this is NP-complete. The
kernel accepted the file. What a human has to judge is whether the language
is this problem, whether the graph that the reduction builds from a formula
(which is not the textbook graph) has a Hamiltonian cycle exactly when the
formula is satisfiable, whether the reduction is computed as specified on
every input, whether the verifier can be fooled, and whether the documents
say more than the theorems.

Outcome: **the theorems are as claimed and I found no flaw in them. No defect
of high or medium severity.**

- **The semantics is the directed Hamiltonian cycle problem.**
  `DHam.HasHamCycle n E` asks for an arrangement of the numbers below `n`,
  each exactly once, in which every entry has a listed arc to the next one
  and the last one to the first. My own decider, which tries every ordering
  of `0, …, n − 1`, is proved equal to it for every `n` and `E`
  (kernel-checked in scratch, from Mathlib only). A graph with one vertex
  needs the loop, a graph with two vertices needs both arcs; these are the
  directed cycles of length one and two. The only real convention is that
  the graph without vertices is a member.
- **The graph of a formula is described correctly, and it works.** It is
  Sipser's graph for Hamiltonian paths with five changes, of which the
  documents state four (section 3). I re-derived both directions of
  `DHam.hcE_correct` in section 4. Two Hamiltonian-cycle searches of my own
  and my own satisfiability test agree on all 59 631 graphs of formulas that
  I tried, the largest with 744 vertices. In scratch I proved from the file's
  theorems what happens without the hypothesis "all variables below `L`":
  the graph then decides the formula with the literals of the other
  variables deleted.
- **The reduction is computed as specified.** `DHam.hcRed_spec` is a string
  equality for every bitstring. `hcRed w` is a canonical code whose arc set
  is the one I construct from my own decoding of `w`, on all 32 767
  bitstrings of length at most 14 and on 350 pseudo-random further inputs;
  my search on the decoded output agrees with my satisfiability test on all
  8191 bitstrings of length at most 12 and on those 350. Unfinished tails
  produce no output: only the number of rows depends on them.
- **The verifier cannot be fooled, and this does not rest on my reading of
  it.** `DHam.hV_iff` says for every pair of bitstrings, with no hypothesis,
  that the verifier accepts exactly when the entries of the certificate are
  a Hamiltonian cycle of the decoded instance in list form. I also failed to
  break it: 64 named attacks behave as predicted, and the verifier agrees
  with my own acceptance predicate on 105 430 further pairs, none of which
  is accepted for a no-instance.
- **The documents describe the file accurately.** What I found are
  omissions and passages elsewhere that the file makes out of date
  (section 9): the `HamCycle` row of `docs/GUIDE.md` stands in the table of
  coNP and the polynomial hierarchy, and the guide's list, diagram and
  format table of the NP-complete problems do not mention the problem (D1);
  the list of differences from the textbook graph omits one difference and
  speaks of a closing arc that the textbook theorem, which is about paths,
  does not have (D2); `README.md` lists the module but not the result (D3);
  `docs/RESEARCH_DIRECTION.md` still names Hamiltonian cycle as future work
  (D4).

This is classical material (Karp 1972; the construction follows Sipser's
Theorem 7.46). It says nothing about whether P = NP.

## Verification level

| Item | Level |
| --- | --- |
| The 261 theorems of `HamCycle.lean` | kernel-checked (recompiled by me, about 17 s of processor time; output byte-identical to the stored evidence) |
| That the statements match the prose and the textbook problem | independently reviewed written judgement (this report), supported by kernel-checked scratch lemmas and examples |
| `hamB n E = true ↔ DHam.HasHamCycle n E` for my decider `hamB` (all orderings of `0, …, n − 1`), for every `n` and `E` | kernel-checked in scratch from Mathlib only (axioms `propext`, `Classical.choice`, `Quot.sound`); not in the repository |
| 29 statements `HasHamCycle n E` / `¬ HasHamCycle n E` for hand-built graphs, 22 membership statements for concrete strings, 16 decoder values, 2 code strings (section 2) | kernel-checked in scratch (`decide +kernel`, through my decider) |
| `HasHamCycle (hcN L f) (hcE L f) ↔ Satisfiable (restrict L f)` for every `L` and `f` with no hypothesis; `HasHamCycle (hcN L f) (hcE L f) → Satisfiable f`; two counterexamples to the converse; `hcRed w ∈ StrictCode` for every `w`; `hV (x, c ++ true^j) = hV (x, c)`; the permutation form for `n = 0` and `n = 1` (sections 4 to 6) | kernel-checked in scratch (standard axioms), built on the file's theorems; not in the repository |
| 16 further values of `hV`, 3 of the certificate code, 8 of the reduction and of the formula decoder, 3 arc lists `hcE L f` | kernel-checked in scratch (`decide`, `decide +kernel`) |
| My re-derivation of `gad_iff` (section 4) | informal argument; the formal counterparts are `DHam.gad_sound`, `DHam.gad_complete` |
| The file's graph against my construction and my two searches against my satisfiability test (60 996 graphs, 1365 of them outside the hypothesis); `hcRed w` against my own decoders, encoder and construction (33 117 inputs); `hV` against my own acceptance predicate (105 494 pairs); my searches against a search over all orderings (80 767 small graphs) | numerical exploration by `#eval` with my own programs, not proof (the general statements are kernel-checked in the file) |
| The textbook graph; the undirected problem; Hamiltonian path; the travelling salesman problem; a strict format; binary vertex numbers | not formalized; the documents say so |

I did not read tactic bodies line by line. I read the header, all 87
definitions, the six inductive types, the structure and the seven instances,
all statements, and the proofs of `hs_chain_iff`, `hasHamCycle_iff_list`,
`hamList_succ`, `hamList_map`, `hamList_length_lt`, the theorems on the
conventions and the sanity examples, `hasHamCycle_iff_perm` with its two
lemmas, the whole of Part 3 from `gs_r_first` to `gad_sound`,
`gad_complete`, `sat_iff_dir`, `mem_hcE`, Part 6 (`certList_encCert`,
`encCert_length_le`, `vq_chain_iff`, `accB_iff`), `vm_writer`, `hV_spec`,
`vm_hVe_computable`, `hV_computable`, `hq_main`, `hcRed_spec`,
`hcRed_computable`, and all of Part 9.

Scratch files (outside the repository, session-local, not kept): `S1.lean`
(statements), `S2.lean` (my decider, instances, strings), `AudLib.lean` (my
searches, satisfiability test, construction, decoders and encoders),
`S3*.lean` (graphs of formulas), `S4*.lean` (verifier), `S5*.lean` and
`S7.lean` (machine), `S6.lean` (scratch lemmas). The essential contents are
reproduced below so that they can be rebuilt.

## 1. Exact statements

Printed by `#check` / `#print` in a scratch file importing the root module:

```lean
def DHam.HamList : {α : Type} → (α → α → Prop) → (α → Prop) → List α → Prop :=
  fun r S l => l.Nodup ∧ (∀ v, v ∈ l ↔ S v) ∧ Cycle.Chain r ↑l
def DHam.HasHamCycle : ℕ → List (ℕ × ℕ) → Prop :=
  fun n E => ∃ s : Cycle ℕ, s.Nodup ∧ (∀ v, v ∈ s ↔ v < n) ∧ Cycle.Chain (fun u v => (u, v) ∈ E) s
def DirHamCycle : Language Bool :=
  {w | DHam.HasHamCycle (ISet.decodeIS w).2.1 (ISet.decodeIS w).1}

inNP_dirHamCycle             : InNP DirHamCycle
cnfSat_reducible_dirHamCycle : PolyTimeReducible CnfSat DirHamCycle
npHard_dirHamCycle           : NPHard DirHamCycle
dirHamCycle_npComplete       : NPComplete DirHamCycle
pEqNP_iff_inP_dirHamCycle    : PEqNP ↔ InP DirHamCycle

DHam.hasHamCycle_iff_list : ∀ n E, HasHamCycle n E ↔ ∃ l, HamList (fun u v => (u, v) ∈ E) (fun v => v < n) l
DHam.hamList_iff_chain    : HamList r S l ↔ l.Nodup ∧ (∀ v, v ∈ l ↔ S v) ∧ List.IsChain r l ∧
                              ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, r a b
DHam.hamList_iff_getElem  : HamList r S l ↔ l.Nodup ∧ (∀ v, v ∈ l ↔ S v) ∧
                              ∀ i < l.length, ∀ a b, l[i]? = some a → l[(i + 1) % l.length]? = some b → r a b
DHam.hasHamCycle_iff_perm : 2 ≤ n → ∀ E, (HasHamCycle n E ↔ ∃ σ : Equiv.Perm (Fin n),
                              (∀ v, (↑v, ↑(σ v)) ∈ E) ∧ ∀ u v, ∃ k, (σ ^ k) u = v)
DHam.hasHamCycle_zero     : ∀ E, HasHamCycle 0 E
DHam.hasHamCycle_one      : ∀ E, HasHamCycle 1 E ↔ (0, 0) ∈ E
DHam.hasHamCycle_two      : ∀ E, HasHamCycle 2 E ↔ (0, 1) ∈ E ∧ (1, 0) ∈ E
DHam.hasHamCycle_congr    : (∀ u v, u < n → v < n → ((u, v) ∈ E ↔ (u, v) ∈ E')) → (HasHamCycle n E ↔ HasHamCycle n E')
DHam.hasHamCycle_noLoop   : 2 ≤ n → ∀ E, (HasHamCycle n E ↔ HasHamCycle n (E.filter fun e => decide (e.1 ≠ e.2)))
DHam.hasHamCycle_out      : HasHamCycle n E → ∀ v < n, (∃ u < n, (v, u) ∈ E) ∧ ∃ u < n, (u, v) ∈ E
DHam.mem_dirHamCycle_of_zero  : ∀ w, (ISet.decodeIS w).2.1 = 0 → w ∈ DirHamCycle
DHam.encodeIS_mem_dirHamCycle : ∀ E n k, ISet.encodeIS E n k ∈ DirHamCycle ↔ HasHamCycle n E

DHam.hV_iff        : ∀ x c, hV (x, c) = true ↔
                       HamList (fun u v => (u, v) ∈ (ISet.decodeIS x).1) (fun v => v < (ISet.decodeIS x).2.1) (certList c)
DHam.hV_sound      : ∀ x c, hV (x, c) = true → x ∈ DirHamCycle
DHam.hV_complete   : ∀ x ∈ DirHamCycle, ∃ c, c.length ≤ x.length * x.length ∧ hV (x, c) = true
DHam.hV_correct    : ∀ x, x ∈ DirHamCycle ↔ ∃ c, c.length ≤ x.length * x.length ∧ hV (x, c) = true
DHam.hV_spec       : ∀ x c, ∃ E', (E' = (ISet.decodeIS x).1 ∨ (ISet.decodeIS x).2.1 = 0) ∧
                       hV (x, c) = accB E' (ISet.decodeIS x).2.1 (certList c)
DHam.accB_iff      : ∀ E n vs, accB E n vs = true ↔ HamList (fun u v => (u, v) ∈ E) (fun v => v < n) vs
DHam.hV_computable : Nonempty (Turing.TM2ComputableInPolyTime encodePair Computability.encodeBool hV)

DHam.mem_hcE     : ∀ L f u v, (u, v) ∈ hcE L f ↔ ∃ a b, GArc L f.length (hcPos f) (hcNeg f) a b ∧
                     gnum f.length a = u ∧ gnum f.length b = v
DHam.gnum_inj    : GValid L K a → GValid L K b → gnum K a = gnum K b → a = b
DHam.gnum_lt     : GValid L K a → gnum K a < 3 * (K + 1) * (L + 1)
DHam.gnum_surj   : u < 3 * (K + 1) * (L + 1) → ∃ a, GValid L K a ∧ gnum K a = u
DHam.hcE_lt      : ∀ L f, ∀ e ∈ hcE L f, e.1 < hcN L f ∧ e.2 < hcN L f
DHam.hcE_noLoop  : ∀ L f, ∀ e ∈ hcE L f, e.1 ≠ e.2
DHam.gad_sound   : ∀ L K P N (nx pv : HV → HV), (∀ v, GValid L K v → GValid L K (nx v) ∧ GValid L K (pv v) ∧
                     GArc L K P N v (nx v) ∧ GArc L K P N (pv v) v ∧ pv (nx v) = v ∧ nx (pv v) = v ∧ nx (nx v) ≠ v) →
                     ∃ d : ℕ → Bool, ∀ q < K, ∃ i < L, d i = true ∧ P i q ∨ d i = false ∧ N i q
DHam.gad_complete : ∀ L K P N d, (∀ q < K, ∃ i < L, d i = true ∧ P i q ∨ d i = false ∧ N i q) →
                     ∃ l, HamList (GArc L K P N) (GValid L K) l
DHam.gad_iff     : ∀ L K P N, (∃ l, HamList (GArc L K P N) (GValid L K) l) ↔
                     ∃ d : ℕ → Bool, ∀ q < K, ∃ i < L, d i = true ∧ P i q ∨ d i = false ∧ N i q
DHam.hcE_correct : ∀ L f, (∀ c ∈ f, ∀ l ∈ c, l.2 < L) → (HasHamCycle (hcN L f) (hcE L f) ↔ CnfS.Satisfiable f)

DHam.hcRed_spec  : ∀ w, hcRed w = ISet.encodeIS (hcE w.length (CnfS.decodeCnf w)) (hcN w.length (CnfS.decodeCnf w)) 0
DHam.hcRed_mem   : ∀ w, w ∈ CnfSat ↔ hcRed w ∈ DirHamCycle
DHam.hcRed_nil   : hcRed [] = ISet.encodeIS [(0, 1), (1, 2), (2, 0)] 3 0
DHam.hcRed_computable : Nonempty (Turing.TM2ComputableInPolyTime encodeBits encodeBits hcRed)
```

`NPComplete`, `NPHard`, `InNP`, `InP`, `PolyTimeReducible`, `PEqNP` print as
the definitions of `Statement.lean` and `Composition.lean`; `CnfSat`,
`CnfS.Satisfiable`, `CnfS.decodeCnf`, `ISet.encodeIS` and `ISet.decodeIS`
are the existing constants. Each of these names, and each of `DirHamCycle`,
`HasHamCycle`, `HamList`, has one definition in the project. Nothing is
shadowed: every name resolved without ambiguity, and the new names live in
`PvsNpCertificates` (the language and the five headline theorems) or in
`PvsNpCertificates.DHam`. The five headline theorems have no hypotheses and
no implicit arguments, and each depends on `propext`, `Classical.choice`,
`Quot.sound` only. The hypotheses that the header lists for helper theorems
(`hcE_correct`, `sat_iff_dir`, `hamList_succ`, `hasHamCycle_noLoop`,
`hasHamCycle_iff_perm`, `encCert_length_le`, `gad_sound`, `gnum_inj`,
`gnum_lt`) are the ones printed. The other helper statements with a premise
are implications whose premise is their content (for example
`hasHamCycle_congr`, `hasHamCycle_out`, `gad_complete`, `gnum_surj`).

One remark on a hypothesis. `hasHamCycle_iff_perm` assumes `2 ≤ n`; the
statement also holds for `n = 0` and `n = 1` (kernel-checked in scratch from
`hasHamCycle_zero` and `hasHamCycle_one`). The documents say "for `n ≥ 2`",
which is what the theorem says; nothing needs to change.

## 2. Is this the directed Hamiltonian cycle problem?

### (a) What the definition says

Mathlib's `Cycle α` (`Mathlib/Data/List/Cycle.lean`) is the quotient of
`List α` by rotation. On the class of a list `l`,

- `s.Nodup` is `l.Nodup` (no entry occurs twice), `v ∈ s` is `v ∈ l`;
- `Cycle.Chain r s` is `True` for the empty list, and for `l = a :: m` it is
  `List.IsChain r (a :: (m ++ [a]))`: the relation holds from every entry to
  the next one and from the last entry to the first
  (`Cycle.chain_coe_cons` is `Iff.rfl`).

So `HasHamCycle n E` says: there is a list `v₀, …, v_{m−1}`, given up to
rotation, without repetition, whose entries are exactly the numbers below
`n` (hence `m = n`), with `(vᵢ, vᵢ₊₁) ∈ E` for `i + 1 < n` and
`(v_{n−1}, v₀) ∈ E`. That is a Hamiltonian cycle of the directed graph with
vertices `0, …, n − 1` and the arcs of `E` between them. The orientation is
respected, an arc with an endpoint `≥ n` can never be used because all
entries are below `n`, and a repeated pair or the order of the list plays no
role because only membership in `E` is asked. The list form
`hasHamCycle_iff_list` is this reading with a representative of the class.

I did not rely on the file's list forms. My own decider

```lean
def adjB (E : List (ℕ × ℕ)) : List ℕ → Bool
  | a :: b :: t => decide ((a, b) ∈ E) && adjB E (b :: t)
  | _ => true
def cycB (E : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | a :: m => adjB E (a :: (m ++ [a]))
def hamB (n : ℕ) (E : List (ℕ × ℕ)) : Bool := (List.range n).permutations'.any (cycB E)
```

tries every ordering of `0, …, n − 1`, and
`hamB n E = true ↔ DHam.HasHamCycle n E` is kernel-checked in scratch for
every `n` and `E`, from Mathlib's `List.mem_permutations'`,
`Cycle.nodup_coe_iff`, `Cycle.mem_coe_iff`, `Cycle.chain_coe_cons` and
`List.perm_ext_iff_of_nodup` only.

### (b) Small cases and conventions

- `n = 0`: the empty arrangement qualifies, so the graph without vertices is
  a yes-instance whatever pairs are listed. This is a convention; a textbook
  would usually exclude the empty graph or not consider it.
- `n = 1`: a yes-instance exactly when the loop `(0, 0)` is listed. `n = 2`:
  exactly when both `(0, 1)` and `(1, 0)` are listed. These are not special
  rules but the directed cycles of length one and two. For directed graphs
  with loops and opposite arcs allowed this is the standard reading; a
  reader who expects "a single vertex is trivially Hamiltonian" should know
  it.
- For `n ≥ 2` loops are irrelevant (`hasHamCycle_noLoop`).
- Arcs with an endpoint `≥ n`, repeated arcs and loops are permitted in an
  instance and have no effect (the first by `hasHamCycle_filter`).

Hand-built instances, each a kernel-checked statement about
`DHam.HasHamCycle` obtained through my decider (`decide +kernel`):

| Graph | `n` | Answer |
| --- | --- | --- |
| directed triangle `0→1→2→0`; the same triangle with all arcs reversed | 3 | yes |
| triangle with one arc reversed: `(0,1), (2,1), (2,0)` | 3 | no |
| two disjoint 2-cycles | 4 | no |
| directed paths `0→1→2` and `0→1→2→3` | 3, 4 | no |
| the complete digraph (12 arcs) | 4 | yes |
| `(0,1), (1,2), (2,3), (3,1), (2,0)`: the Hamiltonian path `0,1,2,3`, every vertex with an in-arc and an out-arc, no Hamiltonian cycle | 4 | no |
| the same with `(3,0)` added | 4 | yes |
| no arc; the loop `(0,0)`; the arcs `(0,1), (1,0)` only | 1 | no; yes; no |
| `(0,1)`; `(1,0)`; both | 2 | no; no; yes |
| loops only; loops and `(0,1)`; `(0,0), (0,1), (1,0)` | 2 | no; no; yes |
| `(0,1), (1,2), (2,3), (3,0)`: the only way back passes through vertex 3 | 3 | no |
| the same four arcs | 4 | yes |
| `(0,1), (1,2), (2,7)`: the closing arc points out of range | 3 | no |
| triangle with the additional pairs `(9,9), (5,0), (0,5)` | 3 | yes |
| `(0,1), (0,1), (1,0)` (a repeated arc); the triangle listed in another order with a repetition | 2, 3 | yes |
| no pair; the pairs `(0,0), (3,4)` | 0 | yes |
| a 3-cycle and a 2-cycle | 5 | no |
| `(0,2), (2,4), (4,1), (1,3), (3,0), (0,1)` | 5 | yes |
| two triangles sharing the vertex 0 | 5 | no |

### (c) The code and ill-formed strings

The code is that of `IndependentSet.lean`: for every pair `(u, v)` the bits
`true, true^u, false, true^v, false`; then `false, true^n, false, true^k`.
The pairs are read as arcs from `u` to `v`; `k` is ignored
(`encodeIS_mem_dirHamCycle` holds for every `k`). Every bitstring is
decoded. Kernel-checked through my decider:

| String | Decoded `(E, n)` | Member |
| --- | --- | --- |
| empty; `true`; `true, true, true`; `true, false`; `true, false, true, true` (the string ends inside the first pair) | `([], 0)` | yes |
| `true, false, false` (one complete pair, then the end) | `([(0,0)], 0)` | yes |
| `false` | `([], 0)` | yes |
| `false, true` (the string ends inside the run for `n`) | `([], 1)` | no |
| `encodeIS [(0,0)] 1 0 = true, false, false, false, true, false` | `([(0,0)], 1)` | yes |
| the same without its last `false` | `([(0,0)], 1)` | yes |
| the same with one more `true` | `([(0,0)], 2)` | no |
| `encodeIS [(0,0)] 1 7`; the triangle with `k = 5` | | yes |
| the code of the triangle (20 symbols) followed by `false, true, false` | triangle, `n = 3` | yes |
| its first 19 symbols (the run for `n` not closed) | triangle, `n = 3` | yes |
| its first 18 symbols | triangle, `n = 2` | no |
| its first 17 symbols | triangle, `n = 1` | no |
| its first 16 symbols (ends with the `false` that closes the pair list) | triangle, `n = 0` | yes |
| its first 12 symbols (ends inside the third pair) | `([(0,1), (1,2)], 0)` | yes |
| `encodeIS [(0,1), (2,1), (2,0)] 3 0` | | no |
| `encodeIS [(0,1)] 2 0`; `encodeIS [(0,1), (1,0)] 2 0` | | no; yes |

So a string that ends inside the list of pairs, or whose run for `n` is
empty, decodes to a graph without vertices and is a member; a string that
ends inside the run for `n` has the number of `true`s read so far as `n`;
everything after the `false` that closes the run for `n` is ignored. These
are the conventions the documents state.

How much of the language is made of such strings: of the 32 767 bitstrings
of length at most 14, 19 983 are members (the file's decoder with my
search); 18 896 of them decode to a graph without vertices, and only 1087
have `n ≥ 1`. The lenient language is therefore dominated by ill-formed
strings and by codes of the empty graph. This does not affect the theorems
(the reduction always writes a canonical code with `n ≥ 3`, and the verifier
is exact), and the documents say that no strict language is defined; but a
reader should not take `DirHamCycle` for "the set of codes of Hamiltonian
digraphs".

The numbers are unary. For this problem that is harmless, by an informal
argument that is not formalized: a yes-instance with `n ≥ 1` has at least
`n` listed arcs between its vertices. So an instance written with binary
numbers can be translated in polynomial time: delete the pairs with an
endpoint `≥ n`, answer "no" if fewer than `n` pairs remain, and otherwise
write the numbers, which are now at most the number of pairs, in unary.

## 3. The graph of a formula

### Exact description

From `GValid`, `GArc`, `gnum` and `mem_hcE`. Let `f` have `K` clauses,
numbered `q = 0, …, K − 1` in the order of the list, and let `L` be the
number of rows. The vertices and their numbers, with `D = 3 (K + 1)`:

| Vertex | Exists for | Number |
| --- | --- | --- |
| `ci q`, `cm q`, `co q` (the path of the clause `q`) | `q < K` | `3q`, `3q + 1`, `3q + 2` |
| `h0`, `h1`, `h2` (the hub) | always | `3K`, `3K + 1`, `3K + 2` |
| `tin i` (the entry of the row `i`) | `i < L` | `D (i + 1)` |
| `sep i q` (a separator) | `i < L`, `q ≤ K` | `D (i + 1) + 3q + 1` |
| `va i q`, `vb i q` (the two vertices of the clause `q` in the row `i`) | `i < L`, `q < K` | `D (i + 1) + 3q + 2`, `D (i + 1) + 3q + 3` |
| `tout i` (the exit of the row `i`) | `i < L` | `D (i + 1) + 3K + 2` |

The numbering is a bijection onto the numbers below
`hcN L f = 3 (K + 1) (L + 1)` (`gnum_inj`, `gnum_lt`, `gnum_surj`): block 0
holds the clause paths and the hub, block `i + 1` the row `i`. The arcs
(`mem_hcE`: the pairs of `hcE L f` are exactly the numbers of these):

1. `ci q → cm q → co q` for every clause;
2. `h0 → h1 → h2`, and `h2 → tin 0` if `L > 0`, `h2 → h0` if `L = 0`;
3. in every row, both arcs between neighbours of the sequence
   `sep i 0, va i 0, vb i 0, sep i 1, …, vb i (K − 1), sep i K`;
4. `tin i → sep i 0`, `tin i → sep i K`, `sep i 0 → tout i`,
   `sep i K → tout i`;
5. `tout i → tin (i + 1)` if `i + 1 < L`, and `tout (L − 1) → h0`;
6. if the literal `xᵢ` occurs in the clause `q` and `i < L`:
   `va i q → ci q` and `co q → vb i q`; if `¬xᵢ` occurs: `vb i q → ci q` and
   `co q → va i q`.

"Occurs" is membership in the `q`-th clause of the list (`hcPos`, `hcNeg`),
so a repeated literal gives the two arcs once, a clause with `xᵢ` and `¬xᵢ`
gives all four, an empty clause gives a path `ci q → cm q → co q` with no
arc into `ci q` and none out of `co q`, and a literal whose variable is not
below `L` gives nothing. There is one row for every `i < L` whether or not
the variable occurs.

The list `hcE L f` has `2K + 3 + L (6K + 5) + 2 · occ` entries, where `occ`
is the number of triples (sign, `i`, `q`) with `i < L` such that the literal
occurs in the clause `q` (from the definitions `hcCl`, `hcHub`, `hcRow`,
`hcSlot`). If `K = 0` the vertices `sep i 0` and `sep i K` are the same, and
the arcs `tin i → sep i 0` and `sep i 0 → tout i` are listed twice in every
row; for example
`hcE 1 [] = [(0,1), (1,2), (2,3), (3,4), (3,4), (4,5), (4,5), (5,0)]`.
Repeated arcs are harmless, and they are allowed by `StrictCode` of
`StrictGraphs.lean`; no document mentions them (D8).

By `#eval` on the 60 996 pairs `(L, f)` of section 4, the sorted list of the
different entries of `hcE L f` equals that of my own construction, which
lists the six kinds of arcs above and takes the arcs of kind 6 literal by
literal from the clauses, and `hcN L f` equals my count. On 59 174 of these
pairs I also checked that no entry is a loop or out of range, that the list
has the length given above, and that it has a repeated entry exactly when
`K = 0` and `L ≥ 1`. There was no exception.

### How it differs from the textbook graph

Sipser's Theorem 7.46 shows that the Hamiltonian PATH problem is
NP-complete, by a reduction from 3-SAT. Its graph has, for each variable, a
diamond: a top vertex, a bottom vertex, and a horizontal row with arcs in
both directions between neighbours; the row has a left and a right end
vertex, which belong to the diamond, and between them `3k + 1` vertices for
`k` clauses: two for each clause, with separators between the pairs and at
both ends. The top vertex has arcs to the two end vertices of the row, and
they have arcs to the bottom vertex. The bottom vertex of a diamond is the
top vertex of the next one; the top of the first is `s` and the bottom of
the last is `t`. Each clause is one vertex, entered from one vertex of its
pair in a row and left to the other one, in the direction given by the sign.
(I did not have the book at hand. Lecture notes that reproduce its page 316,
<https://people.cs.umass.edu/~marius/class/cs501/lec24-nup.pdf>, confirm the
two points that matter below: the row has `3k + 1` vertices in addition to
its two end vertices, and the theorem is about a path from `s` to `t`.)

The graph of the file differs in these points:

1. **Cycle instead of path.** The textbook graph has no arc from `t` to `s`;
   its theorem is about paths from `s` to `t`. Here `tout (L − 1)` leads
   through the three hub vertices `h0, h1, h2` to `tin 0`. With `L = 0` the
   hub is a triangle.
2. **Junctions.** The bottom vertex of a row and the top vertex of the next
   one are two vertices, `tout i → tin (i + 1)`.
3. **Clause vertices.** A clause is the path `ci q → cm q → co q`, entered
   at `ci q` and left at `co q`.
4. **Row ends.** The row has `3K + 1` vertices in all. Its first and last
   separator take the place of the textbook's two end vertices: `tin i`
   leads directly to `sep i 0` and `sep i K`, and these lead to `tout i`.
   The textbook row has two vertices more.
5. **Rows and clauses.** There is a row for every index below `L`, also for
   indices that do not occur; clauses of any width are allowed, the empty
   clause included.

The header and `docs/PROGRESS.md` state 2, 3 and 5 and the hub path of 1,
and both say plainly that the textbook graph is not formalized ("The
textbook graph itself is not formalized"). Neither mentions 4, and both
describe 1 as the replacement of "the closing arc" or "one closing arc",
which the textbook graph does not have (D2). The `HamCycle` row of
`docs/GUIDE.md` says that the graph "replaces the junction and clause
vertices of the textbook construction by short paths", which is right as far
as it goes. No document claims that the textbook graph is formalized.

The reason given for the changes, that every vertex number is then a sum of
counters of the counter machine and a constant, is accurate: all blocks have
the same size `3 (K + 1)` (which point 4 and the three hub vertices make
possible), the writer keeps the start of the block in one counter and three
times the number of the clauses read in the other, and every number it
writes is `c + t + g`, `t + g` or `c + g` with a constant `g ≤ 4`
(`numI`, `numT`, `numC`).

## 4. Is `hcE_correct` right?

`hcE_correct` is `hasHam_hcE` (the numbering transports Hamiltonian cycles,
by `mem_hcE` and the bijection), then `gad_iff` on the abstract graph, then
`sat_iff_dir` (a satisfying assignment is a choice of a direction `d i` for
every row `i < L` such that every clause contains some `xᵢ` with `d i = true`
or some `¬xᵢ` with `d i = false`). The mathematical content is `gad_iff`.

### My re-derivation

*From an assignment to a cycle.* For every clause `q` choose a row `ρ(q)`
whose direction agrees with an occurrence in `q`. Take `h1, h2`, then the
rows `0, …, L − 1` in order, then `h0`. The row `i` is `tin i`, then
`sep i 0, va i 0, vb i 0, sep i 1, …, sep i K` if `d i = true` and the same
sequence backwards if `d i = false`, then `tout i`; whenever `ρ(q) = i`, the
three vertices `ci q, cm q, co q` are inserted between `va i q` and `vb i q`
(in this order of traversal if the row runs forwards, between `vb i q` and
`va i q` if it runs backwards). The inserted arcs exist: forwards
`va i q → ci q` and `co q → vb i q` need `xᵢ` in the clause `q`, backwards
`vb i q → ci q` and `co q → va i q` need `¬xᵢ`, and that is how `ρ` was
chosen. Every vertex occurs once, every clause path exactly in the row
`ρ(q)`, and the list closes by `tout (L − 1) → h0 → h1` (or `h2 → h0` if
there is no row). This is `gad_complete`.

*From a cycle to an assignment.* Let `nx` and `pv` be successor and
predecessor on a Hamiltonian cycle. There are at least three vertices
(`h0, h1, h2`), so `nx (nx v) ≠ v`: the cycle never returns along an arc it
has just used. Three observations about forced neighbours:

- `tin i` has the two out-arcs to `sep i 0` and `sep i K`. Put
  `d i = true` if `nx (tin i) = sep i 0`.
- `ci q` has in-arcs only from the vertices `va i q` with `xᵢ` in the
  clause `q` and `vb i q` with `¬xᵢ` in the clause `q`. So every clause path
  is entered from such a vertex (and a clause without literals cannot be
  entered at all).
- A separator `sep i q` has at most three in-arcs (from `va i q`, from
  `vb i (q − 1)`, and from `tin i` if `q` is `0` or `K`) and three out-arcs
  (to `va i q`, to `vb i (q − 1)`, and to `tout i` if `q` is `0` or `K`).

*A row has one direction.* Let `nx (tin i) = sep i 0` and `K > 0`. Claim:
for every `q < K`, `nx (sep i q) = va i q` and
`nx (vb i q) = sep i (q + 1)`.
First, `nx (sep i 0) = va i 0`: otherwise `nx (sep i 0) = tout i`; the
vertex `sep i K` is not entered from `tin i`, so it is entered from
`vb i (K − 1)`, and it can then leave neither to `vb i (K − 1)` (no return)
nor to `tout i` (which already has the predecessor `sep i 0`).
Next, if `nx (sep i q) = va i q`, then `nx (vb i q) = sep i (q + 1)`. The
vertex `va i q` does not return to `sep i q`. If it goes on to `vb i q`,
then `vb i q` does not return; suppose it went to `ci q`. Then
`sep i (q + 1)` is entered neither from `vb i q` nor from `tin i`. If
`q + 1 = K` it has no other in-arc, which is impossible. Otherwise it is
entered from `va i (q + 1)`, and it can leave neither to `va i (q + 1)` (no
return), nor to `vb i q` (which has the predecessor `va i q`), and it has no
arc to `tout i` because it is not the last separator.
If instead `va i q` goes to `ci q`, then `vb i q` cannot go to `va i q`
(whose predecessor is `sep i q`) nor to `ci q` (whose predecessor is
`va i q`).
Finally, if `nx (vb i q) = sep i (q + 1)` and `q + 1 < K`, the separator
`sep i (q + 1)` neither returns nor has an arc to `tout i`, so it goes to
`va i (q + 1)`. Induction on `q` gives the claim. Symmetrically, if
`nx (tin i) = sep i K`, then `nx (sep i (q + 1)) = vb i q` and
`nx (va i q) = sep i q` for every `q < K`.

*Conclusion.* In a row with `d i = true` no `vb i q` leads to `ci q`, and in
a row with `d i = false` no `va i q` does. So the predecessor of `ci q` is a
`va i q` with `xᵢ` in the clause and `d i = true`, or a `vb i q` with `¬xᵢ`
in the clause and `d i = false`: the clause is satisfied by `d`. This is
`gad_sound` (lemmas `gs_r_first`, `gs_r_vb`, `gs_r_sep`, `gs_right` and
their mirror images). Unlike the textbook proof it does not need to show
that a clause path is left into the row from which it was entered; the
direction of the entering row is enough.

Nothing in the argument uses the width of a clause, the absence of repeated
literals, or that a variable occurs at all.

### The hypothesis "all variables below `L`"

It is needed, and only for one direction. Kernel-checked in scratch, built
on the file's theorems, with `restrict L f` the formula `f` without the
literals whose variable is not below `L`:

```lean
def restrict (L : ℕ) (f : Cnf) : Cnf := f.map fun c => c.filter fun l => decide (l.2 < L)
theorem hcE_restrict (L f) : hcE L (restrict L f) = hcE L f      -- the same list
theorem hcE_general (L f) : HasHamCycle (hcN L f) (hcE L f) ↔ Satisfiable (restrict L f)
theorem hcE_sound (L f) : HasHamCycle (hcN L f) (hcE L f) → Satisfiable f
theorem hcE_counterexample :
    Satisfiable [[(true, 0)]] ∧ ¬ HasHamCycle (hcN 0 [[(true, 0)]]) (hcE 0 [[(true, 0)]])
```

(a second counterexample: the clause `x₁` with one row). So without the
hypothesis the graph decides the restricted formula: a cycle still gives a
satisfying assignment, but a formula that can only be satisfied through a
variable without a row gives a no-instance. The reduction uses
`L = |w|`, and every variable of `decodeCnf w` is below `|w|`
(`CnfS.decode_var_lt`), so the hypothesis always holds there. The header
says that the hypothesis is needed.

### Exploration (`#eval`, not proof)

Two searches of my own, both for arbitrary directed graphs given as `n` and
a list of pairs:

- *Path search.* Extend a path from vertex 0 through unvisited vertices and
  close it at the end, with three sound cuts after every step (an unvisited
  out-neighbour of the vertex just left must keep a possible predecessor; an
  unvisited in-neighbour of the new vertex must keep a possible successor;
  vertex 0 must keep a possible predecessor).
- *Arc search.* Choose a successor for every vertex. A choice is forced when
  a vertex has one possible successor or one possible predecessor left;
  forced choices are propagated; an arc that would close a cycle on fewer
  than `n` vertices is never chosen; otherwise branch on a vertex with the
  fewest possible successors.

Both agree with the search over all orderings (`hamB` above) on all 66 067
directed graphs with loops on at most 4 vertices (1 + 2 + 16 + 512 + 65 536;
19 230 of them Hamiltonian) and on 14 700 pseudo-random graphs on 5, 6 and 7
vertices. The path search becomes slow when many rows have no detour, so the
larger sets below use the arc search only. Satisfiability is decided by a
truth table over the variables that occur. The pseudo-random formulas come
from a linear congruential generator with fixed seeds.

Graphs `(hcN L f, hcE L f)` with all variables below `L`:

| Formulas `f` | Rows `L` | Graphs | Hamiltonian | Satisfiable | Ham ≠ Sat | Search |
| --- | --- | --- | --- | --- | --- | --- |
| at most 2 clauses, each a list of at most 3 literals over `x₀, ¬x₀, x₁, ¬x₁` (7311 formulas) | 2, 3 | 14 622 | 7105 each | 7105 | 0 | both |
| the same | 9 | 7311 | 7105 | 7105 | 0 | arc |
| 3 clauses, each a subset of the 4 literals | 2 | 4096 | 3159 | 3159 | 0 | both |
| at most 3 clauses, each a set of at most 2 literals over `x₀, x₁, x₂` | 3 | 11 155 | 9214 | 9214 | 0 | both |
| 4 clauses, each a set of at most 2 literals over `x₀, x₁` | 2 | 14 641 | 6900 | 6900 | 0 | both |
| at most 3 clauses, each a list of at most 2 literals over `x₀, ¬x₀` (400 formulas) | 1 to 6 | 2400 | 155 each | 155 | 0 | both |
| at most 2 clauses, each a list of at most 2 literals over `x₀, ¬x₀, x₃, ¬x₃` (463 formulas) | 4, 6 | 926 | 405 each | 405 | 0 | both |
| the same | 12 | 463 | 405 | 405 | 0 | arc |
| every subset of the 8 clauses with one literal of each of `x₀, x₁, x₂` | 3, 4 | 512 | 255 each | 255 | 0 | arc |
| at most 2 clauses, each a set of at most 2 literals over `x₀, x₁, x₂`, restricted to those with all variables below `L` | 0 to 3 | 664 | 576 | 576 | 0 | both |
| the empty formula, one empty clause, two empty clauses, an empty clause and `x₀` | 0 to 4 | 19 | 5 | 5 | 0 | path |
| 22 hand-built formulas (below) | 0 to 5 | 22 | 14 | 14 | 0 | path |
| 1800 pseudo-random formulas: 2 to 6 variables, 4 to 8 clauses of 1 to 5 literals, up to 135 vertices | 2 to 8 | 1800 | 973 | 973 | 0 | path |
| 1000 pseudo-random formulas: 4 to 8 variables, 6 to 30 clauses of 1 to 4 literals, 195 to 744 vertices | 4 to 12 | 1000 | 712 | 712 | 0 | arc |

In all, 59 631 graphs and no mismatch; where both searches were run (48 504
graphs) they agree.

What was exercised:

- *Empty clauses*: alone, first, last, twice, together with satisfiable
  clauses; every such graph is a no-instance.
- *Repeated literals and both signs in one clause*: the first family has
  clauses such as `x₀ ∨ x₀ ∨ x₀` and `x₀ ∨ ¬x₀ ∨ x₁` as lists.
- *Rows without detours*: one variable with up to 6 rows; variables 0 and 3
  only with 4, 6 and 12 rows; two variables with 3 and 9 rows; four
  variables with 12 rows.
- *`L = 0` and the empty formula*: the empty formula is a yes-instance for
  every `L` (for `L = 0` the graph is the triangle); with `L = 0` every
  non-empty formula that satisfies the hypothesis consists of empty clauses
  and is a no-instance.
- *Hand-built*: `x₀`; `¬x₀`; `x₀ ∧ ¬x₀`; `x₀ ∨ ¬x₀`; `x₀ ∨ x₀ ∨ x₀`; the
  four clauses over two variables (no) and three of them (yes); all eight
  clauses over three variables (108 vertices, no) and seven of them (96
  vertices, yes); `x₂ ∧ ¬x₂` and `x₂ ∧ x₂` with three rows;
  `(x₄ ∨ ¬x₀) ∧ ¬x₄ ∧ x₀` (no) and `(x₄ ∨ ¬x₀) ∧ ¬x₄ ∧ (x₀ ∨ x₂)` (yes)
  with five rows; a clause of six literals; an empty clause before, after
  and between other clauses.
- *Unsatisfiable formulas without an empty clause* occur throughout; among
  the last 1000 pseudo-random formulas 288 are unsatisfiable.

Outside the hypothesis, for the 507 formulas with at most 2 clauses of at
most 2 literals over `x₀, x₁, x₂`:

| `L` | Formulas with a variable `≥ L` | Hamiltonian | Satisfiable | Ham ≠ Sat | Ham ≠ Sat of the restricted formula | Ham and not Sat |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 504 | 1 | 457 | 456 | 0 | 0 |
| 1 | 486 | 83 | 457 | 374 | 0 | 0 |
| 2 | 374 | 307 | 457 | 150 | 0 | 0 |
| 3 | 0 | 457 | 457 | 0 | 0 | 0 |

as `hcE_general` and `hcE_sound` predict.

## 5. The machine `hcRed`

### What is proved

`hcRed_spec` has no hypothesis: for every bitstring `w`, `hcRed w` is, as a
string, `encodeIS (hcE |w| (decodeCnf w)) (hcN |w| (decodeCnf w)) 0`. With
`CnfS.decode_var_lt` (every variable of `decodeCnf w` is below `|w|`),
`hcE_correct` and `encodeIS_mem_dirHamCycle` this gives `hcRed_mem` for every
`w`. It is one fixed map; nothing depends on `w` being a well-formed code.
`hcRed_computable` composes four machines proved earlier (the generic
transducer with the table `hrδ`, one round of `Clique.lean`, the transducer
with the table `hwδ`, the counter machine of `CnfSat.lean`); the file defines
no Turing machine.

Consequences: by `hcRed_spec` every output has
`n = 3 (K + 1) (|w| + 1) ≥ 3` and `k = 0`. Kernel-checked in scratch: every
output is the exact code of an arc list without loops and without pairs out
of range,

```lean
theorem hcRed_strict (w : List Bool) : DHam.hcRed w ∈ StrictCode :=
  ⟨hcE w.length (decodeCnf w), hcN w.length (decodeCnf w), 0, hcRed_spec w, fun e he =>
    ⟨(hcE_lt _ _ e he).1, (hcE_lt _ _ e he).2, hcE_noLoop _ _ e he⟩⟩
```

and `hcRed [true, true, true] = hcRed [true, false, true]`, so the map is
not injective (only the decoded formula and the length matter).

Sizes: the empty string gives the triangle (20 symbols); `false` (one empty
clause) gives 12 vertices and 277 symbols; the clause `x₀` (4 symbols) gives
30 vertices, 51 arcs and 1772 symbols; `(x₀ ∨ ¬x₁) ∧ x₁` (13 symbols) gives
126 vertices, 234 arcs and 30 629 symbols.

### Exploration (`#eval`, not proof)

For every input `w` I computed `hcRed w` and compared it with programs of my
own: a scan that decodes formula codes (`myDecCnf`), a scan that decodes
graph codes (`myDecGraph`), an encoder of graph codes, the construction of
section 3 applied to my decoding of `w` with `|w|` rows, a truth-table
satisfiability test, and the arc search of section 4 on my decoding of the
output. The column "Differences" counts the inputs with at least one of:
`decodeCnf w` is not my decoding; `hcRed w` is not the file's right-hand
side as evaluated; `hcRed w` is not my encoding of my decoding of it (not a
canonical code); `n ≠ 3 (K + 1) (|w| + 1)` or `k ≠ 0`; the set of arcs is not
that of my construction; an arc is a loop or out of range.

| Length | Inputs | Not the exact code of the decoded formula | Satisfiable | Hamiltonian | Differences | Largest `n` | Output symbols |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 to 6 | 127 | 100 | 56 | 56 | 0 | 147 | 625 830 |
| 7 | 128 | 103 | 50 | 50 | 0 | 192 | 1 332 189 |
| 8 | 256 | 205 | 92 | 92 | 0 | 243 | 3 871 123 |
| 9 | 512 | 409 | 172 | 172 | 0 | 300 | 10 874 975 |
| 10 | 1024 | 819 | 320 | 320 | 0 | 363 | 29 693 295 |
| 11 | 2048 | 1639 | 600 | 600 | 0 | 432 | 79 117 567 |
| 12 | 4096 | 3277 | 1122 | 1122 | 0 | 507 | 206 500 581 |
| 13 | 8192 | 6553 | 2094 | not searched | 0 | 588 | 529 556 689 |
| 14 | 16 384 | 13 107 | 3902 | not searched | 0 | 675 | 1 337 276 323 |
| 150 pseudo-random bitstrings of length 15 to 24 | 150 | 124 | 25 | 25 | 0 | 900 | 39 686 159 |
| 120 codes of pseudo-random formulas over 3 variables (1 to 4 clauses of 1 to 3 literals), every second one followed by an unfinished tail | 120 | 60 | 113 | 113 | 0 | 885 | 32 021 149 |
| 80 such codes over 5 variables | 80 | 40 | 77 | 77 | 0 | 930 | 31 435 502 |

So on all 32 767 bitstrings of length at most 14 (about 2.2 × 10⁹ output
symbols) and on the 350 further inputs the output is the canonical code of
exactly the graph that I construct, and on all 8191 bitstrings of length at
most 12 and the 350 further inputs my search on the decoded output agrees
with my satisfiability test (2412 members of `CnfSat` among the 8191). For
lengths up to 10 the path search was run as well, with the same answers.

What the short bitstrings contain (my own statistics for lengths 0 to 14):
24 123 decode to a formula with an empty clause; 236 are unsatisfiable
without an empty clause (52 of them of length at most 12); 2880 have a
repeated literal in a clause and 2730 a clause with both signs of a
variable; 2192 have a clause of at least three literals; the largest
variable index is 10 and the largest number of clauses 14.

*Unfinished tails produce no output.* 26 212 of the 32 767 bitstrings are not
the exact code of their decoded formula: they end right after the leading
`true` of a literal (6554), inside an index (13 106), or with complete
literals after the last end of a clause (6552). In every case the arc set
is that of the decoded formula with `|w|` rows and nothing else: the tail
only adds rows. For `(x₀ ∨ ¬x₁) ∧ x₁` followed by five different tails the
decoded formula is unchanged, `n = 9 (|w| + 1)` and the number of arcs is
`17 |w| + 13`, as for the exact code with more rows, and the graph is
Hamiltonian. On the outputs for lengths up to 10 the number of listed arcs
is exactly `2K + 3 + |w| (6K + 5) + 2 · occ`.

*Repeated arcs.* 2929 of the 32 767 outputs list an arc twice. They are the
2929 inputs of positive length whose decoded formula is empty (checked input
by input for lengths up to 10; for lengths 11 to 14 the two counts agree for
each length). See section 3.

## 6. Is the NP verifier sound and complete?

### What is proved

`inNP_dirHamCycle` supplies the verifier `DHam.hV`, the polynomial `X · X`,
`hV_computable` and `hV_correct`, which has no hypothesis. The central
statement is `hV_iff`: for **every** pair of bitstrings `x`, `c`,

```
hV (x, c) = true  ↔  HamList (arcs of decodeIS x) (numbers below n of decodeIS x) (certList c)
```

with no well-formedness condition on `x` or on `c`. `hV_sound` (every `x`,
every `c`: acceptance implies `x ∈ DirHamCycle`) and `hV_complete` (every
member has an accepted certificate of length at most `|x|²`) follow from
`hV_iff`, `hasHamCycle_iff_list`, `certList_encCert` and the length bound
below. So soundness and completeness are settled by the kernel and do not
rest on a reading of the machine.

The certificate: `certList c` is the list of the lengths of the runs of
`true` that are closed by a `false`, in order; `true`s after the last
`false` are dropped. For example the bits
`true, true, false, false, true, false, true, true` give `[2, 0, 1]`
(kernel-checked). The list must name every vertex exactly once, in the order
of the cycle, and the first vertex is not repeated at the end.
Two consequences, neither a defect: every rotation of a cycle is accepted,
and a certificate stays accepted when `true`s are appended
(`hV (x, c ++ true^j) = hV (x, c)`, kernel-checked in scratch), so accepted
certificates are not unique.

The bound: the honest certificate `encCert l` of a cycle `l` has
`Σ (v + 1) = n (n + 1) / 2 ≤ n²` symbols (`encCert_length_le`: at most `n`
per entry), and `n ≤ |x|` (`ISet.vf_decG_le`). For `n = 0` it is empty.

The machine: a packer (the table `vpδ`, which is the instance reader of
`Clique.lean` followed by one run per certificate entry and a last run), two
rounds of `Clique.lean`, a writer (`vwδ`) that emits one error bit for every
pair `(j, i)` of numbers up to `n`, a scan and a negation. The machine-free
form is `accB`: no error in any copy, where the copy `(j, i)` reports an
error if `i = n` and some entry is `≥ n`, or `i ≠ n` and the number of
entries equal to `i` is not one, or `(i, j)` is a pair of cyclically
adjacent entries and not a listed arc (`errAt`). `accB_iff` shows that this
is `HamList`, and `hV_spec` that the machine computes it (with the decoded
arc list, except possibly when `n = 0`, where the arc list does not
matter). The prose of the documents describes exactly this.

### Attempts to break it (`#eval`, not proof)

My own acceptance predicate works on my own decodings: the entries (read by
my scan of the certificate) must be `n` in number, each of `0, …, n − 1`
must occur exactly once, and every entry must have a listed arc to the next
one, the last to the first.

Named attacks (64 pairs; the verifier gave the expected answer and agreed
with my predicate on every one):

| Attack | Instance | Verifier |
| --- | --- | --- |
| honest `0,1,2` and its rotations `1,2,0`, `2,0,1` | triangle | accepts |
| a repeated vertex `0,1,1`; the first vertex repeated at the end `0,1,2,0`; twice around | triangle | rejects |
| a missing vertex `0,1`; a single entry; the empty certificate | triangle | rejects |
| the reverse `2,1,0` of the cycle; `0,2,1`; `1,0,2` (steps against the arcs) | triangle | rejects |
| `0,1,2` and `1,2,0` (wrong closing step) | path `0→1→2` | rejects |
| an entry equal to `n` or above `n`, appended, in place of a vertex, or first | triangle | rejects |
| `0,1,2,3` and `0,1,2` where the only way back passes through the out-of-range vertex 3 | `(0,1), (1,2), (2,3), (3,0)`, `n = 3` | rejects |
| the empty certificate; `true`s only | the empty string, codes with `n = 0`, a string that ends inside the pair list | accepts |
| the entry `0`; the entries `0,1` | the same | rejects |
| the honest certificate followed by one or five `true`s | triangle | accepts |
| the honest certificate followed by `false`, or by `true, false` | triangle | rejects |
| `0`; then `0,0`, the empty certificate, `1` | one vertex with its loop | accepts; rejects |
| `0` | one vertex without loop; one vertex with the pairs `(0,1), (1,0)` | rejects |
| `0,1` and `1,0`; then `0,1,0,1` | two vertices, both arcs | accepts; rejects |
| `0,1` and `1,0` with one arc; `0,1` with loops only | two vertices | rejects |
| `0,1,2,3`; `0,1`; `0,1,3,2` | two disjoint 2-cycles | rejects |
| three orderings; then `0,1,2` and `0,1,2,2` | complete digraph on 4 vertices | accepts; rejects |
| `0,1,2,3` | Hamiltonian path without a Hamiltonian cycle | rejects |
| honest; then its reverse and `0,2,3,1` | a graph on 4 vertices with exactly one Hamiltonian cycle | accepts; rejects |
| honest | the triangle code with `k = 2`, with `false, true, false` appended, without its last `false`, with repeated and out-of-range pairs, with the pairs in another order | accepts |
| `0,1` | the triangle code cut inside the run for `n` (`n = 2`) | rejects |

Sixteen values of `hV` of these kinds (the reverse, a rotation, the repeated
first vertex, entries `≥ n`, the out-of-range closing, the empty certificate
for `n = 0` and for `n > 0`, trailing bits, one and two vertices) are also
kernel-checked in scratch (`decide +kernel`), next to the five in the file.

Exhaustive comparisons:

| Instances | Certificates | Pairs | Accepted | Accepted for a no-instance | Verifier ≠ mine |
| --- | --- | --- | --- | --- | --- |
| all 127 bitstrings of length ≤ 6 | all 511 of length ≤ 8 | 64 897 | 835 | 0 | 0 |
| triangle, path, loop on one vertex, 2-cycle | all 4095 of length ≤ 11 | 16 380 | 47 | 0 | 0 |
| complete digraph on 4 vertices, two 2-cycles, the graph with one Hamiltonian cycle, the Hamiltonian path without cycle | all 2047 of length ≤ 10 | 8188 | 28 | 0 | 0 |
| triangle | all 341 entry lists over `0, …, 3` of length ≤ 4 | 341 | 3 | – | 0 |
| complete digraph on 4 vertices | all 3906 entry lists over `0, …, 4` of length ≤ 5 | 3906 | 24 | – | 0 |
| the graph with one Hamiltonian cycle | the same lists | 3906 | 4 | – | 0 |
| Hamiltonian path without cycle; two 2-cycles | the same lists | 7812 | 0 | 0 | 0 |

The accepted numbers are the predicted ones: for the triangle 3 rotations,
each with 0 to 5 appended `true`s within 11 symbols (18); for the loop 11;
for the 2-cycle 18; for the complete digraph on 4 vertices all 24 orderings;
for the graph with one Hamiltonian cycle its 4 rotations.

Completeness and the bound, on all 8191 bitstrings of length at most 12:
the file's decoder agrees with mine on every string; 5149 are members (238
of them with `n ≥ 1`, at most two vertices); for every member the
certificate that lists the cycle found by my search is accepted and has at
most `|x|²` symbols; for every non-member with at most four vertices the
list `0, …, n − 1` is rejected.

End to end, for the inputs `[]`, `true`, `true, true` and
`true, true, false` of the reduction (outputs with 3, 6, 9 and 12 vertices):
the verifier accepts the certificate that lists the cycle found by my search
in the output of `hcRed`, and rejects the reversed list and the list with
its first two entries exchanged. On the output for the clause `x₀` (30
vertices) the evaluation of `hV` stopped at the recursion limit of Lean's
interpreter, because the intermediate word after two rounds is long; this is
a limit of my test, not a property of the file.

## 7. Circularity; hole search

No circularity. `npHard_dirHamCycle` is
`npHard_of_reducible npHard_cnfSat cnfSat_reducible_dirHamCycle`, and
`cnfSat_reducible_dirHamCycle` is the triple `hcRed`, `hcRed_computable`,
`hcRed_mem`; no membership statement of this file is used.
`inNP_dirHamCycle` uses only the verifier. `dirHamCycle_npComplete` is the
pair, and `pEqNP_iff_inP_dirHamCycle` is `pEqNP_iff_npComplete_inP` applied
to it. The file imports `Clique`, `Complement` (and through them the earlier
files of the chain), `Mathlib.Data.List.Cycle` and `Mathlib.Tactic`, and is
imported only by the root module; nothing proved earlier can depend on it.

Text search of the file for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `implemented_by`, `extern`, `opaque`, `set_option`, `macro`,
`notation`, `syntax`, `elab`, `partial`, `decreasing_by`, `termination_by`,
`private`, `local`, `scoped`, `#eval`, `import all`, `attribute`,
`irreducible`, `noncomputable`, `csimp`, `reduceBool`, `universe`, `mutual`:
no occurrence in code (`axiom` occurs only in the 261 `#print axioms`
lines). The only attribute is `@[expose] public section`; there is no
`variable` command and no `class`.

Declarations other than theorems: 87 definitions; the inductive types `HV`
(abstract vertices), `GArc` (abstract arcs), `HG`, `HRQ`, `WP`, `VT` (tags
and states of the tables); the structure `VS` (state of the verifier's
writer); seven instances, namely `Fintype` for `HG`, `HRQ`, `WP`, `VT`, `VS`
and `TagCode` (the class of `Clique.lean`: a numbering of tags with its
inverse) for `HG` and `VT`; `deriving DecidableEq` six times. None of the
instances concerns a type that occurs in the statement of a headline theorem
or of `hV_iff`, `hcRed_spec`, `hcE_correct`.

`decide +kernel` is used seven times, each on a closed Boolean or list
equality about a concrete small instance: the five values of the verifier on
the triangle and the path, `hcRed_nil` and `hcE_example`. None of them is
used in a proof. The corresponding axiom lines list only the three standard
axioms or fewer, so no evaluation by compiled code is involved.

No Turing machine is defined in the file. `hV_computable` and
`hcRed_computable` are compositions of machines proved earlier, run on the
four new transition tables `hrδ`, `hwδ`, `vpδ`, `vwδ` (with the
end-of-input tables `hrFin`, `hwFin`, `vpFin`).

## 8. Recompilation and axiom lines

```
cd formalization && ./lakew env lean PvsNpCertificates/HamCycle.lean
```

Exit code 0, no warnings, 261 output lines, byte-identical to
[`replay-HamCycle.txt`](../../formalization/evidence/replay-HamCycle.txt)
(at head `3b5cb06`). The file has 261 theorems and 261 `#print axioms`
lines: the five headline theorems first, then the 256 theorems of the
namespace `DHam` in the order of the source; none is missing, none is
duplicated, and no name contains a prime. Every line lists a subset of
`propext`, `Classical.choice`, `Quot.sound` (99 lines all three, 57 lines
`propext` and `Quot.sound`, 68 lines `propext` only, 37 none).

## 9. Defects and document sentences

No defect in a Lean statement. All defects are in the documents, and all are
of low severity: omissions, one passage that is loosely worded, and passages
elsewhere that the new file makes out of date. Exact replacement texts are
in the list handed to the coordinator; the substance is given here.

**D1 (low, GUIDE; misplaced row, incomplete lists).** The `HamCycle` row
stands in the table of the subsection "coNP and the polynomial hierarchy"
(group 5), between `HardnessUnderPEqNP` and `CoNP`, where a reader looking
for NP-complete problems will not find it; the text before that table does
not mention it. Group 3 ("The chain of NP-complete problems") does not
mention the problem at all: not in item 3 of "What has been proved, in
brief", not in the diagram of the chain, not in the sentence that says from
which problem each one is reached, and not in the table "What is proved for
which format" of group 4. Replacements: move the row to the end of the table
of group 3; add "Directed Hamiltonian Cycle" to the list of item 3; add the
line `├─ Directed Hamiltonian Cycle` under CNF-SAT in the diagram; change
"Dominating Set and Hitting Set from CNF-SAT" to "Dominating Set, Hitting Set
and Directed Hamiltonian Cycle from CNF-SAT"; add the table row
"Directed Hamiltonian Cycle | proved | not proved | unary". (The row landed
where it is because the installation step inserts every new row before the
`CoNP` row.)

**D2 (low, PROGRESS and Lean header; incomplete, loosely worded).** "The
graph differs from the textbook one: where the textbook has one junction
vertex between two rows, one closing arc and one vertex per clause, this
graph has …". Two points. (i) The textbook theorem is about Hamiltonian
paths, and its graph has no closing arc; the arc from the last vertex to the
first is the standard step from the path problem to the cycle problem, and
it is this arc that the hub path replaces. (ii) One difference is missing:
the textbook row has an end vertex on either side, outside its first and
last separator, and here these two vertices do not exist (section 3,
point 4). Replacement for PROGRESS:

> The graph differs from the textbook one. The textbook theorem is about
> Hamiltonian paths from a first to a last vertex, and its graph becomes an
> instance of the cycle problem by one closing arc from the last vertex to
> the first. Where that graph has one junction vertex between two rows, the
> closing arc and one vertex per clause, this graph has an exit followed by
> an entry, the path through the three hub vertices, and a path of three
> vertices per clause. The textbook row also has two further end vertices
> outside its first and last separator; here the entry leads directly to
> these two separators, and they lead to the exit.

and the corresponding addition to the paragraph "Differences from the
textbook construction" of the header. In the moved GUIDE row I suggest "the
reduction's graph closes the textbook construction into a cycle and replaces
its junction and clause vertices by short paths".

**D3 (low, README; incomplete).** The table row lists the module `HamCycle`,
but its text does not name the result. Replacements: "Dominating Set,
Hitting Set, Set Cover and Directed Hamiltonian Cycle are NP-complete, in
total unary encodings"; "the five undirected graph problems also for a
strict format" (with a sixth graph problem in the list, "the five graph
problems" is no longer clear); and in the last column, after "binary
encodings of circuits and of the graph and set problems", "the undirected
Hamiltonian cycle problem, Hamiltonian path and the travelling salesman
problem".

**D4 (low, RESEARCH_DIRECTION; out of date).** The open obligations name
"Hamiltonian cycle" as an example of a Karp reduction still to be
formalized. Replacement: add "Directed Hamiltonian Cycle" to the formalized
list and write "for example the undirected Hamiltonian cycle problem,
Hamiltonian path, the travelling salesman problem or 3-dimensional
matching".

**D5 (low, GUIDE; out of date with this report).** "Each of the 49 files
except the most recent, `HamCycle`, is in the scope of at least one report."
Replacement: "Each of the 49 files is in the scope of at least one report."

**D6 (low, PROGRESS list "What has not been done?" and GUIDE; incomplete).**
"Strict formats are formalized only for the five graph problems, for Subset
Sum and for Partition": true, but there are now six graph problems.
Replacement: "… only for the five undirected graph problems, for Subset Sum
and for Partition (not for Directed Hamiltonian Cycle) …". In GUIDE, group
4: "… strict versions of the five undirected graph problems, of Subset Sum
and of Partition; for Directed Hamiltonian Cycle no strict version is
defined", and "For the five graph problems no such general map is
formalized"; in "What is not established": "Strict formats for circuit
satisfiability, for the satisfiability languages, for Hitting Set, for Set
Cover and for Directed Hamiltonian Cycle", and a new item "The undirected
Hamiltonian cycle problem, Hamiltonian path and the travelling salesman
problem. Only the directed cycle problem is proved."

**D7 (low, PROGRESS; imprecise).** "repeats them with one round of
`Clique.lean` once for every index". The round makes `|w| + 1` copies: one
for the clause paths and one for every index below `|w|`. Replacement:
"repeats them with one round of `Clique.lean`, once for the clause paths and
once for every index below `|w|`".

**D8 (low, PROGRESS and Lean header; omission).** The output is called "a
canonical code of a loop-free graph with all arcs in range". That is right,
but the arc list can contain an arc twice (section 3), which a reader
planning a strict format should know. Addition after "(`DHam.hcE_noLoop`,
`DHam.hcE_lt`).":

> Arcs can be listed twice: if `f` has no clause, the first and the last
> separator of a row are the same vertex, and the list contains two arcs of
> every row twice.

**D9 (status line).** PROGRESS: "not yet independently audited" can be
replaced by "independently audited" with a link to this report.

Cosmetic, no change proposed: `hasHamCycle_iff_perm` assumes `2 ≤ n` without
need; the header says that every vertex number is "a sum of the two counters
of the counter machine and a constant", while some numbers use one counter
only; the file has "about 4300 lines" in PROGRESS and 4343 in fact.

A remark for the coordinator, outside the documents: the installation step
puts the guide row of every new module before the `CoNP` row and adds the
module name, but not the result, to the README row. D1 and D3 will recur
with the next NP-completeness file unless the row and the README sentence
are placed by hand.

**Checked and found adequate.**

- Every theorem and definition named in the PROGRESS section, the GUIDE row,
  the entry of `docs/LEAN_VERIFICATION.md` and the header exists with the
  stated meaning, and every theorem among them has an axiom line with the
  three standard axioms or fewer.
- "some cyclic arrangement, a Mathlib `Cycle ℕ`, contains every number below
  `n` exactly once and nothing else, and every entry has a listed arc to the
  next one, the last to the first": exact (section 2).
- The conventions: the graph without vertices; "every string whose decoded
  `n` is `0` is a member, in particular the empty string and every string
  that ends inside the list of pairs"; one vertex needs the loop; two
  vertices need both arcs; loops irrelevant for `n ≥ 2`; pairs with an
  endpoint `≥ n` permitted and unusable; repeated pairs and the order of the
  list irrelevant; the orientation matters; a string that ends inside the
  run for `n`: all exact, each confirmed by a kernel-checked example of my
  own.
- "Chosen for the convenience of the proof: the reuse of the Independent Set
  code with an ignored third component, membership of the graph without
  vertices, and the certificate format": candid and complete for the
  language and the verifier.
- "`DHam.hV_iff` … This holds for every `x` and `c`, so the verifier is
  sound for every certificate (`DHam.hV_sound`), and every member has an
  accepted certificate of length at most `|x|^2`": exact. The description
  of the certificate ("units after the last `false` are dropped, and the
  first vertex is not repeated at the end") and of the three error
  conditions of a copy: exact.
- "for every index `i < L` a row, a path of `3 K + 1` vertices with arcs in
  both directions between neighbours, entered from an entry vertex at either
  end and left to an exit vertex at either end; … for every clause a path of
  three vertices": exact; the vertex count `3 (K + 1) (L + 1)`: exact.
- "`DHam.hcE_correct`: if all variables of `f` are below `L` … for every
  clause width, with repeated literals and with clauses that contain a
  variable in both signs. An empty clause gives a path that cannot be
  entered, hence a no-instance; a row whose variable does not occur has no
  detour and can be run through in either direction": exact (section 4).
  The header's "the hypothesis `hv` … is needed": exact.
- "`DHam.hcRed_spec` holds for every bitstring `w` … There is one row for
  every index below `|w|` … one clause path for every clause of `f`. There
  are no empty clause slots and there is no junk: literals after the last
  end of a clause and an index cut short by the end of the input … produce
  no output. The empty string is mapped to the code of the directed
  triangle": exact (section 5).
- "No new Turing machine was written: the file defines four transition
  tables …": exact.
- "Not proved: the undirected Hamiltonian cycle problem, Hamiltonian path
  (directed or undirected) and the travelling salesman problem; a strict
  format …; the variant with binary vertex numbers. No comparison with
  Mathlib's Hamiltonian cycles of undirected simple graphs is made":
  accurate and candid. "The textbook graph itself is not formalized":
  stated.
- GUIDE row: "Directed graphs only, given as arc lists in the unary code and
  with the total decoder of Independent Set, with `k` ignored; the graph
  without vertices is a member": exact.
- `docs/LEAN_VERIFICATION.md`: the eight names exist, and the seven
  theorems among them report only the three axioms. The synthesis reports
  in `research/reports/` do not mention Hamiltonian cycles; nothing there is
  made out of date.
- The theorem totals in `docs/GUIDE.md` (1,956 theorems in 49 files) agree
  with the evidence files; I propose no change to them.

## Non-standard conventions and my judgement

- **The graph without vertices is a yes-instance**, and with the total
  decoder this makes most short members ill-formed strings or codes of the
  empty graph (section 2). A convention, stated in every document. It does
  not weaken the theorems: the reduction never writes such a string, and
  hardness for a language with these extra members removed would follow by
  the same map if a strict language were defined. None is.
- **One vertex needs the loop, two vertices need both arcs.** Not
  conventions but the directed cycles of length one and two. Stated.
- **Arc lists with loops, repeated arcs and arcs out of range**, all without
  effect (loops only for `n ≥ 2`). Stated.
- **The code of `IndependentSet.lean` with `k` ignored, unary numbers, total
  decoder.** Chosen to reuse the reader of `Clique.lean`; stated. Unary
  numbers are harmless here (section 2, informal).
- **The certificate**: unary entries closed by `false`, the first vertex not
  repeated, trailing `true`s ignored, any rotation accepted. Stated, except
  that the non-uniqueness is left implicit.
- **The graph of the reduction is not the textbook graph**, and it has a row
  for every index below the length of the input, so `n` can grow with the
  square of `|w|` and the code with its fourth power. Stated, with the
  omission D2.
- **"SAT" is the repository's `CnfSat`**: unary variable indices, a total
  decoder, clauses of any width.

None of these weakens the theorems as stated. They limit what the theorems
say about other encodings and about the undirected and path problems, and
the documents say that none of those is proved.

## Unresolved steps and next obligations

1. The undirected Hamiltonian cycle problem (the textbook reduction splits
   every vertex into three), Hamiltonian path, and the travelling salesman
   problem. Not formalized.
2. A strict format for directed graph codes. The outputs of `hcRed` are
   already members of `StrictCode` (scratch lemma `hcRed_strict`, three
   lines from `hcRed_spec`, `hcE_lt`, `hcE_noLoop`), so the hardness half
   would be immediate; the lemma could be added to the file.
3. The scratch theorem `hcE_general` (no hypothesis on `L`) is a stronger
   and more informative form of `hcE_correct` and could replace the remark
   "the hypothesis is needed".
4. Binary vertex numbers. Not formalized.

## Scope and outcome of this review

Performed: exact statements; reading of Mathlib's `Cycle`, `Cycle.Nodup`,
`Cycle.Chain`; a kernel-checked scratch decider with 69 kernel-checked
instances, strings and decoder values; an exact description of the graph of
a formula and a comparison with the textbook graph; independent
re-derivation of both directions of `gad_iff`; scratch proofs of the
unconditional form of `hcE_correct`, of two counterexamples without the
hypothesis, of `hcRed w ∈ StrictCode`, of the trailing-bits property of the
verifier and of the permutation form for `n ≤ 1`, with 30 further
kernel-checked values; `#eval` comparison of the graph with my own
construction and of two searches of my own with my satisfiability test on
60 996 graphs, of the reduction with my own decoders, encoder and
construction on 33 117 inputs, and of the verifier with my own predicate on
105 494 pairs; hole search; recompilation and comparison with the evidence;
every sentence of the four documents and of the header about this file
compared with the statements.

Not covered by my tests: formulas outside the listed families (exhaustive
families have at most 4 clauses and 3 variables; pseudo-random ones at most
30 clauses and 8 variables); bitstrings longer than 14 symbols other than
350 pseudo-random inputs; Hamiltonicity of the outputs for lengths 13 and
14 (the string comparison covers them, the search does not); the searches
were validated against the search over all orderings only on graphs with at
most 7 vertices, and on larger graphs only against each other and against
satisfiability; certificates longer than 11 symbols were tried only as
entry lists for five instances and as named attacks, not exhaustively; the
verifier was run only on instances with at most 12 vertices, and beyond 5
vertices only on four outputs of the reduction. Not performed:
line-by-line reading of tactic proofs (kernel-checked); a re-audit of the
imported machines, of the graph code and of `CnfSat`, which earlier reports
cover; `lakew build` and the replay script (not permitted in this review).

Verdict: **accepted. No high or medium defect.** The language is the
directed Hamiltonian cycle problem on arc lists in the unary graph code of
`IndependentSet.lean`, with the graph without vertices as a member; the
reduction from CNF-SAT builds a variant of Sipser's graph, which the
documents describe correctly up to one omitted difference, and is computed
exactly as specified on every bitstring; the verifier's acceptance is
characterised exactly by a kernel-checked statement without side
conditions. Recommended document changes: D1 to D9 (Lean header: D2, D8).
