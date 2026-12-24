module

public import PvsNpCertificates.Universal
public import PvsNpCertificates.Closure
public import PvsNpCertificates.PPoly
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
Bridge between this repository's statement of P versus NP and the statement
in the public project `formal-conjectures` (Google DeepMind; "Left to Solve").

## Provenance and licence

Part 1 of this file (namespace `PvsNpCertificates.FC`) is a COPY of
definitions and lemmas from `google-deepmind/formal-conjectures`, which is
Copyright 2026 The Formal Conjectures Authors and licensed under the Apache
License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). The copies
were taken from the repository snapshot whose root git tree is
`5f2098d5aa4410777edbbc2d49b5b8671eec7835` (upstream toolchain Lean v4.36.0):

* `FormalConjecturesForMathlib/Computability/BitstringEncoding.lean`
  (git blob `ce319e3cc6babff2f6c1d035064281940967d554`);
* `FormalConjecturesForMathlib/Computability/Complexity.lean`
  (git blob `9371e7702155d651bbd32ccff3e3bddf4146dcc6`).

The statements being bridged are upstream's `ComplexityTheory.P_ne_NP`
(`FormalConjectures/Millennium/PvsNP.lean`, blob
`28d9741559bb3c698b14af105466489c2f7f516b`) and the statements in
`FormalConjectures/Wikipedia/ComplexityClasses.lean` (blob
`70aeafcc031fe9abdcbe9379cb4bab90ddb77495`). Those two files are not copied.

The copies are elaborated here with this repository's pinned Lean v4.35.0 and
Mathlib, not with upstream's. That the copies mean the same as upstream's
declarations under upstream's toolchain is a matter of reading the two texts
side by side; it is not machine-checked.

## Deviations of the copies from upstream

The copied declarations are textually identical to upstream, including their
docstrings and proofs, except for the following.

1. Namespaces. Upstream declares the class `BitstringEncoding` and the
   namespace `BitstringEncoding` at the root, and the complexity definitions
   in the namespace `ComplexityTheory`. Here all of them sit directly in
   `PvsNpCertificates.FC`: upstream `BitstringEncoding.bitEncode` is
   `FC.BitstringEncoding.bitEncode`, upstream `ComplexityTheory.P` is `FC.P`,
   and so on. Upstream's `section BitstringEncodings` wrapper is dropped.
2. Omissions. Not copied from `BitstringEncoding.lean`: `ofLeftInverse`, the
   instances for `ℕ`, sigma types, `Multiset`, `Sym2`, `Finset`, `ℕ+`,
   `Fin n`, `ℤ`, `ℚ` and `SimpleGraph`, and `encodingOrder`, `ofSubtype`,
   `bitEncode_simpleGraph`. Not copied from `Complexity.lean`: `BPP`. Copied:
   the class, `bitEncode`, `bitDecode`, `bitDecode_bitEncode`,
   `bitEncode_injective`, the instance for `Bool`, `delimit`, `undelimit`,
   the `undelimitBlocks` material, the instances for `α × β` and `List α`,
   the two length lemmas, `DecisionProblem`, `DecisionComplexityClass`,
   `IsPolyTimeWithEncoding`, `IsPolyTime`, `isPolyTime_id`, `P`, `NP`, `coNP`.
3. File headers. The upstream imports, module docstrings and the file-level
   `open` lines are replaced by this file's header; the upstream licence
   notice is reproduced in the comment that opens Part 1.

No declaration body had to be changed for the older Mathlib: the two-argument
`Computability.Encoding α Γ` and `Turing.TM2ComputableInPolyTime` taking plain
encoding functions have the same shape in both pins.

## What is proved

Both sides use the same machine model, Mathlib's
`Turing.TM2ComputableInPolyTime`; they differ only in how inputs are written
on the input stack. Upstream encodes a bitstring `x` with three bits per bit
(`true, b, false`), and a pair `(x, w)` as the doubled code of `x` (six bits
per bit), one `false`, and the code of `w`. This repository writes `x` as
itself (`encodeBits`) and a pair as tagged symbols (`encodePair`). The output
encodings of a Boolean agree definitionally (`FCBridge.fcBool_eq`).

Part 2 (namespace `FCBridge`) gives four finite-state transducers
(`Universal.trRun`), proves that they translate the encodings into each other
(`bitsEnc_run`, `bitsDec_run`, `pairEnc_run`, `pairDec_run`), and composes
them with arbitrary machines (`Universal.transducerComputable`,
`compComputableInPolyTime`):

* `FCBridge.isPolyTime_decider_iff`, `FCBridge.isPolyTime_verifier_iff`,
  `FCBridge.isPolyTime_map_iff`: upstream `IsPolyTime` for deciders,
  verifiers and maps on bitstrings is polynomial time in this repository's
  encodings.

Part 3:

* `fc_P_iff`, `fc_NP_iff`, `fc_coNP_iff`: a decision problem `L` is in
  upstream P, NP, coNP exactly when the language `{x | L x = true}` is in
  `InP`, `InNP`, `InCoNP`; `inP_iff_fc`, `inNP_iff_fc` are the converse forms
  for languages.
* `fc_P_ne_NP_iff : FC.P ≠ FC.NP ↔ PNeNP` and `fc_P_eq_NP_iff`.
* `fc_P_subset_NP`, `fc_coP_eq_P`, `fc_P_subset_coNP`: for the copies, the
  three statements that upstream's `ComplexityClasses.lean` lists as textbook
  facts `P_subset_NP`, `coP_eq_P`, `P_subset_coNP`.
* `fc_P_ne_NP_of_NP_ne_coNP`, `fc_P_ne_NP_iff_not_inP_U`,
  `fc_exists_npComplete`, `fc_P_eq_NP_of_complete_mem_P`,
  `fc_P_ne_NP_of_not_inPPoly`: transfers of results of this repository.

Nothing here proves or refutes `FC.P ≠ FC.NP` or `PNeNP`. The file shows only
that the two formal statements are equivalent, so that every result of this
repository about `PNeNP` applies to the copied upstream statement. Upstream's
`BPP` is not treated.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-! ## Part 1. Local copies of the upstream definitions

Everything in the namespace `FC` up to the line "end of the copied material"
is copied from upstream; see the module docstring for the list of deviations.
The upstream copyright notice for this part:

Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License. -/

namespace FC

/-! ### From `FormalConjecturesForMathlib/Computability/BitstringEncoding.lean` -/

/-- A canonical encoding of a type as bitstrings (`List Bool`).

This is a class version of Mathlib's `Computability.Encoding`, specialized to the
alphabet `Bool`. -/
class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- The encoding function of the canonical `BitstringEncoding` of `α`. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- The decoding function of the canonical `BitstringEncoding` of `α`. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- Decoding is a left inverse of encoding. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective

/- ## Ground instances -/

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/- ## Self-delimiting blocks

To concatenate encodings of multipartite data structures,
we need each piece to announce its own end.
`delimit` writes each payload bit `b` as `true :: b :: ·` and terminates with `false`;
`undelimit` parses one such block off the front of the input. -/

/-- Make a bitstring self-delimiting: each payload bit `b` becomes the two bits
`[true, b]`, and the block is terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Parse one self-delimiting block from the front of the input, returning the payload
and the remaining input. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

/-- Parse a sequence of self-delimiting blocks, using `fuel` to bound the number of blocks.

This is the auxiliary, fuel-carrying implementation of `undelimitBlocks`; since every block
is nonempty, `input.length` is always enough fuel. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    -- `p.1` is the parsed block and `p.2` the remaining input; using projections rather than a
    -- pattern-matching lambda keeps the body free of matchers.
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- Parse a sequence of self-delimiting blocks off the front of the input.

Since every block is nonempty, `input.length` bounds the number of blocks, so it always
suffices as fuel for `undelimitBlocksAux`. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/- ## Derived instances -/

/-- A pair is encoded as a self-delimiting block for the first component followed by the
encoding of the second. -/
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

/-- A list is encoded as the concatenation of self-delimiting blocks for its elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

/-- Encoding a bitstring uses one self-delimiting three-bit block per bit. -/
@[simp] theorem length_bitEncode_bitstring (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    exact congrArg (fun n : ℕ => n + 3) ih

/-- The exact size of the verifier input formed by an instance and its certificate. -/
theorem length_bitEncode_prod_bitstring (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  change (delimit (bitEncode x) ++ bitEncode w).length = _
  rw [List.length_append, length_delimit, length_bitEncode_bitstring, length_bitEncode_bitstring]
  omega

end BitstringEncoding

/-! ### From `FormalConjecturesForMathlib/Computability/Complexity.lean` -/

/--
The type of decision problems.

We define these as functions from lists of booleans to booleans,
implicitly assuming the usual encodings.
-/
abbrev DecisionProblem := List Bool → Bool

/--
The type of complexity classes. We define these as sets of decision problems.
-/
abbrev DecisionComplexityClass := Set DecisionProblem

/--
`IsPolyTimeWithEncoding ea eb f` asserts that `f` is computable in polynomial time
when its input and output are encoded via the given `Encoding`s `ea` and `eb`.
-/
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩

/- ## Class definitions -/

/--
The class P is the set of decision problems
decidable in polynomial time by a deterministic Turing machine.
-/
def P : DecisionComplexityClass :=
  { L | IsPolyTime L }

/--
The class NP is the set of decision problems $L$
such that there exists a polynomial $p$ over ℕ
and a poly-time Turing machine computing a relation $R$
where for all $x$, $L(x)$ iff there exists a $w$ of length at most $p (|x|)$
such that $R(x,w)$ accepts.

See Definition 2.1 in Arora-Barak (2009).
-/
def NP : DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTime R ∧
      ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) }

/--
The class coNP is the set of decision problems
whose complements are in NP.
-/
def coNP : DecisionComplexityClass :=
  { L | Lᶜ ∈ NP }

/-! End of the copied material. -/

end FC

/-! ## Part 2. Translating between the encodings -/

namespace FCBridge

open Universal (trRun transducerComputable)
open FC.BitstringEncoding (bitEncode delimit)

/-! ### Generic lemmas on changing encodings -/

/-- A machine that outputs the string `eb (f a)` computes `f` with output
encoding `eb`. -/
theorem reencode {α β A B : Type} {ea : α → List A} {eb : β → List B} {f : α → β}
    {g : α → List B} (h : Nonempty (TM2ComputableInPolyTime ea (id : List B → List B) g))
    (hg : ∀ a, g a = eb (f a)) : Nonempty (TM2ComputableInPolyTime ea eb f) := by
  obtain ⟨h⟩ := h
  obtain rfl : g = fun a => eb (f a) := funext hg
  exact ⟨{ tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
           time := h.time, outputsFun := h.outputsFun }⟩

/-- A finite-state transducer mapping every `e₁`-code to the `e₂`-code of the
same object translates the encoding `e₁` into `e₂` in polynomial time. -/
theorem translate {α A B S : Type} [Fintype A] [Fintype S] (e₁ : α → List A) (e₂ : α → List B)
    (δ : S → A → S × List B) (fin : S → List B) (s₀ : S)
    (h : ∀ a, trRun δ fin s₀ (e₁ a) = e₂ a) :
    Nonempty (TM2ComputableInPolyTime e₁ e₂ (id : α → α)) :=
  reencode ⟨transducerComputable e₁ δ fin s₀⟩ h

/-- Change the input encoding along a translator. -/
theorem changeInput {α β A A' B : Type} {e₁ : α → List A} {e₂ : α → List A'} {eb : β → List B}
    {f : α → β} (ht : Nonempty (TM2ComputableInPolyTime e₁ e₂ (id : α → α)))
    (hf : Nonempty (TM2ComputableInPolyTime e₂ eb f)) :
    Nonempty (TM2ComputableInPolyTime e₁ eb f) := by
  obtain ⟨t⟩ := ht
  obtain ⟨c⟩ := hf
  have r := compComputableInPolyTime t c
  exact ⟨r⟩

/-- Change the output encoding along a translator. -/
theorem changeOutput {α β A B B' : Type} {ea : α → List A} {e₁ : β → List B} {e₂ : β → List B'}
    {f : α → β} (hf : Nonempty (TM2ComputableInPolyTime ea e₁ f))
    (ht : Nonempty (TM2ComputableInPolyTime e₁ e₂ (id : β → β))) :
    Nonempty (TM2ComputableInPolyTime ea e₂ f) := by
  obtain ⟨t⟩ := ht
  obtain ⟨c⟩ := hf
  have r := compComputableInPolyTime c t
  exact ⟨r⟩

/-! ### The upstream encodings, unfolded -/

/-- The upstream encoding of a bitstring. -/
abbrev fcBits : List Bool → List Bool := bitEncode

/-- The upstream encoding of a pair of bitstrings. -/
abbrev fcPair : List Bool × List Bool → List Bool := bitEncode

/-- The upstream encoding of a Boolean. -/
abbrev fcBool : Bool → List Bool := bitEncode

theorem fcBool_eq : fcBool = encodeBool := rfl

theorem fcBits_nil : fcBits [] = [] := rfl

theorem fcBits_cons (b : Bool) (x : List Bool) :
    fcBits (b :: x) = true :: b :: false :: fcBits x := rfl

theorem fcPair_nil (w : List Bool) : fcPair ([], w) = false :: fcBits w := rfl

theorem fcPair_cons (b : Bool) (x w : List Bool) :
    fcPair (b :: x, w) = true :: true :: true :: b :: true :: false :: fcPair (x, w) := rfl

theorem encodePair_nil (w : List Bool) : encodePair ([], w) = w.map Sum.inr := rfl

theorem encodePair_cons (b : Bool) (x w : List Bool) :
    encodePair (b :: x, w) = Sum.inl b :: encodePair (x, w) := rfl

/-! ### Bitstrings: identity encoding ⟷ upstream encoding -/

/-- Encoder: each bit `b` becomes the block `true, b, false`. -/
def bitsEncδ : Unit → Bool → Unit × List Bool := fun _ b => ((), [true, b, false])

theorem bitsEnc_run (x : List Bool) :
    trRun bitsEncδ (fun _ => []) () (encodeBits x) = fcBits x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [fcBits_cons, ← ih]
    rfl

/-- States of the decoder of three-bit blocks. -/
inductive D3
  | s0 | s1 | s2
  deriving DecidableEq

instance : Fintype D3 := ⟨{.s0, .s1, .s2}, fun k => by cases k <;> simp⟩

/-- Decoder: of each block of three bits, output the middle one. -/
def bitsDecδ : D3 → Bool → D3 × List Bool
  | .s0, _ => (.s1, [])
  | .s1, b => (.s2, [b])
  | .s2, _ => (.s0, [])

theorem bitsDec_run (x : List Bool) :
    trRun bitsDecδ (fun _ => []) D3.s0 (fcBits x) = encodeBits x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [fcBits_cons]
    change b :: trRun bitsDecδ (fun _ => []) D3.s0 (fcBits x) = _
    rw [ih]
    rfl

theorem bits_to_fc : Nonempty (TM2ComputableInPolyTime encodeBits fcBits (id : List Bool → _)) :=
  translate encodeBits fcBits bitsEncδ (fun _ => []) () bitsEnc_run

theorem fc_to_bits : Nonempty (TM2ComputableInPolyTime fcBits encodeBits (id : List Bool → _)) :=
  translate fcBits encodeBits bitsDecδ (fun _ => []) D3.s0 bitsDec_run

/-! ### Pairs: tagged encoding ⟷ upstream encoding -/

/-- Encoder for pairs. The state records whether the delimiter that ends the
first component has been written. -/
def pairEncδ : Bool → Bool ⊕ Bool → Bool × List Bool
  | false, .inl b => (false, [true, true, true, b, true, false])
  | false, .inr b => (true, [false, true, b, false])
  | true, .inr b => (true, [true, b, false])
  | true, .inl _ => (true, [])

/-- At the end of the input the delimiter is written if it is still due. -/
def pairEncFin : Bool → List Bool
  | false => [false]
  | true => []

theorem pairEnc_run_snd (w : List Bool) :
    trRun pairEncδ pairEncFin true (w.map Sum.inr) = fcBits w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [fcBits_cons, ← ih]
    rfl

theorem pairEnc_run (xw : List Bool × List Bool) :
    trRun pairEncδ pairEncFin false (encodePair xw) = fcPair xw := by
  obtain ⟨x, w⟩ := xw
  induction x with
  | nil =>
    rw [fcPair_nil, encodePair_nil]
    cases w with
    | nil => rfl
    | cons b w =>
      rw [fcBits_cons, ← pairEnc_run_snd w]
      rfl
  | cons b x ih =>
    rw [fcPair_cons, ← ih]
    rfl

/-- States of the decoder for pairs: six positions inside a doubled block of
the first component, three positions inside a block of the second. -/
inductive D9
  | a0 | a1 | a2 | a3 | a4 | a5 | b0 | b1 | b2
  deriving DecidableEq

instance : Fintype D9 :=
  ⟨{.a0, .a1, .a2, .a3, .a4, .a5, .b0, .b1, .b2}, fun k => by cases k <;> simp⟩

/-- Decoder for pairs. -/
def pairDecδ : D9 → Bool → D9 × List (Bool ⊕ Bool)
  | .a0, true => (.a1, [])
  | .a0, false => (.b0, [])
  | .a1, _ => (.a2, [])
  | .a2, _ => (.a3, [])
  | .a3, b => (.a4, [Sum.inl b])
  | .a4, _ => (.a5, [])
  | .a5, _ => (.a0, [])
  | .b0, _ => (.b1, [])
  | .b1, b => (.b2, [Sum.inr b])
  | .b2, _ => (.b0, [])

theorem pairDec_run_snd (w : List Bool) :
    trRun pairDecδ (fun _ => []) D9.b0 (fcBits w) = w.map Sum.inr := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [fcBits_cons]
    change Sum.inr b :: trRun pairDecδ (fun _ => []) D9.b0 (fcBits w) = _
    rw [ih]
    rfl

theorem pairDec_run (xw : List Bool × List Bool) :
    trRun pairDecδ (fun _ => []) D9.a0 (fcPair xw) = encodePair xw := by
  obtain ⟨x, w⟩ := xw
  induction x with
  | nil =>
    rw [fcPair_nil, encodePair_nil, ← pairDec_run_snd w]
    rfl
  | cons b x ih =>
    rw [fcPair_cons, encodePair_cons, ← ih]
    rfl

theorem pair_to_fc :
    Nonempty (TM2ComputableInPolyTime encodePair fcPair (id : List Bool × List Bool → _)) :=
  translate encodePair fcPair pairEncδ pairEncFin false pairEnc_run

theorem fc_to_pair :
    Nonempty (TM2ComputableInPolyTime fcPair encodePair (id : List Bool × List Bool → _)) :=
  translate fcPair encodePair pairDecδ (fun _ => []) D9.a0 pairDec_run

/-! ### Polynomial time is the same notion on both sides -/

/-- Deciders: upstream `IsPolyTime` is polynomial time for this repository's
encodings. -/
theorem isPolyTime_decider_iff (f : List Bool → Bool) :
    FC.IsPolyTime f ↔ Nonempty (TM2ComputableInPolyTime encodeBits encodeBool f) :=
  ⟨fun h => changeInput bits_to_fc h, fun h => changeInput fc_to_bits h⟩

/-- Verifiers: upstream `IsPolyTime` is polynomial time for this repository's
encodings. -/
theorem isPolyTime_verifier_iff (R : List Bool × List Bool → Bool) :
    FC.IsPolyTime R ↔ Nonempty (TM2ComputableInPolyTime encodePair encodeBool R) :=
  ⟨fun h => changeInput pair_to_fc h, fun h => changeInput fc_to_pair h⟩

/-- Maps on bitstrings: upstream `IsPolyTime` is polynomial time for this
repository's encodings. -/
theorem isPolyTime_map_iff (r : List Bool → List Bool) :
    FC.IsPolyTime r ↔ Nonempty (TM2ComputableInPolyTime encodeBits encodeBits r) :=
  ⟨fun h => changeOutput (changeInput bits_to_fc h) fc_to_bits,
   fun h => changeOutput (changeInput fc_to_bits h) bits_to_fc⟩

end FCBridge

/-! ## Part 3. The bridge theorems -/

open FCBridge

/-- Upstream P is this repository's P. -/
theorem fc_P_iff (L : FC.DecisionProblem) : L ∈ FC.P ↔ InP {x | L x = true} := by
  change FC.IsPolyTime L ↔ _
  rw [isPolyTime_decider_iff]
  constructor
  · intro h
    exact ⟨L, fun x => Iff.rfl, h⟩
  · rintro ⟨d, hd, h⟩
    have e : d = L := by
      funext x
      have := hd x
      change L x = true ↔ d x = true at this
      cases hL : L x <;> cases hdx : d x <;> simp_all
    exact e ▸ h

/-- Upstream NP is this repository's NP. -/
theorem fc_NP_iff (L : FC.DecisionProblem) : L ∈ FC.NP ↔ InNP {x | L x = true} := by
  constructor
  · rintro ⟨p, R, hR, h⟩
    exact ⟨R, p, (isPolyTime_verifier_iff R).mp hR, h⟩
  · rintro ⟨R, p, hR, h⟩
    exact ⟨p, R, (isPolyTime_verifier_iff R).mpr hR, h⟩

/-- Upstream coNP is this repository's coNP. -/
theorem fc_coNP_iff (L : FC.DecisionProblem) : L ∈ FC.coNP ↔ InCoNP {x | L x = true} := by
  change Lᶜ ∈ FC.NP ↔ _
  rw [fc_NP_iff]
  have e : {x | Lᶜ x = true} = complement {x | L x = true} := by
    ext x
    change (!L x) = true ↔ ¬ L x = true
    simp
  rw [e]
  rfl

/-- Every language has a (classical) characteristic decision problem. -/
theorem exists_decisionProblem (L : Language Bool) :
    ∃ d : FC.DecisionProblem, {x | d x = true} = L := by
  classical
  refine ⟨fun x => decide (x ∈ L), ?_⟩
  ext x
  change decide (x ∈ L) = true ↔ x ∈ L
  simp

/-- This repository's P, expressed with upstream P. -/
theorem inP_iff_fc (L : Language Bool) :
    InP L ↔ ∃ d : FC.DecisionProblem, (∀ x, x ∈ L ↔ d x = true) ∧ d ∈ FC.P := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, (isPolyTime_decider_iff d).mpr h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, (isPolyTime_decider_iff d).mp h⟩

/-- This repository's NP, expressed with upstream NP. -/
theorem inNP_iff_fc (L : Language Bool) :
    InNP L ↔ ∃ d : FC.DecisionProblem, (∀ x, x ∈ L ↔ d x = true) ∧ d ∈ FC.NP := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := exists_decisionProblem L
    exact ⟨d, fun x => Iff.rfl, (fc_NP_iff d).mpr h⟩
  · rintro ⟨d, hd, h⟩
    have e : L = {x | d x = true} := Set.ext hd
    rw [e]
    exact (fc_NP_iff d).mp h

/-- Upstream P is contained in upstream NP (upstream `P_subset_NP`). -/
theorem fc_P_subset_NP : FC.P ⊆ FC.NP :=
  fun L h => (fc_NP_iff L).mpr (inP_imp_inNP _ ((fc_P_iff L).mp h))

/-- The upstream statement of P ≠ NP is equivalent to this repository's. -/
theorem fc_P_ne_NP_iff : FC.P ≠ FC.NP ↔ PNeNP := by
  constructor
  · intro hne
    by_contra hcon
    apply hne
    apply Set.Subset.antisymm fc_P_subset_NP
    intro L hL
    by_contra hP
    exact hcon ⟨_, (fc_NP_iff L).mp hL, fun h => hP ((fc_P_iff L).mpr h)⟩
  · rintro ⟨L, hNP, hP⟩ heq
    obtain ⟨d, rfl⟩ := exists_decisionProblem L
    have h : d ∈ FC.NP := (fc_NP_iff d).mpr hNP
    rw [← heq] at h
    exact hP ((fc_P_iff d).mp h)

/-- The upstream statement of P = NP is equivalent to this repository's. -/
theorem fc_P_eq_NP_iff : FC.P = FC.NP ↔ PEqNP := by
  rw [← not_iff_not, ← pNeNP_iff_not_pEqNP]
  exact fc_P_ne_NP_iff

/-! ### Corollaries -/

/-- The complements of the problems in upstream P form upstream P (upstream
`coP_eq_P`). -/
theorem fc_coP_eq_P : {L : FC.DecisionProblem | Lᶜ ∈ FC.P} = FC.P := by
  have key : ∀ L : FC.DecisionProblem, L ∈ FC.P → Lᶜ ∈ FC.P := by
    intro L h
    have e : {x | Lᶜ x = true} = complement {x | L x = true} := by
      ext x
      change (!L x) = true ↔ ¬ L x = true
      simp
    rw [fc_P_iff, e]
    exact inP_complement _ ((fc_P_iff L).mp h)
  ext L
  constructor
  · intro h
    have := key _ h
    rwa [compl_compl] at this
  · exact key L

/-- Upstream P is contained in upstream coNP (upstream `P_subset_coNP`). -/
theorem fc_P_subset_coNP : FC.P ⊆ FC.coNP :=
  fun L h => (fc_coNP_iff L).mpr (inCoNP_of_inP ((fc_P_iff L).mp h))

/-- Upstream NP ≠ coNP implies upstream P ≠ NP. -/
theorem fc_P_ne_NP_of_NP_ne_coNP (h : FC.NP ≠ FC.coNP) : FC.P ≠ FC.NP := by
  rw [fc_P_ne_NP_iff]
  by_contra hcon
  apply h
  ext L
  rw [fc_NP_iff, fc_coNP_iff]
  by_contra hL
  exact hcon (pNeNP_of_inNP_ne_inCoNP hL)

/-- Upstream P ≠ NP holds exactly when the universal language of
`Universal.lean` is not in P. -/
theorem fc_P_ne_NP_iff_not_inP_U : FC.P ≠ FC.NP ↔ ¬ InP Universal.U := by
  rw [fc_P_ne_NP_iff, pNeNP_iff_not_pEqNP, pEqNP_iff_npComplete_inP Universal.npComplete_U]

/-- There is an NP-complete decision problem for the upstream classes: it is
in upstream NP, and every problem in upstream NP reduces to it by a map that
is polynomial-time in the upstream sense. -/
theorem fc_exists_npComplete :
    ∃ U ∈ FC.NP, ∀ L ∈ FC.NP, ∃ r : List Bool → List Bool,
      FC.IsPolyTime r ∧ ∀ x, L x = U (r x) := by
  obtain ⟨U, hU⟩ := exists_decisionProblem Universal.U
  refine ⟨U, (fc_NP_iff U).mpr (hU ▸ Universal.npComplete_U.1), fun L hL => ?_⟩
  obtain ⟨r, hr, h⟩ := Universal.npComplete_U.2 _ ((fc_NP_iff L).mp hL)
  refine ⟨r, (isPolyTime_map_iff r).mpr hr, fun x => ?_⟩
  have := h x
  rw [← hU] at this
  change L x = true ↔ U (r x) = true at this
  exact Bool.eq_iff_iff.mpr this

/-- Upstream P = NP holds exactly when the NP-complete problem is in upstream
P; more generally for any such complete problem. -/
theorem fc_P_eq_NP_of_complete_mem_P {U : FC.DecisionProblem}
    (hred : ∀ L ∈ FC.NP, ∃ r : List Bool → List Bool, FC.IsPolyTime r ∧ ∀ x, L x = U (r x))
    (hU : U ∈ FC.P) : FC.P = FC.NP := by
  apply Set.Subset.antisymm fc_P_subset_NP
  intro L hL
  obtain ⟨r, hr, h⟩ := hred L hL
  rw [fc_P_iff] at hU ⊢
  refine inP_of_reducible ⟨r, (isPolyTime_map_iff r).mp hr, fun x => ?_⟩ hU
  change L x = true ↔ U (r x) = true
  rw [h x]

/-- A problem in upstream NP without polynomial-size circuits would separate
upstream P from NP. No such problem is exhibited. -/
theorem fc_P_ne_NP_of_not_inPPoly (h : ∃ L ∈ FC.NP, ¬ InPPoly {x | L x = true}) :
    FC.P ≠ FC.NP := by
  obtain ⟨L, hL, hc⟩ := h
  exact fc_P_ne_NP_iff.mpr (pNeNP_of_not_inPPoly ((fc_NP_iff L).mp hL) hc)

#print axioms FCBridge.isPolyTime_decider_iff
#print axioms FCBridge.isPolyTime_verifier_iff
#print axioms FCBridge.isPolyTime_map_iff
#print axioms fc_P_iff
#print axioms fc_NP_iff
#print axioms fc_coNP_iff
#print axioms inP_iff_fc
#print axioms inNP_iff_fc
#print axioms fc_P_subset_NP
#print axioms fc_P_ne_NP_iff
#print axioms fc_P_eq_NP_iff
#print axioms fc_coP_eq_P
#print axioms fc_P_subset_coNP
#print axioms fc_P_ne_NP_of_NP_ne_coNP
#print axioms fc_P_ne_NP_iff_not_inP_U
#print axioms fc_exists_npComplete
#print axioms fc_P_eq_NP_of_complete_mem_P
#print axioms fc_P_ne_NP_of_not_inPPoly

end PvsNpCertificates
