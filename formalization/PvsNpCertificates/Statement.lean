module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Computability.Language
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Push

/-!
A statement of the P versus NP question.

Languages are sets of bitstrings. Polynomial time is Mathlib's
`Turing.TM2ComputableInPolyTime`: a multi-stack machine with finitely many
stacks, labels and internal states, halting within `p(input length)` steps for
a fixed polynomial `p`.

Three features of that model differ from textbook presentations. An
independent written audit judged each harmless for the classes defined here:

* only the input stack's alphabet must be finite; since the internal states
  and the program are finite, only finitely many symbols can ever be pushed;
* one step executes a whole statement tree, a constant factor per machine;
* a machine must halt with every stack except the output stack empty, its
  internal state equal to the initial state, and exactly the encoded answer
  on the output stack.

This file only *states* the question. It proves neither `PEqNP` nor `PNeNP`.
`Equivalence.lean` proves that these classes equal the classes defined with
single-tape Turing machines in `SingleTape.lean`, and that `PEqNP` and `PNeNP`
are equivalent to their single-tape forms.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

/-- A bitstring is encoded on the input stack as itself. -/
def encodeBits : List Bool → List Bool := fun x => x

/-- An instance `x` and a certificate `c` are given to a verifier as the
symbols of `x` tagged `Sum.inl`, followed by the symbols of `c` tagged
`Sum.inr`. The tags make the boundary between the two unambiguous. -/
def encodePair : List Bool × List Bool → List (Bool ⊕ Bool) :=
  fun xc => xc.1.map Sum.inl ++ xc.2.map Sum.inr

/-- `L` is in P: some total Boolean function decides membership in `L` and is
computed by a Turing machine in polynomial time. -/
def InP (L : Language Bool) : Prop :=
  ∃ decide : List Bool → Bool,
    (∀ x, x ∈ L ↔ decide x = true) ∧
    Nonempty (TM2ComputableInPolyTime encodeBits encodeBool decide)

/-- `L` is in NP: there are a polynomial-time verifier and a polynomial `p`
such that `x ∈ L` exactly when some certificate of length at most
`p(length of x)` is accepted together with `x`. -/
def InNP (L : Language Bool) : Prop :=
  ∃ (verify : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime encodePair encodeBool verify) ∧
    ∀ x, x ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval x.length ∧ verify (x, c) = true

/-- The statement "P = NP", in the form "every language in NP is in P".
The converse inclusion is `inP_imp_inNP` in `PSubsetNP.lean`, which also
proves `PEqNP ↔ ∀ L, InP L ↔ InNP L`. -/
def PEqNP : Prop := ∀ L : Language Bool, InNP L → InP L

/-- The statement "P ≠ NP": some language in NP is not in P. -/
def PNeNP : Prop := ∃ L : Language Bool, InNP L ∧ ¬ InP L

/-- The two statements are exact negations of each other. -/
theorem pNeNP_iff_not_pEqNP : PNeNP ↔ ¬ PEqNP := by
  unfold PNeNP PEqNP
  push Not
  rfl

#print axioms pNeNP_iff_not_pEqNP

end PvsNpCertificates
