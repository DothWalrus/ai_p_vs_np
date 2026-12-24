module

public import PvsNpCertificates.Universal
public import PvsNpCertificates.Equivalence
import PvsNpCertificates.Determinism
import PvsNpCertificates.PPolySanity
import Mathlib.Tactic

/-!
An explicit language outside P, by diagonalization.

    def diagFun (w : List Bool) : Bool          -- a plain total function
    def diagLanguage : Language Bool := {w | diagFun w = false}
    theorem diagLanguage_not_inP : ¬ InP diagLanguage

`NotAllInP.lean` shows `∃ L, ¬ InP L` by counting, without naming a language.
Here the language is given by a closed definition: no choice, no quantifier
over machines, and `diagFun` is computable in Lean's sense.

## Definition

`Universal.simF : List W → Bool` is the total interpreter of `Universal.lean`:
it reads a clock `mark^t sep`, a cell budget `mark^m sep`, a transition table
closed by `tend`, and a tape, and simulates the single-tape machine described
by the table for fewer than `t` steps. For a bitstring `w` of length `n`,

    diagFun w = simF (mark^(2^n) sep mark^n sep ++ dec w ++ cells w)

where `dec w` decodes `w` in the unary letter code `Universal.codeW` (letter
number `i` is `true^i false`; trailing `true`s decode to nothing, which is
what allows padding), and `cells w` presents each bit of `w` as a tape cell
(one mark for `false`, two for `true`). So `w` is read both as the description
of a machine and as the input given to that machine, the clock is `2^n`, and
`diagLanguage` is the set of `w` on which the interpreter does *not* accept.
Ill-formed `w` need no treatment: `simF` is total.

## Proof

Suppose `InP diagLanguage`. By `inP_iff_singleTapeInP` some single-tape machine
`M` with input embedding `embed` decides it within `p(n)` steps. Number the
tape symbols injectively with blank `0`, `embed false` `1`, `embed true` `2`
(`Universal.exists_code3`), and the states with the start state `0`. Let `w`
be the code of `M`'s table and `tend`, followed by `k` letters `true`, with
`k` so large that `p(|w|) < 2^|w|` (`exists_poly_le_shannon` of `PPolySanity.lean`, applied
to a shifted polynomial). Then `dec w` is the table with `tend`, and `cells w`
is the encoding of the tape `w.map embed`, so by `Universal.simF_correct`
`diagFun w = true` iff `M` on `w` halts accepting in fewer than `2^|w|` steps,
iff (the halting configuration is unique, `halting_unique`) `M` accepts `w`,
iff `w ∈ diagLanguage`, iff `diagFun w = false`. Contradiction.

## What is and is not proved

* Proved: `diagLanguage_not_inP`, and `mem_diagLanguage_iff`,
  `decidableMemDiagLanguage` (membership is decided by the function `diagFun`).
* Not proved and not claimed: any upper bound on `diagLanguage` (it is
  decidable in exponential time by inspection of the definition, but no
  machine is constructed here); whether `diagLanguage` is in NP (presumably it
  is not; nothing here decides this); anything about `InPPoly` (diagonalizing
  against uniform machines says nothing about circuits).
* This is the classical time-hierarchy diagonalization. It relativizes, so by
  Baker, Gill and Solovay it cannot by itself separate P from NP. It does not
  bear on whether `PEqNP` or `PNeNP` holds.
-/

@[expose] public section

namespace PvsNpCertificates

open Turing Computability

namespace Diagonal

open Universal

/-- Decode a bitstring in the unary letter code `codeW`: `true^i false` is
letter number `i` (at most `9`), and trailing `true`s are dropped. -/
def dec (w : List Bool) : List W := trRun preδ preFin .mark (w.map Sum.inl)

/-- Each bit as a tape cell: one mark for `false`, two for `true`. -/
def cells (w : List Bool) : List W := w.flatMap certCell

/-- Run the universal interpreter on the machine described by `w`, on input
`w`, with clock `2 ^ w.length` and cell budget `w.length`. -/
def diagFun (w : List Bool) : Bool :=
  simF (marks (2 ^ w.length) ++ W.sep :: (marks w.length ++ W.sep :: (dec w ++ cells w)))

/-- Decoding the code of a `W`-string followed by any bits. -/
theorem pre_enc_append (l : List W) (r : List (Bool ⊕ Bool)) :
    trRun preδ preFin .mark ((encW l).map Sum.inl ++ r) = l ++ trRun preδ preFin .mark r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold encW at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.append_assoc, pre_letter, ih]
    rfl

/-- Padding with `true`s is invisible to the decoder. -/
theorem dec_encW_pad (l : List W) (k : ℕ) : dec (encW l ++ List.replicate k true) = l := by
  unfold dec
  rw [List.map_append, pre_enc_append]
  have h := pre_trues k .mark []
  rw [List.append_nil] at h
  rw [h]
  exact List.append_nil l

/-- The cells of `w` are the encoded tape `w.map embed`, for any numbering
giving `embed false` the number `1` and `embed true` the number `2`. -/
theorem cells_eq {Γ : Type} (code : Γ → ℕ) (embed : Bool → Γ) (h₁ : code (embed false) = 1)
    (h₂ : code (embed true) = 2) (w : List Bool) : cells w = encCells code (w.map embed) := by
  unfold cells encCells
  rw [List.flatMap_map]
  congr 1
  funext b
  cases b
  · simp [certCell, h₁]
  · simp [certCell, h₂]

/-- On a padded table, `diagFun` is the interpreter run on the header for
that table and the encoded input. -/
theorem diagFun_pad {Γ : Type} (code : Γ → ℕ) (embed : Bool → Γ) (h₁ : code (embed false) = 1)
    (h₂ : code (embed true) = 2) (tbl : List W) (k : ℕ) :
    diagFun (encW (tbl ++ [W.tend]) ++ List.replicate k true) =
      simF (header (2 ^ (encW (tbl ++ [W.tend]) ++ List.replicate k true).length)
        (encW (tbl ++ [W.tend]) ++ List.replicate k true).length tbl ++
        encCells code ((encW (tbl ++ [W.tend]) ++ List.replicate k true).map embed)) := by
  unfold diagFun
  rw [dec_encW_pad, cells_eq code embed h₁ h₂]
  simp [header]

/-- For every polynomial and every bound there is a longer length at which
the polynomial is below `2 ^ n`. -/
theorem exists_eval_lt_two_pow (p : Polynomial ℕ) (N : ℕ) :
    ∃ k : ℕ, p.eval (N + k) < 2 ^ (N + k) := by
  obtain ⟨k, hk1, hk⟩ := exists_poly_le_shannon (p.comp (Polynomial.X + Polynomial.C N))
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hk
  refine ⟨k, ?_⟩
  rw [Nat.add_comm N k]
  have h1 : p.eval (k + N) ≤ k * p.eval (k + N) := Nat.le_mul_of_pos_left _ hk1
  have h2 : 2 ^ k ≤ 2 ^ (k + N) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k N)
  have h3 : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
  rw [Nat.mul_assoc] at hk
  omega

end Diagonal

open Diagonal Universal

/-- The diagonal language: the bitstrings `w` such that the machine described
by `w` does not accept `w` in fewer than `2 ^ w.length` steps, when `w`
decodes to a well-formed table; on other `w`, membership is whatever the
interpreter returns. -/
def diagLanguage : Language Bool := {w | diagFun w = false}

/-- Membership in the diagonal language is the value of a total function. -/
theorem mem_diagLanguage_iff (w : List Bool) : w ∈ diagLanguage ↔ diagFun w = false :=
  Iff.rfl

/-- Membership in the diagonal language is decidable, by evaluating `diagFun`. -/
instance decidableMemDiagLanguage (w : List Bool) : Decidable (w ∈ diagLanguage) :=
  decidable_of_iff _ (mem_diagLanguage_iff w).symm

/-- The diagonal language is not decidable in polynomial time. -/
theorem diagLanguage_not_inP : ¬ InP diagLanguage := by
  intro h
  obtain ⟨decide, hdec, Γ, Λ, _, _, _, _, M, embed, accept, p, hinj, hne, hrun⟩ :=
    (inP_iff_singleTapeInP _).mp h
  obtain ⟨code, hcode, hc0, hc1, hc2, ng, hng⟩ :=
    exists_code3 (default : Γ) (embed false) (embed true) (hne false).symm (hne true).symm
      (fun e => by cases hinj e)
  obtain ⟨sc, hsc, hs0, ns, hns⟩ := exists_code1 (default : Λ)
  obtain ⟨k, hk⟩ := exists_eval_lt_two_pow p
    (encW (tableOf ns ng (entOf M accept code sc) ++ [W.tend])).length
  generalize hw : encW (tableOf ns ng (entOf M accept code sc) ++ [W.tend]) ++
    List.replicate k true = w at *
  have hlen : w.length =
      (encW (tableOf ns ng (entOf M accept code sc) ++ [W.tend])).length + k := by
    rw [← hw, List.length_append, List.length_replicate]
  rw [← hlen] at hk
  have hsim := diagFun_pad code embed hc1 hc2 (tableOf ns ng (entOf M accept code sc)) k
  rw [hw] at hsim
  have hcorr := simF_correct M accept code sc hcode hc0 hsc hs0 ns ng hns hng
    (2 ^ w.length) w.length (w.map embed)
  rw [← hsim] at hcorr
  obtain ⟨n, hn, c, hc, hhalt, hacc⟩ := hrun w
  have key : diagFun w = true ↔ decide w = true := by
    rw [hcorr]
    constructor
    · rintro ⟨-, n', -, c', hc', hhalt', hacc'⟩
      obtain ⟨-, rfl⟩ := halting_unique (TM0.step M) _ c c' hhalt hhalt' n n' hc hc'
      rw [← hacc, hacc']
    · intro hd
      exact ⟨by rw [List.length_map], n, lt_of_le_of_lt hn hk, c, hc, hhalt, hacc.trans hd⟩
  have hmem : diagFun w = false ↔ decide w = true := hdec w
  cases hd : diagFun w
  · have := key.mpr (hmem.mp hd)
    rw [hd] at this
    cases this
  · have := hmem.mpr (key.mp hd)
    rw [hd] at this
    cases this

/-- Existential form (weaker: the statement no longer records that the witness
is the explicit `diagFun`). -/
theorem exists_explicit_not_inP :
    ∃ f : List Bool → Bool, ¬ InP {w | f w = false} :=
  ⟨diagFun, diagLanguage_not_inP⟩

#print axioms Diagonal.pre_enc_append
#print axioms Diagonal.dec_encW_pad
#print axioms Diagonal.cells_eq
#print axioms Diagonal.diagFun_pad
#print axioms Diagonal.exists_eval_lt_two_pow
#print axioms Diagonal.diagFun
#print axioms diagLanguage
#print axioms mem_diagLanguage_iff
#print axioms diagLanguage_not_inP
#print axioms exists_explicit_not_inP

end PvsNpCertificates
