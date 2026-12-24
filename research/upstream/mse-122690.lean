import OMAStatements.S_mse_122690

-- Problem: mse-122690
-- Credit: @DothWalrus

/-!
# Certificates for the symmetric difference of two languages and for its complement

Let `L` and `M` be languages, each with a verifier for membership (`A true`, `B true`)
and a verifier for nonmembership (`A false`, `B false`), with witness lengths bounded by
`P` and `Q`. A certificate for the question whether `x` lies in the symmetric difference
is a quadruple `(u, v, a, b)`: the bit `a` claims whether `x ∈ L` and `u` is a witness
for that claim, likewise `b` and `v` for `M`. The combined verifier accepts when both
witnesses are accepted and `a != b` equals the claimed answer.

* Soundness (`claim_sound`): an accepted witness for the claim `a` forces `a = true ↔ L x`,
  because `A true` only accepts witnesses of members and `A false` only of nonmembers.
* Completeness (`claim_complete`): by cases on `L x`, one of the two verifiers supplies a
  bit `a` with `a = true ↔ L x` and a short accepted witness.

The statement follows by a case analysis on the three bits. The bound on the total
length is `Polynomial.eval_add` and `Polynomial.eval_C`.

This is the standard argument that the class of languages having both kinds of
certificates is closed under symmetric difference. It involves no machine model.
-/

namespace MSE122690

open OMA.S_mse_122690

theorem claim_sound {L : Bits → Prop} {P : Polynomial ℕ} {A : Bool → Bits → Bits → Bool}
    (a₁ : verifies L P (A true)) (a₀ : verifies (fun x => ¬ L x) P (A false))
    {x u : Bits} {a : Bool} (hu : u.length ≤ P.eval x.length) (h : A a x u = true) :
    (a = true ↔ L x) := by
  cases a with
  | true => exact ⟨fun _ => (a₁ x).2 ⟨u, hu, h⟩, fun _ => rfl⟩
  | false =>
    exact ⟨fun h' => Bool.noConfusion h', fun hL => absurd hL ((a₀ x).2 ⟨u, hu, h⟩)⟩

theorem claim_complete {L : Bits → Prop} {P : Polynomial ℕ} {A : Bool → Bits → Bits → Bool}
    (a₁ : verifies L P (A true)) (a₀ : verifies (fun x => ¬ L x) P (A false)) (x : Bits) :
    ∃ (a : Bool) (u : Bits), u.length ≤ P.eval x.length ∧ A a x u = true ∧ (a = true ↔ L x) := by
  by_cases hL : L x
  · obtain ⟨u, hu, h⟩ := (a₁ x).1 hL
    exact ⟨true, u, hu, h, fun _ => hL, fun _ => rfl⟩
  · obtain ⟨u, hu, h⟩ := (a₀ x).1 hL
    exact ⟨false, u, hu, h, fun h' => Bool.noConfusion h', fun h' => absurd h' hL⟩

end MSE122690

theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  constructor
  · intro h
    obtain ⟨a, u, hu, hA, ha⟩ := MSE122690.claim_complete a₁ a₀ x
    obtain ⟨b, v, hv, hB, hb⟩ := MSE122690.claim_complete b₁ b₀ x
    refine ⟨u, v, a, b, hu, hv, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_C]
      omega
    · unfold OMA.S_mse_122690.combine
      rw [hA, hB]
      cases answer <;> cases a <;> cases b <;> simp_all
  · rintro ⟨u, v, a, b, hu, hv, -, hc⟩
    unfold OMA.S_mse_122690.combine at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hab, hA⟩, hB⟩ := hc
    have ha := MSE122690.claim_sound a₁ a₀ hu hA
    have hb := MSE122690.claim_sound b₁ b₀ hv hB
    cases answer <;> cases a <;> cases b <;> simp_all
