module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
Counting component of Shannon's lower-bound argument.

These statements count Boolean functions and apply the pigeonhole principle
to an arbitrary finite family of descriptions. They do not define circuits,
bound the number of circuits of a given size, or say anything about an
explicit function, NP, or P.
-/

public section

namespace PvsNpCertificates

/-- There are exactly `2 ^ 2 ^ n` Boolean functions of `n` Boolean inputs. -/
theorem card_boolean_functions (n : ℕ) :
    Fintype.card ((Fin n → Bool) → Bool) = 2 ^ 2 ^ n := by
  simp

/-- Fewer than `2 ^ 2 ^ n` descriptions cannot describe every Boolean
function of `n` inputs, whatever the description scheme `describe` is. -/
theorem exists_undescribed_function (n m : ℕ)
    (describe : Fin m → ((Fin n → Bool) → Bool))
    (hm : m < 2 ^ 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, ∀ d : Fin m, describe d ≠ f := by
  by_contra hcontra
  push Not at hcontra
  have hsurjective : Function.Surjective describe := hcontra
  have hcard := Fintype.card_le_of_surjective describe hsurjective
  rw [card_boolean_functions, Fintype.card_fin] at hcard
  omega

#print axioms card_boolean_functions
#print axioms exists_undescribed_function

end PvsNpCertificates
