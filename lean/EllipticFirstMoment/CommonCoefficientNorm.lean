import EllipticFirstMoment.TwistedCharacterSupport
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Squared norms after passing to common primitive coefficients -/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

/-- Cauchy's inequality with the exact number of common coefficient masks.
All mask coefficients remain independent of the character. -/
theorem dirichletPolynomial_common_coefficients_norm_sq_le
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : Finset ℕ) (hT : removedConductorPrimes χ ⊆ T)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    ‖∑ n ∈ s, a n * χ (n : ZMod q)‖ ^ 2 ≤
      T.powerset.card * ∑ t ∈ T.powerset,
        ‖∑ n ∈ s, (a n * divisibilityMask t n) *
          χ.primitiveCharacter (n : ZMod χ.conductor)‖ ^ 2 := by
  let D (t : Finset ℕ) := ∑ n ∈ s, (a n * divisibilityMask t n) *
    χ.primitiveCharacter (n : ZMod χ.conductor)
  let α (t : Finset ℕ) : ℂ :=
    if t ⊆ removedConductorPrimes χ then (-1 : ℂ) ^ t.card else 0
  rw [dirichletPolynomial_primitive_common_coefficients χ T hT s a]
  change ‖∑ t ∈ T.powerset, α t * D t‖ ^ 2 ≤
    T.powerset.card * ∑ t ∈ T.powerset, ‖D t‖ ^ 2
  have hα (t : Finset ℕ) : ‖α t‖ ≤ 1 := by
    dsimp [α]
    split_ifs <;> simp
  have hnorm : ‖∑ t ∈ T.powerset, α t * D t‖ ≤ ∑ t ∈ T.powerset, ‖D t‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro t ht
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hα t)
  calc
    _ ≤ (∑ t ∈ T.powerset, ‖D t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq T.powerset
        (fun _ => (1 : ℝ)) (fun t => ‖D t‖)

theorem actual_twisted_common_coefficients_norm_sq_le
    {q c c₁ g k : ℕ} [NeZero q] [NeZero c] [NeZero g] [NeZero k]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (hprod : q * g = c * k ^ 2) (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (hτ : gaussSum χ ZMod.stdAddChar ≠ 0)
    (neg : Bool) (v m : ℕ) [NeZero m] (hm : 8 * m ∣ c * k ^ 2)
    (ξ : DirichletCharacter ℂ c) (s : Finset ℕ) (a : ℕ → ℂ) :
    let δ := denominatorTwistedCharacter hq χ neg v m hm ξ
    ‖∑ n ∈ s, a n * δ (n : ZMod (c * k ^ 2))‖ ^ 2 ≤
      (c * g).primeFactors.powerset.card * ∑ t ∈ (c * g).primeFactors.powerset,
        ‖∑ n ∈ s, (a n * divisibilityMask t n) *
          δ.primitiveCharacter (n : ZMod δ.conductor)‖ ^ 2 := by
  dsimp only
  exact dirichletPolynomial_common_coefficients_norm_sq_le _ _
    (actual_twisted_removedPrimes_subset_cg hc hs hprod hq χ hτ neg v m hm ξ) s a

#print axioms actual_twisted_common_coefficients_norm_sq_le

end EllipticFirstMoment
