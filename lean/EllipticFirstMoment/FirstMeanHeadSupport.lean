import EllipticFirstMoment.TwistedFirstMeanCompleteAverage
import EllipticFirstMoment.PowerfulIndexDecomposition

set_option autoImplicit false

/-!
# The actual complete first mean is supported on the true heads

A nontrivial squarefree tail has a prime greater than three whose
exponent is exactly one. Its genuine complete local average vanishes.
The CRT product therefore vanishes before any smoothing or tail bound.
Source awaiting root-controlled compilation and independent review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem firstMeanActualAverage_zero_of_not_head {n : ℕ}
    (ht : squarefreePart n ≠ 1) : firstMeanActualAverage n = 0 := by
  by_cases hn : n = 0
  · subst n
    exact firstMeanActualAverage_zero
  obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd ht
  have hfactor : (p ≠ 2 ∧ p ≠ 3 ∧ n.factorization p = 1) ∧ p ∣ n :=
    (primeFactorPart_prime_dvd (Nat.pos_of_ne_zero hn) hp).mp hpt
  have hp3 : 3 < p := by have := hp.two_le; have := hfactor.1.2.1; omega
  have hpS : p ∈ firstMeanPrimeSupport n :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hfactor.2, hn⟩, hp3⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hzero : firstMeanPrimeFactor p (n.factorization p) = 0 := by
    rw [hfactor.1.2.2, firstMeanPrimeFactor_eq]
    exact covarianceLocalAverage_odd hfactor.1.1 (fun _ _ => 1)
      (fun _u _hu _a _b => rfl) (by decide : Odd (1 + 0 : ℕ))
  rw [firstMeanActualAverage_eq_product hn,
    Finset.prod_eq_zero hpS hzero, mul_zero]

theorem primeTwistedFirstMeanActualAverage_zero_of_not_head
    {d n : ℕ} (hd : d.Prime) (hd3 : 3 < d) (ht : squarefreePart n ≠ 1) :
    primeTwistedFirstMeanActualAverage d hd n = 0 := by
  rw [primeTwistedFirstMeanActualAverage_eq hd hd3,
    firstMeanActualAverage_zero_of_not_head ht, mul_zero]

/-- Filtering a finite coefficient mean to the actual r=1 heads is exact,
with arbitrary complex weights and the original square-root divisor. -/
theorem primeTwistedFirstMean_sum_eq_head_sum {d : ℕ}
    (hd : d.Prime) (hd3 : 3 < d) (S : Finset ℕ) (β : ℕ → ℂ) :
    (∑ n ∈ S, β n * (primeTwistedFirstMeanActualAverage d hd n : ℂ) /
      (Real.sqrt n : ℂ)) =
    ∑ n ∈ S.filter (fun n => squarefreePart n = 1),
      β n * (primeTwistedFirstMeanActualAverage d hd n : ℂ) /
        (Real.sqrt n : ℂ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases ht : squarefreePart n = 1
  · rw [if_pos ht]
  · simp only [if_neg ht, primeTwistedFirstMeanActualAverage_zero_of_not_head hd hd3 ht,
      Complex.ofReal_zero, mul_zero, zero_div]

#print axioms firstMeanActualAverage_zero_of_not_head
#print axioms primeTwistedFirstMeanActualAverage_zero_of_not_head
#print axioms primeTwistedFirstMean_sum_eq_head_sum

end EllipticFirstMoment
