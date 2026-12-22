import EllipticFirstMoment.LocalEulerAnalytic
import EllipticFirstMoment.SmallPrimeCoefficientBound

set_option autoImplicit false

/-! Convergent positive local factors at 2 and 3, from the actual finite
reduction polynomials and the proved complete finite trace checks. No
Hasse assumption is needed for this small-prime statement. Draft. -/

namespace EllipticFirstMoment.SmallPrime

theorem finiteReduction_local_euler_positive {p : ℕ} [NeZero p]
    (hp : p = 2 ∨ p = 3) (c : Fin 5 → ZMod p) :
    Summable (fun n : ℕ =>
      (((PowerSeries.coeff n (PowerSeries.invOfUnit
        (finiteReductionPolynomial p c : PowerSeries ℤ) 1) : ℤ) : ℝ) / (Real.sqrt p) ^ n) *
          (1 / Real.sqrt (p : ℝ)) ^ n) ∧
      0 < (∑' n : ℕ,
        (((PowerSeries.coeff n (PowerSeries.invOfUnit
          (finiteReductionPolynomial p c : PowerSeries ℤ) 1) : ℤ) : ℝ) / (Real.sqrt p) ^ n) *
            (1 / Real.sqrt (p : ℝ)) ^ n) := by
  have hp₁ : (1 : ℝ) < p := by rcases hp with rfl | rfl <;> norm_num
  have hsqrt : 1 < Real.sqrt (p : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hp₁
  have hx : (0 : ℝ) ≤ 1 / Real.sqrt (p : ℝ) := by positivity
  have hx₁ : 1 / Real.sqrt (p : ℝ) < 1 := (div_lt_one (by positivity)).mpr hsqrt
  have hbound (n : ℕ) :
      |localCoeff ((finiteTrace p c : ℝ) / Real.sqrt p)
        (if (coefficientCurve c).Δ ≠ 0 then (1 : ℝ) else 0) n| ≤ (n : ℝ) + 1 := by
    rw [← finiteReductionCoefficient_normalized_eq_localCoeff]
    exact finiteReductionCoefficient_normalized_abs_le_succ hp c n
  have hsum := localCoeff_power_summable hx hx₁ hbound
  simp_rw [finiteReductionCoefficient_normalized_eq_localCoeff]
  refine ⟨hsum, ?_⟩
  have hden : 0 < 1 - ((finiteTrace p c : ℝ) / Real.sqrt p) *
        (1 / Real.sqrt (p : ℝ)) +
      (if (coefficientCurve c).Δ ≠ 0 then (1 : ℝ) else 0) *
        (1 / Real.sqrt (p : ℝ)) ^ 2 := by
    by_cases hΔ : (coefficientCurve c).Δ = 0
    · rw [if_neg (not_not.mpr hΔ), zero_mul, add_zero]
      exact localEuler_bad_denominator_pos
        (normalized_finiteTrace_abs_le_one_of_singular hp c hΔ) hx hx₁
    · rw [if_pos hΔ, one_mul]
      exact localEuler_good_denominator_pos (normalized_finiteTrace_abs_le_two hp c) hx hx₁
  rw [localCoeff_euler_tsum_eq hsum hden.ne']
  exact one_div_pos.mpr hden

theorem extended_local_euler_positive {p : ℕ} [NeZero p]
    (hp : p = 2 ∨ p = 3) (a b : ℤ) :
    Summable (fun n : ℕ => ((extendedLocalCoefficient p a b n : ℝ) / (Real.sqrt p) ^ n) *
      (1 / Real.sqrt (p : ℝ)) ^ n) ∧
      0 < (∑' n : ℕ, ((extendedLocalCoefficient p a b n : ℝ) / (Real.sqrt p) ^ n) *
        (1 / Real.sqrt (p : ℝ)) ^ n) := by
  simpa only [extendedLocalCoefficient, extendedLocalPowerSeries, extendedLocalPolynomial] using
    (finiteReduction_local_euler_positive hp (weierstrassCoefficient (selectedCurve p a b)))

#print axioms finiteReduction_local_euler_positive
#print axioms extended_local_euler_positive

end EllipticFirstMoment.SmallPrime
