import EllipticFirstMoment.SmallPrimeExtendedFactors
import EllipticFirstMoment.LocalCoefficientBound
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Coefficient bounds for the actual periodic factors at two and three

The inverse of the concrete finite-reduction polynomial is identified
with the Euler recurrence by multiplication of formal power series.
The finite trace bounds already proved for every Weierstrass coefficient
tuple in characteristics two and three then give the bound at every
prime-power exponent. No Hasse theorem or local coefficient bound is
assumed here.

This is a development draft awaiting the coordinated Lean build.
-/

namespace EllipticFirstMoment

section QuadraticInverse

variable {R : Type*} [CommRing R]

/-- The recurrence is the inverse coefficient sequence over any
commutative ring, before any analytic normalization. -/
theorem quadraticPowerSeries_mul_localCoeff (trace good : R) :
    (1 - PowerSeries.C trace * PowerSeries.X +
      PowerSeries.C good * PowerSeries.X ^ 2) *
        PowerSeries.mk (localCoeff trace good) = 1 := by
  ext n
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  have h2 : 2 ≤ n + 1 + 1 := by omega
  simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mk, h2, localCoeff]

/-- This identifies mathlib's actual `invOfUnit` coefficients; the
recurrence is not imposed as a hypothesis. -/
theorem coeff_invOfUnit_quadratic (trace good : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit
      (1 - PowerSeries.C trace * PowerSeries.X +
        PowerSeries.C good * PowerSeries.X ^ 2) 1) =
      localCoeff trace good n := by
  let φ : PowerSeries R := 1 - PowerSeries.C trace * PowerSeries.X +
    PowerSeries.C good * PowerSeries.X ^ 2
  have hconstant : φ.constantCoeff = (1 : Rˣ) := by simp [φ]
  have hmul : φ * PowerSeries.mk (localCoeff trace good) = 1 :=
    quadraticPowerSeries_mul_localCoeff trace good
  have he : PowerSeries.invOfUnit φ 1 = PowerSeries.mk (localCoeff trace good) := by
    calc
      PowerSeries.invOfUnit φ 1 =
          PowerSeries.invOfUnit φ 1 * (φ * PowerSeries.mk (localCoeff trace good)) := by
        rw [hmul, mul_one]
      _ = PowerSeries.mk (localCoeff trace good) := by
        rw [← mul_assoc, PowerSeries.invOfUnit_mul φ 1 hconstant, one_mul]
  change PowerSeries.coeff n (PowerSeries.invOfUnit φ 1) = _
  rw [he, PowerSeries.coeff_mk]

end QuadraticInverse

namespace SmallPrime

/-- The coefficients of the finite-reduction inverse are the integer
recurrence with quadratic term `p` in good reduction and zero otherwise. -/
theorem finiteReductionPolynomial_inv_coeff (p : ℕ) [NeZero p]
    (c : Fin 5 → ZMod p) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit
      (finiteReductionPolynomial p c : PowerSeries ℤ) 1) =
      localCoeff (finiteTrace p c)
        (if (coefficientCurve c).Δ ≠ 0 then (p : ℤ) else 0) n := by
  have he : (finiteReductionPolynomial p c : PowerSeries ℤ) =
      1 - PowerSeries.C (finiteTrace p c) * PowerSeries.X +
        PowerSeries.C (if (coefficientCurve c).Δ ≠ 0 then (p : ℤ) else 0) *
          PowerSeries.X ^ 2 := by
    by_cases hΔ : (coefficientCurve c).Δ ≠ 0
    · simp only [finiteReductionPolynomial, if_pos hΔ,
        Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
    · simp only [finiteReductionPolynomial, if_neg hΔ,
        Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one,
        Polynomial.coe_zero, map_zero, zero_mul, add_zero]
  rw [he, coeff_invOfUnit_quadratic]

/-- The periodic extension defined earlier uses this same inverse, for
every integer pair, without a primitivity or nonsingularity condition. -/
theorem extendedLocalCoefficient_eq_localCoeff (p : ℕ) [NeZero p]
    (a b : ℤ) (n : ℕ) :
    extendedLocalCoefficient p a b n =
      localCoeff (finiteTrace p (weierstrassCoefficient (selectedCurve p a b)))
        (if (coefficientCurve (weierstrassCoefficient (selectedCurve p a b))).Δ ≠ 0
          then (p : ℤ) else 0) n := by
  exact finiteReductionPolynomial_inv_coeff p
    (weierstrassCoefficient (selectedCurve p a b)) n

/-- The normalization divides the coefficient at exponent `n` by
`sqrt(p)^n`, and divides the linear trace by `sqrt(p)`. -/
theorem finiteReductionCoefficient_normalized_eq_localCoeff (p : ℕ) [NeZero p]
    (c : Fin 5 → ZMod p) (n : ℕ) :
    ((PowerSeries.coeff n (PowerSeries.invOfUnit
      (finiteReductionPolynomial p c : PowerSeries ℤ) 1) : ℤ) : ℝ) /
        (Real.sqrt p) ^ n =
      localCoeff ((finiteTrace p c : ℝ) / Real.sqrt p)
        (if (coefficientCurve c).Δ ≠ 0 then (1 : ℝ) else 0) n := by
  have hp : (0 : ℝ) < p := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hsq : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt hp.le
  have hcastgood :
      ((if (coefficientCurve c).Δ ≠ 0 then (p : ℤ) else 0 : ℤ) : ℝ) =
        (p : ℝ) * (if (coefficientCurve c).Δ ≠ 0 then (1 : ℝ) else 0) := by
    split_ifs <;> simp
  have hcast := map_localCoeff (Int.castRingHom ℝ) (finiteTrace p c)
    (if (coefficientCurve c).Δ ≠ 0 then (p : ℤ) else 0) n
  simp only [Int.coe_castRingHom] at hcast
  rw [hcastgood] at hcast
  have hscale := localCoeff_scale (Real.sqrt p)⁻¹ (finiteTrace p c : ℝ)
    ((p : ℝ) * (if (coefficientCurve c).Δ ≠ 0 then (1 : ℝ) else 0)) n
  have hg : (Real.sqrt p)⁻¹ ^ 2 *
      ((p : ℝ) * (if (coefficientCurve c).Δ ≠ 0 then (1 : ℝ) else 0)) =
        (if (coefficientCurve c).Δ ≠ 0 then (1 : ℝ) else 0) := by
    rw [inv_pow, hsq, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  rw [hg] at hscale
  rw [finiteReductionPolynomial_inv_coeff, hcast]
  simpa only [div_eq_mul_inv, inv_pow, mul_comm] using hscale.symm

/-- The complete finite enumeration gives the normalized trace bound at
both small primes; this holds even for singular coefficient tuples. -/
theorem normalized_finiteTrace_abs_le_two {p : ℕ} [NeZero p]
    (hp : p = 2 ∨ p = 3) (c : Fin 5 → ZMod p) :
    |(finiteTrace p c : ℝ) / Real.sqrt p| ≤ 2 := by
  have hpR : (0 : ℝ) < p := by rcases hp with rfl | rfl <;> norm_num
  have hp4 : (p : ℝ) ≤ 4 := by rcases hp with rfl | rfl <;> norm_num
  have htrace : |(finiteTrace p c : ℝ)| ≤ (p : ℝ) := by
    rcases hp with rfl | rfl
    · exact_mod_cast trace_two_bound c
    · exact_mod_cast trace_three_bound c
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpR
  have hs2 : Real.sqrt (p : ℝ) ≤ 2 := by
    calc
      Real.sqrt (p : ℝ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hp4
      _ = 2 := by norm_num
  have hbound : (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    nlinarith [Real.sq_sqrt hpR.le,
      mul_le_mul_of_nonneg_left hs2 (Real.sqrt_nonneg (p : ℝ))]
  rw [abs_div, abs_of_pos hs]
  exact (div_le_iff₀ hs).mpr (htrace.trans hbound)

/-- In the singular branch the same actual finite trace has the stronger
normalized bound one. -/
theorem normalized_finiteTrace_abs_le_one_of_singular {p : ℕ} [NeZero p]
    (hp : p = 2 ∨ p = 3) (c : Fin 5 → ZMod p)
    (hΔ : (coefficientCurve c).Δ = 0) :
    |(finiteTrace p c : ℝ) / Real.sqrt p| ≤ 1 := by
  have hpR : (0 : ℝ) < p := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have htrace : |(finiteTrace p c : ℝ)| ≤ 1 := by
    rcases hp with rfl | rfl
    · exact_mod_cast singular_trace_two c hΔ
    · exact_mod_cast singular_trace_three c hΔ
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpR
  have hs1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr hp1
  rw [abs_div, abs_of_pos hs]
  apply (div_le_iff₀ hs).mpr
  simpa only [one_mul] using htrace.trans hs1

theorem finiteReductionCoefficient_normalized_abs_le_one_of_singular
    {p : ℕ} [NeZero p] (hp : p = 2 ∨ p = 3) (c : Fin 5 → ZMod p)
    (hΔ : (coefficientCurve c).Δ = 0) (n : ℕ) :
    |((PowerSeries.coeff n (PowerSeries.invOfUnit
      (finiteReductionPolynomial p c : PowerSeries ℤ) 1) : ℤ) : ℝ) /
        (Real.sqrt p) ^ n| ≤ 1 := by
  rw [finiteReductionCoefficient_normalized_eq_localCoeff, if_neg (not_not.mpr hΔ)]
  exact localCoeff_abs_le_one_of_good_zero
    (normalized_finiteTrace_abs_le_one_of_singular hp c hΔ) n

/-- Every coefficient of the actual finite-reduction inverse satisfies
the prime-power divisor bound, including exponent zero. -/
theorem finiteReductionCoefficient_normalized_abs_le_succ
    {p : ℕ} [NeZero p] (hp : p = 2 ∨ p = 3) (c : Fin 5 → ZMod p) (n : ℕ) :
    |((PowerSeries.coeff n (PowerSeries.invOfUnit
      (finiteReductionPolynomial p c : PowerSeries ℤ) 1) : ℤ) : ℝ) /
        (Real.sqrt p) ^ n| ≤ (n : ℝ) + 1 := by
  by_cases hΔ : (coefficientCurve c).Δ = 0
  · exact (finiteReductionCoefficient_normalized_abs_le_one_of_singular hp c hΔ n).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
  · rw [finiteReductionCoefficient_normalized_eq_localCoeff, if_pos hΔ]
    exact localCoeff_abs_le_succ (normalized_finiteTrace_abs_le_two hp c) n

/-- The required bound for the previously defined periodic factors at
two and three, on all integer models and all prime-power exponents. -/
theorem extendedLocalCoefficient_normalized_abs_le_succ
    {p : ℕ} [NeZero p] (hp : p = 2 ∨ p = 3) (a b : ℤ) (n : ℕ) :
    |(extendedLocalCoefficient p a b n : ℝ) / (Real.sqrt p) ^ n| ≤ (n : ℝ) + 1 := by
  exact finiteReductionCoefficient_normalized_abs_le_succ hp
    (weierstrassCoefficient (selectedCurve p a b)) n

end SmallPrime

#print axioms quadraticPowerSeries_mul_localCoeff
#print axioms coeff_invOfUnit_quadratic
#print axioms SmallPrime.finiteReductionPolynomial_inv_coeff
#print axioms SmallPrime.extendedLocalCoefficient_eq_localCoeff
#print axioms SmallPrime.finiteReductionCoefficient_normalized_eq_localCoeff
#print axioms SmallPrime.normalized_finiteTrace_abs_le_two
#print axioms SmallPrime.normalized_finiteTrace_abs_le_one_of_singular
#print axioms SmallPrime.finiteReductionCoefficient_normalized_abs_le_one_of_singular
#print axioms SmallPrime.finiteReductionCoefficient_normalized_abs_le_succ
#print axioms SmallPrime.extendedLocalCoefficient_normalized_abs_le_succ

end EllipticFirstMoment
