import EllipticFirstMoment.LongHeadNormalization
import EllipticFirstMoment.LongPeriodLoss

set_option autoImplicit false

/-!
# The cost of the enlarged twisting period

Each of the seven proved periodic errors has period exponent at most
seven. Enlarging c to d*c therefore costs d^7, and its auxiliary power
costs d^eta. This is the numerical part of the twisting reduction; the
actual good-reduction mask is handled in LongTwistPeriodicData.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

namespace LongHead

theorem periodExponent_le_seven (i : Fin 7) : periodExponent i ≤ 7 := by
  fin_cases i <;> norm_num [periodExponent]

theorem rawLongPeriodicError_mul_period_le {d c Y P J : ℝ}
    (hd : 1 ≤ d) (hc : 0 ≤ c) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hJ : 0 ≤ J) :
    rawLongPeriodicError (d * c) Y P J ≤ d ^ 7 * rawLongPeriodicError c Y P J := by
  rw [rawLongPeriodicError_eq_sum, rawLongPeriodicError_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.mul_rpow (zero_le_one.trans hd) hc]
  have hp : d ^ periodExponent i ≤ d ^ 7 := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le hd (periodExponent_le_seven i)
  calc
    _ = d ^ periodExponent i * (baseCoefficient Y J i * c ^ periodExponent i *
        P ^ lengthExponent i) := by ring
    _ ≤ d ^ 7 * (baseCoefficient Y J i * c ^ periodExponent i * P ^ lengthExponent i) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg
        (mul_nonneg (baseCoefficient_nonneg hY hJ i) (Real.rpow_nonneg hc _))
        (Real.rpow_nonneg hP _))

theorem expanded_period_error_le {d c Y P J η : ℝ}
    (hd : 1 ≤ d) (hc : 0 ≤ c) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hJ : 0 ≤ J) :
    (d * c * Y * P) ^ η * rawLongPeriodicError (d * c) Y P J ≤
      d ^ (7 + η) * ((c * Y * P) ^ η * rawLongPeriodicError c Y P J) := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hde : d ^ η * (d ^ 7 : ℝ) = d ^ (7 + η) := by
    rw [← Real.rpow_ofNat d 7, ← Real.rpow_add hd0]
    congr 1
    ring
  calc
    _ ≤ (d * c * Y * P) ^ η * (d ^ 7 * rawLongPeriodicError c Y P J) :=
      mul_le_mul_of_nonneg_left
        (rawLongPeriodicError_mul_period_le hd hc hY hP hJ) (by positivity)
    _ = (d ^ η * d ^ 7) * ((c * Y * P) ^ η * rawLongPeriodicError c Y P J) := by
      rw [show d * c * Y * P = d * (c * Y * P) by ring,
        Real.mul_rpow hd0.le (by positivity)]
      ring
    _ = _ := by rw [hde]

/-- Uniform head summation after enlarging the literal period by d. -/
theorem expanded_period_head_sum_bound (k : ℕ) {η δ : ℝ}
    (hη : 0 ≤ η) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d Y N J S : ℝ,
      1 ≤ d → 0 ≤ Y → 0 ≤ N → 0 ≤ J → 0 < S → ∀ H : Finset ℕ,
      (∀ h ∈ H, 0 < h ∧ squarefreePart h = 1 ∧ (h : ℝ) ≤ S) →
      (∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        (d * (formalCoefficientPeriodNat h : ℝ) * Y * (N / (h : ℝ))) ^ η *
        rawLongPeriodicError (d * (formalCoefficientPeriodNat h : ℝ)) Y (N / (h : ℝ)) J) ≤
          C * d ^ (7 + η) * (Y * N) ^ η * S ^ δ * terms Y N J S := by
  obtain ⟨C, hC, hsum⟩ := error_head_sum_bound k hδ
  refine ⟨C * PolynomialFullHead.periodConstant ^ η,
    mul_pos hC (Real.rpow_pos_of_pos PolynomialFullHead.periodConstant_pos _), ?_⟩
  intro d Y N J S hd hY hN hJ hS H hH
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  let E := PolynomialFullHead.periodConstant ^ η * (Y * N) ^ η
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact mul_nonneg (Real.rpow_nonneg PolynomialFullHead.periodConstant_pos.le _)
      (Real.rpow_nonneg (mul_nonneg hY hN) _)
  have hpoint (h : ℕ) (hh : h ∈ H) :
      ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        (d * (formalCoefficientPeriodNat h : ℝ) * Y * (N / (h : ℝ))) ^ η *
        rawLongPeriodicError (d * (formalCoefficientPeriodNat h : ℝ)) Y (N / (h : ℝ)) J ≤
      (d ^ (7 + η) * E) * (((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        rawLongPeriodicError (formalCoefficientPeriodNat h) Y (N / (h : ℝ)) J) := by
    have hP : 0 ≤ N / (h : ℝ) := div_nonneg hN (Nat.cast_nonneg h)
    have herr := rawLongPeriodicError_nonneg (Nat.cast_nonneg (formalCoefficientPeriodNat h)) hY hP hJ
    have hstep := mul_le_mul_of_nonneg_left
      (expanded_period_error_le (η := η) hd
        (Nat.cast_nonneg (formalCoefficientPeriodNat h)) hY hP hJ)
      (show 0 ≤ (h.divisors.card : ℝ) ^ k / Real.sqrt h by positivity)
    have hperiod := LongPeriodLoss.period_height_length_rpow_le (hH h hh).1 hY hN hη
    have hstep₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hperiod herr)
      (show 0 ≤ ((h.divisors.card : ℝ) ^ k / Real.sqrt h) * d ^ (7 + η) by positivity)
    calc
      _ ≤ ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
          (d ^ (7 + η) * (((formalCoefficientPeriodNat h : ℝ) * Y * (N / (h : ℝ))) ^ η *
            rawLongPeriodicError (formalCoefficientPeriodNat h) Y (N / (h : ℝ)) J)) := by
        convert hstep using 1 <;> ring
      _ ≤ _ := by dsimp only [E] at *; convert hstep₂ using 1 <;> ring
  calc
    _ ≤ (d ^ (7 + η) * E) * ∑ h ∈ H, ((h.divisors.card : ℝ) ^ k / Real.sqrt h) *
        rawLongPeriodicError (formalCoefficientPeriodNat h) Y (N / (h : ℝ)) J := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpoint
    _ ≤ (d ^ (7 + η) * E) * (C * S ^ δ * terms Y N J S) :=
      mul_le_mul_of_nonneg_left (hsum Y N J S hY hN hJ hS H hH) (by positivity)
    _ = _ := by dsimp only [E]; ring

#print axioms periodExponent_le_seven
#print axioms rawLongPeriodicError_mul_period_le
#print axioms expanded_period_error_le
#print axioms expanded_period_head_sum_bound

end LongHead

end EllipticFirstMoment
