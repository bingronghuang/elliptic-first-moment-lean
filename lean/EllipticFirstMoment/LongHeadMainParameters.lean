import EllipticFirstMoment.LongMainParameters
import EllipticFirstMoment.LongCompleteMeanSmoothing

set_option autoImplicit false

/-!
# The powerful-head, Euler smoothing and truncation margins

The two-dimensional row-remainder term d^2*N^(1+eta)/(AB) is explicitly
included. Its saving is ample at the same slightly extended length.
All bounds use the fixed positive auxiliary exponent from LongMainParameters.
Source awaiting root-controlled compilation and independent review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

namespace LongMainParameters

theorem length_power_ratio_bound {Y N a b : ℝ}
    (hY : 1 ≤ Y) (hN : 0 ≤ N) (hNY : N ≤ Y ^ lengthExponent)
    (ha : 0 ≤ a) (hab : lengthExponent * a - b ≤ -(1 / 10000 : ℝ)) :
    N ^ a / Y ^ b ≤ Y ^ (-(1 / 10000 : ℝ)) := by
  have hY0 := zero_lt_one.trans_le hY
  calc
    _ ≤ (Y ^ lengthExponent) ^ a / Y ^ b :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hN hNY ha) (by positivity)
    _ = Y ^ (lengthExponent * a - b) := by
      rw [← Real.rpow_mul hY0.le, ← Real.rpow_sub hY0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY hab

theorem twist_mul_power_bound {d x Y a : ℝ} (hd : 1 ≤ d)
    (hx : 0 ≤ x) (hxY : x ≤ Y ^ (-(1 / 10000 : ℝ))) (ha : a ≤ 100) :
    d ^ a * x ≤ d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) :=
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le hd ha) hxY hx (by positivity)

/-- These are the three small-head completion terms, the convergent row
tail, and the three remaining large-head row/remainder errors. -/
theorem head_main_error_bound {Y N d : ℝ}
    (hY : 1 ≤ Y) (hN : 0 ≤ N) (hNY : N ≤ Y ^ lengthExponent) (hd : 1 ≤ d) :
    (d * (Y ^ (1 / 100 : ℝ)) ^ (1 / 2 + auxiliaryExponent) / Y ^ (1 / 3 : ℝ) +
      d * (Y ^ (1 / 100 : ℝ)) ^ (1 / 2 + auxiliaryExponent) / Real.sqrt Y +
      d ^ (2 : ℕ) * (Y ^ (1 / 100 : ℝ)) ^ (1 + auxiliaryExponent) /
        (Y ^ (1 / 3 : ℝ) * Real.sqrt Y)) +
    ((Y ^ (1 / 100 : ℝ)) ^ (-(1 / 7 : ℝ)) + N ^ auxiliaryExponent / Y ^ (1 / 3 : ℝ) +
      d * N ^ (1 / 2 + auxiliaryExponent) / Real.sqrt Y +
      d ^ (2 : ℕ) * N ^ (1 + auxiliaryExponent) / (Y ^ (1 / 3 : ℝ) * Real.sqrt Y)) ≤
        7 * d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
  have hY0 := zero_lt_one.trans_le hY
  have hd0 := zero_lt_one.trans_le hd
  have hab : Y ^ (1 / 3 : ℝ) * Real.sqrt Y = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    norm_num
  have hsmall (a b : ℝ) (he : (1 / 100 : ℝ) * a - b ≤ -(1 / 10000 : ℝ)) :
      (Y ^ (1 / 100 : ℝ)) ^ a / Y ^ b ≤ Y ^ (-(1 / 10000 : ℝ)) := by
    rw [← Real.rpow_mul hY0.le, ← Real.rpow_sub hY0]
    exact Real.rpow_le_rpow_of_exponent_le hY he
  have h₁ : d * (Y ^ (1 / 100 : ℝ)) ^ (1 / 2 + auxiliaryExponent) / Y ^ (1 / 3 : ℝ) ≤
      d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
    simpa only [Real.rpow_one, mul_div_assoc] using
      twist_mul_power_bound hd (by positivity)
        (hsmall (1 / 2 + auxiliaryExponent) (1 / 3) (by norm_num [auxiliaryExponent]))
        (by norm_num : (1 : ℝ) ≤ 100)
  have h₂ : d * (Y ^ (1 / 100 : ℝ)) ^ (1 / 2 + auxiliaryExponent) / Real.sqrt Y ≤
      d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
    simpa only [Real.rpow_one, mul_div_assoc, Real.sqrt_eq_rpow] using
      twist_mul_power_bound hd (by positivity)
        (hsmall (1 / 2 + auxiliaryExponent) (1 / 2) (by norm_num [auxiliaryExponent]))
        (by norm_num : (1 : ℝ) ≤ 100)
  have h₃ : d ^ (2 : ℕ) * (Y ^ (1 / 100 : ℝ)) ^ (1 + auxiliaryExponent) /
      (Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ≤ d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
    rw [hab]
    simpa only [Real.rpow_two, mul_div_assoc] using
      twist_mul_power_bound hd (by positivity)
        (hsmall (1 + auxiliaryExponent) (5 / 6) (by norm_num [auxiliaryExponent]))
        (by norm_num : (2 : ℝ) ≤ 100)
  have hd100 : 1 ≤ d ^ (100 : ℝ) := Real.one_le_rpow hd (by norm_num)
  have h₄ : (Y ^ (1 / 100 : ℝ)) ^ (-(1 / 7 : ℝ)) ≤
      d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
    have he : (Y ^ (1 / 100 : ℝ)) ^ (-(1 / 7 : ℝ)) ≤ Y ^ (-(1 / 10000 : ℝ)) := by
      rw [← Real.rpow_mul hY0.le]
      exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    exact he.trans (le_mul_of_one_le_left (by positivity) hd100)
  have h₅ : N ^ auxiliaryExponent / Y ^ (1 / 3 : ℝ) ≤
      d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
    exact (length_power_ratio_bound hY hN hNY (by norm_num [auxiliaryExponent])
      (by norm_num [lengthExponent, auxiliaryExponent])).trans
        (le_mul_of_one_le_left (by positivity) hd100)
  have h₆ : d * N ^ (1 / 2 + auxiliaryExponent) / Real.sqrt Y ≤
      d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
    simpa only [Real.rpow_one, mul_div_assoc, Real.sqrt_eq_rpow] using
      twist_mul_power_bound hd (by positivity)
        (length_power_ratio_bound (a := 1 / 2 + auxiliaryExponent) (b := 1 / 2)
          hY hN hNY (by norm_num [auxiliaryExponent]) (by norm_num [lengthExponent, auxiliaryExponent]))
        (by norm_num : (1 : ℝ) ≤ 100)
  have h₇ : d ^ (2 : ℕ) * N ^ (1 + auxiliaryExponent) /
      (Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ≤ d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
    rw [hab]
    simpa only [Real.rpow_two, mul_div_assoc] using
      twist_mul_power_bound hd (by positivity)
        (length_power_ratio_bound (a := 1 + auxiliaryExponent) (b := 5 / 6)
          hY hN hNY (by norm_num [auxiliaryExponent]) (by norm_num [lengthExponent, auxiliaryExponent]))
        (by norm_num : (2 : ℝ) ≤ 100)
  linarith

theorem complete_smoothing_error_bound {Y : ℝ} (hY : 1 ≤ Y) :
    (2 * Real.pi / Y ^ (2 / 3 + 1 / 1000 : ℝ)) ^ (1 / 8 : ℝ) +
      (Y ^ (1 / 100 : ℝ)) ^ (-(1 / 8 : ℝ)) ≤
        ((2 * Real.pi) ^ (1 / 8 : ℝ) + 1) * Y ^ (-(1 / 10000 : ℝ)) := by
  have hY0 := zero_lt_one.trans_le hY
  have h₁ : (2 * Real.pi / Y ^ (2 / 3 + 1 / 1000 : ℝ)) ^ (1 / 8 : ℝ) ≤
      (2 * Real.pi) ^ (1 / 8 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
    rw [Real.div_rpow (by positivity : 0 ≤ 2 * Real.pi) (by positivity),
      ← Real.rpow_mul hY0.le, div_eq_mul_inv, ← Real.rpow_neg hY0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY (by norm_num)) (by positivity)
  have h₂ : (Y ^ (1 / 100 : ℝ)) ^ (-(1 / 8 : ℝ)) ≤ Y ^ (-(1 / 10000 : ℝ)) := by
    rw [← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem exponential_truncation_error_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      (2 * Y ^ (2 / 3 + 1 / 1000 : ℝ)) *
        Real.exp (-(Y ^ lengthExponent) / (2 * Y ^ (2 / 3 + 1 / 1000 : ℝ))) *
          (1 + 2 * Y ^ (2 / 3 + 1 / 1000 : ℝ)) ≤ C * Y ^ (-(1 / 10000 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := height_exponential_tail_arbitrary_power
    (B := (2 / 3 + 1 / 1000 : ℝ)) (ξ := (1 / 100000 : ℝ)) (A := (1 / 10000 : ℝ))
    (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Y hY
  have hY0 := zero_lt_one.trans_le hY
  apply hb Y hY _ _ (Real.rpow_pos_of_pos hY0 _) le_rfl
  rw [← Real.rpow_add hY0]
  exact le_rfl

#print axioms length_power_ratio_bound
#print axioms twist_mul_power_bound
#print axioms head_main_error_bound
#print axioms complete_smoothing_error_bound
#print axioms exponential_truncation_error_bound

end LongMainParameters

end EllipticFirstMoment
