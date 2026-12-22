import EllipticFirstMoment.LongTwistNontrivialTotal

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The true seven-term and fallback errors at the final long length

The length includes the manuscript's extra 1/100000 used for exponential
truncation. The auxiliary exponents are fixed before the height and twist.
All seven central/axis terms and all six fallback terms are retained.
Source awaiting root-controlled compilation and independent review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

namespace LongMainParameters

noncomputable def lengthExponent : ℝ := 2 / 3 + 1 / 1000 + 1 / 100000
noncomputable def auxiliaryExponent : ℝ := 1 / 100000000

noncomputable def headPower : Fin 7 → ℝ := ![
  2 * lengthExponent + 1 / 400 + 3 / 200 - 17 / 12,
  lengthExponent / 2 + 1 / 400 + 1 / 100 - 5 / 12,
  lengthExponent - 2 / 3 - 1 / 400,
  3 * lengthExponent / 2 - 7 / 6 - 1 / 400,
  3 * lengthExponent / 8 + 17 / 1600 - 13 / 48,
  7 * lengthExponent / 8 + 1 / 64 - 37 / 48,
  lengthExponent / 2 - 1 / 2]

theorem headPower_le (i : Fin 7) : headPower i ≤ -(1 / 800 : ℝ) := by
  fin_cases i <;> norm_num [headPower, lengthExponent]

theorem head_monomial_eq {Y : ℝ} (hY : 0 < Y) (i : Fin 7) :
    LongHead.baseCoefficient Y (Y ^ (1 / 200 : ℝ)) i *
      (Y ^ lengthExponent) ^ LongHead.lengthExponent i *
        (Y ^ (1 / 100 : ℝ)) ^ LongHead.headExponent i = Y ^ headPower i := by
  fin_cases i <;>
    dsimp [LongHead.baseCoefficient, LongHead.lengthExponent, LongHead.headExponent, headPower] <;>
    simp only [Real.sqrt_eq_rpow, one_div, ← Real.rpow_mul hY.le,
      ← Real.rpow_add hY, ← Real.rpow_sub hY, ← Real.rpow_neg hY.le,
      Real.rpow_zero, mul_one, Real.rpow_one] <;>
    norm_num [lengthExponent] <;> ring

theorem head_terms_bound {Y N : ℝ} (hY : 1 ≤ Y) (hN : 0 ≤ N)
    (hNY : N ≤ Y ^ lengthExponent) :
    LongHead.terms Y N (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ)) ≤
      7 * Y ^ (-(1 / 800 : ℝ)) := by
  have hY0 := zero_lt_one.trans_le hY
  calc
    _ ≤ ∑ i : Fin 7, LongHead.baseCoefficient Y (Y ^ (1 / 200 : ℝ)) i *
        (Y ^ lengthExponent) ^ LongHead.lengthExponent i *
          (Y ^ (1 / 100 : ℝ)) ^ LongHead.headExponent i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hN hNY (LongHead.lengthExponent_pos i).le)
          (LongHead.baseCoefficient_nonneg hY0.le (by positivity) i)) (by positivity)
    _ = ∑ i : Fin 7, Y ^ headPower i :=
      Finset.sum_congr rfl (fun i _ => head_monomial_eq hY0 i)
    _ ≤ ∑ _i : Fin 7, Y ^ (-(1 / 800 : ℝ)) := Finset.sum_le_sum
      (fun i _ => Real.rpow_le_rpow_of_exponent_le hY (headPower_le i))
    _ = _ := by simp

theorem fallback_at_length {Y : ℝ} (hY : 0 < Y) :
    LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
      (Y ^ lengthExponent) (Y ^ (1 / 100 : ℝ)) (6 / 25) =
        2 * Y ^ (lengthExponent - 2 / 3 - 6 / 2500) +
          Y ^ (lengthExponent / 2 - 1 / 3 - 6 / 2500) +
          Y ^ (lengthExponent / 2 - 1 / 2) +
          2 * Y ^ (3 * lengthExponent / 2 - 7 / 6) := by
  simp only [LongFallbackHead.fallbackTerms, mul_add, add_mul, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hY.le, ← Real.rpow_mul hY.le, one_div,
    ← Real.rpow_add hY, ← Real.rpow_sub hY, ← Real.rpow_neg hY.le]
  norm_num [lengthExponent] <;> ring

theorem fallback_terms_bound {Y N : ℝ} (hY : 1 ≤ Y) (hN : 0 ≤ N)
    (hNY : N ≤ Y ^ lengthExponent) :
    LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
      N (Y ^ (1 / 100 : ℝ)) (6 / 25) ≤ 6 * Y ^ (-(1 / 800 : ℝ)) := by
  have hY0 := zero_lt_one.trans_le hY
  have hmono : LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
      N (Y ^ (1 / 100 : ℝ)) (6 / 25) ≤
      LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
        (Y ^ lengthExponent) (Y ^ (1 / 100 : ℝ)) (6 / 25) := by
    unfold LongFallbackHead.fallbackTerms
    gcongr
  rw [fallback_at_length hY0] at hmono
  have h₁ : Y ^ (lengthExponent - 2 / 3 - 6 / 2500) ≤ Y ^ (-(1 / 800 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num [lengthExponent])
  have h₂ : Y ^ (lengthExponent / 2 - 1 / 3 - 6 / 2500) ≤ Y ^ (-(1 / 800 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num [lengthExponent])
  have h₃ : Y ^ (lengthExponent / 2 - 1 / 2) ≤ Y ^ (-(1 / 800 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num [lengthExponent])
  have h₄ : Y ^ (3 * lengthExponent / 2 - 7 / 6) ≤ Y ^ (-(1 / 800 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num [lengthExponent])
  linarith

/-- A common elementary bound for the two auxiliary small-power losses. -/
theorem small_power_loss {Y X Z : ℝ} (hY : 1 ≤ Y)
    (hX : 0 ≤ X) (hXY : X ≤ Y ^ (2 : ℕ)) (hZ : 0 ≤ Z) (hZY : Z ≤ Y) :
    X ^ auxiliaryExponent * Z ^ auxiliaryExponent ≤ Y ^ (3 * auxiliaryExponent) := by
  have hY0 := zero_lt_one.trans_le hY
  have heps : 0 ≤ auxiliaryExponent := by norm_num [auxiliaryExponent]
  calc
    _ ≤ (Y ^ (2 : ℕ)) ^ auxiliaryExponent * Y ^ auxiliaryExponent :=
      mul_le_mul (Real.rpow_le_rpow hX hXY heps) (Real.rpow_le_rpow hZ hZY heps)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul hY0.le, ← Real.rpow_add hY0]
      congr 1
      norm_num <;> ring

/-- The actual nontrivial error, including its two independent small
losses and all twist powers, has the required uniform saving. -/
theorem nontrivial_error_bound {Y N d : ℝ}
    (hY : 1 ≤ Y) (hN : 0 ≤ N) (hNY : N ≤ Y ^ lengthExponent) (hd : 1 ≤ d) :
    longTwistedNontrivialError d Y N (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ))
      auxiliaryExponent auxiliaryExponent (6 / 25) ≤
        13 * d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
  have hY0 := zero_lt_one.trans_le hY
  have hd0 := zero_lt_one.trans_le hd
  have hNY' : N ≤ Y := hNY.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY
      (by norm_num [lengthExponent] : lengthExponent ≤ 1))
  have hS : Y ^ (1 / 100 : ℝ) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY
      (by norm_num : (1 / 100 : ℝ) ≤ 1)
  have hYN : Y * N ≤ Y ^ (2 : ℕ) := by nlinarith
  have hNAB : N * Y ^ (1 / 3 : ℝ) * Real.sqrt Y ≤ Y ^ (2 : ℕ) := by
    calc
      _ ≤ Y * Y ^ (1 / 3 : ℝ) * Real.sqrt Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNY' (by positivity)) (by positivity)
      _ = Y ^ (11 / 6 : ℝ) := by
        calc
          _ = Y ^ (1 : ℝ) * Y ^ (1 / 3 : ℝ) * Y ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = _ := by
            rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]
            norm_num
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hL₁ := small_power_loss hY (mul_nonneg hY0.le hN) hYN
    (Real.rpow_nonneg hY0.le (1 / 100)) hS
  have hL₂ := small_power_loss hY (by positivity : 0 ≤ N * Y ^ (1 / 3 : ℝ) * Real.sqrt Y)
    hNAB hN hNY'
  have hd₁ : d ^ (7 + auxiliaryExponent) ≤ d ^ (100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd (by norm_num [auxiliaryExponent])
  have hd₂ : d ^ (3 + auxiliaryExponent) ≤ d ^ (100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd (by norm_num [auxiliaryExponent])
  have hsave : Y ^ (3 * auxiliaryExponent) * Y ^ (-(1 / 800 : ℝ)) ≤
      Y ^ (-(1 / 10000 : ℝ)) := by
    rw [← Real.rpow_add hY0]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num [auxiliaryExponent])
  have h₁ : d ^ (7 + auxiliaryExponent) * (Y * N) ^ auxiliaryExponent *
      (Y ^ (1 / 100 : ℝ)) ^ auxiliaryExponent *
        LongHead.terms Y N (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ)) ≤
      7 * d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
    calc
      _ = (d ^ (7 + auxiliaryExponent) *
          ((Y * N) ^ auxiliaryExponent * (Y ^ (1 / 100 : ℝ)) ^ auxiliaryExponent)) *
            LongHead.terms Y N (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ)) := by ring
      _ ≤ (d ^ (100 : ℝ) * Y ^ (3 * auxiliaryExponent)) * (7 * Y ^ (-(1 / 800 : ℝ))) :=
        mul_le_mul (mul_le_mul hd₁ hL₁ (by positivity) (by positivity))
          (head_terms_bound hY hN hNY)
          (LongHead.terms_nonneg hY0.le hN (by positivity) (by positivity)) (by positivity)
      _ = (7 * d ^ (100 : ℝ)) * (Y ^ (3 * auxiliaryExponent) * Y ^ (-(1 / 800 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsave (by positivity)
  have h₂ : d ^ (3 + auxiliaryExponent) *
      (N * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ auxiliaryExponent * N ^ auxiliaryExponent *
        LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N
          (Y ^ (1 / 100 : ℝ)) (6 / 25) ≤
      6 * d ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
    calc
      _ = (d ^ (3 + auxiliaryExponent) *
          ((N * Y ^ (1 / 3 : ℝ) * Real.sqrt Y) ^ auxiliaryExponent * N ^ auxiliaryExponent)) *
            LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N
              (Y ^ (1 / 100 : ℝ)) (6 / 25) := by ring
      _ ≤ (d ^ (100 : ℝ) * Y ^ (3 * auxiliaryExponent)) * (6 * Y ^ (-(1 / 800 : ℝ))) :=
        mul_le_mul (mul_le_mul hd₂ hL₂ (by positivity) (by positivity))
          (fallback_terms_bound hY hN hNY)
          (LongFallbackHead.fallbackTerms_nonneg (by positivity) (by positivity) hN (by positivity))
          (by positivity)
      _ = (6 * d ^ (100 : ℝ)) * (Y ^ (3 * auxiliaryExponent) * Y ^ (-(1 / 800 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsave (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

#print axioms lengthExponent
#print axioms auxiliaryExponent
#print axioms headPower
#print axioms headPower_le
#print axioms head_monomial_eq
#print axioms head_terms_bound
#print axioms fallback_at_length
#print axioms fallback_terms_bound
#print axioms small_power_loss
#print axioms nontrivial_error_bound

end LongMainParameters

end EllipticFirstMoment
