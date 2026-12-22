import EllipticFirstMoment.ActualDeletedDualBound
import EllipticFirstMoment.CovarianceHybrid

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace EllipticFirstMoment

namespace LogUpperScales

theorem scaled_power_term {X v A a b : ℝ} (hX : 0 < X) (hv : 0 < v)
    (n : ℕ) :
    (A * X ^ a / v ^ 10) ^ n * (X / v ^ 12) ^ b =
      A ^ n * X ^ (a * n + b) * v ^ (-(10 * n) - 12 * b) := by
  have hfirst : (A * X ^ a / v ^ 10) ^ n =
      A ^ n * X ^ (a * n) * v ^ (-(10 * (n : ℝ))) := by
    rw [div_pow, mul_pow, ← Real.rpow_mul_natCast hX.le, ← pow_mul,
      ← Real.rpow_natCast v (10 * n), div_eq_mul_inv, ← Real.rpow_neg hv.le]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [hfirst, ActualDeletedDualBound.scaled_div_rpow hX.le hv 12 b]
  calc
    _ = A ^ n * (X ^ (a * n) * X ^ b) *
        (v ^ (-(10 * (n : ℝ))) * v ^ (-((12 : ℝ) * b))) := by ring
    _ = _ := by rw [← Real.rpow_add hX, ← Real.rpow_add hv]; rfl

theorem scaled_term_le {X v A M b : ℝ} (hX : 1 ≤ X) (hv : 1 ≤ v)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hbound : M ≤ A * X ^ (1 / 3 - 3 / 4000 : ℝ) / v ^ 10)
    (n : ℕ) (hexp : (1 / 3 - 3 / 4000 : ℝ) * n + b ≤ -(3 / 4000 : ℝ))
    (hvexp : -(10 * (n : ℝ)) - 12 * b ≤ 0) :
    M ^ n * (X / v ^ 12) ^ b ≤ A ^ n * X ^ (-(3 / 4000 : ℝ)) := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  calc
    _ ≤ (A * X ^ (1 / 3 - 3 / 4000 : ℝ) / v ^ 10) ^ n * (X / v ^ 12) ^ b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hbound n) (by positivity)
    _ = A ^ n * X ^ ((1 / 3 - 3 / 4000 : ℝ) * n + b) *
        v ^ (-(10 * n) - 12 * b) := scaled_power_term hX0 hv0 n
    _ ≤ (A ^ n * X ^ (-(3 / 4000 : ℝ))) * 1 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hexp)
          (pow_nonneg hA n))
        (Real.rpow_le_one_of_one_le_of_nonpos hv hvexp) (by positivity) (by positivity)
    _ = _ := mul_one _

theorem shape_le {X v A M : ℝ} (hX : 1 ≤ X) (hv : 1 ≤ v)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hbound : M ≤ A * X ^ (1 / 3 - 3 / 4000 : ℝ) / v ^ 10) :
    CovarianceFamily.heightShape (X / v ^ 12) M ≤
      (A + A ^ 2 + A ^ 3) * X ^ (-(3 / 4000 : ℝ)) := by
  have h₁ := scaled_term_le hX hv hA hM hbound 1
    (b := -(1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := scaled_term_le hX hv hA hM hbound 2
    (b := -(2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h₃ := scaled_term_le hX hv hA hM hbound 3
    (b := -(7 / 6 : ℝ)) (by norm_num) (by norm_num)
  simpa only [CovarianceFamily.heightShape, pow_one, add_mul] using
    add_le_add (add_le_add h₁ h₂) h₃

/-- All three completion errors are bounded uniformly in the scaling
integer. The positive small power is applied only to these errors. -/
theorem error_uniform {X v A B M : ℝ} (hX : 1 ≤ X) (hv : 1 ≤ v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hbound : M ≤ A * X ^ (1 / 3 - 3 / 4000 : ℝ) / v ^ 10)
    (hproduct : X / v ^ 12 * M ≤ B * X ^ 2) :
    (X / v ^ 12 * M) ^ (1 / 10000 : ℝ) *
      CovarianceFamily.heightShape (X / v ^ 12) M ≤
      B ^ (1 / 10000 : ℝ) * (A + A ^ 2 + A ^ 3) := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hp : (X / v ^ 12 * M) ^ (1 / 10000 : ℝ) ≤
      B ^ (1 / 10000 : ℝ) * X ^ (2 / 10000 : ℝ) := by
    calc
      _ ≤ (B * X ^ 2) ^ (1 / 10000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hproduct (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hB (sq_nonneg X), ← Real.rpow_natCast_mul hX0.le]
        norm_num
  have hshape := shape_le hX hv hA hM hbound
  calc
    _ ≤ (B ^ (1 / 10000 : ℝ) * X ^ (2 / 10000 : ℝ)) *
        ((A + A ^ 2 + A ^ 3) * X ^ (-(3 / 4000 : ℝ))) :=
      mul_le_mul hp hshape (CovarianceFamily.heightShape_nonneg (by positivity) hM) (by positivity)
    _ = (B ^ (1 / 10000 : ℝ) * (A + A ^ 2 + A ^ 3)) *
        X ^ (2 / 10000 - 3 / 4000 : ℝ) := by
      rw [show (2 / 10000 - 3 / 4000 : ℝ) = 2 / 10000 + -(3 / 4000) by ring,
        Real.rpow_add hX0]
      ring
    _ ≤ (B ^ (1 / 10000 : ℝ) * (A + A ^ 2 + A ^ 3)) * 1 :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num)) (by positivity)
    _ = _ := mul_one _

theorem product_le {X v A M : ℝ} (hX : 1 ≤ X) (hv : 1 ≤ v)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hbound : M ≤ A * X ^ (1 / 3 - 3 / 4000 : ℝ) / v ^ 10) :
    X / v ^ 12 * M ≤ A * X ^ 2 := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hxscale : X / v ^ 12 ≤ X := div_le_self hX0.le (one_le_pow₀ hv)
  have hm : M ≤ A * X ^ (1 / 3 - 3 / 4000 : ℝ) :=
    hbound.trans (div_le_self (by positivity) (one_le_pow₀ hv))
  calc
    _ ≤ X * (A * X ^ (1 / 3 - 3 / 4000 : ℝ)) :=
      mul_le_mul hxscale hm hM hX0.le
    _ = A * X ^ (1 + (1 / 3 - 3 / 4000) : ℝ) := by
      rw [Real.rpow_add hX0, Real.rpow_one]; ring
    _ ≤ A * X ^ (2 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by norm_num)) hA
    _ = _ := by rw [Real.rpow_ofNat]

#print axioms scaled_power_term
#print axioms scaled_term_le
#print axioms shape_le
#print axioms error_uniform
#print axioms product_le

end LogUpperScales
end EllipticFirstMoment
