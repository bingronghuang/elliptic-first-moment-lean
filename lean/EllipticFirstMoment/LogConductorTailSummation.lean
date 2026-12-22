import EllipticFirstMoment.LogConductorTailScaled
import EllipticFirstMoment.LogDeletionSeries
import EllipticFirstMoment.ActualLargeConductorScaling

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem log_tail_sqrt_product_le {Y T : ℝ} (hY : 1 ≤ Y) (hT : 1 ≤ T) :
    Real.sqrt (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
      Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) * Y ^ (5 / 12 : ℝ) ≤
      Y ^ (5 / 6 : ℝ) * Real.sqrt ((1 + Real.log T) ^ 3 / T) +
        Y ^ (3 / 4 : ℝ) * (1 + Real.log Y) ^ 2 := by
  have hYpos : 0 < Y := by linarith
  have hlogT := Real.log_nonneg hT
  have hY2 : (Y ^ (5 / 12 : ℝ)) ^ (2 : ℕ) = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_mul_natCast hYpos.le]
    norm_num
  have hY3 : (Y ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = Y ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hYpos.le]
    norm_num
  have hroot : Real.sqrt (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
      Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) ≤
      Y ^ (5 / 12 : ℝ) * Real.sqrt ((1 + Real.log T) ^ 3 / T) +
        Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) ^ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, mul_pow, mul_pow, hY2, hY3,
      Real.sq_sqrt (by positivity : 0 ≤ (1 + Real.log T) ^ 3 / T)]
    have hp : 0 ≤ (Y ^ (5 / 12 : ℝ) * Real.sqrt ((1 + Real.log T) ^ 3 / T)) *
        (Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) ^ 2) := by positivity
    apply sub_nonneg.mp
    convert mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp using 1 <;> ring
  have h56 : Y ^ (5 / 12 : ℝ) * Y ^ (5 / 12 : ℝ) = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hYpos]
    congr 1 <;> norm_num
  have h34 : Y ^ (1 / 3 : ℝ) * Y ^ (5 / 12 : ℝ) = Y ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hYpos]
    congr 1 <;> norm_num
  calc
    _ ≤ (Y ^ (5 / 12 : ℝ) * Real.sqrt ((1 + Real.log T) ^ 3 / T) +
        Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) ^ 2) * Y ^ (5 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = (Y ^ (5 / 12 : ℝ) * Y ^ (5 / 12 : ℝ)) *
        Real.sqrt ((1 + Real.log T) ^ 3 / T) +
        (Y ^ (1 / 3 : ℝ) * Y ^ (5 / 12 : ℝ)) * (1 + Real.log Y) ^ 2 := by ring
    _ = _ := by rw [h56, h34]

theorem log_scaled_tail_sqrt_le {H T r : ℝ}
    (hH : 0 < H) (hT : 1 ≤ T) (hr : 1 ≤ r) (hY : 1 ≤ H / r ^ 12) :
    Real.sqrt ((H / r ^ 12) ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
      (H / r ^ 12) ^ (2 / 3 : ℝ) * (1 + Real.log (H / r ^ 12)) ^ 4) *
      (H / r ^ 12) ^ (5 / 12 : ℝ) ≤
      (H ^ (5 / 6 : ℝ) *
        (Real.sqrt ((1 + Real.log T) ^ 3 / T) + H ^ (-(1 / 12 : ℝ)) * (1 + Real.log H) ^ 2)) *
        r ^ (-9 : ℝ) := by
  have hrpos : 0 < r := by linarith
  have hYpos : 0 < H / r ^ 12 := by positivity
  have hYH : H / r ^ 12 ≤ H := div_le_self hH.le (one_le_pow₀ hr)
  have hlogY := Real.log_nonneg hY
  have hlogH := Real.log_nonneg (hY.trans hYH)
  have hlog : (1 + Real.log (H / r ^ 12)) ^ 2 ≤ (1 + Real.log H) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (add_le_add (le_refl 1) (Real.log_le_log hYpos hYH)) 2
  have h56 : (H / r ^ 12) ^ (5 / 6 : ℝ) = H ^ (5 / 6 : ℝ) * r ^ (-10 : ℝ) := by
    convert ActualDeletedDualBound.scaled_div_rpow hH.le hrpos 12 (5 / 6 : ℝ) using 1 <;> norm_num
  have h34 : (H / r ^ 12) ^ (3 / 4 : ℝ) = H ^ (3 / 4 : ℝ) * r ^ (-9 : ℝ) := by
    convert ActualDeletedDualBound.scaled_div_rpow hH.le hrpos 12 (3 / 4 : ℝ) using 1 <;> norm_num
  have hp : r ^ (-10 : ℝ) ≤ r ^ (-9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hHp : H ^ (3 / 4 : ℝ) = H ^ (5 / 6 : ℝ) * H ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hH]
    congr 1 <;> norm_num
  apply (log_tail_sqrt_product_le hY hT).trans
  rw [h56, h34]
  calc
    _ ≤ (H ^ (5 / 6 : ℝ) * r ^ (-9 : ℝ)) * Real.sqrt ((1 + Real.log T) ^ 3 / T) +
        (H ^ (3 / 4 : ℝ) * r ^ (-9 : ℝ)) * (1 + Real.log H) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
        (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = _ := by rw [hHp]; ring

theorem log_scaled_tail_sqrt_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ H T : ℝ, 0 < H → 1 ≤ T → ∀ J : Finset ℕ,
      (∀ v ∈ J, 0 < v ∧ 1 ≤ H / (v : ℝ) ^ 12) →
      (∑ v ∈ J, deletionWeightProduct v *
        (Real.sqrt ((H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
          (H / (v : ℝ) ^ 12) ^ (2 / 3 : ℝ) * (1 + Real.log (H / (v : ℝ) ^ 12)) ^ 4) *
          (H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ))) ≤
        C * H ^ (5 / 6 : ℝ) *
          (Real.sqrt ((1 + Real.log T) ^ 3 / T) +
            H ^ (-(1 / 12 : ℝ)) * (1 + Real.log H) ^ 2) := by
  obtain ⟨C, hC, hseries⟩ := deletionWeightProduct_rpow_sum_bound (s := 9) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro H T hH hT J hJ
  let B := H ^ (5 / 6 : ℝ) *
    (Real.sqrt ((1 + Real.log T) ^ 3 / T) + H ^ (-(1 / 12 : ℝ)) * (1 + Real.log H) ^ 2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  calc
    _ ≤ ∑ v ∈ J, deletionWeightProduct v * (B * (v : ℝ) ^ (-9 : ℝ)) := by
      apply Finset.sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_left
        (log_scaled_tail_sqrt_le hH hT (by exact_mod_cast (hJ v hv).1) (hJ v hv).2)
        (deletionWeightProduct_nonneg v)
    _ = B * ∑ v ∈ J, deletionWeightProduct v * (v : ℝ) ^ (-9 : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ ≤ B * C := mul_le_mul_of_nonneg_left (hseries J (fun v hv => (hJ v hv).1)) hB
    _ = _ := by dsimp only [B]; ring

#print axioms log_tail_sqrt_product_le
#print axioms log_scaled_tail_sqrt_le
#print axioms log_scaled_tail_sqrt_sum_bound

end EllipticFirstMoment
