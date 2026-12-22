import EllipticFirstMoment.LogDeletionSeries
import EllipticFirstMoment.ActualDeletedDualBound

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The two class-mass powers give respectively v^(-10) and v^(-7).
Both actual deletion-weight series have been proved summable. -/
theorem log_small_class_scaled_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ H P A B Z : ℝ,
      0 < H → 0 ≤ P → 0 ≤ A → 0 ≤ B → 0 ≤ Z →
      ∀ J : Finset ℕ, (∀ v ∈ J, 0 < v) →
      (∑ v ∈ J, deletionWeightProduct v *
        (P * (H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) *
          ((H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) * A +
            (H / (v : ℝ) ^ 12) ^ (1 / 6 : ℝ) * B) +
          Z * (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ))) ≤
        C * H ^ (5 / 6 : ℝ) * (P * (A + H ^ (-(1 / 4 : ℝ)) * B) + Z) := by
  obtain ⟨C₁, hC₁, hsum₁⟩ := deletionWeightProduct_rpow_sum_bound (by norm_num : (1 : ℝ) < 10)
  obtain ⟨C₂, hC₂, hsum₂⟩ := deletionWeightProduct_rpow_sum_bound (by norm_num : (1 : ℝ) < 7)
  let C : ℝ := C₁ + C₂
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro H P A B Z hH hP hA hB hZ J hJ
  have hs₁ : (∑ v ∈ J, deletionWeightProduct v * (v : ℝ) ^ (-(10 : ℝ))) ≤ C :=
    (hsum₁ J hJ).trans (by dsimp only [C]; linarith)
  have hs₂ : (∑ v ∈ J, deletionWeightProduct v * (v : ℝ) ^ (-(7 : ℝ))) ≤ C :=
    (hsum₂ J hJ).trans (by dsimp only [C]; linarith)
  have hpoint (v : ℕ) (hv : v ∈ J) :
      deletionWeightProduct v *
        (P * (H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) *
          ((H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) * A +
            (H / (v : ℝ) ^ 12) ^ (1 / 6 : ℝ) * B) +
          Z * (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ)) =
      H ^ (5 / 6 : ℝ) *
        (P * (A * (deletionWeightProduct v * (v : ℝ) ^ (-(10 : ℝ))) +
          H ^ (-(1 / 4 : ℝ)) * B * (deletionWeightProduct v * (v : ℝ) ^ (-(7 : ℝ)))) +
          Z * (deletionWeightProduct v * (v : ℝ) ^ (-(10 : ℝ)))) := by
    have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (hJ v hv)
    have hY : 0 < H / (v : ℝ) ^ 12 := by positivity
    have h56 : (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ) =
        H ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-(10 : ℝ)) := by
      convert ActualDeletedDualBound.scaled_div_rpow hH.le hvpos 12 (5 / 6 : ℝ) using 1 <;> norm_num
    have h712 : (H / (v : ℝ) ^ 12) ^ (7 / 12 : ℝ) =
        (H ^ (5 / 6 : ℝ) * H ^ (-(1 / 4 : ℝ))) * (v : ℝ) ^ (-(7 : ℝ)) := by
      have h := ActualDeletedDualBound.scaled_div_rpow hH.le hvpos 12 (7 / 12 : ℝ)
      rw [← Real.rpow_add hH]
      convert h using 1 <;> norm_num
    have hp56 : (H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) *
        (H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) =
        H ^ (5 / 6 : ℝ) * (v : ℝ) ^ (-(10 : ℝ)) := by
      rw [← Real.rpow_add hY]
      convert h56 using 1 <;> norm_num
    have hp712 : (H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) *
        (H / (v : ℝ) ^ 12) ^ (1 / 6 : ℝ) =
        (H ^ (5 / 6 : ℝ) * H ^ (-(1 / 4 : ℝ))) * (v : ℝ) ^ (-(7 : ℝ)) := by
      rw [← Real.rpow_add hY]
      convert h712 using 1 <;> norm_num
    calc
      _ = deletionWeightProduct v *
          (P * ((H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) *
            (H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ)) * A +
          P * ((H / (v : ℝ) ^ 12) ^ (5 / 12 : ℝ) *
            (H / (v : ℝ) ^ 12) ^ (1 / 6 : ℝ)) * B +
          Z * (H / (v : ℝ) ^ 12) ^ (5 / 6 : ℝ)) := by ring
      _ = _ := by rw [hp56, hp712, h56]; ring
  calc
    _ = H ^ (5 / 6 : ℝ) *
        (P * (A * (∑ v ∈ J, deletionWeightProduct v * (v : ℝ) ^ (-(10 : ℝ))) +
          H ^ (-(1 / 4 : ℝ)) * B * (∑ v ∈ J, deletionWeightProduct v * (v : ℝ) ^ (-(7 : ℝ)))) +
          Z * (∑ v ∈ J, deletionWeightProduct v * (v : ℝ) ^ (-(10 : ℝ)))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpoint
    _ ≤ H ^ (5 / 6 : ℝ) * (P * (A * C + H ^ (-(1 / 4 : ℝ)) * B * C) + Z * C) :=
      mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hs₁ hA)
              (mul_le_mul_of_nonneg_left hs₂ (by positivity))) hP)
          (mul_le_mul_of_nonneg_left hs₁ hZ)) (by positivity)
    _ = _ := by ring

#print axioms log_small_class_scaled_sum_bound

end EllipticFirstMoment
