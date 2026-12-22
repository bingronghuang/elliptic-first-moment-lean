import EllipticFirstMoment.LogLowerParameters

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace EllipticFirstMoment
namespace LogLowerParameters

/-- An explicit height choice avoids assuming an inverse to Y(log Y)^a.
It reaches every sufficiently large X, and all logarithms are compared
with fixed constants before the arithmetic lower bound is applied. -/
theorem height_change (L a Y₁ : ℝ) (hL : 1 ≤ L) (ha : 0 ≤ a) (hY₁ : 1 ≤ Y₁) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      let Y := X / (L * (Real.log X) ^ a)
      Y₁ ≤ Y ∧ Y ≤ X ∧ Real.log X ≤ 2 * Real.log Y ∧
        L * Y * (Real.log Y) ^ a ≤ X := by
  obtain ⟨X₁, hX₁, hb⟩ := log_power_mul_rpow_neg_eventually_le a
    (c := 1 / 2) (C := L) (ε := 1) (by norm_num)
    (zero_lt_one.trans_le hL) (by norm_num)
  refine ⟨max (max 3 X₁) (max (Real.exp 1) (Y₁ ^ 2)),
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro X hX
  let Y := X / (L * (Real.log X) ^ a)
  have hX3 : 3 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX0 : 0 < X := (by norm_num : (0 : ℝ) < 3).trans_le hX3
  have hlog1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr
    (((le_max_left _ _).trans (le_max_right _ _)).trans hX)
  have hlog0 : 0 < Real.log X := zero_lt_one.trans_le hlog1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hden0 : 0 < L * (Real.log X) ^ a := by positivity
  have hden1 : 1 ≤ L * (Real.log X) ^ a := by
    simpa only [one_mul] using mul_le_mul hL (Real.one_le_rpow hlog1 ha)
      zero_le_one hL0.le
  have hY0 : 0 < Y := div_pos hX0 hden0
  have hsmall := hb X (((le_max_right _ _).trans (le_max_left _ _)).trans hX)
  have hcancel : X ^ (-(1 / 2 : ℝ)) * X ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hX0]
    norm_num
  have hden : L * (Real.log X) ^ a ≤ X ^ (1 / 2 : ℝ) := by
    calc
      _ = (L * (Real.log X) ^ a * X ^ (-(1 / 2 : ℝ))) * X ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, hcancel, mul_one]
      _ ≤ 1 * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  have hroot : X ^ (1 / 2 : ℝ) ≤ Y := by
    apply (le_div_iff₀ hden0).mpr
    calc
      _ ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ = X := by rw [← Real.rpow_add hX0]; norm_num
  have hlarge : Y₁ ≤ Y := by
    apply le_trans _ hroot
    calc
      Y₁ = (Y₁ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast_mul (zero_le_one.trans hY₁)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hX) (by norm_num)
  have hYX : Y ≤ X := div_le_self hX0.le hden1
  have hlogY := Real.log_le_log (Real.rpow_pos_of_pos hX0 (1 / 2)) hroot
  rw [Real.log_rpow hX0] at hlogY
  refine ⟨hlarge, hYX, by linarith only [hlogY], ?_⟩
  have hlY0 : 0 ≤ Real.log Y := Real.log_nonneg (hY₁.trans hlarge)
  calc
    L * Y * (Real.log Y) ^ a ≤ L * Y * (Real.log X) ^ a :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hlY0 (Real.log_le_log hY0 hYX) ha) (mul_pos hL0 hY0).le
    _ = X := by dsimp [Y]; field_simp [hL0.ne', (Real.rpow_pos_of_pos hlog0 a).ne']

#print axioms height_change

end LogLowerParameters
end EllipticFirstMoment
