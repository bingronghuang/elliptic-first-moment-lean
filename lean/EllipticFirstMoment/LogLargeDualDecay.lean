import EllipticFirstMoment.LogLowerParameters
import EllipticFirstMoment.LogUpperLoss

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! Numerical decay of the two remaining actual dual bounds. No new
classical input and no assumption about an elliptic moment is introduced. -/

namespace EllipticFirstMoment

theorem logUpperLoss_le_six {H : ℝ} (hH : 2 ≤ H)
    (hl : 1 ≤ Real.log (Real.log H)) :
    logUpperLoss H ≤ 6 * Real.sqrt (Real.log H) * Real.log (Real.log H) := by
  have hs : Real.sqrt 2 ≤ (2 : ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hb := logUpperLoss_le_displayed hH hl
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : 3 * Real.sqrt 2 ≤ (6 : ℝ))
      (Real.sqrt_nonneg _)) (by linarith : 0 ≤ Real.log (Real.log H)))

theorem log_large_conductor_main_relative_bound {H δ : ℝ}
    (hH : 2 ≤ H) (hl : 1 ≤ Real.log (Real.log H)) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    logUpperLoss H * Real.sqrt
      ((1 + Real.log ((Real.log H) ^ (1 + δ))) ^ 3 / (Real.log H) ^ (1 + δ)) ≤
      36 * (Real.log H) ^ (-δ / 2) * (Real.log (Real.log H)) ^ (7 / 2 : ℝ) := by
  have hL : 0 < Real.log H := Real.log_pos (by linarith)
  have hlpos : 0 < Real.log (Real.log H) := zero_lt_one.trans_le hl
  have hα : 0 < 1 + δ := by linarith
  have hlogT : Real.log ((Real.log H) ^ (1 + δ)) =
      (1 + δ) * Real.log (Real.log H) := Real.log_rpow hL _
  have hB0 : 0 ≤ 1 + Real.log ((Real.log H) ^ (1 + δ)) := by rw [hlogT]; positivity
  have hB : 1 + Real.log ((Real.log H) ^ (1 + δ)) ≤ 3 * Real.log (Real.log H) := by
    rw [hlogT]
    have hm := mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 2) hlpos.le
    linarith only [hm, hl]
  have hnum : (1 + Real.log ((Real.log H) ^ (1 + δ))) ^ (3 : ℕ) ≤
      27 * (Real.log (Real.log H)) ^ (3 : ℕ) :=
    (pow_le_pow_left₀ hB0 hB 3).trans_eq (by ring)
  have hpL : ((Real.log H) ^ (-((1 + δ) / 2))) ^ (2 : ℕ) =
      (Real.log H) ^ (-(1 + δ)) := by
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    norm_num <;> ring
  have hpl : ((Real.log (Real.log H)) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
      (Real.log (Real.log H)) ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast hlpos.le]
    norm_num
  have hsqrt : Real.sqrt
      ((1 + Real.log ((Real.log H) ^ (1 + δ))) ^ 3 / (Real.log H) ^ (1 + δ)) ≤
      6 * (Real.log (Real.log H)) ^ (3 / 2 : ℝ) * (Real.log H) ^ (-((1 + δ) / 2)) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      _ ≤ (27 * (Real.log (Real.log H)) ^ (3 : ℕ)) / (Real.log H) ^ (1 + δ) :=
        div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hL.le _)
      _ ≤ (36 * (Real.log (Real.log H)) ^ (3 : ℕ)) / (Real.log H) ^ (1 + δ) := by
        apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
        nlinarith only [pow_nonneg hlpos.le 3]
      _ = (6 * (Real.log (Real.log H)) ^ (3 / 2 : ℝ) *
          (Real.log H) ^ (-((1 + δ) / 2))) ^ (2 : ℕ) := by
        rw [mul_pow, mul_pow, hpL, hpl, Real.rpow_neg hL.le, div_eq_mul_inv]
        ring
  have hiL : Real.sqrt (Real.log H) * (Real.log H) ^ (-((1 + δ) / 2)) =
      (Real.log H) ^ (-δ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL]
    congr 1
    ring
  have hil : Real.log (Real.log H) * (Real.log (Real.log H)) ^ (3 / 2 : ℝ) =
      (Real.log (Real.log H)) ^ (5 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (Real.log (Real.log H))]
    rw [← Real.rpow_add hlpos]
    norm_num
  calc
    _ ≤ (6 * Real.sqrt (Real.log H) * Real.log (Real.log H)) *
        (6 * (Real.log (Real.log H)) ^ (3 / 2 : ℝ) * (Real.log H) ^ (-((1 + δ) / 2))) :=
      mul_le_mul (logUpperLoss_le_six hH hl) hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = 36 * (Real.sqrt (Real.log H) * (Real.log H) ^ (-((1 + δ) / 2))) *
        (Real.log (Real.log H) * (Real.log (Real.log H)) ^ (3 / 2 : ℝ)) := by ring
    _ = 36 * (Real.log H) ^ (-δ / 2) * (Real.log (Real.log H)) ^ (5 / 2 : ℝ) := by rw [hiL, hil]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (5 / 2 : ℝ) ≤ 7 / 2)) (by positivity)

theorem log_large_conductor_height_relative_bound {H : ℝ}
    (hH : 2 ≤ H) (hl : 1 ≤ Real.log (Real.log H)) (hL : 1 ≤ Real.log H) :
    logUpperLoss H * (H ^ (-(1 / 12 : ℝ)) * (1 + Real.log H) ^ 2) ≤
      24 * (Real.log H) ^ (5 / 2 : ℝ) * Real.log (Real.log H) * H ^ (-(1 / 12 : ℝ)) := by
  have hLpos : 0 < Real.log H := zero_lt_one.trans_le hL
  have hlpos : 0 < Real.log (Real.log H) := zero_lt_one.trans_le hl
  have hsq : (1 + Real.log H) ^ (2 : ℕ) ≤ 4 * (Real.log H) ^ (2 : ℕ) :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.log H)
      (by linarith : 1 + Real.log H ≤ 2 * Real.log H) 2).trans_eq (by ring)
  have hi : Real.sqrt (Real.log H) * (Real.log H) ^ (2 : ℕ) =
      (Real.log H) ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hLpos]
    norm_num
  calc
    _ ≤ (6 * Real.sqrt (Real.log H) * Real.log (Real.log H)) *
        (H ^ (-(1 / 12 : ℝ)) * (4 * (Real.log H) ^ (2 : ℕ))) :=
      mul_le_mul (logUpperLoss_le_six hH hl)
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity) (by positivity)
    _ = 24 * (Real.sqrt (Real.log H) * (Real.log H) ^ (2 : ℕ)) *
        Real.log (Real.log H) * H ^ (-(1 / 12 : ℝ)) := by ring
    _ = _ := by rw [hi]

theorem log_large_scaling_relative_bound {H δ : ℝ}
    (hH : 2 ≤ H) (hl : 1 ≤ Real.log (Real.log H)) (hL : 1 ≤ Real.log H) (hδ : 0 ≤ δ) :
    logUpperLoss H * ((Real.log H) ^ (11 / 18 + δ / 2)) ^ (-9 : ℝ) ≤
      6 * (Real.log H) ^ (-(1 : ℝ)) * (Real.log (Real.log H)) ^ (7 / 2 : ℝ) := by
  have hLpos : 0 < Real.log H := zero_lt_one.trans_le hL
  have hlpos : 0 < Real.log (Real.log H) := zero_lt_one.trans_le hl
  have hi : Real.sqrt (Real.log H) * ((Real.log H) ^ (11 / 18 + δ / 2)) ^ (-9 : ℝ) =
      (Real.log H) ^ (-5 - 9 * δ / 2) := by
    simpa only [Real.sqrt_eq_rpow] using LogLowerParameters.dual_tail_balance (δ := δ) hLpos
  have he : (Real.log H) ^ (-5 - 9 * δ / 2) ≤ (Real.log H) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hel : Real.log (Real.log H) ≤ (Real.log (Real.log H)) ^ (7 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1 : ℝ) ≤ 7 / 2)
  calc
    _ ≤ (6 * Real.sqrt (Real.log H) * Real.log (Real.log H)) *
        ((Real.log H) ^ (11 / 18 + δ / 2)) ^ (-9 : ℝ) :=
      mul_le_mul_of_nonneg_right (logUpperLoss_le_six hH hl) (by positivity)
    _ = 6 * (Real.sqrt (Real.log H) * ((Real.log H) ^ (11 / 18 + δ / 2)) ^ (-9 : ℝ)) *
        Real.log (Real.log H) := by ring
    _ = 6 * (Real.log H) ^ (-5 - 9 * δ / 2) * Real.log (Real.log H) := by rw [hi]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hel hlpos.le (by positivity)

/-- Eventual ranges for the two real logarithms, stated once for the
numerical applications below. -/
theorem dual_log_ranges_eventually :
    ∃ H₀ : ℝ, 3 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      2 ≤ H ∧ 1 ≤ Real.log H ∧ 1 ≤ Real.log (Real.log H) := by
  refine ⟨max 3 (Real.exp (Real.exp 1)), le_max_left _ _, ?_⟩
  intro H hH
  have hH3 : 3 ≤ H := (le_max_left _ _).trans hH
  have hHp : 0 < H := by linarith
  have hL : Real.exp 1 ≤ Real.log H :=
    (Real.le_log_iff_exp_le hHp).mpr ((le_max_right _ _).trans hH)
  have hL1 : 1 ≤ Real.log H := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  refine ⟨by linarith, hL1, ?_⟩
  exact (Real.le_log_iff_exp_le (zero_lt_one.trans_le hL1)).mpr hL

theorem log_large_conductor_error_eventually_le {δ C ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 < C) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 3 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      C * (logUpperLoss H *
        (Real.sqrt ((1 + Real.log ((Real.log H) ^ (1 + δ))) ^ 3 / (Real.log H) ^ (1 + δ)) +
          H ^ (-(1 / 12 : ℝ)) * (1 + Real.log H) ^ 2) + H ^ (-(1 : ℝ))) ≤ ε := by
  obtain ⟨H₁, hH₁, hrange⟩ := dual_log_ranges_eventually
  obtain ⟨H₂, hH₂, hmain⟩ := LogLowerParameters.relative_log_error_eventually_le
    hδ (by positivity : 0 < ε / (108 * C))
  obtain ⟨H₃, hH₃, hheight⟩ := LogLowerParameters.iterated_log_height_error_eventually_le
    (5 / 2) 1 (by norm_num) (c := 1 / 12) (C := 24 * C)
    (by norm_num) (by positivity) (by positivity : 0 < ε / 3)
  obtain ⟨H₄, hH₄, htail⟩ := log_power_mul_rpow_neg_eventually_le 0
    (c := 1) (C := C) (by norm_num) hC (by positivity : 0 < ε / 3)
  refine ⟨max H₁ (max H₂ (max H₃ H₄)), hH₁.trans (le_max_left _ _), ?_⟩
  intro H hH
  have h₁ : H₁ ≤ H := (le_max_left _ _).trans hH
  have hb := (le_max_right _ _).trans hH
  have h₂ : H₂ ≤ H := (le_max_left _ _).trans hb
  have hb' := (le_max_right _ _).trans hb
  have h₃ : H₃ ≤ H := (le_max_left _ _).trans hb'
  have h₄ : H₄ ≤ H := (le_max_right _ _).trans hb'
  obtain ⟨hH2, hL, hl⟩ := hrange H h₁
  have hm := mul_le_mul_of_nonneg_left
    (log_large_conductor_main_relative_bound hH2 hl hδ.le hδ1) hC.le
  have hs := mul_le_mul_of_nonneg_left (hmain H h₂) (by positivity : 0 ≤ 36 * C)
  have hcancel : (36 * C) * (ε / (108 * C)) = ε / 3 := by field_simp [hC.ne'] <;> ring
  rw [hcancel] at hs
  have hh := mul_le_mul_of_nonneg_left (log_large_conductor_height_relative_bound hH2 hl hL) hC.le
  have hh' := hheight H h₃
  simp only [Real.rpow_one] at hh'
  have ht : C * H ^ (-(1 : ℝ)) ≤ ε / 3 := by
    simpa only [Real.rpow_zero, mul_one] using htail H h₄
  nlinarith only [hm, hs, hh, hh', ht]

theorem log_large_scaling_error_eventually_le {δ C ε : ℝ}
    (hδ : 0 ≤ δ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 3 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      C * logUpperLoss H * ((Real.log H) ^ (11 / 18 + δ / 2)) ^ (-9 : ℝ) ≤ ε := by
  obtain ⟨H₁, hH₁, hrange⟩ := dual_log_ranges_eventually
  obtain ⟨H₂, hH₂, hsmall⟩ := LogLowerParameters.relative_log_error_eventually_le
    (δ := 2) (by norm_num) (by positivity : 0 < ε / (6 * C))
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), ?_⟩
  intro H hH
  obtain ⟨hH2, hL, hl⟩ := hrange H ((le_max_left _ _).trans hH)
  have hb := mul_le_mul_of_nonneg_left (log_large_scaling_relative_bound hH2 hl hL hδ) hC.le
  have hs : (Real.log H) ^ (-(1 : ℝ)) * (Real.log (Real.log H)) ^ (7 / 2 : ℝ) ≤
      ε / (6 * C) := by
    convert hsmall H ((le_max_right _ _).trans hH) using 1 <;> norm_num
  calc
    _ ≤ (6 * C) * ((Real.log H) ^ (-(1 : ℝ)) * (Real.log (Real.log H)) ^ (7 / 2 : ℝ)) :=
      by convert hb using 1 <;> ring
    _ ≤ (6 * C) * (ε / (6 * C)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ε := by field_simp [hC.ne']

#print axioms logUpperLoss_le_six
#print axioms log_large_conductor_main_relative_bound
#print axioms log_large_conductor_height_relative_bound
#print axioms log_large_scaling_relative_bound
#print axioms dual_log_ranges_eventually
#print axioms log_large_conductor_error_eventually_le
#print axioms log_large_scaling_error_eventually_le

end EllipticFirstMoment
