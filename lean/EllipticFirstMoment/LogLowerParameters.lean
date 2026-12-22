import EllipticFirstMoment.LogUnsignedPrimeSum

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace EllipticFirstMoment
namespace LogLowerParameters

theorem delta_range {ε : ℝ} (hε : 0 < ε) :
    0 < min (ε / 10) (1 / 100) ∧
      min (ε / 10) (1 / 100) ≤ 1 / 100 ∧
      (9 / 2 : ℝ) * min (ε / 10) (1 / 100) ≤ ε := by
  refine ⟨lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  have h := min_le_left (ε / 10) (1 / 100 : ℝ)
  linarith only [h, hε]

/-- The optimized central-tail balance fixes the exponent 11/18 in W. -/
theorem central_tail_balance {L δ : ℝ} (hL : 0 < L) :
    (L ^ (1 + δ)) ^ (4 : ℕ) * L ^ (3 / 2 : ℝ) *
      (L ^ (11 / 18 + δ / 2 : ℝ)) ^ (-9 : ℝ) = L ^ (-δ / 2) := by
  rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_mul hL.le,
    ← Real.rpow_add hL, ← Real.rpow_add hL]
  congr 1
  norm_num
  ring

theorem dual_tail_balance {L δ : ℝ} (hL : 0 < L) :
    L ^ (1 / 2 : ℝ) * (L ^ (11 / 18 + δ / 2 : ℝ)) ^ (-9 : ℝ) =
      L ^ (-5 - 9 * δ / 2) := by
  rw [← Real.rpow_mul hL.le, ← Real.rpow_add hL]
  congr 1
  ring

theorem transfer_balance {L δ : ℝ} (hL : 0 < L) :
    L ^ (1 + δ) / (L ^ (11 / 18 + δ / 2 : ℝ) * L) =
      L ^ (-11 / 18 + δ / 2 : ℝ) := by
  calc
    _ = L ^ (1 + δ) / (L ^ (11 / 18 + δ / 2 : ℝ) * L ^ (1 : ℝ)) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add hL, ← Real.rpow_sub hL]
      congr 1
      ring

theorem final_exponent (δ : ℝ) :
    (5 : ℝ) * (1 + δ) + 11 / 18 - δ / 2 = 101 / 18 + 9 * δ / 2 := by ring

/-- The dominant relative errors vanish for every positive delta,
including the logarithm of the logarithmic prime scale. -/
theorem relative_log_error_eventually_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (Real.log Y) ^ (-δ / 2) * (Real.log (Real.log Y)) ^ (7 / 2 : ℝ) ≤ ε := by
  obtain ⟨L₀, hL₀, hb⟩ := log_power_mul_rpow_neg_eventually_le (7 / 2)
    (c := δ / 2) (C := 1) (by positivity) (by norm_num) hε
  refine ⟨max 3 (Real.exp L₀), le_max_left _ _, ?_⟩
  intro Y hY
  have hY3 : 3 ≤ Y := (le_max_left _ _).trans hY
  have hY0 : 0 < Y := (by norm_num : (0 : ℝ) < 3).trans_le hY3
  have hlarge : L₀ ≤ Real.log Y :=
    (Real.le_log_iff_exp_le hY0).mpr ((le_max_right _ _).trans hY)
  simpa only [one_mul, neg_div, mul_comm] using hb (Real.log Y) hlarge

/-- Fixed powers of both logarithms are absorbed by every fixed
negative height power. Constants and thresholds are chosen first. -/
theorem iterated_log_height_error_eventually_le (r s : ℝ) (hs : 0 ≤ s)
    {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      C * (Real.log Y) ^ r * (Real.log (Real.log Y)) ^ s * Y ^ (-c) ≤ ε := by
  obtain ⟨Y₁, hY₁, hb⟩ := log_power_mul_rpow_neg_eventually_le (r + s) hc hC hε
  refine ⟨max (max 3 Y₁) (Real.exp 1), (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro Y hY
  have hY3 : 3 ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
  have hY0 : 0 < Y := (by norm_num : (0 : ℝ) < 3).trans_le hY3
  have hlog1 : 1 ≤ Real.log Y :=
    (Real.le_log_iff_exp_le hY0).mpr ((le_max_right _ _).trans hY)
  have hlog0 : 0 < Real.log Y := zero_lt_one.trans_le hlog1
  have hll0 : 0 ≤ Real.log (Real.log Y) := Real.log_nonneg hlog1
  have hll : Real.log (Real.log Y) ≤ Real.log Y :=
    (Real.log_le_sub_one_of_pos hlog0).trans (sub_le_self _ zero_le_one)
  calc
    _ ≤ C * (Real.log Y) ^ r * (Real.log Y) ^ s * Y ^ (-c) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hll0 hll hs) (by positivity)) (by positivity)
    _ = C * (Real.log Y) ^ (r + s) * Y ^ (-c) := by rw [Real.rpow_add hlog0]; ring
    _ ≤ ε := hb Y (((le_max_right 3 Y₁).trans (le_max_left _ _)).trans hY)

#print axioms delta_range
#print axioms central_tail_balance
#print axioms dual_tail_balance
#print axioms transfer_balance
#print axioms final_exponent
#print axioms relative_log_error_eventually_le
#print axioms iterated_log_height_error_eventually_le

end LogLowerParameters
end EllipticFirstMoment
