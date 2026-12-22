import EllipticFirstMoment.ActualCovarianceLogLine

set_option autoImplicit false

namespace EllipticFirstMoment

noncomputable def logUpperLoss (X : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 * X)) * (1 + Real.log (Real.log (2 * X)))

theorem logUpper_log_ge_one {X : ℝ} (hX : 2 ≤ X) : 1 ≤ Real.log (2 * X) := by
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [Real.log_four_eq]
    have := Real.log_two_gt_d9
    linarith
  exact hlog4.trans (Real.log_le_log (by norm_num) (by linarith))

theorem logUpperLoss_ge_one {X : ℝ} (hX : 2 ≤ X) : 1 ≤ logUpperLoss X := by
  have hl := logUpper_log_ge_one hX
  have hs : 1 ≤ Real.sqrt (Real.log (2 * X)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hl
  have hj : 1 ≤ 1 + Real.log (Real.log (2 * X)) := by
    have := Real.log_nonneg hl
    linarith
  exact (show (1 : ℝ) ≤ 1 * 1 by norm_num).trans
    (mul_le_mul hs hj (by norm_num) (by positivity))

theorem logUpperLoss_nonneg {X : ℝ} (hX : 2 ≤ X) : 0 ≤ logUpperLoss X :=
  zero_le_one.trans (logUpperLoss_ge_one hX)

/-- The convenient positive logarithmic factor has the displayed
asymptotic size; the extra 2 and 1 are absorbed only at large height. -/
theorem logUpperLoss_le_displayed {X : ℝ} (hX : 2 ≤ X)
    (hll : 1 ≤ Real.log (Real.log X)) :
    logUpperLoss X ≤ (3 * Real.sqrt 2) * Real.sqrt (Real.log X) * Real.log (Real.log X) := by
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hl2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hl : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne']
    linarith
  have hs : Real.sqrt (Real.log (2 * X)) ≤ Real.sqrt 2 * Real.sqrt (Real.log X) := by
    calc
      _ ≤ Real.sqrt (2 * Real.log X) := Real.sqrt_le_sqrt hl
      _ = _ := Real.sqrt_mul (by norm_num) _
  have hl2one : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hj : 1 + Real.log (Real.log (2 * X)) ≤ 3 * Real.log (Real.log X) := by
    have hmono := Real.log_le_log
      (zero_lt_one.trans_le (logUpper_log_ge_one hX)) hl
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlX.ne'] at hmono
    linarith
  have hj0 : 0 ≤ 1 + Real.log (Real.log (2 * X)) := by
    have := Real.log_nonneg (logUpper_log_ge_one hX)
    linarith
  exact (mul_le_mul hs hj hj0 (by positivity)).trans_eq (by ring)

theorem logUpperLoss_eventually_le_displayed :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      logUpperLoss X ≤ (3 * Real.sqrt 2) * Real.sqrt (Real.log X) * Real.log (Real.log X) := by
  refine ⟨max 3 (Real.exp (Real.exp 1)), le_max_left _ _, ?_⟩
  intro X hX
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hexp : Real.exp (Real.exp 1) ≤ X := (le_max_right _ _).trans hX
  have hl : Real.exp 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le (by linarith : 0 < X)).mpr hexp
  have hll : 1 ≤ Real.log (Real.log X) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hl)).mpr hl
  exact logUpperLoss_le_displayed (by linarith) hll

#print axioms logUpper_log_ge_one
#print axioms logUpperLoss_ge_one
#print axioms logUpperLoss_le_displayed
#print axioms logUpperLoss_eventually_le_displayed

end EllipticFirstMoment
