import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

/-!
# A fixed positive-quadrant weight for the lower bound

The standard smooth bump is centered at (2,2), with inner radius 1/2
and outer radius 1 in the sup norm. Its support lies in (1,3)^2 and
its real integral is positive. This constructs the weight required by
the long mean and lower transfer, without an existence assumption.
Development source awaiting compilation and independent review.
-/

namespace EllipticFirstMoment.LowerPositiveWeight

open MeasureTheory
open scoped SchwartzMap

noncomputable def bump : ContDiffBump ((2, 2) : ℝ × ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def weight : 𝓢(ℝ × ℝ, ℂ) :=
  (show HasCompactSupport (fun z : ℝ × ℝ => bump z • (1 : ℂ)) from
    bump.hasCompactSupport.smul_right).toSchwartzMap
      (bump.contDiff.smul contDiff_const)

theorem weight_apply (z : ℝ × ℝ) : weight z = (bump z : ℂ) := by
  change bump z • (1 : ℂ) = (bump z : ℂ)
  simp only [Complex.real_smul, mul_one]

theorem weight_real (z : ℝ × ℝ) : weight z = ((weight z).re : ℂ) := by
  simp only [weight_apply, Complex.ofReal_re]

theorem weight_nonneg (z : ℝ × ℝ) : 0 ≤ (weight z).re := by
  rw [weight_apply, Complex.ofReal_re]
  exact bump.nonneg

theorem weight_hasCompactSupport : HasCompactSupport (weight : ℝ × ℝ → ℂ) := by
  change HasCompactSupport (fun z : ℝ × ℝ => bump z • (1 : ℂ))
  exact bump.hasCompactSupport.smul_right

theorem weight_one_at_center : weight ((2, 2) : ℝ × ℝ) = 1 := by
  have hone : bump ((2, 2) : ℝ × ℝ) = 1 := by
    apply bump.one_of_mem_closedBall
    norm_num [Metric.mem_closedBall, bump]
  rw [weight_apply, hone, Complex.ofReal_one]

theorem support_in_positive_rectangle (z : ℝ × ℝ) (hz : weight z ≠ 0) :
    1 < z.1 ∧ z.1 < 3 ∧ 1 < z.2 ∧ z.2 < 3 := by
  have hb : bump z ≠ 0 := by
    intro hzero
    apply hz
    rw [weight_apply, hzero, Complex.ofReal_zero]
  have hball : z ∈ Metric.ball ((2, 2) : ℝ × ℝ) bump.rOut := by
    rw [← bump.support_eq]
    exact hb
  have hdist : max |z.1 - 2| |z.2 - 2| < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, bump] using hball
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hdist
  obtain ⟨hal, har⟩ := abs_lt.mp ha
  obtain ⟨hbl, hbr⟩ := abs_lt.mp hb
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem support_first_positive (z : ℝ × ℝ) (hz : weight z ≠ 0) : 0 < z.1 :=
  zero_lt_one.trans (support_in_positive_rectangle z hz).1

theorem real_integral_pos : 0 < ∫ z : ℝ × ℝ, (weight z).re := by
  simp only [weight_apply, Complex.ofReal_re]
  apply bump.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    bump.hasCompactSupport (fun z => bump.nonneg)
  have hone : bump ((2, 2) : ℝ × ℝ) = 1 := by
    apply bump.one_of_mem_closedBall
    norm_num [Metric.mem_closedBall, bump]
  exact hone.trans_ne one_ne_zero

theorem complex_integral_re_pos : 0 < (∫ z : ℝ × ℝ, weight z).re := by
  have heq : (∫ z : ℝ × ℝ, (weight z).re) = (∫ z : ℝ × ℝ, weight z).re :=
    integral_re (weight.continuous.integrable_of_hasCompactSupport weight_hasCompactSupport)
  rw [← heq]
  exact real_integral_pos

#print axioms bump
#print axioms weight
#print axioms weight_apply
#print axioms weight_real
#print axioms weight_nonneg
#print axioms weight_hasCompactSupport
#print axioms weight_one_at_center
#print axioms support_in_positive_rectangle
#print axioms support_first_positive
#print axioms real_integral_pos
#print axioms complex_integral_re_pos

end EllipticFirstMoment.LowerPositiveWeight
