import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.MellinInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Vertical integrability of Gamma and the actual inverse Mellin formula
for the exponential weight. The proof uses Euler's Gamma integral and two
recurrences, without an additional unproved Stirling or Mellin inversion input.
This module is checked independently before inclusion in the certified root. -/

namespace EllipticFirstMoment

open MeasureTheory Set

theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

set_option maxHeartbeats 800000 in
theorem Gamma_critical_vertical_continuous {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun t : ℝ => Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hnot (m : ℕ) : (σ : ℂ) + (t : ℂ) * Complex.I ≠ -(m : ℂ) := by
    intro he
    have hre := congrArg Complex.re he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.neg_re, Complex.natCast_re] at hre
    linarith
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact ContinuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
    (x := t) (Complex.continuousAt_Gamma _ hnot) hline.continuousAt

/-- A sufficient polynomial majorant, uniform in t. The explicit factor
Gamma(σ+2)/σ is retained, so the behavior as σ tends to zero is visible. -/
theorem Gamma_vertical_norm_le {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (t : ℝ) :
    ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Real.Gamma (σ + 2) / σ) * (1 + t ^ 2)⁻¹ := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = σ := by simp [s]
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hsre] at this; linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [hsre] at hre
    linarith
  have hbase : 0 < 1 + t ^ 2 := by positivity
  have hn : ‖s‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm]
    norm_num [s, Complex.normSq_apply, pow_two]
  have hn₁ : ‖s + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm]
    norm_num [s, Complex.normSq_apply, pow_two]
  have hσsq : σ ^ 2 ≤ 1 := by nlinarith
  have ha : σ * Real.sqrt (1 + t ^ 2) ≤ ‖s‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hbase.le, hn]
    nlinarith [mul_nonneg (sub_nonneg.mpr hσsq) (sq_nonneg t)]
  have hb : Real.sqrt (1 + t ^ 2) ≤ ‖s + 1‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    rw [Real.sq_sqrt hbase.le, hn₁]
    nlinarith
  have hden : σ * (1 + t ^ 2) ≤ ‖s‖ * ‖s + 1‖ := by
    calc
      _ = (σ * Real.sqrt (1 + t ^ 2)) * Real.sqrt (1 + t ^ 2) := by
        rw [mul_assoc, ← pow_two, Real.sq_sqrt hbase.le]
      _ ≤ _ := mul_le_mul ha hb (Real.sqrt_nonneg _) (norm_nonneg _)
  have hrec : ‖Complex.Gamma (s + 2)‖ =
      (‖s‖ * ‖s + 1‖) * ‖Complex.Gamma s‖ := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one _ hs1,
      Complex.Gamma_add_one _ hs0, norm_mul, norm_mul]
    ring
  have hΓ : ‖Complex.Gamma (s + 2)‖ ≤ Real.Gamma (σ + 2) := by
    simpa [hsre] using norm_Gamma_le_Gamma_re
      (show 0 < (s + 2).re by simp [hsre]; linarith)
  calc
    _ ≤ Real.Gamma (σ + 2) / (σ * (1 + t ^ 2)) := by
      apply (le_div_iff₀ (mul_pos hσ hbase)).mpr
      calc
        _ = (σ * (1 + t ^ 2)) * ‖Complex.Gamma s‖ := by ring
        _ ≤ (‖s‖ * ‖s + 1‖) * ‖Complex.Gamma s‖ :=
          mul_le_mul_of_nonneg_right hden (norm_nonneg _)
        _ = ‖Complex.Gamma (s + 2)‖ := hrec.symm
        _ ≤ _ := hΓ
    _ = _ := by field_simp

theorem Gamma_verticalIntegrable {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    Complex.VerticalIntegrable Complex.Gamma σ := by
  apply (integrable_inv_one_add_sq.const_mul (Real.Gamma (σ + 2) / σ)).mono'
    (Gamma_critical_vertical_continuous hσ).aestronglyMeasurable
  exact Filter.Eventually.of_forall (Gamma_vertical_norm_le hσ hσ₁)

theorem Gamma_shift_two_le_three {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    Real.Gamma (σ + 2) ≤ 3 := by
  have h₂ := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  have h₃ := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3)
  calc
    _ = ∫ x : ℝ in Set.Ioi 0, Real.exp (-x) * x ^ (σ + 2 - 1) :=
      Real.Gamma_eq_integral (by linarith)
    _ ≤ ∫ x : ℝ in Set.Ioi 0,
        Real.exp (-x) * x ^ ((2 : ℝ) - 1) +
          Real.exp (-x) * x ^ ((3 : ℝ) - 1) := by
      apply integral_mono_ae (Real.GammaIntegral_convergent (by linarith)) (h₂.add h₃)
      apply (ae_restrict_mem measurableSet_Ioi).mono
      intro x hx
      have hp : x ^ (σ + 2 - 1) ≤
          x ^ ((2 : ℝ) - 1) + x ^ ((3 : ℝ) - 1) := by
        by_cases hx₁ : x ≤ 1
        · have hl : x ^ (σ + 2 - 1) ≤ x ^ ((2 : ℝ) - 1) :=
            Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by linarith)
          exact hl.trans (le_add_of_nonneg_right (Real.rpow_nonneg (le_of_lt hx) _))
        · have hl : x ^ (σ + 2 - 1) ≤ x ^ ((3 : ℝ) - 1) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx₁) (by linarith)
          exact hl.trans (le_add_of_nonneg_left (Real.rpow_nonneg (le_of_lt hx) _))
      change Real.exp (-x) * x ^ (σ + 2 - 1) ≤
        Real.exp (-x) * x ^ ((2 : ℝ) - 1) + Real.exp (-x) * x ^ ((3 : ℝ) - 1)
      simpa only [mul_add] using mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
    _ = Real.Gamma 2 + Real.Gamma 3 := by
      rw [integral_add h₂ h₃, ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 2),
        ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 3)]
    _ = 3 := by norm_num

/-- A completely explicit constant, uniform on 0 < σ ≤ 1. -/
theorem Gamma_vertical_norm_le_three {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (t : ℝ) :
    ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (3 / σ) * (1 + t ^ 2)⁻¹ := by
  exact (Gamma_vertical_norm_le hσ hσ₁ t).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Gamma_shift_two_le_three hσ hσ₁) hσ.le)
      (by positivity))

theorem Gamma_vertical_norm_integral_le {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤
      3 * Real.pi / σ := by
  calc
    _ ≤ ∫ t : ℝ, (3 / σ) * (1 + t ^ 2)⁻¹ :=
      integral_mono (Gamma_verticalIntegrable hσ hσ₁).norm
        (integrable_inv_one_add_sq.const_mul (3 / σ))
        (Gamma_vertical_norm_le_three hσ hσ₁)
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

theorem mellin_exponential_eq_Gamma {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => (Real.exp (-x) : ℂ)) s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral_eq_mellin]

/-- Exact inverse Mellin representation for the actual exponential weight.
The line σ in (0,1] is sufficient for the manuscript's varying-conductor
smoothing. Vertical integrability is proved above, not hypothesized. -/
theorem exponential_eq_mellinInv_Gamma {σ x : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hx : 0 < x) :
    (Real.exp (-x) : ℂ) = mellinInv σ Complex.Gamma x := by
  have hc : MellinConvergent (fun y : ℝ => (Real.exp (-y) : ℂ)) (σ : ℂ) := by
    simpa only [MellinConvergent, smul_eq_mul, mul_comm] using
      (Complex.GammaIntegral_convergent (by simpa using hσ : 0 < (σ : ℂ).re))
  have he (t : ℝ) : mellin (fun y : ℝ => (Real.exp (-y) : ℂ))
      ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    mellin_exponential_eq_Gamma (by simpa using hσ)
  have hv : Complex.VerticalIntegrable
      (mellin (fun y : ℝ => (Real.exp (-y) : ℂ))) σ := by
    unfold Complex.VerticalIntegrable
    simp_rw [he]
    exact Gamma_verticalIntegrable hσ hσ₁
  have hi := mellinInv_mellin_eq σ (fun y : ℝ => (Real.exp (-y) : ℂ)) hx hc hv
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt
  rw [← hi]
  unfold mellinInv
  simp_rw [he]

#print axioms norm_Gamma_le_Gamma_re
#print axioms Gamma_critical_vertical_continuous
#print axioms Gamma_vertical_norm_le
#print axioms Gamma_verticalIntegrable
#print axioms Gamma_shift_two_le_three
#print axioms Gamma_vertical_norm_le_three
#print axioms Gamma_vertical_norm_integral_le
#print axioms mellin_exponential_eq_Gamma
#print axioms exponential_eq_mellinInv_Gamma

end EllipticFirstMoment
