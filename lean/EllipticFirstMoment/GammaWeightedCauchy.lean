import EllipticFirstMoment.GammaVerticalIntegral
import EllipticFirstMoment.Smoothing

/-! Weighted Cauchy for the actual Gamma kernel in covariance smoothing.
The explicit mass is `3π/σ`. Integrability obligations are proved for
bounded continuous polynomials rather than being discarded.
Draft pending compilation. -/

namespace EllipticFirstMoment

open MeasureTheory

theorem weightedIntegral_sq_le_mass {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {D w : α → ℝ} {M : ℝ}
    (hM : 0 < M) (hw : ∀ y, 0 ≤ w y) (hwi : Integrable w μ)
    (hmass : (∫ y, w y ∂μ) ≤ M)
    (hD : Integrable (fun y => D y * w y) μ)
    (hDsq : Integrable (fun y => D y ^ 2 * w y) μ) :
    (∫ y, D y * w y ∂μ) ^ 2 ≤ M * ∫ y, D y ^ 2 * w y ∂μ := by
  have hD' : Integrable (fun y => D y * (w y / M)) μ := by
    convert hD.div_const M using 1 <;> ext y <;> simp [div_eq_mul_inv, mul_assoc]
  have hDsq' : Integrable (fun y => D y ^ 2 * (w y / M)) μ := by
    convert hDsq.div_const M using 1 <;> ext y <;> simp [div_eq_mul_inv, mul_assoc]
  have hmass' : (∫ y, w y / M ∂μ) ≤ 1 := by
    rw [integral_div]
    exact (div_le_one hM).mpr hmass
  have h := weightedIntegral_sq_le (fun y => div_nonneg (hw y) hM.le)
    (hwi.div_const M) hmass' hD' hDsq'
  have hI : (∫ y, D y * (w y / M) ∂μ) = (∫ y, D y * w y ∂μ) / M := by
    simp_rw [← mul_div_assoc]
    rw [integral_div]
  have hJ : (∫ y, D y ^ 2 * (w y / M) ∂μ) =
      (∫ y, D y ^ 2 * w y ∂μ) / M := by
    simp_rw [← mul_div_assoc]
    rw [integral_div]
  rw [hI, hJ, div_pow] at h
  have hmul := (div_le_iff₀ (sq_pos_of_pos hM)).mp h
  have he : ((∫ y, D y ^ 2 * w y ∂μ) / M) * M ^ 2 =
      M * ∫ y, D y ^ 2 * w y ∂μ := by field_simp <;> ring
  rwa [he] at hmul

theorem Gamma_weighted_norm_integrable {σ A : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) {P : ℝ → ℂ}
    (hP : Continuous P) (hbound : ∀ t, ‖P t‖ ≤ A) :
    Integrable (fun t : ℝ => ‖P t‖ *
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
  apply ((Gamma_verticalIntegrable hσ hσ₁).norm.const_mul A).mono'
    (hP.norm.mul (Gamma_critical_vertical_continuous hσ).norm).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖‖P t‖ * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖‖ ≤
    A * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t)
    (norm_nonneg (Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)))

theorem Gamma_weighted_sq_integrable {σ A : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) {P : ℝ → ℂ}
    (hP : Continuous P) (hbound : ∀ t, ‖P t‖ ≤ A) :
    Integrable (fun t : ℝ => ‖P t‖ ^ 2 *
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
  have hA : 0 ≤ A := (norm_nonneg (P 0)).trans (hbound 0)
  apply ((Gamma_verticalIntegrable hσ hσ₁).norm.const_mul (A ^ 2)).mono'
    ((hP.norm.pow 2).mul (Gamma_critical_vertical_continuous hσ).norm).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖‖P t‖ ^ 2 * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖‖ ≤
    A ^ 2 * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) hA).mpr (hbound t))
    (norm_nonneg (Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)))

/-- The Mellin Cauchy step with an explicit uniform mass, valid for any
bounded continuous complex polynomial on the vertical line. -/
theorem Gamma_integral_norm_sq_le {σ A : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) {P : ℝ → ℂ}
    (hP : Continuous P) (hbound : ∀ t, ‖P t‖ ≤ A) :
    ‖∫ t : ℝ, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * P t‖ ^ 2 ≤
      (3 * Real.pi / σ) * ∫ t : ℝ, ‖P t‖ ^ 2 *
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hn : ‖∫ t : ℝ, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * P t‖ ≤
      ∫ t : ℝ, ‖P t‖ * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    simpa only [norm_mul, mul_comm] using norm_integral_le_integral_norm
      (fun t : ℝ => Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * P t)
  have hi : 0 ≤ ∫ t : ℝ, ‖P t‖ *
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    integral_nonneg (fun _ => by positivity)
  exact ((sq_le_sq₀ (norm_nonneg _) hi).mpr hn).trans
    (weightedIntegral_sq_le_mass (by positivity : 0 < 3 * Real.pi / σ)
      (fun _ => norm_nonneg _) (Gamma_verticalIntegrable hσ hσ₁).norm
      (Gamma_vertical_norm_integral_le hσ hσ₁)
      (Gamma_weighted_norm_integrable hσ hσ₁ hP hbound)
      (Gamma_weighted_sq_integrable hσ hσ₁ hP hbound))

/-- Finite family version, allowing arbitrary nonnegative model weights.
This proves the analytic rearrangement used before applying cov:hybrid;
it assumes no estimate for the polynomial moment on the right. -/
theorem Gamma_family_integral_norm_sq_le {ι : Type*} (s : Finset ι)
    (W A : ι → ℝ) (P : ι → ℝ → ℂ)
    (hW : ∀ i ∈ s, 0 ≤ W i) (hP : ∀ i ∈ s, Continuous (P i))
    (hbound : ∀ i ∈ s, ∀ t, ‖P i t‖ ≤ A i)
    {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    (∑ i ∈ s, W i * ‖∫ t : ℝ,
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * P i t‖ ^ 2) ≤
      (3 * Real.pi / σ) * ∫ t : ℝ,
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ∑ i ∈ s, W i * ‖P i t‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, W i * ((3 * Real.pi / σ) * ∫ t : ℝ,
        ‖P i t‖ ^ 2 * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
        (Gamma_integral_norm_sq_le hσ hσ₁ (hP i hi) (hbound i hi)) (hW i hi))
    _ = (3 * Real.pi / σ) * ∫ t : ℝ, ∑ i ∈ s,
        W i * (‖P i t‖ ^ 2 * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
      rw [integral_finsetSum s (fun i hi =>
        (Gamma_weighted_sq_integrable hσ hσ₁ (hP i hi) (hbound i hi)).const_mul (W i)),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_const_mul]
      ring
    _ = _ := by
      congr 1
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

#print axioms weightedIntegral_sq_le_mass
#print axioms Gamma_weighted_norm_integrable
#print axioms Gamma_weighted_sq_integrable
#print axioms Gamma_integral_norm_sq_le
#print axioms Gamma_family_integral_norm_sq_le

end EllipticFirstMoment
