import EllipticFirstMoment.ClassicalGammaLogInput
import EllipticFirstMoment.GammaWeightedCauchy

set_option autoImplicit false

namespace EllipticFirstMoment

open MeasureTheory

theorem gamma_log_factor_pos {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    0 < 1 + Real.log (1 / σ) := by
  have hr : 1 ≤ 1 / σ := (le_div_iff₀ hσ).2 (by simpa using hσ₁)
  have := Real.log_nonneg hr
  linarith

/-- Cauchy with the actual Gamma mass, independent of how that mass is
estimated. All integrability follows from the existing Gamma estimates. -/
theorem Gamma_integral_norm_sq_le_of_mass {σ A M : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hM : 0 < M)
    (hmass : (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ M)
    {P : ℝ → ℂ} (hP : Continuous P) (hbound : ∀ t, ‖P t‖ ≤ A) :
    ‖∫ t : ℝ, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * P t‖ ^ 2 ≤
      M * ∫ t : ℝ, ‖P t‖ ^ 2 *
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hn : ‖∫ t : ℝ, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * P t‖ ≤
      ∫ t : ℝ, ‖P t‖ * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    simpa only [norm_mul, mul_comm] using norm_integral_le_integral_norm
      (fun t : ℝ => Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * P t)
  have hi : 0 ≤ ∫ t : ℝ, ‖P t‖ *
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    integral_nonneg (fun _ => by positivity)
  exact ((sq_le_sq₀ (norm_nonneg _) hi).mpr hn).trans
    (weightedIntegral_sq_le_mass hM (fun _ => norm_nonneg _)
      (Gamma_verticalIntegrable hσ hσ₁).norm hmass
      (Gamma_weighted_norm_integrable hσ hσ₁ hP hbound)
      (Gamma_weighted_sq_integrable hσ hσ₁ hP hbound))

theorem Gamma_family_integral_norm_sq_le_of_mass {ι : Type*} (s : Finset ι)
    (W A : ι → ℝ) (P : ι → ℝ → ℂ)
    (hW : ∀ i ∈ s, 0 ≤ W i) (hP : ∀ i ∈ s, Continuous (P i))
    (hbound : ∀ i ∈ s, ∀ t, ‖P i t‖ ≤ A i)
    {σ M : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hM : 0 < M)
    (hmass : (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ M) :
    (∑ i ∈ s, W i * ‖∫ t : ℝ,
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * P i t‖ ^ 2) ≤
      M * ∫ t : ℝ,
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ∑ i ∈ s, W i * ‖P i t‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, W i * (M * ∫ t : ℝ,
        ‖P i t‖ ^ 2 * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
        (Gamma_integral_norm_sq_le_of_mass hσ hσ₁ hM hmass
          (hP i hi) (hbound i hi)) (hW i hi))
    _ = M * ∫ t : ℝ, ∑ i ∈ s,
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

/-- The same constant serves every finite family and every vertical line.
The only external premise is the classical Gamma mass bound. -/
theorem Gamma_family_integral_log_bound (hG : ClassicalGammaVerticalLogInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (s : Finset ι) (W A : ι → ℝ)
      (P : ι → ℝ → ℂ),
      (∀ i ∈ s, 0 ≤ W i) → (∀ i ∈ s, Continuous (P i)) →
      (∀ i ∈ s, ∀ t, ‖P i t‖ ≤ A i) →
      ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      (∑ i ∈ s, W i * ‖∫ t : ℝ,
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * P i t‖ ^ 2) ≤
        (C * (1 + Real.log (1 / σ))) * ∫ t : ℝ,
          ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
            ∑ i ∈ s, W i * ‖P i t‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := hG
  refine ⟨C, hC, ?_⟩
  intro ι s W A P hW hP hbound σ hσ hσ₁
  exact Gamma_family_integral_norm_sq_le_of_mass s W A P hW hP hbound hσ hσ₁
    (mul_pos hC (gamma_log_factor_pos hσ hσ₁)) (hb σ hσ hσ₁)

#print axioms Gamma_integral_norm_sq_le_of_mass
#print axioms Gamma_family_integral_norm_sq_le_of_mass
#print axioms Gamma_family_integral_log_bound

end EllipticFirstMoment
