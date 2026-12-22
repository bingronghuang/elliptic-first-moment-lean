import EllipticFirstMoment.LogActualSmallConductorMellin
import EllipticFirstMoment.ActualCovarianceLogLine

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! The reciprocal logarithmic line with the classical Gamma mass.
The complete mean remains Q log N; the small power occurs only on the
completion error. Actual conductors remain on primitive models.
Development source; compilation is recorded separately. -/

namespace EllipticFirstMoment

open MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem actualDeletedCovariancePolynomial_sqrt_loglog_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 2 ≤ H → 2 ≤ Y →
      ∀ Q N : ℕ, 0 < Q → 2 ≤ N → (Q : ℝ) ≤ (2 * H) ^ A →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ v k r : ℕ, 0 < k → ∀ U Vmax : ℝ, 0 < U → 0 < Vmax → Vmax ≤ (2 * H) ^ B →
      (∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax) →
      Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualDeletedCovariancePolynomial D v k r U N E‖ ^ 2) ≤
        C * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
          Real.sqrt ((Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
            (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C₀, hC₀, hb⟩ := actualDeletedCovariancePolynomial_sqrt_hybrid_bound_logarithmic_of_mass
    poisson hMS hHasse hMertens hFE w hw hw0 hκ
  obtain ⟨CΓ, hCΓ, hmass⟩ := hGamma
  refine ⟨C₀ * CΓ * Real.exp (B + 2 * A), by positivity, ?_⟩
  intro H Y hH hY Q N hQ hN hQA D hDQ hD s hs v k r hk U Vmax hU hV hVB hscale
  obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hH
  have hJ : 0 < 1 + Real.log (Real.log (2 * H)) := by
    simpa only [one_div_one_div] using gamma_log_factor_pos hσ hσ1
  have hMass : (∫ t : ℝ,
      ‖Complex.Gamma (((1 / Real.log (2 * H) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
      CΓ * (1 + Real.log (Real.log (2 * H))) := by
    simpa only [one_div_one_div] using hmass (1 / Real.log (2 * H)) hσ hσ1
  have h := hb Y hY Q N hQ hN D hDQ hD s hs v k r hk U Vmax
    (1 / Real.log (2 * H)) (CΓ * (1 + Real.log (Real.log (2 * H))))
    hU hV hσ hσ1 (mul_pos hCΓ hJ) hMass hscale
  have hp := covariance_log_line_scale_bound hH hV hQ hVB hQA
  have hcoef : (C₀ * (CΓ * (1 + Real.log (Real.log (2 * H))))) *
      Vmax ^ (1 / Real.log (2 * H)) * (Q : ℝ) ^ (2 * (1 / Real.log (2 * H))) ≤
      (C₀ * CΓ * Real.exp (B + 2 * A)) * (1 + Real.log (Real.log (2 * H))) := by
    calc
      _ = (C₀ * CΓ * (1 + Real.log (Real.log (2 * H)))) *
          (Vmax ^ (1 / Real.log (2 * H)) * (Q : ℝ) ^ (2 * (1 / Real.log (2 * H)))) := by ring
      _ ≤ (C₀ * CΓ * (1 + Real.log (Real.log (2 * H)))) * Real.exp (B + 2 * A) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (by positivity)) (Real.sqrt_nonneg _))

#print axioms actualDeletedCovariancePolynomial_sqrt_loglog_bound

end EllipticFirstMoment
