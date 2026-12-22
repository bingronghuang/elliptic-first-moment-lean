import EllipticFirstMoment.LogActualPrimeSmoothing
import EllipticFirstMoment.ActualCovarianceLogLine

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! The prime-twist covariance norm on the reciprocal logarithmic line.
The Gamma input is a generic classical statement; no elliptic estimate
is assumed. The actual polynomial bound is supplied by the preceding
project proof. This source requires fresh compilation. -/

namespace EllipticFirstMoment

open MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem covariance_log_line_real_scale_bound {H V D A B : ℝ}
    (hH : 2 ≤ H) (hV : 0 < V) (hD : 0 < D)
    (hVB : V ≤ (2 * H) ^ B) (hDA : D ≤ (2 * H) ^ A) :
    V ^ (1 / Real.log (2 * H)) * D ^ (2 * (1 / Real.log (2 * H))) ≤
      Real.exp (B + 2 * A) := by
  have hbase : 1 < 2 * H := by linarith
  have hv := rpow_reciprocal_log_le hbase hV hVB
  have hd := rpow_reciprocal_log_le hbase hD hDA
  have hdpow : D ^ (2 * (1 / Real.log (2 * H))) =
      (D ^ (1 / Real.log (2 * H))) ^ 2 := by
    rw [← Real.rpow_mul_natCast hD.le]
    congr 1 <;> norm_num <;> ring
  have hd2 : D ^ (2 * (1 / Real.log (2 * H))) ≤ Real.exp (2 * A) := by
    rw [hdpow]
    calc
      _ ≤ (Real.exp A) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hD.le _) hd 2
      _ = Real.exp (2 * A) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp B * Real.exp (2 * A) :=
      mul_le_mul hv hd2 (Real.rpow_nonneg hD.le _) (Real.exp_pos B).le
    _ = _ := (Real.exp_add B (2 * A)).symm

theorem actualDeletedCovariancePolynomial_sqrt_prime_loglog_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hG : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y D : ℝ, 2 ≤ H → 2 ≤ Y → 2 ≤ D →
      2 * D ≤ (2 * H) ^ A → ∀ N : ℕ, 2 ≤ N → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ v k r : ℕ, 0 < k → ∀ U Vmax : ℝ, 0 < U → 0 < Vmax →
      Vmax ≤ (2 * H) ^ B → (∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax) →
      Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualDeletedCovariancePolynomial F v k r U N E‖ ^ 2) ≤
        C * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
          Real.sqrt ((F.card : ℝ) * Real.log (2 * N) +
            (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C₀, hC₀, hb⟩ := actualDeletedCovariancePolynomial_sqrt_prime_logarithmic_of_mass
    poisson hMS hHasse hMertens hFE w hw hw0 hκ
  obtain ⟨CΓ, hCΓ, hMass⟩ := hG
  refine ⟨C₀ * CΓ * Real.exp (B + 2 * A), by positivity, ?_⟩
  intro H Y D hH hY hD hDA N hN F hF s hs v k r hk U Vmax hU hV hVB hscale
  obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hH
  have hJ : 0 < 1 + Real.log (Real.log (2 * H)) := by
    simpa only [one_div_one_div] using gamma_log_factor_pos hσ hσ1
  have hmass : (∫ t : ℝ,
      ‖Complex.Gamma (((1 / Real.log (2 * H) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
      CΓ * (1 + Real.log (Real.log (2 * H))) := by
    simpa only [one_div_one_div] using hMass (1 / Real.log (2 * H)) hσ hσ1
  have h := hb Y D hY hD N hN F hF s hs v k r hk U Vmax
    (1 / Real.log (2 * H)) (CΓ * (1 + Real.log (Real.log (2 * H))))
    hU hV hσ hσ1 (mul_pos hCΓ hJ) hmass hscale
  have hp := covariance_log_line_real_scale_bound hH hV
    (by linarith : 0 < 2 * D) hVB hDA
  have hcoef :
      (C₀ * (CΓ * (1 + Real.log (Real.log (2 * H))))) *
        Vmax ^ (1 / Real.log (2 * H)) * (2 * D) ^ (2 * (1 / Real.log (2 * H))) ≤
      (C₀ * CΓ * Real.exp (B + 2 * A)) * (1 + Real.log (Real.log (2 * H))) := by
    calc
      _ = (C₀ * CΓ * (1 + Real.log (Real.log (2 * H)))) *
          (Vmax ^ (1 / Real.log (2 * H)) * (2 * D) ^ (2 * (1 / Real.log (2 * H)))) := by ring
      _ ≤ (C₀ * CΓ * (1 + Real.log (Real.log (2 * H)))) * Real.exp (B + 2 * A) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by linarith : 0 ≤ Y) _))
    (Real.sqrt_nonneg _))

#print axioms covariance_log_line_real_scale_bound
#print axioms actualDeletedCovariancePolynomial_sqrt_prime_loglog_bound

end EllipticFirstMoment
