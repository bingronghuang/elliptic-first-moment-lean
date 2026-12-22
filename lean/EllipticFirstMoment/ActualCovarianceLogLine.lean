import EllipticFirstMoment.ActualSmallConductorMellin
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The reciprocal logarithmic line for actual covariance smoothing

The line is chosen from the original height H, before nonminimal
scaling. Polynomial bounds for the actual conductor scale and twist
cutoff become a constant independent of H. The logarithmic Gamma loss
is retained explicitly. No model moment is assumed.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covariance_log_line_range {H : ℝ} (hH : 2 ≤ H) :
    0 < 1 / Real.log (2 * H) ∧ 1 / Real.log (2 * H) ≤ 1 := by
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [Real.log_four_eq]
    have := Real.log_two_gt_d9
    linarith
  have hlog : 1 ≤ Real.log (2 * H) :=
    hlog4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlog0 : 0 < Real.log (2 * H) := zero_lt_one.trans_le hlog
  exact ⟨div_pos zero_lt_one hlog0, (div_le_one hlog0).mpr hlog⟩

/-- The real powers from conductor and twist smoothing are bounded
uniformly. Their exponents and the original height remain explicit. -/
theorem covariance_log_line_scale_bound {H V A B : ℝ} {Q : ℕ}
    (hH : 2 ≤ H) (hV : 0 < V) (hQ : 0 < Q)
    (hVB : V ≤ (2 * H) ^ B) (hQA : (Q : ℝ) ≤ (2 * H) ^ A) :
    V ^ (1 / Real.log (2 * H)) * (Q : ℝ) ^ (2 * (1 / Real.log (2 * H))) ≤
      Real.exp (B + 2 * A) := by
  have hbase : 1 < 2 * H := by linarith
  have hv := rpow_reciprocal_log_le hbase hV hVB
  have hq := rpow_reciprocal_log_le hbase (Nat.cast_pos.mpr hQ) hQA
  have hqpow : (Q : ℝ) ^ (2 * (1 / Real.log (2 * H))) =
      ((Q : ℝ) ^ (1 / Real.log (2 * H))) ^ 2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Q)]
    congr 1 <;> norm_num <;> ring
  have hq2 : (Q : ℝ) ^ (2 * (1 / Real.log (2 * H))) ≤ Real.exp (2 * A) := by
    rw [hqpow]
    calc
      _ ≤ (Real.exp A) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg Q) _) hq 2
      _ = Real.exp (2 * A) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp B * Real.exp (2 * A) :=
      mul_le_mul hv hq2 (Real.rpow_nonneg (Nat.cast_nonneg Q) _) (Real.exp_pos B).le
    _ = _ := (Real.exp_add B (2 * A)).symm

/-- The finite actual smoothed polynomial square root on the line
sigma=1/log(2H). C is fixed before the original and scaled heights,
the model subset, conductor scale, twists and deletion indices. -/
theorem actualDeletedCovariancePolynomial_sqrt_log_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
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
        C * Real.log (2 * H) * Y ^ (5 / 12 : ℝ) * (Y * Q * N) ^ κ *
          Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C₀, hC₀, hb⟩ := actualDeletedCovariancePolynomial_sqrt_hybrid_bound
    poisson hMS hHasse hFE w hw hw0 hκ
  refine ⟨C₀ * Real.exp (B + 2 * A), mul_pos hC₀ (Real.exp_pos _), ?_⟩
  intro H Y hH hY Q N hQ hN hQA D hDQ hD s hs v k r hk U Vmax hU hV hVB hscale
  obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hH
  have h := hb Y hY Q N hQ hN D hDQ hD s hs v k r hk U Vmax
    (1 / Real.log (2 * H)) hU hV hσ hσ1 hscale
  have hp := covariance_log_line_scale_bound hH hV hQ hVB hQA
  have hlog0 : 0 < Real.log (2 * H) := Real.log_pos (by linarith)
  have hY0 : 0 < Y := by linarith
  have hcoef : (C₀ / (1 / Real.log (2 * H))) *
      Vmax ^ (1 / Real.log (2 * H)) * (Q : ℝ) ^ (2 * (1 / Real.log (2 * H))) ≤
      (C₀ * Real.exp (B + 2 * A)) * Real.log (2 * H) := by
    calc
      _ = (C₀ * Real.log (2 * H)) *
          (Vmax ^ (1 / Real.log (2 * H)) * (Q : ℝ) ^ (2 * (1 / Real.log (2 * H)))) := by
        rw [div_div_eq_mul_div, div_one]
        ring
      _ ≤ (C₀ * Real.log (2 * H)) * Real.exp (B + 2 * A) :=
        mul_le_mul_of_nonneg_left hp (mul_pos hC₀ hlog0).le
      _ = _ := by ring
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity))
    (Real.sqrt_nonneg _))

#print axioms covariance_log_line_range
#print axioms covariance_log_line_scale_bound
#print axioms actualDeletedCovariancePolynomial_sqrt_log_bound

end EllipticFirstMoment
