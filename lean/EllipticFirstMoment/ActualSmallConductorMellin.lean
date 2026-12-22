import EllipticFirstMoment.ActualCovarianceHybrid
import EllipticFirstMoment.ActualSignedDualSmoothing

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# The actual covariance moment after finite Mellin smoothing

The proved hybrid estimate is applied uniformly on the Mellin line.
Both integrals in the comparison are proved integrable, and the Gamma
mass is bounded by the existing 3*pi/sigma theorem. This removes the
Mellin integral from the actual finite smoothed polynomial moment.
The model-dependent conductor scale remains the actual N_E*k/(2*pi*U).
No covariance estimate or integrability assertion is a new input.
Source awaiting compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem twistMellinPolynomial_model_integral_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ b : ℕ → ℂ, (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ∀ s : Finset ShortModel,
      (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
        ∑ E ∈ s, (scaledModelWeight w Y E).re *
          ‖twistMellinPolynomial D (Finset.Icc 1 N)
            (formalCovarianceCoefficient b E) σ t‖ ^ 2) ≤
        (3 * Real.pi / σ) *
          (C * (Q : ℝ) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * (Y * Q * N) ^ κ *
            ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N)) := by
  obtain ⟨C, hC, hbound⟩ := twistMellinPolynomial_model_subset_height_bound
    poisson hMS hH w hw hw0 hκ
  refine ⟨C, hC, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD σ hσ hσ1 b hb s
  let G : ℝ → ℝ := fun t => ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  let P : ShortModel → ℝ → ℂ := fun E =>
    twistMellinPolynomial D (Finset.Icc 1 N) (formalCovarianceCoefficient b E) σ
  let W : ShortModel → ℝ := fun E => (scaledModelWeight w Y E).re
  let B : ℝ := C * (Q : ℝ) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * (Y * Q * N) ^ κ *
    ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N)
  have hYpos : 0 < Y := by linarith
  have hB : 0 ≤ B := by
    dsimp only [B, CovarianceFamily.heightShape]
    positivity
  have hdpos : ∀ d ∈ D, 0 < d := fun d hd => (Finset.mem_Icc.mp (hDQ hd)).1
  have hnpos : ∀ n ∈ Finset.Icc 1 N, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hi (E : ShortModel) : Integrable (fun t : ℝ => W E * (‖P E t‖ ^ 2 * G t)) :=
    (Gamma_weighted_sq_integrable hσ hσ1
      (twistMellinPolynomial_continuous D (Finset.Icc 1 N) hdpos hnpos
        (formalCovarianceCoefficient b E) σ)
      (twistMellinPolynomial_norm_le D (Finset.Icc 1 N) hdpos hnpos
        (formalCovarianceCoefficient b E) σ)).const_mul (W E)
  have hInt : Integrable (fun t : ℝ => G t * ∑ E ∈ s, W E * ‖P E t‖ ^ 2) := by
    apply (integrable_finsetSum s (fun E hE => hi E)).congr
    apply Filter.Eventually.of_forall
    intro t
    change (∑ E ∈ s, W E * (‖P E t‖ ^ 2 * G t)) =
      G t * ∑ E ∈ s, W E * ‖P E t‖ ^ 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E hE
    ring
  have hG : Integrable G := (Gamma_verticalIntegrable hσ hσ1).norm
  calc
    _ ≤ ∫ t : ℝ, G t * B := integral_mono hInt (hG.mul_const B)
      (fun t => mul_le_mul_of_nonneg_left
        (hbound Y hY Q N hQ hN D hDQ hD σ hσ.le t b hb s) (norm_nonneg _))
    _ = (∫ t : ℝ, G t) * B := integral_mul_const B G
    _ ≤ (3 * Real.pi / σ) * B := mul_le_mul_of_nonneg_right
      (Gamma_vertical_norm_integral_le hσ hσ1) hB
    _ = _ := rfl

/-- The actual finite covariance polynomial now satisfies the full
hybrid bound, including all Mellin constants. The only geometric premise
is the explicit upper bound for its actual conductor scale. -/
theorem actualDeletedCovariancePolynomial_moment_hybrid_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ v k r : ℕ, 0 < k → ∀ U Vmax σ : ℝ, 0 < U → 0 < Vmax → 0 < σ → σ ≤ 1 →
      (∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualDeletedCovariancePolynomial D v k r U N E‖ ^ 2) ≤
        (C / σ ^ 2) * Vmax ^ (2 * σ) * (Q : ℝ) ^ (4 * σ) *
          Y ^ (5 / 6 : ℝ) * (Y * Q * N) ^ κ *
          ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C₀, hC₀, hintegral⟩ := twistMellinPolynomial_model_integral_height_bound
    poisson hMS hH w hw hw0 hκ
  refine ⟨(9 / 4 : ℝ) * C₀, by positivity, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD s hs v k r hk U Vmax σ hU hV hσ hσ1 hscale
  have hpoly := actualDeletedCovariancePolynomial_moment_le hFE s s (fun E hE => hE)
    (fun E hE => (hs E hE).1) (fun E hE => (hs E hE).2) D
    (fun d hd => (Finset.mem_Icc.mp (hDQ hd)).1) N v k r hk hU
    (fun E => (scaledModelWeight w Y E).re) (fun E hE => hw0 _) hV hscale hσ hσ1
  have hi := hintegral Y hY Q N hQ hN D hDQ hD σ hσ hσ1
    (deletedTwistCovarianceWeight v k r)
    (fun d hd => norm_deletedTwistCovarianceWeight_le_one v k r d) s
  apply hpoly.trans
  calc
    _ ≤ (1 / (2 * Real.pi)) ^ 2 * (3 * Real.pi / σ) * Vmax ^ (2 * σ) *
        ((3 * Real.pi / σ) *
          (C₀ * (Q : ℝ) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * (Y * Q * N) ^ κ *
            ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N))) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by field_simp [hσ.ne', Real.pi_ne_zero] <;> ring

/-- The square-root form needed by Cauchy on one conductor class.
The input loss is 2*kappa, so the final loss is exactly kappa. -/
theorem actualDeletedCovariancePolynomial_sqrt_hybrid_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ v k r : ℕ, 0 < k → ∀ U Vmax σ : ℝ, 0 < U → 0 < Vmax → 0 < σ → σ ≤ 1 →
      (∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax) →
      Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualDeletedCovariancePolynomial D v k r U N E‖ ^ 2) ≤
        (C / σ) * Vmax ^ σ * (Q : ℝ) ^ (2 * σ) *
          Y ^ (5 / 12 : ℝ) * (Y * Q * N) ^ κ *
          Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hbound⟩ := actualDeletedCovariancePolynomial_moment_hybrid_bound
    poisson hMS hH hFE w hw hw0 (by positivity : 0 < 2 * κ)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD s hs v k r hk U Vmax σ hU hV hσ hσ1 hscale
  have hYpos : 0 < Y := by linarith
  have hB : 0 ≤ (Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N :=
    add_nonneg (Nat.cast_nonneg Q) (mul_nonneg (by positivity)
      (CovarianceFamily.heightShape_nonneg hYpos.le (Nat.cast_nonneg N)))
  have hvpow : (Vmax ^ σ) ^ 2 = Vmax ^ (2 * σ) := by
    rw [← Real.rpow_mul_natCast hV.le]
    congr 1 <;> norm_num <;> ring
  have hqpow : ((Q : ℝ) ^ (2 * σ)) ^ 2 = (Q : ℝ) ^ (4 * σ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Q)]
    congr 1 <;> norm_num <;> ring
  have hypow : (Y ^ (5 / 12 : ℝ)) ^ 2 = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_mul_natCast hYpos.le]
    norm_num
  have hκpow : ((Y * Q * N) ^ κ) ^ 2 = (Y * Q * N) ^ (2 * κ) := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ Y * Q * N)]
    congr 1 <;> norm_num <;> ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [mul_pow, div_pow, Real.sq_sqrt hC.le, hvpow, hqpow, hypow, hκpow,
    Real.sq_sqrt hB]
  exact hbound Y hY Q N hQ hN D hDQ hD s hs v k r hk U Vmax σ hU hV hσ hσ1 hscale

#print axioms twistMellinPolynomial_model_integral_height_bound
#print axioms actualDeletedCovariancePolynomial_moment_hybrid_bound
#print axioms actualDeletedCovariancePolynomial_sqrt_hybrid_bound

end EllipticFirstMoment
