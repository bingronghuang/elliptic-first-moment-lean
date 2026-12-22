import EllipticFirstMoment.LogActualCovarianceHybrid
import EllipticFirstMoment.MassMellinSmoothing
import EllipticFirstMoment.ActualSignedDualSmoothing

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! Actual conductor smoothing with the Gamma mass kept explicit.
The logarithmic complete mean is supplied by the proved project theorem.
This source requires fresh compilation. -/

namespace EllipticFirstMoment

open MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem twistMellinPolynomial_model_integral_height_bound_logarithmic_of_mass
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ σ MΓ : ℝ, 0 < σ → σ ≤ 1 → 0 < MΓ →
      (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ → ∀ b : ℕ → ℂ, (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ∀ s : Finset ShortModel,
      (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
        ∑ E ∈ s, (scaledModelWeight w Y E).re *
          ‖twistMellinPolynomial D (Finset.Icc 1 N)
            (formalCovarianceCoefficient b E) σ t‖ ^ 2) ≤
        MΓ *
          (C * (Q : ℝ) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * ((Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
            (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N)) := by
  obtain ⟨C, hC, hbound⟩ := twistMellinPolynomial_model_subset_height_logarithmic
    poisson hMS hH hMertens w hw hw0 hκ
  refine ⟨C, hC, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD σ MΓ hσ hσ1 hΓ hMass b hb s
  let G : ℝ → ℝ := fun t => ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  let P : ShortModel → ℝ → ℂ := fun E =>
    twistMellinPolynomial D (Finset.Icc 1 N) (formalCovarianceCoefficient b E) σ
  let W : ShortModel → ℝ := fun E => (scaledModelWeight w Y E).re
  let B : ℝ := C * (Q : ℝ) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * ((Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
    (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N)
  have hYpos : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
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
    _ ≤ MΓ * B := mul_le_mul_of_nonneg_right
      hMass hB
    _ = _ := rfl

/-- The actual finite covariance polynomial now satisfies the full
hybrid bound, including all Mellin constants. The only geometric premise
is the explicit upper bound for its actual conductor scale. -/
theorem actualDeletedCovariancePolynomial_moment_hybrid_bound_logarithmic_of_mass
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ v k r : ℕ, 0 < k → ∀ U Vmax σ MΓ : ℝ, 0 < U → 0 < Vmax → 0 < σ → σ ≤ 1 → 0 < MΓ →
      (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ →
      (∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualDeletedCovariancePolynomial D v k r U N E‖ ^ 2) ≤
        (C * MΓ ^ 2) * Vmax ^ (2 * σ) * (Q : ℝ) ^ (4 * σ) *
          Y ^ (5 / 6 : ℝ) * ((Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
          (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C₀, hC₀, hintegral⟩ := twistMellinPolynomial_model_integral_height_bound_logarithmic_of_mass
    poisson hMS hH hMertens w hw hw0 hκ
  refine ⟨(1 / (2 * Real.pi)) ^ 2 * C₀, by positivity, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD s hs v k r hk U Vmax σ MΓ hU hV hσ hσ1 hΓ hMass hscale
  have hpoly := actualDeletedCovariancePolynomial_moment_le_of_mass hFE s s (fun E hE => hE)
    (fun E hE => (hs E hE).1) (fun E hE => (hs E hE).2) D
    (fun d hd => (Finset.mem_Icc.mp (hDQ hd)).1) N v k r hk hU
    (fun E => (scaledModelWeight w Y E).re) (fun E hE => hw0 _) hV hscale hσ hσ1 hΓ hMass
  have hi := hintegral Y hY Q N hQ hN D hDQ hD σ MΓ hσ hσ1 hΓ hMass
    (deletedTwistCovarianceWeight v k r)
    (fun d hd => norm_deletedTwistCovarianceWeight_le_one v k r d) s
  apply hpoly.trans
  calc
    _ ≤ (1 / (2 * Real.pi)) ^ 2 * MΓ * Vmax ^ (2 * σ) *
        (MΓ *
          (C₀ * (Q : ℝ) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * ((Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
            (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N))) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by field_simp [hσ.ne', Real.pi_ne_zero] <;> ring

/-- The square-root form retains the exact logarithmic main term. -/
theorem actualDeletedCovariancePolynomial_sqrt_hybrid_bound_logarithmic_of_mass
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ v k r : ℕ, 0 < k → ∀ U Vmax σ MΓ : ℝ, 0 < U → 0 < Vmax → 0 < σ → σ ≤ 1 → 0 < MΓ →
      (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ →
      (∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax) →
      Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualDeletedCovariancePolynomial D v k r U N E‖ ^ 2) ≤
        (C * MΓ) * Vmax ^ σ * (Q : ℝ) ^ (2 * σ) *
          Y ^ (5 / 12 : ℝ) * Real.sqrt ((Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
          (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hbound⟩ := actualDeletedCovariancePolynomial_moment_hybrid_bound_logarithmic_of_mass
    poisson hMS hH hMertens hFE w hw hw0 hκ
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD s hs v k r hk U Vmax σ MΓ hU hV hσ hσ1 hΓ hMass hscale
  have hYpos : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hB : 0 ≤ (Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
      (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N := by
    have := CovarianceFamily.heightShape_nonneg hYpos.le (Nat.cast_nonneg N)
    positivity
  have hvpow : (Vmax ^ σ) ^ 2 = Vmax ^ (2 * σ) := by
    rw [← Real.rpow_mul_natCast hV.le]
    congr 1 <;> norm_num <;> ring
  have hqpow : ((Q : ℝ) ^ (2 * σ)) ^ 2 = (Q : ℝ) ^ (4 * σ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Q)]
    congr 1 <;> norm_num <;> ring
  have hypow : (Y ^ (5 / 12 : ℝ)) ^ 2 = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_mul_natCast hYpos.le]
    norm_num
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [mul_pow, div_pow, Real.sq_sqrt hC.le, hvpow, hqpow, hypow,
    Real.sq_sqrt hB]
  exact hbound Y hY Q N hQ hN D hDQ hD s hs v k r hk U Vmax σ MΓ hU hV hσ hσ1 hΓ hMass hscale

#print axioms twistMellinPolynomial_model_integral_height_bound_logarithmic_of_mass
#print axioms actualDeletedCovariancePolynomial_moment_hybrid_bound_logarithmic_of_mass
#print axioms actualDeletedCovariancePolynomial_sqrt_hybrid_bound_logarithmic_of_mass

end EllipticFirstMoment
