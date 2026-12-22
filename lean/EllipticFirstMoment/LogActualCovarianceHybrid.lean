import EllipticFirstMoment.ActualCovarianceHybrid
import EllipticFirstMoment.LogCovarianceFamily

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! The logarithmic complete mean on actual finite model subsets.
Only squared polynomials are enlarged; actual conductors are not extended.
This source requires fresh compilation. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical SchwartzMap

theorem covariancePolynomial_model_subset_height_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) → (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ∀ s : Finset ShortModel,
      (∑ E ∈ s, (scaledModelWeight w Y E).re * ‖covariancePolynomial D N β b E.a E.b‖ ^ 2) ≤
        C * Y ^ (5 / 6 : ℝ) * ((Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
          (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ := covariancePolynomialAverage_height_logarithmic poisson hMS hH hMertens w hκ
  refine ⟨C, hC, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD β b hβ hbcoef s
  have hY0 : 0 < Y := by linarith
  have hs := covariancePolynomial_subset_average_le hH w hw hw0
    (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) (by positivity) (by positivity) D N
    (fun d hd => (Finset.mem_Icc.mp (hDQ hd)).1) β b s
  have h := hs.trans (hb Y hY Q N hQ hN D hDQ hD β b hβ hbcoef)
  have hAB : Y ^ (1 / 3 : ℝ) * Real.sqrt Y = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    congr 1 <;> norm_num
  rw [hAB] at h
  have hraw := (div_le_iff₀ (Real.rpow_pos_of_pos hY0 (5 / 6))).mp h
  simpa only [scaledModelWeight, Real.sqrt_eq_rpow, mul_assoc, mul_left_comm, mul_comm] using hraw

theorem actual_covariance_model_subset_height_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) → (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re * ‖covarianceDirichletPolynomial D N β b E‖ ^ 2) ≤
        C * Y ^ (5 / 6 : ℝ) * ((Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
          (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ := covariancePolynomial_model_subset_height_logarithmic poisson hMS hH hMertens w hw hw0 hκ
  refine ⟨C, hC, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD β b hβ hbcoef s hs
  have he : (∑ E ∈ s, (scaledModelWeight w Y E).re *
      ‖covarianceDirichletPolynomial D N β b E‖ ^ 2) =
      ∑ E ∈ s, (scaledModelWeight w Y E).re * ‖covariancePolynomial D N β b E.a E.b‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro E hE
    rw [covarianceDirichletPolynomial_eq_formal D N β b E (hs E hE).1 (hs E hE).2]
  rw [he]
  exact hb Y hY Q N hQ hN D hDQ hD β b hβ hbcoef s

/-- The full Mellin square mass required by the finite-family smoothing
theorem. The factor Q^(4 sigma) from the twist power remains explicit. -/
theorem twistMellinPolynomial_model_subset_height_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ σ : ℝ, 0 ≤ σ → ∀ t : ℝ, ∀ b : ℕ → ℂ, (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ∀ s : Finset ShortModel,
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖twistMellinPolynomial D (Finset.Icc 1 N) (formalCovarianceCoefficient b E) σ t‖ ^ 2) ≤
        C * (Q : ℝ) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * ((Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
          (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ := covariancePolynomial_model_subset_height_logarithmic poisson hMS hH hMertens w hw hw0 hκ
  refine ⟨C, hC, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD σ hσ t b hbcoef s
  have hβ : ∀ n ∈ Finset.Icc 1 N, ‖covarianceMellinIndexCoefficient σ t n‖ ≤ 1 :=
    fun n hn => covarianceMellinIndexCoefficient_norm_le hσ t (Finset.mem_Icc.mp hn).1
  have hb' : ∀ d ∈ D, ‖covarianceMellinTwistCoefficient Q b σ t d‖ ≤ 1 := by
    intro d hd
    obtain ⟨hd0, hdQ⟩ := Finset.mem_Icc.mp (hDQ hd)
    exact covarianceMellinTwistCoefficient_norm_le hQ hd0 hdQ hσ t b (hbcoef d hd)
  have hbound := hb Y hY Q N hQ hN D hDQ hD
    (covarianceMellinIndexCoefficient σ t) (covarianceMellinTwistCoefficient Q b σ t) hβ hb' s
  simp_rw [twistMellinPolynomial_formal_norm_sq hQ]
  calc
    _ = (Q : ℝ) ^ (4 * σ) *
        ∑ E ∈ s, (scaledModelWeight w Y E).re *
          ‖covariancePolynomial D N (covarianceMellinIndexCoefficient σ t)
            (covarianceMellinTwistCoefficient Q b σ t) E.a E.b‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro E hE
      ring
    _ ≤ (Q : ℝ) ^ (4 * σ) *
        (C * Y ^ (5 / 6 : ℝ) * ((Q : ℝ) * Real.log N + (Y * Q * N) ^ κ *
          (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N)) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (Nat.cast_nonneg Q) _)
    _ = _ := by ring


#print axioms covariancePolynomial_model_subset_height_logarithmic
#print axioms actual_covariance_model_subset_height_logarithmic
#print axioms twistMellinPolynomial_model_subset_height_logarithmic

end EllipticFirstMoment
