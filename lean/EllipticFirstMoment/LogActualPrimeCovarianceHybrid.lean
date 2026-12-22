import EllipticFirstMoment.ActualCovarianceHybrid
import EllipticFirstMoment.LogPrimeCovarianceHybrid

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The cardinality covariance main term on finite actual model subsets.
The prime interval length and the number of selected primes remain distinct.
Only nonnegative squared polynomials are enlarged to the integer lattice.
This development source requires fresh compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covariancePolynomial_model_subset_prime_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y D : ℝ, 2 ≤ Y → 2 ≤ D →
      ∀ N : ℕ, 2 ≤ N → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) →
      (∀ p ∈ F, ‖b p‖ ≤ 1) → ∀ s : Finset ShortModel,
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖covariancePolynomial F N β b E.a E.b‖ ^ 2) ≤
        C * Y ^ (5 / 6 : ℝ) *
          ((F.card : ℝ) * Real.log (2 * N) +
            (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ := prime_covariancePolynomialAverage_real_logarithmic
    poisson hMS hH hMertens w hκ
  refine ⟨C, hC, ?_⟩
  intro Y D hY hD N hN F hF β b hβ hbcoef s
  have hY0 : 0 < Y := by linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hmean : ‖covariancePolynomialAverage w (Y ^ (1 / 3 : ℝ))
      (Real.sqrt Y) F N β b‖ ≤
      C * ((F.card : ℝ) * Real.log (2 * N) +
        (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N) := by
    simpa only [Nat.floor_natCast] using
      hb Y (N : ℝ) D hY hN' hD F hF β b (by simpa only [Nat.floor_natCast] using hβ) hbcoef
  have hs := covariancePolynomial_subset_average_le hH w hw hw0
    (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) (by positivity) (by positivity) F N
    (fun p hp => (hF p hp).1.pos) β b s
  have h := hs.trans hmean
  have hAB : Y ^ (1 / 3 : ℝ) * Real.sqrt Y = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    congr 1 <;> norm_num
  rw [hAB] at h
  have hraw := (div_le_iff₀ (Real.rpow_pos_of_pos hY0 (5 / 6))).mp h
  simpa only [scaledModelWeight, Real.sqrt_eq_rpow, mul_assoc, mul_left_comm, mul_comm] using hraw

theorem actual_covariance_model_subset_prime_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y D : ℝ, 2 ≤ Y → 2 ≤ D →
      ∀ N : ℕ, 2 ≤ N → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) →
      (∀ p ∈ F, ‖b p‖ ≤ 1) → ∀ s : Finset ShortModel,
      (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖covarianceDirichletPolynomial F N β b E‖ ^ 2) ≤
        C * Y ^ (5 / 6 : ℝ) *
          ((F.card : ℝ) * Real.log (2 * N) +
            (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ := covariancePolynomial_model_subset_prime_logarithmic
    poisson hMS hH hMertens w hw hw0 hκ
  refine ⟨C, hC, ?_⟩
  intro Y D hY hD N hN F hF β b hβ hbcoef s hs
  have he : (∑ E ∈ s, (scaledModelWeight w Y E).re *
      ‖covarianceDirichletPolynomial F N β b E‖ ^ 2) =
      ∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖covariancePolynomial F N β b E.a E.b‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro E hE
    rw [covarianceDirichletPolynomial_eq_formal F N β b E (hs E hE).1 (hs E hE).2]
  rw [he]
  exact hb Y D hY hD N hN F hF β b hβ hbcoef s

theorem twistMellinPolynomial_model_subset_prime_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y D : ℝ, 2 ≤ Y → 2 ≤ D →
      ∀ N : ℕ, 2 ≤ N → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ σ : ℝ, 0 ≤ σ → ∀ t : ℝ, ∀ b : ℕ → ℂ,
      (∀ p ∈ F, ‖b p‖ ≤ 1) → ∀ s : Finset ShortModel,
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖twistMellinPolynomial F (Finset.Icc 1 N)
          (formalCovarianceCoefficient b E) σ t‖ ^ 2) ≤
        C * (2 * D) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) *
          ((F.card : ℝ) * Real.log (2 * N) +
            (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ := covariancePolynomial_model_subset_prime_logarithmic
    poisson hMS hH hMertens w hw hw0 hκ
  refine ⟨C, hC, ?_⟩
  intro Y D hY hD N hN F hF σ hσ t b hbcoef s
  let Q : ℕ := ⌊2 * D⌋₊
  have hD0 : 0 < D := by linarith
  have hY0 : 0 < Y := by linarith
  have hQ : 0 < Q := by
    have hQ2 : 2 ≤ Q := Nat.le_floor (by linarith : (2 : ℝ) ≤ 2 * D)
    omega
  have hQD : (Q : ℝ) ≤ 2 * D := Nat.floor_le (by positivity)
  have hFQ : F ⊆ Finset.Icc 1 Q := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hF p hp).1.one_le, Nat.le_floor (hF p hp).2.2.2⟩
  have hβ : ∀ n ∈ Finset.Icc 1 N, ‖covarianceMellinIndexCoefficient σ t n‖ ≤ 1 :=
    fun n hn => covarianceMellinIndexCoefficient_norm_le hσ t (Finset.mem_Icc.mp hn).1
  have hb' : ∀ p ∈ F, ‖covarianceMellinTwistCoefficient Q b σ t p‖ ≤ 1 := by
    intro p hp
    obtain ⟨hp0, hpQ⟩ := Finset.mem_Icc.mp (hFQ hp)
    exact covarianceMellinTwistCoefficient_norm_le hQ hp0 hpQ hσ t b (hbcoef p hp)
  have hbound := hb Y D hY hD N hN F hF
    (covarianceMellinIndexCoefficient σ t) (covarianceMellinTwistCoefficient Q b σ t) hβ hb' s
  have hlog : 0 ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_nonneg (by
      have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
  have hshape := CovarianceFamily.heightShape_nonneg hY0.le (Nat.cast_nonneg N)
  have hB : 0 ≤ C * Y ^ (5 / 6 : ℝ) *
      ((F.card : ℝ) * Real.log (2 * N) +
        (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N) :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hY0.le _))
      (add_nonneg (mul_nonneg (Nat.cast_nonneg F.card) hlog)
        (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (mul_nonneg (mul_nonneg hY0.le hD0.le) (Nat.cast_nonneg N)) _)
          (pow_nonneg hD0.le 8)) hshape))
  have hpow : (Q : ℝ) ^ (4 * σ) ≤ (2 * D) ^ (4 * σ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg Q) hQD (by positivity)
  simp_rw [twistMellinPolynomial_formal_norm_sq hQ]
  calc
    _ = (Q : ℝ) ^ (4 * σ) *
        ∑ E ∈ s, (scaledModelWeight w Y E).re *
          ‖covariancePolynomial F N (covarianceMellinIndexCoefficient σ t)
            (covarianceMellinTwistCoefficient Q b σ t) E.a E.b‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro E hE
      ring
    _ ≤ (Q : ℝ) ^ (4 * σ) *
        (C * Y ^ (5 / 6 : ℝ) *
          ((F.card : ℝ) * Real.log (2 * N) +
            (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N)) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (Nat.cast_nonneg Q) _)
    _ ≤ (2 * D) ^ (4 * σ) *
        (C * Y ^ (5 / 6 : ℝ) *
          ((F.card : ℝ) * Real.log (2 * N) +
            (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N)) :=
      mul_le_mul_of_nonneg_right hpow hB
    _ = _ := by ring

#print axioms covariancePolynomial_model_subset_prime_logarithmic
#print axioms actual_covariance_model_subset_prime_logarithmic
#print axioms twistMellinPolynomial_model_subset_prime_logarithmic

end EllipticFirstMoment
