import EllipticFirstMoment.CovarianceHybrid
import EllipticFirstMoment.CovarianceMellinCompleteMean
import EllipticFirstMoment.PolynomialNonsingularMoment

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# Covariance on actual finite model subsets

The real nonnegative square sum is enlarged only after lattice absolute
summability has been proved for the actual covariance polynomial. The
actual Euler coefficient polynomial is identified on primitive models.
The Mellin endpoint retains Q^(4 sigma), uniformly in frequency and in
the finite subset, for the varying-conductor smoothing application.
Development source awaiting coordinated compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covariancePolynomial_lattice_summable (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (D : Finset ℕ) (N : ℕ) (hD : ∀ d ∈ D, 0 < d) (β b : ℕ → ℂ) :
    Summable (fun v : ℤ × ℤ => w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
      ((‖covariancePolynomial D N β b v.1 v.2‖ ^ 2 : ℝ) : ℂ)) := by
  simp_rw [covariancePolynomial_norm_sq_expansion D N hD, Finset.mul_sum]
  exact summable_sum (fun d₁ _ => summable_sum (fun d₂ _ =>
    summable_sum (fun m _ => summable_sum (fun n _ =>
      covariancePairTerm_lattice_summable hH w A B hA hB m n
        (covarianceTwistQuotient d₁ d₂) (d₁.gcd d₂)
        (covarianceComplexPairWeight β b d₁ d₂ m n)))))

theorem covariancePolynomial_real_lattice_summable (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (D : Finset ℕ) (N : ℕ) (hD : ∀ d ∈ D, 0 < d) (β b : ℕ → ℂ) :
    Summable (fun v : ℤ × ℤ => (w ((v.1 : ℝ) / A, (v.2 : ℝ) / B)).re *
      ‖covariancePolynomial D N β b v.1 v.2‖ ^ 2) := by
  have hs := covariancePolynomial_lattice_summable hH w A B hA hB D N hD β b
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] using (Complex.hasSum_re hs.hasSum).summable

theorem covariancePolynomialAverage_norm_eq_real_tsum
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (D : Finset ℕ) (N : ℕ) (β b : ℕ → ℂ) :
    ‖covariancePolynomialAverage w A B D N β b‖ =
      (∑' v : ℤ × ℤ, (w ((v.1 : ℝ) / A, (v.2 : ℝ) / B)).re *
        ‖covariancePolynomial D N β b v.1 v.2‖ ^ 2) / (A * B) := by
  have he : covariancePolynomialAverage w A B D N β b =
      (((∑' v : ℤ × ℤ, (w ((v.1 : ℝ) / A, (v.2 : ℝ) / B)).re *
        ‖covariancePolynomial D N β b v.1 v.2‖ ^ 2) / (A * B) : ℝ) : ℂ) := by
    unfold covariancePolynomialAverage
    rw [Complex.ofReal_div, Complex.ofReal_tsum]
    apply congrArg (fun z : ℂ => z / ((A * B : ℝ) : ℂ))
    apply tsum_congr
    intro v
    rw [Complex.ofReal_mul, ← hw]
  rw [he]
  exact Complex.norm_of_nonneg (div_nonneg
    (tsum_nonneg (fun v => mul_nonneg (hw0 _) (sq_nonneg _))) (mul_pos hA hB).le)

theorem covariancePolynomial_subset_average_le (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (D : Finset ℕ) (N : ℕ) (hD : ∀ d ∈ D, 0 < d) (β b : ℕ → ℂ)
    (s : Finset ShortModel) :
    (∑ E ∈ s, (w ((E.a : ℝ) / A, (E.b : ℝ) / B)).re *
      ‖covariancePolynomial D N β b E.a E.b‖ ^ 2) / (A * B) ≤
      ‖covariancePolynomialAverage w A B D N β b‖ := by
  let S := s.map PolynomialNonsingular.modelEquiv.toEmbedding
  have he : (∑ E ∈ s, (w ((E.a : ℝ) / A, (E.b : ℝ) / B)).re *
      ‖covariancePolynomial D N β b E.a E.b‖ ^ 2) =
      ∑ v ∈ S, (w ((v.1 : ℝ) / A, (v.2 : ℝ) / B)).re *
        ‖covariancePolynomial D N β b v.1 v.2‖ ^ 2 := by
    simp only [S, Finset.sum_map, Equiv.toEmbedding_apply, PolynomialNonsingular.modelEquiv]
    rfl
  have hs := covariancePolynomial_real_lattice_summable hH w A B hA hB D N hD β b
  rw [he, covariancePolynomialAverage_norm_eq_real_tsum w hw hw0 A B hA hB]
  exact div_le_div_of_nonneg_right
    (hs.sum_le_tsum S (fun v _ => mul_nonneg (hw0 _) (sq_nonneg _))) (mul_pos hA hB).le

/-- The finite model subset is arbitrary. Positivity is used only after
the polynomial square, never to enlarge an unsquared actual L-series. -/
theorem covariancePolynomial_model_subset_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) → (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ∀ s : Finset ShortModel,
      (∑ E ∈ s, (scaledModelWeight w Y E).re * ‖covariancePolynomial D N β b E.a E.b‖ ^ 2) ≤
        C * Y ^ (5 / 6 : ℝ) * (Y * Q * N) ^ κ *
          ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ := covariancePolynomialAverage_height_bound poisson hMS hH w hκ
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

noncomputable def covarianceDirichletPolynomial (D : Finset ℕ) (N : ℕ)
    (β b : ℕ → ℂ) (E : ShortModel) : ℂ :=
  ∑ d ∈ D, ∑ n ∈ Finset.Icc 1 N, actualCovarianceCoefficient b E d n * β n

theorem covarianceDirichletPolynomial_eq_formal (D : Finset ℕ) (N : ℕ)
    (β b : ℕ → ℂ) (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) :
    covarianceDirichletPolynomial D N β b E = covariancePolynomial D N β b E.a E.b := by
  unfold covarianceDirichletPolynomial covariancePolynomial
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro n hn
  rw [← formalCovarianceCoefficient_eq_actual b E hE hΔ]
  simp only [formalCovarianceCoefficient, formalTwistedCentralCoefficient, ShortModel.discriminant]
  push_cast
  ring

/-- The same bound for actual Euler coefficients on primitive,
nonsingular models. No coefficient equality is assumed at the boundary. -/
theorem actual_covariance_model_subset_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ β b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ 1) → (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re * ‖covarianceDirichletPolynomial D N β b E‖ ^ 2) ≤
        C * Y ^ (5 / 6 : ℝ) * (Y * Q * N) ^ κ *
          ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ := covariancePolynomial_model_subset_height_bound poisson hMS hH w hw hw0 hκ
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
theorem twistMellinPolynomial_model_subset_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ σ : ℝ, 0 ≤ σ → ∀ t : ℝ, ∀ b : ℕ → ℂ, (∀ d ∈ D, ‖b d‖ ≤ 1) →
      ∀ s : Finset ShortModel,
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖twistMellinPolynomial D (Finset.Icc 1 N) (formalCovarianceCoefficient b E) σ t‖ ^ 2) ≤
        C * (Q : ℝ) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * (Y * Q * N) ^ κ *
          ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ := covariancePolynomial_model_subset_height_bound poisson hMS hH w hw hw0 hκ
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
        (C * Y ^ (5 / 6 : ℝ) * (Y * Q * N) ^ κ *
          ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N)) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (Nat.cast_nonneg Q) _)
    _ = _ := by ring

#print axioms covariancePolynomial_lattice_summable
#print axioms covariancePolynomial_real_lattice_summable
#print axioms covariancePolynomialAverage_norm_eq_real_tsum
#print axioms covariancePolynomial_subset_average_le
#print axioms covariancePolynomial_model_subset_height_bound
#print axioms covarianceDirichletPolynomial
#print axioms covarianceDirichletPolynomial_eq_formal
#print axioms actual_covariance_model_subset_height_bound
#print axioms twistMellinPolynomial_model_subset_height_bound

end EllipticFirstMoment
