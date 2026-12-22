import EllipticFirstMoment.LogIndividualTailMean
import EllipticFirstMoment.LogDeletionAverage
import EllipticFirstMoment.ActualLargeConductorDual

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! Logarithmic individual estimates for the actual signed deleted dual.
The finite deletion sum retains its exact Euler product. The individual
moment has arbitrary unit-bounded coefficients, so quadratic twists incur
no extra factor in the main term. Awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- A finite triangle inequality, before applying the proved individual mean. -/
theorem actual_twisted_deleted_family_le_common_mean
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (s : Finset ShortModel) (hs : ∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0)
    (W : ShortModel → ℝ) (hW : ∀ E ∈ s, 0 ≤ W E)
    {d v : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1)
    (hgood : ∀ E ∈ s, ¬ (d : ℤ) ∣ E.discriminant) (hv6 : v.Coprime 6)
    (U B : ℝ)
    (hmean : ∀ k ∈ (EulerDeletion.radical v ^ 2).divisors,
      (∑ E ∈ s, W E * ‖actualSmoothedPolynomial E
        (fun n => (jacobiSym (n : ℤ) d : ℂ))
        ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖) ≤ B) :
    ‖∑ E ∈ s, (W E : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
      deletionWeightProduct v * B := by
  let M (k : ℕ) := EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k /
    Real.sqrt k
  let F (k : ℕ) (E : ShortModel) := ‖actualSmoothedPolynomial E
    (fun n => (jacobiSym (n : ℤ) d : ℂ))
    ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖
  have hM (k : ℕ) : 0 ≤ M k :=
    div_nonneg (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ E ∈ s, ‖(W E : ℂ) * actualTwistedDeletedDual E d v U‖ := norm_sum_le _ _
    _ ≤ ∑ E ∈ s, W E * ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k * F k E := by
      apply Finset.sum_le_sum
      intro E hE
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW E hE)]
      exact mul_le_mul_of_nonneg_left
        (actualTwistedDeletedDual_norm_le_majorant hH hFE hTw E (hs E hE).1
          (hs E hE).2 hd hd24 (hgood E hE) hv6 U) (hW E hE)
    _ = ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k * ∑ E ∈ s, W E * F k E := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro E hE
      ring
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k * B :=
      Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hmean k hk) (hM k))
    _ = deletionWeightProduct v * B := by
      rw [← Finset.sum_mul]
      congr 1
      exact (EulerDeletion.primeDeletionMajorant_sum v).trans (deletionWeightProduct_eq v).symm

theorem actualSmoothedPolynomial_eq_twist_exponential_scale
    (E : ShortModel) (α : ℕ → ℂ) (k d : ℕ) (U : ℝ) :
    actualSmoothedPolynomial E α
      ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U) =
    actualSmoothedPolynomial E α
      (2 * Real.pi * (actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2)) := by
  congr 1
  unfold actualDeletedCovarianceScale
  by_cases hU : U = 0
  · simp [hU]
  · field_simp [Real.pi_ne_zero, hU] <;> ring

/-- The actual infinite dual with the weighted mass left explicit.
Only the classical inputs are external; truncation and Mellin smoothing
are the proved logarithmic estimates from this project. -/
theorem actual_twisted_deleted_family_log_mean
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y R : ℝ, 2 ≤ H → 2 ≤ Y → 2 ≤ R →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ d v : ℕ, d.Prime → d % 24 = 1 → v.Coprime 6 →
      (∀ E ∈ s, ¬ (d : ℤ) ∣ E.discriminant) → ∀ U L : ℝ,
      0 < U → 0 < L → L ≤ (2 * H) ^ B →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ L) →
      let M := ∑ E ∈ s, (scaledModelWeight w Y E).re
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
        C * deletionWeightProduct v *
          (Real.sqrt M * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
            Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
              (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
            M * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L))) := by
  obtain ⟨C₀, hC₀, hmean⟩ := actual_individual_smoothed_family_log_mean
    poisson hMS hH hMertens hGamma w hw hw0 hκ B
  refine ⟨C₀ + 1, by positivity, ?_⟩
  intro H Y R hH2 hY hR s hs d v hd hd24 hv6 hgood U L hU hL hLB hscale
  dsimp only
  let M := ∑ E ∈ s, (scaledModelWeight w Y E).re
  let P := Real.sqrt M * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
    Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
      (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊)
  let Q := M * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L))
  have hM : 0 ≤ M := Finset.sum_nonneg (fun E _ => hw0 _)
  have hJ : 0 < 1 + Real.log (Real.log (2 * H)) := by
    obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hH2
    simpa only [one_div_one_div] using gamma_log_factor_pos hσ hσ1
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hkmean (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors) :
      (∑ E ∈ s, (scaledModelWeight w Y E).re * ‖actualSmoothedPolynomial E
        (fun n => (jacobiSym (n : ℤ) d : ℂ))
        ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖) ≤
      (C₀ + 1) * (P + Q) := by
    have hm := hmean H Y R hH2 hY hR
      (fun n => (jacobiSym (n : ℤ) d : ℂ)) (fun n => norm_jacobi_intCast_le_one _ _)
      s hs (fun E => actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2) L hL hLB
      (fun E hE => mul_pos
        (actualDeletedCovarianceScale_pos hFE E (hs E hE).2 (Nat.pos_of_mem_divisors hk) hU)
        (sq_pos_of_pos (Nat.cast_pos.mpr hd.pos))) (hscale k hk)
    simp_rw [← actualSmoothedPolynomial_eq_twist_exponential_scale] at hm
    have hm' : (∑ E ∈ s, (scaledModelWeight w Y E).re * ‖actualSmoothedPolynomial E
        (fun n => (jacobiSym (n : ℤ) d : ℂ))
        ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖) ≤ C₀ * P + Q := by
      simpa only [M, P, Q, mul_assoc] using hm
    apply hm'.trans
    nlinarith [mul_nonneg hC₀.le hQ]
  have hb := actual_twisted_deleted_family_le_common_mean hH hFE hTw s hs
    (fun E => (scaledModelWeight w Y E).re) (fun E _ => hw0 _)
    hd hd24 hgood hv6 U ((C₀ + 1) * (P + Q)) hkmean
  convert hb using 1 <;> dsimp only [M, P, Q] <;> ring

/-- The large-squareclass tail is evaluated on the actual primitive family. -/
theorem actual_largeConductor_twisted_deleted_log_mean
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hFE : EllipticFunctionalEquationInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y R T : ℝ,
      2 ≤ H → 2 ≤ Y → 2 ≤ R → 1 ≤ T →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      (∀ E ∈ s, T < (conductorSquarefreePart E : ℝ)) →
      ∀ d v : ℕ, d.Prime → d % 24 = 1 → v.Coprime 6 →
      (∀ E ∈ s, ¬ (d : ℤ) ∣ E.discriminant) → ∀ U L : ℝ,
      0 < U → 0 < L → L ≤ (2 * H) ^ B →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ L) →
      let Z := Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
        C * deletionWeightProduct v *
          (Real.sqrt Z * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
            Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
              (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
            Z * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L))) := by
  obtain ⟨C, hC, hmean⟩ := actual_largeConductor_individual_log_mean
    poisson hMS hH hMertens hGamma hdivisor hcond w hw hw0 hc hκ B
  refine ⟨C, hC, ?_⟩
  intro H Y R T hH2 hY hR hT s hs hweight hclass d v hd hd24 hv6 hgood U L hU hL hLB hscale
  dsimp only
  let Z := Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
    Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4
  let Q := Real.sqrt Z * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
    Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
      (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
    Z * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L))
  have hkmean (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors) :
      (∑ E ∈ s, (scaledModelWeight w Y E).re * ‖actualSmoothedPolynomial E
        (fun n => (jacobiSym (n : ℤ) d : ℂ))
        ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖) ≤ C * Q := by
    have hm := hmean H Y R T hH2 hY hR hT
      (fun n => (jacobiSym (n : ℤ) d : ℂ)) (fun n => norm_jacobi_intCast_le_one _ _)
      s hs hweight hclass (fun E => actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2)
      L hL hLB
      (fun E hE => mul_pos
        (actualDeletedCovarianceScale_pos hFE E (hs E hE).2 (Nat.pos_of_mem_divisors hk) hU)
        (sq_pos_of_pos (Nat.cast_pos.mpr hd.pos))) (hscale k hk)
    simp_rw [← actualSmoothedPolynomial_eq_twist_exponential_scale] at hm
    exact hm
  have hb := actual_twisted_deleted_family_le_common_mean hH hFE hTw s hs
    (fun E => (scaledModelWeight w Y E).re) (fun E _ => hw0 _)
    hd hd24 hgood hv6 U (C * Q) hkmean
  convert hb using 1 <;> dsimp only [Z, Q] <;> ring

#print axioms actual_twisted_deleted_family_le_common_mean
#print axioms actualSmoothedPolynomial_eq_twist_exponential_scale
#print axioms actual_twisted_deleted_family_log_mean
#print axioms actual_largeConductor_twisted_deleted_log_mean

end EllipticFirstMoment
