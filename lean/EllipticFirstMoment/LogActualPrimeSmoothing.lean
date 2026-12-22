import EllipticFirstMoment.LogActualPrimeCovarianceHybrid
import EllipticFirstMoment.MassMellinSmoothing
import EllipticFirstMoment.ActualSignedDualSmoothing

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-! Actual conductor smoothing with the Gamma mass kept explicit.
The prime family cardinality K is retained in the complete term K log(2N).
This source requires fresh compilation. -/

namespace EllipticFirstMoment

open MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem twistMellinPolynomial_model_integral_prime_logarithmic_of_mass
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y D : ℝ, 2 ≤ Y → 2 ≤ D → ∀ N : ℕ, 2 ≤ N →
      ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ σ MΓ : ℝ, 0 < σ → σ ≤ 1 → 0 < MΓ →
      (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ → ∀ b : ℕ → ℂ, (∀ d ∈ F, ‖b d‖ ≤ 1) →
      ∀ s : Finset ShortModel,
      (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
        ∑ E ∈ s, (scaledModelWeight w Y E).re *
          ‖twistMellinPolynomial F (Finset.Icc 1 N)
            (formalCovarianceCoefficient b E) σ t‖ ^ 2) ≤
        MΓ *
          (C * (2 * D) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * ((F.card : ℝ) * Real.log (2 * N) + (Y * D * N) ^ κ *
            (D : ℝ) ^ 8 * CovarianceFamily.heightShape Y N)) := by
  obtain ⟨C, hC, hbound⟩ := twistMellinPolynomial_model_subset_prime_logarithmic
    poisson hMS hH hMertens w hw hw0 hκ
  refine ⟨C, hC, ?_⟩
  intro Y D hY hD N hN F hF σ MΓ hσ hσ1 hΓ hMass b hb s
  let G : ℝ → ℝ := fun t => ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  let P : ShortModel → ℝ → ℂ := fun E =>
    twistMellinPolynomial F (Finset.Icc 1 N) (formalCovarianceCoefficient b E) σ
  let W : ShortModel → ℝ := fun E => (scaledModelWeight w Y E).re
  let B : ℝ := C * (2 * D) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * ((F.card : ℝ) * Real.log (2 * N) + (Y * D * N) ^ κ *
    (D : ℝ) ^ 8 * CovarianceFamily.heightShape Y N)
  have hYpos : 0 < Y := by linarith
  have hDpos : 0 < D := by linarith
  have hlog : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by
    have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by linarith : 0 ≤ 2 * D) _))
        (Real.rpow_nonneg hYpos.le _))
      (add_nonneg (mul_nonneg (Nat.cast_nonneg F.card) hlog)
        (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg
            (mul_nonneg (mul_nonneg hYpos.le hDpos.le) (Nat.cast_nonneg N)) _)
            (pow_nonneg hDpos.le 8))
          (CovarianceFamily.heightShape_nonneg hYpos.le (Nat.cast_nonneg N))))
  have hdpos : ∀ d ∈ F, 0 < d := fun d hd => (hF d hd).1.pos
  have hnpos : ∀ n ∈ Finset.Icc 1 N, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hi (E : ShortModel) : Integrable (fun t : ℝ => W E * (‖P E t‖ ^ 2 * G t)) :=
    (Gamma_weighted_sq_integrable hσ hσ1
      (twistMellinPolynomial_continuous F (Finset.Icc 1 N) hdpos hnpos
        (formalCovarianceCoefficient b E) σ)
      (twistMellinPolynomial_norm_le F (Finset.Icc 1 N) hdpos hnpos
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
        (hbound Y D hY hD N hN F hF σ hσ.le t b hb s) (norm_nonneg _))
    _ = (∫ t : ℝ, G t) * B := integral_mul_const B G
    _ ≤ MΓ * B := mul_le_mul_of_nonneg_right
      hMass hB
    _ = _ := rfl

/-- The actual finite covariance polynomial now satisfies the full
hybrid bound, including all Mellin constants. The only geometric premise
is the explicit upper bound for its actual conductor scale. -/
theorem actualDeletedCovariancePolynomial_moment_prime_logarithmic_of_mass
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y D : ℝ, 2 ≤ Y → 2 ≤ D → ∀ N : ℕ, 2 ≤ N →
      ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ v k r : ℕ, 0 < k → ∀ U Vmax σ MΓ : ℝ, 0 < U → 0 < Vmax → 0 < σ → σ ≤ 1 → 0 < MΓ →
      (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ →
      (∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualDeletedCovariancePolynomial F v k r U N E‖ ^ 2) ≤
        (C * MΓ ^ 2) * Vmax ^ (2 * σ) * (2 * D) ^ (4 * σ) *
          Y ^ (5 / 6 : ℝ) * ((F.card : ℝ) * Real.log (2 * N) + (Y * D * N) ^ κ *
          (D : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C₀, hC₀, hintegral⟩ := twistMellinPolynomial_model_integral_prime_logarithmic_of_mass
    poisson hMS hH hMertens w hw hw0 hκ
  refine ⟨(1 / (2 * Real.pi)) ^ 2 * C₀, by positivity, ?_⟩
  intro Y D hY hD N hN F hF s hs v k r hk U Vmax σ MΓ hU hV hσ hσ1 hΓ hMass hscale
  have hpoly := actualDeletedCovariancePolynomial_moment_le_of_mass hFE s s (fun E hE => hE)
    (fun E hE => (hs E hE).1) (fun E hE => (hs E hE).2) F
    (fun d hd => (hF d hd).1.pos) N v k r hk hU
    (fun E => (scaledModelWeight w Y E).re) (fun E hE => hw0 _) hV hscale hσ hσ1 hΓ hMass
  have hi := hintegral Y D hY hD N hN F hF σ MΓ hσ hσ1 hΓ hMass
    (deletedTwistCovarianceWeight v k r)
    (fun d hd => norm_deletedTwistCovarianceWeight_le_one v k r d) s
  apply hpoly.trans
  calc
    _ ≤ (1 / (2 * Real.pi)) ^ 2 * MΓ * Vmax ^ (2 * σ) *
        (MΓ *
          (C₀ * (2 * D) ^ (4 * σ) * Y ^ (5 / 6 : ℝ) * ((F.card : ℝ) * Real.log (2 * N) + (Y * D * N) ^ κ *
            (D : ℝ) ^ 8 * CovarianceFamily.heightShape Y N))) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

/-- The square-root form retains the exact logarithmic main term. -/
theorem actualDeletedCovariancePolynomial_sqrt_prime_logarithmic_of_mass
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y D : ℝ, 2 ≤ Y → 2 ≤ D → ∀ N : ℕ, 2 ≤ N →
      ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ v k r : ℕ, 0 < k → ∀ U Vmax σ MΓ : ℝ, 0 < U → 0 < Vmax → 0 < σ → σ ≤ 1 → 0 < MΓ →
      (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ →
      (∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax) →
      Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualDeletedCovariancePolynomial F v k r U N E‖ ^ 2) ≤
        (C * MΓ) * Vmax ^ σ * (2 * D) ^ (2 * σ) *
          Y ^ (5 / 12 : ℝ) * Real.sqrt ((F.card : ℝ) * Real.log (2 * N) + (Y * D * N) ^ κ *
          (D : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hbound⟩ := actualDeletedCovariancePolynomial_moment_prime_logarithmic_of_mass
    poisson hMS hH hMertens hFE w hw hw0 hκ
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro Y D hY hD N hN F hF s hs v k r hk U Vmax σ MΓ hU hV hσ hσ1 hΓ hMass hscale
  have hYpos : 0 < Y := by linarith
  have hDpos : 0 < D := by linarith
  have hlog : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by
    have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hB : 0 ≤ (F.card : ℝ) * Real.log (2 * N) + (Y * D * N) ^ κ *
      (D : ℝ) ^ 8 * CovarianceFamily.heightShape Y N := by
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg F.card) hlog)
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg
          (mul_nonneg (mul_nonneg hYpos.le hDpos.le) (Nat.cast_nonneg N)) _)
          (pow_nonneg hDpos.le 8))
        (CovarianceFamily.heightShape_nonneg hYpos.le (Nat.cast_nonneg N)))
  have hvpow : (Vmax ^ σ) ^ 2 = Vmax ^ (2 * σ) := by
    rw [← Real.rpow_mul_natCast hV.le]
    congr 1 <;> norm_num <;> ring
  have hqpow : ((2 * D) ^ (2 * σ)) ^ 2 = (2 * D) ^ (4 * σ) := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2 * D)]
    congr 1 <;> norm_num <;> ring
  have hypow : (Y ^ (5 / 12 : ℝ)) ^ 2 = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_mul_natCast hYpos.le]
    norm_num
  have hfac : 0 ≤ (Real.sqrt C * MΓ) * Vmax ^ σ * (2 * D) ^ (2 * σ) *
      Y ^ (5 / 12 : ℝ) :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg C) hΓ.le)
          (Real.rpow_nonneg hV.le σ))
        (Real.rpow_nonneg (by linarith : 0 ≤ 2 * D) _))
      (Real.rpow_nonneg hYpos.le _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hfac (Real.sqrt_nonneg _), ?_⟩
  have hp : ((Real.sqrt C * MΓ) * Vmax ^ σ * (2 * D) ^ (2 * σ) *
        Y ^ (5 / 12 : ℝ) * Real.sqrt ((F.card : ℝ) * Real.log (2 * N) +
          (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N)) ^ (2 : ℕ) =
      (C * MΓ ^ 2) * Vmax ^ (2 * σ) * (2 * D) ^ (4 * σ) *
        Y ^ (5 / 6 : ℝ) * ((F.card : ℝ) * Real.log (2 * N) +
          (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N) := by
    simp only [mul_pow, Real.sq_sqrt hC.le, hvpow, hqpow, hypow, Real.sq_sqrt hB]
  exact (hbound Y D hY hD N hN F hF s hs v k r hk U Vmax σ MΓ
    hU hV hσ hσ1 hΓ hMass hscale).trans_eq hp.symm

#print axioms twistMellinPolynomial_model_integral_prime_logarithmic_of_mass
#print axioms actualDeletedCovariancePolynomial_moment_prime_logarithmic_of_mass
#print axioms actualDeletedCovariancePolynomial_sqrt_prime_logarithmic_of_mass

end EllipticFirstMoment
