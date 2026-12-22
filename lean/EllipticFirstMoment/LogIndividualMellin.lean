import EllipticFirstMoment.LogActualCovarianceHybrid
import EllipticFirstMoment.LogShortSecond
import EllipticFirstMoment.MassMellinSmoothing
import EllipticFirstMoment.ActualCovarianceLogLine

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! Individual Mellin smoothing with arbitrary common coefficients.
The twist character is placed in the index coefficient, so there is no
twist-length loss in the main term. The actual varying scale is kept on
the original primitive family. Awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open MeasureTheory
open scoped BigOperators Classical SchwartzMap

noncomputable def actualIndividualFinitePolynomial (E : ShortModel)
    (α : ℕ → ℂ) (V : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((E.curve.LFunction n : ℂ) / (n : ℂ)) * α n *
    (Real.exp (-(n : ℝ) / V) : ℂ)

theorem individualMellinPolynomial_eq (E : ShortModel) (α : ℕ → ℂ)
    (N : ℕ) (σ t : ℝ) :
    twistMellinPolynomial {1} (Finset.Icc 1 N)
      (fun _ n => formalTwistedCentralCoefficient E.a E.b α n) σ t =
      formalWeightedPolynomial E.a E.b N
        (fun n => α n * covarianceMellinIndexCoefficient σ t n) := by
  simp only [twistMellinPolynomial, Finset.sum_singleton, Nat.cast_one,
    Complex.one_cpow, one_mul, formalWeightedPolynomial]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [formalTwistedCentralCoefficient, covarianceMellinIndexCoefficient]
  ring

theorem individualMellin_model_subset_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ N : ℕ, 2 ≤ N →
      ∀ α : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      ∀ σ : ℝ, 0 ≤ σ → ∀ t : ℝ, ∀ s : Finset ShortModel,
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖twistMellinPolynomial {1} (Finset.Icc 1 N)
          (fun _ n => formalTwistedCentralCoefficient E.a E.b α n) σ t‖ ^ 2) ≤
        C * Y ^ (5 / 6 : ℝ) *
          (Real.log N + (Y * N) ^ κ * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C, hC, hb⟩ := covariancePolynomial_model_subset_height_logarithmic
    poisson hMS hH hMertens w hw hw0 hκ
  refine ⟨C, hC, ?_⟩
  intro Y hY N hN α hα σ hσ t s
  have hβ : ∀ n ∈ Finset.Icc 1 N,
      ‖α n * covarianceMellinIndexCoefficient σ t n‖ ≤ 1 := by
    intro n hn
    rw [norm_mul]
    exact (mul_le_mul (hα n hn)
      (covarianceMellinIndexCoefficient_norm_le hσ t (Finset.mem_Icc.mp hn).1)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hb' := hb Y hY 1 N (by decide) hN {1} (by simp) (by simp)
    (fun n => α n * covarianceMellinIndexCoefficient σ t n) (fun _ => 1) hβ (by simp) s
  simpa only [individualMellinPolynomial_eq, covariancePolynomial_singleton_one,
    Nat.cast_one, one_mul, mul_one, one_pow] using hb'

theorem actualIndividualFinitePolynomial_moment_logarithmic_of_mass
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ N : ℕ, 2 ≤ N →
      ∀ α : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ V : ShortModel → ℝ, ∀ Vmax σ MΓ : ℝ,
      0 < Vmax → (∀ E ∈ s, 0 < V E) → (∀ E ∈ s, V E ≤ Vmax) →
      0 < σ → σ ≤ 1 → 0 < MΓ →
      (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ →
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualIndividualFinitePolynomial E α (V E) N‖ ^ 2) ≤
        C * MΓ ^ 2 * Vmax ^ (2 * σ) * Y ^ (5 / 6 : ℝ) *
          (Real.log N + (Y * N) ^ κ * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C₀, hC₀, hpoly⟩ := individualMellin_model_subset_logarithmic
    poisson hMS hH hMertens w hw hw0 hκ
  refine ⟨(1 / (2 * Real.pi)) ^ 2 * C₀, by positivity, ?_⟩
  intro Y hY N hN α hα s hs V Vmax σ MΓ hVmax hV hVV hσ hσ1 hΓ hMass
  let a (E : ShortModel) (_d n : ℕ) := formalTwistedCentralCoefficient E.a E.b α n
  let W (E : ShortModel) := (scaledModelWeight w Y E).re
  let G (t : ℝ) := ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
  let P (E : ShortModel) := twistMellinPolynomial {1} (Finset.Icc 1 N) (a E) σ
  let B : ℝ := C₀ * Y ^ (5 / 6 : ℝ) *
    (Real.log N + (Y * N) ^ κ * CovarianceFamily.heightShape Y N)
  have hYpos : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N by omega))
  have hB : 0 ≤ B := by
    have := CovarianceFamily.heightShape_nonneg hYpos.le (Nat.cast_nonneg N)
    dsimp only [B]
    positivity
  have hd : ∀ d ∈ ({1} : Finset ℕ), 0 < d := by simp
  have hn : ∀ n ∈ Finset.Icc 1 N, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hi (E : ShortModel) : Integrable (fun t : ℝ => W E * (‖P E t‖ ^ 2 * G t)) :=
    (Gamma_weighted_sq_integrable hσ hσ1
      (twistMellinPolynomial_continuous {1} (Finset.Icc 1 N) hd hn (a E) σ)
      (twistMellinPolynomial_norm_le {1} (Finset.Icc 1 N) hd hn (a E) σ)).const_mul (W E)
  have hInt : Integrable (fun t : ℝ => G t * ∑ E ∈ s, W E * ‖P E t‖ ^ 2) := by
    apply (integrable_finsetSum s (fun E _ => hi E)).congr
    apply Filter.Eventually.of_forall
    intro t
    change (∑ E ∈ s, W E * (‖P E t‖ ^ 2 * G t)) = G t * ∑ E ∈ s, W E * ‖P E t‖ ^ 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E hE
    ring
  have hG : Integrable G := (Gamma_verticalIntegrable hσ hσ1).norm
  have hIntegral : (∫ t : ℝ, G t * ∑ E ∈ s, W E * ‖P E t‖ ^ 2) ≤ MΓ * B := by
    calc
      _ ≤ ∫ t : ℝ, G t * B := integral_mono hInt (hG.mul_const B)
        (fun t => mul_le_mul_of_nonneg_left
          (hpoly Y hY N hN α hα σ hσ.le t s) (norm_nonneg _))
      _ = (∫ t : ℝ, G t) * B := integral_mul_const B G
      _ ≤ MΓ * B := mul_le_mul_of_nonneg_right hMass hB
  have hfinite := finite_twist_family_smoothing_le_of_mass s s (fun E hE => hE)
    {1} (Finset.Icc 1 N) hd hn a W V (fun E _ => hw0 _) hV hVmax hVV hσ hσ1 hΓ hMass
  have he (E : ShortModel) (hE : E ∈ s) :
      (∑ d ∈ ({1} : Finset ℕ), ∑ n ∈ Finset.Icc 1 N, a E d n *
        (Real.exp (-((n : ℝ) / (V E * (d : ℝ) ^ 2))) : ℂ)) =
        actualIndividualFinitePolynomial E α (V E) N := by
    simp only [Finset.sum_singleton, Nat.cast_one, one_pow, mul_one, a,
      formalTwistedCentralCoefficient_eq_actual E (hs E hE).1 (hs E hE).2,
      actualIndividualFinitePolynomial, neg_div]
  have heq : (∑ E ∈ s, W E * ‖∑ d ∈ ({1} : Finset ℕ),
      ∑ n ∈ Finset.Icc 1 N, a E d n *
        (Real.exp (-((n : ℝ) / (V E * (d : ℝ) ^ 2))) : ℂ)‖ ^ 2) =
      ∑ E ∈ s, W E * ‖actualIndividualFinitePolynomial E α (V E) N‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro E hE
    rw [he E hE]
  rw [heq] at hfinite
  apply hfinite.trans
  have hh := mul_le_mul_of_nonneg_left hIntegral
    (show 0 ≤ (1 / (2 * Real.pi)) ^ 2 * MΓ * Vmax ^ (2 * σ) by positivity)
  convert hh using 1 <;> dsimp only [B] <;> ring

theorem actualIndividualFinitePolynomial_sqrt_loglog_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 2 ≤ H → 2 ≤ Y →
      ∀ N : ℕ, 2 ≤ N → ∀ α : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ 1) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ V : ShortModel → ℝ, ∀ Vmax : ℝ,
      0 < Vmax → Vmax ≤ (2 * H) ^ B →
      (∀ E ∈ s, 0 < V E) → (∀ E ∈ s, V E ≤ Vmax) →
      Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualIndividualFinitePolynomial E α (V E) N‖ ^ 2) ≤
        C * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
          Real.sqrt (Real.log N + (Y * N) ^ κ * CovarianceFamily.heightShape Y N) := by
  obtain ⟨C₀, hC₀, hmoment⟩ := actualIndividualFinitePolynomial_moment_logarithmic_of_mass
    poisson hMS hH hMertens w hw hw0 hκ
  obtain ⟨CΓ, hCΓ, hmass⟩ := hGamma
  refine ⟨Real.sqrt C₀ * CΓ * Real.exp B, by positivity, ?_⟩
  intro H Y hH2 hY N hN α hα s hs V Vmax hVmax hVB hV hVV
  obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hH2
  have hJ : 0 < 1 + Real.log (Real.log (2 * H)) := by
    simpa only [one_div_one_div] using gamma_log_factor_pos hσ hσ1
  have hMass : (∫ t : ℝ,
      ‖Complex.Gamma (((1 / Real.log (2 * H) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤
      CΓ * (1 + Real.log (Real.log (2 * H))) := by
    simpa only [one_div_one_div] using hmass (1 / Real.log (2 * H)) hσ hσ1
  have hm := hmoment Y hY N hN α hα s hs V Vmax (1 / Real.log (2 * H))
    (CΓ * (1 + Real.log (Real.log (2 * H)))) hVmax hV hVV hσ hσ1 (mul_pos hCΓ hJ) hMass
  have hYpos : 0 < Y := by linarith
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N by omega))
  have hshape : 0 ≤ Real.log N + (Y * N) ^ κ * CovarianceFamily.heightShape Y N := by
    have := CovarianceFamily.heightShape_nonneg hYpos.le (Nat.cast_nonneg N)
    positivity
  have hp := rpow_reciprocal_log_le (by linarith : 1 < 2 * H) hVmax hVB
  have hpow : (Vmax ^ (1 / Real.log (2 * H))) ^ (2 : ℕ) =
      Vmax ^ (2 * (1 / Real.log (2 * H))) := by
    rw [← Real.rpow_mul_natCast hVmax.le]
    congr 1 <;> norm_num <;> ring
  have hYpow : (Y ^ (5 / 12 : ℝ)) ^ (2 : ℕ) = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_mul_natCast hYpos.le]
    norm_num
  have hsqrt : Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re *
      ‖actualIndividualFinitePolynomial E α (V E) N‖ ^ 2) ≤
      Real.sqrt C₀ * (CΓ * (1 + Real.log (Real.log (2 * H)))) *
        Vmax ^ (1 / Real.log (2 * H)) * Y ^ (5 / 12 : ℝ) *
          Real.sqrt (Real.log N + (Y * N) ^ κ * CovarianceFamily.heightShape Y N) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hC₀.le, Real.sq_sqrt hshape, hpow, hYpow] using hm
  apply hsqrt.trans
  have hcoef := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ Real.sqrt C₀ * (CΓ * (1 + Real.log (Real.log (2 * H)))) by positivity)
  have hfinal := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (show 0 ≤ Y ^ (5 / 12 : ℝ) by positivity))
    (Real.sqrt_nonneg (Real.log N + (Y * N) ^ κ * CovarianceFamily.heightShape Y N))
  convert hfinal using 1 <;> ring

#print axioms individualMellinPolynomial_eq
#print axioms individualMellin_model_subset_logarithmic
#print axioms actualIndividualFinitePolynomial_moment_logarithmic_of_mass
#print axioms actualIndividualFinitePolynomial_sqrt_loglog_bound

end EllipticFirstMoment
