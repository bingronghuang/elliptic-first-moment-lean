import EllipticFirstMoment.LogIndividualMellin
import EllipticFirstMoment.ActualWeightedSmoothedBound
import EllipticFirstMoment.LogConductorTailScaled

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! The individual smoothed mean on a large conductor class.
The actual infinite series is connected to the finite Mellin polynomial
by the proved exponential tail. Awaiting coordinated compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actualSmoothedPolynomial_eq_exponentialScale (E : ShortModel)
    (α : ℕ → ℂ) {V : ℝ} (hV : 0 < V) :
    actualSmoothedPolynomial E α (2 * Real.pi * V) =
      ∑' n : ℕ, ((E.curve.LFunction n : ℂ) / (n : ℂ)) * α n *
        (Real.exp (-(n : ℝ) / V) : ℂ) := by
  unfold actualSmoothedPolynomial
  apply tsum_congr
  intro n
  congr 2
  field_simp [Real.pi_ne_zero, hV.ne'] <;> ring

theorem actualIndividualFinitePolynomial_truncation_le
    (hH : PrimeCubicHasseInput) (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1)
    {V L R : ℝ} (hV : 0 < V) (hL : 0 < L) (hVL : V ≤ L) :
    ‖actualSmoothedPolynomial E α (2 * Real.pi * V) -
      actualIndividualFinitePolynomial E α V ⌊R⌋₊‖ ≤
      (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L) := by
  have ht := (actual_coefficient_exponential_tail_le hH E hE hΔ α hα hL hV hVL (R := R)).2
  have he : actualIndividualFinitePolynomial E α V ⌊R⌋₊ =
      ∑ n ∈ Finset.range (⌊R⌋₊ + 1), ((E.curve.LFunction n : ℂ) / (n : ℂ)) * α n *
        (Real.exp (-(n : ℝ) / V) : ℂ) := by
    unfold actualIndividualFinitePolynomial
    apply Finset.sum_subset
    · intro n hn
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
    · intro n hn hnot
      have hn0 : n = 0 := by
        have hnN := Finset.mem_range.mp hn
        simp only [Finset.mem_Icc] at hnot
        omega
      subst n
      simp only [Nat.cast_zero, div_zero, zero_mul]
  rw [actualSmoothedPolynomial_eq_exponentialScale E α hV, he]
  exact ht

/-- The finite squared polynomial is bounded before Cauchy is applied
on the original actual family. The two mass factors remain explicit. -/
theorem actual_individual_smoothed_family_log_mean
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y R : ℝ, 2 ≤ H → 2 ≤ Y → 2 ≤ R →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ V : ShortModel → ℝ, ∀ L : ℝ,
      0 < L → L ≤ (2 * H) ^ B →
      (∀ E ∈ s, 0 < V E) → (∀ E ∈ s, V E ≤ L) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualSmoothedPolynomial E α (2 * Real.pi * V E)‖) ≤
        C * Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re) *
          (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
          Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
            (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
          (∑ E ∈ s, (scaledModelWeight w Y E).re) *
            ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)) := by
  obtain ⟨C, hC, hb⟩ := actualIndividualFinitePolynomial_sqrt_loglog_bound
    poisson hMS hH hMertens hGamma w hw hw0 hκ B
  refine ⟨C, hC, ?_⟩
  intro H Y R hH2 hY hR α hα s hs V L hL hLB hV hVL
  let W (E : ShortModel) := (scaledModelWeight w Y E).re
  let P (E : ShortModel) := ‖actualIndividualFinitePolynomial E α (V E) ⌊R⌋₊‖
  let T := (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)
  have hW : ∀ E ∈ s, 0 ≤ W E := fun E _ => hw0 _
  have hpoint (E : ShortModel) (hE : E ∈ s) :
      ‖actualSmoothedPolynomial E α (2 * Real.pi * V E)‖ ≤ P E + T := by
    have ht := actualIndividualFinitePolynomial_truncation_le hH E
      (hs E hE).1 (hs E hE).2 α hα (hV E hE) hL (hVL E hE) (R := R)
    exact (norm_le_norm_sub_add _ (actualIndividualFinitePolynomial E α (V E) ⌊R⌋₊)).trans
      ((add_le_add ht le_rfl).trans_eq (by dsimp only [P, T]; ring))
  have hfinite := hb H Y hH2 hY ⌊R⌋₊ (Nat.le_floor hR) α (fun n _ => hα n)
    s hs V L hL hLB hV hVL
  calc
    _ ≤ ∑ E ∈ s, W E * (P E + T) :=
      Finset.sum_le_sum (fun E hE => mul_le_mul_of_nonneg_left (hpoint E hE) (hW E hE))
    _ = (∑ E ∈ s, W E * P E) + (∑ E ∈ s, W E) * T := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (Real.sqrt (∑ E ∈ s, W E) * Real.sqrt (∑ E ∈ s, W E * P E ^ 2)) +
        (∑ E ∈ s, W E) * T :=
      add_le_add (ActualWeightedSmoothedBound.weighted_cauchy s W P hW) le_rfl
    _ ≤ Real.sqrt (∑ E ∈ s, W E) *
        (C * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
          Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
            (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊)) +
        (∑ E ∈ s, W E) * T :=
      add_le_add (mul_le_mul_of_nonneg_left hfinite (Real.sqrt_nonneg _)) le_rfl
    _ = _ := by dsimp only [W, T]; ring

/-- The logarithmic conductor tail is applied to the actual family,
and the ordinary individual moment has no twist-size main-term factor. -/
theorem actual_largeConductor_individual_log_mean
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hGamma : ClassicalGammaVerticalLogInput) (hdivisor : LogDivisorMeanInput)
    (hcond : EllipticArithmeticConductorInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y R T : ℝ,
      2 ≤ H → 2 ≤ Y → 2 ≤ R → 1 ≤ T →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      (∀ E ∈ s, T < (conductorSquarefreePart E : ℝ)) →
      ∀ V : ShortModel → ℝ, ∀ L : ℝ,
      0 < L → L ≤ (2 * H) ^ B →
      (∀ E ∈ s, 0 < V E) → (∀ E ∈ s, V E ≤ L) →
      let Z := Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4
      (∑ E ∈ s, (scaledModelWeight w Y E).re *
        ‖actualSmoothedPolynomial E α (2 * Real.pi * V E)‖) ≤
        C * (Real.sqrt Z * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
          Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
            (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊) +
          Z * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L))) := by
  obtain ⟨C₀, hC₀, hmean⟩ := actual_individual_smoothed_family_log_mean
    poisson hMS hH hMertens hGamma w hw hw0 hκ B
  obtain ⟨C₁, hC₁, htail⟩ := log_compact_scaledModelWeight_conductor_tail_mass
    hdivisor hcond w w.continuous hc
  refine ⟨C₀ * Real.sqrt C₁ + C₁, by positivity, ?_⟩
  intro H Y R T hH2 hY hR hT α hα s hs hweight hclass V L hL hLB hV hVL
  dsimp only
  let Z := Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
    Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4
  let P := (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
    Real.sqrt (Real.log (⌊R⌋₊ : ℝ) +
      (Y * (⌊R⌋₊ : ℝ)) ^ κ * CovarianceFamily.heightShape Y ⌊R⌋₊)
  let Q := (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)
  have hmass := htail Y T (by linarith) hT s (fun E hE => (hs E hE).2) hweight hclass
  have hsqrt : Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re) ≤ Real.sqrt C₁ * Real.sqrt Z := by
    calc
      _ ≤ Real.sqrt (C₁ * Z) := Real.sqrt_le_sqrt hmass
      _ = _ := Real.sqrt_mul hC₁.le _
  have hJ : 0 < 1 + Real.log (Real.log (2 * H)) := by
    obtain ⟨hσ, hσ1⟩ := covariance_log_line_range hH2
    simpa only [one_div_one_div] using gamma_log_factor_pos hσ hσ1
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hZ : 0 ≤ Z := by
    have := Real.log_nonneg hT
    have := Real.log_nonneg (show 1 ≤ Y by linarith)
    dsimp only [Z]
    positivity
  have hm := hmean H Y R hH2 hY hR α hα s hs V L hL hLB hV hVL
  calc
    _ ≤ C₀ * Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re) * P +
        (∑ E ∈ s, (scaledModelWeight w Y E).re) * Q := by
      simpa only [P, Q, mul_assoc] using hm
    _ ≤ C₀ * (Real.sqrt C₁ * Real.sqrt Z) * P + (C₁ * Z) * Q :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hC₀.le) hP)
        (mul_le_mul_of_nonneg_right hmass hQ)
    _ ≤ (C₀ * Real.sqrt C₁ + C₁) * (Real.sqrt Z * P + Z * Q) := by
      have h₁ : 0 ≤ C₁ * (Real.sqrt Z * P) := by positivity
      have h₂ : 0 ≤ C₀ * Real.sqrt C₁ * (Z * Q) := by positivity
      apply sub_nonneg.mp
      convert add_nonneg h₁ h₂ using 1 <;> ring
    _ = _ := by dsimp only [Z, P, Q]; ring

#print axioms actualSmoothedPolynomial_eq_exponentialScale
#print axioms actualIndividualFinitePolynomial_truncation_le
#print axioms actual_individual_smoothed_family_log_mean
#print axioms actual_largeConductor_individual_log_mean

end EllipticFirstMoment
