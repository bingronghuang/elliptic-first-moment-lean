import EllipticFirstMoment.UntwistedLongPolynomialBound
import EllipticFirstMoment.LongExponentialTruncation
import EllipticFirstMoment.ActualCompactUpper

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The actual untwisted, nonsingular long exponential mean.
The model sum is formed before its norm. The real smoothing length is
Y^(2/3+1/1000), with the original exp(-2*pi*n/U). Its finite cutoff is
only enlarged by 1/100000, and the omitted exponential tail is proved.
No good-reduction indicator at a twisting prime occurs. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- The original untwisted mean with only the nonsingularity restriction.
The small-prime primitivity mask is already inside formalCoefficient0. -/
noncomputable def untwistedNonsingularFormalMean
    (w : ℝ × ℝ → ℂ) (Y U : ℝ) : ℂ :=
  ∑' E : ShortModel, scaledModelWeight w Y E *
    (if E.discriminant ≠ 0 then formalSmoothedPolynomial E.a E.b (fun _ => 1) U else 0)

/-- Only the generic coefficient-level truncation identity is used here;
there is no specialization of a prime-twisted model average. -/
theorem formalSmoothedPolynomial_untwisted_truncation_le
    (hH : PrimeCubicHasseInput) (a b : ℤ) {U : ℝ} (hU : 0 < U) (R : ℝ) :
    ‖formalSmoothedPolynomial a b (fun _ => 1) U -
      formalWeightedPolynomial a b ⌊R⌋₊ (longExponentialWeight U)‖ ≤
      (2 * U) * Real.exp (-R / (2 * U)) * (1 + 2 * U) := by
  have he : twistCoefficientPhase 1 (longExponentialWeight U) =
      longExponentialWeight U := by
    funext n
    simp [twistCoefficientPhase]
  have hb := formalSmoothedPolynomial_prime_truncation_le hH a b 1 hU R
  rw [he] at hb
  simpa only [twistCoefficientPhase, jacobiSym.one_right, Int.cast_one, one_mul] using hb

theorem untwistedNonsingularFormalMean_truncation_le
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ))
    {Y U : ℝ} (hY : 1 ≤ Y) (hU : 0 < U) (R : ℝ) :
    ‖untwistedNonsingularFormalMean w Y U /
        ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) -
      formalPolynomialNonsingularAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
        ⌊R⌋₊ (longExponentialWeight U)‖ ≤
      144 * ((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((2 * U) * Real.exp (-R / (2 * U)) * (1 + 2 * U)) := by
  let A := Y ^ (1 / 3 : ℝ)
  let B := Real.sqrt Y
  let T := (2 * U) * Real.exp (-R / (2 * U)) * (1 + 2 * U)
  let F : ShortModel → ℂ := fun E =>
    if E.discriminant ≠ 0 then formalSmoothedPolynomial E.a E.b (fun _ => 1) U else 0
  let P : ShortModel → ℂ := fun E =>
    if E.discriminant ≠ 0 then
      formalWeightedPolynomial E.a E.b ⌊R⌋₊ (longExponentialWeight U) else 0
  have hY0 := zero_lt_one.trans_le hY
  have hA : 1 ≤ A := Real.one_le_rpow hY (by norm_num)
  have hB : 1 ≤ B := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hY
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hdiff (E : ShortModel) : ‖F E - P E‖ ≤ T := by
    dsimp only [F, P]
    by_cases hΔ : E.discriminant ≠ 0
    · simp only [if_pos hΔ]
      exact formalSmoothedPolynomial_untwisted_truncation_le hH E.a E.b hU R
    · simpa only [if_neg hΔ, sub_self, norm_zero] using hT
  have hF := (scaledModelWeight_mul_hasSum hw hY0 F).summable
  have hP := (scaledModelWeight_mul_hasSum hw hY0 P).summable
  have he :
      (∑' E : ShortModel, scaledModelWeight w Y E * F E) -
        (∑' E : ShortModel, scaledModelWeight w Y E * P E) =
      ∑' E : ShortModel, scaledModelWeight w Y E * (F E - P E) := by
    rw [← hF.tsum_sub hP]
    exact tsum_congr (fun E => by ring)
  have hp :
      formalPolynomialNonsingularAverage w A B ⌊R⌋₊ (longExponentialWeight U) =
      (∑' E : ShortModel, scaledModelWeight w Y E * P E) / ((A * B : ℝ) : ℂ) := by
    simp only [formalPolynomialNonsingularAverage, scaledModelWeight, A, B,
      Real.sqrt_eq_rpow, P]
  change ‖(∑' E : ShortModel, scaledModelWeight w Y E * F E) / ((A * B : ℝ) : ℂ) -
    formalPolynomialNonsingularAverage w A B ⌊R⌋₊ (longExponentialWeight U)‖ ≤ _
  rw [hp, ← sub_div, he, PolynomialNonsingular.model_tsum_eq]
  have hb := sampled_schwartz_bounded_average_norm_le w hA hB
    (fun z : ℤ × ℤ => F ⟨z.1, z.2⟩ - P ⟨z.1, z.2⟩) hT
      (fun z => hdiff ⟨z.1, z.2⟩)
  simpa only [scaledModelWeight, A, B, Real.sqrt_eq_rpow] using hb

/-- A fixed compact Schwartz weight has an actual untwisted long mean of
order Y^(5/6), after removing singular integer models. -/
theorem untwistedNonsingularFormalMean_long_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ‖untwistedNonsingularFormalMean w Y (Y ^ (2 / 3 + 1 / 1000 : ℝ))‖ ≤
        C * Y ^ (5 / 6 : ℝ) := by
  obtain ⟨C₁, hC₁, hpoly⟩ := formalPolynomialNonsingularAverage_long_uniform_bound
    poisson hMS hLS hOLS hH w hw
  obtain ⟨C₂, hC₂, htail⟩ := LongMainParameters.exponential_truncation_error_bound
  let W := ((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW : 0 ≤ W := apply_nonneg _ _
  let C := 144 * W * C₂ + C₁
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Y hY
  have hY0 := zero_lt_one.trans_le hY
  let U := Y ^ (2 / 3 + 1 / 1000 : ℝ)
  let R := Y ^ LongMainParameters.lengthExponent
  let P := formalPolynomialNonsingularAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
    ⌊R⌋₊ (longExponentialWeight U)
  let M := untwistedNonsingularFormalMean w Y U
  let AB := Y ^ (1 / 3 : ℝ) * Real.sqrt Y
  have hU : 0 < U := Real.rpow_pos_of_pos hY0 _
  have hAB : 0 < AB := by dsimp only [AB]; positivity
  have hdecay : Y ^ (-(1 / 10000 : ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hY
      (by norm_num : -(1 / 10000 : ℝ) ≤ 0)
  have htail' : (2 * U) * Real.exp (-R / (2 * U)) * (1 + 2 * U) ≤ C₂ :=
    (htail Y hY).trans ((mul_le_mul_of_nonneg_left hdecay hC₂.le).trans_eq (mul_one _))
  have htrunc : ‖M / (AB : ℂ) - P‖ ≤ 144 * W * C₂ := by
    have hb := untwistedNonsingularFormalMean_truncation_le hH w hw hY hU R
    exact hb.trans (mul_le_mul_of_nonneg_left htail' (by positivity))
  have hnorm : ‖M / (AB : ℂ)‖ ≤ C := by
    calc
      _ ≤ ‖M / (AB : ℂ) - P‖ + ‖P‖ := norm_le_norm_sub_add _ _
      _ ≤ 144 * W * C₂ + C₁ :=
        add_le_add htrunc (hpoly Y hY (longExponentialWeight U) (longExponentialWeight_norm_le hU))
      _ = C := rfl
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hAB] at hnorm
  have hb := (div_le_iff₀ hAB).mp hnorm
  have hABeq : AB = Y ^ (5 / 6 : ℝ) := by
    dsimp only [AB]
    rw [Real.sqrt_eq_rpow]
    exact model_scales_product hY0
  rw [hABeq] at hb
  exact hb

/-- The original manuscript weight keeps (X/4)^(1/3) and sqrt(X/27).
This is the unsigned long-polynomial bound needed for the new upper
completion, with its norm taken after the complete nonsingular sum. -/
theorem formalSmoothedNonsingularSum_long_height_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ‖∑' E : ShortModel, ActualCompactUpper.heightModelWeight w X E *
        (if E.discriminant ≠ 0 then
          formalSmoothedPolynomial E.a E.b (fun _ => 1) (X ^ (2 / 3 + 1 / 1000 : ℝ))
        else 0)‖ ≤ C * X ^ (5 / 6 : ℝ) := by
  let w' := scaledSchwartzTwo w ((4 : ℝ) ^ (1 / 3 : ℝ)) (Real.sqrt 27)
    (by positivity) (by positivity)
  have hw' : HasCompactSupport (w' : ℝ × ℝ → ℂ) :=
    PolynomialNonsingular.scaledSchwartzTwo_hasCompactSupport w hw _ _ _ _
  obtain ⟨C, hC, hb⟩ := untwistedNonsingularFormalMean_long_bound
    poisson hMS hLS hOLS hH w' hw'
  refine ⟨C, hC, ?_⟩
  intro X hX
  rw [ActualCompactUpper.heightModelWeight_eq_scaled w (zero_lt_one.trans_le hX)]
  exact hb X hX

#print axioms untwistedNonsingularFormalMean
#print axioms formalSmoothedPolynomial_untwisted_truncation_le
#print axioms untwistedNonsingularFormalMean_truncation_le
#print axioms untwistedNonsingularFormalMean_long_bound
#print axioms formalSmoothedNonsingularSum_long_height_bound

end EllipticFirstMoment
