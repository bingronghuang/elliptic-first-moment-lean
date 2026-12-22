import EllipticFirstMoment.UntwistedLongFiniteMain
import EllipticFirstMoment.UntwistedLongCompleteMean
import EllipticFirstMoment.UntwistedLongSmoothedBound

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-! The untwisted part of lf:main, with singular models omitted.
The exponential and sharp cutoffs have the genuine positive Euler
constant. All error estimates are proved within the project.
This source awaits root-controlled compilation and axiom review. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical SchwartzMap

theorem untwistedNonsingularFormalMean_long_smoothed_main
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ‖untwistedNonsingularFormalMean w Y (Y ^ (2 / 3 + 1 / 1000 : ℝ)) /
          ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) -
        fourierTwo w 0 0 *
          ((SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct : ℝ) : ℂ)‖ ≤
        C * Y ^ (-(1 / 10000 : ℝ)) := by
  obtain ⟨C₀, hC₀, hfinite⟩ := formalPolynomialNonsingularAverage_small_main_manuscript_bound
    poisson hMS hLS hOLS hH w hw
  obtain ⟨C₁, hC₁, htail⟩ := LongMainParameters.exponential_truncation_error_bound
  let q := ((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let W := (smallPrimeWeightedSeriesConstant (1 / 8)) ^ 2 * largePrimeAbsoluteEulerProduct (1 / 8)
  let Ct := 144 * q * C₁
  let Cm := ‖fourierTwo w 0 0‖ * (((2 * Real.pi) ^ (1 / 8 : ℝ) + 1) * W)
  let C := C₀ + Ct + Cm + 1
  have hq : 0 ≤ q := apply_nonneg _ _
  have hW : 0 ≤ W := mul_nonneg (sq_nonneg _)
    (largePrimeAbsoluteEulerProduct_pos hH (by norm_num : (1 / 8 : ℝ) < 1 / 4)).le
  have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
  have hCm : 0 ≤ Cm := by dsimp only [Cm]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro Y hY
  let U := Y ^ (2 / 3 + 1 / 1000 : ℝ)
  let R := Y ^ LongMainParameters.lengthExponent
  let N := ⌊R⌋₊
  let S := Y ^ (1 / 100 : ℝ)
  let F := fourierTwo w 0 0
  let P := formalPolynomialNonsingularAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
    N (longExponentialWeight U)
  let M : ℂ := ∑ h ∈ (Finset.Icc 1 ⌊S⌋₊).filter (fun h => squarefreePart h = 1),
    longExponentialWeight U h * (firstMeanActualAverage h : ℂ) / (Real.sqrt h : ℂ)
  let E : ℂ := ((SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct : ℝ) : ℂ)
  let T := Y ^ (-(1 / 10000 : ℝ))
  have hY0 := zero_lt_one.trans_le hY
  have hU : 0 < U := Real.rpow_pos_of_pos hY0 _
  have hS : 1 ≤ S := Real.one_le_rpow hY (by norm_num)
  have hT : 0 ≤ T := Real.rpow_nonneg hY0.le _
  have hfin : ‖P - F * M‖ ≤ C₀ * T := hfinite Y hY LongMainParameters.lengthExponent
    (by norm_num [LongMainParameters.lengthExponent]) le_rfl
    (longExponentialWeight U) (longExponentialWeight_norm_le hU)
  have htrunc :
      ‖untwistedNonsingularFormalMean w Y U /
          ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) - P‖ ≤ Ct * T := by
    calc
      _ ≤ 144 * q * ((2 * U) * Real.exp (-R / (2 * U)) * (1 + 2 * U)) :=
        untwistedNonsingularFormalMean_truncation_le hH w hw hY hU R
      _ ≤ 144 * q * (C₁ * T) := mul_le_mul_of_nonneg_left (htail Y hY) (by positivity)
      _ = Ct * T := by dsimp only [Ct]; ring
  have hmean : ‖F * M - F * E‖ ≤ Cm * T := by
    have hs : ‖M - E‖ ≤ ((2 * Real.pi / U) ^ (1 / 8 : ℝ) + S ^ (-(1 / 8 : ℝ))) * W :=
      untwistedFirstMean_head_smoothing_euler_bound hH (θ := (1 / 8 : ℝ))
        (by norm_num) (by norm_num) hS hU
    have hp := LongMainParameters.complete_smoothing_error_bound hY
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ ‖F‖ * (((2 * Real.pi / U) ^ (1 / 8 : ℝ) + S ^ (-(1 / 8 : ℝ))) * W) :=
        mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ ≤ ‖F‖ * ((((2 * Real.pi) ^ (1 / 8 : ℝ) + 1) * T) * W) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hW) (norm_nonneg _)
      _ = Cm * T := by dsimp only [Cm, F]; ring
  have hpoly : ‖P - F * E‖ ≤ (C₀ + Cm) * T := by
    calc
      _ ≤ ‖P - F * M‖ + ‖F * M - F * E‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₀ * T + Cm * T := add_le_add hfin hmean
      _ = _ := by ring
  change ‖untwistedNonsingularFormalMean w Y U /
    ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) - F * E‖ ≤ _
  calc
    _ ≤ ‖untwistedNonsingularFormalMean w Y U /
          ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) - P‖ +
        ‖P - F * E‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Ct * T + (C₀ + Cm) * T := add_le_add htrunc hpoly
    _ ≤ C * T := by dsimp only [C]; nlinarith

theorem formalPolynomialNonsingularAverage_long_sharp_main
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ‖formalPolynomialNonsingularAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
          ⌊Y ^ (2 / 3 + 1 / 1000 : ℝ)⌋₊ (fun _ => 1) -
        fourierTwo w 0 0 *
          ((SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct : ℝ) : ℂ)‖ ≤
        C * Y ^ (-(1 / 10000 : ℝ)) := by
  obtain ⟨C₀, hC₀, hfinite⟩ := formalPolynomialNonsingularAverage_small_main_manuscript_bound
    poisson hMS hLS hOLS hH w hw
  let W := (smallPrimeWeightedSeriesConstant (1 / 8)) ^ 2 * largePrimeAbsoluteEulerProduct (1 / 8)
  let Cm := ‖fourierTwo w 0 0‖ * W
  let C := C₀ + Cm + 1
  have hW : 0 ≤ W := mul_nonneg (sq_nonneg _)
    (largePrimeAbsoluteEulerProduct_pos hH (by norm_num : (1 / 8 : ℝ) < 1 / 4)).le
  have hCm : 0 ≤ Cm := mul_nonneg (norm_nonneg _) hW
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro Y hY
  let N := ⌊Y ^ (2 / 3 + 1 / 1000 : ℝ)⌋₊
  let S := Y ^ (1 / 100 : ℝ)
  let F := fourierTwo w 0 0
  let P := formalPolynomialNonsingularAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N (fun _ => 1)
  let M : ℂ := ∑ h ∈ (Finset.Icc 1 ⌊S⌋₊).filter (fun h => squarefreePart h = 1),
    (firstMeanActualAverage h : ℂ) / (Real.sqrt h : ℂ)
  let E : ℂ := ((SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct : ℝ) : ℂ)
  let T := Y ^ (-(1 / 10000 : ℝ))
  have hY0 := zero_lt_one.trans_le hY
  have hS : 1 ≤ S := Real.one_le_rpow hY (by norm_num)
  have hT : 0 ≤ T := Real.rpow_nonneg hY0.le _
  have hfin : ‖P - F * M‖ ≤ C₀ * T := by
    simpa only [one_mul] using hfinite Y hY (2 / 3 + 1 / 1000 : ℝ)
      (by norm_num) (by norm_num [LongMainParameters.lengthExponent])
      (fun _ => 1) (fun _ => by norm_num)
  have hmean : ‖F * M - F * E‖ ≤ Cm * T := by
    have hs : ‖M - E‖ ≤ S ^ (-(1 / 8 : ℝ)) * W :=
      untwistedFirstMean_head_sharp_euler_bound hH (θ := (1 / 8 : ℝ))
        (by norm_num) (by norm_num) hS
    have hp : S ^ (-(1 / 8 : ℝ)) ≤ T := by
      dsimp only [S, T]
      rw [← Real.rpow_mul hY0.le]
      exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ ‖F‖ * (S ^ (-(1 / 8 : ℝ)) * W) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ ≤ ‖F‖ * (T * W) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp hW) (norm_nonneg _)
      _ = Cm * T := by dsimp only [Cm, F]; ring
  change ‖P - F * E‖ ≤ _
  calc
    _ ≤ ‖P - F * M‖ + ‖F * M - F * E‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₀ * T + Cm * T := add_le_add hfin hmean
    _ ≤ C * T := by dsimp only [C]; nlinarith

theorem untwistedLongFirstMeanConstant_re_pos (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : 0 < (fourierTwo w 0 0).re) :
    0 < (fourierTwo w 0 0 *
      ((SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct : ℝ) : ℂ)).re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  with_reducible
    exact mul_pos (a := (fourierTwo w 0 0).re)
      (b := SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct) hw
      (mul_pos (a := SmallPrime.completeSmallPrimeEulerMean)
        (b := largePrimeFirstMomentProduct) SmallPrime.completeSmallPrimeEulerMean_pos
        (largePrimeFirstMomentProduct_pos hH))

#print axioms untwistedNonsingularFormalMean_long_smoothed_main
#print axioms formalPolynomialNonsingularAverage_long_sharp_main
#print axioms untwistedLongFirstMeanConstant_re_pos

end EllipticFirstMoment
