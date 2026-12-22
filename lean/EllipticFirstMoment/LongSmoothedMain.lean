import EllipticFirstMoment.LongFiniteMain

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# The original exponentially smoothed long first mean

This is lf:main at A=Y^(1/3), B=sqrt(Y). Its left side is the actual
rawTwistFormalMean with the manuscript's one kappa mask, Jacobi twist,
good-reduction restriction and exp(-2*pi*n/U). Its constant is the
proved Euler product of the actual complete coefficients.
Only the five named classical analytic/arithmetic inputs remain.
Source awaiting root-controlled compilation and independent review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem rawTwistFormalMean_long_smoothed_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, ∀ hd : d.Prime,
      3 < d → d % 24 = 1 →
      letI : Fact d.Prime := ⟨hd⟩
      ‖rawTwistFormalMean w Y d (Y ^ (2 / 3 + 1 / 1000 : ℝ)) /
          ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) -
        fourierTwo w 0 0 *
          ((SmallPrime.completeSmallPrimeEulerMean * twistedLargePrimeFirstMomentProduct d : ℝ) : ℂ)‖ ≤
        C * (d : ℝ) ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
  obtain ⟨C₀, hC₀, hfinite⟩ := primeTwistedPolynomialAverage_small_main_manuscript_bound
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
  intro Y hY d hd hd3 hd24
  letI : Fact d.Prime := ⟨hd⟩
  let U := Y ^ (2 / 3 + 1 / 1000 : ℝ)
  let R := Y ^ LongMainParameters.lengthExponent
  let N := ⌊R⌋₊
  let S := Y ^ (1 / 100 : ℝ)
  let F := fourierTwo w 0 0
  let P := primeTwistedPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
    d N (longExponentialWeight U)
  let M : ℂ := ∑ h ∈ (Finset.Icc 1 ⌊S⌋₊).filter (fun h => squarefreePart h = 1),
    longExponentialWeight U h * (primeTwistedFirstMeanActualAverage d hd h : ℂ) / (Real.sqrt h : ℂ)
  let E : ℂ := ((SmallPrime.completeSmallPrimeEulerMean * twistedLargePrimeFirstMomentProduct d : ℝ) : ℂ)
  let T := Y ^ (-(1 / 10000 : ℝ))
  let D := (d : ℝ) ^ (100 : ℝ)
  have hY0 := zero_lt_one.trans_le hY
  have hU : 0 < U := Real.rpow_pos_of_pos hY0 _
  have hS : 1 ≤ S := Real.one_le_rpow hY (by norm_num)
  have hT : 0 ≤ T := Real.rpow_nonneg hY0.le _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.one_lt.le
  have hD : 1 ≤ D := Real.one_le_rpow hd1 (by norm_num)
  have hcut := LongMainParameters.cutoff_conditions (v := LongMainParameters.lengthExponent)
    hY (by norm_num [LongMainParameters.lengthExponent]) le_rfl
  have hfin : ‖P - F * M‖ ≤ C₀ * D * T := hfinite Y hY d hd hd3 hd24 N
    hcut.1 hcut.2.1 hcut.2.2 (longExponentialWeight U) (longExponentialWeight_norm_le hU)
  have htrunc :
      ‖rawTwistFormalMean w Y d U / ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) - P‖ ≤
        Ct * D * T := by
    calc
      _ ≤ 144 * q * ((2 * U) * Real.exp (-R / (2 * U)) * (1 + 2 * U)) :=
        rawTwistFormalMean_truncation_le hH w hY hU d R
      _ ≤ 144 * q * (C₁ * T) := mul_le_mul_of_nonneg_left (htail Y hY) (by positivity)
      _ = Ct * T := by dsimp only [Ct]; ring
      _ ≤ Ct * D * T := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hCt hD) hT
  have hmean : ‖F * M - F * E‖ ≤ Cm * D * T := by
    have hs : ‖M - E‖ ≤ ((2 * Real.pi / U) ^ (1 / 8 : ℝ) + S ^ (-(1 / 8 : ℝ))) * W :=
      primeTwistedFirstMean_head_smoothing_euler_bound hH (θ := (1 / 8 : ℝ))
        (by norm_num) (by norm_num) hd hd3 hd24 hS hU
    have hp := LongMainParameters.complete_smoothing_error_bound hY
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ ‖F‖ * (((2 * Real.pi / U) ^ (1 / 8 : ℝ) + S ^ (-(1 / 8 : ℝ))) * W) :=
        mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ ≤ ‖F‖ * ((((2 * Real.pi) ^ (1 / 8 : ℝ) + 1) * T) * W) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hW) (norm_nonneg _)
      _ = Cm * T := by dsimp only [Cm, F]; ring
      _ ≤ Cm * D * T := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hCm hD) hT
  have hpoly : ‖P - F * E‖ ≤ (C₀ + Cm) * D * T := by
    calc
      _ ≤ ‖P - F * M‖ + ‖F * M - F * E‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₀ * D * T + Cm * D * T := add_le_add hfin hmean
      _ = _ := by ring
  change ‖rawTwistFormalMean w Y d U / ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) - F * E‖ ≤ _
  calc
    _ ≤ ‖rawTwistFormalMean w Y d U / ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) - P‖ +
        ‖P - F * E‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Ct * D * T + (C₀ + Cm) * D * T := add_le_add htrunc hpoly
    _ ≤ C * D * T := by dsimp only [C]; nlinarith [mul_nonneg (zero_le_one.trans hD) hT]

#print axioms rawTwistFormalMean_long_smoothed_bound

end EllipticFirstMoment
