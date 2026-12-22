import EllipticFirstMoment.UntwistedLongPolynomialBound
import EllipticFirstMoment.UntwistedLongHeadMain
import EllipticFirstMoment.LongFiniteMain

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-! The genuine untwisted long finite mean with its small-head main
term. Both the r>1 part and the r=1 completion are project theorems.
Only the five named classical inputs remain. Awaiting compilation. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical SchwartzMap

namespace UntwistedLong

theorem loss_times_ten_terms_decay {Y R : ℝ} (hY : 1 ≤ Y) (hR : 0 ≤ R)
    (hRY : R ≤ Y ^ LongMainParameters.lengthExponent) :
    (Y * R) ^ LongMainParameters.auxiliaryExponent *
      LongDisplayedError.terms Y R (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ)) ≤
        13 * Y ^ (-(1 / 10000 : ℝ)) := by
  have hY0 := zero_lt_one.trans_le hY
  have hRle : R ≤ Y := hRY.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY
      (by norm_num [LongMainParameters.lengthExponent] :
        LongMainParameters.lengthExponent ≤ 1))
  have hprod : Y * R ≤ Y ^ (2 : ℕ) := by nlinarith
  have hpower : (Y * R) ^ LongMainParameters.auxiliaryExponent ≤
      Y ^ (2 * LongMainParameters.auxiliaryExponent) := by
    calc
      _ ≤ (Y ^ (2 : ℕ)) ^ LongMainParameters.auxiliaryExponent :=
        Real.rpow_le_rpow (by positivity) hprod
          (by norm_num [LongMainParameters.auxiliaryExponent])
      _ = _ := by rw [← Real.rpow_natCast_mul hY0.le]; norm_num
  have hterms := LongDisplayedError.terms_nonneg hY0.le hR
    (by positivity : 0 ≤ Y ^ (1 / 200 : ℝ)) (by positivity : 0 ≤ Y ^ (1 / 100 : ℝ))
  have hlast : Y ^ (2 * LongMainParameters.auxiliaryExponent + -(1 / 800 : ℝ)) ≤
      Y ^ (-(1 / 10000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hY
    (by norm_num [LongMainParameters.auxiliaryExponent])
  calc
    _ ≤ Y ^ (2 * LongMainParameters.auxiliaryExponent) *
        (13 * Y ^ (-(1 / 800 : ℝ))) :=
      mul_le_mul hpower (ten_terms_le hY hR hRY) hterms (by positivity)
    _ = 13 * Y ^ (2 * LongMainParameters.auxiliaryExponent + -(1 / 800 : ℝ)) := by
      rw [Real.rpow_add hY0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlast (by norm_num)

end UntwistedLong

theorem formalPolynomialAverage_small_main_manuscript_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ v : ℝ,
      (1 / 100 : ℝ) ≤ v → v ≤ LongMainParameters.lengthExponent →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      ‖formalPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) ⌊Y ^ v⌋₊ β -
        fourierTwo w 0 0 *
          (∑ h ∈ (Finset.Icc 1 ⌊Y ^ (1 / 100 : ℝ)⌋₊).filter
              (fun h => squarefreePart h = 1),
            β h * (firstMeanActualAverage h : ℂ) / (Real.sqrt h : ℂ))‖ ≤
        C * Y ^ (-(1 / 10000 : ℝ)) := by
  have hη : 0 < LongMainParameters.auxiliaryExponent := by
    norm_num [LongMainParameters.auxiliaryExponent]
  obtain ⟨V₁, C₁, hC₁, hnontrivial⟩ := formalPolynomialAverage_sub_head_ten_term_bound
    poisson hMS hLS hOLS hH hη
  obtain ⟨C₂, hC₂, hheads⟩ := untwistedHeadAverage_small_main_bound poisson hH w hw
  let W := (V₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW : 0 ≤ W := apply_nonneg _ _
  refine ⟨13 * C₁ * W + C₂, by positivity, ?_⟩
  intro Y hY v hv hvmax β hβ
  have hY0 := zero_lt_one.trans_le hY
  let R := Y ^ v
  let N := ⌊R⌋₊
  let H := (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)
  let P := formalPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N β
  let Q := untwistedHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) β H
  let M := fourierTwo w 0 0 *
    (∑ h ∈ (Finset.Icc 1 ⌊Y ^ (1 / 100 : ℝ)⌋₊).filter (fun h => squarefreePart h = 1),
      β h * (firstMeanActualAverage h : ℂ) / (Real.sqrt h : ℂ))
  let T := Y ^ (-(1 / 10000 : ℝ))
  have hR : 1 ≤ R := Real.one_le_rpow hY (by linarith)
  have hR0 := zero_lt_one.trans_le hR
  have hRY : R ≤ Y ^ LongMainParameters.lengthExponent :=
    Real.rpow_le_rpow_of_exponent_le hY hvmax
  have hJ : 1 ≤ Y ^ (1 / 200 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hJY : Y ^ (1 / 200 : ℝ) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY
      (by norm_num : (1 / 200 : ℝ) ≤ 1)
  have hS : 1 ≤ Y ^ (1 / 100 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hSR : Y ^ (1 / 100 : ℝ) ≤ R := Real.rpow_le_rpow_of_exponent_le hY hv
  have hcut := LongMainParameters.cutoff_conditions hY hv hvmax
  have hnon : ‖P - Q‖ ≤ (13 * C₁ * W) * T := by
    have hb := hnontrivial w Y R (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ))
      hY hR hJ hJY hS hSR β hβ
    change ‖P - Q‖ ≤ C₁ * W * (Y * R) ^ LongMainParameters.auxiliaryExponent *
      LongDisplayedError.terms Y R (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ)) at hb
    calc
      _ ≤ C₁ * W * ((Y * R) ^ LongMainParameters.auxiliaryExponent *
          LongDisplayedError.terms Y R (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ))) := by
        simpa only [mul_assoc] using hb
      _ ≤ C₁ * W * (13 * T) := mul_le_mul_of_nonneg_left
        (UntwistedLong.loss_times_ten_terms_decay hY hR0.le hRY) (mul_nonneg hC₁.le hW)
      _ = _ := by ring
  have hhead : ‖Q - M‖ ≤ C₂ * T :=
    hheads Y hY N hcut.1 hcut.2.1 hcut.2.2 β hβ
  change ‖P - M‖ ≤ _
  calc
    _ ≤ ‖P - Q‖ + ‖Q - M‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (13 * C₁ * W) * T + C₂ * T := add_le_add hnon hhead
    _ = _ := by ring

/-- Singular deletion has the same power saving at every allowed long
cutoff. The target is still the genuine complete coefficient main term. -/
theorem formalPolynomialNonsingularAverage_small_main_manuscript_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ v : ℝ,
      (1 / 100 : ℝ) ≤ v → v ≤ LongMainParameters.lengthExponent →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      ‖formalPolynomialNonsingularAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) ⌊Y ^ v⌋₊ β -
        fourierTwo w 0 0 *
          (∑ h ∈ (Finset.Icc 1 ⌊Y ^ (1 / 100 : ℝ)⌋₊).filter
              (fun h => squarefreePart h = 1),
            β h * (firstMeanActualAverage h : ℂ) / (Real.sqrt h : ℂ))‖ ≤
        C * Y ^ (-(1 / 10000 : ℝ)) := by
  obtain ⟨C₁, hC₁, hfull⟩ := formalPolynomialAverage_small_main_manuscript_bound
    poisson hMS hLS hOLS hH w hw
  obtain ⟨C₂, hC₂, hsing⟩ := formalPolynomialAverage_sub_nonsingular_canonical_bound
    hH (η := LongMainParameters.auxiliaryExponent)
      (by norm_num [LongMainParameters.auxiliaryExponent]) w hw
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro Y hY v hv hvmax β hβ
  have hY0 := zero_lt_one.trans_le hY
  let N := ⌊Y ^ v⌋₊
  let P := formalPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N β
  let Q := formalPolynomialNonsingularAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N β
  let M := fourierTwo w 0 0 *
    (∑ h ∈ (Finset.Icc 1 ⌊Y ^ (1 / 100 : ℝ)⌋₊).filter (fun h => squarefreePart h = 1),
      β h * (firstMeanActualAverage h : ℂ) / (Real.sqrt h : ℂ))
  let T := Y ^ (-(1 / 10000 : ℝ))
  have hcut := LongMainParameters.cutoff_conditions hY hv hvmax
  have hp : Y ^ (-(2 / 3 : ℝ)) *
      (N : ℝ) ^ (1 / 2 + LongMainParameters.auxiliaryExponent) ≤ T := by
    calc
      _ = (N : ℝ) ^ (1 / 2 + LongMainParameters.auxiliaryExponent) /
          Y ^ (2 / 3 : ℝ) := by rw [Real.rpow_neg hY0.le]; ring
      _ ≤ T := LongMainParameters.length_power_ratio_bound hY (Nat.cast_nonneg N) hcut.2.2
        (by norm_num [LongMainParameters.auxiliaryExponent])
        (by norm_num [LongMainParameters.lengthExponent, LongMainParameters.auxiliaryExponent])
  have hs : ‖P - Q‖ ≤ C₂ * T := by
    have hb := hsing Y hY N hcut.1 β hβ
    exact hb.trans (by
      calc
        _ = C₂ * (Y ^ (-(2 / 3 : ℝ)) *
            (N : ℝ) ^ (1 / 2 + LongMainParameters.auxiliaryExponent)) := by ring
        _ ≤ C₂ * T := mul_le_mul_of_nonneg_left hp hC₂.le)
  change ‖Q - M‖ ≤ _
  calc
    _ ≤ ‖Q - P‖ + ‖P - M‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖P - Q‖ + ‖P - M‖ := by rw [norm_sub_rev Q P]
    _ ≤ C₂ * T + C₁ * T := add_le_add hs (hfull Y hY v hv hvmax β hβ)
    _ = _ := by ring

#print axioms UntwistedLong.loss_times_ten_terms_decay
#print axioms formalPolynomialAverage_small_main_manuscript_bound
#print axioms formalPolynomialNonsingularAverage_small_main_manuscript_bound

end EllipticFirstMoment
