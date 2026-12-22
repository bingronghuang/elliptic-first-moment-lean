import EllipticFirstMoment.LongDisplayedError
import EllipticFirstMoment.LongHeadMainParameters
import EllipticFirstMoment.UntwistedPowerfulTail
import EllipticFirstMoment.PolynomialNonsingularMoment

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-! The untwisted long polynomial on the actual integer-model family.
The whole r=1 branch is bounded by the proved untwisted row estimate
with S=1. The r>1 branch uses the actual ten-term bound. No estimate
for a prime-twisted mean is specialized at d=1. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace UntwistedLong

theorem ten_terms_le {Y N : ℝ} (hY : 1 ≤ Y) (hN : 0 ≤ N)
    (hNY : N ≤ Y ^ LongMainParameters.lengthExponent) :
    LongDisplayedError.terms Y N (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ)) ≤
      13 * Y ^ (-(1 / 800 : ℝ)) := by
  have hY0 := zero_lt_one.trans_le hY
  let J := Y ^ (1 / 200 : ℝ)
  let S := Y ^ (1 / 100 : ℝ)
  have hJ : 0 ≤ J := Real.rpow_nonneg hY0.le _
  have hS : 1 ≤ S := Real.one_le_rpow hY (by norm_num)
  have hS0 := zero_lt_one.trans_le hS
  have hhead := LongMainParameters.head_terms_bound hY hN hNY
  have hfallback := LongMainParameters.fallback_terms_bound hY hN hNY
  have hF := LongDisplayedError.fallback_eq (Y := Y) (U := N)
    (J := J) (S := S) (e := (1 / 100 : ℝ)) hY0 hS0
  rw [show (1 / 4 - 1 / 100 : ℝ) = 6 / 25 by norm_num] at hF
  have h6 := LongDisplayedError.term_nonneg hY0.le hN hJ hS0.le (6 : Fin 10)
  have h7 := LongDisplayedError.term_nonneg hY0.le hN hJ hS0.le (7 : Fin 10)
  have h8 := LongDisplayedError.term_nonneg hY0.le hN hJ hS0.le (8 : Fin 10)
  have h9 := LongDisplayedError.term_nonneg hY0.le hN hJ hS0.le (9 : Fin 10)
  have hpower : 1 ≤ S ^ (1 / 100 : ℝ) := Real.one_le_rpow hS (by norm_num)
  have h67 : 2 * LongDisplayedError.term Y N J S 6 +
      LongDisplayedError.term Y N J S 7 ≤
      (2 * LongDisplayedError.term Y N J S 6 +
        LongDisplayedError.term Y N J S 7) * S ^ (1 / 100 : ℝ) :=
    le_mul_of_one_le_right (by linarith) hpower
  change LongFallbackHead.fallbackTerms (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
    N S (6 / 25) ≤ _ at hfallback
  rw [hF] at hfallback
  change LongHead.terms Y N J S ≤ _ at hhead
  change LongDisplayedError.terms Y N J S ≤ _
  rw [LongDisplayedError.terms_decompose]
  linarith

theorem loss_times_ten_terms_le {Y : ℝ} (hY : 1 ≤ Y) :
    (Y * Y ^ LongMainParameters.lengthExponent) ^ LongMainParameters.auxiliaryExponent *
      LongDisplayedError.terms Y (Y ^ LongMainParameters.lengthExponent)
        (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ)) ≤ 13 := by
  have hY0 := zero_lt_one.trans_le hY
  have hR : 0 ≤ Y ^ LongMainParameters.lengthExponent := Real.rpow_nonneg hY0.le _
  have hRY : Y ^ LongMainParameters.lengthExponent ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY
      (by norm_num [LongMainParameters.lengthExponent] :
        LongMainParameters.lengthExponent ≤ 1)
  have hprod : Y * Y ^ LongMainParameters.lengthExponent ≤ Y ^ (2 : ℕ) := by nlinarith
  have hpower : (Y * Y ^ LongMainParameters.lengthExponent) ^
      LongMainParameters.auxiliaryExponent ≤
      Y ^ (2 * LongMainParameters.auxiliaryExponent) := by
    calc
      _ ≤ (Y ^ (2 : ℕ)) ^ LongMainParameters.auxiliaryExponent :=
        Real.rpow_le_rpow (by positivity) hprod
          (by norm_num [LongMainParameters.auxiliaryExponent])
      _ = _ := by rw [← Real.rpow_natCast_mul hY0.le]; norm_num
  have hterms := LongDisplayedError.terms_nonneg hY0.le hR
    (by positivity : 0 ≤ Y ^ (1 / 200 : ℝ)) (by positivity : 0 ≤ Y ^ (1 / 100 : ℝ))
  have hlast : Y ^ (2 * LongMainParameters.auxiliaryExponent + -(1 / 800 : ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hY
      (by norm_num [LongMainParameters.auxiliaryExponent] :
        2 * LongMainParameters.auxiliaryExponent + -(1 / 800 : ℝ) ≤ 0)
  calc
    _ ≤ Y ^ (2 * LongMainParameters.auxiliaryExponent) *
        (13 * Y ^ (-(1 / 800 : ℝ))) :=
      mul_le_mul hpower (ten_terms_le hY hR le_rfl) hterms (by positivity)
    _ = 13 * Y ^ (2 * LongMainParameters.auxiliaryExponent + -(1 / 800 : ℝ)) := by
      rw [Real.rpow_add hY0]
      ring
    _ ≤ 13 * 1 := mul_le_mul_of_nonneg_left hlast (by norm_num)
    _ = 13 := by ring

theorem length_ratio_le_one {Y N a b : ℝ} (hY : 1 ≤ Y) (hN : 0 ≤ N)
    (hNY : N ≤ Y ^ LongMainParameters.lengthExponent) (ha : 0 ≤ a)
    (hab : LongMainParameters.lengthExponent * a - b ≤ -(1 / 10000 : ℝ)) :
    N ^ a / Y ^ b ≤ 1 := by
  refine (LongMainParameters.length_power_ratio_bound hY hN hNY ha hab).trans ?_
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hY
    (by norm_num : -(1 / 10000 : ℝ) ≤ 0)

end UntwistedLong

/-- One constant controls every bounded coefficient phase at the long
cutoff used for exponential truncation. -/
theorem formalPolynomialAverage_long_uniform_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ α : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
        ⌊Y ^ LongMainParameters.lengthExponent⌋₊ α‖ ≤ C := by
  obtain ⟨K, hK, hbox⟩ := hw.isBounded.exists_pos_norm_le
  have hsupport (z : ℝ × ℝ) (hz : w z ≠ 0) : |z.1| ≤ K ∧ |z.2| ≤ K := by
    have hzK : ‖z‖ ≤ K := hbox z (subset_closure hz)
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le z).trans hzK,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le z).trans hzK⟩
  have heps : 0 < LongMainParameters.auxiliaryExponent := by
    norm_num [LongMainParameters.auxiliaryExponent]
  obtain ⟨V₁, C₁, hC₁, hnontrivial⟩ := formalPolynomialAverage_sub_head_ten_term_bound
    poisson hMS hLS hOLS hH heps
  obtain ⟨V₂, C₂, hC₂, hheads⟩ := untwistedHeadAverage_large_bound hH
    (δ := 0) (by norm_num) (by norm_num) heps
  let W₁ := (V₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let W₂ := (2 * K + 1) ^ 2 * (SchwartzMap.seminorm ℂ 0 0) w +
    (2 * K + 1) * (V₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW₁ : 0 ≤ W₁ := apply_nonneg _ _
  have hW₂ : 0 ≤ W₂ := by
    dsimp only [W₂]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (apply_nonneg _ _))
      (mul_nonneg (by linarith) (apply_nonneg _ _))
  refine ⟨13 * C₁ * W₁ + 3 * C₂ * W₂ + 1, by positivity, ?_⟩
  intro Y hY α hα
  let R := Y ^ LongMainParameters.lengthExponent
  let N := ⌊R⌋₊
  let H := (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)
  let P := formalPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α
  let M := untwistedHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) α H
  have hY0 := zero_lt_one.trans_le hY
  have hR : 1 ≤ R := Real.one_le_rpow hY
    (by norm_num [LongMainParameters.lengthExponent])
  have hR0 := zero_lt_one.trans_le hR
  have hN : (N : ℝ) ≤ R := Nat.floor_le hR0.le
  have hA : 1 ≤ Y ^ (1 / 3 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hB : 1 ≤ Real.sqrt Y := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hY
  have hJ : 1 ≤ Y ^ (1 / 200 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hJY : Y ^ (1 / 200 : ℝ) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY
      (by norm_num : (1 / 200 : ℝ) ≤ 1)
  have hS : 1 ≤ Y ^ (1 / 100 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hSR : Y ^ (1 / 100 : ℝ) ≤ R := Real.rpow_le_rpow_of_exponent_le hY
    (by norm_num [LongMainParameters.lengthExponent])
  have hnon : ‖P - M‖ ≤ 13 * C₁ * W₁ := by
    have hb := hnontrivial w Y R (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ))
      hY hR hJ hJY hS hSR α hα
    change ‖P - M‖ ≤ C₁ * W₁ * (Y * R) ^ LongMainParameters.auxiliaryExponent *
      LongDisplayedError.terms Y R (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ)) at hb
    calc
      _ ≤ C₁ * W₁ * ((Y * R) ^ LongMainParameters.auxiliaryExponent *
          LongDisplayedError.terms Y R (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ))) := by
        simpa only [mul_assoc] using hb
      _ ≤ C₁ * W₁ * 13 := mul_le_mul_of_nonneg_left
        (UntwistedLong.loss_times_ten_terms_le hY) (mul_nonneg hC₁.le hW₁)
      _ = _ := by ring
  have hhead : ‖M‖ ≤ 3 * C₂ * W₂ := by
    have hb := hheads w K (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) 1 R
      hK.le hA hB (by norm_num) hR0 hsupport α H (fun h _ => hα h) (by
        intro h hh
        obtain ⟨hhI, hhhead⟩ := Finset.mem_filter.mp hh
        obtain ⟨hh1, hhN⟩ := Finset.mem_Icc.mp hhI
        exact ⟨by omega, hhhead, by exact_mod_cast hh1, (Nat.cast_le.mpr hhN).trans hN⟩)
    have hp₁ : (1 / Y ^ (1 / 3 : ℝ)) * R ^ LongMainParameters.auxiliaryExponent ≤ 1 := by
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using
        UntwistedLong.length_ratio_le_one (a := LongMainParameters.auxiliaryExponent)
          (b := (1 / 3 : ℝ)) hY hR0.le le_rfl
          (by norm_num [LongMainParameters.auxiliaryExponent])
          (by norm_num [LongMainParameters.lengthExponent, LongMainParameters.auxiliaryExponent] :
            LongMainParameters.lengthExponent * LongMainParameters.auxiliaryExponent -
              (1 / 3 : ℝ) ≤ -(1 / 10000 : ℝ))
    have hp₂ : R ^ (1 / 2 + LongMainParameters.auxiliaryExponent) / Real.sqrt Y ≤ 1 := by
      rw [Real.sqrt_eq_rpow]
      exact UntwistedLong.length_ratio_le_one hY hR0.le le_rfl
        (by norm_num [LongMainParameters.auxiliaryExponent])
        (by norm_num [LongMainParameters.lengthExponent, LongMainParameters.auxiliaryExponent])
    simp only [neg_zero, Real.rpow_zero] at hb
    change ‖M‖ ≤ C₂ * W₂ *
      (1 + (1 / Y ^ (1 / 3 : ℝ)) * R ^ LongMainParameters.auxiliaryExponent +
        R ^ (1 / 2 + LongMainParameters.auxiliaryExponent) / Real.sqrt Y) at hb
    exact hb.trans (by nlinarith [mul_nonneg hC₂.le hW₂])
  change ‖P‖ ≤ _
  calc
    _ ≤ ‖P - M‖ + ‖M‖ := norm_le_norm_sub_add P M
    _ ≤ 13 * C₁ * W₁ + 3 * C₂ * W₂ := add_le_add hnon hhead
    _ ≤ _ := by linarith

/-- Actual singular deletion preserves the uniform normalized long bound. -/
theorem formalPolynomialNonsingularAverage_long_uniform_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ α : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) →
      ‖formalPolynomialNonsingularAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
        ⌊Y ^ LongMainParameters.lengthExponent⌋₊ α‖ ≤ C := by
  obtain ⟨C₁, hC₁, hfull⟩ := formalPolynomialAverage_long_uniform_bound
    poisson hMS hLS hOLS hH w hw
  obtain ⟨C₂, hC₂, hsing⟩ := formalPolynomialAverage_sub_nonsingular_canonical_bound
    hH (η := LongMainParameters.auxiliaryExponent)
      (by norm_num [LongMainParameters.auxiliaryExponent]) w hw
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro Y hY α hα
  have hY0 := zero_lt_one.trans_le hY
  let N := ⌊Y ^ LongMainParameters.lengthExponent⌋₊
  have hR : 1 ≤ Y ^ LongMainParameters.lengthExponent := Real.one_le_rpow hY
    (by norm_num [LongMainParameters.lengthExponent])
  have hN1 : 1 ≤ N := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hR)
  have hNpos : 0 < N := by omega
  have hN : (N : ℝ) ≤ Y ^ LongMainParameters.lengthExponent :=
    Nat.floor_le (by positivity)
  have hp : Y ^ (-(2 / 3 : ℝ)) *
      (N : ℝ) ^ (1 / 2 + LongMainParameters.auxiliaryExponent) ≤ 1 := by
    calc
      _ = (N : ℝ) ^ (1 / 2 + LongMainParameters.auxiliaryExponent) /
          Y ^ (2 / 3 : ℝ) := by rw [Real.rpow_neg hY0.le]; ring
      _ ≤ 1 := UntwistedLong.length_ratio_le_one hY (Nat.cast_nonneg N) hN
        (by norm_num [LongMainParameters.auxiliaryExponent])
        (by norm_num [LongMainParameters.lengthExponent, LongMainParameters.auxiliaryExponent])
  have hs := hsing Y hY N hNpos α hα
  have hs' : ‖formalPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α -
      formalPolynomialNonsingularAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α‖ ≤ C₂ := by
    refine hs.trans ?_
    calc
      _ = C₂ * (Y ^ (-(2 / 3 : ℝ)) *
          (N : ℝ) ^ (1 / 2 + LongMainParameters.auxiliaryExponent)) := by ring
      _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left hp hC₂.le
      _ = C₂ := mul_one _
  let P := formalPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α
  let Q := formalPolynomialNonsingularAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α
  change ‖Q‖ ≤ _
  calc
    _ = ‖P - (P - Q)‖ := by congr 1; ring
    _ ≤ ‖P‖ + ‖P - Q‖ := norm_sub_le _ _
    _ ≤ C₁ + C₂ := add_le_add (hfull Y hY α hα) hs'

#print axioms UntwistedLong.ten_terms_le
#print axioms UntwistedLong.loss_times_ten_terms_le
#print axioms UntwistedLong.length_ratio_le_one
#print axioms formalPolynomialAverage_long_uniform_bound
#print axioms formalPolynomialNonsingularAverage_long_uniform_bound

end EllipticFirstMoment
