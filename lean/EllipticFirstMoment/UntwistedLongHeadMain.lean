import EllipticFirstMoment.UntwistedLongPowerfulCompletion
import EllipticFirstMoment.UntwistedPowerfulTail
import EllipticFirstMoment.LongHeadMainParameters
import EllipticFirstMoment.LongPowerfulHeadTotal

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! The untwisted r=1 branch minus its actual complete small-head mean.
This uses the genuine untwisted large-head theorem and small-head
completion. It requires fresh compilation. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical SchwartzMap

theorem untwistedHeadAverage_small_main_bound
    (poisson : StandardPoissonTwo) (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ N : ℕ, 0 < N →
      ⌊Y ^ (1 / 100 : ℝ)⌋₊ ≤ N → (N : ℝ) ≤ Y ^ LongMainParameters.lengthExponent →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      ‖untwistedHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) β
          ((Finset.Icc 1 N).filter (fun n => squarefreePart n = 1)) -
        fourierTwo w 0 0 *
          (∑ h ∈ (Finset.Icc 1 ⌊Y ^ (1 / 100 : ℝ)⌋₊).filter
              (fun h => squarefreePart h = 1),
            β h * (firstMeanActualAverage h : ℂ) / (Real.sqrt h : ℂ))‖ ≤
        C * Y ^ (-(1 / 10000 : ℝ)) := by
  obtain ⟨K, hK, hbox⟩ := hc.isBounded.exists_pos_norm_le
  have hsupport (z : ℝ × ℝ) (hz : w z ≠ 0) : |z.1| ≤ K ∧ |z.2| ≤ K := by
    have hzK : ‖z‖ ≤ K := hbox z (subset_closure hz)
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le z).trans hzK,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le z).trans hzK⟩
  have hη : 0 < LongMainParameters.auxiliaryExponent := by
    norm_num [LongMainParameters.auxiliaryExponent]
  obtain ⟨U₁, C₁, hC₁, hsmall⟩ := untwistedSmallHead_completion_bound poisson hH hη
  obtain ⟨U₂, C₂, hC₂, hlarge⟩ := untwistedHeadAverage_large_bound hH
    (δ := (1 / 7 : ℝ)) (by norm_num) (by norm_num) hη
  let A₁ := C₁ * (U₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w + 1
  let A₂ := C₂ * ((2 * K + 1) ^ 2 * (SchwartzMap.seminorm ℂ 0 0) w +
    (2 * K + 1) * (U₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w) + 1
  have hA₁ : 0 < A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 < A₂ := by dsimp only [A₂]; positivity
  refine ⟨7 * (A₁ + A₂), by positivity, ?_⟩
  intro Y hY N hN hSN hNY β hβ
  have hY0 := zero_lt_one.trans_le hY
  let A := Y ^ (1 / 3 : ℝ)
  let B := Real.sqrt Y
  let S := Y ^ (1 / 100 : ℝ)
  let H := (Finset.Icc 1 N).filter (fun n => squarefreePart n = 1)
  let H₁ := (Finset.Icc 1 ⌊S⌋₊).filter (fun n => squarefreePart n = 1)
  let H₂ := H.filter (fun n : ℕ => ¬ (n : ℝ) ≤ S)
  let main := fourierTwo w 0 0 *
    (∑ h ∈ H₁, β h * (firstMeanActualAverage h : ℂ) / (Real.sqrt h : ℂ))
  let E₁ := S ^ (1 / 2 + LongMainParameters.auxiliaryExponent) / A +
    S ^ (1 / 2 + LongMainParameters.auxiliaryExponent) / B +
    S ^ (1 + LongMainParameters.auxiliaryExponent) / (A * B)
  let E₂ := S ^ (-(1 / 7 : ℝ)) + (1 / A) * (N : ℝ) ^ LongMainParameters.auxiliaryExponent +
    (N : ℝ) ^ (1 / 2 + LongMainParameters.auxiliaryExponent) / B
  have hA : 1 ≤ A := Real.one_le_rpow hY (by norm_num)
  have hB : 1 ≤ B := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hY
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hS : 0 < S := Real.rpow_pos_of_pos hY0 _
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hE₁ : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hE₂ : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  have hs : ‖untwistedHeadAverage w A B β H₁ - main‖ ≤ A₁ * E₁ := by
    have hb := hsmall w A B S hA0 hB0 hS β H₁ (fun n _ => hβ n) (by
      intro n hn
      obtain ⟨hi, hh⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnS⟩ := Finset.mem_Icc.mp hi
      exact ⟨by omega, hh, (Nat.le_floor_iff hS.le).mp hnS⟩)
    exact hb.trans (mul_le_mul_of_nonneg_right (by dsimp only [A₁]; linarith) hE₁)
  have hl : ‖untwistedHeadAverage w A B β H₂‖ ≤ A₂ * E₂ := by
    have hb := hlarge w K A B S N hK.le hA hB hS hNR hsupport β H₂ (fun n _ => hβ n) (by
      intro n hn
      obtain ⟨hi, hnot⟩ := Finset.mem_filter.mp hn
      obtain ⟨hI, hh⟩ := Finset.mem_filter.mp hi
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hI
      exact ⟨by omega, hh, (lt_of_not_ge hnot).le, by exact_mod_cast hnN⟩)
    exact hb.trans (mul_le_mul_of_nonneg_right (by dsimp only [A₂]; linarith) hE₂)
  have he : untwistedHeadAverage w A B β H =
      untwistedHeadAverage w A B β H₁ + untwistedHeadAverage w A B β H₂ := by
    have hsmallset : H.filter (fun n : ℕ => (n : ℝ) ≤ S) = H₁ :=
      completeHead_small_filter_eq hS.le hSN
    rw [untwistedHeadAverage_eq_sum hH w hA0 hB0 β H,
      untwistedHeadAverage_eq_sum hH w hA0 hB0 β H₁,
      untwistedHeadAverage_eq_sum hH w hA0 hB0 β H₂]
    rw [← hsmallset]
    exact (Finset.sum_filter_add_sum_filter_not H (fun n : ℕ => (n : ℝ) ≤ S) _).symm
  have herror : E₁ + E₂ ≤ 7 * Y ^ (-(1 / 10000 : ℝ)) := by
    have hb := LongMainParameters.head_main_error_bound hY (Nat.cast_nonneg N) hNY
      (d := (1 : ℝ)) (by norm_num)
    simp only [one_mul, one_pow, Real.one_rpow, mul_one] at hb
    have hremaining : 0 ≤ (N : ℝ) ^ (1 + LongMainParameters.auxiliaryExponent) / (A * B) := by
      positivity
    dsimp only [E₁, E₂, A, B, S] at hremaining ⊢
    simp only [one_div_mul_eq_div]
    linarith only [hb, hremaining]
  change ‖untwistedHeadAverage w A B β H - main‖ ≤ _
  rw [he]
  calc
    _ = ‖(untwistedHeadAverage w A B β H₁ - main) + untwistedHeadAverage w A B β H₂‖ := by
      congr 1
      ring
    _ ≤ ‖untwistedHeadAverage w A B β H₁ - main‖ + ‖untwistedHeadAverage w A B β H₂‖ := norm_add_le _ _
    _ ≤ A₁ * E₁ + A₂ * E₂ := add_le_add hs hl
    _ ≤ (A₁ + A₂) * (E₁ + E₂) := by
      apply sub_nonneg.mp
      convert add_nonneg (mul_nonneg hA₁.le hE₂) (mul_nonneg hA₂.le hE₁) using 1 <;> ring
    _ ≤ (A₁ + A₂) * (7 * Y ^ (-(1 / 10000 : ℝ))) :=
      mul_le_mul_of_nonneg_left herror (add_pos hA₁ hA₂).le
    _ = _ := by ring

#print axioms untwistedHeadAverage_small_main_bound

end EllipticFirstMoment
