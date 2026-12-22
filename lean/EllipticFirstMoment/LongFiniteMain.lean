import EllipticFirstMoment.LongPowerfulHeadTotal
import EllipticFirstMoment.LongHeadMainParameters

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-!
# The original finite long polynomial with every error inserted

This theorem uses the proved nontrivial-tail and actual powerful-head
estimates. There is no main estimate, tail estimate, or completion bound
among its hypotheses. Compact support chooses the row box once for w.
The coefficient phase is still arbitrary with norm at most one, so the
same endpoint applies to the original exponential and sharp polynomials.
Source awaiting root-controlled compilation and independent review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace LongMainParameters

theorem cutoff_conditions {Y v : ℝ} (hY : 1 ≤ Y)
    (hv : (1 / 100 : ℝ) ≤ v) (hvmax : v ≤ lengthExponent) :
    0 < ⌊Y ^ v⌋₊ ∧ ⌊Y ^ (1 / 100 : ℝ)⌋₊ ≤ ⌊Y ^ v⌋₊ ∧
      (⌊Y ^ v⌋₊ : ℝ) ≤ Y ^ lengthExponent := by
  have hY0 := zero_lt_one.trans_le hY
  have hv0 : 0 ≤ v := by linarith
  have hN : 1 ≤ ⌊Y ^ v⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
    (by simpa only [Nat.cast_one] using Real.one_le_rpow hY hv0)
  exact ⟨by omega, Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hY hv),
    (Nat.floor_le (Real.rpow_nonneg hY0.le v)).trans
      (Real.rpow_le_rpow_of_exponent_le hY hvmax)⟩

end LongMainParameters

/-- The actual finite normalized mean minus its actual small-head complete
main term, with one fixed positive constant before Y,d,N and the phase. -/
theorem primeTwistedPolynomialAverage_small_main_manuscript_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, ∀ hd : d.Prime,
      3 < d → d % 24 = 1 → ∀ N : ℕ, 0 < N →
      ⌊Y ^ (1 / 100 : ℝ)⌋₊ ≤ N → (N : ℝ) ≤ Y ^ LongMainParameters.lengthExponent →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      ‖primeTwistedPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N β -
        fourierTwo w 0 0 *
          (∑ h ∈ (Finset.Icc 1 ⌊Y ^ (1 / 100 : ℝ)⌋₊).filter
              (fun h => squarefreePart h = 1),
            β h * (primeTwistedFirstMeanActualAverage d hd h : ℂ) / (Real.sqrt h : ℂ))‖ ≤
        C * (d : ℝ) ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
  obtain ⟨K, hK, hbox⟩ := hw.isBounded.exists_pos_norm_le
  have hsupport (z : ℝ × ℝ) (hz : w z ≠ 0) : |z.1| ≤ K ∧ |z.2| ≤ K := by
    have hzK : ‖z‖ ≤ K := hbox z (subset_closure hz)
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le z).trans hzK,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le z).trans hzK⟩
  have heps : 0 < LongMainParameters.auxiliaryExponent := by
    norm_num [LongMainParameters.auxiliaryExponent]
  obtain ⟨U₁, C₁, hC₁, hnontrivial⟩ := primeTwistedPolynomialAverage_sub_head_bound
    poisson hMS hLS hOLS hH heps heps (δ := (6 / 25 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨U₂, C₂, hC₂, hheads⟩ := primeTwistedHeadAverage_small_mean_bound
    poisson hH (δ := (1 / 7 : ℝ)) (by norm_num) (by norm_num) heps
  let W₁ := (U₁.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let W₂ := (U₂.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let C := 13 * C₁ * W₁ + 7 * C₂ * (2 * K + 1) ^ 2 * W₂ + 1
  have hW₁ : 0 ≤ W₁ := apply_nonneg _ _
  have hW₂ : 0 ≤ W₂ := apply_nonneg _ _
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Y hY d hd hd3 hd24 N hN hSN hNY β hβ
  have hY0 := zero_lt_one.trans_le hY
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.one_lt.le
  have hA : 1 ≤ Y ^ (1 / 3 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hB : 1 ≤ Real.sqrt Y := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hY
  have hS : 0 < Y ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hJ : 1 ≤ Y ^ (1 / 200 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hJY : Y ^ (1 / 200 : ℝ) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY
      (by norm_num : (1 / 200 : ℝ) ≤ 1)
  let H := (Finset.Icc 1 N).filter (fun h => squarefreePart h = 1)
  let main : ℂ := fourierTwo w 0 0 *
    (∑ h ∈ (Finset.Icc 1 ⌊Y ^ (1 / 100 : ℝ)⌋₊).filter (fun h => squarefreePart h = 1),
      β h * (primeTwistedFirstMeanActualAverage d hd h : ℂ) / (Real.sqrt h : ℂ))
  let D := (d : ℝ) ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hnon : ‖primeTwistedPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N β -
      primeTwistedHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d β H‖ ≤
        (13 * C₁ * W₁) * D := by
    have hb := hnontrivial w Y (Y ^ (1 / 200 : ℝ)) (Y ^ (1 / 100 : ℝ))
      hY hJ hJY hS d hd.squarefree (coprime_six_of_one_mod_twentyfour hd24) N hN β hβ
    have hp := LongMainParameters.nontrivial_error_bound hY (Nat.cast_nonneg N) hNY hd1
    calc
      _ ≤ C₁ * W₁ * longTwistedNontrivialError d Y N (Y ^ (1 / 200 : ℝ))
          (Y ^ (1 / 100 : ℝ)) LongMainParameters.auxiliaryExponent
            LongMainParameters.auxiliaryExponent (6 / 25) := hb
      _ ≤ C₁ * W₁ * (13 * (d : ℝ) ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ))) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg hC₁.le hW₁)
      _ = _ := by dsimp only [D]; ring
  have hhead : ‖primeTwistedHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d β H - main‖ ≤
      (7 * C₂ * (2 * K + 1) ^ 2 * W₂) * D := by
    have hb := hheads w K (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) (Y ^ (1 / 100 : ℝ))
      hK.le hA hB hS hsupport d hd hd3 N hN hSN β hβ
    have hp : longPowerfulHeadError d (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N
        (Y ^ (1 / 100 : ℝ)) (1 / 7) LongMainParameters.auxiliaryExponent ≤
      7 * (d : ℝ) ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ)) := by
      convert LongMainParameters.head_main_error_bound hY (Nat.cast_nonneg N) hNY hd1 using 1 <;>
        dsimp only [longPowerfulHeadError] <;> ring
    calc
      _ ≤ C₂ * (2 * K + 1) ^ 2 * W₂ *
          longPowerfulHeadError d (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N
            (Y ^ (1 / 100 : ℝ)) (1 / 7) LongMainParameters.auxiliaryExponent := hb
      _ ≤ C₂ * (2 * K + 1) ^ 2 * W₂ *
          (7 * (d : ℝ) ^ (100 : ℝ) * Y ^ (-(1 / 10000 : ℝ))) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by dsimp only [D]; ring
  change ‖primeTwistedPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N β - main‖ ≤ _
  calc
    _ ≤ ‖primeTwistedPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d N β -
          primeTwistedHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d β H‖ +
        ‖primeTwistedHeadAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) d β H - main‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (13 * C₁ * W₁) * D + (7 * C₂ * (2 * K + 1) ^ 2 * W₂) * D := add_le_add hnon hhead
    _ ≤ C * D := by dsimp only [C]; nlinarith
    _ = _ := by dsimp only [D]; ring

#print axioms LongMainParameters.cutoff_conditions
#print axioms primeTwistedPolynomialAverage_small_main_manuscript_bound

end EllipticFirstMoment
