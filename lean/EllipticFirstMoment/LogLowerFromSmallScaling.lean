import EllipticFirstMoment.LogLowerHeightAssembly
import EllipticFirstMoment.LogSmallScalingTransfer

set_option autoImplicit false
set_option maxHeartbeats 700000

/-! Primitive transfer, the true dyadic prime count, and the final
height substitution.  The small-scale raw lower estimate is stated as
the remaining paper obligation and is not called a classical input. -/

namespace EllipticFirstMoment
open scoped BigOperators Classical

theorem actual_first_moment_log_lower_of_small_scaling
    (hH : PrimeCubicHasseInput) (hN : EllipticCentralNonnegativityInput)
    (hMean : ClassicalPrimeProductMeanInput) (hPNT : FixedModTwentyFourPNTInput)
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) (hc : HasCompactSupport w)
    (hwa : ∀ z, w z ≠ 0 → 0 < z.1) {c δ ε Y₁ : ℝ}
    (hcpos : 0 < c) (hδ : 0 < δ) (hδε : 9 * δ / 2 ≤ ε)
    (hsmall : ∀ (Y : ℝ) (hY : 0 < Y), Y₁ ≤ Y →
      c * Y ^ (5 / 6 : ℝ) *
          (primesOneModTwentyFourDyadic ((Real.log Y) ^ (1 + δ))).card ≤
        smallScalingRawTwistCentralTotal w hc Y hY ((Real.log Y) ^ (1 + δ))
          ⌊(Real.log Y) ^ (11 / 18 + δ / 2 : ℝ)⌋₊) :
    ∃ c₀ X₀ : ℝ, 0 < c₀ ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      c₀ * X ^ (5 / 6 : ℝ) / (Real.log X) ^ (101 / 18 + ε) ≤
        centralMoment ellipticCentralValue X := by
  obtain ⟨K, C, hK, hC, htransfer⟩ := actual_smallScaling_raw_twist_transfer_logarithmic
    hH hN hMean w hw hc hwa
  obtain ⟨Y₂, hY₂, hprimes⟩ := primesOneModTwentyFourDyadic_log_power_lower hPNT
    (by linarith only [hδ] : 0 < 1 + δ)
  let L : ℝ := max 1 (64 * K)
  let Y₀ : ℝ := max (max 3 Y₁) (max Y₂ (Real.exp 2))
  have hY₀ : 3 ≤ Y₀ := (le_max_left _ _).trans (le_max_left _ _)
  apply LogLowerParameters.height_lower_assembly (centralMoment ellipticCentralValue)
    (c := c / 32) (C := C) (L := L) (δ := δ) (Y₁ := Y₀)
    (by positivity) hC (le_max_left _ _) hδ hδε hY₀
  intro Y X hYlarge hYX hheight
  have hY3 : 3 ≤ Y := hY₀.trans hYlarge
  have hY0 : 0 < Y := (by norm_num : (0 : ℝ) < 3).trans_le hY3
  have hX1 : 1 ≤ X := (by linarith only [hY3] : 1 ≤ Y).trans hYX
  have hlogY2 : 2 ≤ Real.log Y := (Real.le_log_iff_exp_le hY0).mpr
    (((le_max_right _ _).trans (le_max_right _ _)).trans hYlarge)
  have hlogY : 0 < Real.log Y := (by norm_num : (0 : ℝ) < 2).trans_le hlogY2
  let D : ℝ := (Real.log Y) ^ (1 + δ)
  let W : ℝ := (Real.log Y) ^ (11 / 18 + δ / 2 : ℝ)
  have hD : 1 < D := Real.one_lt_rpow (by linarith only [hlogY2]) (by linarith only [hδ])
  have hW : 1 ≤ W := Real.one_le_rpow (by linarith only [hlogY2]) (by positivity)
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hV : 1 ≤ ⌊W⌋₊ := (Nat.one_le_floor_iff _).mpr hW
  have hheight' : K * Y * (2 * D) ^ 6 ≤ X := by
    have hpow : D ^ (6 : ℕ) = (Real.log Y) ^ (6 * (1 + δ)) := by
      dsimp only [D]
      rw [← Real.rpow_mul_natCast hlogY.le]
      congr 1
      norm_num
      ring
    calc
      _ = (64 * K) * Y * D ^ (6 : ℕ) := by ring
      _ ≤ L * Y * D ^ (6 : ℕ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 (64 * K)) hY0.le) (by positivity)
      _ ≤ X := by rw [hpow]; exact hheight
  have hM : 0 ≤ centralMoment ellipticCentralValue X := by
    apply Finset.sum_nonneg
    intro E hE
    exact hN _ (E.curve_isElliptic ((mem_heightFamily X E).mp hE).1)
  have ht := htransfer Y hY0 D X hD hX1 hheight' ⌊W⌋₊ hV
  have ht' : smallScalingRawTwistCentralTotal w hc Y hY0 D ⌊W⌋₊ ≤
      C * W * (Real.log X / Real.log D) * centralMoment ellipticCentralValue X := by
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hW)) hC.le)
        (div_nonneg (Real.log_nonneg hX1) hlogD.le)) hM)
  have hm := hsmall Y hY0 (((le_max_right _ _).trans (le_max_left _ _)).trans hYlarge)
  have hp : (1 / 32 : ℝ) * D / Real.log D ≤
      (primesOneModTwentyFourDyadic D).card := by
    dsimp only [D]
    simpa only [Real.log_rpow hlogY] using
      hprimes Y (((le_max_left _ _).trans (le_max_right _ _)).trans hYlarge)
  have hb := (mul_le_mul_of_nonneg_left hp (show 0 ≤ c * Y ^ (5 / 6 : ℝ) by positivity)).trans
    (hm.trans ht')
  have hclear := mul_le_mul_of_nonneg_right hb hlogD.le
  have hleft : (c * Y ^ (5 / 6 : ℝ) * ((1 / 32 : ℝ) * D / Real.log D)) * Real.log D =
      (c / 32) * Y ^ (5 / 6 : ℝ) * D := by field_simp [hlogD.ne'] <;> ring
  have hright : (C * W * (Real.log X / Real.log D) * centralMoment ellipticCentralValue X) *
      Real.log D = C * W * Real.log X * centralMoment ellipticCentralValue X := by
    field_simp [hlogD.ne'] <;> ring
  rw [hleft, hright] at hclear
  exact hclear

#print axioms actual_first_moment_log_lower_of_small_scaling

end EllipticFirstMoment
