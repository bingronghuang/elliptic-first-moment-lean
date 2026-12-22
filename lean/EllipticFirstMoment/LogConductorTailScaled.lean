import EllipticFirstMoment.LogConductorTail
import EllipticFirstMoment.ActualConductorClassMass

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace EllipticFirstMoment

open scoped BigOperators Classical

private theorem log_tail_height_scale {κ Y T : ℝ}
    (hκ : 1 ≤ κ) (hY : 1 ≤ Y) (hT : 1 ≤ T) :
    (κ * Y) ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        (κ * Y) ^ (2 / 3 : ℝ) * (1 + Real.log (κ * Y)) ^ 4 ≤
      (κ ^ (5 / 6 : ℝ) * (1 + Real.log κ) ^ 4) *
        (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
          Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by
  have hκpos : 0 < κ := by linarith
  have hYpos : 0 < Y := by linarith
  have hlogκ := Real.log_nonneg hκ
  have hlogY := Real.log_nonneg hY
  have hlogT := Real.log_nonneg hT
  have hκY : 1 ≤ κ * Y := one_le_mul_of_one_le_of_one_le hκ hY
  have hlogκY := Real.log_nonneg hκY
  have hlog : 1 + Real.log (κ * Y) ≤ (1 + Real.log κ) * (1 + Real.log Y) := by
    rw [Real.log_mul hκpos.ne' hYpos.ne']
    nlinarith [mul_nonneg hlogκ hlogY]
  have hlog4 : (1 + Real.log (κ * Y)) ^ 4 ≤
      (1 + Real.log κ) ^ 4 * (1 + Real.log Y) ^ 4 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log (κ * Y)) hlog 4
    simpa only [mul_pow] using h
  have hκpow : κ ^ (2 / 3 : ℝ) ≤ κ ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hκ (by norm_num)
  have hκlog : 1 ≤ (1 + Real.log κ) ^ 4 := one_le_pow₀ (by linarith)
  have hfirst : (κ * Y) ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 ≤
      (κ ^ (5 / 6 : ℝ) * (1 + Real.log κ) ^ 4) *
        (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3) := by
    rw [Real.mul_rpow hκpos.le hYpos.le]
    have h := mul_le_mul_of_nonneg_left hκlog
      (show 0 ≤ κ ^ (5 / 6 : ℝ) * (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3)
        by positivity)
    convert h using 1 <;> ring
  have hsecond : (κ * Y) ^ (2 / 3 : ℝ) * (1 + Real.log (κ * Y)) ^ 4 ≤
      (κ ^ (5 / 6 : ℝ) * (1 + Real.log κ) ^ 4) *
        (Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by
    rw [Real.mul_rpow hκpos.le hYpos.le]
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hκpow
      (show 0 ≤ Y ^ (2 / 3 : ℝ) by positivity))
      hlog4
      (show 0 ≤ (1 + Real.log (κ * Y)) ^ 4 by positivity)
      (show 0 ≤ κ ^ (5 / 6 : ℝ) * Y ^ (2 / 3 : ℝ) by positivity)
    convert h using 1 <;> ring
  have h := add_le_add hfirst hsecond
  convert h using 1 <;> ring

/-- Uniformity under a fixed enlargement of the height box. -/
theorem log_tail_conductor_squareclass_scaled_bound
    (hdivisor : LogDivisorMeanInput) (hcond : EllipticArithmeticConductorInput)
    (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ κ * Y) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt (κ * Y)) →
      (∀ ab ∈ s, T < (conductorSquarefreePart (⟨ab.1, ab.2⟩ : ShortModel) : ℝ)) →
      (s.card : ℝ) ≤ C * (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by
  obtain ⟨C₀, hC₀, htail⟩ := log_tail_conductor_squareclass_bound hdivisor hcond
  have hκpos : 0 < κ := by linarith
  have hlogκ := Real.log_nonneg hκ
  refine ⟨C₀ * (κ ^ (5 / 6 : ℝ) * (1 + Real.log κ) ^ 4), by positivity, ?_⟩
  intro Y hY T hT s hF ha hb hR
  have hc := htail (κ * Y) (one_le_mul_of_one_le_of_one_le hκ hY) T hT s hF ha hb hR
  have h := hc.trans (mul_le_mul_of_nonneg_left (log_tail_height_scale hκ hY hT) hC₀.le)
  convert h using 1 <;> ring

/-- The logarithmic tail for the actual compact model weights used in
the signed dual argument. No counting estimate is a hypothesis. -/
theorem log_compact_scaledModelWeight_conductor_tail_mass
    (hdivisor : LogDivisorMeanInput) (hcond : EllipticArithmeticConductorInput)
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y T : ℝ, 1 ≤ Y → 1 ≤ T → ∀ s : Finset ShortModel,
      (∀ E ∈ s, E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      (∀ E ∈ s, T < (conductorSquarefreePart E : ℝ)) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re) ≤
        C * (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
          Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by
  obtain ⟨R, hR, hcoord⟩ := compact_scaledModelWeight_coordinate_bounds hc
  obtain ⟨W₀, hW₀, hweight⟩ := compact_scaledModelWeight_norm_bound hw hc
  let κ : ℝ := 1 + R ^ 3 + R ^ 2
  have hκ : 1 ≤ κ := by
    dsimp [κ]
    nlinarith [pow_nonneg hR.le 3, sq_nonneg R]
  have hκA : R ^ 3 ≤ κ := by dsimp [κ]; nlinarith [sq_nonneg R]
  have hκB : R ^ 2 ≤ κ := by dsimp [κ]; nlinarith [pow_nonneg hR.le 3]
  obtain ⟨C, hC, htail⟩ := log_tail_conductor_squareclass_scaled_bound hdivisor hcond κ hκ
  refine ⟨W₀ * C, mul_pos hW₀ hC, ?_⟩
  intro Y T hY hT s hΔ hs hclass
  have hYpos : 0 < Y := by linarith
  have hcube : (Y ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = Y := by
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (x := Y) (n := 3) hYpos.le (by decide))
  have hsquare : (Y ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = Y := by
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (x := Y) (n := 2) hYpos.le (by decide))
  let S := s.map ActualSmoothedMoment.modelEmbedding
  have hcard : (s.card : ℝ) ≤ C *
      (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by
    have ht := htail Y hY T hT S
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        intro hz
        change 4 * E.a ^ 3 + 27 * E.b ^ 2 = 0 at hz
        exact hΔ E hE (by simp [ShortModel.discriminant, hz]))
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        change |(E.a : ℝ)| ^ 3 ≤ κ * Y
        have ha := pow_le_pow_left₀ (abs_nonneg (E.a : ℝ))
          (hcoord Y hYpos E (hs E hE)).1 3
        rw [mul_pow, hcube] at ha
        exact ha.trans (mul_le_mul_of_nonneg_right hκA hYpos.le))
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        change |(E.b : ℝ)| ≤ Real.sqrt (κ * Y)
        apply Real.le_sqrt_of_sq_le
        have hb := pow_le_pow_left₀ (abs_nonneg (E.b : ℝ))
          (hcoord Y hYpos E (hs E hE)).2 2
        rw [mul_pow, hsquare] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right hκB hYpos.le))
      (by
        intro ab hab
        obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hab
        exact hclass E hE)
    simpa only [S, Finset.card_map] using ht
  calc
    _ ≤ ∑ _E ∈ s, W₀ := Finset.sum_le_sum
      (fun E _hE => (Complex.re_le_norm _).trans (hweight Y E))
    _ = (s.card : ℝ) * W₀ := by simp
    _ ≤ (C * (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4)) * W₀ :=
      mul_le_mul_of_nonneg_right hcard hW₀.le
    _ = _ := by ring

#print axioms log_tail_conductor_squareclass_scaled_bound
#print axioms log_compact_scaledModelWeight_conductor_tail_mass

end EllipticFirstMoment
