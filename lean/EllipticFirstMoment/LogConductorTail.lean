import EllipticFirstMoment.LogTailSquareDivisor
import EllipticFirstMoment.ConductorTail

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace EllipticFirstMoment

/-- The logarithmic conductor-squareclass tail. The only external
arithmetic inputs are the classical conductor facts and ordinary divisor
means; the conductor-class counting conclusion is proved here. -/
theorem log_tail_conductor_squareclass_bound
    (hdivisor : LogDivisorMeanInput) (hcond : EllipticArithmeticConductorInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ Y) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt Y) →
      (∀ ab ∈ s, T < (conductorSquarefreePart (⟨ab.1, ab.2⟩ : ShortModel) : ℝ)) →
      (s.card : ℝ) ≤ C * (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by
  obtain ⟨C₀, hC₀, htail⟩ := log_tail_square_divisor_bound hdivisor
  refine ⟨6 * C₀ + 54, by positivity, ?_⟩
  intro Y hY T hT s hF ha hb hR
  have hYpos : 0 < Y := by linarith
  have hTpos : 0 < T := by linarith
  have hlogY := Real.log_nonneg hY
  have hlogT := Real.log_nonneg hT
  have hmain : 0 ≤ Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
      Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4 := by positivity
  by_cases hT6 : 6 ≤ T
  · have hT6one : 1 ≤ T / 6 := by linarith
    have hc := htail Y hY (T / 6) hT6one s hF ha hb (by
      intro ab hab
      apply exists_squarefree_divisor_of_large_conductorSquareclass hcond
        (⟨ab.1, ab.2⟩ : ShortModel)
      · exact mul_ne_zero (by norm_num) (hF ab hab)
      · exact hR ab hab)
    have hdiv : Y ^ (5 / 6 : ℝ) / (T / 6) = 6 * (Y ^ (5 / 6 : ℝ) / T) := by
      field_simp
    rw [hdiv] at hc
    have hl := Real.log_nonneg hT6one
    have hlog : Real.log (T / 6) ≤ Real.log T :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog3 : (1 + Real.log (T / 6)) ^ 3 ≤ (1 + Real.log T) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hterm := mul_le_mul_of_nonneg_left hlog3
      (show 0 ≤ 6 * (Y ^ (5 / 6 : ℝ) / T) by positivity)
    have he : 0 ≤ Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4 := by positivity
    have hrest : 6 * (Y ^ (5 / 6 : ℝ) / T) * (1 + Real.log (T / 6)) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4 ≤
        6 * (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
          Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by nlinarith
    have h := hc.trans (mul_le_mul_of_nonneg_left hrest hC₀.le)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 54 by norm_num) hmain]
  · have hT6' : T ≤ 6 := le_of_lt (lt_of_not_ge hT6)
    have hc := normalized_integer_pair_box_card_le hY s ha hb
    have hdiv : Y ^ (5 / 6 : ℝ) / 6 ≤ Y ^ (5 / 6 : ℝ) / T :=
      div_le_div_of_nonneg_left (by positivity) hTpos hT6'
    have hL3 : 1 ≤ (1 + Real.log T) ^ 3 := one_le_pow₀ (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hL3
      (show 0 ≤ Y ^ (5 / 6 : ℝ) / T by positivity)
    have he : 0 ≤ Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4 := by positivity
    have h54 : (s.card : ℝ) ≤ 54 *
        (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
          Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by nlinarith
    exact h54.trans (mul_le_mul_of_nonneg_right (by linarith) hmain)

#print axioms log_tail_conductor_squareclass_bound

end EllipticFirstMoment
