import EllipticFirstMoment.ActualFormalCoefficients
import EllipticFirstMoment.FormalExponentialTruncation
import EllipticFirstMoment.HeightExponentialTruncation

/-! Exponential truncation for the actual elliptic Euler coefficients.
At the arithmetic central point the summand is a_E(n)/n, which equals
lambda_E(n)/sqrt(n) in the paper's normalization. This is the coefficient
series used in smoothing, not an evaluation of a divergent L-series at
its central point. Draft awaiting build. -/

namespace EllipticFirstMoment

theorem formalTwistedCentralCoefficient_eq_actual (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) (z : ℕ → ℂ) (n : ℕ) :
    formalTwistedCentralCoefficient E.a E.b z n =
      ((E.curve.LFunction n : ℂ) / (n : ℂ)) * z n := by
  rw [formalTwistedCentralCoefficient, formalCoefficient0_eq_actual E hE hΔ]
  push_cast
  rw [div_div]
  have hden : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)] <;> norm_cast
  rw [hden]

theorem actual_coefficient_exponential_tail_le (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    {L V R : ℝ} (hL : 0 < L) (hV : 0 < V) (hVL : V ≤ L) :
    Summable (fun n : ℕ => ((E.curve.LFunction n : ℂ) / (n : ℂ)) * z n *
      (Real.exp (-(n : ℝ) / V) : ℂ)) ∧
    ‖(∑' n : ℕ, ((E.curve.LFunction n : ℂ) / (n : ℂ)) * z n *
        (Real.exp (-(n : ℝ) / V) : ℂ)) -
      ∑ n ∈ Finset.range (⌊R⌋₊ + 1), ((E.curve.LFunction n : ℂ) / (n : ℂ)) * z n *
        (Real.exp (-(n : ℝ) / V) : ℂ)‖ ≤
      (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L) := by
  simpa only [formalTwistedCentralCoefficient_eq_actual E hE hΔ] using
    formal_coefficient_exponential_tail_le hH E.a E.b z hz hL hV hVL (R := R)

/-- The uniform negative-power error for the actual elliptic smoothing
series. The common constant precedes every model, twist, individual
length and cutoff. The height dependence is supplied by explicit scale
inequalities rather than a negligibility hypothesis. -/
theorem actual_exponential_height_tail (hH : PrimeCubicHasseInput)
    {B ξ A : ℝ} (hB : 0 ≤ B) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∀ L V R : ℝ, 0 < L → L ≤ Y ^ B → 0 < V → V ≤ L → L * Y ^ ξ ≤ R →
      ∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
      ∀ z : ℕ → ℂ, (∀ n, ‖z n‖ ≤ 1) →
      ‖(∑' n : ℕ, ((E.curve.LFunction n : ℂ) / (n : ℂ)) * z n *
          (Real.exp (-(n : ℝ) / V) : ℂ)) -
        ∑ n ∈ Finset.range (⌊R⌋₊ + 1), ((E.curve.LFunction n : ℂ) / (n : ℂ)) * z n *
          (Real.exp (-(n : ℝ) / V) : ℂ)‖ ≤ C * Y ^ (-A) := by
  obtain ⟨C, hC, htail⟩ := height_exponential_tail_arbitrary_power (A := A) hB hξ
  refine ⟨C, hC, ?_⟩
  intro Y hY L V R hL hLB hV hVL hR E hE hΔ z hz
  exact (actual_coefficient_exponential_tail_le hH E hE hΔ z hz hL hV hVL).2.trans
    (htail Y hY L R hL hLB hR)

/-- In the small-length branch the whole series is exponentially small,
because the coefficient at zero vanishes and the first index is one. -/
theorem actual_exponential_full_sum_le (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) {V : ℝ} (hV : 0 < V) :
    ‖∑' n : ℕ, ((E.curve.LFunction n : ℂ) / (n : ℂ)) * z n *
      (Real.exp (-(n : ℝ) / V) : ℂ)‖ ≤
      (2 * V) * Real.exp (-1 / (2 * V)) * (1 + 2 * V) := by
  have hq : (0 : ℝ) < 1 / (2 * V) := by positivity
  have hα : 2 * (1 / (2 * V)) ≤ 1 / V := by
    apply le_of_eq
    field_simp <;> ring
  have hc (n : ℕ) : ‖formalTwistedCentralCoefficient E.a E.b z n‖ ≤
      (1 : ℝ) * (n : ℝ) ^ (1 : ℕ) := by
    simpa using formalTwistedCentralCoefficient_norm_le hH E.a E.b z hz n
  have h := exponential_truncation_bound (formalTwistedCentralCoefficient E.a E.b z)
    (by norm_num : (0 : ℝ) ≤ 1) hq hα 1 1 hc
  have hexp (n : ℕ) : -(1 / V) * (n : ℝ) = -(n : ℝ) / V := by ring
  simp_rw [hexp] at h
  have ht := h.2
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul, one_div, inv_inv,
    mul_one, Finset.sum_range_one, formalTwistedCentralCoefficient_zero,
    zero_mul, sub_zero] at ht
  simpa only [formalTwistedCentralCoefficient_eq_actual E hE hΔ,
    neg_div, one_div] using ht

theorem actual_exponential_small_length_height (hH : PrimeCubicHasseInput)
    {ξ A : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∀ V : ℝ, 0 < V → V * Y ^ ξ ≤ 1 →
      ∀ E : ShortModel, E.Primitive → E.discriminant ≠ 0 →
      ∀ z : ℕ → ℂ, (∀ n, ‖z n‖ ≤ 1) →
      ‖∑' n : ℕ, ((E.curve.LFunction n : ℂ) / (n : ℂ)) * z n *
        (Real.exp (-(n : ℝ) / V) : ℂ)‖ ≤ C * Y ^ (-A) := by
  obtain ⟨C, hC, htail⟩ := height_exponential_tail_arbitrary_power
    (A := A) (B := 0) (by norm_num) hξ
  refine ⟨C, hC, ?_⟩
  intro Y hY V hV hsmall E hE hΔ z hz
  have hYξ : 1 ≤ Y ^ ξ := Real.one_le_rpow hY hξ.le
  have hV₁ : V ≤ Y ^ (0 : ℝ) := by
    rw [Real.rpow_zero]
    exact (le_mul_of_one_le_right hV.le hYξ).trans hsmall
  exact (actual_exponential_full_sum_le hH E hE hΔ z hz hV).trans
    (htail Y hY V 1 hV hV₁ hsmall)

#print axioms formalTwistedCentralCoefficient_eq_actual
#print axioms actual_coefficient_exponential_tail_le
#print axioms actual_exponential_height_tail
#print axioms actual_exponential_full_sum_le
#print axioms actual_exponential_small_length_height

end EllipticFirstMoment
