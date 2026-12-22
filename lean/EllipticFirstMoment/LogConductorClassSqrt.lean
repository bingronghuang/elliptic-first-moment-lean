import EllipticFirstMoment.LogConductorClass
import EllipticFirstMoment.LogDivisorMeanInput

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem log_sqrt_divisor_shape {x t P Q r : ℝ}
    (ht : 0 ≤ t) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hr : 0 < r)
    (hx : x ≤ t ^ 2 * (P / r ^ 2 + Q)) :
    Real.sqrt x ≤ t * (Real.sqrt P / r + Real.sqrt Q) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hx.trans ?_⟩
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
  have hs₁ : (Real.sqrt P / r) ^ 2 = P / r ^ 2 := by
    rw [div_pow, Real.sq_sqrt hP]
  have hs₂ := Real.sq_sqrt hQ
  have hc : 0 ≤ (Real.sqrt P / r) * Real.sqrt Q := by positivity
  nlinarith only [hs₁, hs₂, hc]

/-- Summing the square roots of the actual conductor-class masses uses
the proved individual-class count and only the ordinary d_2 means.
There is no `sqrt(T)` loss. -/
theorem log_sum_sqrt_conductorClassMass_box_bound
    (hdivisor : LogDivisorMeanInput) (hcond : EllipticArithmeticConductorInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ShortModel) (W : ShortModel → ℝ),
      ∀ A B W₀ T : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ W₀ → 1 ≤ T →
      (∀ E ∈ s, W E ≤ W₀) →
      (∀ E ∈ s, E.a ≠ 0) →
      (∀ E ∈ s, E.discriminant ≠ 0) →
      (∀ E ∈ s, |(E.a : ℝ)| ≤ A) →
      (∀ E ∈ s, |(E.b : ℝ)| ≤ B) →
      (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, Real.sqrt (conductorClassMass s W r)) ≤
        C * (Real.sqrt (144 * W₀ * A * B) * (1 + Real.log T) ^ 2 +
          Real.sqrt (144 * W₀ * A) * T * (1 + Real.log T)) := by
  obtain ⟨C₁, hC₁, hsum⟩ := hdivisor.divisor_sum
  obtain ⟨C₂, hC₂, hharmonic⟩ := hdivisor.divisor_harmonic
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro s W A B W₀ T hA hB hW₀ hT hweight ha0 hΔ ha hb
  let R := Finset.Icc 1 ⌊T⌋₊
  have hR (r : ℕ) (hr : r ∈ R) : 0 < r ∧ (r : ℝ) ≤ T := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
    exact ⟨hl, (Nat.le_floor_iff (by linarith : 0 ≤ T)).mp hu⟩
  have hpoint (r : ℕ) (hr : r ∈ R) :
      Real.sqrt (conductorClassMass s W r) ≤
        (r.divisors.card : ℝ) *
          (Real.sqrt (144 * W₀ * A * B) / (r : ℝ) + Real.sqrt (144 * W₀ * A)) := by
    apply log_sqrt_divisor_shape (Nat.cast_nonneg _) (by positivity) (by positivity)
      (by exact_mod_cast (hR r hr).1)
    have hc := log_conductorClassMass_box_bound hcond s W hA hB hW₀
      hweight ha0 hΔ ha hb r
    convert hc using 1 <;> ring
  have hs := hsum T hT R hR
  have hh := hharmonic T hT R hR
  have hlog := Real.log_nonneg hT
  calc
    _ ≤ ∑ r ∈ R, (r.divisors.card : ℝ) *
        (Real.sqrt (144 * W₀ * A * B) / (r : ℝ) + Real.sqrt (144 * W₀ * A)) :=
      Finset.sum_le_sum hpoint
    _ = Real.sqrt (144 * W₀ * A * B) *
        (∑ r ∈ R, (r.divisors.card : ℝ) / (r : ℝ)) +
        Real.sqrt (144 * W₀ * A) * (∑ r ∈ R, (r.divisors.card : ℝ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ ≤ Real.sqrt (144 * W₀ * A * B) * (C₂ * (1 + Real.log T) ^ 2) +
        Real.sqrt (144 * W₀ * A) * (C₁ * T * (1 + Real.log T)) :=
      add_le_add (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
    _ ≤ (C₁ + C₂) *
        (Real.sqrt (144 * W₀ * A * B) * (1 + Real.log T) ^ 2 +
          Real.sqrt (144 * W₀ * A) * T * (1 + Real.log T)) := by
      have h₁ : 0 ≤ C₁ * (Real.sqrt (144 * W₀ * A * B) * (1 + Real.log T) ^ 2) :=
        by positivity
      have h₂ : 0 ≤ C₂ * (Real.sqrt (144 * W₀ * A) * T * (1 + Real.log T)) :=
        by positivity
      nlinarith

#print axioms log_sqrt_divisor_shape
#print axioms log_sum_sqrt_conductorClassMass_box_bound

end EllipticFirstMoment
