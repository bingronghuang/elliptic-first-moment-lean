import EllipticFirstMoment.LogConductorClassSqrt

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The manuscript's individual weighted square-class estimate at any
actual scaling height. The nonzero first coordinate is an explicit support
condition, satisfied by the lower-bound weight. -/
theorem log_compact_scaledModelWeight_conductor_class_mass
    (hcond : EllipticArithmeticConductorInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ s : Finset ShortModel,
      (∀ E ∈ s, E.a ≠ 0) →
      (∀ E ∈ s, E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) → ∀ r : ℕ,
      conductorClassMass s (fun E => (scaledModelWeight w Y E).re) r ≤
        C * (r.divisors.card : ℝ) ^ 2 *
          (Y ^ (5 / 6 : ℝ) / (r : ℝ) ^ 2 + Y ^ (1 / 3 : ℝ)) := by
  obtain ⟨R, hR, hcoord⟩ := compact_scaledModelWeight_coordinate_bounds hc
  obtain ⟨W₀, hW₀, hweight⟩ := compact_scaledModelWeight_norm_bound hw hc
  refine ⟨144 * W₀ * (R ^ 2 + R), by positivity, ?_⟩
  intro Y hY s ha0 hΔ hs r
  have hYpos : 0 < Y := by linarith
  have hb := log_conductorClassMass_box_bound hcond s
    (fun E => (scaledModelWeight w Y E).re)
    (by positivity : 0 ≤ R * Y ^ (1 / 3 : ℝ))
    (by positivity : 0 ≤ R * Y ^ (1 / 2 : ℝ)) hW₀.le
    (fun E _ => (Complex.re_le_norm _).trans (hweight Y E)) ha0 hΔ
    (fun E hE => (hcoord Y hYpos E (hs E hE)).1)
    (fun E hE => (hcoord Y hYpos E (hs E hE)).2) r
  have hprod : (R * Y ^ (1 / 3 : ℝ)) * (R * Y ^ (1 / 2 : ℝ)) =
      R ^ 2 * Y ^ (5 / 6 : ℝ) := by
    calc
      _ = R ^ 2 * (Y ^ (1 / 3 : ℝ) * Y ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [model_scales_product hYpos]
  rw [hprod] at hb
  have hshape : R ^ 2 * Y ^ (5 / 6 : ℝ) / (r : ℝ) ^ 2 +
      R * Y ^ (1 / 3 : ℝ) ≤
      (R ^ 2 + R) * (Y ^ (5 / 6 : ℝ) / (r : ℝ) ^ 2 + Y ^ (1 / 3 : ℝ)) := by
    have h₁ : 0 ≤ R * (Y ^ (5 / 6 : ℝ) / (r : ℝ) ^ 2) := by positivity
    have h₂ : 0 ≤ R ^ 2 * Y ^ (1 / 3 : ℝ) := by positivity
    apply sub_nonneg.mp
    convert add_nonneg h₁ h₂ using 1 <;> ring
  have h := hb.trans (mul_le_mul_of_nonneg_left hshape
    (show 0 ≤ 144 * W₀ * (r.divisors.card : ℝ) ^ 2 by positivity))
  convert h using 1 <;> ring

private theorem log_sqrt_scaled_rpow {C Y : ℝ} (hC : 0 ≤ C) (hY : 0 ≤ Y) (a : ℝ) :
    Real.sqrt (C * Y ^ a) = Real.sqrt C * Y ^ (a / 2) := by
  rw [Real.sqrt_mul hC]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY]
  congr 1
  ring

/-- The scale-normalized sum of square roots of actual class masses.
All constants are selected before the height, class cutoff and finite family. -/
theorem log_compact_sum_sqrt_conductorClassMass
    (hdivisor : LogDivisorMeanInput) (hcond : EllipticArithmeticConductorInput)
    (w : ℝ × ℝ → ℂ) (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y T : ℝ, 1 ≤ Y → 1 ≤ T → ∀ s : Finset ShortModel,
      (∀ E ∈ s, E.a ≠ 0) →
      (∀ E ∈ s, E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      (∑ r ∈ Finset.Icc 1 ⌊T⌋₊,
        Real.sqrt (conductorClassMass s (fun E => (scaledModelWeight w Y E).re) r)) ≤
        C * (Y ^ (5 / 12 : ℝ) * (1 + Real.log T) ^ 2 +
          Y ^ (1 / 6 : ℝ) * T * (1 + Real.log T)) := by
  obtain ⟨C₀, hC₀, hclass⟩ := log_compact_scaledModelWeight_conductor_class_mass hcond w hw hc
  obtain ⟨C₁, hC₁, hsum⟩ := hdivisor.divisor_sum
  obtain ⟨C₂, hC₂, hharmonic⟩ := hdivisor.divisor_harmonic
  refine ⟨Real.sqrt C₀ * (C₁ + C₂), by positivity, ?_⟩
  intro Y T hY hT s ha0 hΔ hs
  have hY0 : 0 ≤ Y := by linarith
  have hlog := Real.log_nonneg hT
  let R := Finset.Icc 1 ⌊T⌋₊
  have hR (r : ℕ) (hr : r ∈ R) : 0 < r ∧ (r : ℝ) ≤ T := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
    exact ⟨hl, (Nat.le_floor_iff (by linarith : 0 ≤ T)).mp hu⟩
  have hs₁ : Real.sqrt (C₀ * Y ^ (5 / 6 : ℝ)) = Real.sqrt C₀ * Y ^ (5 / 12 : ℝ) := by
    convert log_sqrt_scaled_rpow hC₀.le hY0 (5 / 6 : ℝ) using 1 <;> norm_num
  have hs₂ : Real.sqrt (C₀ * Y ^ (1 / 3 : ℝ)) = Real.sqrt C₀ * Y ^ (1 / 6 : ℝ) := by
    convert log_sqrt_scaled_rpow hC₀.le hY0 (1 / 3 : ℝ) using 1 <;> norm_num
  have hpoint (r : ℕ) (hr : r ∈ R) :
      Real.sqrt (conductorClassMass s (fun E => (scaledModelWeight w Y E).re) r) ≤
        Real.sqrt C₀ * (Y ^ (5 / 12 : ℝ) * ((r.divisors.card : ℝ) / (r : ℝ)) +
          Y ^ (1 / 6 : ℝ) * r.divisors.card) := by
    have hb := hclass Y hY s ha0 hΔ hs r
    have hh : conductorClassMass s (fun E => (scaledModelWeight w Y E).re) r ≤
        (r.divisors.card : ℝ) ^ 2 *
          ((C₀ * Y ^ (5 / 6 : ℝ)) / (r : ℝ) ^ 2 + C₀ * Y ^ (1 / 3 : ℝ)) := by
      convert hb using 1 <;> ring
    have h := log_sqrt_divisor_shape (Nat.cast_nonneg _) (by positivity) (by positivity)
      (by exact_mod_cast (hR r hr).1) hh
    rw [hs₁, hs₂] at h
    convert h using 1 <;> ring
  have hsτ := hsum T hT R hR
  have hhτ := hharmonic T hT R hR
  calc
    _ ≤ ∑ r ∈ R, Real.sqrt C₀ *
        (Y ^ (5 / 12 : ℝ) * ((r.divisors.card : ℝ) / (r : ℝ)) +
          Y ^ (1 / 6 : ℝ) * r.divisors.card) := Finset.sum_le_sum hpoint
    _ = Real.sqrt C₀ * (Y ^ (5 / 12 : ℝ) *
        (∑ r ∈ R, (r.divisors.card : ℝ) / (r : ℝ)) +
          Y ^ (1 / 6 : ℝ) * (∑ r ∈ R, (r.divisors.card : ℝ))) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
    _ ≤ Real.sqrt C₀ * (Y ^ (5 / 12 : ℝ) * (C₂ * (1 + Real.log T) ^ 2) +
        Y ^ (1 / 6 : ℝ) * (C₁ * T * (1 + Real.log T))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hhτ (by positivity))
          (mul_le_mul_of_nonneg_left hsτ (by positivity))) (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt C₀ * (C₁ + C₂)) *
        (Y ^ (5 / 12 : ℝ) * (1 + Real.log T) ^ 2 +
          Y ^ (1 / 6 : ℝ) * T * (1 + Real.log T)) := by
      have h₁ : 0 ≤ Real.sqrt C₀ * C₁ * (Y ^ (5 / 12 : ℝ) * (1 + Real.log T) ^ 2) :=
        by positivity
      have h₂ : 0 ≤ Real.sqrt C₀ * C₂ * (Y ^ (1 / 6 : ℝ) * T * (1 + Real.log T)) :=
        by positivity
      apply sub_nonneg.mp
      convert add_nonneg h₁ h₂ using 1 <;> ring

#print axioms log_compact_scaledModelWeight_conductor_class_mass
#print axioms log_compact_sum_sqrt_conductorClassMass

end EllipticFirstMoment
