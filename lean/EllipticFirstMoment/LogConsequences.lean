import EllipticFirstMoment.LogLowerParameters
import EllipticFirstMoment.LogTargets
import EllipticFirstMoment.PPVWExternalShaApplication

set_option autoImplicit false
set_option maxHeartbeats 500000

/-! Consequences of the stronger logarithmic statement. This file
does not assume that statement as a classical input: it proves the
implications used after the actual logarithmic endpoint is supplied.
The named PPVW/BSD external-object boundary is retained explicitly. -/

namespace EllipticFirstMoment

theorem log_power_eventually_le_height_power (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → (Real.log X) ^ r ≤ X ^ ε := by
  obtain ⟨X₀, hX₀, hb⟩ := log_power_mul_rpow_neg_eventually_le r
    (c := ε) (C := 1) (ε := 1) hε (by norm_num) (by norm_num)
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX
  have hX0 : 0 < X := (by norm_num : (0 : ℝ) < 2).trans_le (hX₀.trans hX)
  have hp := hb X hX
  simp only [one_mul] at hp
  calc
    _ = ((Real.log X) ^ r * X ^ (-ε)) * X ^ ε := by
      rw [mul_assoc, ← Real.rpow_add hX0, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ 1 * X ^ ε := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := one_mul _

theorem logarithmic_first_moment_implies_epsilon (hlog : LogFirstMomentStatement) :
    EllipticFirstMomentStatement := by
  obtain ⟨hlower, hupper⟩ := hlog
  obtain ⟨c, X₁, hc, hX₁, hl⟩ := hlower 1 (by norm_num)
  obtain ⟨C, X₂, hC, hX₂, hu⟩ := hupper
  intro ε hε
  obtain ⟨X₃, hX₃, hloglower⟩ := log_power_eventually_le_height_power (101 / 18 + 1) hε
  obtain ⟨X₄, hX₄, hlogupper⟩ := log_power_eventually_le_height_power 2 hε
  let X₀ : ℝ := max (max X₁ X₂) (max (max X₃ X₄) (Real.exp 1))
  have hlarge : 3 ≤ X₀ := hX₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c, C, X₀, hc, hC, by linarith only [hlarge], ?_⟩
  intro X hX
  have hX1 : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX2 : X₂ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX3 : X₃ ≤ X :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hX
  have hX4 : X₄ ≤ X :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := (by norm_num : (0 : ℝ) < 3).trans_le (hX₁.trans hX1)
  have hlogX1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr
    (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
  have hlogX : 0 < Real.log X := zero_lt_one.trans_le hlogX1
  constructor
  · calc
      _ = c * X ^ (5 / 6 : ℝ) / X ^ ε := by rw [Real.rpow_sub hX0]; ring
      _ ≤ c * X ^ (5 / 6 : ℝ) / (Real.log X) ^ (101 / 18 + 1 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogX _)
          (hloglower X hX3)
      _ ≤ _ := hl X hX1
  · have hsqrt : Real.sqrt (Real.log X) ≤ Real.log X := by
      rw [Real.sqrt_eq_rpow]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlogX1
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hloglog : Real.log (Real.log X) ≤ Real.log X :=
      (Real.log_le_sub_one_of_pos hlogX).trans (sub_le_self _ zero_le_one)
    have hloss : Real.sqrt (Real.log X) * Real.log (Real.log X) ≤ (Real.log X) ^ (2 : ℝ) := by
      simpa only [Real.rpow_ofNat, pow_two] using
        mul_le_mul hsqrt hloglog (Real.log_nonneg hlogX1) hlogX.le
    calc
      _ ≤ C * X ^ (5 / 6 : ℝ) * Real.sqrt (Real.log X) * Real.log (Real.log X) := hu X hX2
      _ = C * X ^ (5 / 6 : ℝ) * (Real.sqrt (Real.log X) * Real.log (Real.log X)) := by ring
      _ ≤ C * X ^ (5 / 6 : ℝ) * X ^ ε :=
        mul_le_mul_of_nonneg_left (hloss.trans (hlogupper X hX4)) (by positivity)
      _ = _ := by rw [Real.rpow_add hX0]; ring

universe u

theorem externalShaAverage_of_logarithmic_firstMoment
    (data : ExternalShaFamily.{u}) (BSD : Prop)
    (hcontinuation : EllipticContinuationInput) (hcount : HeightFamilyCountInput)
    (hlog : LogFirstMomentStatement)
    (hfinite : ExternalBSDFinitenessInput data BSD)
    (hPPVW : PPVWTheorem642cExternalInput data BSD) (hBSD : BSD) :
    (∀ E : PPVWModel, Finite (data.group E)) ∧ ExternalShaAverageEpsilonStatement data :=
  externalShaAverage_of_firstMoment data BSD hcontinuation hcount
    (logarithmic_first_moment_implies_epsilon hlog) hfinite hPPVW hBSD

#print axioms log_power_eventually_le_height_power
#print axioms logarithmic_first_moment_implies_epsilon
#print axioms externalShaAverage_of_logarithmic_firstMoment

end EllipticFirstMoment
