import EllipticFirstMoment.ActualCompactUpper
import EllipticFirstMoment.Targets
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

set_option autoImplicit false

/-!
# A fixed Schwartz weight covering the actual height family

This is the standard compact smooth cutoff supplied by mathlib, on the
sup-norm plane with inner radius one and outer radius two. The real
nonnegative cutoff is regarded as complex-valued and bundled as a Schwartz
map. The original constants 4 and 27 in the height prove that every model
in the height family is sampled inside the inner unit square.

No existence or covering assumption on a weight remains at the endpoint.
This source awaits root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace UpperCoverWeight

def bump : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def weight : 𝓢(ℝ × ℝ, ℂ) :=
  (show HasCompactSupport (fun z : ℝ × ℝ => bump z • (1 : ℂ)) from
    bump.hasCompactSupport.smul_right).toSchwartzMap
      (bump.contDiff.smul contDiff_const)

theorem weight_apply (z : ℝ × ℝ) : weight z = (bump z : ℂ) := by
  change bump z • (1 : ℂ) = (bump z : ℂ)
  simp only [Complex.real_smul, mul_one]

theorem weight_real (z : ℝ × ℝ) : weight z = ((weight z).re : ℂ) := by
  simp only [weight_apply, Complex.ofReal_re]

theorem weight_nonneg (z : ℝ × ℝ) : 0 ≤ (weight z).re := by
  rw [weight_apply, Complex.ofReal_re]
  exact bump.nonneg

theorem weight_hasCompactSupport : HasCompactSupport (weight : ℝ × ℝ → ℂ) := by
  change HasCompactSupport (fun z : ℝ × ℝ => bump z • (1 : ℂ))
  exact bump.hasCompactSupport.smul_right

theorem weight_one_on_square (z : ℝ × ℝ) (ha : |z.1| ≤ 1) (hb : |z.2| ≤ 1) :
    weight z = 1 := by
  have hz : z ∈ Metric.closedBall (0 : ℝ × ℝ) bump.rIn := by
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    change ‖z‖ ≤ 1
    simpa only [Prod.norm_def, Real.norm_eq_abs] using max_le ha hb
  rw [weight_apply, bump.one_of_mem_closedBall hz, Complex.ofReal_one]

/-- The actual height inequality places both normalized coordinates in [-1,1]. -/
theorem normalized_coordinates {X : ℝ} (hX : 0 < X) (E : ShortModel)
    (hheight : (E.height : ℝ) ≤ X) :
    |(E.a : ℝ) / ((X / 4) ^ (1 / 3 : ℝ))| ≤ 1 ∧
      |(E.b : ℝ) / Real.sqrt (X / 27)| ≤ 1 := by
  have haH : 4 * |(E.a : ℝ)| ^ 3 ≤ (E.height : ℝ) := by
    exact_mod_cast (show 4 * |E.a| ^ 3 ≤ E.height from le_max_left _ _)
  have hbH : 27 * (E.b : ℝ) ^ 2 ≤ (E.height : ℝ) := by
    exact_mod_cast (show 27 * E.b ^ 2 ≤ E.height from le_max_right _ _)
  have hA : 0 < (X / 4) ^ (1 / 3 : ℝ) := by positivity
  have hB : 0 < Real.sqrt (X / 27) := by positivity
  have ha3 : |(E.a : ℝ)| ^ 3 ≤ X / 4 := by linarith
  have hb2 : (E.b : ℝ) ^ 2 ≤ X / 27 := by linarith
  have ha : |(E.a : ℝ)| ≤ (X / 4) ^ (1 / 3 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hA.le
    rwa [model_scale_cube (by positivity : 0 ≤ X / 4)]
  have hb : |(E.b : ℝ)| ≤ Real.sqrt (X / 27) := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hb2
  constructor
  · rw [abs_div, abs_of_pos hA]
    exact (div_le_one hA).mpr ha
  · rw [abs_div, abs_of_pos hB]
    exact (div_le_one hB).mpr hb

theorem weight_covers_heightFamily {X : ℝ} (hX : 0 < X) :
    ∀ E ∈ heightFamily X, 1 ≤ (ActualCompactUpper.heightModelWeight weight X E).re := by
  intro E hE
  have hcoord := normalized_coordinates hX E ((mem_heightFamily X E).mp hE).2.2
  have hone := weight_one_on_square
    ((E.a : ℝ) / ((X / 4) ^ (1 / 3 : ℝ)), (E.b : ℝ) / Real.sqrt (X / 27))
    hcoord.1 hcoord.2
  change 1 ≤ (weight _).re
  rw [hone, Complex.one_re]

end UpperCoverWeight

#print axioms UpperCoverWeight.bump
#print axioms UpperCoverWeight.weight
#print axioms UpperCoverWeight.weight_apply
#print axioms UpperCoverWeight.weight_real
#print axioms UpperCoverWeight.weight_nonneg
#print axioms UpperCoverWeight.weight_hasCompactSupport
#print axioms UpperCoverWeight.weight_one_on_square
#print axioms UpperCoverWeight.normalized_coordinates
#print axioms UpperCoverWeight.weight_covers_heightFamily

end EllipticFirstMoment
