import EllipticFirstMoment.NonprincipalCharacterPartialSums
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.SumCoeff

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Abel representation of a nonprincipal Dirichlet L-function

The bounded partial sums of the actual character give a Mellin transform
holomorphic on Re s>0. On Re s>1, summation by parts identifies it with
the L-series. Analytic uniqueness then identifies it with mathlib's
continued L-function throughout Re s>0, without assuming a growth bound.

This file is new and awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set Filter Asymptotics
open scoped Topology

theorem dirichletAbelAmplitude_isBigO_atTop {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    dirichletAbelAmplitude χ =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound (q : ℝ) (Eventually.of_forall fun x => ?_)
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using
    dirichletAbelAmplitude_norm_le χ hχ x

theorem dirichletAbelAmplitude_isBigO_zero {q : ℕ}
    (χ : DirichletCharacter ℂ q) (b : ℝ) :
    dirichletAbelAmplitude χ =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with x hx
  rw [dirichletAbelAmplitude_zero_of_le_one χ hx.le, norm_zero, zero_mul]

theorem dirichletAbelAmplitude_mellinConvergent {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (dirichletAbelAmplitude χ) (-s) := by
  apply mellinConvergent_of_isBigO_rpow
    ((dirichletAbelAmplitude_locallyIntegrable χ hχ).locallyIntegrableOn _)
    (dirichletAbelAmplitude_isBigO_atTop χ hχ)
    (show (-s).re < 0 by simpa only [Complex.neg_re] using neg_lt_zero.mpr hs)
    (dirichletAbelAmplitude_isBigO_zero χ ((-s).re - 1))
  linarith

theorem dirichletAbelAmplitude_mellin_differentiableAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (dirichletAbelAmplitude χ)) (-s) := by
  apply mellin_differentiableAt_of_isBigO_rpow
    ((dirichletAbelAmplitude_locallyIntegrable χ hχ).locallyIntegrableOn _)
    (dirichletAbelAmplitude_isBigO_atTop χ hχ)
    (show (-s).re < 0 by simpa only [Complex.neg_re] using neg_lt_zero.mpr hs)
    (dirichletAbelAmplitude_isBigO_zero χ ((-s).re - 1))
  linarith

noncomputable def dirichletAbelLFunction {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s * mellin (dirichletAbelAmplitude χ) (-s)

theorem dirichletAbelLFunction_differentiableAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (dirichletAbelLFunction χ) s := by
  exact differentiableAt_id.mul
    ((dirichletAbelAmplitude_mellin_differentiableAt χ hχ hs).comp s
      differentiableAt_id.neg)

theorem dirichletAbel_mellin_eq_integral {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (dirichletAbelAmplitude χ) (-s) =
      ∫ x in Ioi (1 : ℝ), dirichletPartialSum χ x * (x : ℂ) ^ (-(s + 1)) := by
  have heq : (fun x : ℝ => (x : ℂ) ^ (-s - 1) • dirichletAbelAmplitude χ x) =
      (Ioi (1 : ℝ)).indicator
        (fun x => dirichletPartialSum χ x * (x : ℂ) ^ (-(s + 1))) := by
    funext x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · simp only [dirichletAbelAmplitude, indicator_of_mem hx, smul_eq_mul]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · simp only [dirichletAbelAmplitude, indicator_of_notMem hx, smul_zero]
  have hset : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 :=
    inter_eq_right.mpr (Ioi_subset_Ioi_iff.mpr (show (0 : ℝ) ≤ 1 from zero_le_one))
  rw [mellin, heq, setIntegral_indicator measurableSet_Ioi, hset]

theorem nonprincipal_character_partialSums_isBigO {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (0 : ℝ)) := by
  refine IsBigO.of_bound (q : ℝ) (Eventually.of_forall fun n => ?_)
  simpa only [Real.rpow_zero, norm_one, mul_one] using
    nonprincipal_character_sum_Icc_norm_le χ hχ n

theorem nonprincipal_LFunction_eq_Abel_of_one_lt_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = dirichletAbelLFunction χ s := by
  rw [χ.LFunction_eq_LSeries hs, dirichletAbelLFunction,
    dirichletAbel_mellin_eq_integral]
  exact LSeries_eq_mul_integral (fun n => χ (n : ZMod q)) (r := 0) le_rfl
    (lt_trans zero_lt_one hs) (χ.LSeriesSummable_of_one_lt_re hs)
    (nonprincipal_character_partialSums_isBigO χ hχ)

theorem nonprincipal_LFunction_eq_Abel {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = dirichletAbelLFunction χ s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hopen
  have hA : AnalyticOnNhd ℂ (dirichletAbelLFunction χ) {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hopen
    exact (dirichletAbelLFunction_differentiableAt χ hχ hz).differentiableWithinAt
  apply hL.eqOn_of_preconnected_of_eventuallyEq hA
    (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) _ hs
  have he : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [he] with z hz
  exact nonprincipal_LFunction_eq_Abel_of_one_lt_re χ hχ hz

theorem nonprincipal_LFunction_eq_integral {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s =
      s * ∫ x in Ioi (1 : ℝ), dirichletPartialSum χ x * (x : ℂ) ^ (-(s + 1)) := by
  rw [nonprincipal_LFunction_eq_Abel χ hχ hs, dirichletAbelLFunction,
    dirichletAbel_mellin_eq_integral]

theorem nonprincipal_Abel_integral_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ x in Ioi (1 : ℝ), dirichletPartialSum χ x * (x : ℂ) ^ (-(s + 1))‖ ≤
      (q : ℝ) / s.re := by
  have hint : IntegrableOn (fun x : ℝ => (q : ℝ) * x ^ (-(s.re + 1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one).const_mul
      (q : ℝ)
  calc
    _ ≤ ∫ x in Ioi (1 : ℝ), (q : ℝ) * x ^ (-(s.re + 1)) := by
      refine norm_integral_le_of_norm_le hint ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hx)]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (dirichletPartialSum_norm_le χ hχ x)
        (Real.rpow_nonneg (lt_trans zero_lt_one hx).le _)
    _ = (q : ℝ) / s.re := by
      rw [integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one,
        Real.one_rpow]
      rw [show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq]
      ring

theorem nonprincipal_LFunction_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [nonprincipal_LFunction_eq_integral χ hχ hs, norm_mul]
  calc
    _ ≤ ‖s‖ * ((q : ℝ) / s.re) :=
      mul_le_mul_of_nonneg_left (nonprincipal_Abel_integral_norm_le χ hχ hs) (norm_nonneg s)
    _ = (q : ℝ) * ‖s‖ / s.re := by ring

theorem nonprincipal_LFunction_norm_le_on_rightHalfPlane {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {a : ℝ} (ha : 0 < a)
    {s : ℂ} (hs : a ≤ s.re) :
    ‖χ.LFunction s‖ ≤ ((q : ℝ) / a) * ‖s‖ := by
  calc
    _ ≤ (q : ℝ) * ‖s‖ / s.re := nonprincipal_LFunction_norm_le χ hχ (ha.trans_le hs)
    _ ≤ (q : ℝ) * ‖s‖ / a :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg q) (norm_nonneg s)) ha hs
    _ = ((q : ℝ) / a) * ‖s‖ := by ring

#print axioms dirichletAbelAmplitude_isBigO_atTop
#print axioms dirichletAbelAmplitude_isBigO_zero
#print axioms dirichletAbelAmplitude_mellinConvergent
#print axioms dirichletAbelAmplitude_mellin_differentiableAt
#print axioms dirichletAbelLFunction_differentiableAt
#print axioms dirichletAbel_mellin_eq_integral
#print axioms nonprincipal_character_partialSums_isBigO
#print axioms nonprincipal_LFunction_eq_Abel_of_one_lt_re
#print axioms nonprincipal_LFunction_eq_Abel
#print axioms nonprincipal_LFunction_eq_integral
#print axioms nonprincipal_Abel_integral_norm_le
#print axioms nonprincipal_LFunction_norm_le
#print axioms nonprincipal_LFunction_norm_le_on_rightHalfPlane

end EllipticFirstMoment
