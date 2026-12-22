import EllipticFirstMoment.Smoothing
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option autoImplicit false

/-! Exact exponential moments and uniform bounds for the common envelope
in eq:variable-tail-integral. The exponent is any positive real number;
the constants precede every positive length. No polynomial moment estimate
or elliptic L-value bound is an assumption of this file.
Development draft: compilation and statement audit are recorded separately. -/

namespace EllipticFirstMoment

open Set MeasureTheory
open scoped BigOperators

theorem rpow_exp_integrable_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ => y ^ (a - 1) * Real.exp (-(r * y))) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := a - 1) (p := 1) (b := r) (by linarith) (by norm_num) hr)

theorem exponentialEnvelope_rpow_eq {V y : ℝ} (hy : 0 < y) (s : ℝ) :
    y ^ s * exponentialEnvelope V y =
      (2 / Real.exp 1) * (y ^ (s - 1) * Real.exp (-((Real.pi / V) * y))) := by
  rw [exponentialEnvelope, Real.rpow_sub hy, Real.rpow_one]
  rw [show -(Real.pi * y / V) = -((Real.pi / V) * y) by ring]
  field_simp

theorem exponentialEnvelope_rpow_integrable {V s : ℝ} (hV : 0 < V) (hs : 0 < s) :
    IntegrableOn (fun y : ℝ => y ^ s * exponentialEnvelope V y) (Ioi 0) := by
  refine IntegrableOn.congr_fun
    ((rpow_exp_integrable_Ioi hs (div_pos Real.pi_pos hV)).const_mul
      (2 / Real.exp 1)) ?_ measurableSet_Ioi
  intro y hy
  exact (exponentialEnvelope_rpow_eq hy s).symm

theorem exponentialEnvelope_rpow_integral {V s : ℝ} (hV : 0 < V) (hs : 0 < s) :
    (∫ y : ℝ in Ioi 0, y ^ s * exponentialEnvelope V y) =
      (2 / Real.exp 1) * ((V / Real.pi) ^ s * Real.Gamma s) := by
  calc
    _ = ∫ y : ℝ in Ioi 0,
        (2 / Real.exp 1) * (y ^ (s - 1) * Real.exp (-((Real.pi / V) * y))) :=
      setIntegral_congr_fun measurableSet_Ioi
        (fun y hy => exponentialEnvelope_rpow_eq hy s)
    _ = _ := by
      rw [integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hs (div_pos Real.pi_pos hV)]
      congr 2
      congr 1
      field_simp

theorem exponentialEnvelope_rpow_integrable_one {V s : ℝ}
    (hV : 0 < V) (hs : 0 < s) :
    IntegrableOn (fun y : ℝ => y ^ s * exponentialEnvelope V y) (Ioi 1) := by
  apply (exponentialEnvelope_rpow_integrable hV hs).mono_set
  intro y hy
  change (0 : ℝ) < y
  exact lt_trans (by norm_num : (0 : ℝ) < 1) hy

theorem exponentialEnvelope_rpow_integral_one_le {V s : ℝ}
    (hV : 0 < V) (hs : 0 < s) :
    (∫ y : ℝ in Ioi 1, y ^ s * exponentialEnvelope V y) ≤
      (2 / Real.exp 1) * ((V / Real.pi) ^ s * Real.Gamma s) := by
  rw [← exponentialEnvelope_rpow_integral hV hs]
  apply setIntegral_mono_set (exponentialEnvelope_rpow_integrable hV hs)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : (0 : ℝ) < y := hy
    unfold exponentialEnvelope
    exact mul_nonneg (Real.rpow_nonneg hy0.le _) (by positivity)
  · apply Filter.Eventually.of_forall
    intro y hy
    change (0 : ℝ) < y
    exact lt_trans (by norm_num : (0 : ℝ) < 1) hy

/-- The small positive exponent also treats the constant term of the
second moment. This estimate holds for V < 1 as well as V >= 1. -/
theorem exponentialEnvelope_rpow_uniform {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 0 < V →
      (∫ y : ℝ in Ioi 1, y ^ s * exponentialEnvelope V y) ≤ C * V ^ s := by
  refine ⟨(2 / Real.exp 1) * (Real.Gamma s / Real.pi ^ s), by
    have := Real.Gamma_pos_of_pos hs
    positivity, ?_⟩
  intro V hV
  convert exponentialEnvelope_rpow_integral_one_le hV hs using 1
  rw [Real.div_rpow hV.le Real.pi_pos.le]
  ring

/-- A finite sum of arbitrary positive real powers can be integrated
against the same envelope, with a single constant uniform in its
nonnegative coefficients and in the length. -/
theorem exponentialEnvelope_finite_moment_bound {ι : Type*} (S : Finset ι)
    (r : ι → ℝ) (hr : ∀ i ∈ S, 0 < r i) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 0 < V →
      ∀ b : ι → ℝ, (∀ i ∈ S, 0 ≤ b i) →
      (∫ y : ℝ in Ioi 1, exponentialEnvelope V y *
        (∑ i ∈ S, b i * y ^ r i)) ≤ C * ∑ i ∈ S, b i * V ^ r i := by
  classical
  let c : ι → ℝ := fun i => (2 / Real.exp 1) * (Real.Gamma (r i) / Real.pi ^ r i)
  let C : ℝ := 1 + ∑ i ∈ S, c i
  have hc : ∀ i ∈ S, 0 < c i := by
    intro i hi
    dsimp only [c]
    have := Real.Gamma_pos_of_pos (hr i hi)
    positivity
  have hC : 0 < C := by
    have := Finset.sum_nonneg (fun i hi => (hc i hi).le)
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro V hV b hb
  have hci : ∀ i ∈ S, c i ≤ C := by
    intro i hi
    have hsum := Finset.single_le_sum (fun j hj => (hc j hj).le) hi
    dsimp only [C]
    linarith
  calc
    _ = ∑ i ∈ S, b i * (∫ y : ℝ in Ioi 1, y ^ r i * exponentialEnvelope V y) := by
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum S (fun i hi =>
        ((exponentialEnvelope_rpow_integrable_one hV (hr i hi)).const_mul (b i)).congr
          (Filter.Eventually.of_forall (fun y => by ring)))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by ring)
    _ ≤ ∑ i ∈ S, b i * (c i * V ^ r i) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hb i hi)
      convert exponentialEnvelope_rpow_integral_one_le hV (hr i hi) using 1
      dsimp only [c]
      rw [Real.div_rpow hV.le Real.pi_pos.le]
      ring
    _ ≤ ∑ i ∈ S, C * (b i * V ^ r i) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ = c i * (b i * V ^ r i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hci i hi)
          (mul_nonneg (hb i hi) (Real.rpow_nonneg hV.le _))
    _ = _ := (Finset.mul_sum ..).symm

#print axioms rpow_exp_integrable_Ioi
#print axioms exponentialEnvelope_rpow_eq
#print axioms exponentialEnvelope_rpow_integrable
#print axioms exponentialEnvelope_rpow_integral
#print axioms exponentialEnvelope_rpow_integrable_one
#print axioms exponentialEnvelope_rpow_integral_one_le
#print axioms exponentialEnvelope_rpow_uniform
#print axioms exponentialEnvelope_finite_moment_bound

end EllipticFirstMoment
