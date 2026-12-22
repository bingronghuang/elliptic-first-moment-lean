import EllipticFirstMoment.YoungCubicMellinKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false

/-! # Exact normalization of the principal-residue Mellin kernel

The actual double Mellin transform is evaluated at its first pole, `s₁=1`.
Positive changes of variables produce exactly `U*V^s`, hence `U*sqrt V`
on the second critical line. The normalized oscillation parameter is
`U^3/(V*q)`, which becomes `-H^3/(c*P*k^2)` on the original branch scales.
This file proves integral identities and exact norms, not rapid decay
in that phase parameter or a contour shift. Draft pending compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped Topology

theorem positiveMellinFactor_one (x : ℝ) : positiveMellinFactor x 1 = 1 := by
  simp [positiveMellinFactor]

theorem positiveMellinFactor_mul {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (s : ℂ) :
    positiveMellinFactor (a * x) s =
      positiveMellinFactor a s * positiveMellinFactor x s := by
  simp only [positiveMellinFactor, Real.log_mul ha.ne' hx.ne', Complex.ofReal_add,
    add_mul, Complex.exp_add]

theorem positiveMellinFactor_jacobian {a : ℝ} (ha : 0 < a) (s : ℂ) :
    (a : ℂ) * positiveMellinFactor a s = (a : ℂ) ^ s := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  calc
    _ = (a : ℂ) ^ (s - 1) * (a : ℂ) := by
      rw [positiveMellinFactor_eq_cpow ha]
      ring
    _ = (a : ℂ) ^ (s - 1 + 1) := by
      rw [Complex.cpow_add (s - 1) 1 haC, Complex.cpow_one]
    _ = _ := by rw [sub_add_cancel]

theorem complex_integral_Ioi_positive_scale (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Ioi 0, f x) =
      (a : ℂ) * ∫ x : ℝ in Ioi 0, f (a * x) := by
  simpa only [mul_zero, Complex.real_smul] using
    (integral_comp_mul_left_Ioi' f 0 ha).symm

noncomputable def normalizedPrincipalResidueKernel
    (F : ℝ × ℝ → ℂ) (R : ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, ∫ y : ℝ in Ioi 0,
    Complex.exp (Complex.ofReal (2 * Real.pi * (R * x ^ 3 / y)) * Complex.I) *
      F (x, y) * positiveMellinFactor y s

theorem principal_residue_inner_scale (F : ℝ × ℝ → ℂ)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (s : ℂ) (x : ℝ) :
    (∫ v : ℝ in Ioi 0,
      Complex.exp (Complex.ofReal (2 * Real.pi * ((U * x) ^ 3 / (v * (q : ℝ)))) * Complex.I) *
        F ((U * x) / U, v / V) * positiveMellinFactor v s) =
      (V : ℂ) ^ s * ∫ y : ℝ in Ioi 0,
        Complex.exp (Complex.ofReal (2 * Real.pi * ((U ^ 3 / (V * (q : ℝ))) * x ^ 3 / y)) * Complex.I) *
          F (x, y) * positiveMellinFactor y s := by
  rw [complex_integral_Ioi_positive_scale _ hV]
  have hpoint (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      Complex.exp (Complex.ofReal (2 * Real.pi * ((U * x) ^ 3 / ((V * y) * (q : ℝ)))) * Complex.I) *
        F ((U * x) / U, (V * y) / V) * positiveMellinFactor (V * y) s =
      positiveMellinFactor V s *
        (Complex.exp (Complex.ofReal (2 * Real.pi * ((U ^ 3 / (V * (q : ℝ))) * x ^ 3 / y)) * Complex.I) *
          F (x, y) * positiveMellinFactor y s) := by
    have hphase : (U * x) ^ 3 / ((V * y) * (q : ℝ)) =
        (U ^ 3 / (V * (q : ℝ))) * x ^ 3 / y := by
      simp only [div_eq_mul_inv, mul_pow, mul_inv_rev]
      ring
    rw [hphase, positiveMellinFactor_mul hV hy]
    simp only [mul_div_cancel_left₀ x hU.ne', mul_div_cancel_left₀ y hV.ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul]
  rw [← mul_assoc, positiveMellinFactor_jacobian hV]

/-- Both scale changes are applied to the actual iterated integrals.
No Fubini interchange or unnamed Mellin normalization is used. -/
theorem principal_residue_kernel_scale (F : ℝ × ℝ → ℂ)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (s : ℂ) :
    youngCubicMellinKernel F U V q 1 s =
      ((U : ℂ) * (V : ℂ) ^ s) *
        normalizedPrincipalResidueKernel F (U ^ 3 / (V * (q : ℝ))) s := by
  unfold youngCubicMellinKernel
  simp only [positiveMellinFactor_one, mul_one]
  rw [complex_integral_Ioi_positive_scale _ hU]
  have hpoint (x : ℝ) (_hx : x ∈ Ioi (0 : ℝ)) :=
    principal_residue_inner_scale F hU hV q s x
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul]
  dsimp only [normalizedPrincipalResidueKernel]
  ring

theorem principal_residue_kernel_scale_norm (F : ℝ × ℝ → ℂ)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ)
    {s : ℂ} (hs : s.re = 1 / 2) :
    ‖youngCubicMellinKernel F U V q 1 s‖ =
      U * Real.sqrt V *
        ‖normalizedPrincipalResidueKernel F (U ^ 3 / (V * (q : ℝ))) s‖ := by
  rw [principal_residue_kernel_scale F hU hV, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU,
    Complex.norm_cpow_eq_rpow_re_of_pos hV, hs, ← Real.sqrt_eq_rpow]

/-- The exact signed phase on `U=H/(g₀e)`, `V=P`; the denominator in
the original cubic exponential is `q=-c*k²/(g₀e)³`. -/
theorem principal_residue_signed_phase {H P c k r : ℝ}
    (hP : 0 < P) (hc : 0 < c) (hk : 0 < k) (hr : 0 < r) :
    (H / r) ^ 3 / (P * (-(c * k ^ 2 / r ^ 3))) =
      -(H ^ 3 / (c * P * k ^ 2)) := by
  field_simp

#print axioms positiveMellinFactor_one
#print axioms positiveMellinFactor_mul
#print axioms positiveMellinFactor_jacobian
#print axioms complex_integral_Ioi_positive_scale
#print axioms principal_residue_inner_scale
#print axioms principal_residue_kernel_scale
#print axioms principal_residue_kernel_scale_norm
#print axioms principal_residue_signed_phase

end EllipticFirstMoment
