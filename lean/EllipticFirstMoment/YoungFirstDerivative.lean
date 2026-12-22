import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

set_option autoImplicit false

/-!
# The monotone first-derivative step towards van der Corput

On a fixed real interval, the real phase derivative stays on one side of
zero at distance at least μ. Its derivative has a fixed sign. The reciprocal
variation is computed by the fundamental theorem of calculus. Integration
by parts for the actual complex exponential then gives 3/μ.

No oscillatory estimate, variation estimate or integration identity is an
input. The second-derivative threshold decomposition is a separate module.
This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment.YoungVanDerCorput

open MeasureTheory Set
open scoped Interval

/-- A phase slope on one fixed side of zero has the indicated absolute gap. -/
theorem abs_slope_ge {a b μ : ℝ} (hμ : 0 < μ) (D : ℝ → ℝ)
    (hsign : (∀ x ∈ uIcc a b, μ ≤ D x) ∨ (∀ x ∈ uIcc a b, D x ≤ -μ))
    {x : ℝ} (hx : x ∈ uIcc a b) : μ ≤ |D x| := by
  rcases hsign with hpos | hneg
  · exact (hpos x hx).trans (le_abs_self _)
  · have hd : D x ≤ 0 := by linarith [hneg x hx]
    rw [abs_of_nonpos hd]
    linarith [hneg x hx]

/-- The endpoint reciprocal difference is at most 1/μ, on either side of zero. -/
theorem reciprocal_endpoint_diff_le {a b μ : ℝ} (hμ : 0 < μ) (D : ℝ → ℝ)
    (hsign : (∀ x ∈ uIcc a b, μ ≤ D x) ∨ (∀ x ∈ uIcc a b, D x ≤ -μ)) :
    |(D a)⁻¹ - (D b)⁻¹| ≤ 1 / μ := by
  rcases hsign with hpos | hneg
  · have ha := hpos a (by simp)
    have hb := hpos b (by simp)
    have hia : 0 ≤ (D a)⁻¹ := inv_nonneg.mpr (hμ.le.trans ha)
    have hib : 0 ≤ (D b)⁻¹ := inv_nonneg.mpr (hμ.le.trans hb)
    have hia' : (D a)⁻¹ ≤ 1 / μ := by
      simpa only [inv_eq_one_div] using one_div_le_one_div_of_le hμ ha
    have hib' : (D b)⁻¹ ≤ 1 / μ := by
      simpa only [inv_eq_one_div] using one_div_le_one_div_of_le hμ hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have ha := hneg a (by simp)
    have hb := hneg b (by simp)
    have hia : (D a)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
    have hib : (D b)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
    have hia' : -(1 / μ) ≤ (D a)⁻¹ := by
      have h := one_div_le_one_div_of_le hμ (show μ ≤ -D a by linarith)
      rw [← inv_eq_one_div, inv_neg] at h
      linarith
    have hib' : -(1 / μ) ≤ (D b)⁻¹ := by
      have h := one_div_le_one_div_of_le hμ (show μ ≤ -D b by linarith)
      rw [← inv_eq_one_div, inv_neg] at h
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Compute the reciprocal variation from the actual derivative of D.
The two signs of D and the two signs of D' are all included. -/
theorem reciprocal_variation_le {a b μ : ℝ} (hμ : 0 < μ)
    (D D₁ : ℝ → ℝ)
    (hD : ∀ x ∈ uIcc a b, HasDerivAt D (D₁ x) x)
    (hD₁ : ContinuousOn D₁ (uIcc a b))
    (hsign : (∀ x ∈ uIcc a b, μ ≤ D x) ∨ (∀ x ∈ uIcc a b, D x ≤ -μ))
    (hderivsign : (∀ x ∈ uIcc a b, 0 ≤ D₁ x) ∨
      (∀ x ∈ uIcc a b, D₁ x ≤ 0)) :
    (∫ x in a..b, |D₁ x| / (D x) ^ 2) ≤ 1 / μ := by
  have hD0 (x : ℝ) (hx : x ∈ uIcc a b) : D x ≠ 0 := by
    have h := abs_slope_ge hμ D hsign hx
    intro hz
    rw [hz, abs_zero] at h
    linarith
  have hDc : ContinuousOn D (uIcc a b) :=
    fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun x => |D₁ x| / (D x) ^ 2) volume a b :=
    (hD₁.abs.div (hDc.pow 2) (fun x hx => pow_ne_zero 2 (hD0 x hx))).intervalIntegrable
  have hdiff := reciprocal_endpoint_diff_le hμ D hsign
  rcases hderivsign with hpos | hneg
  · have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun y => -(D y)⁻¹) (|D₁ x| / (D x) ^ 2) x := by
      intro x hx
      simpa only [abs_of_nonneg (hpos x hx), neg_div, neg_neg] using!
        ((hD x hx).inv (hD0 x hx)).neg
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hupper := (abs_le.mp hdiff).2
    rw [heq]
    linarith
  · have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun y => (D y)⁻¹) (|D₁ x| / (D x) ^ 2) x := by
      intro x hx
      simpa only [abs_of_nonpos (hneg x hx)] using! (hD x hx).inv (hD0 x hx)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hlower := (abs_le.mp hdiff).1
    rw [heq]
    linarith

noncomputable def oscillator (φ : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((φ x : ℂ) * Complex.I)

theorem oscillator_norm (φ : ℝ → ℝ) (x : ℝ) : ‖oscillator φ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem oscillator_hasDerivAt {φ : ℝ → ℝ} {D x : ℝ} (hφ : HasDerivAt φ D x) :
    HasDerivAt (oscillator φ) (oscillator φ x * (D : ℂ) * Complex.I) x := by
  simpa only [oscillator, mul_assoc] using! (hφ.ofReal_comp.mul_const Complex.I).cexp

/-- The bare first-derivative estimate obtained from actual integration by parts. -/
theorem first_derivative_norm_le {a b μ : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (φ D D₁ : ℝ → ℝ)
    (hφ : ∀ x ∈ uIcc a b, HasDerivAt φ (D x) x)
    (hD : ∀ x ∈ uIcc a b, HasDerivAt D (D₁ x) x)
    (hD₁ : ContinuousOn D₁ (uIcc a b))
    (hsign : (∀ x ∈ uIcc a b, μ ≤ D x) ∨ (∀ x ∈ uIcc a b, D x ≤ -μ))
    (hderivsign : (∀ x ∈ uIcc a b, 0 ≤ D₁ x) ∨
      (∀ x ∈ uIcc a b, D₁ x ≤ 0)) :
    ‖∫ x in a..b, oscillator φ x‖ ≤ 3 / μ := by
  let B : ℝ → ℂ := fun x => (D x : ℂ)⁻¹
  let B₁ : ℝ → ℂ := fun x => -(D₁ x : ℂ) / (D x : ℂ) ^ 2
  have habs (x : ℝ) (hx : x ∈ uIcc a b) : μ ≤ |D x| :=
    abs_slope_ge hμ D hsign hx
  have hD0 (x : ℝ) (hx : x ∈ uIcc a b) : D x ≠ 0 := by
    intro hz
    have h := habs x hx
    rw [hz, abs_zero] at h
    linarith
  have hDc : ContinuousOn D (uIcc a b) :=
    fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hDC : ContinuousOn (fun x => (D x : ℂ)) (uIcc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hDc
  have hD₁C : ContinuousOn (fun x => (D₁ x : ℂ)) (uIcc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hD₁
  have hB : ∀ x ∈ uIcc a b, HasDerivAt B (B₁ x) x := by
    intro x hx
    simpa only [B, B₁] using!
      (hD x hx).ofReal_comp.inv (Complex.ofReal_ne_zero.mpr (hD0 x hx))
  have hB₁c : ContinuousOn B₁ (uIcc a b) :=
    hD₁C.neg.div (hDC.pow 2)
      (fun x hx => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hD0 x hx)))
  have hEc : ContinuousOn (oscillator φ) (uIcc a b) :=
    fun x hx => (oscillator_hasDerivAt (hφ x hx)).continuousAt.continuousWithinAt
  have hEi : IntervalIntegrable
      (fun x => oscillator φ x * (D x : ℂ) * Complex.I) volume a b :=
    ((hEc.mul hDC).mul continuousOn_const).intervalIntegrable
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hB
    (fun x hx => oscillator_hasDerivAt (hφ x hx)) hB₁c.intervalIntegrable hEi
  have heq : Complex.I * (∫ x in a..b, oscillator φ x) =
      B b * oscillator φ b - B a * oscillator φ a -
        ∫ x in a..b, B₁ x * oscillator φ x := by
    calc
      _ = ∫ x in a..b, B x * (oscillator φ x * (D x : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only [B]
        field_simp [Complex.ofReal_ne_zero.mpr (hD0 x hx)]
        <;> ring
      _ = _ := hparts
  have hboundary (x : ℝ) (hx : x ∈ uIcc a b) :
      ‖B x * oscillator φ x‖ ≤ 1 / μ := by
    dsimp only [B]
    rw [norm_mul, oscillator_norm, mul_one, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, inv_eq_one_div]
    exact one_div_le_one_div_of_le hμ (habs x hx)
  have hvariation : ‖∫ x in a..b, B₁ x * oscillator φ x‖ ≤ 1 / μ := by
    calc
      _ ≤ ∫ x in a..b, |D₁ x| / (D x) ^ 2 := by
        apply intervalIntegral.norm_integral_le_of_norm_le hab
        · exact Filter.Eventually.of_forall (fun x _ => by
            dsimp only [B₁]
            simp only [norm_mul, oscillator_norm, mul_one, norm_div, norm_neg,
              norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, le_refl])
        · exact (hD₁.abs.div (hDc.pow 2)
            (fun x hx => pow_ne_zero 2 (hD0 x hx))).intervalIntegrable
      _ ≤ _ := reciprocal_variation_le hμ D D₁ hD hD₁ hsign hderivsign
  calc
    ‖∫ x in a..b, oscillator φ x‖ = ‖Complex.I * ∫ x in a..b, oscillator φ x‖ := by
      simp only [norm_mul, Complex.norm_I, one_mul]
    _ = ‖B b * oscillator φ b - B a * oscillator φ a -
        ∫ x in a..b, B₁ x * oscillator φ x‖ := congrArg norm heq
    _ ≤ ‖B b * oscillator φ b - B a * oscillator φ a‖ +
        ‖∫ x in a..b, B₁ x * oscillator φ x‖ := norm_sub_le _ _
    _ ≤ ‖B b * oscillator φ b‖ + ‖B a * oscillator φ a‖ +
        ‖∫ x in a..b, B₁ x * oscillator φ x‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ 1 / μ + 1 / μ + 1 / μ :=
      add_le_add (add_le_add (hboundary b (by simp)) (hboundary a (by simp))) hvariation
    _ = 3 / μ := by ring

/-- The first-derivative estimate for a literal C² real phase. -/
theorem first_derivative_norm_le_of_contDiff {a b μ : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hsign : (∀ x ∈ uIcc a b, μ ≤ deriv φ x) ∨
      (∀ x ∈ uIcc a b, deriv φ x ≤ -μ))
    (hderivsign : (∀ x ∈ uIcc a b, 0 ≤ deriv (deriv φ) x) ∨
      (∀ x ∈ uIcc a b, deriv (deriv φ) x ≤ 0)) :
    ‖∫ x in a..b, oscillator φ x‖ ≤ 3 / μ := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  exact first_derivative_norm_le hab hμ φ (deriv φ) (deriv (deriv φ))
    (fun x _ => (hφd x).hasDerivAt)
    (fun x _ => (hφ.differentiable_deriv_two x).hasDerivAt)
    hφ₁.continuous_deriv_one.continuousOn hsign hderivsign

#print axioms abs_slope_ge
#print axioms reciprocal_endpoint_diff_le
#print axioms reciprocal_variation_le
#print axioms oscillator_norm
#print axioms oscillator_hasDerivAt
#print axioms first_derivative_norm_le
#print axioms first_derivative_norm_le_of_contDiff

end EllipticFirstMoment.YoungVanDerCorput
