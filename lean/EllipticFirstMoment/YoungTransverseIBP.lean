import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Two integrations by parts in the transverse Mellin frequency

The actual linear oscillator exp(i τ x) is differentiated and integrated.
The amplitude and its first derivative vanish at both finite endpoints.
No integration-by-parts identity or Fourier decay bound is an input.
The resulting bound includes τ=0 and uses only amplitude orders zero and two.
The application to derivatives of the transformed two-dimensional amplitude,
and differentiation under its parameter integral, remain separate tasks.
-/

namespace EllipticFirstMoment.YoungTransverse

open Complex MeasureTheory Set
open scoped Interval

noncomputable def oscillator (τ x : ℝ) : ℂ :=
  Complex.exp (((τ : ℂ) * Complex.I) * (x : ℂ))

theorem oscillator_hasDerivAt (τ x : ℝ) :
    HasDerivAt (oscillator τ) (oscillator τ x * ((τ : ℂ) * Complex.I)) x := by
  simpa only [oscillator, id_eq, Complex.ofReal_one, mul_one] using!
    (((hasDerivAt_id x).ofReal_comp).const_mul ((τ : ℂ) * Complex.I)).cexp

theorem oscillator_continuous (τ : ℝ) : Continuous (oscillator τ) :=
  continuous_iff_continuousAt.mpr (fun x => (oscillator_hasDerivAt τ x).continuousAt)

theorem oscillator_norm (τ x : ℝ) : ‖oscillator τ x‖ = 1 := by
  simp [oscillator, Complex.norm_exp]

/-- One exact integration by parts. The derivative and continuity
conditions are local to the closed interval; both endpoints vanish. -/
theorem integral_derivative {a b τ : ℝ} {f f₁ : ℝ → ℂ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ContinuousOn f₁ (uIcc a b)) (ha : f a = 0) (hb : f b = 0) :
    (∫ x in a..b, oscillator τ x * f₁ x) =
      -((τ : ℂ) * Complex.I) * (∫ x in a..b, oscillator τ x * f x) := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x (_ : x ∈ uIcc a b) => oscillator_hasDerivAt τ x) hf
    (((oscillator_continuous τ).mul continuous_const).intervalIntegrable a b)
    hf₁.intervalIntegrable
  calc
    _ = -(∫ x in a..b, (oscillator τ x * ((τ : ℂ) * Complex.I)) * f x) := by
      simpa only [ha, hb, mul_zero, sub_zero, zero_sub] using hparts
    _ = -((τ : ℂ) * Complex.I) * (∫ x in a..b, oscillator τ x * f x) := by
      have heq : (fun x => (oscillator τ x * ((τ : ℂ) * Complex.I)) * f x) =
          (fun x => ((τ : ℂ) * Complex.I) * (oscillator τ x * f x)) := by
        funext x
        ring
      rw [heq, intervalIntegral.integral_const_mul]
      ring

/-- Two exact integrations by parts without dividing by τ. -/
theorem integral_second_derivative {a b τ : ℝ} {f f₁ f₂ : ℝ → ℂ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ uIcc a b, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ContinuousOn f₂ (uIcc a b))
    (ha : f a = 0) (hb : f b = 0) (ha₁ : f₁ a = 0) (hb₁ : f₁ b = 0) :
    (∫ x in a..b, oscillator τ x * f₂ x) =
      -((τ : ℂ) ^ 2) * (∫ x in a..b, oscillator τ x * f x) := by
  have hcont₁ : ContinuousOn f₁ (uIcc a b) :=
    fun x hx => (hf₁ x hx).continuousAt.continuousWithinAt
  rw [integral_derivative hf₁ hf₂ ha₁ hb₁,
    integral_derivative hf hcont₁ ha hb]
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  calc
    _ = (τ : ℂ) ^ 2 * Complex.I ^ 2 *
        (∫ x in a..b, oscillator τ x * f x) := by ring
    _ = _ := by rw [hI]; ring

/-- The transverse identity uses 1+τ², so zero frequency is included. -/
theorem one_add_sq_integral {a b τ : ℝ} {f f₁ f₂ : ℝ → ℂ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ uIcc a b, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ContinuousOn f₂ (uIcc a b))
    (ha : f a = 0) (hb : f b = 0) (ha₁ : f₁ a = 0) (hb₁ : f₁ b = 0) :
    ((1 + τ ^ 2 : ℝ) : ℂ) * (∫ x in a..b, oscillator τ x * f x) =
      ∫ x in a..b, oscillator τ x * (f x - f₂ x) := by
  have hcont : ContinuousOn f (uIcc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have heq : (fun x => oscillator τ x * (f x - f₂ x)) =
      (fun x => oscillator τ x * f x - oscillator τ x * f₂ x) := by
    funext x
    ring
  have hsub := intervalIntegral.integral_sub
    (μ := volume) (f := fun x => oscillator τ x * f x)
    (g := fun x => oscillator τ x * f₂ x)
    ((oscillator_continuous τ).continuousOn.mul hcont).intervalIntegrable
    ((oscillator_continuous τ).continuousOn.mul hf₂).intervalIntegrable
  rw [heq, hsub, integral_second_derivative hf hf₁ hf₂ ha hb ha₁ hb₁]
  push_cast
  ring

/-- A quantitative bound in terms of the zeroth and second derivatives.
No sign or nonzero condition on τ is needed. -/
theorem norm_integral_le_one_add_sq {a b τ M₀ M₂ : ℝ} {f f₁ f₂ : ℝ → ℂ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ uIcc a b, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ContinuousOn f₂ (uIcc a b))
    (ha : f a = 0) (hb : f b = 0) (ha₁ : f₁ a = 0) (hb₁ : f₁ b = 0)
    (h₀ : ∀ x ∈ uIcc a b, ‖f x‖ ≤ M₀)
    (h₂ : ∀ x ∈ uIcc a b, ‖f₂ x‖ ≤ M₂) :
    ‖∫ x in a..b, oscillator τ x * f x‖ ≤
      (M₀ + M₂) * |b - a| / (1 + τ ^ 2) := by
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  have heq := congrArg norm (one_add_sq_integral hf hf₁ hf₂ ha hb ha₁ hb₁ (τ := τ))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at heq
  have hbound : ‖∫ x in a..b, oscillator τ x * (f x - f₂ x)‖ ≤
      (M₀ + M₂) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ uIcc a b := ⟨hx.1.le, hx.2⟩
    rw [norm_mul, oscillator_norm, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₀ x hx') (h₂ x hx'))
  apply (le_div_iff₀ hpos).mpr
  simpa only [mul_comm] using heq.le.trans hbound

/-- The exact identity yields the usual transverse quadratic decay. -/
theorem norm_integral_le_one_add_abs_sq {a b τ M₀ M₂ : ℝ} {f f₁ f₂ : ℝ → ℂ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ uIcc a b, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ContinuousOn f₂ (uIcc a b))
    (ha : f a = 0) (hb : f b = 0) (ha₁ : f₁ a = 0) (hb₁ : f₁ b = 0)
    (h₀ : ∀ x ∈ uIcc a b, ‖f x‖ ≤ M₀)
    (h₂ : ∀ x ∈ uIcc a b, ‖f₂ x‖ ≤ M₂) :
    ‖∫ x in a..b, oscillator τ x * f x‖ ≤
      2 * (M₀ + M₂) * |b - a| / (1 + |τ|) ^ 2 := by
  have hbase := norm_integral_le_one_add_sq hf hf₁ hf₂ ha hb ha₁ hb₁ h₀ h₂ (τ := τ)
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  have hmul := (le_div_iff₀ hpos).mp hbase
  have hcompare : (1 + |τ|) ^ 2 ≤ 2 * (1 + τ ^ 2) := by
    nlinarith [sq_abs τ, sq_nonneg (|τ| - 1)]
  have hnonneg := norm_nonneg (∫ x in a..b, oscillator τ x * f x)
  have hscaled := mul_le_mul_of_nonneg_left hcompare hnonneg
  apply (le_div_iff₀ (by positivity : 0 < (1 + |τ|) ^ 2)).mpr
  nlinarith

/-- The same estimate for a literal C² function and its actual second derivative. -/
theorem norm_integral_le_of_contDiff {a b τ M₀ M₂ : ℝ}
    (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (ha : f a = 0) (hb : f b = 0)
    (ha₁ : deriv f a = 0) (hb₁ : deriv f b = 0)
    (h₀ : ∀ x ∈ uIcc a b, ‖f x‖ ≤ M₀)
    (h₂ : ∀ x ∈ uIcc a b, ‖deriv (deriv f) x‖ ≤ M₂) :
    ‖∫ x in a..b, oscillator τ x * f x‖ ≤
      2 * (M₀ + M₂) * |b - a| / (1 + |τ|) ^ 2 := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf₁ : ContDiff ℝ 1 (deriv f) := hf.deriv'
  exact norm_integral_le_one_add_abs_sq
    (fun x _ => (hfd x).hasDerivAt)
    (fun x _ => (hf.differentiable_deriv_two x).hasDerivAt)
    hf₁.continuous_deriv_one.continuousOn ha hb ha₁ hb₁ h₀ h₂

#print axioms oscillator
#print axioms oscillator_hasDerivAt
#print axioms oscillator_continuous
#print axioms oscillator_norm
#print axioms integral_derivative
#print axioms integral_second_derivative
#print axioms one_add_sq_integral
#print axioms norm_integral_le_one_add_sq
#print axioms norm_integral_le_one_add_abs_sq
#print axioms norm_integral_le_of_contDiff

end EllipticFirstMoment.YoungTransverse
