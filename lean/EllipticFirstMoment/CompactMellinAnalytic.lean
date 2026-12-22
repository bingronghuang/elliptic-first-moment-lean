import EllipticFirstMoment.YoungCubicMellinForward
import EllipticFirstMoment.DirichletPolynomialAnalytic
import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option autoImplicit false

/-!
# Holomorphy of compact Mellin transforms and the nonprincipal integrand

Compact support away from zero gives every required power bound at both
ends of the Mellin integral. Mathlib's differentiability theorem then
shows that the first Mellin variable of the actual cubic kernel is entire.
Combining this with the existing analytic continuation of a nonprincipal
Dirichlet L-function proves holomorphy of the integrand to be shifted.
Horizontal-edge limits are a separate step and are not assumed here.

This new file awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set Filter Asymptotics
open scoped Topology

theorem compactSupport_isBigO_rpow_atTop {f : ℝ → ℂ} {a b : ℝ}
    (hsupport : Function.support f ⊆ Icc a b) (c : ℝ) :
    f =O[atTop] (fun x : ℝ => x ^ (-c)) := by
  apply IsBigO.of_bound 0
  filter_upwards [eventually_gt_atTop b] with x hx
  have hzero : f x = 0 := by
    by_contra hne
    exact (not_le_of_gt hx) (hsupport hne).2
  simp only [hzero, norm_zero, zero_mul, le_refl]

theorem positiveCompactSupport_isBigO_rpow_zero {f : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hsupport : Function.support f ⊆ Icc a b) (c : ℝ) :
    f =O[𝓝[>] 0] (fun x : ℝ => x ^ (-c)) := by
  apply IsBigO.of_bound 0
  have hevent : ∀ᶠ x : ℝ in 𝓝[>] 0, x < a :=
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
  filter_upwards [hevent] with x hx
  have hzero : f x = 0 := by
    by_contra hne
    exact (not_le_of_gt hx) (hsupport hne).1
  simp only [hzero, norm_zero, zero_mul, le_refl]

theorem mellin_differentiable_of_positive_compact_support
    {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hf : Continuous f)
    (hsupport : Function.support f ⊆ Icc a b) : Differentiable ℂ (mellin f) := by
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow
    (hf.locallyIntegrable.locallyIntegrableOn (Ioi 0))
    (compactSupport_isBigO_rpow_atTop hsupport (s.re + 1)) (by linarith)
    (positiveCompactSupport_isBigO_rpow_zero ha hsupport (s.re - 1)) (by linarith)

theorem youngCubicMellinKernel_differentiable_first
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0) (s₂ : ℂ) :
    Differentiable ℂ (fun s₁ => youngCubicMellinKernel F U V q s₁ s₂) := by
  have heq : (fun s₁ => youngCubicMellinKernel F U V q s₁ s₂) =
      mellin (fun u : ℝ =>
        mellin (fun v : ℝ => youngCubicAmplitude F U V q (u, v)) s₂) := by
    funext s₁
    exact youngCubicMellinKernel_eq_iterated F U V q s₁ s₂
  rw [heq]
  exact mellin_differentiable_of_positive_compact_support (div_pos hU hL)
    (youngCubicAmplitude_inner_mellin_continuous hL hU hV hF hsupport q hq s₂)
    (youngCubicAmplitude_inner_mellin_support hU hV hsupport q s₂)

theorem youngCubicDirichlet_nonprincipal_differentiable_first
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (hρ : ρ ≠ 1)
    (χ : DirichletCharacter ℂ Q) (a : ℕ → ℂ) (ns : Finset ℕ) (s₂ : ℂ) :
    Differentiable ℂ (fun s₁ =>
      ρ.LFunction s₁ * (dirichletPolynomial χ a ns s₂ *
        youngCubicMellinKernel F U V q s₁ s₂)) :=
  (DirichletCharacter.differentiable_LFunction hρ).mul
    ((youngCubicMellinKernel_differentiable_first hL hU hV hF hsupport q hq s₂).const_mul
      (dirichletPolynomial χ a ns s₂))

#print axioms compactSupport_isBigO_rpow_atTop
#print axioms positiveCompactSupport_isBigO_rpow_zero
#print axioms mellin_differentiable_of_positive_compact_support
#print axioms youngCubicMellinKernel_differentiable_first
#print axioms youngCubicDirichlet_nonprincipal_differentiable_first

end EllipticFirstMoment
