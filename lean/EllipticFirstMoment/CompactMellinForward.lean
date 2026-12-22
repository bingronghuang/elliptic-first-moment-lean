import EllipticFirstMoment.YoungCubicMellinKernel
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

/-!
# Forward Mellin transforms of actual compact amplitudes

The estimates on vertical lines are not used here. A continuous function
supported in a compact interval away from zero has a convergent Mellin
transform at every complex argument. For a continuous two-variable
amplitude supported in a positive rectangle, its inner Mellin transform
is continuous in the remaining variable and has the expected compact
support. These statements supply the forward convergence and continuity
hypotheses required by Mellin inversion.

This new file awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped Topology

/-- A multiplier need only be continuous near the closed support of the
continuous factor. Outside that set the product vanishes locally. -/
theorem continuous_mul_of_closed_support
    {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {K : Set X}
    (hK : IsClosed K) (hf : ∀ x ∈ K, ContinuousAt f x)
    (hg : Continuous g) (hsupport : Function.support g ⊆ K) :
    Continuous (fun x => f x * g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ K
  · exact (hf x hx).mul hg.continuousAt
  · apply (show ContinuousAt (fun _ : X => (0 : ℂ)) x from
      continuousAt_const).congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    have hzero : g y = 0 := by
      by_contra hne
      exact hy (hsupport hne)
    simp only [hzero, mul_zero]

theorem positiveMellinFactor_continuousAt {x : ℝ} (hx : x ≠ 0) (s : ℂ) :
    ContinuousAt (fun y : ℝ => positiveMellinFactor y s) x := by
  unfold positiveMellinFactor
  fun_prop (disch := assumption)

theorem positiveMellinFactor_mul_continuous {f : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hf : Continuous f)
    (hsupport : Function.support f ⊆ Icc a b) (s : ℂ) :
    Continuous (fun x => positiveMellinFactor x s * f x) := by
  apply continuous_mul_of_closed_support isClosed_Icc ?_ hf hsupport
  intro x hx
  exact positiveMellinFactor_continuousAt (lt_of_lt_of_le ha hx.1).ne' s

theorem mellinConvergent_of_positive_compact_support
    {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hf : Continuous f)
    (hsupport : Function.support f ⊆ Icc a b) (s : ℂ) :
    MellinConvergent f s := by
  have hcompact : HasCompactSupport (fun x => positiveMellinFactor x s * f x) := by
    refine HasCompactSupport.intro (K := Icc a b) isCompact_Icc ?_
    intro x hx
    have hzero : f x = 0 := by
      by_contra hne
      exact hx (hsupport hne)
    simp only [hzero, mul_zero]
  have hint : Integrable (fun x : ℝ => positiveMellinFactor x s * f x) volume :=
    (positiveMellinFactor_mul_continuous ha hf hsupport s).integrable_of_hasCompactSupport
      hcompact
  change IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • f x) (Ioi 0)
  refine (integrableOn_congr_fun (f := fun x => positiveMellinFactor x s * f x)
    (g := fun x : ℝ => (x : ℂ) ^ (s - 1) • f x) ?_ measurableSet_Ioi).mp
      hint.integrableOn
  intro x hx
  change positiveMellinFactor x s * f x = (x : ℂ) ^ (s - 1) • f x
  rw [positiveMellinFactor_eq_cpow hx, smul_eq_mul]

theorem mellin_eq_integral_positiveFactor (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ x : ℝ in Ioi 0, positiveMellinFactor x s * f x := by
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change (x : ℂ) ^ (s - 1) • f x = positiveMellinFactor x s * f x
  rw [positiveMellinFactor_eq_cpow hx, smul_eq_mul]

theorem inner_mellin_support {F : ℝ × ℝ → ℂ} {a b c d : ℝ}
    (hsupport : Function.support F ⊆ (Icc a b) ×ˢ (Icc c d)) (s : ℂ) :
    Function.support (fun u : ℝ => mellin (fun v : ℝ => F (u, v)) s) ⊆ Icc a b := by
  intro u hu
  by_contra hu'
  have hzero (v : ℝ) : F (u, v) = 0 := by
    by_contra hne
    exact hu' (hsupport hne).1
  apply hu
  simp only [mellin, hzero, smul_zero, integral_zero]

theorem inner_mellin_continuous {F : ℝ × ℝ → ℂ} {a b c d : ℝ}
    (hc : 0 < c) (hF : Continuous F)
    (hsupport : Function.support F ⊆ (Icc a b) ×ˢ (Icc c d)) (s : ℂ) :
    Continuous (fun u : ℝ => mellin (fun v : ℝ => F (u, v)) s) := by
  have hweighted : Continuous (fun z : ℝ × ℝ => positiveMellinFactor z.2 s * F z) := by
    apply continuous_mul_of_closed_support (isClosed_Icc.prod isClosed_Icc) ?_
      hF hsupport
    intro z hz
    exact (positiveMellinFactor_continuousAt (lt_of_lt_of_le hc hz.2.1).ne' s).comp
      continuous_snd.continuousAt
  have hparam := continuousOn_integral_of_compact_support
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun u v : ℝ => positiveMellinFactor v s * F (u, v))
    (s := (univ : Set ℝ)) (k := Icc c d) isCompact_Icc
    hweighted.continuousOn (by
      intro u v _ hv
      have hzero : F (u, v) = 0 := by
        by_contra hne
        exact hv (hsupport hne).2
      simp only [hzero, mul_zero])
  have heq : (fun u : ℝ => mellin (fun v : ℝ => F (u, v)) s) =
      (fun u : ℝ => ∫ v : ℝ in Ioi 0, positiveMellinFactor v s * F (u, v)) := by
    funext u
    exact mellin_eq_integral_positiveFactor _ _
  rw [heq]
  exact continuousOn_univ.mp hparam

theorem inner_mellin_convergent {F : ℝ × ℝ → ℂ} {a b c d : ℝ}
    (hc : 0 < c) (hF : Continuous F)
    (hsupport : Function.support F ⊆ (Icc a b) ×ˢ (Icc c d)) (u : ℝ) (s : ℂ) :
    MellinConvergent (fun v : ℝ => F (u, v)) s := by
  apply mellinConvergent_of_positive_compact_support hc
    (hF.comp (continuous_const.prodMk continuous_id))
  intro v hv
  exact (hsupport hv).2

theorem iterated_mellin_convergent {F : ℝ × ℝ → ℂ} {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hF : Continuous F)
    (hsupport : Function.support F ⊆ (Icc a b) ×ˢ (Icc c d)) (s₁ s₂ : ℂ) :
    MellinConvergent (fun u : ℝ => mellin (fun v : ℝ => F (u, v)) s₂) s₁ :=
  mellinConvergent_of_positive_compact_support ha
    (inner_mellin_continuous hc hF hsupport s₂) (inner_mellin_support hsupport s₂) s₁

#print axioms continuous_mul_of_closed_support
#print axioms positiveMellinFactor_continuousAt
#print axioms positiveMellinFactor_mul_continuous
#print axioms mellinConvergent_of_positive_compact_support
#print axioms mellin_eq_integral_positiveFactor
#print axioms inner_mellin_support
#print axioms inner_mellin_continuous
#print axioms inner_mellin_convergent
#print axioms iterated_mellin_convergent

end EllipticFirstMoment
