import EllipticFirstMoment.YoungCubicMellinStrip
import EllipticFirstMoment.RawMellinVerticalBound

set_option autoImplicit false

/-!
# Convergence of the actual Mellin kernel on every fixed pair of lines

The original smooth positive-box amplitude supplies a finite bound for
the derivative order selected by the pure Young input. Taking eta=1 in
the proved wider-strip reduction gives a genuine integrable majorant.
The product integral and every vertical section are treated separately;
an almost-everywhere section statement is not substituted for all sections.

No arithmetic mean-square input is used in these convergence theorems.
This draft awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped ContDiff

theorem supportedInPositiveBox_hasCompactSupport {F : ℝ × ℝ → ℂ} {L : ℝ}
    (hF : SupportedInPositiveBox L F) : HasCompactSupport F := by
  refine HasCompactSupport.intro
    (K := (Icc L⁻¹ L) ×ˢ (Icc L⁻¹ L)) (isCompact_Icc.prod isCompact_Icc) ?_
  intro z hz
  by_contra hne
  exact hz (hF hne)

theorem transverseWeight_le_one (t : ℝ) : RawMellin.transverseWeight t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (abs_nonneg t)) (by norm_num)

/-- An actual integrable majorant, obtained from compact support and
smoothness without assuming a derivative bound as an extra hypothesis. -/
theorem youngCubicMellinKernel_exists_majorant
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0) (σ₁ σ₂ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ × ℝ,
      ‖youngCubicMellinKernel F U V q
        ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
        ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I)‖ ≤
      B * RawMellin.transverseWeight t.1 * RawMellin.transverseWeight (t.1 / 3 + t.2) := by
  obtain ⟨N, C, hC, hbound⟩ := youngCubicMellinKernel_fixed_strip_bound
    hYoung (η := 1) (by norm_num) (by norm_num) hL σ₁ σ₁ σ₂ σ₂
  obtain ⟨M, hM, hderiv⟩ :=
    (supportedInPositiveBox_hasCompactSupport hsupport).exists_bound_iteratedFDeriv hF N
  let B : ℝ := C * (M + 1) * U ^ σ₁ * V ^ σ₂ *
    (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + (1 : ℝ))
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro t
  have h := hbound F hF hsupport (M + 1) (by positivity)
    (fun n hn z => (hderiv n hn z).trans (by linarith)) U V hU hV q hq
    σ₁ ⟨le_rfl, le_rfl⟩ σ₂ ⟨le_rfl, le_rfl⟩ t.1 t.2
  dsimp [B, RawMellin.transverseWeight]
  convert h using 1 <;> norm_num

theorem youngCubicMellinKernel_integrable
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0) (σ₁ σ₂ : ℝ) :
    Integrable (fun t : ℝ × ℝ => youngCubicMellinKernel F U V q
      ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
      ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I)) (volume.prod volume) := by
  obtain ⟨B, hB, hb⟩ := youngCubicMellinKernel_exists_majorant
    hYoung hL F hF hsupport hU hV q hq σ₁ σ₂
  have hprod := (RawMellin.transverse_product_integrable_integral
    RawMellin.continuous_transverseWeight RawMellin.transverseWeight_nonneg
    RawMellin.transverseWeight_integrable_and_bound.1).1
  apply (hprod.const_mul B).mono'
    (youngCubicMellinKernel_stronglyMeasurable F hF.continuous U V q σ₁ σ₂).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by simpa only [mul_assoc] using hb t)

theorem youngCubicMellinKernel_left_integrable
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (σ₁ σ₂ t₂ : ℝ) :
    Integrable (fun t₁ : ℝ => youngCubicMellinKernel F U V q
      ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)
      ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I)) := by
  obtain ⟨B, hB, hb⟩ := youngCubicMellinKernel_exists_majorant
    hYoung hL F hF hsupport hU hV q hq σ₁ σ₂
  have hm := (youngCubicMellinKernel_stronglyMeasurable F hF.continuous U V q σ₁ σ₂).comp_measurable
    (g := fun t₁ : ℝ => (t₁, t₂))
    (continuous_id.prodMk continuous_const).measurable
  apply (RawMellin.transverseWeight_integrable_and_bound.1.const_mul B).mono'
    hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t₁
  exact (hb (t₁, t₂)).trans (mul_le_of_le_one_right
    (mul_nonneg hB.le (RawMellin.transverseWeight_nonneg t₁))
      (transverseWeight_le_one (t₁ / 3 + t₂)))

theorem youngCubicMellinKernel_right_integrable
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (σ₁ σ₂ t₁ : ℝ) :
    Integrable (fun t₂ : ℝ => youngCubicMellinKernel F U V q
      ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)
      ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I)) := by
  obtain ⟨B, hB, hb⟩ := youngCubicMellinKernel_exists_majorant
    hYoung hL F hF hsupport hU hV q hq σ₁ σ₂
  have hm := (youngCubicMellinKernel_stronglyMeasurable F hF.continuous U V q σ₁ σ₂).comp_measurable
    (g := fun t₂ : ℝ => (t₁, t₂))
    (continuous_const.prodMk continuous_id).measurable
  apply ((RawMellin.transverseWeight_shift_integrable (t₁ / 3)).const_mul
    (B * RawMellin.transverseWeight t₁)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t₂ => hb (t₁, t₂))

#print axioms supportedInPositiveBox_hasCompactSupport
#print axioms transverseWeight_le_one
#print axioms youngCubicMellinKernel_exists_majorant
#print axioms youngCubicMellinKernel_integrable
#print axioms youngCubicMellinKernel_left_integrable
#print axioms youngCubicMellinKernel_right_integrable

end EllipticFirstMoment
