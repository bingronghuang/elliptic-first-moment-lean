import EllipticFirstMoment.YoungCubicMellinForward
import EllipticFirstMoment.YoungCubicMellinIntegrability
import Mathlib.Analysis.MellinInversion

set_option autoImplicit false

/-!
# Inversion of the actual cubic Mellin kernel

First invert in u. The resulting formula and joint absolute integrability
show that the inner v-transform is vertically integrable at every positive
u. The second application of Mellin inversion then recovers the original
amplitude. Finally, Fubini gives the genuine double integral with the
normalization (1/(2*pi))^2.

The only unproved input in these conclusions is the explicitly stated
pure Young kernel estimate, used through the vertical integrability
theorems. No character sum, Dirichlet series, contour shift or raw moment
bound is assumed. This new file awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped ContDiff

theorem mellinInverseWeight_continuous {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    Continuous (fun t : ℝ => (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) := by
  exact (continuous_const_cpow' (Complex.ofReal_ne_zero.mpr hx.ne')).comp
    (by fun_prop)

theorem mellinInverseWeight_norm {x : ℝ} (hx : 0 < x) (σ t : ℝ) :
    ‖(x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ = x ^ (-σ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem youngCubicMellinKernel_left_weight_integrable
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (σ₁ σ₂ : ℝ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun t : ℝ × ℝ =>
      (u : ℂ) ^ (-((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)) *
        youngCubicMellinKernel F U V q
          ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
          ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I)) (volume.prod volume) := by
  have hm : Continuous (fun t : ℝ × ℝ =>
      (u : ℂ) ^ (-((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I))) :=
    (mellinInverseWeight_continuous hu σ₁).comp continuous_fst
  exact (youngCubicMellinKernel_integrable hYoung hL F hF hsupport hU hV q hq σ₁ σ₂).bdd_mul
    (c := u ^ (-σ₁)) hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => by
      simp only [mellinInverseWeight_norm hu, le_refl]))

theorem youngCubicMellinKernel_inverse_first
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (σ₁ : ℝ) (s₂ : ℂ) {u : ℝ} (hu : 0 < u) :
    mellinInv σ₁ (fun s₁ => youngCubicMellinKernel F U V q s₁ s₂) u =
      mellin (fun v : ℝ => youngCubicAmplitude F U V q (u, v)) s₂ := by
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  have hcon := youngCubicAmplitude_iterated_convergent hLpos hU hV hF.continuous
    hsupport q hq (σ₁ : ℂ) s₂
  have hvert : Complex.VerticalIntegrable
      (mellin (fun x : ℝ =>
        mellin (fun v : ℝ => youngCubicAmplitude F U V q (x, v)) s₂)) σ₁ := by
    simpa only [Complex.VerticalIntegrable, Complex.re_add_im,
      youngCubicMellinKernel_eq_iterated] using
        youngCubicMellinKernel_left_integrable hYoung hL F hF hsupport hU hV q hq
          σ₁ s₂.re s₂.im
  have hfun : (fun s₁ => youngCubicMellinKernel F U V q s₁ s₂) =
      mellin (fun x : ℝ =>
        mellin (fun v : ℝ => youngCubicAmplitude F U V q (x, v)) s₂) := by
    funext s₁
    exact youngCubicMellinKernel_eq_iterated F U V q s₁ s₂
  rw [hfun]
  exact mellinInv_mellin_eq σ₁ _ hu hcon hvert
    (youngCubicAmplitude_inner_mellin_continuous hLpos hU hV hF.continuous
      hsupport q hq s₂).continuousAt

/-- This holds for every positive u, not merely almost every u. -/
theorem youngCubicAmplitude_inner_verticalIntegrable
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (σ₁ σ₂ : ℝ) {u : ℝ} (hu : 0 < u) :
    Complex.VerticalIntegrable
      (mellin (fun v : ℝ => youngCubicAmplitude F U V q (u, v))) σ₂ := by
  have hint := (youngCubicMellinKernel_left_weight_integrable
    hYoung hL F hF hsupport hU hV q hq σ₁ σ₂ hu).integral_prod_right
  have heq (t₂ : ℝ) :
      mellin (fun v : ℝ => youngCubicAmplitude F U V q (u, v))
        ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t₁ : ℝ,
        (u : ℂ) ^ (-((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)) *
          youngCubicMellinKernel F U V q
            ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I) := by
    symm
    simpa only [mellinInv, smul_eq_mul] using
      youngCubicMellinKernel_inverse_first hYoung hL F hF hsupport hU hV q hq
        σ₁ ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I) hu
  unfold Complex.VerticalIntegrable
  simp_rw [heq]
  exact hint.smul (1 / (2 * Real.pi) : ℝ)

theorem youngCubicMellinKernel_iterated_inverse
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (σ₁ σ₂ : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    mellinInv σ₂ (fun s₂ =>
      mellinInv σ₁ (fun s₁ => youngCubicMellinKernel F U V q s₁ s₂) u) v =
        youngCubicAmplitude F U V q (u, v) := by
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  have heq : (fun s₂ =>
      mellinInv σ₁ (fun s₁ => youngCubicMellinKernel F U V q s₁ s₂) u) =
      mellin (fun y : ℝ => youngCubicAmplitude F U V q (u, y)) := by
    funext s₂
    exact youngCubicMellinKernel_inverse_first hYoung hL F hF hsupport hU hV q hq
      σ₁ s₂ hu
  rw [heq]
  exact mellinInv_mellin_eq σ₂ _ hv
    (youngCubicAmplitude_inner_convergent hLpos hU hV hF.continuous
      hsupport q hq u (σ₂ : ℂ))
    (youngCubicAmplitude_inner_verticalIntegrable hYoung hL F hF hsupport
      hU hV q hq σ₁ σ₂ hu)
    ((youngCubicAmplitude_continuous hLpos hU hV hF.continuous hsupport q hq).comp
      (continuous_const.prodMk continuous_id)).continuousAt

theorem youngCubicMellinKernel_double_weight_integrable
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (σ₁ σ₂ : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Integrable (fun t : ℝ × ℝ =>
      ((u : ℂ) ^ (-((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)) *
        (v : ℂ) ^ (-((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I))) *
          youngCubicMellinKernel F U V q
            ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I)) (volume.prod volume) := by
  have hm := ((mellinInverseWeight_continuous hu σ₁).comp continuous_fst).mul
    ((mellinInverseWeight_continuous hv σ₂).comp continuous_snd)
  exact (youngCubicMellinKernel_integrable hYoung hL F hF hsupport hU hV q hq σ₁ σ₂).bdd_mul
    (c := u ^ (-σ₁) * v ^ (-σ₂)) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => by
      simp only [norm_mul, mellinInverseWeight_norm hu, mellinInverseWeight_norm hv,
        le_refl]))

/-- The genuine two-dimensional inversion integral, including its
normalizing constant and a prior proof of joint absolute integrability. -/
theorem youngCubicMellinKernel_double_inverse
    (hYoung : YoungCubicMellinKernelInput) {L : ℝ} (hL : 1 < L)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (hq : q ≠ 0)
    (σ₁ σ₂ : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ((1 / (2 * Real.pi)) ^ 2 : ℝ) •
      (∫ t : ℝ × ℝ,
        ((u : ℂ) ^ (-((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)) *
          (v : ℂ) ^ (-((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I))) *
            youngCubicMellinKernel F U V q
              ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
              ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I) ∂(volume.prod volume)) =
      youngCubicAmplitude F U V q (u, v) := by
  have hint := youngCubicMellinKernel_double_weight_integrable
    hYoung hL F hF hsupport hU hV q hq σ₁ σ₂ hu hv
  calc
    _ = mellinInv σ₂ (fun s₂ =>
        mellinInv σ₁ (fun s₁ => youngCubicMellinKernel F U V q s₁ s₂) u) v := by
      rw [integral_prod_symm _ hint]
      simp only [mellinInv, smul_eq_mul, RCLike.real_smul_eq_coe_mul, Complex.ofReal_pow]
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t₂
      apply integral_congr_ae
      filter_upwards with t₁
      push_cast
      ring
    _ = _ := youngCubicMellinKernel_iterated_inverse hYoung hL F hF hsupport
      hU hV q hq σ₁ σ₂ hu hv

#print axioms mellinInverseWeight_continuous
#print axioms mellinInverseWeight_norm
#print axioms youngCubicMellinKernel_left_weight_integrable
#print axioms youngCubicMellinKernel_inverse_first
#print axioms youngCubicAmplitude_inner_verticalIntegrable
#print axioms youngCubicMellinKernel_iterated_inverse
#print axioms youngCubicMellinKernel_double_weight_integrable
#print axioms youngCubicMellinKernel_double_inverse

end EllipticFirstMoment
