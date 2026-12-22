import EllipticFirstMoment.CompactMellinForward
import EllipticFirstMoment.YoungCubicAmplitude

set_option autoImplicit false

/-!
# Forward convergence for the cubic amplitude

This file applies the compact-support Mellin lemmas to the actual phase
e(u^3/(v*q))*F(u/U,v/V). The positive support box removes the singularity
on v=0. Both forward transforms converge at every complex argument, and
the inner transform is continuous in u with support in [U/L,U*L].
No vertical-decay or arithmetic input is required.

This new file awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set

theorem youngCubicAmplitude_continuous {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0) :
    Continuous (youngCubicAmplitude F U V q) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hscaled : Continuous (fun z : ℝ × ℝ => F (z.1 / U, z.2 / V)) :=
    hF.comp ((continuous_fst.div_const U).prodMk (continuous_snd.div_const V))
  unfold youngCubicAmplitude
  apply continuous_mul_of_closed_support (isClosed_Icc.prod isClosed_Icc) ?_
    hscaled (scaledPositiveBox_support hU hV hsupport)
  intro z hz
  have hv : z.2 ≠ 0 := (lt_of_lt_of_le (div_pos hV hL) hz.2.1).ne'
  have hden : z.2 * (q : ℝ) ≠ 0 := mul_ne_zero hv hqR
  fun_prop (disch := assumption)

theorem youngCubicAmplitude_inner_convergent
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0)
    (u : ℝ) (s₂ : ℂ) :
    MellinConvergent (fun v : ℝ => youngCubicAmplitude F U V q (u, v)) s₂ :=
  inner_mellin_convergent (div_pos hV hL)
    (youngCubicAmplitude_continuous hL hU hV hF hsupport q hq)
    (youngCubicAmplitude_support hU hV hsupport q) u s₂

theorem youngCubicAmplitude_inner_mellin_continuous
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0) (s₂ : ℂ) :
    Continuous (fun u : ℝ =>
      mellin (fun v : ℝ => youngCubicAmplitude F U V q (u, v)) s₂) :=
  inner_mellin_continuous (div_pos hV hL)
    (youngCubicAmplitude_continuous hL hU hV hF hsupport q hq)
    (youngCubicAmplitude_support hU hV hsupport q) s₂

theorem youngCubicAmplitude_inner_mellin_support
    {F : ℝ × ℝ → ℂ} {L U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (s₂ : ℂ) :
    Function.support (fun u : ℝ =>
      mellin (fun v : ℝ => youngCubicAmplitude F U V q (u, v)) s₂) ⊆
      Icc (U / L) (U * L) :=
  inner_mellin_support (youngCubicAmplitude_support hU hV hsupport q) s₂

theorem youngCubicAmplitude_iterated_convergent
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0) (s₁ s₂ : ℂ) :
    MellinConvergent (fun u : ℝ =>
      mellin (fun v : ℝ => youngCubicAmplitude F U V q (u, v)) s₂) s₁ :=
  iterated_mellin_convergent (div_pos hU hL) (div_pos hV hL)
    (youngCubicAmplitude_continuous hL hU hV hF hsupport q hq)
    (youngCubicAmplitude_support hU hV hsupport q) s₁ s₂

theorem youngCubicMellinKernel_eq_iterated (F : ℝ × ℝ → ℂ)
    (U V : ℝ) (q : ℚ) (s₁ s₂ : ℂ) :
    youngCubicMellinKernel F U V q s₁ s₂ =
      mellin (fun u : ℝ =>
        mellin (fun v : ℝ => youngCubicAmplitude F U V q (u, v)) s₂) s₁ := by
  simpa only [youngCubicAmplitude] using youngCubicMellinKernel_eq_mellin F U V q s₁ s₂

#print axioms youngCubicAmplitude_continuous
#print axioms youngCubicAmplitude_inner_convergent
#print axioms youngCubicAmplitude_inner_mellin_continuous
#print axioms youngCubicAmplitude_inner_mellin_support
#print axioms youngCubicAmplitude_iterated_convergent
#print axioms youngCubicMellinKernel_eq_iterated

end EllipticFirstMoment
