import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

set_option autoImplicit false

/-!
# The cubic Mellin kernel and the compact estimate to be proved

Source: M. P. Young, Low-lying zeros of families of elliptic curves,
J. Amer. Math. Soc. 19 (2006), Appendix A; the checked text is
arXiv:math/0406330v3 (2005-04-06), Appendix A, printed pp. 50--53,
with the final estimate on printed p. 53 (not the journal page number);
compare Baier--Zhao, Adv. Math. 219 (2008), Lemma 2 and its correction
of |s₂| to |s₁| in Young's first displayed bound. We retain the factor
(1 + U^3/(V*|q|))^(1/2+eta) from the end of Young's proof.

YoungCubicMellinKernelInput is an explicit proposition, not an axiom.
Its independent four-derivative proof is developed in YoungCubicCompactBound;
only a successful build of that complete chain discharges the premise.
It concerns only a genuine
ordinary two-dimensional integral, with q a nonzero rational number.
It contains no characters, Dirichlet polynomials, L-functions or moments.
Only the central lines are included. Uniform wider-strip bounds must be
obtained separately by the proved weight-shift identity and uniform
derivative control of the resulting weights.

The finite derivative order and constant are chosen before the amplitude,
scales, rational phase parameter, derivative bound and frequencies. The
fixed positive support box is used in the independent proof. Young's
condition (22) gives a family of bounds for all mixed derivatives, and
the cited text does not state this finite-order, central-line interface
verbatim. The required conversion is not treated as a cited theorem.

This module defines the interface and proves the elementary kernel identities.
Compilation of these identities alone does not prove the compact estimate.
-/

namespace EllipticFirstMoment

open MeasureTheory Set
open scoped ContDiff

/-- Written with real logarithms so that parameter measurability is global.
On the positive integration domain this is exactly x^(s-1). -/
noncomputable def positiveMellinFactor (x : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((Real.log x : ℂ) * (s - 1))

theorem positiveMellinFactor_eq_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    positiveMellinFactor x s = (x : ℂ) ^ (s - 1) := by
  unfold positiveMellinFactor
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.ofReal_log hx.le]

/-- The normalized amplitude F is evaluated at (u/U,v/V); no factors
1/(2*pi) belong to the forward Mellin integral. -/
noncomputable def youngCubicMellinKernel (F : ℝ × ℝ → ℂ)
    (U V : ℝ) (q : ℚ) (s₁ s₂ : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0,
    Complex.exp (Complex.ofReal (2 * Real.pi * (u ^ 3 / (v * (q : ℝ)))) * Complex.I) *
      F (u / U, v / V) * positiveMellinFactor u s₁ * positiveMellinFactor v s₂

theorem youngCubicMellinKernel_eq_mellin (F : ℝ × ℝ → ℂ)
    (U V : ℝ) (q : ℚ) (s₁ s₂ : ℂ) :
    youngCubicMellinKernel F U V q s₁ s₂ =
      mellin (fun u : ℝ => mellin (fun v : ℝ =>
        Complex.exp (Complex.ofReal (2 * Real.pi * (u ^ 3 / (v * (q : ℝ)))) * Complex.I) *
          F (u / U, v / V)) s₂) s₁ := by
  simp only [youngCubicMellinKernel, mellin, smul_eq_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [positiveMellinFactor_eq_cpow hu, positiveMellinFactor_eq_cpow hv]
  ring

/-- A positive compact box in the normalized coordinates. -/
def SupportedInPositiveBox (L : ℝ) (F : ℝ × ℝ → ℂ) : Prop :=
  Function.support F ⊆ (Icc L⁻¹ L) ×ˢ (Icc L⁻¹ L)

/-- The compact-kernel proposition needed by the Mellin application.
The separate independent proof must discharge it; defining this proposition
does not establish it or any arithmetic character-sum estimate.
The scalar M bounds every operator-norm derivative through order N of the
normalized amplitude, including its zeroth derivative. -/
def YoungCubicMellinKernelInput : Prop :=
  ∀ η L : ℝ, 0 < η → η ≤ 1 → 1 < L →
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F → SupportedInPositiveBox L F →
      ∀ M : ℝ, 0 ≤ M →
        (∀ n : ℕ, n ≤ N → ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ n F z‖ ≤ M) →
      ∀ U V : ℝ, 0 < U → 0 < V → ∀ q : ℚ, q ≠ 0 → ∀ t₁ t₂ : ℝ,
        ‖youngCubicMellinKernel F U V q
          ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
          ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
          C * M * Real.sqrt U * Real.sqrt V *
            (1 + U ^ 3 / (V * |(q : ℝ)|)) ^ (1 / 2 + η) *
              (1 + |t₁|) ^ (-1 - η) * (1 + |t₁ / 3 + t₂|) ^ (-2 : ℝ)

/-- Measurability of the actual integral as a function of both vertical
frequencies is proved independently of the compact decay proposition. -/
theorem youngCubicMellinKernel_stronglyMeasurable (F : ℝ × ℝ → ℂ)
    (hF : Continuous F) (U V : ℝ) (q : ℚ) (σ₁ σ₂ : ℝ) :
    StronglyMeasurable (fun t : ℝ × ℝ => youngCubicMellinKernel F U V q
      ((σ₁ : ℂ) + (t.1 : ℂ) * Complex.I)
      ((σ₂ : ℂ) + (t.2 : ℂ) * Complex.I)) := by
  have hFm : Measurable F := hF.measurable
  let f : ((ℝ × ℝ) × ℝ) × ℝ → ℂ := fun z =>
    Complex.exp (Complex.ofReal (2 * Real.pi * (z.1.2 ^ 3 / (z.2 * (q : ℝ)))) * Complex.I) *
      F (z.1.2 / U, z.2 / V) *
        positiveMellinFactor z.1.2 ((σ₁ : ℂ) + (z.1.1.1 : ℂ) * Complex.I) *
        positiveMellinFactor z.2 ((σ₂ : ℂ) + (z.1.1.2 : ℂ) * Complex.I)
  have hf : Measurable f := by
    dsimp [f, positiveMellinFactor]
    fun_prop
  have hinner : StronglyMeasurable (fun z : (ℝ × ℝ) × ℝ =>
      ∫ v : ℝ in Ioi 0, f (z, v)) :=
    StronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioi 0)) (f := f) hf.stronglyMeasurable
  change StronglyMeasurable (fun t : ℝ × ℝ =>
    ∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, f ((t, u), v))
  exact StronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun z : (ℝ × ℝ) × ℝ => ∫ v : ℝ in Ioi 0, f (z, v)) hinner

/-- The actual amplitude change used to move real parts of the Mellin
variables. For real a,b and positive coordinates the exponential is the
real weight x^a*y^b. No regularity or uniformity of this new amplitude is
assumed by the following exact identity. -/
noncomputable def mellinReweightedAmplitude (F : ℝ × ℝ → ℂ) (a b : ℂ)
    (z : ℝ × ℝ) : ℂ :=
  Complex.exp ((Real.log z.1 : ℂ) * a + (Real.log z.2 : ℂ) * b) * F z

theorem positiveMellinFactor_shift {U u : ℝ} (hU : 0 < U) (hu : 0 < u)
    (s a : ℂ) :
    positiveMellinFactor u (s + a) =
      Complex.exp ((Real.log U : ℂ) * a) *
        Complex.exp ((Real.log (u / U) : ℂ) * a) * positiveMellinFactor u s := by
  simp only [positiveMellinFactor, ← Complex.exp_add, Real.log_div hu.ne' hU.ne',
    Complex.ofReal_sub]
  congr 1
  ring

/-- Absorbing the real-part displacement in the normalized amplitude
leaves q and the phase ratio U^3/(V*|q|) unchanged. This is an identity of
the actual integrals, not an assumption about contour shifting. -/
theorem youngCubicMellinKernel_shift (F : ℝ × ℝ → ℂ)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ) (s₁ s₂ a b : ℂ) :
    youngCubicMellinKernel F U V q (s₁ + a) (s₂ + b) =
      (Complex.exp ((Real.log U : ℂ) * a) * Complex.exp ((Real.log V : ℂ) * b)) *
        youngCubicMellinKernel (mellinReweightedAmplitude F a b) U V q s₁ s₂ := by
  unfold youngCubicMellinKernel
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [positiveMellinFactor_shift hU hu, positiveMellinFactor_shift hV hv]
  simp only [mellinReweightedAmplitude, Complex.exp_add]
  ring

theorem mellinReweightedAmplitude_support_subset (F : ℝ × ℝ → ℂ) (a b : ℂ) :
    Function.support (mellinReweightedAmplitude F a b) ⊆ Function.support F := by
  intro z hz
  change F z ≠ 0
  intro hzero
  apply hz
  simp [mellinReweightedAmplitude, hzero]

theorem mellinReweightedAmplitude_supported {F : ℝ × ℝ → ℂ} {L : ℝ}
    (hF : SupportedInPositiveBox L F) (a b : ℂ) :
    SupportedInPositiveBox L (mellinReweightedAmplitude F a b) :=
  (mellinReweightedAmplitude_support_subset F a b).trans hF

/-- Although the logarithm itself is singular on the axes, the weighted
amplitude is globally smooth: the original amplitude vanishes on a whole
neighborhood of every point outside the fixed positive closed box. -/
theorem mellinReweightedAmplitude_contDiff {F : ℝ × ℝ → ℂ} {L : ℝ}
    (hL : 0 < L) (hF : ContDiff ℝ ∞ F) (hsupport : SupportedInPositiveBox L F)
    (a b : ℂ) : ContDiff ℝ ∞ (mellinReweightedAmplitude F a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ (Icc L⁻¹ L) ×ˢ (Icc L⁻¹ L)
  · have hx : z.1 ≠ 0 := (lt_of_lt_of_le (inv_pos.mpr hL) hz.1.1).ne'
    have hy : z.2 ≠ 0 := (lt_of_lt_of_le (inv_pos.mpr hL) hz.2.1).ne'
    change ContDiffAt ℝ ∞ (fun w : ℝ × ℝ =>
      Complex.exp ((Real.log w.1 : ℂ) * a + (Real.log w.2 : ℂ) * b) * F w) z
    have hxlog : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (Real.log w.1 : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_fst.log hx)
    have hylog : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (Real.log w.2 : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_snd.log hy)
    have hexponent : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ =>
        (Real.log w.1 : ℂ) * a + (Real.log w.2 : ℂ) * b) z :=
      (hxlog.mul contDiffAt_const).add (hylog.mul contDiffAt_const)
    exact hexponent.cexp.mul hF.contDiffAt
  · have hconst : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ)) z := contDiffAt_const
    apply hconst.congr_of_eventuallyEq
    have hopen := (isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds hz
    filter_upwards [hopen] with y hy
    have hzero : F y = 0 := by
      by_contra hne
      exact hy (hsupport hne)
    simp [mellinReweightedAmplitude, hzero]

/-- The exact phase-ratio cancellation used when U=H/(d₀e) and
q=-c*k^2/(d₀e)^3. This statement has no oscillatory estimate as a premise. -/
theorem raw_cubic_mellin_phase_ratio {H P c k r : ℝ}
    (hP : 0 < P) (hc : 0 < c) (hk : 0 < k) (hr : 0 < r) :
    (H / r) ^ 3 / (P * |-(c * k ^ 2 / r ^ 3)|) = H ^ 3 / (c * P * k ^ 2) := by
  rw [abs_neg, abs_of_pos (by positivity : 0 < c * k ^ 2 / r ^ 3)]
  field_simp

#print axioms positiveMellinFactor_eq_cpow
#print axioms youngCubicMellinKernel_eq_mellin
#print axioms YoungCubicMellinKernelInput
#print axioms youngCubicMellinKernel_stronglyMeasurable
#print axioms positiveMellinFactor_shift
#print axioms youngCubicMellinKernel_shift
#print axioms mellinReweightedAmplitude_support_subset
#print axioms mellinReweightedAmplitude_supported
#print axioms mellinReweightedAmplitude_contDiff
#print axioms raw_cubic_mellin_phase_ratio

end EllipticFirstMoment
