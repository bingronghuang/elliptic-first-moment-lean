import EllipticFirstMoment.FourierTwoScaling
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# The manuscript's two-dimensional Fourier integral as a Schwartz map

The product real space uses the maximum norm. We transport a Schwartz
function to the Euclidean product WithLp 2 (ℝ × ℝ), apply mathlib's genuine
Fourier transform, and transport back. The canonical coordinate map is
volume preserving. The product kernel is integrable before Fubini is used.

The resulting continuous linear map is identified with the previously
defined iterated integral fourierTwo, with the same negative exponential
and factor 2π. Its derivatives are controlled by finitely many seminorms
of the original Schwartz weight, with constants independent of that weight.

No Poisson summation formula or raw moment estimate is assumed or proved
here. This new module awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

theorem realFourierKernel_continuous (s : ℝ) :
    Continuous (fun x : ℝ => realFourierKernel x s) := by
  unfold realFourierKernel
  fun_prop

theorem realFourierKernel_norm (x s : ℝ) : ‖realFourierKernel x s‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * x * s)

theorem realFourierKernel_mul (x y s t : ℝ) :
    realFourierKernel x s * realFourierKernel y t =
      Complex.exp (↑(-2 * Real.pi * (x * s + y * t)) * Complex.I) := by
  rw [realFourierKernel, realFourierKernel, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Absolute integrability is established for the actual product kernel. -/
theorem fourierTwo_integrand_integrable (f : 𝓢(ℝ × ℝ, ℂ)) (s t : ℝ) :
    Integrable (fun z : ℝ × ℝ =>
      realFourierKernel z.1 s * realFourierKernel z.2 t * f z)
      (volume.prod volume) := by
  have hc : Continuous (fun z : ℝ × ℝ =>
      realFourierKernel z.1 s * realFourierKernel z.2 t * f z) :=
    (((realFourierKernel_continuous s).comp continuous_fst).mul
      ((realFourierKernel_continuous t).comp continuous_snd)).mul f.continuous
  apply f.integrable.mono hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z => by
    simp only [norm_mul, realFourierKernel_norm, one_mul, le_refl])

theorem fourierTwo_eq_product_integral (f : 𝓢(ℝ × ℝ, ℂ)) (s t : ℝ) :
    fourierTwo f s t =
      ∫ z : ℝ × ℝ, realFourierKernel z.1 s * realFourierKernel z.2 t * f z
        ∂(volume.prod volume) := by
  exact (integral_prod _ (fourierTwo_integrand_integrable f s t)).symm

/-- The pairing in the Euclidean product is exactly the coordinate dot
product occurring in the manuscript's exponential. -/
theorem prodLp_inner_toLp (v : WithLp 2 (ℝ × ℝ)) (s t : ℝ) :
    inner ℝ v (WithLp.toLp 2 (s, t)) =
      (WithLp.ofLp v).1 * s + (WithLp.ofLp v).2 * t := by
  change s * (WithLp.ofLp v).1 + t * (WithLp.ofLp v).2 = _
  ring

/-- The genuine Fourier transform, transported back to the original
maximum-norm product Schwartz space. -/
noncomputable def fourierTwoSchwartzCLM :
    𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm).comp
      ((FourierTransform.fourierCLM ℂ 𝓢(WithLp 2 (ℝ × ℝ), ℂ)).comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)))

theorem fourierTwoSchwartzCLM_apply (f : 𝓢(ℝ × ℝ, ℂ)) (s t : ℝ) :
    fourierTwoSchwartzCLM f (s, t) = fourierTwo f s t := by
  let g : 𝓢(WithLp 2 (ℝ × ℝ), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) f
  change (𝓕 g) (WithLp.toLp 2 (s, t)) = fourierTwo f s t
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  change (∫ v : WithLp 2 (ℝ × ℝ),
    Complex.exp (↑(-2 * Real.pi * inner ℝ v (WithLp.toLp 2 (s, t))) * Complex.I) *
      f (WithLp.ofLp v)) = fourierTwo f s t
  calc
    _ = ∫ v : WithLp 2 (ℝ × ℝ),
        realFourierKernel (WithLp.ofLp v).1 s *
          realFourierKernel (WithLp.ofLp v).2 t * f (WithLp.ofLp v) := by
      apply integral_congr_ae
      filter_upwards with v
      rw [prodLp_inner_toLp, realFourierKernel_mul]
    _ = ∫ z : ℝ × ℝ,
        realFourierKernel z.1 s * realFourierKernel z.2 t * f z := by
      exact MeasurePreserving.integral_comp
        (f := @WithLp.ofLp 2 (ℝ × ℝ))
        (μ := (volume : Measure (WithLp 2 (ℝ × ℝ))))
        (ν := (volume : Measure (ℝ × ℝ)))
        (WithLp.volume_preserving_ofLp ℝ ℝ)
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding
        (fun z : ℝ × ℝ =>
          realFourierKernel z.1 s * realFourierKernel z.2 t * f z)
    _ = _ := (fourierTwo_eq_product_integral f s t).symm

theorem fourierTwoSchwartzCLM_coe (f : 𝓢(ℝ × ℝ, ℂ)) :
    (fourierTwoSchwartzCLM f : ℝ × ℝ → ℂ) =
      fun z : ℝ × ℝ => fourierTwo f z.1 z.2 := by
  funext z
  exact fourierTwoSchwartzCLM_apply f z.1 z.2

theorem fourierTwo_contDiff (f : 𝓢(ℝ × ℝ, ℂ)) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => fourierTwo f z.1 z.2) := by
  rw [← fourierTwoSchwartzCLM_coe]
  exact (fourierTwoSchwartzCLM f).smooth (⊤ : ℕ∞)

theorem fourierTwo_integrable (f : 𝓢(ℝ × ℝ, ℂ)) :
    Integrable (fun z : ℝ × ℝ => fourierTwo f z.1 z.2) (volume.prod volume) := by
  rw [← fourierTwoSchwartzCLM_coe]
  exact (fourierTwoSchwartzCLM f).integrable

/-- A pointwise derivative estimate for the actual iterated Fourier
integral, after its identification with the Schwartz Fourier transform. -/
theorem fourierTwo_derivative_schwartz_bound (J m : ℕ)
    (f : 𝓢(ℝ × ℝ, ℂ)) (z : ℝ × ℝ) :
    (1 + ‖z‖) ^ J *
        ‖iteratedFDeriv ℝ m (fun y : ℝ × ℝ => fourierTwo f y.1 y.2) z‖ ≤
      (2 : ℝ) ^ J *
        ((Finset.Iic (J, m)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ))
          (fourierTwoSchwartzCLM f) := by
  rw [← fourierTwoSchwartzCLM_coe]
  exact SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℂ) (m := (J, m)) (k := J) (n := m) le_rfl le_rfl
      (fourierTwoSchwartzCLM f) z

/-- The Fourier-side seminorms are bounded by one finite family of
seminorms of the original weight. The family and constant are selected
before the weight; there is no hidden dependence on it. -/
theorem fourierTwo_input_seminorm_bound (J m : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(ℝ × ℝ, ℂ),
      ((Finset.Iic (J, m)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ))
          (fourierTwoSchwartzCLM f) ≤
        C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) f := by
  let q : Seminorm ℂ 𝓢(ℝ × ℝ, ℂ) :=
    ((Finset.Iic (J, m)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)).comp
      fourierTwoSchwartzCLM.toLinearMap
  have hq : Continuous q :=
    ((schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ).continuous_finsetSup_seminorm
      (Finset.Iic (J, m))).comp fourierTwoSchwartzCLM.continuous
  obtain ⟨S, C, hC, hbound⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ) q hq
  have hCpos : 0 < (C : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr hC)
  refine ⟨S, C, hCpos, ?_⟩
  intro f
  have hb := Seminorm.le_def.mp hbound f
  change ((Finset.Iic (J, m)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ))
      (fourierTwoSchwartzCLM f) ≤
    (C : ℝ) * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) f at hb
  exact hb

/-- Schwartz decay, with explicit finite-seminorm dependence on the
original input, for every derivative of the actual Fourier integral. -/
theorem fourierTwo_derivative_decay (J m : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ f : 𝓢(ℝ × ℝ, ℂ), ∀ z : ℝ × ℝ,
        ‖iteratedFDeriv ℝ m (fun y : ℝ × ℝ => fourierTwo f y.1 y.2) z‖ ≤
          C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) f /
            (1 + ‖z‖) ^ J := by
  obtain ⟨S, C, hC, hbound⟩ := fourierTwo_input_seminorm_bound J m
  refine ⟨S, (2 : ℝ) ^ J * C, mul_pos (by positivity) hC, ?_⟩
  intro f z
  apply (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + ‖z‖) J)).mpr
  have hb := (fourierTwo_derivative_schwartz_bound J m f z).trans
    (mul_le_mul_of_nonneg_left (hbound f) (by positivity : 0 ≤ (2 : ℝ) ^ J))
  simpa only [mul_assoc, mul_comm ((1 + ‖z‖) ^ J)] using hb

#print axioms realFourierKernel_continuous
#print axioms realFourierKernel_norm
#print axioms realFourierKernel_mul
#print axioms fourierTwo_integrand_integrable
#print axioms fourierTwo_eq_product_integral
#print axioms prodLp_inner_toLp
#print axioms fourierTwoSchwartzCLM_apply
#print axioms fourierTwoSchwartzCLM_coe
#print axioms fourierTwo_contDiff
#print axioms fourierTwo_integrable
#print axioms fourierTwo_derivative_schwartz_bound
#print axioms fourierTwo_input_seminorm_bound
#print axioms fourierTwo_derivative_decay

end EllipticFirstMoment
