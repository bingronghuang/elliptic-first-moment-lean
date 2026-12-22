import EllipticFirstMoment.WeightedPoisson
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Restricting the manuscript weight to its actual b-rows

The function y |-> w(a,y) is constructed using mathlib's composition
map on Schwartz space. Translation and the isometric second-coordinate
inclusion show that every slice seminorm is bounded by the matching
seminorm of w, uniformly in a. The genuine one-dimensional Fourier
transform then supplies one fixed finite family of input seminorms.
This is the weight adaptation needed for single-coordinate completion.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap FourierTransform

noncomputable def schwartzRowSlice (w : 𝓢(ℝ × ℝ, ℂ)) (a : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLM ℂ (g := fun y : ℝ => (a, y))
    (by
      let L : ℝ →L[ℝ] ℝ × ℝ := (LinearIsometry.inr ℝ ℝ ℝ).toContinuousLinearMap
      have he : (fun y : ℝ => (a, y)) = (fun y : ℝ => (a, (0 : ℝ)) + L y) := by
        funext y
        simp [L]
      rw [he]
      exact (Function.HasTemperateGrowth.const (E := ℝ) (a, (0 : ℝ))).add
        L.hasTemperateGrowth)
    (by
      refine ⟨1, 1, ?_⟩
      intro y
      simp only [one_mul, pow_one]
      exact (norm_snd_le (a, y)).trans (le_add_of_nonneg_left zero_le_one)) w

theorem schwartzRowSlice_apply (w : 𝓢(ℝ × ℝ, ℂ)) (a y : ℝ) :
    schwartzRowSlice w a y = w (a, y) := rfl

theorem schwartzRowSlice_iteratedFDeriv_norm_le
    (w : 𝓢(ℝ × ℝ, ℂ)) (a y : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (schwartzRowSlice w a) y‖ ≤
      ‖iteratedFDeriv ℝ n w (a, y)‖ := by
  let L : ℝ →L[ℝ] ℝ × ℝ := (LinearIsometry.inr ℝ ℝ ℝ).toContinuousLinearMap
  let f : ℝ × ℝ → ℂ := fun z => w ((a, 0) + z)
  have hf : ContDiff ℝ n f := (w.smooth n).comp (by fun_prop)
  have he : (schwartzRowSlice w a : ℝ → ℂ) = f ∘ L := by
    funext y
    change w (a, y) = w ((a, 0) + (0, y))
    simp
  rw [he, L.iteratedFDeriv_comp_right hf y le_rfl]
  dsimp only [f]
  rw [iteratedFDeriv_comp_add_left]
  have hb := (iteratedFDeriv ℝ n w ((a, 0) + L y)).norm_compContinuous_linearIsometry_le
    (fun _ => LinearIsometry.inr ℝ ℝ ℝ)
  simpa only [L, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using hb

theorem schwartzRowSlice_seminorm_le (w : 𝓢(ℝ × ℝ, ℂ)) (a : ℝ) (k n : ℕ) :
    (SchwartzMap.seminorm ℂ k n) (schwartzRowSlice w a) ≤
      (SchwartzMap.seminorm ℂ k n) w := by
  apply SchwartzMap.seminorm_le_bound ℂ k n _ (apply_nonneg _ _)
  intro y
  calc
    _ ≤ ‖(a, y)‖ ^ k * ‖iteratedFDeriv ℝ n w (a, y)‖ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg y) (norm_snd_le (a, y)) k)
        (schwartzRowSlice_iteratedFDeriv_norm_le w a y n) (norm_nonneg _) (by positivity)
    _ ≤ _ := SchwartzMap.le_seminorm ℂ k n w (a, y)

theorem schwartzRowSlice_finset_seminorm_le (w : 𝓢(ℝ × ℝ, ℂ)) (a : ℝ)
    (S : Finset (ℕ × ℕ)) :
    (S.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (schwartzRowSlice w a) ≤
      (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro i hi
  exact (schwartzRowSlice_seminorm_le w a i.1 i.2).trans
    (Seminorm.le_finset_sup_apply hi)

theorem schwartzRowSlice_fourier_seminorm_bound (J m : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ a : ℝ,
      ((Finset.Iic (J, m)).sup (schwartzSeminormFamily ℂ ℝ ℂ))
        (𝓕 (schwartzRowSlice w a)) ≤
          C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := by
  let L := FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) :=
    ((Finset.Iic (J, m)).sup (schwartzSeminormFamily ℂ ℝ ℂ)).comp L.toLinearMap
  have hq : Continuous q :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_finsetSup_seminorm
      (Finset.Iic (J, m))).comp L.continuous
  obtain ⟨S, C, hC, hbound⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ ℝ ℂ) q hq
  have hCpos : 0 < (C : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hC)
  refine ⟨S, C, hCpos, ?_⟩
  intro w a
  have hb := Seminorm.le_def.mp hbound (schwartzRowSlice w a)
  change ((Finset.Iic (J, m)).sup (schwartzSeminormFamily ℂ ℝ ℂ))
      (𝓕 (schwartzRowSlice w a)) ≤
    (C : ℝ) * (S.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (schwartzRowSlice w a) at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (schwartzRowSlice_finset_seminorm_le w a S) hCpos.le)

#print axioms schwartzRowSlice
#print axioms schwartzRowSlice_apply
#print axioms schwartzRowSlice_iteratedFDeriv_norm_le
#print axioms schwartzRowSlice_seminorm_le
#print axioms schwartzRowSlice_finset_seminorm_le
#print axioms schwartzRowSlice_fourier_seminorm_bound

end EllipticFirstMoment
