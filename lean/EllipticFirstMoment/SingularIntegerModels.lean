import EllipticFirstMoment.Family
import EllipticFirstMoment.LocalSecondMoment
import EllipticFirstMoment.IntegerBox
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-! The actual singular integer models in the removal step following the
polynomial moment estimates. Rational parametrization alone does not
give the integer count: integrality of the double root is proved by the
monic rational root theorem. No elliptic moment bound is an input.
This development module is not certified until its logged build succeeds. -/

namespace EllipticFirstMoment

open Polynomial
open scoped BigOperators

theorem singular_integer_pair_iff (a b : ℤ) :
    4 * a ^ 3 + 27 * b ^ 2 = 0 ↔
      ∃ t : ℤ, a = -3 * t ^ 2 ∧ b = 2 * t ^ 3 := by
  constructor
  · intro hab
    have habQ : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 = 0 := by
      exact_mod_cast hab
    obtain ⟨r, ha, hb⟩ :=
      (singular_short_iff (by norm_num : (2 : ℚ) ≠ 0)
        (by norm_num : (3 : ℚ) ≠ 0) a b).mp habQ
    let p : ℤ[X] := X ^ 3 + (C a * X + C b)
    have hp : p.Monic := by
      apply monic_X_pow_add
      apply lt_of_le_of_lt (degree_add_le _ _) (max_lt_iff.mpr ⟨?_, ?_⟩)
      · have hd : degree (C a * X) ≤ ((1 : ℕ) : WithBot ℕ) := by
          simpa only [pow_one] using degree_C_mul_X_pow_le 1 a
        exact lt_of_le_of_lt hd (by norm_num)
      · exact lt_of_le_of_lt degree_C_le (by norm_num)
    have hr : aeval r p = 0 := by
      simp only [p, map_add, map_pow, map_mul, aeval_X, aeval_C]
      change r ^ 3 + ((a : ℚ) * r + (b : ℚ)) = 0
      rw [ha, hb]
      ring
    obtain ⟨t, ht, _⟩ := exists_integer_of_is_root_of_monic hp hr
    have htQ : r = (t : ℚ) := ht
    rw [htQ] at ha hb
    exact ⟨t, by exact_mod_cast ha, by exact_mod_cast hb⟩
  · rintro ⟨t, rfl, rfl⟩
    ring

namespace ShortModel

def singularModel (t : ℤ) : ShortModel := ⟨-3 * t ^ 2, 2 * t ^ 3⟩

theorem singularModel_discriminant (t : ℤ) :
    (singularModel t).discriminant = 0 := by
  simp only [singularModel, discriminant]
  ring

theorem discriminant_eq_zero_iff (E : ShortModel) :
    E.discriminant = 0 ↔ ∃ t : ℤ, E = singularModel t := by
  rw [discriminant, mul_eq_zero]
  simp only [show (-16 : ℤ) ≠ 0 by norm_num, false_or, singular_integer_pair_iff]
  constructor
  · rintro ⟨t, ha, hb⟩
    exact ⟨t, ShortModel.ext ha hb⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl, rfl⟩

theorem singularModel_injective : Function.Injective singularModel := by
  intro s t h
  have hb := congrArg ShortModel.b h
  change 2 * s ^ 3 = 2 * t ^ 3 at hb
  have hpow : s ^ 3 = t ^ 3 := by linarith
  exact (Odd.pow_injective (by decide : Odd (3 : ℕ))) hpow

theorem singularModel_height (t : ℤ) :
    (singularModel t).height = 108 * t ^ 6 := by
  simp only [singularModel, height, abs_mul, abs_pow, sq_abs]
  norm_num only [abs_neg, show |(3 : ℤ)| = 3 by norm_num]
  have hleft : 4 * (3 * t ^ 2) ^ 3 = 108 * t ^ 6 := by ring
  have hright : 27 * (2 * t ^ 3) ^ 2 = 108 * t ^ 6 := by ring
  rw [hleft, hright, max_self]

theorem singularModel_parameter_bound {X : ℝ} (hX : 0 ≤ X) (t : ℤ)
    (ht : ((singularModel t).height : ℝ) ≤ X) :
    |(t : ℝ)| ≤ (X / 108) ^ (1 / 6 : ℝ) := by
  rw [singularModel_height] at ht
  have hp : |(t : ℝ)| ^ 6 ≤ X / 108 := by
    rw [show |(t : ℝ)| ^ 6 = (t : ℝ) ^ 6 by
      exact (show Even (6 : ℕ) from ⟨3, rfl⟩).pow_abs _]
    push_cast at ht
    linarith
  have he := (Real.le_rpow_inv_iff_of_pos (x := |(t : ℝ)|) (y := X / 108) (z := 6)
    (abs_nonneg (t : ℝ)) (div_nonneg hX (by norm_num))
      (by norm_num : (0 : ℝ) < 6)).mpr
      (by simpa only [Real.rpow_ofNat] using hp)
  simpa only [one_div] using he

/-- The constant is absolute, and the bound holds for every finite set of
actual integer models, including the cusp and both signs of the parameter. -/
theorem singular_models_card_le {X : ℝ} (hX : 0 ≤ X) (S : Finset ShortModel)
    (hS : ∀ E ∈ S, E.discriminant = 0 ∧ (E.height : ℝ) ≤ X) :
    (S.card : ℝ) ≤ 2 * (X / 108) ^ (1 / 6 : ℝ) + 1 := by
  classical
  let R : ℝ := (X / 108) ^ (1 / 6 : ℝ)
  let T : Finset ℤ := Finset.Icc (-⌊R⌋) ⌊R⌋
  have hsub : S ⊆ T.image singularModel := by
    intro E hE
    obtain ⟨t, rfl⟩ := (discriminant_eq_zero_iff E).mp (hS E hE).1
    exact Finset.mem_image.mpr ⟨t,
      int_mem_centered_interval (singularModel_parameter_bound hX t (hS _ hE).2), rfl⟩
  have hT : (T.card : ℝ) ≤ 2 * R + 1 := by
    apply integer_box_card_le (Real.rpow_nonneg (div_nonneg hX (by norm_num)) _) T
    intro t ht
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ht
    apply abs_le.mpr
    constructor
    · have hlR : -(⌊R⌋ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hl
      linarith [Int.floor_le R]
    · have huR : (t : ℝ) ≤ (⌊R⌋ : ℝ) := by exact_mod_cast hu
      exact huR.trans (Int.floor_le R)
  have hc : S.card ≤ T.card :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le)
  exact (show (S.card : ℝ) ≤ T.card by exact_mod_cast hc).trans hT

theorem singular_models_norm_sum_le {X C : ℝ} (hX : 0 ≤ X) (hC : 0 ≤ C)
    (S : Finset ShortModel) (hS : ∀ E ∈ S, E.discriminant = 0 ∧ (E.height : ℝ) ≤ X)
    (f : ShortModel → ℂ) (hf : ∀ E ∈ S, ‖f E‖ ≤ C) :
    ‖∑ E ∈ S, f E‖ ≤ (2 * (X / 108) ^ (1 / 6 : ℝ) + 1) * C := by
  calc
    _ ≤ ∑ E ∈ S, ‖f E‖ := norm_sum_le _ _
    _ ≤ ∑ E ∈ S, C := Finset.sum_le_sum hf
    _ = (S.card : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (singular_models_card_le hX S hS) hC

end ShortModel

#print axioms singular_integer_pair_iff
#print axioms ShortModel.singularModel_discriminant
#print axioms ShortModel.discriminant_eq_zero_iff
#print axioms ShortModel.singularModel_injective
#print axioms ShortModel.singularModel_height
#print axioms ShortModel.singularModel_parameter_bound
#print axioms ShortModel.singular_models_card_le
#print axioms ShortModel.singular_models_norm_sum_le

end EllipticFirstMoment
