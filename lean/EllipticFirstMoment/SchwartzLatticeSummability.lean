import EllipticFirstMoment.FourierTwoSchwartz
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Absolute summability of the actual two-dimensional Schwartz lattice

A fourth-order Schwartz bound in the maximum norm dominates the product
of the two summable integer weights (1 + |n|)^(-2). Thus the real lattice
sum and the manuscript's actual iterated Fourier integral are absolutely
summable, without a Poisson or lattice-summability hypothesis.

This draft awaits root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped SchwartzMap

theorem summable_one_div_one_add_abs_int_sq :
    Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      (fun _ _ h => Nat.add_right_cancel h)
  have hn : Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hs
  have habs (n : ℕ) : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast, habs] using hn
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, habs] using hn

theorem summable_integer_product_weight :
    Summable (fun z : ℤ × ℤ =>
      (1 / (1 + |(z.1 : ℝ)|) ^ 2) * (1 / (1 + |(z.2 : ℝ)|) ^ 2)) := by
  exact summable_one_div_one_add_abs_int_sq.mul_of_nonneg
    summable_one_div_one_add_abs_int_sq (fun _ => by positivity) (fun _ => by positivity)

/-- Fourth-order decay on the maximum-norm product gives a product majorant
suited to the two independent integer coordinates. -/
theorem schwartz_two_product_bound (f : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ) :
    ‖f (x, y)‖ ≤
      ((2 : ℝ) ^ 4 *
        ((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) f) *
      ((1 / (1 + |x|) ^ 2) * (1 / (1 + |y|) ^ 2)) := by
  have hx : 1 + |x| ≤ 1 + ‖(x, y)‖ := by
    simpa only [Real.norm_eq_abs] using
      add_le_add (le_refl (1 : ℝ)) (norm_fst_le (x, y))
  have hy : 1 + |y| ≤ 1 + ‖(x, y)‖ := by
    simpa only [Real.norm_eq_abs] using
      add_le_add (le_refl (1 : ℝ)) (norm_snd_le (x, y))
  have hprod : (1 + |x|) ^ 2 * (1 + |y|) ^ 2 ≤ (1 + ‖(x, y)‖) ^ 4 := by
    calc
      _ ≤ (1 + ‖(x, y)‖) ^ 2 * (1 + ‖(x, y)‖) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hx 2)
          (pow_le_pow_left₀ (by positivity) hy 2) (by positivity) (by positivity)
      _ = _ := by ring
  have hb := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℂ) (m := (4, 0)) (k := 4) (n := 0) le_rfl le_rfl f (x, y)
  simp only [norm_iteratedFDeriv_zero] at hb
  let M : ℝ := (2 : ℝ) ^ 4 *
    ((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) f
  have hb' : (1 + ‖(x, y)‖) ^ 4 * ‖f (x, y)‖ ≤ M := by
    exact hb
  have hden : 0 < (1 + |x|) ^ 2 * (1 + |y|) ^ 2 := by positivity
  have hm := (mul_le_mul_of_nonneg_right hprod (norm_nonneg (f (x, y)))).trans hb'
  rw [mul_comm ((1 + |x|) ^ 2 * (1 + |y|) ^ 2)] at hm
  have hdiv := (le_div_iff₀ hden).mpr hm
  calc
    _ ≤ M / ((1 + |x|) ^ 2 * (1 + |y|) ^ 2) := hdiv
    _ = _ := by
      dsimp only [M]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

theorem schwartz_two_lattice_norm_summable (f : 𝓢(ℝ × ℝ, ℂ)) :
    Summable (fun z : ℤ × ℤ => ‖f ((z.1 : ℝ), (z.2 : ℝ))‖) := by
  apply (summable_integer_product_weight.mul_left
    (((2 : ℝ) ^ 4 *
      ((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) f))).of_norm_bounded
  intro z
  simpa only [norm_norm] using schwartz_two_product_bound f (z.1 : ℝ) (z.2 : ℝ)

theorem schwartz_two_lattice_summable (f : 𝓢(ℝ × ℝ, ℂ)) :
    Summable (fun z : ℤ × ℤ => f ((z.1 : ℝ), (z.2 : ℝ))) :=
  (schwartz_two_lattice_norm_summable f).of_norm

theorem fourierTwo_lattice_norm_summable (f : 𝓢(ℝ × ℝ, ℂ)) :
    Summable (fun z : ℤ × ℤ => ‖fourierTwo f (z.1 : ℝ) (z.2 : ℝ)‖) := by
  simpa only [fourierTwoSchwartzCLM_apply] using
    schwartz_two_lattice_norm_summable (fourierTwoSchwartzCLM f)

theorem fourierTwo_lattice_summable (f : 𝓢(ℝ × ℝ, ℂ)) :
    Summable (fun z : ℤ × ℤ => fourierTwo f (z.1 : ℝ) (z.2 : ℝ)) :=
  (fourierTwo_lattice_norm_summable f).of_norm

#print axioms summable_one_div_one_add_abs_int_sq
#print axioms summable_integer_product_weight
#print axioms schwartz_two_product_bound
#print axioms schwartz_two_lattice_norm_summable
#print axioms schwartz_two_lattice_summable
#print axioms fourierTwo_lattice_norm_summable
#print axioms fourierTwo_lattice_summable

end EllipticFirstMoment
