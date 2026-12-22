import EllipticFirstMoment.PrimeCubicCoefficientBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option autoImplicit false

/-! Actual convergent local Euler series and their positivity.
The generating identity is deduced from the recurrence and summability;
neither a reciprocal identity nor positivity is assumed. This is local
positivity only and does not imply positivity of a global central value.
Development draft awaiting coordinated compilation. -/

namespace EllipticFirstMoment

theorem localCoeff_power_summable {a g x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1)
    (hc : ∀ n : ℕ, |localCoeff a g n| ≤ (n : ℝ) + 1) :
    Summable (fun n : ℕ => localCoeff a g n * x ^ n) := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx]
  have hs₁ := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hs₂ := (hasSum_geometric_of_lt_one hx hx₁).summable
  have hmajorant : Summable (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) := by
    convert hs₁.add hs₂ using 1
    ext n
    ring
  apply hmajorant.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx n)]
  exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hx n)

/-- The reciprocal polynomial is evaluated against an actually summable
series. The two shifts retain the zeroth and first coefficients exactly. -/
theorem localCoeff_euler_tsum_mul {a g x : ℝ}
    (hs : Summable (fun n : ℕ => localCoeff a g n * x ^ n)) :
    (1 - a * x + g * x ^ 2) * (∑' n : ℕ, localCoeff a g n * x ^ n) = 1 := by
  let f (n : ℕ) := localCoeff a g n * x ^ n
  have hs' : Summable f := hs
  have hs₁ : Summable (fun n : ℕ => f (n + 1)) := (summable_nat_add_iff 1).mpr hs'
  have hf₀ : f 0 = 1 := by simp [f]
  have hf₁ : f 1 = a * x := by simp [f]
  have h₁ : 1 + (∑' n : ℕ, f (n + 1)) = ∑' n : ℕ, f n := by
    simpa only [Finset.sum_range_one, hf₀] using
      hs'.sum_add_tsum_nat_add 1
  have h₂ : 1 + a * x + (∑' n : ℕ, f (n + 2)) = ∑' n : ℕ, f n := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero,
      hf₀, hf₁, zero_add] using hs'.sum_add_tsum_nat_add 2
  have hrec (n : ℕ) : f (n + 2) = (a * x) * f (n + 1) - (g * x ^ 2) * f n := by
    dsimp only [f]
    rw [localCoeff_add_two]
    simp only [pow_add, pow_one]
    ring
  have ht : (∑' n : ℕ, f (n + 2)) =
      (a * x) * (∑' n : ℕ, f (n + 1)) - (g * x ^ 2) * (∑' n : ℕ, f n) := by
    simp_rw [hrec]
    rw [Summable.tsum_sub (hs₁.mul_left _) (hs'.mul_left _),
      tsum_mul_left, tsum_mul_left]
  change (1 - a * x + g * x ^ 2) * (∑' n : ℕ, f n) = 1
  have h₁' : (∑' n : ℕ, f (n + 1)) = (∑' n : ℕ, f n) - 1 := by linarith
  rw [h₁'] at ht
  nlinarith [h₂, ht]

theorem localCoeff_euler_tsum_eq {a g x : ℝ}
    (hs : Summable (fun n : ℕ => localCoeff a g n * x ^ n))
    (hden : 1 - a * x + g * x ^ 2 ≠ 0) :
    (∑' n : ℕ, localCoeff a g n * x ^ n) = 1 / (1 - a * x + g * x ^ 2) := by
  apply (eq_div_iff hden).mpr
  rw [mul_comm]
  exact localCoeff_euler_tsum_mul hs

theorem localEuler_good_denominator_pos {a x : ℝ}
    (ha : |a| ≤ 2) (hx : 0 ≤ x) (hx₁ : x < 1) : 0 < 1 - a * x + x ^ 2 := by
  have ha₂ : a ≤ 2 := (le_abs_self a).trans ha
  have hsq : 0 < (1 - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx₁)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha₂) hx]

theorem localEuler_bad_denominator_pos {a x : ℝ}
    (ha : |a| ≤ 1) (hx : 0 ≤ x) (hx₁ : x < 1) : 0 < 1 - a * x := by
  have ha₁ : a ≤ 1 := (le_abs_self a).trans ha
  nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) hx]

/-- Every actual large-prime formal Euler factor has a convergent positive
value at the local central argument, including singular integer models. -/
theorem primeCubic_local_euler_positive (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) (a b : ℤ) :
    Summable (fun n : ℕ => primeCubicCoeff p a b n * (1 / Real.sqrt (p : ℝ)) ^ n) ∧
      0 < (∑' n : ℕ, primeCubicCoeff p a b n * (1 / Real.sqrt (p : ℝ)) ^ n) := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hsqrt : 1 < Real.sqrt (p : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hp₁
  have hx : (0 : ℝ) ≤ 1 / Real.sqrt (p : ℝ) := by positivity
  have hx₁ : 1 / Real.sqrt (p : ℝ) < 1 := (div_lt_one (by positivity)).mpr hsqrt
  have hbound (n : ℕ) : |primeCubicCoeff p a b n| ≤ (n : ℝ) + 1 :=
    primeCubicCoeff_abs_le_succ hH hp a b n
  have hsum := localCoeff_power_summable hx hx₁ hbound
  refine ⟨hsum, ?_⟩
  have hden : 0 < 1 -
      ((cubicTrace (a : ZMod p) (b : ZMod p) : ℝ) / Real.sqrt p) *
        (1 / Real.sqrt (p : ℝ)) +
      (cubicGood (a : ZMod p) (b : ZMod p) : ℝ) * (1 / Real.sqrt (p : ℝ)) ^ 2 := by
    by_cases hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 = 0
    · simp only [cubicGood, if_pos hΔ, Int.cast_zero, zero_mul, add_zero]
      exact localEuler_bad_denominator_pos
        (primeCubicCoeff_one_abs_le_one_of_singular hp a b hΔ) hx hx₁
    · simp only [cubicGood, if_neg hΔ, Int.cast_one, one_mul]
      exact localEuler_good_denominator_pos
        (primeCubicCoeff_one_abs_le_two_of_good hH hp a b hΔ) hx hx₁
  change 0 < ∑' n : ℕ, localCoeff _ _ n * (1 / Real.sqrt (p : ℝ)) ^ n
  rw [localCoeff_euler_tsum_eq hsum hden.ne']
  exact one_div_pos.mpr hden

#print axioms localCoeff_power_summable
#print axioms localCoeff_euler_tsum_mul
#print axioms localCoeff_euler_tsum_eq
#print axioms localEuler_good_denominator_pos
#print axioms localEuler_bad_denominator_pos
#print axioms primeCubic_local_euler_positive

end EllipticFirstMoment
