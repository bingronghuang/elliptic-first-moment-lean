import EllipticFirstMoment.TwistedLocalMeanEulerProduct

set_option autoImplicit false

/-! # Uniform positive bounds for the actual local mean and twist ratio

Pointwise positivity alone would not give a uniform lower bound in the
twisting prime. The actual Euler recurrence and coefficient bounds give
each local central value at least one quarter. Averaging and the already
proved local error yield `1/4 <= A_p <= 17` for `p>3`. Consequently the
genuine twist ratio lies uniformly between `3/68` and `4`.
Draft pending coordinated build.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem primeCubic_local_euler_one_quarter_le (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) (a b : ℤ) :
    (1 / 4 : ℝ) ≤ ∑' n : ℕ,
      primeCubicCoeff p a b n * (1 / Real.sqrt (p : ℝ)) ^ n := by
  let x : ℝ := 1 / Real.sqrt (p : ℝ)
  let α : ℝ := (cubicTrace (a : ZMod p) (b : ZMod p) : ℝ) / Real.sqrt p
  let g : ℝ := (cubicGood (a : ZMod p) (b : ZMod p) : ℝ)
  let v : ℝ := ∑' n : ℕ, primeCubicCoeff p a b n * x ^ n
  have hlocal := primeCubic_local_euler_positive hH hp a b
  have hv : 0 < v := hlocal.2
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hx₁ : x ≤ 1 := by
    dsimp only [x]
    have hsqrt : 1 < Real.sqrt (p : ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hp₁
    exact ((div_lt_one (by positivity)).mpr hsqrt).le
  have hα : |α| ≤ 2 := by
    have hbnd := primeCubicCoeff_abs_le_succ hH hp a b 1
    simpa [α, primeCubicCoeff, localCoeff_one, one_add_one_eq_two] using hbnd
  have hg : g ≤ 1 := by
    dsimp only [g, cubicGood]
    split_ifs <;> norm_num
  have hx₂ : x ^ 2 ≤ 1 := pow_le_one₀ hx hx₁
  have hαx : -(α * x) ≤ 2 * x := by
    have hneg : -α ≤ 2 := (neg_le_abs α).trans hα
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right hneg hx
  have hgx : g * x ^ 2 ≤ x ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg (sq_nonneg x)
  have hden : 1 - α * x + g * x ^ 2 ≤ 4 := by linarith
  have he : (1 - α * x + g * x ^ 2) * v = 1 :=
    localCoeff_euler_tsum_mul hlocal.1
  have hbound := mul_le_mul_of_nonneg_right hden hv.le
  rw [he] at hbound
  change (1 / 4 : ℝ) ≤ v
  linarith

theorem primeLocalEulerMean_one_quarter_le (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) : (1 / 4 : ℝ) ≤ primeLocalEulerMean p := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold primeLocalEulerMean
  apply (le_div_iff₀ (pow_pos hpR 2)).mpr
  calc
    _ = ∑ _a : ZMod p, ∑ _b : ZMod p, (1 / 4 : ℝ) := by simp [ZMod.card]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact primeCubic_local_euler_one_quarter_le hH hp (a.val : ℤ) (b.val : ℤ)

theorem primeLocalEulerMean_le_seventeen (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) : primeLocalEulerMean p ≤ 17 := by
  have hp₄ : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have hp₀ : (0 : ℝ) < p := by linarith
  have he : primeLocalEulerMean p - 1 ≤ 256 / (p : ℝ) ^ 2 :=
    (le_abs_self _).trans (primeLocalEulerMean_sub_one_abs_le hH hp)
  have hsmall : 256 / (p : ℝ) ^ 2 ≤ 16 := by
    apply (div_le_iff₀ (pow_pos hp₀ 2)).mpr
    nlinarith [sq_nonneg ((p : ℝ) - 4)]
  linarith

theorem primeLocalEulerMean_twist_ratio_bounds (hH : PrimeCubicHasseInput)
    {d : ℕ} [Fact d.Prime] (hd : 3 < d) :
    (3 / 68 : ℝ) ≤ (1 - 1 / (d : ℝ)) / primeLocalEulerMean d ∧
      (1 - 1 / (d : ℝ)) / primeLocalEulerMean d ≤ 4 := by
  have hd₄ : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  have hd₀ : (0 : ℝ) < d := by linarith
  have hA := primeLocalEulerMean_pos hH hd
  have hAlo := primeLocalEulerMean_one_quarter_le hH hd
  have hAhi := primeLocalEulerMean_le_seventeen hH hd
  have hnumlo : (3 / 4 : ℝ) ≤ 1 - 1 / (d : ℝ) := by
    have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hd₄
    linarith
  have hnumhi : 1 - 1 / (d : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  constructor
  · apply (le_div_iff₀ hA).mpr
    nlinarith
  · apply (div_le_iff₀ hA).mpr
    nlinarith

theorem twistedLargePrimeFirstMomentProduct_uniform_bounds (hH : PrimeCubicHasseInput)
    {d : ℕ} [Fact d.Prime] (hd : 3 < d) :
    (3 / 68 : ℝ) * largePrimeFirstMomentProduct ≤ twistedLargePrimeFirstMomentProduct d ∧
      twistedLargePrimeFirstMomentProduct d ≤ 4 * largePrimeFirstMomentProduct := by
  rw [twistedLargePrimeFirstMomentProduct_ratio hH hd]
  have hratio := primeLocalEulerMean_twist_ratio_bounds hH hd
  have hprod := (largePrimeFirstMomentProduct_pos hH).le
  exact ⟨mul_le_mul_of_nonneg_right hratio.1 hprod,
    mul_le_mul_of_nonneg_right hratio.2 hprod⟩

#print axioms primeCubic_local_euler_one_quarter_le
#print axioms primeLocalEulerMean_one_quarter_le
#print axioms primeLocalEulerMean_le_seventeen
#print axioms primeLocalEulerMean_twist_ratio_bounds
#print axioms twistedLargePrimeFirstMomentProduct_uniform_bounds

end EllipticFirstMoment
