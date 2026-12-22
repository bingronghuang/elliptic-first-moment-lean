import EllipticFirstMoment.LocalMeanEuler
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-! # Weighted absolute local means below exponent one quarter

The actual normalized coefficient means vanish at degrees one, two and
three. Their remaining absolute central series, weighted by `p^(theta*n)`,
has error at most `C(theta) * p^(4*theta-2)`. The same constant works before
all prime and exponent cutoffs. This is the local input needed for the
weighted absolute convergence in the last paragraph of `lf:main`.
Draft pending coordinated build.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def localMeanWeightedTailConstant (θ : ℝ) : ℝ :=
  1 + ∑' n : ℕ, ((n : ℝ) + 5) * ((4 : ℝ) ^ (θ - 1 / 2)) ^ n

noncomputable def primeLocalAbsoluteEulerMean (p : ℕ) [Fact p.Prime] (θ : ℝ) : ℝ :=
  ∑' n : ℕ, |covarianceLocalAverage p (fun _ _ => 1) n 0| *
    ((p : ℝ) ^ (θ - 1 / 2)) ^ n

theorem primeLocalAbsoluteEulerMean_term_prime_power {p : ℕ} [Fact p.Prime]
    (θ : ℝ) (n : ℕ) :
    |covarianceLocalAverage p (fun _ _ => 1) n 0| * ((p : ℝ) ^ (θ - 1 / 2)) ^ n =
      |covarianceLocalAverage p (fun _ _ => 1) n 0| * ((p ^ n : ℕ) : ℝ) ^ (θ - 1 / 2) := by
  rw [Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg p)]

theorem localMeanWeightedTailConstant_pos (θ : ℝ) : 0 < localMeanWeightedTailConstant θ := by
  have hn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 5) * ((4 : ℝ) ^ (θ - 1 / 2)) ^ n :=
    tsum_nonneg (fun n => by positivity)
  unfold localMeanWeightedTailConstant
  linarith

theorem localMeanWeightedMajorant_summable {θ : ℝ} (hθ : θ < 1 / 2) :
    Summable (fun n : ℕ => ((n : ℝ) + 5) * ((4 : ℝ) ^ (θ - 1 / 2)) ^ n) := by
  let ρ : ℝ := (4 : ℝ) ^ (θ - 1 / 2)
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ]
  have hsum₁ := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hsum₂ := (hasSum_geometric_of_lt_one hρ hρ₁).summable.mul_left (5 : ℝ)
  convert hsum₁.add hsum₂ using 1
  ext n
  dsimp only [ρ]
  ring

theorem primeLocalMean_weighted_tail_finite_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 2) {p : ℕ} [Fact p.Prime] (hp : 3 < p) (S : Finset ℕ) :
    (∑ n ∈ S, |covarianceLocalAverage p (fun _ _ => 1) (n + 4) 0| *
      ((p : ℝ) ^ (θ - 1 / 2)) ^ (n + 4)) ≤
        localMeanWeightedTailConstant θ * (p : ℝ) ^ (4 * θ - 2) := by
  let x : ℝ := (p : ℝ) ^ (θ - 1 / 2)
  let ρ : ℝ := (4 : ℝ) ^ (θ - 1 / 2)
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hp₄ : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have hp₀ : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hxρ : x ≤ ρ := Real.rpow_le_rpow_of_nonpos (by norm_num) hp₄ (by linarith)
  have hx4 : x ^ 4 = (p : ℝ) ^ (4 * θ - 2) := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast hp₀]
    congr 1
    norm_num
    ring
  have hcoeff (n : ℕ) : |covarianceLocalAverage p (fun _ _ => 1) (n + 4) 0| ≤
      (n : ℝ) + 5 := by
    have hb := covarianceLocalAverage_abs_le hH hp (fun _ _ => 1)
      (fun _ _ => by norm_num) (n + 4) 0
    simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, zero_add, mul_one,
      show (4 : ℝ) + 1 = 5 by norm_num, add_assoc] using hb
  have hsum : (∑ n ∈ S, ((n : ℝ) + 5) * ρ ^ n) ≤ localMeanWeightedTailConstant θ := by
    have hle := (localMeanWeightedMajorant_summable hθ).sum_le_tsum S
      (fun n _ => by positivity)
    dsimp only [ρ, localMeanWeightedTailConstant]
    linarith
  calc
    _ = ∑ n ∈ S, (|covarianceLocalAverage p (fun _ _ => 1) (n + 4) 0| * x ^ n) * x ^ 4 := by
      apply Finset.sum_congr rfl
      intro n _
      change _ * x ^ (n + 4) = _
      rw [pow_add]
      ring
    _ ≤ ∑ n ∈ S, (((n : ℝ) + 5) * ρ ^ n) * x ^ 4 := by
      apply Finset.sum_le_sum
      intro n _
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx 4)
      exact mul_le_mul (hcoeff n) (pow_le_pow_left₀ hx hxρ n)
        (pow_nonneg hx n) (by positivity)
    _ = (∑ n ∈ S, ((n : ℝ) + 5) * ρ ^ n) * x ^ 4 := (Finset.sum_mul _ _ _).symm
    _ ≤ localMeanWeightedTailConstant θ * x ^ 4 :=
      mul_le_mul_of_nonneg_right hsum (pow_nonneg hx 4)
    _ = _ := by rw [hx4]

theorem primeLocalAbsoluteEulerMean_summable (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 2) {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Summable (fun n : ℕ => |covarianceLocalAverage p (fun _ _ => 1) n 0| *
      ((p : ℝ) ^ (θ - 1 / 2)) ^ n) := by
  apply (summable_nat_add_iff 4).mp
  exact summable_of_sum_le (fun n => by positivity)
    (primeLocalMean_weighted_tail_finite_le hH hθ hp)

theorem primeLocalAbsoluteEulerMean_sub_one_eq_tail (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 2) {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    primeLocalAbsoluteEulerMean p θ - 1 =
      ∑' n : ℕ, |covarianceLocalAverage p (fun _ _ => 1) (n + 4) 0| *
        ((p : ℝ) ^ (θ - 1 / 2)) ^ (n + 4) := by
  have hinit : (∑ n ∈ Finset.range 4,
      |covarianceLocalAverage p (fun _ _ => 1) n 0| *
        ((p : ℝ) ^ (θ - 1 / 2)) ^ n) = 1 := by
    calc
      _ = ∑ n ∈ Finset.range 4, if n = 0 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [primeLocalMean_low_degrees hp (Finset.mem_range.mp hn)]
        split_ifs with hzero
        · subst n
          simp
        · simp
      _ = _ := by norm_num
  have hsum := (primeLocalAbsoluteEulerMean_summable hH hθ hp).sum_add_tsum_nat_add 4
  rw [hinit] at hsum
  change primeLocalAbsoluteEulerMean p θ - 1 = _
  dsimp only [primeLocalAbsoluteEulerMean]
  linarith

theorem primeLocalAbsoluteEulerMean_one_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 2) {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    1 ≤ primeLocalAbsoluteEulerMean p θ := by
  have hnonneg : 0 ≤ primeLocalAbsoluteEulerMean p θ - 1 := by
    rw [primeLocalAbsoluteEulerMean_sub_one_eq_tail hH hθ hp]
    exact tsum_nonneg (fun n => by positivity)
  linarith

theorem primeLocalAbsoluteEulerMean_sub_one_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 2) {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    primeLocalAbsoluteEulerMean p θ - 1 ≤
      localMeanWeightedTailConstant θ * (p : ℝ) ^ (4 * θ - 2) := by
  rw [primeLocalAbsoluteEulerMean_sub_one_eq_tail hH hθ hp]
  exact Real.tsum_le_of_sum_le (fun n => by positivity)
    (primeLocalMean_weighted_tail_finite_le hH hθ hp)

#print axioms primeLocalAbsoluteEulerMean_term_prime_power
#print axioms localMeanWeightedTailConstant_pos
#print axioms localMeanWeightedMajorant_summable
#print axioms primeLocalMean_weighted_tail_finite_le
#print axioms primeLocalAbsoluteEulerMean_summable
#print axioms primeLocalAbsoluteEulerMean_sub_one_eq_tail
#print axioms primeLocalAbsoluteEulerMean_one_le
#print axioms primeLocalAbsoluteEulerMean_sub_one_le

end EllipticFirstMoment
