import EllipticFirstMoment.FirstMeanEulerIdentity
import EllipticFirstMoment.LongCompleteMeanSmoothing
import EllipticFirstMoment.LongCompleteMeanSharpTail

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-! Sharp and exponential tails of the actual untwisted complete first
mean. The genuine untwisted coefficient mean and its Euler product are
used throughout. The proof is the Rankin argument applied directly to
its proved weighted absolute summability. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem untwistedFirstMean_sum_eq_head_sum (S : Finset ℕ) (β : ℕ → ℂ) :
    (∑ n ∈ S, β n * (firstMeanActualAverage n : ℂ) / (Real.sqrt n : ℂ)) =
      ∑ n ∈ S.filter (fun n => squarefreePart n = 1),
        β n * (firstMeanActualAverage n : ℂ) / (Real.sqrt n : ℂ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases ht : squarefreePart n = 1
  · rw [if_pos ht]
  · simp only [if_neg ht, firstMeanActualAverage_zero_of_not_head ht,
      Complex.ofReal_zero, mul_zero, zero_div]

theorem untwistedFirstMean_truncated_smoothing_bound
    (hH : PrimeCubicHasseInput) {θ : ℝ} (hθ : 0 < θ) (hθq : θ < 1 / 4)
    {S U : ℝ} (hS : 1 ≤ S) (hU : 0 < U) :
    |(∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
        Real.exp (-(2 * Real.pi * (n : ℝ) / U)) *
          (firstMeanActualAverage n * (n : ℝ) ^ (-(1 / 2 : ℝ)))) -
      (∑' n : ℕ, firstMeanActualAverage n *
        (n : ℝ) ^ (-(1 / 2 : ℝ)))| ≤
      ((2 * Real.pi / U) ^ θ + S ^ (-θ)) *
        ((smallPrimeWeightedSeriesConstant θ) ^ 2 * largePrimeAbsoluteEulerProduct θ) := by
  let a : ℕ → ℝ := fun n => firstMeanActualAverage n *
    (n : ℝ) ^ (-(1 / 2 : ℝ))
  let H := Finset.Icc 1 ⌊S⌋₊
  let b : ℕ → ℝ := fun n => if n ∈ H then
    Real.exp (-(2 * Real.pi * (n : ℝ) / U)) * a n else 0
  let W : ℕ → ℝ := fun n => |firstMeanActualAverage n| *
    (n : ℝ) ^ (θ - 1 / 2)
  let C : ℝ := (2 * Real.pi / U) ^ θ + S ^ (-θ)
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha : Summable a := by
    have hs := firstMean_weighted_absolute_summable hH
      (by norm_num : (0 : ℝ) < 1 / 4)
    have hn (n : ℕ) : ‖a n‖ =
        |firstMeanActualAverage n| * (n : ℝ) ^ (0 - 1 / 2 : ℝ) := by
      dsimp only [a]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      norm_num
    exact (hs.congr (fun n => (hn n).symm)).of_norm
  have hb : Summable b := summable_of_ne_finset_zero (s := H)
    (fun n hn => by simp only [b, if_neg hn])
  have hW : Summable W := firstMean_weighted_absolute_summable hH hθq
  have hpoint (n : ℕ) : |b n - a n| ≤ C * W n := by
    by_cases hn : n = 0
    · subst n
      simp [b, H, a, W, firstMeanActualAverage_zero]
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : (n : ℝ) ^ θ * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
        (n : ℝ) ^ (θ - 1 / 2) := by
      rw [← Real.rpow_add hnpos]
      congr 1 <;> ring
    have hnorm : |a n| = |firstMeanActualAverage n| *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [a]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hnpos.le _)]
    have hfinish : (C * (n : ℝ) ^ θ) * |a n| = C * W n := by
      rw [hnorm]
      dsimp only [W]
      calc
        _ = C * (|firstMeanActualAverage n| *
            ((n : ℝ) ^ θ * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by ring
        _ = _ := by rw [hpow]
    by_cases hnH : n ∈ H
    · have hexp : |Real.exp (-(2 * Real.pi * (n : ℝ) / U)) - 1| ≤
          C * (n : ℝ) ^ θ := by
        calc
          _ ≤ (2 * Real.pi * (n : ℝ) / U) ^ θ :=
            abs_exp_neg_sub_one_le_rpow (by positivity) hθ (by linarith)
          _ = (2 * Real.pi / U) ^ θ * (n : ℝ) ^ θ := by
            rw [← Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi / U) hnpos.le]
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (Real.rpow_nonneg hS0.le _))
            (Real.rpow_nonneg hnpos.le _)
      dsimp only [b]
      rw [if_pos hnH, ← sub_one_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans_eq hfinish
    · have hnS : S < (n : ℝ) := by
        apply lt_of_not_ge
        intro hnS
        apply hnH
        exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn,
          (Nat.le_floor_iff hS0.le).mpr hnS⟩
      have htail : 1 ≤ C * (n : ℝ) ^ θ := by
        have hcancel : S ^ (-θ) * S ^ θ = 1 := by
          rw [← Real.rpow_add hS0]
          simp
        calc
          _ = S ^ (-θ) * S ^ θ := hcancel.symm
          _ ≤ S ^ (-θ) * (n : ℝ) ^ θ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hS0.le hnS.le hθ.le) (Real.rpow_nonneg hS0.le _)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity : 0 ≤ 2 * Real.pi / U) _))
            (Real.rpow_nonneg hnpos.le _)
      dsimp only [b]
      rw [if_neg hnH, zero_sub, abs_neg]
      calc
        _ = 1 * |a n| := (one_mul _).symm
        _ ≤ (C * (n : ℝ) ^ θ) * |a n| :=
          mul_le_mul_of_nonneg_right htail (abs_nonneg _)
        _ = _ := hfinish
  have hdiff : Summable (fun n => |b n - a n|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hpoint (hW.mul_left C)
  have hdiffnorm : Summable (fun n => ‖b n - a n‖) := by
    simpa only [Real.norm_eq_abs] using hdiff
  have hfinite : (∑' n, b n) = ∑ n ∈ H,
      Real.exp (-(2 * Real.pi * (n : ℝ) / U)) * a n := by
    rw [tsum_eq_sum (s := H) (fun n hn => by simp only [b, if_neg hn])]
    exact Finset.sum_congr rfl (fun n hn => if_pos hn)
  rw [← hfinite, ← hb.tsum_sub ha]
  calc
    _ ≤ ∑' n, |b n - a n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiffnorm
    _ ≤ ∑' n, C * W n := hdiff.tsum_le_tsum hpoint (hW.mul_left C)
    _ = C * ∑' n, W n := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (firstMean_weighted_absolute_tsum_le hH hθq) hC

/-- This is the precise complex head main term produced by completion,
with the genuine Euler constant and the original exp(-2*pi*n/U) phase. -/
theorem untwistedFirstMean_head_smoothing_euler_bound
    (hH : PrimeCubicHasseInput) {θ : ℝ} (hθ : 0 < θ) (hθq : θ < 1 / 4)
    {S U : ℝ} (hS : 1 ≤ S) (hU : 0 < U) :
    ‖(∑ n ∈ (Finset.Icc 1 ⌊S⌋₊).filter (fun n => squarefreePart n = 1),
        longExponentialWeight U n * (firstMeanActualAverage n : ℂ) /
          (Real.sqrt n : ℂ)) -
      ((SmallPrime.completeSmallPrimeEulerMean *
        largePrimeFirstMomentProduct : ℝ) : ℂ)‖ ≤
      ((2 * Real.pi / U) ^ θ + S ^ (-θ)) *
        ((smallPrimeWeightedSeriesConstant θ) ^ 2 * largePrimeAbsoluteEulerProduct θ) := by
  rw [← untwistedFirstMean_sum_eq_head_sum]
  have he : (∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
      longExponentialWeight U n * (firstMeanActualAverage n : ℂ) /
        (Real.sqrt n : ℂ)) =
      ((∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
        Real.exp (-(2 * Real.pi * (n : ℝ) / U)) *
          (firstMeanActualAverage n * (n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [nat_rpow_negative_half]
    simp only [longExponentialWeight, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← firstMeanActualAverage_dirichlet_tsum hH]
  exact untwistedFirstMean_truncated_smoothing_bound hH hθ hθq hS hU

theorem untwistedFirstMean_sharp_tail_bound
    (hH : PrimeCubicHasseInput) {θ : ℝ} (hθ : 0 < θ) (hθq : θ < 1 / 4)
    {S : ℝ} (hS : 1 ≤ S) :
    |(∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
        firstMeanActualAverage n * (n : ℝ) ^ (-(1 / 2 : ℝ))) -
      (∑' n : ℕ, firstMeanActualAverage n *
        (n : ℝ) ^ (-(1 / 2 : ℝ)))| ≤
      S ^ (-θ) * ((smallPrimeWeightedSeriesConstant θ) ^ 2 *
        largePrimeAbsoluteEulerProduct θ) := by
  let a : ℕ → ℝ := fun n => firstMeanActualAverage n *
    (n : ℝ) ^ (-(1 / 2 : ℝ))
  let H := Finset.Icc 1 ⌊S⌋₊
  let b : ℕ → ℝ := fun n => if n ∈ H then a n else 0
  let W : ℕ → ℝ := fun n => |firstMeanActualAverage n| *
    (n : ℝ) ^ (θ - 1 / 2)
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have ha : Summable a := by
    have hs := firstMean_weighted_absolute_summable hH
      (by norm_num : (0 : ℝ) < 1 / 4)
    have hn (n : ℕ) : ‖a n‖ =
        |firstMeanActualAverage n| * (n : ℝ) ^ (0 - 1 / 2 : ℝ) := by
      dsimp only [a]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      norm_num
    exact (hs.congr (fun n => (hn n).symm)).of_norm
  have hb : Summable b := summable_of_ne_finset_zero (s := H)
    (fun n hn => by simp only [b, if_neg hn])
  have hW : Summable W := firstMean_weighted_absolute_summable hH hθq
  have hW0 (n : ℕ) : 0 ≤ W n := by dsimp only [W]; positivity
  have hpoint (n : ℕ) : |b n - a n| ≤ S ^ (-θ) * W n := by
    by_cases hn : n = 0
    · subst n
      simp [b, H, a, W, firstMeanActualAverage_zero]
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    by_cases hnH : n ∈ H
    · dsimp only [b]
      rw [ite_eq_left hnH, sub_self, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hS0.le _) (hW0 n)
    have hnS : S < (n : ℝ) := by
      apply lt_of_not_ge
      intro hnS
      apply hnH
      exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn,
        (Nat.le_floor_iff hS0.le).mpr hnS⟩
    have he : (n : ℝ) ^ (-θ) * W n = |a n| := by
      dsimp only [W, a]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hnpos.le _)]
      calc
        _ = |firstMeanActualAverage n| *
            ((n : ℝ) ^ (-θ) * (n : ℝ) ^ (θ - 1 / 2)) := by ring
        _ = _ := by rw [← Real.rpow_add hnpos]; congr 1; congr 1; ring
    dsimp only [b]
    rw [ite_eq_right hnH, zero_sub, abs_neg, ← he]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hS0 hnS.le (neg_nonpos.mpr hθ.le)) (hW0 n)
  have hdiff : Summable (fun n => |b n - a n|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hpoint (hW.mul_left (S ^ (-θ)))
  have hdiffnorm : Summable (fun n => ‖b n - a n‖) := by
    simpa only [Real.norm_eq_abs] using hdiff
  have hfinite : (∑' n, b n) = ∑ n ∈ H, a n := by
    rw [tsum_eq_sum (s := H) (fun n hn => by simp only [b, if_neg hn])]
    exact Finset.sum_congr rfl (fun n hn => if_pos hn)
  rw [← hfinite, ← hb.tsum_sub ha]
  calc
    _ ≤ ∑' n, |b n - a n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiffnorm
    _ ≤ ∑' n, S ^ (-θ) * W n :=
      hdiff.tsum_le_tsum hpoint (hW.mul_left (S ^ (-θ)))
    _ = S ^ (-θ) * ∑' n, W n := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (firstMean_weighted_absolute_tsum_le hH hθq)
      (Real.rpow_nonneg hS0.le _)

theorem untwistedFirstMean_head_sharp_euler_bound
    (hH : PrimeCubicHasseInput) {θ : ℝ} (hθ : 0 < θ) (hθq : θ < 1 / 4)
    {S : ℝ} (hS : 1 ≤ S) :
    ‖(∑ n ∈ (Finset.Icc 1 ⌊S⌋₊).filter (fun n => squarefreePart n = 1),
        (firstMeanActualAverage n : ℂ) / (Real.sqrt n : ℂ)) -
      ((SmallPrime.completeSmallPrimeEulerMean *
        largePrimeFirstMomentProduct : ℝ) : ℂ)‖ ≤
      S ^ (-θ) * ((smallPrimeWeightedSeriesConstant θ) ^ 2 *
        largePrimeAbsoluteEulerProduct θ) := by
  have hfilter := untwistedFirstMean_sum_eq_head_sum
    (Finset.Icc 1 ⌊S⌋₊) (fun _ => 1)
  simp only [one_mul] at hfilter
  rw [← hfilter]
  have he : (∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
      (firstMeanActualAverage n : ℂ) / (Real.sqrt n : ℂ)) =
      ((∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
        firstMeanActualAverage n * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [nat_rpow_negative_half]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← firstMeanActualAverage_dirichlet_tsum hH]
  exact untwistedFirstMean_sharp_tail_bound hH hθ hθq hS

#print axioms untwistedFirstMean_sum_eq_head_sum
#print axioms untwistedFirstMean_truncated_smoothing_bound
#print axioms untwistedFirstMean_head_smoothing_euler_bound
#print axioms untwistedFirstMean_sharp_tail_bound
#print axioms untwistedFirstMean_head_sharp_euler_bound

end EllipticFirstMoment
