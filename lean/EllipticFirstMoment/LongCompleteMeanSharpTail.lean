import EllipticFirstMoment.FirstMeanHeadSupport
import EllipticFirstMoment.TwistedFirstMeanEulerIdentity

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# The sharp cutoff of the actual complete first mean

Weighted absolute summability gives the direct Rankin tail of the
original finite coefficient sum. Exact vanishing outside the heads
and the proved Euler identity identify its complex main term. No
limit in a smoothing parameter or tail estimate is an input.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem primeTwistedFirstMean_sharp_tail_bound
    (hH : PrimeCubicHasseInput) {θ : ℝ} (hθ : 0 < θ) (hθq : θ < 1 / 4)
    {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) {S : ℝ} (hS : 1 ≤ S) :
    |(∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
        primeTwistedFirstMeanActualAverage d hd n * (n : ℝ) ^ (-(1 / 2 : ℝ))) -
      (∑' n : ℕ, primeTwistedFirstMeanActualAverage d hd n *
        (n : ℝ) ^ (-(1 / 2 : ℝ)))| ≤
      S ^ (-θ) * ((smallPrimeWeightedSeriesConstant θ) ^ 2 *
        largePrimeAbsoluteEulerProduct θ) := by
  let a : ℕ → ℝ := fun n => primeTwistedFirstMeanActualAverage d hd n *
    (n : ℝ) ^ (-(1 / 2 : ℝ))
  let H := Finset.Icc 1 ⌊S⌋₊
  let b : ℕ → ℝ := fun n => if n ∈ H then a n else 0
  let W : ℕ → ℝ := fun n => |primeTwistedFirstMeanActualAverage d hd n| *
    (n : ℝ) ^ (θ - 1 / 2)
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have ha : Summable a := by
    have hs := primeTwistedFirstMean_weighted_absolute_summable hH
      (by norm_num : (0 : ℝ) < 1 / 4) hd hd3
    have hn (n : ℕ) : ‖a n‖ =
        |primeTwistedFirstMeanActualAverage d hd n| * (n : ℝ) ^ (0 - 1 / 2 : ℝ) := by
      dsimp only [a]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      norm_num
    exact (hs.congr (fun n => (hn n).symm)).of_norm
  have hb : Summable b := summable_of_ne_finset_zero (s := H)
    (fun n hn => by simp only [b, if_neg hn])
  have hW : Summable W := primeTwistedFirstMean_weighted_absolute_summable hH hθq hd hd3
  have hW0 (n : ℕ) : 0 ≤ W n := by dsimp only [W]; positivity
  have hpoint (n : ℕ) : |b n - a n| ≤ S ^ (-θ) * W n := by
    by_cases hn : n = 0
    · subst n
      simp [b, H, a, W, primeTwistedFirstMeanActualAverage_zero hd hd3]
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
        _ = |primeTwistedFirstMeanActualAverage d hd n| *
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
      (primeTwistedFirstMean_weighted_absolute_tsum_le hH hθq hd hd3)
      (Real.rpow_nonneg hS0.le _)

theorem primeTwistedFirstMean_head_sharp_euler_bound
    (hH : PrimeCubicHasseInput) {θ : ℝ} (hθ : 0 < θ) (hθq : θ < 1 / 4)
    {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hd24 : d % 24 = 1)
    {S : ℝ} (hS : 1 ≤ S) :
    ‖(∑ n ∈ (Finset.Icc 1 ⌊S⌋₊).filter (fun n => squarefreePart n = 1),
        (primeTwistedFirstMeanActualAverage d hd n : ℂ) / (Real.sqrt n : ℂ)) -
      ((SmallPrime.completeSmallPrimeEulerMean *
        (letI : Fact d.Prime := ⟨hd⟩; twistedLargePrimeFirstMomentProduct d) : ℝ) : ℂ)‖ ≤
      S ^ (-θ) * ((smallPrimeWeightedSeriesConstant θ) ^ 2 *
        largePrimeAbsoluteEulerProduct θ) := by
  have hfilter := primeTwistedFirstMean_sum_eq_head_sum hd hd3
    (Finset.Icc 1 ⌊S⌋₊) (fun _ => 1)
  simp only [one_mul] at hfilter
  rw [← hfilter]
  have he : (∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
      (primeTwistedFirstMeanActualAverage d hd n : ℂ) / (Real.sqrt n : ℂ)) =
      ((∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
        primeTwistedFirstMeanActualAverage d hd n * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [nat_rpow_negative_half]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← primeTwistedFirstMeanActualAverage_dirichlet_tsum hH hd hd3 hd24]
  exact primeTwistedFirstMean_sharp_tail_bound hH hθ hθq hd hd3 hS

#print axioms primeTwistedFirstMean_sharp_tail_bound
#print axioms primeTwistedFirstMean_head_sharp_euler_bound

end EllipticFirstMoment
