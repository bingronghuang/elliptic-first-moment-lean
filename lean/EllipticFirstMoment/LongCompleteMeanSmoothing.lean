import EllipticFirstMoment.FirstMeanHeadSupport
import EllipticFirstMoment.TwistedFirstMeanEulerIdentity
import EllipticFirstMoment.LongExponentialTruncation

set_option autoImplicit false

/-!
# Removing the original exponential weight from the actual complete mean

The small-head main term is compared with the full, already identified
Euler constant. The two errors are (2*pi/U)^theta and S^(-theta), uniformly
in the prime twist, for 0<theta<1/4. Weighted absolute summability and
the exact non-head vanishing supply all infinite-sum justifications.
Source awaiting root-controlled compilation and independent review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem abs_exp_neg_sub_one_le_rpow {x θ : ℝ}
    (hx : 0 ≤ x) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    |Real.exp (-x) - 1| ≤ x ^ θ := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  by_cases hx0 : x = 0
  · simp [hx0, Real.zero_rpow hθ.ne']
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  by_cases hx1 : x ≤ 1
  · have hexp := Real.add_one_le_exp (-x)
    have hr : x ≤ x ^ θ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hθ1
    linarith
  · have hr : 1 ≤ x ^ θ := Real.one_le_rpow (le_of_not_ge hx1) hθ.le
    have hexp := (Real.exp_pos (-x)).le
    linarith

/-- The real truncated complete mean, with its actual exponential phase,
is uniformly close to the genuine Dirichlet sum. -/
theorem primeTwistedFirstMean_truncated_smoothing_bound
    (hH : PrimeCubicHasseInput) {θ : ℝ} (hθ : 0 < θ) (hθq : θ < 1 / 4)
    {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) {S U : ℝ} (hS : 1 ≤ S) (hU : 0 < U) :
    |(∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
        Real.exp (-(2 * Real.pi * (n : ℝ) / U)) *
          (primeTwistedFirstMeanActualAverage d hd n * (n : ℝ) ^ (-(1 / 2 : ℝ)))) -
      (∑' n : ℕ, primeTwistedFirstMeanActualAverage d hd n *
        (n : ℝ) ^ (-(1 / 2 : ℝ)))| ≤
      ((2 * Real.pi / U) ^ θ + S ^ (-θ)) *
        ((smallPrimeWeightedSeriesConstant θ) ^ 2 * largePrimeAbsoluteEulerProduct θ) := by
  let a : ℕ → ℝ := fun n => primeTwistedFirstMeanActualAverage d hd n *
    (n : ℝ) ^ (-(1 / 2 : ℝ))
  let H := Finset.Icc 1 ⌊S⌋₊
  let b : ℕ → ℝ := fun n => if n ∈ H then
    Real.exp (-(2 * Real.pi * (n : ℝ) / U)) * a n else 0
  let W : ℕ → ℝ := fun n => |primeTwistedFirstMeanActualAverage d hd n| *
    (n : ℝ) ^ (θ - 1 / 2)
  let C : ℝ := (2 * Real.pi / U) ^ θ + S ^ (-θ)
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hC : 0 ≤ C := by dsimp [C]; positivity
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
  have hpoint (n : ℕ) : |b n - a n| ≤ C * W n := by
    by_cases hn : n = 0
    · subst n
      simp [b, H, a, W, primeTwistedFirstMeanActualAverage_zero hd hd3]
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : (n : ℝ) ^ θ * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
        (n : ℝ) ^ (θ - 1 / 2) := by
      rw [← Real.rpow_add hnpos]
      congr 1 <;> ring
    have hnorm : |a n| = |primeTwistedFirstMeanActualAverage d hd n| *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [a]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hnpos.le _)]
    have hfinish : (C * (n : ℝ) ^ θ) * |a n| = C * W n := by
      rw [hnorm]
      dsimp only [W]
      calc
        _ = C * (|primeTwistedFirstMeanActualAverage d hd n| *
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
      (primeTwistedFirstMean_weighted_absolute_tsum_le hH hθq hd hd3) hC

/-- This is the precise complex head main term produced by completion,
with the genuine Euler constant and the original exp(-2*pi*n/U) phase. -/
theorem primeTwistedFirstMean_head_smoothing_euler_bound
    (hH : PrimeCubicHasseInput) {θ : ℝ} (hθ : 0 < θ) (hθq : θ < 1 / 4)
    {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hd24 : d % 24 = 1)
    {S U : ℝ} (hS : 1 ≤ S) (hU : 0 < U) :
    ‖(∑ n ∈ (Finset.Icc 1 ⌊S⌋₊).filter (fun n => squarefreePart n = 1),
        longExponentialWeight U n * (primeTwistedFirstMeanActualAverage d hd n : ℂ) /
          (Real.sqrt n : ℂ)) -
      ((SmallPrime.completeSmallPrimeEulerMean *
        (letI : Fact d.Prime := ⟨hd⟩; twistedLargePrimeFirstMomentProduct d) : ℝ) : ℂ)‖ ≤
      ((2 * Real.pi / U) ^ θ + S ^ (-θ)) *
        ((smallPrimeWeightedSeriesConstant θ) ^ 2 * largePrimeAbsoluteEulerProduct θ) := by
  rw [← primeTwistedFirstMean_sum_eq_head_sum hd hd3]
  have he : (∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
      longExponentialWeight U n * (primeTwistedFirstMeanActualAverage d hd n : ℂ) /
        (Real.sqrt n : ℂ)) =
      ((∑ n ∈ Finset.Icc 1 ⌊S⌋₊,
        Real.exp (-(2 * Real.pi * (n : ℝ) / U)) *
          (primeTwistedFirstMeanActualAverage d hd n * (n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [nat_rpow_negative_half]
    simp only [longExponentialWeight, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← primeTwistedFirstMeanActualAverage_dirichlet_tsum hH hd hd3 hd24]
  exact primeTwistedFirstMean_truncated_smoothing_bound hH hθ hθq hd hd3 hS hU

#print axioms abs_exp_neg_sub_one_le_rpow
#print axioms primeTwistedFirstMean_truncated_smoothing_bound
#print axioms primeTwistedFirstMean_head_smoothing_euler_bound

end EllipticFirstMoment
