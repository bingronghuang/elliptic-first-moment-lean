import EllipticFirstMoment.LocalEulerAnalytic
import EllipticFirstMoment.CovarianceLocalTail
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false

/-! # The actual complete local Euler mean in the long first moment

The mean is defined by averaging the convergent local Euler series over
all pairs in `ZMod p`. Positivity comes from the genuine local factors.
The zeroth coefficient is one; the first, second and third vanish.
The existing explicit degree-four tail then gives `|A_p-1| ≤ 256/p²`.
The only external premise is the already named prime Hasse input.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def primeLocalEulerMean (p : ℕ) [Fact p.Prime] : ℝ :=
  (∑ a : ZMod p, ∑ b : ZMod p,
    ∑' n : ℕ, primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n *
      (1 / Real.sqrt (p : ℝ)) ^ n) / (p : ℝ) ^ 2

theorem primeLocalMean_term_eq {p : ℕ} [Fact p.Prime] (n : ℕ) :
    covarianceLocalAverage p (fun _ _ => 1) n 0 * (1 / Real.sqrt (p : ℝ)) ^ n =
      (∑ a : ZMod p, ∑ b : ZMod p,
        primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n *
          (1 / Real.sqrt (p : ℝ)) ^ n) / (p : ℝ) ^ 2 := by
  rw [covarianceLocalAverage_eq_primeCubicCoeff]
  simp only [Int.cast_one, one_mul, primeCubicCoeff_zero, mul_one]
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]

theorem primeLocalMean_summable (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Summable (fun n : ℕ => covarianceLocalAverage p (fun _ _ => 1) n 0 *
      (1 / Real.sqrt (p : ℝ)) ^ n) := by
  have hb (a b : ZMod p) : Summable (fun n : ℕ =>
      primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n * (1 / Real.sqrt (p : ℝ)) ^ n) :=
    (primeCubic_local_euler_positive hH hp (a.val : ℤ) (b.val : ℤ)).1
  have ha (a : ZMod p) : Summable (fun n : ℕ =>
      ∑ b : ZMod p, primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n *
        (1 / Real.sqrt (p : ℝ)) ^ n) := summable_sum (fun b _ => hb a b)
  have hall : Summable (fun n : ℕ =>
      (∑ a : ZMod p, ∑ b : ZMod p,
        primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n *
          (1 / Real.sqrt (p : ℝ)) ^ n) / (p : ℝ) ^ 2) :=
    (summable_sum (fun a _ => ha a)).div_const ((p : ℝ) ^ 2)
  simpa only [← primeLocalMean_term_eq] using hall

/-- The complete mean and the coefficientwise sum are equal because each
local series is actually summable before exchanging the finite averages. -/
theorem primeLocalEulerMean_eq_tsum (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    primeLocalEulerMean p =
      ∑' n : ℕ, covarianceLocalAverage p (fun _ _ => 1) n 0 *
        (1 / Real.sqrt (p : ℝ)) ^ n := by
  have hb (a b : ZMod p) : Summable (fun n : ℕ =>
      primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n * (1 / Real.sqrt (p : ℝ)) ^ n) :=
    (primeCubic_local_euler_positive hH hp (a.val : ℤ) (b.val : ℤ)).1
  have ha (a : ZMod p) : Summable (fun n : ℕ =>
      ∑ b : ZMod p, primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n *
        (1 / Real.sqrt (p : ℝ)) ^ n) := summable_sum (fun b _ => hb a b)
  symm
  simp_rw [primeLocalMean_term_eq]
  rw [tsum_div_const, Summable.tsum_finsetSum (fun a _ => ha a)]
  unfold primeLocalEulerMean
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact Summable.tsum_finsetSum (fun b _ => hb a b)

theorem primeLocalEulerMean_pos (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) : 0 < primeLocalEulerMean p := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold primeLocalEulerMean
  apply div_pos _ (pow_pos hpR 2)
  exact Finset.sum_pos
    (fun a _ => Finset.sum_pos
      (fun b _ => (primeCubic_local_euler_positive hH hp (a.val : ℤ) (b.val : ℤ)).2)
      Finset.univ_nonempty) Finset.univ_nonempty

theorem primeLocalMean_low_degrees {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {n : ℕ} (hn : n < 4) :
    covarianceLocalAverage p (fun _ _ => 1) n 0 = if n = 0 then 1 else 0 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) hd
    omega
  interval_cases n
  · simpa using (covarianceLocalAverage_zero_zero (p := p))
  · simpa using covarianceLocalAverage_odd (p := p) (m := 1) (n := 0) (by omega) (fun _ _ => 1)
      (fun _ _ _ _ => rfl) (by decide : Odd (1 + 0))
  · simpa using covarianceLocalAverage_two_zero hF h2 h3
  · simpa using covarianceLocalAverage_odd (p := p) (m := 3) (n := 0) (by omega) (fun _ _ => 1)
      (fun _ _ _ _ => rfl) (by decide : Odd (3 + 0))

/-- The actual one-index tail embeds in the proved covariance tail along
`n ↦ (n+4,0)`. No cancellation or average estimate is assumed here. -/
theorem primeLocalMean_tail_finite_le (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) (S : Finset ℕ) :
    (∑ n ∈ S, |covarianceLocalAverage p (fun _ _ => 1) (n + 4) 0 *
      (1 / Real.sqrt (p : ℝ)) ^ (n + 4)|) ≤ 256 / (p : ℝ) ^ 2 := by
  let T := S.image (fun n => (n + 4, (0 : ℕ)))
  have hT : ∀ i ∈ T, 4 ≤ i.1 + i.2 := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    omega
  have hbound := covariance_local_degree_four_bound hH hp (fun _ _ => 1)
    (fun _ _ => by norm_num) T hT
  have he : (∑ i ∈ T, |covarianceLocalAverage p (fun _ _ => 1) i.1 i.2| /
      (Real.sqrt p) ^ (i.1 + i.2)) =
      ∑ n ∈ S, |covarianceLocalAverage p (fun _ _ => 1) (n + 4) 0 *
        (1 / Real.sqrt (p : ℝ)) ^ (n + 4)| := by
    dsimp only [T]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro n _
      simp only [add_zero, abs_mul]
      rw [abs_of_nonneg (by positivity :
        0 ≤ (1 / Real.sqrt (p : ℝ)) ^ (n + 4))]
      simp only [div_pow, one_pow]
      ring
    · intro n hn m hm hnm
      have h := congrArg Prod.fst hnm
      dsimp only at h
      omega
  rwa [he] at hbound

theorem primeLocalEulerMean_sub_one_eq_tail (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    primeLocalEulerMean p - 1 =
      ∑' n : ℕ, covarianceLocalAverage p (fun _ _ => 1) (n + 4) 0 *
        (1 / Real.sqrt (p : ℝ)) ^ (n + 4) := by
  have hinit : (∑ n ∈ Finset.range 4,
      covarianceLocalAverage p (fun _ _ => 1) n 0 * (1 / Real.sqrt (p : ℝ)) ^ n) = 1 := by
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
  have hsum := (primeLocalMean_summable hH hp).sum_add_tsum_nat_add 4
  rw [hinit, ← primeLocalEulerMean_eq_tsum hH hp] at hsum
  linarith

/-- The first-moment local factor has a uniform summable error. This is
the actual finite-field Euler mean appearing in `lf:constant`. -/
theorem primeLocalEulerMean_sub_one_abs_le (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    |primeLocalEulerMean p - 1| ≤ 256 / (p : ℝ) ^ 2 := by
  let f : ℕ → ℝ := fun n => covarianceLocalAverage p (fun _ _ => 1) (n + 4) 0 *
    (1 / Real.sqrt (p : ℝ)) ^ (n + 4)
  have hfinite : ∀ S : Finset ℕ, (∑ n ∈ S, |f n|) ≤ 256 / (p : ℝ) ^ 2 :=
    primeLocalMean_tail_finite_le hH hp
  have hnorm : Summable (fun n : ℕ => ‖f n‖) := by
    simpa only [Real.norm_eq_abs] using
      summable_of_sum_le (fun n => abs_nonneg (f n)) hfinite
  have hbound : (∑' n : ℕ, |f n|) ≤ 256 / (p : ℝ) ^ 2 :=
    Real.tsum_le_of_sum_le (fun n => abs_nonneg (f n)) hfinite
  rw [primeLocalEulerMean_sub_one_eq_tail hH hp]
  exact (show |∑' n : ℕ, f n| ≤ ∑' n : ℕ, |f n| by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm).trans hbound

#print axioms primeLocalMean_term_eq
#print axioms primeLocalMean_summable
#print axioms primeLocalEulerMean_eq_tsum
#print axioms primeLocalEulerMean_pos
#print axioms primeLocalMean_low_degrees
#print axioms primeLocalMean_tail_finite_le
#print axioms primeLocalEulerMean_sub_one_eq_tail
#print axioms primeLocalEulerMean_sub_one_abs_le

end EllipticFirstMoment
