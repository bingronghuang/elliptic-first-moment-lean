import EllipticFirstMoment.LocalMeanEulerProduct

set_option autoImplicit false

/-! # Actual twisted complete local Euler means

The quadratic character is evaluated on the prime itself. At a distinct
prime the sign twist leaves the complete mean unchanged, by cancellation
of every odd coefficient mean. At the twisting prime the character kills
all positive exponents, and the good-reduction restriction leaves exactly
the density `1-1/d`. Finite averaging is exchanged with the infinite series
only after proving actual summability. Draft pending coordinated build.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def signedPrimeLocalEulerMean (p : ℕ) [Fact p.Prime] (z : ℝ) : ℝ :=
  (∑ a : ZMod p, ∑ b : ZMod p,
    ∑' n : ℕ, primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n * z ^ n *
      (1 / Real.sqrt (p : ℝ)) ^ n) / (p : ℝ) ^ 2

noncomputable def primeTwistedLocalEulerMean (p d : ℕ)
    [Fact p.Prime] [Fact d.Prime] : ℝ :=
  (∑ a : ZMod p, ∑ b : ZMod p,
    (if p = d then (cubicGood a b : ℝ) else 1) *
      ∑' n : ℕ, primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n *
        (quadraticChar (ZMod d) (p : ZMod d) : ℝ) ^ n *
          (1 / Real.sqrt (p : ℝ)) ^ n) / (p : ℝ) ^ 2

theorem primeCubic_signed_euler_summable (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) (a b : ℤ)
    {z : ℝ} (hz : z = 1 ∨ z = -1) :
    Summable (fun n : ℕ => primeCubicCoeff p a b n * z ^ n *
      (1 / Real.sqrt (p : ℝ)) ^ n) := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hsqrt : 1 < Real.sqrt (p : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hp₁
  have hx : (0 : ℝ) ≤ 1 / Real.sqrt (p : ℝ) := by positivity
  have hx₁ : 1 / Real.sqrt (p : ℝ) < 1 := (div_lt_one (by positivity)).mpr hsqrt
  have hnorm : ‖1 / Real.sqrt (p : ℝ)‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg hx]
  have hs₁ := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hs₂ := (hasSum_geometric_of_lt_one hx hx₁).summable
  have hmajor : Summable (fun n : ℕ => ((n : ℝ) + 1) *
      (1 / Real.sqrt (p : ℝ)) ^ n) := by
    convert hs₁.add hs₂ using 1
    ext n
    ring
  have hzabs : |z| = 1 := by rcases hz with rfl | rfl <;> norm_num
  apply hmajor.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, hzabs, one_pow, mul_one,
    abs_of_nonneg (pow_nonneg hx n)]
  exact mul_le_mul_of_nonneg_right (primeCubicCoeff_abs_le_succ hH hp a b n)
    (pow_nonneg hx n)

theorem primeLocalMean_signed_term_eq {p : ℕ} [Fact p.Prime] (z : ℝ) (n : ℕ) :
    covarianceLocalAverage p (fun _ _ => 1) n 0 * z ^ n *
        (1 / Real.sqrt (p : ℝ)) ^ n =
      (∑ a : ZMod p, ∑ b : ZMod p,
        primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n * z ^ n *
          (1 / Real.sqrt (p : ℝ)) ^ n) / (p : ℝ) ^ 2 := by
  rw [covarianceLocalAverage_eq_primeCubicCoeff]
  simp only [Int.cast_one, one_mul, primeCubicCoeff_zero, mul_one]
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]

theorem signedPrimeLocalEulerMean_eq_tsum (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    signedPrimeLocalEulerMean p z =
      ∑' n : ℕ, covarianceLocalAverage p (fun _ _ => 1) n 0 * z ^ n *
        (1 / Real.sqrt (p : ℝ)) ^ n := by
  have hb (a b : ZMod p) : Summable (fun n : ℕ =>
      primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n * z ^ n *
        (1 / Real.sqrt (p : ℝ)) ^ n) :=
    primeCubic_signed_euler_summable hH hp (a.val : ℤ) (b.val : ℤ) hz
  have ha (a : ZMod p) : Summable (fun n : ℕ =>
      ∑ b : ZMod p, primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n * z ^ n *
        (1 / Real.sqrt (p : ℝ)) ^ n) := summable_sum (fun b _ => hb a b)
  symm
  simp_rw [primeLocalMean_signed_term_eq]
  rw [tsum_div_const, Summable.tsum_finsetSum (fun a _ => ha a)]
  unfold signedPrimeLocalEulerMean
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact Summable.tsum_finsetSum (fun b _ => hb a b)

theorem primeLocalMean_sign_invariant {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) {z : ℝ} (hz : z = 1 ∨ z = -1) (n : ℕ) :
    covarianceLocalAverage p (fun _ _ => 1) n 0 * z ^ n =
      covarianceLocalAverage p (fun _ _ => 1) n 0 := by
  rcases hz with rfl | rfl
  · simp
  · by_cases hn : Even n
    · rw [hn.neg_one_pow, mul_one]
    · have hodd : Odd (n + 0) := by
        simpa only [add_zero] using Nat.not_even_iff_odd.mp hn
      have hzero := covarianceLocalAverage_odd (p := p) (m := n) (n := 0)
        (by omega) (fun _ _ => 1) (fun _ _ _ _ => rfl) hodd
      simp only [hzero, zero_mul]

theorem signedPrimeLocalEulerMean_eq (hH : PrimeCubicHasseInput)
    {p : ℕ} [Fact p.Prime] (hp : 3 < p) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    signedPrimeLocalEulerMean p z = primeLocalEulerMean p := by
  rw [signedPrimeLocalEulerMean_eq_tsum hH hp hz, primeLocalEulerMean_eq_tsum hH hp]
  apply tsum_congr
  intro n
  rw [primeLocalMean_sign_invariant hp hz]

theorem prime_quadraticChar_sign {p d : ℕ} [Fact p.Prime] [Fact d.Prime]
    (hpd : p ≠ d) :
    (quadraticChar (ZMod d) (p : ZMod d) : ℝ) = 1 ∨
      (quadraticChar (ZMod d) (p : ZMod d) : ℝ) = -1 := by
  have hp0 : (p : ZMod d) ≠ 0 := by
    intro hzero
    have hdiv : d ∣ p := (ZMod.natCast_eq_zero_iff p d).mp hzero
    have hdp : d = p := (Nat.prime_dvd_prime_iff_eq
      (Fact.out : d.Prime) (Fact.out : p.Prime)).mp hdiv
    exact hpd hdp.symm
  rcases quadraticChar_dichotomy hp0 with h | h
  · left
    exact_mod_cast h
  · right
    exact_mod_cast h

theorem primeTwistedLocalEulerMean_ne (hH : PrimeCubicHasseInput)
    {p d : ℕ} [Fact p.Prime] [Fact d.Prime] (hp : 3 < p) (hpd : p ≠ d) :
    primeTwistedLocalEulerMean p d = primeLocalEulerMean p := by
  have he : primeTwistedLocalEulerMean p d =
      signedPrimeLocalEulerMean p (quadraticChar (ZMod d) (p : ZMod d) : ℝ) := by
    simp only [primeTwistedLocalEulerMean, hpd, ite_false, one_mul,
      signedPrimeLocalEulerMean]
  rw [he]
  exact signedPrimeLocalEulerMean_eq hH hp (prime_quadraticChar_sign hpd)

theorem primeCubic_zero_twist_euler {p : ℕ} [Fact p.Prime] (a b : ℤ) :
    (∑' n : ℕ, primeCubicCoeff p a b n * (0 : ℝ) ^ n *
      (1 / Real.sqrt (p : ℝ)) ^ n) = 1 := by
  calc
    _ = primeCubicCoeff p a b 0 * (0 : ℝ) ^ (0 : ℕ) *
        (1 / Real.sqrt (p : ℝ)) ^ (0 : ℕ) := by
      exact tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])
    _ = 1 := by simp [primeCubicCoeff_zero]

theorem prime_good_reduction_density {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (∑ a : ZMod p, ∑ b : ZMod p, (cubicGood a b : ℝ)) / (p : ℝ) ^ 2 =
      1 - 1 / (p : ℝ) := by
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
  have hsum : (∑ a : ZMod p, ∑ b : ZMod p, (cubicGood a b : ℝ)) =
      (p : ℝ) ^ 2 - p := by
    have hsumZ := sum_cubicGood h2 h3
    rw [ZMod.card] at hsumZ
    exact_mod_cast hsumZ
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [hsum]
  field_simp [hp0]
  <;> ring

theorem primeTwistedLocalEulerMean_self {d : ℕ} [Fact d.Prime] (hd : 3 < d) :
    primeTwistedLocalEulerMean d d = 1 - 1 / (d : ℝ) := by
  have hchar : quadraticChar (ZMod d) (d : ZMod d) = 0 := by simp
  simp only [primeTwistedLocalEulerMean, if_pos rfl, hchar, Int.cast_zero,
    primeCubic_zero_twist_euler, mul_one]
  exact prime_good_reduction_density hd

#print axioms primeCubic_signed_euler_summable
#print axioms primeLocalMean_signed_term_eq
#print axioms signedPrimeLocalEulerMean_eq_tsum
#print axioms primeLocalMean_sign_invariant
#print axioms signedPrimeLocalEulerMean_eq
#print axioms prime_quadraticChar_sign
#print axioms primeTwistedLocalEulerMean_ne
#print axioms primeCubic_zero_twist_euler
#print axioms prime_good_reduction_density
#print axioms primeTwistedLocalEulerMean_self

end EllipticFirstMoment
