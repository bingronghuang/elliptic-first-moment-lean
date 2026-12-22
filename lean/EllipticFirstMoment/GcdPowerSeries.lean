import EllipticFirstMoment.PowerfulSeries

/-! # Uniform p-series with a square root of a gcd

The map `n ↦ (gcd(t,n), n / gcd(t,n))` is an actual injection into the
positive divisors of `t` times the natural numbers. For an exponent
greater than one, the divisor factor is at most one. This proves the
uniform divisor-count loss without an Euler product input.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def gcdPowerWeight (t : ℕ) (u : ℝ) (n : ℕ) : ℝ :=
  (t.gcd n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-u)

theorem gcdPowerWeight_nonneg (t : ℕ) (u : ℝ) (n : ℕ) :
    0 ≤ gcdPowerWeight t u n := by
  unfold gcdPowerWeight
  positivity

noncomputable def gcdSeriesParameters {t : ℕ} (ht : 0 < t) (n : ℕ) :
    {d : ℕ // d ∈ t.divisors} × ℕ :=
  (⟨t.gcd n, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left t n, ht.ne'⟩⟩,
    n / t.gcd n)

theorem gcdSeriesParameters_injective {t : ℕ} (ht : 0 < t) :
    Function.Injective (gcdSeriesParameters ht) := by
  intro n m h
  have he := congrArg (fun dm : {d : ℕ // d ∈ t.divisors} × ℕ => dm.1.val * dm.2) h
  change t.gcd n * (n / t.gcd n) = t.gcd m * (m / t.gcd m) at he
  simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_right t n),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right t m)] using he

theorem gcdPowerWeight_le_quotient {t : ℕ} (ht : 0 < t) {u : ℝ}
    (hu : 1 ≤ u) (n : ℕ) :
    gcdPowerWeight t u n ≤ ((n / t.gcd n : ℕ) : ℝ) ^ (-u) := by
  have hd : 0 < t.gcd n := Nat.gcd_pos_of_pos_left n ht
  have hdR : (0 : ℝ) < t.gcd n := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ t.gcd n := by exact_mod_cast hd
  have he : (n : ℝ) = (t.gcd n : ℝ) * ((n / t.gcd n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right t n)).symm
  calc
    gcdPowerWeight t u n =
        (t.gcd n : ℝ) ^ ((1 / 2 : ℝ) - u) *
          ((n / t.gcd n : ℕ) : ℝ) ^ (-u) := by
      unfold gcdPowerWeight
      rw [he, Real.mul_rpow hdR.le (Nat.cast_nonneg _), ← mul_assoc,
        ← Real.rpow_add hdR]
      congr 2
    _ ≤ 1 * ((n / t.gcd n : ℕ) : ℝ) ^ (-u) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := one_mul _

theorem gcdPowerWeight_summable {t : ℕ} (ht : 0 < t) {u : ℝ} (hu : 1 < u) :
    Summable (gcdPowerWeight t u) := by
  have hd : Summable (fun _ : {d : ℕ // d ∈ t.divisors} => (1 : ℝ)) :=
    Summable.of_finite
  have hm : Summable (fun m : ℕ => (m : ℝ) ^ (-u)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hp := hd.mul_of_nonneg hm (fun _ => zero_le_one)
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hcomp := hp.comp_injective (gcdSeriesParameters_injective ht)
  apply Summable.of_nonneg_of_le (gcdPowerWeight_nonneg t u) _ hcomp
  intro n
  simpa only [Function.comp_apply, gcdSeriesParameters, one_mul] using
    gcdPowerWeight_le_quotient ht hu.le n

/-- The p-series factor depends only on `u`; all dependence on `t` is
the actual number of its positive divisors. The zero term is zero. -/
theorem gcdPowerWeight_tsum_le {t : ℕ} (ht : 0 < t) {u : ℝ} (hu : 1 < u) :
    (∑' n : ℕ, gcdPowerWeight t u n) ≤
      (t.divisors.card : ℝ) * ∑' m : ℕ, (m : ℝ) ^ (-u) := by
  have hd : Summable (fun _ : {d : ℕ // d ∈ t.divisors} => (1 : ℝ)) :=
    Summable.of_finite
  have hm : Summable (fun m : ℕ => (m : ℝ) ^ (-u)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hp := hd.mul_of_nonneg hm (fun _ => zero_le_one)
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hcomp := hp.comp_injective (gcdSeriesParameters_injective ht)
  have hpoint (n : ℕ) : gcdPowerWeight t u n ≤
      (1 : ℝ) * (((gcdSeriesParameters ht n).2 : ℕ) : ℝ) ^ (-u) := by
    simpa only [gcdSeriesParameters, one_mul] using gcdPowerWeight_le_quotient ht hu.le n
  calc
    _ ≤ ∑' n : ℕ,
        (1 : ℝ) * (((gcdSeriesParameters ht n).2 : ℕ) : ℝ) ^ (-u) :=
      (gcdPowerWeight_summable ht hu).tsum_le_tsum hpoint hcomp
    _ ≤ ∑' dm : {d : ℕ // d ∈ t.divisors} × ℕ, (1 : ℝ) * (dm.2 : ℝ) ^ (-u) :=
      tsum_comp_le_tsum_of_inj hp
        (fun dm => mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (gcdSeriesParameters_injective ht)
    _ = _ := by
      rw [← hd.tsum_mul_tsum hm hp]
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, mul_one]

#print axioms gcdSeriesParameters_injective
#print axioms gcdPowerWeight_summable
#print axioms gcdPowerWeight_tsum_le

end EllipticFirstMoment
