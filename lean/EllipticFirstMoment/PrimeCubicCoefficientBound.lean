import EllipticFirstMoment.LocalCoefficientBound
import EllipticFirstMoment.SingularCubicTrace
import EllipticFirstMoment.CubicPointCount

/-!
# Bounds for the actual short-cubic prime-power coefficients

The sole classical input is Hasse's point-count bound for nonsingular
short cubic equations over the prime fields of characteristic greater than
three. The singular case is proved by its actual quadratic-character sum.
Both branches are then attached to the existing normalized recurrence
`primeCubicCoeff`, with no assumed bound on a prime-power coefficient.
-/

namespace EllipticFirstMoment

/-- The ordinary finite-field Hasse theorem, restricted to good short
cubics at primes greater than three. `cubicProjectivePointCount` counts the
actual affine solutions and the unique point at infinity. This proposition
is an explicit upstream parameter, not a new mathematical axiom. -/
structure PrimeCubicHasseInput : Prop where
  point_count_bound : ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ a b : ZMod p,
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      |(p : ℝ) + 1 - (cubicProjectivePointCount a b : ℝ)| ≤ 2 * Real.sqrt p

private theorem prime_cubic_char_ne_two {p : ℕ} (hp : 3 < p) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

private theorem prime_cubic_two_three_ne_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  constructor
  · intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  · intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) hd
    omega

/-- Rewriting the actual point count supplies the unnormalized good trace
bound, with the exact Hasse constant two. -/
theorem cubicTrace_abs_le_hasse (hH : PrimeCubicHasseInput) {p : ℕ}
    [Fact p.Prime] (hp : 3 < p) (a b : ZMod p)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    |(cubicTrace a b : ℝ)| ≤ 2 * Real.sqrt p := by
  have heZ := cubicTrace_eq_pointCount (prime_cubic_char_ne_two hp) a b
  rw [ZMod.card] at heZ
  have he : (cubicTrace a b : ℝ) =
      (p : ℝ) + 1 - (cubicProjectivePointCount a b : ℝ) := by exact_mod_cast heZ
  rw [he]
  exact hH.point_count_bound p hp a b hΔ

/-- Singular short cubics have trace at most one before normalization; no
Hasse input is used in this statement. -/
theorem prime_cubicTrace_abs_le_one_of_singular {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (a b : ZMod p) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 = 0) :
    |(cubicTrace a b : ℝ)| ≤ 1 := by
  obtain ⟨h2, h3⟩ := prime_cubic_two_three_ne_zero hp
  exact_mod_cast cubicTrace_abs_le_one_of_singular
    (prime_cubic_char_ne_two hp) h2 h3 a b hΔ

theorem primeCubicCoeff_one_abs_le_one_of_singular {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (a b : ℤ)
    (hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 = 0) :
    |primeCubicCoeff p a b 1| ≤ 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpR
  have hs1 : 1 ≤ Real.sqrt (p : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
  rw [primeCubicCoeff_one, abs_div, abs_of_pos hs]
  apply (div_le_iff₀ hs).mpr
  simpa only [one_mul] using
    (prime_cubicTrace_abs_le_one_of_singular hp (a : ZMod p) (b : ZMod p) hΔ).trans hs1

theorem primeCubicCoeff_one_abs_le_two_of_good (hH : PrimeCubicHasseInput) {p : ℕ}
    [Fact p.Prime] (hp : 3 < p) (a b : ℤ)
    (hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0) :
    |primeCubicCoeff p a b 1| ≤ 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpR
  rw [primeCubicCoeff_one, abs_div, abs_of_pos hs]
  exact (div_le_iff₀ hs).mpr (cubicTrace_abs_le_hasse hH hp _ _ hΔ)

/-- Every singular local coefficient is bounded by one, including the
coefficient at exponent zero. -/
theorem primeCubicCoeff_abs_le_one_of_singular {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (a b : ℤ)
    (hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 = 0) (n : ℕ) :
    |primeCubicCoeff p a b n| ≤ 1 := by
  have ht : |(cubicTrace (a : ZMod p) (b : ZMod p) : ℝ) / Real.sqrt p| ≤ 1 :=
    primeCubicCoeff_one_abs_le_one_of_singular hp a b hΔ
  simpa only [primeCubicCoeff, cubicGood, if_pos hΔ, Int.cast_zero] using
    localCoeff_abs_le_one_of_good_zero ht n

/-- The desired local divisor bound for the actual prime-power coefficient
system. The only parameter assumption is Hasse's good-reduction point-count
bound; the bad branch has the stronger unconditional bound one. -/
theorem primeCubicCoeff_abs_le_succ (hH : PrimeCubicHasseInput) {p : ℕ}
    [Fact p.Prime] (hp : 3 < p) (a b : ℤ) (n : ℕ) :
    |primeCubicCoeff p a b n| ≤ (n : ℝ) + 1 := by
  by_cases hΔ : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 = 0
  · exact (primeCubicCoeff_abs_le_one_of_singular hp a b hΔ n).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
  · have ht : |(cubicTrace (a : ZMod p) (b : ZMod p) : ℝ) / Real.sqrt p| ≤ 2 :=
      primeCubicCoeff_one_abs_le_two_of_good hH hp a b hΔ
    simpa only [primeCubicCoeff, cubicGood, if_neg hΔ, Int.cast_one] using
      localCoeff_abs_le_succ ht n

#print axioms PrimeCubicHasseInput
#print axioms cubicTrace_abs_le_hasse
#print axioms prime_cubicTrace_abs_le_one_of_singular
#print axioms primeCubicCoeff_one_abs_le_one_of_singular
#print axioms primeCubicCoeff_one_abs_le_two_of_good
#print axioms primeCubicCoeff_abs_le_one_of_singular
#print axioms primeCubicCoeff_abs_le_succ

end EllipticFirstMoment
