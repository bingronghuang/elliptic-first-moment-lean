import EllipticFirstMoment.FormalCoefficientBound
import EllipticFirstMoment.ExponentialTruncation
import Mathlib.Algebra.Order.Floor.Ring

/-! Exponential truncation for the actual formal coefficients on integer
models. The index zero vanishes. The real cutoff is represented by
`range (floor R + 1)`, so it includes exactly the positive integers at most
R after the zero term is removed. The comparison scale L may exceed each
individual smoothing length. This is a development draft awaiting build;
identification with the actual elliptic L-coefficients remains separate. -/

namespace EllipticFirstMoment

open scoped BigOperators

noncomputable def formalTwistedCentralCoefficient (a b : ℤ)
    (z : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((formalCoefficient0 a b n : ℂ) / (Real.sqrt n : ℂ)) * z n

theorem formalTwistedCentralCoefficient_zero (a b : ℤ) (z : ℕ → ℂ) :
    formalTwistedCentralCoefficient a b z 0 = 0 := by
  simp [formalTwistedCentralCoefficient]

theorem formalTwistedCentralCoefficient_norm_le (hH : PrimeCubicHasseInput)
    (a b : ℤ) (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) (n : ℕ) :
    ‖formalTwistedCentralCoefficient a b z n‖ ≤ (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [formalTwistedCentralCoefficient_zero]
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hs : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn₁
  have hcoeff : |formalCoefficient0 a b n| ≤ (n : ℝ) :=
    (formalCoefficient0_abs_le_divisors hH a b n).trans
      (by exact_mod_cast Nat.card_divisors_le_self n)
  unfold formalTwistedCentralCoefficient
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))]
  calc
    _ ≤ |formalCoefficient0 a b n| / Real.sqrt (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (hz n)
        (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).trans_eq (mul_one _)
    _ ≤ |formalCoefficient0 a b n| :=
      div_le_self (abs_nonneg _) hs
    _ ≤ _ := hcoeff

/-- The precise positive-index range represented by the cutoff. -/
theorem mem_formal_real_cutoff {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 0 < n) : n ∈ Finset.range (⌊R⌋₊ + 1) ↔ (n : ℝ) ≤ R := by
  rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hR]

/-- Explicit common tail bound for every integer model and every twist
whose coefficients have norm at most one. Hasse is used only through the
proved divisor bound; summability is a conclusion. -/
theorem formal_coefficient_exponential_tail_le (hH : PrimeCubicHasseInput)
    (a b : ℤ) (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    {L V R : ℝ} (hL : 0 < L) (hV : 0 < V) (hVL : V ≤ L) :
    Summable (fun n : ℕ => formalTwistedCentralCoefficient a b z n *
      (Real.exp (-(n : ℝ) / V) : ℂ)) ∧
    ‖(∑' n : ℕ, formalTwistedCentralCoefficient a b z n *
        (Real.exp (-(n : ℝ) / V) : ℂ)) -
      ∑ n ∈ Finset.range (⌊R⌋₊ + 1), formalTwistedCentralCoefficient a b z n *
        (Real.exp (-(n : ℝ) / V) : ℂ)‖ ≤
      (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L) := by
  let q : ℝ := 1 / (2 * L)
  have hq : 0 < q := by dsimp [q]; positivity
  have hα : 2 * q ≤ 1 / V := by
    have heq : 2 * q = 1 / L := by dsimp [q]; field_simp <;> ring
    rw [heq]
    exact one_div_le_one_div_of_le hV hVL
  have hc (n : ℕ) : ‖formalTwistedCentralCoefficient a b z n‖ ≤
      (1 : ℝ) * (n : ℝ) ^ (1 : ℕ) := by
    simpa using formalTwistedCentralCoefficient_norm_le hH a b z hz n
  have h := exponential_truncation_bound (formalTwistedCentralCoefficient a b z)
    (by norm_num : (0 : ℝ) ≤ 1) hq hα 1 (⌊R⌋₊ + 1) hc
  have hexp (n : ℕ) : -(1 / V) * (n : ℝ) = -(n : ℝ) / V := by ring
  simp_rw [hexp] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hM : R ≤ ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_floor_add_one R).le
  have hpow : Real.exp (-q * ((⌊R⌋₊ + 1 : ℕ) : ℝ)) ≤
      Real.exp (-R / (2 * L)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -q * R := mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr hq.le)
      _ = _ := by dsimp [q]; ring
  have hqinv : q⁻¹ = 2 * L := by dsimp [q]; simp
  simpa only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul, one_div,
    hqinv] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (le_of_lt (inv_pos.mpr hq)))
      (by positivity : (0 : ℝ) ≤ 1 + q⁻¹)

#print axioms formalTwistedCentralCoefficient
#print axioms formalTwistedCentralCoefficient_zero
#print axioms formalTwistedCentralCoefficient_norm_le
#print axioms mem_formal_real_cutoff
#print axioms formal_coefficient_exponential_tail_le

end EllipticFirstMoment
