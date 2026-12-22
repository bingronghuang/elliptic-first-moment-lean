import EllipticFirstMoment.CovarianceLocalCancellation
import EllipticFirstMoment.PrimeCubicCoefficientBound

set_option autoImplicit false

/-! Normalized complete local averages in cov:complete-main.
These are the actual finite-field recurrence coefficients, divided by the
size p^2 of the residue box. Their equality to the formal prime coefficients
is proved explicitly. Draft awaiting coordinated build. -/

namespace EllipticFirstMoment

variable {p : ℕ} [Fact p.Prime]

noncomputable def covarianceLocalAverage (p : ℕ) [Fact p.Prime]
    (w : ZMod p → ZMod p → ℤ) (m n : ℕ) : ℝ :=
  (∑ a : ZMod p, ∑ b : ZMod p,
    (w a b : ℝ) * ((cubicLocalCoeff a b m : ℝ) * (cubicLocalCoeff a b n : ℝ))) /
      ((p : ℝ) ^ 2 * (Real.sqrt p) ^ (m + n))

theorem covarianceLocalAverage_eq_primeCubicCoeff
    (w : ZMod p → ZMod p → ℤ) (m n : ℕ) :
    covarianceLocalAverage p w m n =
      (∑ a : ZMod p, ∑ b : ZMod p, (w a b : ℝ) *
        (primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) m *
          primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n)) / (p : ℝ) ^ 2 := by
  simp_rw [primeCubicCoeff_eq_normalized]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have he (a b : ZMod p) : (w a b : ℝ) *
      (((cubicLocalCoeff a b m : ℝ) / (Real.sqrt p) ^ m) *
        ((cubicLocalCoeff a b n : ℝ) / (Real.sqrt p) ^ n)) =
      ((w a b : ℝ) * ((cubicLocalCoeff a b m : ℝ) * (cubicLocalCoeff a b n : ℝ))) /
        (Real.sqrt p) ^ (m + n) := by
    rw [pow_add]
    ring
  simp_rw [he, ← Finset.sum_div]
  rw [div_div, mul_comm ((Real.sqrt p) ^ (m + n))]
  rfl

theorem covarianceLocalAverage_symm (w : ZMod p → ZMod p → ℤ) (m n : ℕ) :
    covarianceLocalAverage p w m n = covarianceLocalAverage p w n m := by
  simp only [covarianceLocalAverage, add_comm m n,
    mul_comm (cubicLocalCoeff _ _ m : ℝ) (cubicLocalCoeff _ _ n : ℝ)]

theorem covarianceLocalAverage_odd (hp : p ≠ 2)
    (w : ZMod p → ZMod p → ℤ)
    (hw : ∀ u : ZMod p, u ≠ 0 → ∀ a b, w (u ^ 2 * a) (u ^ 3 * b) = w a b)
    {m n : ℕ} (hmn : Odd (m + n)) : covarianceLocalAverage p w m n = 0 := by
  have hF : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hs : (∑ a : ZMod p, ∑ b : ZMod p,
      (w a b : ℝ) * ((cubicLocalCoeff a b m : ℝ) * (cubicLocalCoeff a b n : ℝ))) = 0 := by
    exact_mod_cast sum_weighted_cubicLocalCoeff_product_odd hF w hw hmn
  simp only [covarianceLocalAverage, hs, zero_div]

theorem covarianceLocalAverage_zero_zero :
    covarianceLocalAverage p (fun _ _ => 1) 0 0 = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp [covarianceLocalAverage, cubicLocalCoeff, localCoeff_zero, ZMod.card, hp, pow_two]

theorem covarianceLocalAverage_two_zero (hF : ringChar (ZMod p) ≠ 2)
    (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) :
    covarianceLocalAverage p (fun _ _ => 1) 2 0 = 0 := by
  have hs : (∑ a : ZMod p, ∑ b : ZMod p, (cubicLocalCoeff a b 2 : ℝ)) = 0 := by
    exact_mod_cast sum_cubicLocalCoeff_two hF h2 h3
  have hdiv : (∑ a : ZMod p, ∑ b : ZMod p, (cubicLocalCoeff a b 2 : ℝ)) /
      ((p : ℝ) ^ 2 * (Real.sqrt p) ^ (2 + 0 : ℕ)) = 0 := by
    rw [hs, zero_div]
  simpa only [covarianceLocalAverage, Int.cast_one, one_mul, cubicLocalCoeff,
    localCoeff_zero, Int.cast_one, mul_one] using hdiv

theorem covarianceLocalAverage_zero_two (hF : ringChar (ZMod p) ≠ 2)
    (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) :
    covarianceLocalAverage p (fun _ _ => 1) 0 2 = 0 := by
  rw [covarianceLocalAverage_symm]
  exact covarianceLocalAverage_two_zero hF h2 h3

/-- The only surviving degree-two allocation has the exact average 1-1/p.
The extra central Dirichlet weights contribute another 1/p later. -/
theorem covarianceLocalAverage_one_one (hF : ringChar (ZMod p) ≠ 2) :
    covarianceLocalAverage p (fun _ _ => 1) 1 1 = 1 - 1 / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hs : (∑ a : ZMod p, ∑ b : ZMod p, (cubicTrace a b : ℝ) ^ 2) =
      (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
    have hsZ := sum_cubicTrace_sq hF
    rw [ZMod.card] at hsZ
    exact_mod_cast hsZ
  simp only [covarianceLocalAverage, cubicLocalCoeff, localCoeff_one, Int.cast_one,
    one_mul, ← pow_two]
  rw [hs, show 1 + 1 = (2 : ℕ) by omega, Real.sq_sqrt (Nat.cast_nonneg p)]
  field_simp

theorem covarianceLocalAverage_abs_le (hH : PrimeCubicHasseInput) (hp : 3 < p)
    (w : ZMod p → ZMod p → ℤ) (hw : ∀ a b, |(w a b : ℝ)| ≤ 1) (m n : ℕ) :
    |covarianceLocalAverage p w m n| ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpoint (a b : ZMod p) :
      |(w a b : ℝ) * (primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) m *
        primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n)| ≤
          ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
    rw [abs_mul, abs_mul]
    have hc := mul_le_mul
      (primeCubicCoeff_abs_le_succ hH hp (a.val : ℤ) (b.val : ℤ) m)
      (primeCubicCoeff_abs_le_succ hH hp (a.val : ℤ) (b.val : ℤ) n)
      (abs_nonneg _) (by positivity)
    exact (mul_le_mul (hw a b) hc (by positivity) zero_le_one).trans_eq (one_mul _)
  rw [covarianceLocalAverage_eq_primeCubicCoeff, abs_div,
    abs_of_pos (pow_pos hpR 2)]
  apply (div_le_iff₀ (pow_pos hpR 2)).mpr
  calc
    _ ≤ ∑ a : ZMod p, ∑ b : ZMod p,
        |(w a b : ℝ) * (primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) m *
          primeCubicCoeff p (a.val : ℤ) (b.val : ℤ) n)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _a : ZMod p, ∑ _b : ZMod p, ((m : ℝ) + 1) * ((n : ℝ) + 1) :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hpoint a b))
    _ = _ := by simp [ZMod.card]; ring

#print axioms covarianceLocalAverage
#print axioms covarianceLocalAverage_eq_primeCubicCoeff
#print axioms covarianceLocalAverage_symm
#print axioms covarianceLocalAverage_odd
#print axioms covarianceLocalAverage_zero_zero
#print axioms covarianceLocalAverage_two_zero
#print axioms covarianceLocalAverage_zero_two
#print axioms covarianceLocalAverage_one_one
#print axioms covarianceLocalAverage_abs_le

end EllipticFirstMoment
