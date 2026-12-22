import EllipticFirstMoment.CovarianceLocalTail

set_option autoImplicit false

/-! The local factor at a prime in exactly one quadratic twist.
The actual discriminant character removes degree zero, twist symmetry
removes degree one, and the proved geometric majorant gives 64/p.
This is a local statement, not the global covariance estimate. Draft. -/

namespace EllipticFirstMoment

variable {p : ℕ} [Fact p.Prime]

def covarianceDiscriminantWeight (p : ℕ) [Fact p.Prime] (a b : ZMod p) : ℤ :=
  quadraticChar (ZMod p) (-16 * (4 * a ^ 3 + 27 * b ^ 2))

theorem covarianceDiscriminantWeight_abs_le (a b : ZMod p) :
    |(covarianceDiscriminantWeight p a b : ℝ)| ≤ 1 := by
  unfold covarianceDiscriminantWeight
  by_cases hz : -16 * (4 * a ^ 3 + 27 * b ^ 2) = 0
  · simp [hz]
  have hs : (quadraticChar (ZMod p) (-16 * (4 * a ^ 3 + 27 * b ^ 2)) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one hz
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem covarianceDiscriminantWeight_twist (a b : ZMod p) {u : ZMod p} (hu : u ≠ 0) :
    covarianceDiscriminantWeight p (u ^ 2 * a) (u ^ 3 * b) =
      covarianceDiscriminantWeight p a b := shortDiscriminantChar_twist a b hu

theorem covarianceDiscriminantAverage_zero_zero
    (hF : ringChar (ZMod p) ≠ 2) (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) :
    covarianceLocalAverage p (covarianceDiscriminantWeight p) 0 0 = 0 := by
  have hsZ : (∑ a : ZMod p, ∑ b : ZMod p, covarianceDiscriminantWeight p a b) = 0 := by
    simpa only [covarianceDiscriminantWeight] using sum_shortDiscriminantChar hF h2 h3
  have hs : (∑ a : ZMod p, ∑ b : ZMod p, (covarianceDiscriminantWeight p a b : ℝ)) = 0 := by
    exact_mod_cast hsZ
  simp only [covarianceLocalAverage, cubicLocalCoeff, localCoeff_zero, Int.cast_one,
    mul_one, hs, zero_div]

theorem covariance_local_degree_two_bound (hH : PrimeCubicHasseInput) (hp : 3 < p)
    (w : ZMod p → ZMod p → ℤ) (hw : ∀ a b, |(w a b : ℝ)| ≤ 1)
    (S : Finset (ℕ × ℕ)) (hS : ∀ i ∈ S, 2 ≤ i.1 + i.2) :
    (∑ i ∈ S, |covarianceLocalAverage p w i.1 i.2| /
      (Real.sqrt p) ^ (i.1 + i.2)) ≤ 64 / (p : ℝ) := by
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp₀
  have hs₂ : 2 ≤ Real.sqrt (p : ℝ) := Real.le_sqrt_of_sq_le
    (by norm_num; exact_mod_cast (show 4 ≤ p by omega))
  have hx₂ : 1 / Real.sqrt (p : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hs₂
  have he : (1 / Real.sqrt (p : ℝ)) ^ 2 = 1 / (p : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hp₀.le]
  calc
    _ ≤ ∑ i ∈ S, ((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1) *
        (1 / Real.sqrt (p : ℝ)) ^ (i.1 + i.2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [div_pow, one_pow, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right
        (covarianceLocalAverage_abs_le hH hp w hw i.1 i.2) (pow_nonneg hs.le _)
    _ ≤ (16 * (2 : ℝ) ^ 2) * (1 / Real.sqrt (p : ℝ)) ^ 2 :=
      covariance_degree_tail_le (by positivity) hx₂ 2 S hS
    _ = _ := by rw [he]; norm_num; ring

/-- An unrestricted finite exponent set at p|q. No cancellation estimate
is an input: both vanishing assertions and the higher terms are proved. -/
theorem covariance_discriminant_local_factor_le (hH : PrimeCubicHasseInput)
    (hp : 3 < p) (hF : ringChar (ZMod p) ≠ 2)
    (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (S : Finset (ℕ × ℕ)) :
    (∑ i ∈ S, |covarianceLocalAverage p (covarianceDiscriminantWeight p) i.1 i.2| /
      (Real.sqrt p) ^ (i.1 + i.2)) ≤ 64 / (p : ℝ) := by
  classical
  let f (i : ℕ × ℕ) : ℝ :=
    |covarianceLocalAverage p (covarianceDiscriminantWeight p) i.1 i.2| /
      (Real.sqrt p) ^ (i.1 + i.2)
  have hzero (i : ℕ × ℕ) (hi : ¬ 2 ≤ i.1 + i.2) : f i = 0 := by
    by_cases hdeg : i.1 + i.2 = 0
    · have hm : i.1 = 0 := by omega
      have hn : i.2 = 0 := by omega
      simp only [f, hm, hn, covarianceDiscriminantAverage_zero_zero hF h2 h3,
        abs_zero, zero_div]
    · have hodd : Odd (i.1 + i.2) := by
        have he : i.1 + i.2 = 1 := by omega
        rw [he]
        decide
      have hz := covarianceLocalAverage_odd (by omega : p ≠ 2)
        (covarianceDiscriminantWeight p)
        (fun _ hu a b => covarianceDiscriminantWeight_twist a b hu) hodd
      simp only [f, hz, abs_zero, zero_div]
  have heq : (∑ i ∈ S, f i) = ∑ i ∈ S.filter (fun i => 2 ≤ i.1 + i.2), f i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs with h
    · rfl
    · exact hzero i h
  change (∑ i ∈ S, f i) ≤ _
  rw [heq]
  exact covariance_local_degree_two_bound hH hp (covarianceDiscriminantWeight p)
    covarianceDiscriminantWeight_abs_le _ (fun _ hi => (Finset.mem_filter.mp hi).2)

#print axioms covarianceDiscriminantWeight
#print axioms covarianceDiscriminantWeight_abs_le
#print axioms covarianceDiscriminantWeight_twist
#print axioms covarianceDiscriminantAverage_zero_zero
#print axioms covariance_local_degree_two_bound
#print axioms covariance_discriminant_local_factor_le

end EllipticFirstMoment
