import EllipticFirstMoment.RawLongPeriodicBound
import EllipticFirstMoment.PolynomialDyadicSummation

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# The long periodic bound on the actual head of the first polynomial

The original coefficient at h*r and the original cutoff remain in
formalHeadPolynomialAverage. Its proved periodic decomposition uses
the literal normalized head coefficient, with period c0*rad_{>3}(h).
No new bound for a block or for a model family is introduced as an input.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem formalHeadPolynomialAverage_long_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hLS : GallagherHybridLargeSieveInput) (hOLS : GallagherOrdinaryLargeSieveInput)
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ Y P J : ℝ, 1 ≤ Y → 0 < P → 1 ≤ J → J ≤ Y →
      ∀ h : ℕ, 0 < h → ∀ N : ℕ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r) →
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      let c := formalCoefficientPeriodNat h
      ‖formalHeadPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α h R‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * Y * P) ^ η * rawLongPeriodicError c Y P J := by
  obtain ⟨U, C, hC, hbound⟩ := raw_formal_long_periodic_bound poisson hMS hLS hOLS 0 hη
  refine ⟨U, C, hC, ?_⟩
  intro w Y P J hY hP hJ hJY h hh N α hα R hR hRP
  dsimp only
  let c₁ := ∏ p ∈ h.primeFactors.filter (fun p => 3 < p), p
  have hc₁sf : Squarefree c₁ := formalCoefficientPeriod_high_product_squarefree h
  have hc₁6 : c₁.Coprime 6 := formalCoefficientPeriod_high_product_coprime_six h
  have hc₁pos : 0 < c₁ := Nat.pos_of_ne_zero hc₁sf.ne_zero
  have h2 : Nat.Coprime 2 c₁ := (hc₁6.of_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 : Nat.Coprime 3 c₁ := (hc₁6.of_dvd_right (by decide : 3 ∣ 6)).symm
  have hcop : (2 ^ 7 * 3 ^ 7 : ℕ).Coprime c₁ := (h2.pow_left 7).mul_left (h3.pow_left 7)
  have hRfull : ∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ (formalCoefficientPeriodNat h).Coprime r :=
    fun r hr => ⟨(hR r hr).1, (hR r hr).2.1, (hR r hr).2.2.1,
      formalCoefficientPeriodNat_coprime (hR r hr).2.2.2 (hR r hr).2.2.1⟩
  have hb := hbound w Y P J hY hP hJ hJY (formalCoefficientPeriodNat h) c₁
    rfl hc₁pos hcop hc₁sf (formalHeadResidueWeight h)
    (formalHeadResidueWeight_norm_le_one hH hh) R hRfull hRP 1 (by norm_num)
    (firstSquarefreeCoefficient N α h)
    (fun r _ => by simpa only [pow_zero, mul_one] using firstSquarefreeCoefficient_norm_le N α hα h r)
  have hscalar : ‖((h.divisors.card : ℝ) : ℂ) / (Real.sqrt h : ℂ)‖ =
      (h.divisors.card : ℝ) / Real.sqrt h := by
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg h.divisors.card : (0 : ℝ) ≤ (h.divisors.card : ℝ)),
      abs_of_nonneg (Real.sqrt_nonneg (h : ℝ))]
  rw [formalHeadPolynomialAverage_eq_periodic w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) N α hh R
    (fun r hr => (hR r hr).2.2.2), norm_mul, hscalar]
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ (h.divisors.card : ℝ) / Real.sqrt h by positivity)
  exact hm.trans_eq (by ring)

#print axioms formalHeadPolynomialAverage_long_bound

end EllipticFirstMoment
