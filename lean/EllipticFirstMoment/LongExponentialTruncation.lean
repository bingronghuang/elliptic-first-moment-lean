import EllipticFirstMoment.LongTwistPolynomialReindex
import EllipticFirstMoment.ActualRawTwistAFE
import EllipticFirstMoment.HeightExponentialTruncation

set_option autoImplicit false

/-!
# Truncating the original unsigned raw twisted mean

The original factor exp(-2*pi*n/U) is placed in the allowed polynomial
coefficient phase. The genuine uniform coefficient tail is averaged over
the same integer lattice with the same discriminant mask. The result is
for rawTwistFormalMean itself, including its one small-prime kappa factor.
Source awaiting root-controlled compilation and independent review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def longExponentialWeight (U : ℝ) (n : ℕ) : ℂ :=
  (Real.exp (-(2 * Real.pi * (n : ℝ) / U)) : ℂ)

theorem longExponentialWeight_norm_le {U : ℝ} (hU : 0 < U) (n : ℕ) :
    ‖longExponentialWeight U n‖ ≤ 1 := by
  rw [longExponentialWeight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem formal_exponential_polynomial_eq_range (a b : ℤ) (d N : ℕ) (U : ℝ) :
    formalWeightedPolynomial a b N (twistCoefficientPhase d (longExponentialWeight U)) =
      ∑ n ∈ Finset.range (N + 1),
        formalTwistedCentralCoefficient a b (fun n => (jacobiSym (n : ℤ) d : ℂ)) n *
          longExponentialWeight U n := by
  have hsum : (∑ n ∈ Finset.Icc 1 N,
      formalTwistedCentralCoefficient a b (fun n => (jacobiSym (n : ℤ) d : ℂ)) n *
        longExponentialWeight U n) =
      ∑ n ∈ Finset.range (N + 1),
        formalTwistedCentralCoefficient a b (fun n => (jacobiSym (n : ℤ) d : ℂ)) n *
          longExponentialWeight U n := by
    apply Finset.sum_subset
    · intro n hn
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
    · intro n hn hnot
      have hn0 : n = 0 := by
        have hnN := Finset.mem_range.mp hn
        simp only [Finset.mem_Icc] at hnot
        omega
      subst n
      rw [formalTwistedCentralCoefficient_zero, zero_mul]
  rw [← hsum, formalWeightedPolynomial]
  apply Finset.sum_congr rfl
  intro n hn
  dsimp only [twistCoefficientPhase, formalTwistedCentralCoefficient]
  ring

/-- The exact 2*pi normalization is converted to the existing exponential
tail theorem at V=U/(2*pi), with common comparison length L=U. -/
theorem formalSmoothedPolynomial_prime_truncation_le
    (hH : PrimeCubicHasseInput) (a b : ℤ) (d : ℕ) {U : ℝ} (hU : 0 < U) (R : ℝ) :
    ‖formalSmoothedPolynomial a b (fun n => (jacobiSym (n : ℤ) d : ℂ)) U -
      formalWeightedPolynomial a b ⌊R⌋₊
        (twistCoefficientPhase d (longExponentialWeight U))‖ ≤
      (2 * U) * Real.exp (-R / (2 * U)) * (1 + 2 * U) := by
  have hχ (n : ℕ) : ‖(jacobiSym (n : ℤ) d : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
  have hV : 0 < U / (2 * Real.pi) := by positivity
  have hVU : U / (2 * Real.pi) ≤ U := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    have := Real.pi_gt_three
    nlinarith
  have he (n : ℕ) : -(n : ℝ) / (U / (2 * Real.pi)) =
      -(2 * Real.pi * (n : ℝ) / U) := by field_simp <;> ring
  have ht := (formal_coefficient_exponential_tail_le hH a b
    (fun n => (jacobiSym (n : ℤ) d : ℂ)) hχ hU hV hVU (R := R)).2
  simp_rw [he] at ht
  rw [formal_exponential_polynomial_eq_range]
  exact ht

/-- A uniform pointwise truncation remains uniform after the original
masked lattice average. No compact support or positivity of w is needed. -/
theorem rawTwistFormalMean_truncation_le
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    {Y U : ℝ} (hY : 1 ≤ Y) (hU : 0 < U) (d : ℕ) (R : ℝ) :
    ‖rawTwistFormalMean w Y d U /
        ((Y ^ (1 / 3 : ℝ) * Real.sqrt Y : ℝ) : ℂ) -
      primeTwistedPolynomialAverage w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y)
        d ⌊R⌋₊ (longExponentialWeight U)‖ ≤
      144 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((2 * U) * Real.exp (-R / (2 * U)) * (1 + 2 * U)) := by
  let A := Y ^ (1 / 3 : ℝ)
  let B := Real.sqrt Y
  let T := (2 * U) * Real.exp (-R / (2 * U)) * (1 + 2 * U)
  let P : ℤ × ℤ → ℂ := fun z =>
    if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2) then
      formalWeightedPolynomial z.1 z.2 ⌊R⌋₊
        (twistCoefficientPhase d (longExponentialWeight U)) else 0
  let F : ℤ × ℤ → ℂ := fun z =>
    if ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2) then
      formalSmoothedPolynomial z.1 z.2 (fun n => (jacobiSym (n : ℤ) d : ℂ)) U else 0
  have hA : 1 ≤ A := Real.one_le_rpow hY (by norm_num)
  have hB : 1 ≤ B := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hY
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hdiff (z : ℤ × ℤ) : ‖F z - P z‖ ≤ T := by
    dsimp only [F, P]
    by_cases hg : ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2)
    · simp only [if_pos hg]
      exact formalSmoothedPolynomial_prime_truncation_le hH z.1 z.2 d hU R
    · simpa only [if_neg hg, sub_self, norm_zero] using hT
  have hp : Summable (fun z : ℤ × ℤ => w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) * P z) := by
    have hs := formalWeightedPolynomial_lattice_summable hH w A B hA0 hB0
      ⌊R⌋₊ (twistCoefficientPhase d (longExponentialWeight U))
    refine (hs.indicator
      {z : ℤ × ℤ | ¬ (d : ℤ) ∣ -16 * (4 * z.1 ^ 3 + 27 * z.2 ^ 2)}).congr ?_
    intro z
    simp only [Set.indicator_apply, Set.mem_setOf_eq, P, mul_ite, mul_zero]
  have hdiffs : Summable (fun z : ℤ × ℤ =>
      w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) * (F z - P z)) :=
    (schwartz_model_product_norm_summable w A B hA0 hB0 (fun z => F z - P z) hdiff).of_norm
  have hf : Summable (fun z : ℤ × ℤ => w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) * F z) := by
    convert hdiffs.add hp using 1
    funext z
    ring
  rw [rawTwistFormalMean_eq_lattice, primeTwistedPolynomialAverage, ← sub_div,
    ← hf.tsum_sub hp]
  have he : (∑' z : ℤ × ℤ, (w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) * F z -
      w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) * P z)) =
      ∑' z : ℤ × ℤ, w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) * (F z - P z) :=
    tsum_congr (fun z => by ring)
  change ‖(∑' z : ℤ × ℤ, (w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) * F z -
    w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) * P z)) / ((A * B : ℝ) : ℂ)‖ ≤ _
  rw [he]
  exact sampled_schwartz_bounded_average_norm_le w hA hB (fun z => F z - P z) hT hdiff

#print axioms longExponentialWeight
#print axioms longExponentialWeight_norm_le
#print axioms formal_exponential_polynomial_eq_range
#print axioms formalSmoothedPolynomial_prime_truncation_le
#print axioms rawTwistFormalMean_truncation_le

end EllipticFirstMoment
