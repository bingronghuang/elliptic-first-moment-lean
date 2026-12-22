import EllipticFirstMoment.FirstMeanWeightedSummability
import EllipticFirstMoment.TwistedLocalMeanEuler

set_option autoImplicit false

/-! # Actual prime-twisted first coefficient means

The average is the existing complete covariance average at indices
`(n,1,1,d)`, multiplied by the actual Jacobi character of n. Its residue
formula retains the small-prime kappa mask in `formalCoefficient0` and
the actual condition that d does not divide the discriminant. CRT proves
the coefficient identity; it is not an input. Only d > 3 and primality
are needed here. The congruence d = 1 modulo 24 is not needed until the
twisted Euler constant is compared with the untwisted one.

The uniform weighted summability statements use the already named Hasse
input, through the untwisted weighted bounds. No Hasse input is needed
for the finite-average identity. Development draft awaiting coordinated
compilation; no certification claim is made by this file.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

def primeTwistedFirstMeanPrimeSupport (d n : ℕ) : Finset ℕ :=
  insert d (firstMeanPrimeSupport n)

theorem primeTwistedFirstMeanPrimeSupport_prime {d : ℕ} (hd : d.Prime)
    (n p : ℕ) (hp : p ∈ primeTwistedFirstMeanPrimeSupport d n) : p.Prime := by
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact hd
  · exact firstMeanPrimeSupport_prime n p hp

theorem primeTwistedFirstMeanPrimeSupport_gt_three {d : ℕ} (hd3 : 3 < d)
    (n p : ℕ) (hp : p ∈ primeTwistedFirstMeanPrimeSupport d n) : 3 < p := by
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact hd3
  · exact firstMeanPrimeSupport_gt_three n p hp

/-- This is an average of the actual masked coefficients and the actual
discriminant restriction, rather than a definition by local factors. -/
noncomputable def primeTwistedFirstMeanActualAverage (d : ℕ) (hd : d.Prime)
    (n : ℕ) : ℝ :=
  (jacobiSym (n : ℤ) d : ℝ) *
    covarianceActualCompleteAverage (primeTwistedFirstMeanPrimeSupport d n)
      (primeTwistedFirstMeanPrimeSupport_prime hd n) n 1 1 d

theorem int_gcd_prime_eq_one_iff_not_dvd {d : ℕ} (hd : d.Prime) (x : ℤ) :
    x.gcd (d : ℤ) = 1 ↔ ¬ (d : ℤ) ∣ x := by
  rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm,
    ← Nat.coprime_iff_gcd_eq_one, hd.coprime_iff_not_dvd, Int.ofNat_dvd_left]

/-- The character is constant in the residue variables, and the second
covariance coefficient at index one removes no additional kappa factor. -/
theorem primeTwistedFirstMeanActualAverage_eq_residue_sum {d : ℕ}
    (hd : d.Prime) (n : ℕ) :
    let P := primeTwistedFirstMeanPrimeSupport d n
    letI : NeZero (∏ i : Option ↥P, covarianceCRTModulus P i) :=
      ⟨covarianceCRTProduct_ne_zero P (primeTwistedFirstMeanPrimeSupport_prime hd n)⟩
    primeTwistedFirstMeanActualAverage d hd n =
      (∑ a : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i),
        ∑ b : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i),
          (jacobiSym (n : ℤ) d : ℝ) * formalCoefficient0 a.val b.val n *
            (if ¬ (d : ℤ) ∣ -16 * (4 * (a.val : ℤ) ^ 3 + 27 * (b.val : ℤ) ^ 2)
              then 1 else 0)) /
        ((∏ i : Option ↥P, covarianceCRTModulus P i : ℕ) : ℝ) ^ 2 := by
  dsimp only
  unfold primeTwistedFirstMeanActualAverage covarianceActualCompleteAverage
  rw [← mul_div_assoc]
  congr 1
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [formalCoefficient0_mul_index_one]
  simp only [jacobiSym.one_right, Int.cast_one, one_mul,
    int_gcd_prime_eq_one_iff_not_dvd hd]
  ring

/-- At a prime absent from n, the added good-reduction condition
contributes exactly its complete density. The fixed small-prime average
is the one already present in the actual untwisted mean. -/
theorem primeTwistedFirstMean_good_complete_eq {d n : ℕ} (hd : d.Prime)
    (hd3 : 3 < d) (hn : n ≠ 0) (hdn : ¬ d ∣ n) :
    covarianceActualCompleteAverage (primeTwistedFirstMeanPrimeSupport d n)
      (primeTwistedFirstMeanPrimeSupport_prime hd n) n 1 1 d =
        (1 - 1 / (d : ℝ)) * firstMeanActualAverage n := by
  let P := primeTwistedFirstMeanPrimeSupport d n
  let hp := primeTwistedFirstMeanPrimeSupport_prime hd n
  have hp3 : ∀ p ∈ P, 3 < p := primeTwistedFirstMeanPrimeSupport_gt_three hd3 n
  have hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P := by
    intro p hpn hp3
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpn, hp3⟩)
  have hdP : d.primeFactors ⊆ P := by
    intro p hp
    have hpd : p = d := (Nat.prime_dvd_prime_iff_eq
      (Nat.prime_of_mem_primeFactors hp) hd).mp (Nat.dvd_of_mem_primeFactors hp)
    subst p
    exact Finset.mem_insert_self _ _
  have hdS : d ∉ firstMeanPrimeSupport n := by
    intro h
    exact hdn (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  have hnd : n.factorization d = 0 := Nat.factorization_eq_zero_of_not_dvd hdn
  have hcrt := covariance_actual_complete_average_eq hn (by decide : (1 : ℕ) ≠ 0)
    (by simp : Squarefree (1 : ℕ)) hd.squarefree P hp hp3 hnP
    (by simp) (by simp) hdP
  change covarianceActualCompleteAverage P hp n 1 1 d = _
  rw [hcrt]
  simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
  change smallPrimeFirstLocalAverage (n.factorization 2) (n.factorization 3) *
      (∏ p : ↥P,
        letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
        covarianceActualPrimeAverage p.val 1 d (n.factorization p.val, 0)) = _
  have hprod :
      (∏ p : ↥P,
        letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
        covarianceActualPrimeAverage p.val 1 d (n.factorization p.val, 0)) =
        (1 - 1 / (d : ℝ)) *
          ∏ p ∈ firstMeanPrimeSupport n, firstMeanPrimeFactor p (n.factorization p) := by
    calc
      _ = ∏ p ∈ P, if p = d then (1 - 1 / (d : ℝ))
          else firstMeanPrimeFactor p (n.factorization p) := by
        rw [← Finset.prod_coe_sort P (fun p => if p = d then (1 - 1 / (d : ℝ))
          else firstMeanPrimeFactor p (n.factorization p))]
        apply Finset.prod_congr rfl
        intro p _
        letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
        by_cases hpd : p.val = d
        · have hzero : n.factorization p.val = 0 := by rw [hpd]; exact hnd
          have hdiv : p.val ∣ d := by simpa only [hpd] using (dvd_refl d)
          rw [if_pos hpd, hzero,
            covarianceActualPrimeAverage_common_zero_zero 1 d
              (hp p.val p.property).not_dvd_one hdiv,
            prime_good_reduction_density (hp3 p.val p.property), hpd]
        · have hnot : ¬ p.val ∣ d := fun hdiv => hpd
            ((Nat.prime_dvd_prime_iff_eq (hp p.val p.property) hd).mp hdiv)
          rw [if_neg hpd, covarianceActualPrimeAverage_unramified 1 d _
            (hp p.val p.property).not_dvd_one hnot, firstMeanPrimeFactor_eq]
      _ = _ := by
        change (∏ p ∈ insert d (firstMeanPrimeSupport n),
          if p = d then (1 - 1 / (d : ℝ)) else firstMeanPrimeFactor p (n.factorization p)) = _
        rw [Finset.prod_insert hdS, if_pos rfl]
        congr 1
        apply Finset.prod_congr rfl
        intro p hp
        have hpd : p ≠ d := by
          intro hpd
          subst p
          exact hdS hp
        exact if_neg hpd
  rw [hprod, firstMeanActualAverage_eq_product hn]
  ring

/-- The exact prime-twisted coefficient mean, including the indices
divisible by d, whose actual character is zero. -/
theorem primeTwistedFirstMeanActualAverage_eq {d : ℕ} (hd : d.Prime)
    (hd3 : 3 < d) (n : ℕ) :
    primeTwistedFirstMeanActualAverage d hd n =
      (1 - 1 / (d : ℝ)) * (jacobiSym (n : ℤ) d : ℝ) * firstMeanActualAverage n := by
  by_cases hχ : jacobiSym (n : ℤ) d = 0
  · simp only [primeTwistedFirstMeanActualAverage, hχ, Int.cast_zero, zero_mul, mul_zero]
  · have hdn : ¬ d ∣ n := fun hdiv =>
      hχ (jacobiSym_nat_zero_of_prime_dvd hd.ne_zero hd (dvd_refl d) hdiv)
    have hn : n ≠ 0 := by intro hn; subst n; exact hdn (dvd_zero d)
    rw [primeTwistedFirstMeanActualAverage, primeTwistedFirstMean_good_complete_eq hd hd3 hn hdn]
    ring

theorem primeTwistedFirstMeanActualAverage_zero {d : ℕ} (hd : d.Prime)
    (hd3 : 3 < d) : primeTwistedFirstMeanActualAverage d hd 0 = 0 := by
  rw [primeTwistedFirstMeanActualAverage_eq hd hd3, firstMeanActualAverage_zero, mul_zero]

theorem abs_jacobi_nat_real_le_one (n d : ℕ) : |(jacobiSym (n : ℤ) d : ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]

theorem primeTwistedFirstMeanActualAverage_abs_le {d : ℕ} (hd : d.Prime)
    (hd3 : 3 < d) (n : ℕ) :
    |primeTwistedFirstMeanActualAverage d hd n| ≤ |firstMeanActualAverage n| := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.one_lt.le
  have hden : 0 ≤ 1 - 1 / (d : ℝ) :=
    sub_nonneg.mpr ((div_le_one hdpos).mpr hd1)
  have hden1 : 1 - 1 / (d : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have hchar : |(1 - 1 / (d : ℝ)) * (jacobiSym (n : ℤ) d : ℝ)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hden]
    calc
      _ ≤ (1 - 1 / (d : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (abs_jacobi_nat_real_le_one n d) hden
      _ ≤ 1 := by simpa only [mul_one] using hden1
  rw [primeTwistedFirstMeanActualAverage_eq hd hd3, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hchar

theorem primeTwistedFirstMean_weighted_finite_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) {d : ℕ} (hd : d.Prime) (hd3 : 3 < d)
    (S : Finset ℕ) :
    (∑ n ∈ S, |primeTwistedFirstMeanActualAverage d hd n| * (n : ℝ) ^ (θ - 1 / 2)) ≤
      (smallPrimeWeightedSeriesConstant θ) ^ 2 * largePrimeAbsoluteEulerProduct θ := by
  calc
    _ ≤ ∑ n ∈ S, |firstMeanActualAverage n| * (n : ℝ) ^ (θ - 1 / 2) := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_right (primeTwistedFirstMeanActualAverage_abs_le hd hd3 n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ ≤ _ := firstMean_weighted_finite_le hH hθ S

/-- The bound is chosen before the twisting prime and the finite cutoff. -/
theorem primeTwistedFirstMean_weighted_absolute_summable (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) :
    Summable (fun n : ℕ =>
      |primeTwistedFirstMeanActualAverage d hd n| * (n : ℝ) ^ (θ - 1 / 2)) :=
  summable_of_sum_le (fun n => by positivity)
    (primeTwistedFirstMean_weighted_finite_le hH hθ hd hd3)

theorem primeTwistedFirstMean_weighted_absolute_tsum_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) {d : ℕ} (hd : d.Prime) (hd3 : 3 < d) :
    (∑' n : ℕ,
      |primeTwistedFirstMeanActualAverage d hd n| * (n : ℝ) ^ (θ - 1 / 2)) ≤
      (smallPrimeWeightedSeriesConstant θ) ^ 2 * largePrimeAbsoluteEulerProduct θ :=
  Real.tsum_le_of_sum_le (fun n => by positivity)
    (primeTwistedFirstMean_weighted_finite_le hH hθ hd hd3)

#print axioms primeTwistedFirstMeanPrimeSupport
#print axioms primeTwistedFirstMeanPrimeSupport_prime
#print axioms primeTwistedFirstMeanPrimeSupport_gt_three
#print axioms primeTwistedFirstMeanActualAverage
#print axioms int_gcd_prime_eq_one_iff_not_dvd
#print axioms primeTwistedFirstMeanActualAverage_eq_residue_sum
#print axioms primeTwistedFirstMean_good_complete_eq
#print axioms primeTwistedFirstMeanActualAverage_eq
#print axioms primeTwistedFirstMeanActualAverage_zero
#print axioms abs_jacobi_nat_real_le_one
#print axioms primeTwistedFirstMeanActualAverage_abs_le
#print axioms primeTwistedFirstMean_weighted_finite_le
#print axioms primeTwistedFirstMean_weighted_absolute_summable
#print axioms primeTwistedFirstMean_weighted_absolute_tsum_le

end EllipticFirstMoment
