import EllipticFirstMoment.FirstMeanWeightedSummability
import EllipticFirstMoment.SmallPrimeMeanEuler
import EllipticFirstMoment.LocalMeanEulerProduct
import Mathlib.NumberTheory.EulerProduct.Basic

set_option autoImplicit false

/-! # The Dirichlet series of the actual complete first means

The small-prime mask couples the primes two and three. We therefore keep
each small-prime residue pair fixed while forming a multiplicative series,
and average only after proving absolute convergence. The final identity
uses the previously defined complete mean itself, not a newly postulated
main-term constant. The classical prime Hasse bound is the sole external
mathematical premise. Development draft awaiting coordinated compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical Topology

noncomputable def firstMeanResidueLocal (a b : ℤ) (p j : ℕ) : ℝ :=
  if p = 2 then (normalizedExtendedLocalSeries 2 a b).coeff j
  else if p = 3 then (normalizedExtendedLocalSeries 3 a b).coeff j
  else firstMeanPrimeFactor p j

theorem firstMeanResidueLocal_zero (a b : ℤ) (p : ℕ) :
    firstMeanResidueLocal a b p 0 = 1 := by
  unfold firstMeanResidueLocal
  split_ifs <;> simp [PowerSeries.coeff_zero_eq_constantCoeff,
    normalizedExtendedLocalSeries_constantCoeff, firstMeanPrimeFactor_zero]

noncomputable def firstMeanResidueLocalSeries (a b : ℤ) (p : Nat.Primes) :
    PowerSeries ℝ := PowerSeries.mk (firstMeanResidueLocal a b p.val)

theorem firstMeanResidueLocalSeries_constantCoeff (a b : ℤ) (p : Nat.Primes) :
    (firstMeanResidueLocalSeries a b p).constantCoeff = 1 := by
  exact firstMeanResidueLocal_zero a b p.val

noncomputable def firstMeanResidueModel (a b : ℤ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.eulerProduct (fun p : Nat.Primes =>
    ArithmeticFunction.ofPowerSeries p.val (firstMeanResidueLocalSeries a b p))

theorem firstMeanResidueModel_isMultiplicative (a b : ℤ) :
    (firstMeanResidueModel a b).IsMultiplicative := by
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro p
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
    p.val p.property.isPrimePow (firstMeanResidueLocalSeries a b p)
      (firstMeanResidueLocalSeries_constantCoeff a b p)

theorem firstMeanResidueModel_zero (a b : ℤ) : firstMeanResidueModel a b 0 = 0 :=
  ArithmeticFunction.map_zero

theorem firstMeanResidueModel_one (a b : ℤ) : firstMeanResidueModel a b 1 = 1 :=
  (firstMeanResidueModel_isMultiplicative a b).map_one

theorem firstMeanResidueModel_prime_pow (a b : ℤ) (p : Nat.Primes) (j : ℕ) :
    firstMeanResidueModel a b (p.val ^ j) = firstMeanResidueLocal a b p.val j := by
  have h := EulerProduct.eulerProduct_apply_prime_pow
    (fun q : Nat.Primes => q.val) (fun q => q.property)
    Nat.Primes.coe_nat_injective (firstMeanResidueLocalSeries a b)
    (firstMeanResidueLocalSeries_constantCoeff a b) p j
  simpa only [firstMeanResidueModel, firstMeanResidueLocalSeries,
    PowerSeries.coeff_mk] using h

theorem firstMeanResidueModel_product_on (a b : ℤ) {n : ℕ} (hn : n ≠ 0)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hP : n.primeFactors ⊆ P) :
    firstMeanResidueModel a b n =
      ∏ p ∈ P, firstMeanResidueLocal a b p (n.factorization p) := by
  have hf : firstMeanResidueModel a b n =
      ∏ p ∈ n.primeFactors, firstMeanResidueModel a b (p ^ n.factorization p) := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      (firstMeanResidueModel_isMultiplicative a b).multiplicative_factorization
        (firstMeanResidueModel a b) hn
  rw [hf]
  calc
    _ = ∏ p ∈ n.primeFactors, firstMeanResidueLocal a b p (n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp'
      exact firstMeanResidueModel_prime_pow a b ⟨p, Nat.prime_of_mem_primeFactors hp'⟩ _
    _ = _ := by
      apply Finset.prod_subset hP
      intro p hp' hnot
      have hz : n.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hnot
      rw [hz, firstMeanResidueLocal_zero]

noncomputable def firstMeanResidueTerm (a b : ℤ) (n : ℕ) : ℝ :=
  firstMeanResidueModel a b n * (n : ℝ) ^ (-(1 / 2 : ℝ))

theorem firstMeanResidueTerm_zero (a b : ℤ) : firstMeanResidueTerm a b 0 = 0 := by
  rw [firstMeanResidueTerm, firstMeanResidueModel_zero, zero_mul]

theorem firstMeanResidueTerm_one (a b : ℤ) : firstMeanResidueTerm a b 1 = 1 := by
  simp only [firstMeanResidueTerm, firstMeanResidueModel_one, Nat.cast_one,
    Real.one_rpow, mul_one]

theorem firstMeanResidueTerm_mul (a b : ℤ) {m n : ℕ} (hmn : m.Coprime n) :
    firstMeanResidueTerm a b (m * n) =
      firstMeanResidueTerm a b m * firstMeanResidueTerm a b n := by
  simp only [firstMeanResidueTerm, (firstMeanResidueModel_isMultiplicative a b).map_mul_of_coprime hmn,
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

theorem firstMeanResidueTerm_prime_pow (a b : ℤ) (p : Nat.Primes) (j : ℕ) :
    firstMeanResidueTerm a b (p.val ^ j) = firstMeanResidueLocal a b p.val j *
      ((p.val : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
  rw [firstMeanResidueTerm, firstMeanResidueModel_prime_pow, Nat.cast_pow,
    Real.rpow_pow_comm (Nat.cast_nonneg p.val)]

theorem firstMeanResidueTerm_product_on (a b : ℤ) {n : ℕ} (hn : n ≠ 0)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hP : n.primeFactors ⊆ P) :
    firstMeanResidueTerm a b n = ∏ p ∈ P,
      firstMeanResidueLocal a b p (n.factorization p) *
        ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ n.factorization p := by
  have he : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast nat_eq_factorization_product_on hn P hP
  have hr : (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      ∏ p ∈ P, ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ n.factorization p := by
    rw [he, ← finset_real_rpow_product P _ (fun p => pow_nonneg (Nat.cast_nonneg p) _)]
    apply Finset.prod_congr rfl
    intro p hp'
    exact (Real.rpow_pow_comm (Nat.cast_nonneg p) (-(1 / 2 : ℝ)) _).symm
  rw [firstMeanResidueTerm, firstMeanResidueModel_product_on a b hn P hp hP, hr,
    Finset.prod_mul_distrib]

noncomputable def firstMeanResidueAbsoluteFactor (p : ℕ) : ℝ :=
  if p = 2 ∨ p = 3 then smallPrimeWeightedSeriesConstant 0
  else largePrimeAbsoluteEulerFactor 0 p

theorem firstMeanResidueLocal_finite_le (hH : PrimeCubicHasseInput)
    (a b : ℤ) {p : ℕ} (hp : p.Prime) (S : Finset ℕ) :
    (∑ j ∈ S, |firstMeanResidueLocal a b p j| *
      ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ j) ≤ firstMeanResidueAbsoluteFactor p := by
  by_cases hsmall : p = 2 ∨ p = 3
  · rw [firstMeanResidueAbsoluteFactor, if_pos hsmall]
    calc
      _ ≤ ∑ j ∈ S, ((j : ℝ) + 1) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        obtain rfl | rfl := hsmall
        · simpa [firstMeanResidueLocal] using
            normalizedExtendedLocalSeries_coeff_abs_le_succ (Or.inl rfl) a b j
        · simpa [firstMeanResidueLocal] using
            normalizedExtendedLocalSeries_coeff_abs_le_succ (Or.inr rfl) a b j
      _ ≤ _ := by
        simpa only [zero_sub] using smallPrimeWeightedMajorant_finite_le
          (θ := 0) (by norm_num) hp.two_le S
  · have hp3 : 3 < p := by have := hp.two_le; omega
    letI : Fact p.Prime := ⟨hp⟩
    rw [firstMeanResidueAbsoluteFactor, if_neg hsmall, largePrimeAbsoluteEulerFactor_eq hp3]
    simp only [firstMeanResidueLocal, if_neg (fun h => hsmall (Or.inl h)),
      if_neg (fun h => hsmall (Or.inr h)), firstMeanPrimeFactor_eq]
    simpa only [zero_sub] using primeLocalAbsoluteEulerMean_finite_le
      hH (θ := 0) (by norm_num) hp3 S

theorem firstMeanResidueTerm_finite_le_on (hH : PrimeCubicHasseInput)
    (a b : ℤ) (S P : Finset ℕ) (hS : ∀ n ∈ S, n ≠ 0)
    (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hP : ∀ n ∈ S, ∀ p ∈ n.primeFactors, 3 < p → p ∈ P) :
    (∑ n ∈ S, |firstMeanResidueTerm a b n|) ≤
      (smallPrimeWeightedSeriesConstant 0) ^ 2 * largePrimeAbsoluteEulerProduct 0 := by
  let Q := insert 2 (insert 3 P)
  have hQ : ∀ p ∈ Q, p.Prime := by
    intro p hp'
    obtain rfl | rfl | hp' := by simpa only [Q, Finset.mem_insert] using hp'
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hp p hp'
  have hnQ : ∀ n ∈ S, n.primeFactors ⊆ Q := by
    intro n hn
    exact prime_support_subset_two_three_high P (hP n hn)
  let f (p : ↥Q) (j : ℕ) : ℝ :=
    |firstMeanResidueLocal a b p.val j| * ((p.val : ℝ) ^ (-(1 / 2 : ℝ))) ^ j
  have hf (p : ↥Q) (j : ℕ) : 0 ≤ f p j := by dsimp only [f]; positivity
  have he : (∑ n ∈ S, |firstMeanResidueTerm a b n|) =
      ∑ n ∈ S, ∏ p : ↥Q, f p (n.factorization p.val) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [firstMeanResidueTerm_product_on a b (hS n hn) Q hQ (hnQ n hn),
      Finset.abs_prod, ← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p hp'
    simp only [f, abs_mul, abs_of_nonneg (show
      0 ≤ ((p.val : ℝ) ^ (-(1 / 2 : ℝ))) ^ n.factorization p.val by positivity)]
  have hbound := factorization_exponent_box_sum_le S Q hS hnQ f hf
  have hlocal (p : ↥Q) :
      (∑ j ∈ S.image (fun n => n.factorization p.val), f p j) ≤
        firstMeanResidueAbsoluteFactor p.val :=
    firstMeanResidueLocal_finite_le hH a b (hQ p.val p.property) _
  have h2 : 2 ∉ P := by intro h; have := hp3 2 h; omega
  have h3 : 3 ∉ P := by intro h; have := hp3 3 h; omega
  have h23 : 2 ∉ insert 3 P := by simp [h2]
  calc
    _ ≤ ∏ p : ↥Q, ∑ j ∈ S.image (fun n => n.factorization p.val), f p j :=
      he.trans_le hbound
    _ ≤ ∏ p : ↥Q, firstMeanResidueAbsoluteFactor p.val :=
      Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg (fun j _ => hf p j))
        (fun p _ => hlocal p)
    _ = (smallPrimeWeightedSeriesConstant 0) ^ 2 *
        ∏ p ∈ P, largePrimeAbsoluteEulerFactor 0 p := by
      rw [Finset.prod_coe_sort]
      dsimp only [Q]
      rw [Finset.prod_insert h23, Finset.prod_insert h3]
      have hhigh : (∏ p ∈ P, firstMeanResidueAbsoluteFactor p) =
          ∏ p ∈ P, largePrimeAbsoluteEulerFactor 0 p := by
        apply Finset.prod_congr rfl
        intro p hp'
        rw [firstMeanResidueAbsoluteFactor, if_neg (by have := hp3 p hp'; omega)]
      rw [hhigh]
      norm_num [firstMeanResidueAbsoluteFactor] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (largePrimeAbsoluteEulerProduct_finite_le hH (θ := 0) (by norm_num) P) (sq_nonneg _)

theorem firstMeanResidueTerm_finite_le (hH : PrimeCubicHasseInput)
    (a b : ℤ) (S : Finset ℕ) :
    (∑ n ∈ S, |firstMeanResidueTerm a b n|) ≤
      (smallPrimeWeightedSeriesConstant 0) ^ 2 * largePrimeAbsoluteEulerProduct 0 := by
  let T := S.erase 0
  let P := (T.biUnion Nat.primeFactors).filter (fun p => 3 < p)
  have hT : ∀ n ∈ T, n ≠ 0 := fun n hn => (Finset.mem_erase.mp hn).1
  have hp : ∀ p ∈ P, p.Prime := by
    intro p hp'
    obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp').1
    exact Nat.prime_of_mem_primeFactors hpn
  have hp3 : ∀ p ∈ P, 3 < p := fun p hp' => (Finset.mem_filter.mp hp').2
  have hP : ∀ n ∈ T, ∀ p ∈ n.primeFactors, 3 < p → p ∈ P := by
    intro n hn p hpn hp3'
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨n, hn, hpn⟩, hp3'⟩
  have he : (∑ n ∈ T, |firstMeanResidueTerm a b n|) =
      ∑ n ∈ S, |firstMeanResidueTerm a b n| := by
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro n hn hnT
    have hn0 : n = 0 := by
      by_contra hne
      exact hnT (Finset.mem_erase.mpr ⟨hne, hn⟩)
    rw [hn0, firstMeanResidueTerm_zero, abs_zero]
  rw [← he]
  exact firstMeanResidueTerm_finite_le_on hH a b T P hT hp hp3 hP

theorem firstMeanResidueTerm_norm_summable (hH : PrimeCubicHasseInput) (a b : ℤ) :
    Summable (fun n : ℕ => ‖firstMeanResidueTerm a b n‖) := by
  simp only [Real.norm_eq_abs]
  exact summable_of_sum_le (fun n => abs_nonneg _) (firstMeanResidueTerm_finite_le hH a b)

theorem firstMeanResidueTerm_summable (hH : PrimeCubicHasseInput) (a b : ℤ) :
    Summable (firstMeanResidueTerm a b) :=
  (firstMeanResidueTerm_norm_summable hH a b).of_norm

theorem nat_rpow_negative_half (p : ℕ) :
    (p : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (p : ℝ) := by
  rw [Real.rpow_neg (Nat.cast_nonneg p), ← Real.sqrt_eq_rpow, one_div]

theorem firstMeanResidueTerm_local_tsum (hH : PrimeCubicHasseInput)
    (a b : ℤ) (p : Nat.Primes) :
    (∑' j : ℕ, firstMeanResidueTerm a b (p.val ^ j)) =
      if p.val = 2 then SmallPrime.extendedLocalEulerValue 2 a b
      else if p.val = 3 then SmallPrime.extendedLocalEulerValue 3 a b
      else largePrimeEulerFactor p.val := by
  simp_rw [firstMeanResidueTerm_prime_pow, nat_rpow_negative_half]
  by_cases h2 : p.val = 2
  · simp [firstMeanResidueLocal, h2,
      normalizedExtendedLocalSeries_coeff, SmallPrime.extendedLocalEulerValue]
  by_cases h3 : p.val = 3
  · simp [firstMeanResidueLocal, h3,
      normalizedExtendedLocalSeries_coeff, SmallPrime.extendedLocalEulerValue]
  · letI : Fact p.val.Prime := ⟨p.property⟩
    have hp3 : 3 < p.val := by have := p.property.two_le; omega
    simp only [if_neg h2, if_neg h3, firstMeanResidueLocal,
      firstMeanPrimeFactor_eq, largePrimeEulerFactor_eq hp3]
    exact (primeLocalEulerMean_eq_tsum hH hp3).symm

theorem firstMeanResidueTerm_tsum (hH : PrimeCubicHasseInput) (a b : ℤ) :
    (∑' n : ℕ, firstMeanResidueTerm a b n) =
      SmallPrime.extendedLocalEulerValue 2 a b *
        SmallPrime.extendedLocalEulerValue 3 a b * largePrimeFirstMomentProduct := by
  let F : ℕ → ℝ := Set.mulIndicator {p : ℕ | p.Prime}
    (fun p => ∑' j : ℕ, firstMeanResidueTerm a b (p ^ j))
  have hF : HasProd F (∑' n : ℕ, firstMeanResidueTerm a b n) :=
    _root_.EulerProduct.eulerProduct_hasProd_mulIndicator
      (firstMeanResidueTerm_one a b) (firstMeanResidueTerm_mul a b)
      (firstMeanResidueTerm_norm_summable hH a b) (firstMeanResidueTerm_zero a b)
  have he (p : ℕ) : F p =
      largePrimeEulerFactor p *
        (if p = 2 then SmallPrime.extendedLocalEulerValue 2 a b else 1) *
          (if p = 3 then SmallPrime.extendedLocalEulerValue 3 a b else 1) := by
    by_cases hp : p.Prime
    · have hloc := firstMeanResidueTerm_local_tsum hH a b ⟨p, hp⟩
      change (∑' j : ℕ, firstMeanResidueTerm a b (p ^ j)) = _ at hloc
      dsimp only [F]
      rw [Set.mulIndicator_of_mem hp, hloc]
      by_cases h2 : p = 2
      · subst p
        norm_num [largePrimeEulerFactor]
      by_cases h3 : p = 3
      · subst p
        norm_num [largePrimeEulerFactor]
      · simp only [if_neg h2, if_neg h3, mul_one]
    · have h2 : p ≠ 2 := by intro h; subst p; exact hp Nat.prime_two
      have h3 : p ≠ 3 := by intro h; subst p; exact hp Nat.prime_three
      have hpnot : p ∉ {q : ℕ | q.Prime} := hp
      have hp3not : ¬ (p.Prime ∧ 3 < p) := fun h => hp h.1
      dsimp only [F]
      rw [Set.mulIndicator_of_notMem hpnot]
      simp only [if_neg h2, if_neg h3, largePrimeEulerFactor,
        dif_neg hp3not, mul_one]
  have hprod := ((largePrimeEulerFactor_multipliable hH).hasProd.mul
    (hasProd_ite_eq (2 : ℕ) (SmallPrime.extendedLocalEulerValue 2 a b))).mul
      (hasProd_ite_eq (3 : ℕ) (SmallPrime.extendedLocalEulerValue 3 a b))
  have hprod' : HasProd F
      ((largePrimeFirstMomentProduct * SmallPrime.extendedLocalEulerValue 2 a b) *
        SmallPrime.extendedLocalEulerValue 3 a b) := by
    simpa only [largePrimeFirstMomentProduct] using hprod.congr_fun he
  have h := hF.unique hprod'
  calc
    _ = (largePrimeFirstMomentProduct * SmallPrime.extendedLocalEulerValue 2 a b) *
        SmallPrime.extendedLocalEulerValue 3 a b := h
    _ = _ := by ring

theorem firstMeanActualAverage_residue_mean (n : ℕ) :
    firstMeanActualAverage n * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      (∑ a : ZMod covarianceSmallModulus, ∑ b : ZMod covarianceSmallModulus,
        (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
          firstMeanResidueTerm (a.val : ℤ) (b.val : ℤ) n) /
        (covarianceSmallModulus : ℝ) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp only [firstMeanActualAverage_zero, firstMeanResidueTerm_zero, mul_zero,
      zero_mul, Finset.sum_const_zero, zero_div]
  let P := firstMeanPrimeSupport n
  let Q := insert 2 (insert 3 P)
  have hp : ∀ p ∈ P, p.Prime := firstMeanPrimeSupport_prime n
  have hp3 : ∀ p ∈ P, 3 < p := firstMeanPrimeSupport_gt_three n
  have hnP : ∀ p ∈ n.primeFactors, 3 < p → p ∈ P :=
    fun p hp' hp3' => Finset.mem_filter.mpr ⟨hp', hp3'⟩
  have hQ : ∀ p ∈ Q, p.Prime := by
    intro p hp'
    obtain rfl | rfl | hp' := by simpa only [Q, Finset.mem_insert] using hp'
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hp p hp'
  have h2 : 2 ∉ P := by intro h; have := hp3 2 h; omega
  have h3 : 3 ∉ P := by intro h; have := hp3 3 h; omega
  have h23 : 2 ∉ insert 3 P := by simp [h2]
  have hmodel (a b : ℤ) : firstMeanResidueModel a b n =
      (normalizedExtendedLocalSeries 2 a b).coeff (n.factorization 2) *
        (normalizedExtendedLocalSeries 3 a b).coeff (n.factorization 3) *
          ∏ p ∈ P, firstMeanPrimeFactor p (n.factorization p) := by
    rw [firstMeanResidueModel_product_on a b hn Q hQ
      (prime_support_subset_two_three_high P hnP)]
    dsimp only [Q]
    rw [Finset.prod_insert h23, Finset.prod_insert h3]
    have hhigh : (∏ p ∈ P, firstMeanResidueLocal a b p (n.factorization p)) =
        ∏ p ∈ P, firstMeanPrimeFactor p (n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp'
      have hp2 : p ≠ 2 := by have := hp3 p hp'; omega
      have hp3' : p ≠ 3 := by have := hp3 p hp'; omega
      simp only [firstMeanResidueLocal, if_neg hp2, if_neg hp3']
    rw [hhigh]
    norm_num [firstMeanResidueLocal] <;> ring
  rw [firstMeanActualAverage_eq_product_on hn P hp3 hnP]
  simp only [smallPrimeFirstLocalAverage, covarianceSmallResiduePair,
    covarianceSmallPairCoefficient, PowerSeries.coeff_zero_eq_constantCoeff,
    normalizedExtendedLocalSeries_constantCoeff, mul_one,
    firstMeanResidueTerm, hmodel]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply congrArg (fun x : ℝ => x / (covarianceSmallModulus : ℝ) ^ 2)
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem firstMeanActualAverage_dirichlet_tsum (hH : PrimeCubicHasseInput) :
    (∑' n : ℕ, firstMeanActualAverage n * (n : ℝ) ^ (-(1 / 2 : ℝ))) =
      SmallPrime.completeSmallPrimeEulerMean * largePrimeFirstMomentProduct := by
  have hb (a b : ZMod covarianceSmallModulus) : Summable (fun n : ℕ =>
      (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
        firstMeanResidueTerm (a.val : ℤ) (b.val : ℤ) n) :=
    (firstMeanResidueTerm_summable hH _ _).mul_left _
  have ha (a : ZMod covarianceSmallModulus) : Summable (fun n : ℕ =>
      ∑ b : ZMod covarianceSmallModulus,
        (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
          firstMeanResidueTerm (a.val : ℤ) (b.val : ℤ) n) :=
    summable_sum (fun b _ => hb a b)
  simp_rw [firstMeanActualAverage_residue_mean]
  rw [tsum_div_const, Summable.tsum_finsetSum (fun a _ => ha a)]
  have hinner (a : ZMod covarianceSmallModulus) :
      (∑' n : ℕ, ∑ b : ZMod covarianceSmallModulus,
        (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
          firstMeanResidueTerm (a.val : ℤ) (b.val : ℤ) n) =
        ∑ b : ZMod covarianceSmallModulus,
          (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
            (SmallPrime.extendedLocalEulerValue 2 (a.val : ℤ) (b.val : ℤ) *
              SmallPrime.extendedLocalEulerValue 3 (a.val : ℤ) (b.val : ℤ) *
                largePrimeFirstMomentProduct) := by
    rw [Summable.tsum_finsetSum (fun b _ => hb a b)]
    simp only [tsum_mul_left, firstMeanResidueTerm_tsum hH]
  simp_rw [hinner]
  have hperiod : SmallPrime.smallPrimePeriod.natAbs = covarianceSmallModulus := by
    norm_num [SmallPrime.smallPrimePeriod, covarianceSmallModulus]
  have hperiodR : (SmallPrime.smallPrimePeriod : ℝ) = (covarianceSmallModulus : ℝ) := by
    norm_num [SmallPrime.smallPrimePeriod, covarianceSmallModulus]
  simp only [SmallPrime.completeSmallPrimeEulerMean, hperiod, hperiodR]
  rw [div_mul_eq_mul_div]
  apply congrArg (fun x : ℝ => x / (covarianceSmallModulus : ℝ) ^ 2)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha'
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb'
  change (SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
      (SmallPrime.extendedLocalEulerValue 2 (a.val : ℤ) (b.val : ℤ) *
        SmallPrime.extendedLocalEulerValue 3 (a.val : ℤ) (b.val : ℤ) *
          largePrimeFirstMomentProduct) =
    ((SmallPrime.smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
      SmallPrime.extendedLocalEulerValue 2 (a.val : ℤ) (b.val : ℤ) *
        SmallPrime.extendedLocalEulerValue 3 (a.val : ℤ) (b.val : ℤ)) *
          largePrimeFirstMomentProduct
  ring

theorem firstMeanActualAverage_dirichlet_tsum_pos (hH : PrimeCubicHasseInput) :
    0 < ∑' n : ℕ, firstMeanActualAverage n * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [firstMeanActualAverage_dirichlet_tsum hH]
  with_reducible
    exact mul_pos (a := SmallPrime.completeSmallPrimeEulerMean)
      (b := largePrimeFirstMomentProduct) SmallPrime.completeSmallPrimeEulerMean_pos
      (largePrimeFirstMomentProduct_pos hH)

#print axioms firstMeanResidueLocal_zero
#print axioms firstMeanResidueLocalSeries_constantCoeff
#print axioms firstMeanResidueModel_isMultiplicative
#print axioms firstMeanResidueModel_zero
#print axioms firstMeanResidueModel_one
#print axioms firstMeanResidueModel_prime_pow
#print axioms firstMeanResidueModel_product_on
#print axioms firstMeanResidueTerm_zero
#print axioms firstMeanResidueTerm_one
#print axioms firstMeanResidueTerm_mul
#print axioms firstMeanResidueTerm_prime_pow
#print axioms firstMeanResidueTerm_product_on
#print axioms firstMeanResidueLocal_finite_le
#print axioms firstMeanResidueTerm_finite_le_on
#print axioms firstMeanResidueTerm_finite_le
#print axioms firstMeanResidueTerm_norm_summable
#print axioms firstMeanResidueTerm_summable
#print axioms nat_rpow_negative_half
#print axioms firstMeanResidueTerm_local_tsum
#print axioms firstMeanResidueTerm_tsum
#print axioms firstMeanActualAverage_residue_mean
#print axioms firstMeanActualAverage_dirichlet_tsum
#print axioms firstMeanActualAverage_dirichlet_tsum_pos

end EllipticFirstMoment
