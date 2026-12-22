import EllipticFirstMoment.PowerfulRowCRT
import EllipticFirstMoment.PowerfulSquareCubeSplit
import EllipticFirstMoment.PowerfulRowDivisorAverage

set_option autoImplicit false

/-!
# The global row bound for the actual powerful coefficient

Only the primes of exact exponent two contribute the row divisibility
weight. Their product is squarePrimeBase(powerfulPart h), so the small
primes remain inside the existing masked local factor. The prime d has
exponent zero whenever its Jacobi coefficient is nonzero. Its good
reduction row has absolute average at most one.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem card_divisors_eq_small_high_product_on {h : ℕ} (hh : h ≠ 0)
    (P : Finset ℕ) (hp3 : ∀ p ∈ P, 3 < p)
    (hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P) :
    (h.divisors.card : ℝ) =
      (((h.factorization 2 : ℝ) + 1) * ((h.factorization 3 : ℝ) + 1)) *
        ∏ p ∈ P, ((h.factorization p : ℝ) + 1) := by
  let Q := insert 2 (insert 3 P)
  have hsub : h.primeFactors ⊆ Q := by
    intro p hp
    by_cases hp2 : p = 2
    · subst p; exact Finset.mem_insert_self _ _
    by_cases hp3' : p = 3
    · subst p; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have hgt : 3 < p := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hhP p hp hgt))
  have heq : (∏ p ∈ h.primeFactors, ((h.factorization p : ℝ) + 1)) =
      ∏ p ∈ Q, ((h.factorization p : ℝ) + 1) := by
    apply Finset.prod_subset hsub
    intro p hp hpnot
    have he : h.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hpnot
    simp only [he, Nat.cast_zero, zero_add]
  have h2P : 2 ∉ P := fun hp => by have := hp3 2 hp; omega
  have h3P : 3 ∉ P := fun hp => by have := hp3 3 hp; omega
  rw [Nat.card_divisors hh]
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [heq]
  dsimp only [Q]
  rw [Finset.prod_insert (by simp [h2P]), Finset.prod_insert h3P]
  ring

theorem squarePrimeBase_powerfulPart_primeFactors_eq {h : ℕ}
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P) :
    (squarePrimeBase (powerfulPart h)).primeFactors =
      P.filter (fun p => h.factorization p = 2) := by
  ext p
  constructor
  · intro hpm
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have he := (squarePrimeBase_powerfulPart_prime_dvd_iff h hpp).mp
      (Nat.dvd_of_mem_primeFactors hpm)
    have hgt : 3 < p := by have := hpp.two_le; omega
    have hph : p ∈ h.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    exact Finset.mem_filter.mpr ⟨hhP p hph hgt, he.2.2⟩
  · intro hpf
    obtain ⟨hpP, he⟩ := Finset.mem_filter.mp hpf
    have hgt := hp3 p hpP
    exact Nat.mem_primeFactors.mpr ⟨hp p hpP,
      (squarePrimeBase_powerfulPart_prime_dvd_iff h (hp p hpP)).mpr
        ⟨by omega, by omega, he⟩, (squarePrimeBase_pos _).ne'⟩

theorem powerfulRowWeight_eq_high_product {h : ℕ}
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P) (a : ℤ) :
    powerfulRowWeight (squarePrimeBase (powerfulPart h)) a =
      ∏ p ∈ P, if h.factorization p = 2 then
        ((if (p : ℤ) ∣ a then (1 : ℝ) else 0) + 1 / (p : ℝ)) else 1 := by
  rw [powerfulRowWeight, squarePrimeBase_powerfulPart_primeFactors_eq P hp hp3 hhP,
    Finset.prod_filter]

/-- Each high-prime row keeps the exact-square saving. The prime d is
handled at exponent zero through the good-reduction indicator. -/
theorem first_good_high_row_abs_le (hH : PrimeCubicHasseInput)
    {h d : ℕ} (hd : d.Prime) (hdh : ¬ d ∣ h)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (p : ↥P) (a : ℤ) :
    (letI : NeZero p.val := ⟨(hp p.val p.property).ne_zero⟩
    |(∑ b : ZMod p.val, covarianceActualLocalFunction P hp h 1 1 d (some p)
      (a : ZMod p.val) b) / (p.val : ℝ)|) ≤
      ((h.factorization p.val : ℝ) + 1) *
        (if h.factorization p.val = 2 then
          ((if (p.val : ℤ) ∣ a then (1 : ℝ) else 0) + 1 / (p.val : ℝ)) else 1) := by
  letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
  have hpR : (0 : ℝ) < p.val := Nat.cast_pos.mpr (hp p.val p.property).pos
  have hp1 := (hp p.val p.property).not_dvd_one
  by_cases hpd : p.val ∣ d
  · have hpd' : p.val = d := (Nat.prime_dvd_prime_iff_eq (hp p.val p.property) hd).mp hpd
    have he : h.factorization p.val = 0 := by
      rw [hpd']
      exact Nat.factorization_eq_zero_of_not_dvd hdh
    simp only [covarianceActualLocalFunction, covarianceHighResidueWeight,
      covariancePrimePairCoefficient, if_neg hp1, if_pos hpd, one_mul, he,
      Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, primeCubicCoeff_zero,
      mul_one, Nat.cast_zero, zero_add, show (0 : ℕ) ≠ 2 by decide, if_false]
    rw [abs_div, abs_of_pos hpR]
    apply (div_le_one hpR).mpr
    calc
      _ ≤ ∑ b : ZMod p.val, |(cubicGood (a : ZMod p.val) b : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : ZMod p.val, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro b hb
        unfold cubicGood
        split_ifs <;> norm_num
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · have hrow : (∑ b : ZMod p.val, covarianceActualLocalFunction P hp h 1 1 d (some p)
        (a : ZMod p.val) b) / (p.val : ℝ) = firstPrimeRow p.val (h.factorization p.val) a := by
      simp only [covarianceActualLocalFunction, covarianceHighResidueWeight,
        covariancePrimePairCoefficient, if_neg hp1, if_neg hpd, one_mul,
        Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, primeCubicCoeff_zero, mul_one]
      simp only [firstPrimeRow, primeCubicCoeff, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hrow]
    by_cases he : h.factorization p.val = 2
    · rw [he, if_pos rfl]
      have hr := firstPrimeRow_two_abs_le (hp3 p.val p.property) a
      have hR : 0 ≤ (if (p.val : ℤ) ∣ a then (1 : ℝ) else 0) + 1 / (p.val : ℝ) := by
        split_ifs <;> positivity
      norm_num only [Nat.cast_ofNat]
      linarith
    · rw [if_neg he, mul_one]
      exact firstPrimeRow_abs_le hH (hp3 p.val p.property) _ a

theorem firstCoefficientGoodRow_abs_le (hH : PrimeCubicHasseInput)
    {h d : ℕ} (hh : h ≠ 0) (hd : d.Prime) (hdh : ¬ d ∣ h)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P) (hdP : d.primeFactors ⊆ P)
    (a : ℤ) :
    |firstCoefficientGoodRow P hp h d a| ≤
      (h.divisors.card : ℝ) * powerfulRowWeight (squarePrimeBase (powerfulPart h)) a := by
  letI : ∀ p : ↥P, NeZero p.val := fun p => ⟨(hp p.val p.property).ne_zero⟩
  let U : ℕ → ℝ := fun p => (h.factorization p : ℝ) + 1
  let V : ℕ → ℝ := fun p => if h.factorization p = 2 then
    ((if (p : ℤ) ∣ a then (1 : ℝ) else 0) + 1 / (p : ℝ)) else 1
  have hUV (p : ℕ) : 0 ≤ U p * V p := by
    dsimp only [U, V]
    split_ifs <;> positivity
  rw [firstCoefficientGoodRow_eq_product hh hd P hp hp3 hhP hdP a,
    Fintype.prod_option, abs_mul, Finset.abs_prod]
  have hsmall :
      |(∑ b : ZMod covarianceSmallModulus,
        covarianceActualLocalFunction P hp h 1 1 d none
          (a : ZMod covarianceSmallModulus) b) / (covarianceSmallModulus : ℝ)| ≤
        U 2 * U 3 := by
    simpa only [covarianceActualLocalFunction, Nat.factorization_one,
      Finsupp.coe_zero, Pi.zero_apply, U] using
      smallPrimeFirstRow_abs_le (h.factorization 2) (h.factorization 3) (a : ZMod covarianceSmallModulus)
  have hhigh :
      (∏ p : ↥P, |(∑ b : ZMod p.val,
        covarianceActualLocalFunction P hp h 1 1 d (some p) (a : ZMod p.val) b) / (p.val : ℝ)|) ≤
        ∏ p : ↥P, U p.val * V p.val := by
    apply Finset.prod_le_prod₀ (fun p hp_mem => abs_nonneg _)
    intro p hp_mem
    exact first_good_high_row_abs_le hH hd hdh P hp hp3 p a
  calc
    _ ≤ (U 2 * U 3) * ∏ p : ↥P, U p.val * V p.val :=
      mul_le_mul hsmall hhigh (Finset.prod_nonneg (fun p hp => abs_nonneg _)) (by dsimp [U]; positivity)
    _ = (U 2 * U 3) * ((∏ p ∈ P, U p) * ∏ p ∈ P, V p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_coe_sort P U, Finset.prod_coe_sort P V]
    _ = _ := by
      rw [card_divisors_eq_small_high_product_on hh P hp3 hhP,
        powerfulRowWeight_eq_high_product P hp hp3 hhP a]
      dsimp only [U, V]
      ring

#print axioms card_divisors_eq_small_high_product_on
#print axioms squarePrimeBase_powerfulPart_primeFactors_eq
#print axioms powerfulRowWeight_eq_high_product
#print axioms first_good_high_row_abs_le
#print axioms firstCoefficientGoodRow_abs_le

end EllipticFirstMoment
