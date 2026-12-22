import EllipticFirstMoment.LongPowerfulCompletion
import EllipticFirstMoment.LocalRowMoment

set_option autoImplicit false

/-!
# Actual row means for the powerful first coefficient

CRT is applied in the b coordinate while the integer a is fixed. The
local row at exponent two is the already proved conic identity with
the analytic normalization restored. Its absolute value retains the
divisibility condition on the original integer a. No row estimate is
introduced as an input. Source awaiting coordinated compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- One-coordinate CRT with the full product modulus normalization. -/
theorem complete_residue_row_product_average {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (hc : Pairwise (fun i j => (n i).Coprime (n j)))
    [∀ i, NeZero (n i)] [NeZero (∏ i, n i)]
    (f : ∀ i, ZMod (n i) → ℝ) :
    (∑ b : ZMod (∏ i, n i), ∏ i, f i (b.val : ZMod (n i))) /
        ((∏ i, n i : ℕ) : ℝ) =
      ∏ i, ((∑ b : ZMod (n i), f i b) / (n i : ℝ)) := by
  let e := ZMod.prodEquivPi n hc
  have hsplit (g : ZMod (∏ i, n i) → ℝ) :
      (∑ b : ZMod (∏ i, n i), g b) =
        ∑ v : ∀ i, ZMod (n i), g (e.symm v) :=
    (Equiv.sum_comp e.symm.toEquiv g).symm
  have hproject (v : ∀ i, ZMod (n i)) (i : ι) :
      ((e.symm v).val : ZMod (n i)) = v i := by
    rw [← prodEquivPi_eq_val_cast n hc]
    exact congrFun (e.apply_symm_apply v) i
  have hsum : (∑ b : ZMod (∏ i, n i), ∏ i, f i (b.val : ZMod (n i))) =
      ∏ i, ∑ b : ZMod (n i), f i b := by
    simp_rw [hsplit, hproject]
    exact (Fintype.prod_sum fun i b => f i b).symm
  rw [hsum, Finset.prod_div_distrib]
  simp only [Nat.cast_prod]

/-- The complete b row of the actual masked coefficient with good
reduction at d. The Jacobi twist in h is not included in this definition. -/
noncomputable def firstCoefficientGoodRow (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (h d : ℕ) (a : ℤ) : ℝ := by
  letI : NeZero (∏ i : Option ↥P, covarianceCRTModulus P i) :=
    ⟨covarianceCRTProduct_ne_zero P hp⟩
  exact (∑ b : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i),
    covarianceModelPairFactor a b.val h 1 1 d) /
      ((∏ i : Option ↥P, covarianceCRTModulus P i : ℕ) : ℝ)

theorem firstCoefficientGoodRow_eq_product {h d : ℕ} (hh : h ≠ 0)
    (hd : d.Prime) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hp3 : ∀ p ∈ P, 3 < p)
    (hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P) (hdP : d.primeFactors ⊆ P)
    (a : ℤ) :
    firstCoefficientGoodRow P hp h d a =
      ∏ i : Option ↥P,
        (letI : NeZero (covarianceCRTModulus P i) := ⟨covarianceCRTModulus_ne_zero P hp i⟩
        (∑ b : ZMod (covarianceCRTModulus P i),
          covarianceActualLocalFunction P hp h 1 1 d i
            (a : ZMod (covarianceCRTModulus P i)) b) /
              (covarianceCRTModulus P i : ℝ)) := by
  letI : ∀ i : Option ↥P, NeZero (covarianceCRTModulus P i) :=
    fun i => ⟨covarianceCRTModulus_ne_zero P hp i⟩
  letI : NeZero (∏ i : Option ↥P, covarianceCRTModulus P i) :=
    ⟨covarianceCRTProduct_ne_zero P hp⟩
  have hpoint (b : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i)) :
      covarianceModelPairFactor a b.val h 1 1 d =
        ∏ i : Option ↥P, covarianceActualLocalFunction P hp h 1 1 d i
          (a : ZMod (covarianceCRTModulus P i)) (b.val : ZMod (covarianceCRTModulus P i)) := by
    simpa only [covarianceModelPairFactor, Int.cast_natCast] using
      covariance_actual_local_product a (b.val : ℤ) hh (by decide)
        (by simp) hd.squarefree P hp hp3 hhP (by simp) (by simp) hdP
  unfold firstCoefficientGoodRow
  simp_rw [hpoint]
  exact complete_residue_row_product_average (covarianceCRTModulus P)
    (covarianceCRTModulus_pairwise P hp hp3)
    (fun i b => covarianceActualLocalFunction P hp h 1 1 d i
      (a : ZMod (covarianceCRTModulus P i)) b)

noncomputable def firstPrimeRow (p : ℕ) [Fact p.Prime] (j : ℕ) (a : ℤ) : ℝ :=
  (∑ b : ZMod p, primeCubicCoeff p a b.val j) / (p : ℝ)

theorem firstPrimeRow_abs_le (hH : PrimeCubicHasseInput) {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (j : ℕ) (a : ℤ) : |firstPrimeRow p j a| ≤ (j : ℝ) + 1 := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [firstPrimeRow, abs_div, abs_of_pos hpR]
  apply (div_le_iff₀ hpR).mpr
  calc
    _ ≤ ∑ b : ZMod p, |primeCubicCoeff p a b.val j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : ZMod p, ((j : ℝ) + 1) :=
      Finset.sum_le_sum (fun b _ => primeCubicCoeff_abs_le_succ hH hp3 a b.val j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

/-- The exact normalized form of lf:row-identity. -/
theorem firstPrimeRow_two {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (a : ℤ) :
    firstPrimeRow p 2 a = (quadraticChar (ZMod p) (-3 : ZMod p) : ℝ) *
      ((if (p : ℤ) ∣ a then (1 : ℝ) else 0) - 1 / (p : ℝ)) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 p).mp he)
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) ((ZMod.natCast_eq_zero_iff 3 p).mp he)
    omega
  have hsum : (∑ b : ZMod p, primeCubicCoeff p a b.val 2) =
      (quadraticChar (ZMod p) (-3 : ZMod p) : ℝ) *
        ((if (p : ℤ) ∣ a then (p : ℝ) else 0) - 1) := by
    simp_rw [primeCubicCoeff_eq_normalized]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Real.sq_sqrt hpR.le]
    simpa only [ZMod.card, ZMod.intCast_zmod_eq_zero_iff_dvd] using
      normalizedCubicLocalCoeff_two_row hF h2 h3 (a : ZMod p)
  rw [firstPrimeRow, hsum]
  split_ifs <;> field_simp [hpR.ne'] <;> ring

theorem firstPrimeRow_two_abs_le {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (a : ℤ) :
    |firstPrimeRow p 2 a| ≤
      (if (p : ℤ) ∣ a then (1 : ℝ) else 0) + 1 / (p : ℝ) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) ((ZMod.natCast_eq_zero_iff 3 p).mp he)
    omega
  have hsq : (quadraticChar (ZMod p) (-3 : ZMod p) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr h3)
  have habs : |(quadraticChar (ZMod p) (-3 : ZMod p) : ℝ)| = 1 := by
    rcases sq_eq_one_iff.mp hsq with he | he <;> simp only [he] <;> norm_num
  rw [firstPrimeRow_two hp3, abs_mul, habs, one_mul]
  by_cases hpa : (p : ℤ) ∣ a
  · rw [if_pos hpa]
    apply abs_le.mpr
    constructor <;> linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hpR.le]
  · rw [if_neg hpa, zero_sub, abs_neg, abs_of_pos (div_pos (by norm_num) hpR), zero_add]

theorem smallPrimeFirstRow_abs_le (j k : ℕ) (a : ZMod covarianceSmallModulus) :
    |(∑ b : ZMod covarianceSmallModulus, covarianceSmallResiduePair (j, 0) (k, 0) a b) /
      (covarianceSmallModulus : ℝ)| ≤ ((j : ℝ) + 1) * ((k : ℝ) + 1) := by
  have hc : (0 : ℝ) < covarianceSmallModulus := Nat.cast_pos.mpr (NeZero.pos _)
  rw [abs_div, abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ b : ZMod covarianceSmallModulus, |covarianceSmallResiduePair (j, 0) (k, 0) a b| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : ZMod covarianceSmallModulus, ((j : ℝ) + 1) * ((k : ℝ) + 1) :=
      Finset.sum_le_sum (fun b _ =>
        covarianceSmallPairCoefficient_first_indices_abs_le a.val b.val j k)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

#print axioms complete_residue_row_product_average
#print axioms firstCoefficientGoodRow
#print axioms firstCoefficientGoodRow_eq_product
#print axioms firstPrimeRow
#print axioms firstPrimeRow_abs_le
#print axioms firstPrimeRow_two
#print axioms firstPrimeRow_two_abs_le
#print axioms smallPrimeFirstRow_abs_le

end EllipticFirstMoment
