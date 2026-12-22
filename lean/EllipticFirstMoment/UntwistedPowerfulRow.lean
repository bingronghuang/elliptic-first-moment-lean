import EllipticFirstMoment.PowerfulHeadRowAverage

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The actual untwisted powerful row

The covariance index (h,1,1,1) equals formalCoefficient0, with exactly
one small-prime mask and no good-reduction restriction. Its row is
factored by CRT directly. This does not specialize primeTwistedHeadAverage
at d=1, which would impose the false condition 1 not dividing Delta.
Source awaiting root-controlled compilation and independent review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covarianceModelPairFactor_untwisted (a b : ℤ) (h : ℕ) :
    covarianceModelPairFactor a b h 1 1 1 = formalCoefficient0 a b h := by
  simp [covarianceModelPairFactor, formalCoefficient0_mul_index_one]

theorem firstCoefficientUntwistedRow_eq_product {h : ℕ} (hh : h ≠ 0)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hp3 : ∀ p ∈ P, 3 < p)
    (hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P)
    (a : ℤ) :
    firstCoefficientGoodRow P hp h 1 a =
      ∏ i : Option ↥P,
        (letI : NeZero (covarianceCRTModulus P i) := ⟨covarianceCRTModulus_ne_zero P hp i⟩
        (∑ b : ZMod (covarianceCRTModulus P i),
          covarianceActualLocalFunction P hp h 1 1 1 i
            (a : ZMod (covarianceCRTModulus P i)) b) /
              (covarianceCRTModulus P i : ℝ)) := by
  letI : ∀ i : Option ↥P, NeZero (covarianceCRTModulus P i) :=
    fun i => ⟨covarianceCRTModulus_ne_zero P hp i⟩
  letI : NeZero (∏ i : Option ↥P, covarianceCRTModulus P i) :=
    ⟨covarianceCRTProduct_ne_zero P hp⟩
  have hpoint (b : ZMod (∏ i : Option ↥P, covarianceCRTModulus P i)) :
      covarianceModelPairFactor a b.val h 1 1 1 =
        ∏ i : Option ↥P, covarianceActualLocalFunction P hp h 1 1 1 i
          (a : ZMod (covarianceCRTModulus P i)) (b.val : ZMod (covarianceCRTModulus P i)) := by
    simpa only [covarianceModelPairFactor, Int.cast_natCast] using
      covariance_actual_local_product a (b.val : ℤ) (m := h) (n := 1) (q := 1) (g := 1) hh (by decide)
        (by simp) (by simp) P hp hp3 hhP (by simp) (by simp) (by simp)
  unfold firstCoefficientGoodRow
  simp_rw [hpoint]
  exact complete_residue_row_product_average (covarianceCRTModulus P)
    (covarianceCRTModulus_pairwise P hp hp3)
    (fun i b => covarianceActualLocalFunction P hp h 1 1 1 i
      (a : ZMod (covarianceCRTModulus P i)) b)



theorem first_untwisted_high_row_abs_le (hH : PrimeCubicHasseInput)
    (h : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (p : ↥P) (a : ℤ) :
    (letI : NeZero p.val := ⟨(hp p.val p.property).ne_zero⟩
    |(∑ b : ZMod p.val, covarianceActualLocalFunction P hp h 1 1 1 (some p)
      (a : ZMod p.val) b) / (p.val : ℝ)|) ≤
      ((h.factorization p.val : ℝ) + 1) *
        (if h.factorization p.val = 2 then
          ((if (p.val : ℤ) ∣ a then (1 : ℝ) else 0) + 1 / (p.val : ℝ)) else 1) := by
  letI : Fact p.val.Prime := ⟨hp p.val p.property⟩
  have hp1 := (hp p.val p.property).not_dvd_one
  have hrow : (∑ b : ZMod p.val, covarianceActualLocalFunction P hp h 1 1 1 (some p)
      (a : ZMod p.val) b) / (p.val : ℝ) = firstPrimeRow p.val (h.factorization p.val) a := by
    simp only [covarianceActualLocalFunction, covarianceHighResidueWeight,
      covariancePrimePairCoefficient, if_neg hp1, one_mul,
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

theorem firstCoefficientUntwistedRow_abs_le (hH : PrimeCubicHasseInput)
    {h : ℕ} (hh : h ≠ 0)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hp3 : ∀ p ∈ P, 3 < p)
    (hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P)
    (a : ℤ) :
    |firstCoefficientGoodRow P hp h 1 a| ≤
      (h.divisors.card : ℝ) * powerfulRowWeight (squarePrimeBase (powerfulPart h)) a := by
  letI : ∀ p : ↥P, NeZero p.val := fun p => ⟨(hp p.val p.property).ne_zero⟩
  let U : ℕ → ℝ := fun p => (h.factorization p : ℝ) + 1
  let V : ℕ → ℝ := fun p => if h.factorization p = 2 then
    ((if (p : ℤ) ∣ a then (1 : ℝ) else 0) + 1 / (p : ℝ)) else 1
  have hUV (p : ℕ) : 0 ≤ U p * V p := by
    dsimp only [U, V]
    split_ifs <;> positivity
  rw [firstCoefficientUntwistedRow_eq_product hh P hp hp3 hhP a,
    Fintype.prod_option, abs_mul, Finset.abs_prod]
  have hsmall :
      |(∑ b : ZMod covarianceSmallModulus,
        covarianceActualLocalFunction P hp h 1 1 1 none
          (a : ZMod covarianceSmallModulus) b) / (covarianceSmallModulus : ℝ)| ≤
        U 2 * U 3 := by
    simpa only [covarianceActualLocalFunction, Nat.factorization_one,
      Finsupp.coe_zero, Pi.zero_apply, U] using
      smallPrimeFirstRow_abs_le (h.factorization 2) (h.factorization 3) (a : ZMod covarianceSmallModulus)
  have hhigh :
      (∏ p : ↥P, |(∑ b : ZMod p.val,
        covarianceActualLocalFunction P hp h 1 1 1 (some p) (a : ZMod p.val) b) / (p.val : ℝ)|) ≤
        ∏ p : ↥P, U p.val * V p.val := by
    apply Finset.prod_le_prod₀ (fun p hp_mem => abs_nonneg _)
    intro p hp_mem
    exact first_untwisted_high_row_abs_le hH h P hp hp3 p a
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



theorem first_untwisted_index_head_support {h : ℕ} :
    ∀ p ∈ h.primeFactors, 3 < p → p ∈ covarianceIndexPrimeSupport h 1 1 1 := by
  intro p hp hp3
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
    (Finset.mem_union_left _ hp), hp3⟩

theorem firstCoefficientUntwistedIndexRow_abs_le (hH : PrimeCubicHasseInput)
    {h : ℕ} (hh : h ≠ 0) (a : ℤ) :
    |firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 1)
      (covarianceIndexPrimeSupport_prime h 1 1 1) h 1 a| ≤
      (h.divisors.card : ℝ) * powerfulRowWeight (squarePrimeBase (powerfulPart h)) a :=
  firstCoefficientUntwistedRow_abs_le hH hh (covarianceIndexPrimeSupport h 1 1 1)
    (covarianceIndexPrimeSupport_prime h 1 1 1) (covarianceIndexPrimeSupport_gt_three h 1 1 1)
    first_untwisted_index_head_support a

theorem firstCoefficientUntwistedFactor_congr {h : ℕ} (hh : h ≠ 0)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hp3 : ∀ p ∈ P, 3 < p)
    (hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P)
    {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD ((∏ i : Option ↥P, covarianceCRTModulus P i : ℕ) : ℤ)])
    (hb : b ≡ b' [ZMOD ((∏ i : Option ↥P, covarianceCRTModulus P i : ℕ) : ℤ)]) :
    covarianceModelPairFactor a b h 1 1 1 = covarianceModelPairFactor a' b' h 1 1 1 := by
  have hlocal (x y : ℤ) := covariance_actual_local_product x y
    (m := h) (n := 1) (q := 1) (g := 1) hh (by decide)
    (by simp) (by simp) P hp hp3 hhP (by simp) (by simp) (by simp)
  simp only [covarianceModelPairFactor, hlocal]
  apply Finset.prod_congr rfl
  intro i _
  have hi : (covarianceCRTModulus P i : ℤ) ∣
      ((∏ j : Option ↥P, covarianceCRTModulus P j : ℕ) : ℤ) := by
    exact_mod_cast Finset.dvd_prod_of_mem (covarianceCRTModulus P) (Finset.mem_univ i)
  rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr (ha.of_dvd hi),
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hb.of_dvd hi)]



theorem covarianceHeadResidue_one_rowMean_eq_firstCoefficientGoodRow {h : ℕ}
    (hh : h ≠ 0) (hr : squarefreePart h = 1)
    [NeZero (covarianceHeadPeriod 1 (powerfulPart h))] (a : ℤ) :
    periodicRowMean (covarianceHeadResidue 1 (powerfulPart h) h 1 1 1)
      (a : ZMod (covarianceHeadPeriod 1 (powerfulPart h))) =
        (firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 1)
          (covarianceIndexPrimeSupport_prime h 1 1 1) h 1 a : ℂ) := by
  let P := covarianceIndexPrimeSupport h 1 1 1
  let D := ∏ i : Option ↥P, covarianceCRTModulus P i
  let c := covarianceHeadPeriod 1 (powerfulPart h)
  letI : NeZero D := ⟨covarianceCRTProduct_ne_zero P
    (covarianceIndexPrimeSupport_prime h 1 1 1)⟩
  have hp3 := covarianceIndexPrimeSupport_gt_three h 1 1 1
  have hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P := first_untwisted_index_head_support
  have hhead : squarefreePart (h * 1) ∣ 1 := by simp only [mul_one, hr, dvd_refl]
  have hdc : D ∣ c := by
    simpa only [D, P, c, mul_one] using covariance_index_period_dvd_head
      hh (by decide : (1 : ℕ) ≠ 0) (dvd_refl 1) (dvd_refl 1) hhead
  let F : ZMod D → ℂ := fun b => (covarianceModelPairFactor a b.val h 1 1 1 : ℂ)
  have hrep (x : ℤ) : ((x : ZMod D).val : ℤ) ≡ x [ZMOD D] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ D).mp
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hF (b : ℕ) : F (b : ZMod D) = (covarianceModelPairFactor a b h 1 1 1 : ℂ) := by
    simpa only [F, Int.cast_natCast] using congrArg (fun x : ℝ => (x : ℂ))
      (firstCoefficientUntwistedFactor_congr hh P
        (covarianceIndexPrimeSupport_prime h 1 1 1) hp3 hhP
        (Int.ModEq.refl a) (hrep b))
  have hres (b : ZMod c) :
      covarianceHeadResidue 1 (powerfulPart h) h 1 1 1 (a : ZMod c) b =
        (covarianceModelPairFactor a b.val h 1 1 1 : ℂ) := by
    have haHead : ((a : ZMod c).val : ℤ) ≡ a [ZMOD c] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ c).mp
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    change (covarianceModelPairFactor ((a : ZMod c).val : ℤ) (b.val : ℤ) h 1 1 1 : ℂ) =
      (covarianceModelPairFactor a (b.val : ℤ) h 1 1 1 : ℂ)
    exact congrArg (fun x : ℝ => (x : ℂ))
      (covarianceModelPairFactor_head_congr (m := h) (n := 1) (q := 1) (g := 1)
        (ell := 1) hh (by decide) (by simp) (by simp) (by simp) (by simp)
        (dvd_refl 1) (dvd_refl 1) hhead
        (by simpa only [mul_one, c] using haHead) (Int.ModEq.refl (b.val : ℤ)))
  change (∑ b : ZMod c,
    covarianceHeadResidue 1 (powerfulPart h) h 1 1 1 (a : ZMod c) b) / (c : ℂ) = _
  calc
    _ = (∑ b : ZMod c, F (b.val : ZMod D)) / (c : ℂ) := by simp only [hres, hF]
    _ = (∑ b : ZMod D, F b) / (D : ℂ) := periodic_reduction_row_mean hdc F
    _ = _ := by
      simp only [firstCoefficientGoodRow, Complex.ofReal_div,
        Complex.ofReal_sum, Complex.ofReal_natCast, F, D, P]

theorem untwistedHeadRow_norm_le (hH : PrimeCubicHasseInput)
    {h : ℕ} (hh : h ≠ 0) (hr : squarefreePart h = 1)
    [NeZero (covarianceHeadPeriod 1 (powerfulPart h))] (a : ℤ) :
    ‖periodicRowMean (covarianceHeadResidue 1 (powerfulPart h) h 1 1 1)
      (a : ZMod (covarianceHeadPeriod 1 (powerfulPart h)))‖ ≤
      (h.divisors.card : ℝ) * powerfulRowWeight (squarePrimeBase (powerfulPart h)) a := by
  rw [covarianceHeadResidue_one_rowMean_eq_firstCoefficientGoodRow hh hr,
    Complex.norm_real, Real.norm_eq_abs]
  exact firstCoefficientUntwistedIndexRow_abs_le hH hh a

#print axioms covarianceModelPairFactor_untwisted
#print axioms firstCoefficientUntwistedRow_eq_product
#print axioms first_untwisted_high_row_abs_le
#print axioms firstCoefficientUntwistedRow_abs_le
#print axioms first_untwisted_index_head_support
#print axioms firstCoefficientUntwistedIndexRow_abs_le
#print axioms firstCoefficientUntwistedFactor_congr
#print axioms covarianceHeadResidue_one_rowMean_eq_firstCoefficientGoodRow
#print axioms untwistedHeadRow_norm_le

end EllipticFirstMoment
