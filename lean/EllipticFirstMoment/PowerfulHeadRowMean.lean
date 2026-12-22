import EllipticFirstMoment.PowerfulRowBound
import EllipticFirstMoment.PeriodicRowCompletion

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Identifying the actual powerful-head row mean

The b-row of the original function on c0*lcm(d,rad(s)) is reduced
exactly to the CRT row used in PowerfulRowBound. The integer a is kept
unchanged, including a=0. The Jacobi coefficient deletes d dividing h
before the row saving is used. No periodicity or row identity is supplied
as an assumption. Source awaiting independent review and compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem periodic_reduction_row_mean {c d : ℕ} [NeZero c] [NeZero d]
    (hdc : d ∣ c) (F : ZMod d → ℂ) :
    (∑ b : ZMod c, F (b.val : ZMod d)) / (c : ℂ) =
      (∑ b : ZMod d, F b) / (d : ℂ) := by
  have hc : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have he := covariance_reduction_complete_mean hdc (fun _ b => F b)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at he
  calc
    _ = ((c : ℂ) * ∑ b : ZMod c, F (b.val : ZMod d)) / (c : ℂ) ^ 2 := by
      field_simp [hc] <;> ring
    _ = ((d : ℂ) * ∑ b : ZMod d, F b) / (d : ℂ) ^ 2 := he
    _ = _ := by field_simp [hd] <;> ring

theorem firstCoefficientGoodFactor_congr {h d : ℕ} (hh : h ≠ 0)
    (hd : d.Prime) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hp3 : ∀ p ∈ P, 3 < p)
    (hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P) (hdP : d.primeFactors ⊆ P)
    {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD ((∏ i : Option ↥P, covarianceCRTModulus P i : ℕ) : ℤ)])
    (hb : b ≡ b' [ZMOD ((∏ i : Option ↥P, covarianceCRTModulus P i : ℕ) : ℤ)]) :
    covarianceModelPairFactor a b h 1 1 d = covarianceModelPairFactor a' b' h 1 1 d := by
  have hlocal (x y : ℤ) := covariance_actual_local_product x y
    (m := h) (n := 1) (q := 1) (g := d) hh (by decide)
    (by simp) hd.squarefree P hp hp3 hhP (by simp) (by simp) hdP
  simp only [covarianceModelPairFactor, hlocal]
  apply Finset.prod_congr rfl
  intro i _
  have hi : (covarianceCRTModulus P i : ℤ) ∣
      ((∏ j : Option ↥P, covarianceCRTModulus P j : ℕ) : ℤ) := by
    exact_mod_cast Finset.dvd_prod_of_mem (covarianceCRTModulus P) (Finset.mem_univ i)
  rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr (ha.of_dvd hi),
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hb.of_dvd hi)]

theorem first_index_head_support {h d : ℕ} (hd : d.Prime) (hd3 : 3 < d) :
    (∀ p ∈ h.primeFactors, 3 < p → p ∈ covarianceIndexPrimeSupport h 1 1 d) ∧
      d.primeFactors ⊆ covarianceIndexPrimeSupport h 1 1 d := by
  constructor
  · intro p hp hp3
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_union_left _ hp), hp3⟩
  · intro p hp
    have hp3 : 3 < p := by
      have hpd : p = d := (Nat.prime_dvd_prime_iff_eq
        (Nat.prime_of_mem_primeFactors hp) hd).mp (Nat.dvd_of_mem_primeFactors hp)
      simpa only [hpd] using hd3
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_union_right _ hp), hp3⟩

theorem covarianceHeadResidue_rowMean_eq_firstCoefficientGoodRow {h d : ℕ}
    (hd : d.Prime) (hd3 : 3 < d) (hh : h ≠ 0) (hr : squarefreePart h = 1)
    [NeZero (covarianceHeadPeriod d (powerfulPart h))] (a : ℤ) :
    periodicRowMean (covarianceHeadResidue d (powerfulPart h) h 1 1 d)
      (a : ZMod (covarianceHeadPeriod d (powerfulPart h))) =
        (firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 d)
          (covarianceIndexPrimeSupport_prime h 1 1 d) h d a : ℂ) := by
  let P := covarianceIndexPrimeSupport h 1 1 d
  let D := ∏ i : Option ↥P, covarianceCRTModulus P i
  let c := covarianceHeadPeriod d (powerfulPart h)
  letI : NeZero D := ⟨covarianceCRTProduct_ne_zero P
    (covarianceIndexPrimeSupport_prime h 1 1 d)⟩
  have hp3 := covarianceIndexPrimeSupport_gt_three h 1 1 d
  have hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ P := (first_index_head_support hd hd3).1
  have hdP : d.primeFactors ⊆ P := (first_index_head_support hd hd3).2
  have hdHigh : ∀ p ∈ d.primeFactors, 3 < p := fun p hp => hp3 p (hdP hp)
  have hhead : squarefreePart (h * 1) ∣ d := by simp only [mul_one, hr, one_dvd]
  have hdc : D ∣ c := by
    simpa only [D, P, c, mul_one] using covariance_index_period_dvd_head
      hh (by decide : (1 : ℕ) ≠ 0) (one_dvd d) (dvd_refl d) hhead
  let F : ZMod D → ℂ := fun b => (covarianceModelPairFactor a b.val h 1 1 d : ℂ)
  have hrep (x : ℤ) : ((x : ZMod D).val : ℤ) ≡ x [ZMOD D] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ D).mp
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hF (b : ℕ) : F (b : ZMod D) = (covarianceModelPairFactor a b h 1 1 d : ℂ) := by
    simpa only [F, Int.cast_natCast] using congrArg (fun x : ℝ => (x : ℂ))
      (firstCoefficientGoodFactor_congr hh hd P
        (covarianceIndexPrimeSupport_prime h 1 1 d) hp3 hhP hdP
        (Int.ModEq.refl a) (hrep b))
  have hres (b : ZMod c) :
      covarianceHeadResidue d (powerfulPart h) h 1 1 d (a : ZMod c) b =
        (covarianceModelPairFactor a b.val h 1 1 d : ℂ) := by
    have haHead : ((a : ZMod c).val : ℤ) ≡ a [ZMOD c] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ c).mp
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    change (covarianceModelPairFactor ((a : ZMod c).val : ℤ) (b.val : ℤ) h 1 1 d : ℂ) =
      (covarianceModelPairFactor a (b.val : ℤ) h 1 1 d : ℂ)
    exact congrArg (fun x : ℝ => (x : ℂ))
      (covarianceModelPairFactor_head_congr (m := h) (n := 1) (q := 1) (g := d)
        (ell := d) hh (by decide) (by simp) hd.squarefree (by simp) hdHigh
        (one_dvd d) (dvd_refl d) hhead
        (by simpa only [mul_one, c] using haHead) (Int.ModEq.refl (b.val : ℤ)))
  change (∑ b : ZMod c,
    covarianceHeadResidue d (powerfulPart h) h 1 1 d (a : ZMod c) b) / (c : ℂ) = _
  calc
    _ = (∑ b : ZMod c, F (b.val : ZMod D)) / (c : ℂ) := by simp only [hres, hF]
    _ = (∑ b : ZMod D, F b) / (D : ℂ) := periodic_reduction_row_mean hdc F
    _ = _ := by
      simp only [firstCoefficientGoodRow, Complex.ofReal_div,
        Complex.ofReal_sum, Complex.ofReal_natCast, F, D, P]

theorem jacobi_head_zero_of_prime_dvd {h d : ℕ} (hd : d.Prime) (hdh : d ∣ h) :
    jacobiSym (h : ℤ) d = 0 := by
  apply jacobiSym.eq_zero_iff.mpr
  refine ⟨hd.ne_zero, ?_⟩
  intro hgcd
  have hcop : h.Coprime d := by
    simpa only [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one] using hgcd
  exact (hd.coprime_iff_not_dvd.mp hcop.symm) hdh

theorem primeTwistedHeadRow_norm_le (hH : PrimeCubicHasseInput)
    {h d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hh : h ≠ 0) (hr : squarefreePart h = 1)
    [NeZero (covarianceHeadPeriod d (powerfulPart h))] (a : ℤ) :
    ‖(jacobiSym (h : ℤ) d : ℂ) *
      periodicRowMean (covarianceHeadResidue d (powerfulPart h) h 1 1 d)
        (a : ZMod (covarianceHeadPeriod d (powerfulPart h)))‖ ≤
      (h.divisors.card : ℝ) * powerfulRowWeight (squarePrimeBase (powerfulPart h)) a := by
  by_cases hdh : d ∣ h
  · simp only [jacobi_head_zero_of_prime_dvd hd hdh, Int.cast_zero, zero_mul, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (powerfulRowWeight_nonneg _ _)
  rw [covarianceHeadResidue_rowMean_eq_firstCoefficientGoodRow hd hd3 hh hr,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hχ : ‖(jacobiSym (h : ℤ) d : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (h : ℤ) d with he | he | he <;> rw [he] <;> norm_num
  have hhP : ∀ p ∈ h.primeFactors, 3 < p → p ∈ covarianceIndexPrimeSupport h 1 1 d :=
    (first_index_head_support hd hd3).1
  have hdP : d.primeFactors ⊆ covarianceIndexPrimeSupport h 1 1 d :=
    (first_index_head_support hd hd3).2
  calc
    _ ≤ 1 * |firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 d)
        (covarianceIndexPrimeSupport_prime h 1 1 d) h d a| :=
      mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ _ := by
      simpa only [one_mul] using firstCoefficientGoodRow_abs_le hH hh hd hdh
        (covarianceIndexPrimeSupport h 1 1 d) (covarianceIndexPrimeSupport_prime h 1 1 d)
        (covarianceIndexPrimeSupport_gt_three h 1 1 d) hhP hdP a

#print axioms periodic_reduction_row_mean
#print axioms firstCoefficientGoodFactor_congr
#print axioms first_index_head_support
#print axioms covarianceHeadResidue_rowMean_eq_firstCoefficientGoodRow
#print axioms jacobi_head_zero_of_prime_dvd
#print axioms primeTwistedHeadRow_norm_le

end EllipticFirstMoment
