import EllipticFirstMoment.PowerfulHeadRowMean
import EllipticFirstMoment.PowerfulRowLattice

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-!
# The actual lattice row and its Poisson remainder

The original normalized h-th coefficient average is split into its
actual b-row average and its remainder. The first is bounded using
the compact support and the row divisor weight. The second is bounded
by the proved row-zero Poisson theorem, retaining c/B+c^2/(AB).
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem firstCoefficientIndexRow_abs_le_divisors (hH : PrimeCubicHasseInput)
    (h d : ℕ) (a : ℤ) :
    |firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 d)
      (covarianceIndexPrimeSupport_prime h 1 1 d) h d a| ≤ (h.divisors.card : ℝ) := by
  let P := covarianceIndexPrimeSupport h 1 1 d
  let D := ∏ i : Option ↥P, covarianceCRTModulus P i
  letI : NeZero D := ⟨covarianceCRTProduct_ne_zero P
    (covarianceIndexPrimeSupport_prime h 1 1 d)⟩
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  unfold firstCoefficientGoodRow
  rw [abs_div, abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  calc
    _ ≤ ∑ b : ZMod D, |covarianceModelPairFactor a b.val h 1 1 d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : ZMod D, (h.divisors.card : ℝ) := by
      apply Finset.sum_le_sum
      intro b hb
      simpa only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, mul_one] using
        covarianceModelPairFactor_abs_le hH a b.val h 1 1 d
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

noncomputable def firstHeadRowAverage (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (h d : ℕ) : ℂ :=
  (∑' z : ℤ × ℤ, (firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 d)
      (covarianceIndexPrimeSupport_prime h 1 1 d) h d z.1 : ℂ) *
    w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ)

noncomputable def firstHeadRemainderAverage (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (h d : ℕ) : ℂ :=
  (∑' z : ℤ × ℤ, (covarianceModelPairFactor z.1 z.2 h 1 1 d : ℂ) *
    w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) -
      firstHeadRowAverage w A B h d

theorem firstHeadRemainderAverage_eq_periodic (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hh : h ≠ 0) (hr : squarefreePart h = 1)
    [NeZero (covarianceHeadPeriod d (powerfulPart h))] :
    firstHeadRemainderAverage w A B h d =
      (∑' z : ℤ × ℤ,
        periodicRowRemainder (covarianceHeadResidue d (powerfulPart h) h 1 1 d)
          (z.1 : ZMod (covarianceHeadPeriod d (powerfulPart h)))
          (z.2 : ZMod (covarianceHeadPeriod d (powerfulPart h))) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) := by
  let F : ℤ × ℤ → ℂ := fun z => (covarianceModelPairFactor z.1 z.2 h 1 1 d : ℂ) *
    w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)
  let R : ℤ × ℤ → ℂ := fun z =>
    (firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 d)
      (covarianceIndexPrimeSupport_prime h 1 1 d) h d z.1 : ℂ) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)
  have hsF : Summable F := by
    have hb (z : ℤ × ℤ) : ‖(covarianceModelPairFactor z.1 z.2 h 1 1 d : ℂ)‖ ≤
        (h.divisors.card : ℝ) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, Nat.divisors_one,
        Finset.card_singleton, Nat.cast_one, mul_one] using
        covarianceModelPairFactor_abs_le hH z.1 z.2 h 1 1 d
    simpa only [F, mul_comm] using
      (schwartz_model_product_norm_summable w A B hA hB _ hb).of_norm
  have hsR : Summable R := by
    have hb (z : ℤ × ℤ) :
        ‖(firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 d)
          (covarianceIndexPrimeSupport_prime h 1 1 d) h d z.1 : ℂ)‖ ≤
          (h.divisors.card : ℝ) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        firstCoefficientIndexRow_abs_le_divisors hH h d z.1
    simpa only [R, mul_comm] using
      (schwartz_model_product_norm_summable w A B hA hB _ hb).of_norm
  have hdHigh : ∀ p ∈ d.primeFactors, 3 < p := fun p hp =>
    covarianceIndexPrimeSupport_gt_three h 1 1 d p ((first_index_head_support hd hd3).2 hp)
  have hhead : squarefreePart (h * 1) ∣ d := by simp only [mul_one, hr, one_dvd]
  have hres (z : ℤ × ℤ) :
      covarianceHeadResidue d (powerfulPart h) h 1 1 d
        (z.1 : ZMod (covarianceHeadPeriod d (powerfulPart h)))
        (z.2 : ZMod (covarianceHeadPeriod d (powerfulPart h))) =
          (covarianceModelPairFactor z.1 z.2 h 1 1 d : ℂ) := by
    let c := covarianceHeadPeriod d (powerfulPart h)
    have hrep (x : ℤ) : ((x : ZMod c).val : ℤ) ≡ x [ZMOD c] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ c).mp
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    change (covarianceModelPairFactor ((z.1 : ZMod c).val : ℤ)
      ((z.2 : ZMod c).val : ℤ) h 1 1 d : ℂ) = _
    exact congrArg (fun x : ℝ => (x : ℂ))
      (covarianceModelPairFactor_head_congr (m := h) (n := 1) (q := 1) (g := d)
        (ell := d) hh (by decide) (by simp) hd.squarefree (by simp) hdHigh
        (one_dvd d) (dvd_refl d) hhead
        (by simpa only [mul_one, c] using hrep z.1)
        (by simpa only [mul_one, c] using hrep z.2))
  symm
  calc
    _ = (∑' z : ℤ × ℤ, (F z - R z)) / ((A * B : ℝ) : ℂ) := by
      congr 1
      apply tsum_congr
      intro z
      rw [periodicRowRemainder, hres,
        covarianceHeadResidue_rowMean_eq_firstCoefficientGoodRow hd hd3 hh hr]
      dsimp only [F, R]
      ring
    _ = ((∑' z, F z) - ∑' z, R z) / ((A * B : ℝ) : ℂ) := by rw [hsF.tsum_sub hsR]
    _ = _ := by dsimp only [firstHeadRemainderAverage, firstHeadRowAverage, F, R]; ring

theorem firstHeadRemainderAverage_bound (poisson : StandardPoissonTwo)
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hh : h ≠ 0) (hr : squarefreePart h = 1) :
    ‖firstHeadRemainderAverage w A B h d‖ ≤
      (16 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) *
          (2 * (h.divisors.card : ℝ)) *
          (2 * covarianceHeadPeriod d (powerfulPart h) / B +
            4 * (covarianceHeadPeriod d (powerfulPart h) : ℝ) ^ 2 / (A * B)) := by
  let c := covarianceHeadPeriod d (powerfulPart h)
  letI : NeZero c := ⟨(covarianceHeadPeriod_pos hd.pos _).ne'⟩
  rw [firstHeadRemainderAverage_eq_periodic hH w hA hB hd hd3 hh hr]
  apply periodic_row_remainder_poisson_bound poisson w hA hB c
    (covarianceHeadResidue d (powerfulPart h) h 1 1 d) (Nat.cast_nonneg _)
  intro a b
  simpa only [covarianceHeadResidue, Complex.norm_real, Real.norm_eq_abs,
    Nat.divisors_one, Finset.card_singleton, Nat.cast_one, mul_one] using
    covarianceModelPairFactor_abs_le hH a.val b.val h 1 1 d

theorem primeTwistedFirstHeadRowAverage_bound (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {K A B : ℝ} (hK : 0 ≤ K) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hsupport : ∀ z, w z ≠ 0 → |z.1| ≤ K ∧ |z.2| ≤ K)
    {h d : ℕ} (hd : d.Prime) (hd3 : 3 < d) (hh : h ≠ 0) (hr : squarefreePart h = 1) :
    ‖(jacobiSym (h : ℤ) d : ℂ) * firstHeadRowAverage w A B h d‖ ≤
      (2 * K + 1) ^ 2 * (h.divisors.card : ℝ) * (SchwartzMap.seminorm ℂ 0 0) w *
        ((squarePrimeBase (powerfulPart h)).divisors.card : ℝ) *
          (1 / (squarePrimeBase (powerfulPart h) : ℝ) + 1 / A) := by
  let c := covarianceHeadPeriod d (powerfulPart h)
  letI : NeZero c := ⟨(covarianceHeadPeriod_pos hd.pos _).ne'⟩
  let R : ℤ → ℂ := fun a => (jacobiSym (h : ℤ) d : ℂ) *
    (firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 d)
      (covarianceIndexPrimeSupport_prime h 1 1 d) h d a : ℂ)
  have hR (a : ℤ) : ‖R a‖ ≤
      (h.divisors.card : ℝ) * powerfulRowWeight (squarePrimeBase (powerfulPart h)) a := by
    simpa only [covarianceHeadResidue_rowMean_eq_firstCoefficientGoodRow hd hd3 hh hr, R] using
      primeTwistedHeadRow_norm_le hH hd hd3 hh hr a
  have he : (jacobiSym (h : ℤ) d : ℂ) * firstHeadRowAverage w A B h d =
      (∑' z : ℤ × ℤ, R z.1 * w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) /
        ((A * B : ℝ) : ℂ) := by
    unfold firstHeadRowAverage
    rw [← mul_div_assoc, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro z
    dsimp only [R]
    ring
  rw [he]
  exact compact_schwartz_powerfulRow_lattice_bound (squarePrimeBase_squarefree _)
    hK hA hB (Nat.cast_nonneg _) R hR w hsupport

theorem primeTwistedHeadAverage_eq_row_and_remainder (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {d : ℕ} (hd : d.Prime) (β : ℕ → ℂ) (H : Finset ℕ) :
    primeTwistedHeadAverage w A B d β H =
      (∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        firstHeadRowAverage w A B h d) +
      ∑ h ∈ H, (β h * (jacobiSym (h : ℤ) d : ℂ) / (Real.sqrt h : ℂ)) *
        firstHeadRemainderAverage w A B h d := by
  rw [primeTwistedHeadAverage_eq_sum hH w hA hB hd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  dsimp only [firstHeadRemainderAverage]
  ring

#print axioms firstCoefficientIndexRow_abs_le_divisors
#print axioms firstHeadRowAverage
#print axioms firstHeadRemainderAverage
#print axioms firstHeadRemainderAverage_eq_periodic
#print axioms firstHeadRemainderAverage_bound
#print axioms primeTwistedFirstHeadRowAverage_bound
#print axioms primeTwistedHeadAverage_eq_row_and_remainder

end EllipticFirstMoment
