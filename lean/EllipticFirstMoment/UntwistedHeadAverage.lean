import EllipticFirstMoment.UntwistedPowerfulRow
import EllipticFirstMoment.PowerfulHeadRowAverage

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-!
# The original untwisted powerful-head average

This is the actual finite sum of formalCoefficient0, with no condition
of good reduction at an artificial prime. In particular it is not the
prime-twisted average evaluated at d=1. The coefficient, its actual CRT
row and its row-zero remainder are connected by exact identities.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def untwistedHeadAverage (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (β : ℕ → ℂ) (H : Finset ℕ) : ℂ :=
  (∑' z : ℤ × ℤ, w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
    ∑ h ∈ H, β h * (formalCoefficient0 z.1 z.2 h : ℂ) / (Real.sqrt h : ℂ)) /
      ((A * B : ℝ) : ℂ)

theorem untwistedHeadAverage_eq_row_and_remainder (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (β : ℕ → ℂ) (H : Finset ℕ) :
    untwistedHeadAverage w A B β H =
      (∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) * firstHeadRowAverage w A B h 1) +
      ∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) * firstHeadRemainderAverage w A B h 1 := by
  let F : ℕ → ℤ × ℤ → ℂ := fun h z =>
    (covarianceModelPairFactor z.1 z.2 h 1 1 1 : ℂ) *
      w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)
  have hs (h : ℕ) : Summable (F h) := by
    have hb (z : ℤ × ℤ) : ‖(covarianceModelPairFactor z.1 z.2 h 1 1 1 : ℂ)‖ ≤
        (h.divisors.card : ℝ) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, Nat.divisors_one,
        Finset.card_singleton, Nat.cast_one, mul_one] using
        covarianceModelPairFactor_abs_le hH z.1 z.2 h 1 1 1
    simpa only [F, mul_comm] using
      (schwartz_model_product_norm_summable w A B hA hB _ hb).of_norm
  have he (z : ℤ × ℤ) :
      w ((z.1 : ℝ) / A, (z.2 : ℝ) / B) *
        (∑ h ∈ H, β h * (formalCoefficient0 z.1 z.2 h : ℂ) / (Real.sqrt h : ℂ)) =
      ∑ h ∈ H, (β h / (Real.sqrt h : ℂ)) * F h z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    dsimp only [F]
    rw [covarianceModelPairFactor_untwisted]
    ring
  unfold untwistedHeadAverage
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun h _ => (hs h).mul_left _), Finset.sum_div,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  rw [tsum_mul_left]
  dsimp only [F, firstHeadRemainderAverage]
  ring

theorem firstHeadRemainderAverage_one_eq_periodic (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {h : ℕ} (hh : h ≠ 0) (hr : squarefreePart h = 1)
    [NeZero (covarianceHeadPeriod 1 (powerfulPart h))] :
    firstHeadRemainderAverage w A B h 1 =
      (∑' z : ℤ × ℤ,
        periodicRowRemainder (covarianceHeadResidue 1 (powerfulPart h) h 1 1 1)
          (z.1 : ZMod (covarianceHeadPeriod 1 (powerfulPart h)))
          (z.2 : ZMod (covarianceHeadPeriod 1 (powerfulPart h))) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) := by
  let F : ℤ × ℤ → ℂ := fun z => (covarianceModelPairFactor z.1 z.2 h 1 1 1 : ℂ) *
    w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)
  let R : ℤ × ℤ → ℂ := fun z =>
    (firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 1)
      (covarianceIndexPrimeSupport_prime h 1 1 1) h 1 z.1 : ℂ) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)
  have hsF : Summable F := by
    have hb (z : ℤ × ℤ) : ‖(covarianceModelPairFactor z.1 z.2 h 1 1 1 : ℂ)‖ ≤
        (h.divisors.card : ℝ) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, Nat.divisors_one,
        Finset.card_singleton, Nat.cast_one, mul_one] using
        covarianceModelPairFactor_abs_le hH z.1 z.2 h 1 1 1
    simpa only [F, mul_comm] using
      (schwartz_model_product_norm_summable w A B hA hB _ hb).of_norm
  have hsR : Summable R := by
    have hb (z : ℤ × ℤ) :
        ‖(firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 1)
          (covarianceIndexPrimeSupport_prime h 1 1 1) h 1 z.1 : ℂ)‖ ≤
          (h.divisors.card : ℝ) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        firstCoefficientIndexRow_abs_le_divisors hH h 1 z.1
    simpa only [R, mul_comm] using
      (schwartz_model_product_norm_summable w A B hA hB _ hb).of_norm
  have hhead : squarefreePart (h * 1) ∣ 1 := by simp only [mul_one, hr, dvd_refl]
  have hres (z : ℤ × ℤ) :
      covarianceHeadResidue 1 (powerfulPart h) h 1 1 1
        (z.1 : ZMod (covarianceHeadPeriod 1 (powerfulPart h)))
        (z.2 : ZMod (covarianceHeadPeriod 1 (powerfulPart h))) =
          (covarianceModelPairFactor z.1 z.2 h 1 1 1 : ℂ) := by
    let c := covarianceHeadPeriod 1 (powerfulPart h)
    have hrep (x : ℤ) : ((x : ZMod c).val : ℤ) ≡ x [ZMOD c] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ c).mp
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    change (covarianceModelPairFactor ((z.1 : ZMod c).val : ℤ)
      ((z.2 : ZMod c).val : ℤ) h 1 1 1 : ℂ) = _
    exact congrArg (fun x : ℝ => (x : ℂ))
      (covarianceModelPairFactor_head_congr (m := h) (n := 1) (q := 1) (g := 1)
        (ell := 1) hh (by decide) (by simp) (by simp) (by simp) (by simp)
        (dvd_refl 1) (dvd_refl 1) hhead
        (by simpa only [mul_one, c] using hrep z.1)
        (by simpa only [mul_one, c] using hrep z.2))
  symm
  calc
    _ = (∑' z : ℤ × ℤ, (F z - R z)) / ((A * B : ℝ) : ℂ) := by
      congr 1
      apply tsum_congr
      intro z
      rw [periodicRowRemainder, hres,
        covarianceHeadResidue_one_rowMean_eq_firstCoefficientGoodRow hh hr]
      dsimp only [F, R]
      ring
    _ = ((∑' z, F z) - ∑' z, R z) / ((A * B : ℝ) : ℂ) := by rw [hsF.tsum_sub hsR]
    _ = _ := by dsimp only [firstHeadRemainderAverage, firstHeadRowAverage, F, R]; ring

theorem firstHeadRowAverage_one_bound (hH : PrimeCubicHasseInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) {K A B : ℝ} (hK : 0 ≤ K) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hsupport : ∀ z, w z ≠ 0 → |z.1| ≤ K ∧ |z.2| ≤ K) {h : ℕ} (hh : h ≠ 0) :
    ‖firstHeadRowAverage w A B h 1‖ ≤
      (2 * K + 1) ^ 2 * (h.divisors.card : ℝ) * (SchwartzMap.seminorm ℂ 0 0) w *
        ((squarePrimeBase (powerfulPart h)).divisors.card : ℝ) *
          (1 / (squarePrimeBase (powerfulPart h) : ℝ) + 1 / A) := by
  let R : ℤ → ℂ := fun a =>
    (firstCoefficientGoodRow (covarianceIndexPrimeSupport h 1 1 1)
      (covarianceIndexPrimeSupport_prime h 1 1 1) h 1 a : ℂ)
  have hR (a : ℤ) : ‖R a‖ ≤
      (h.divisors.card : ℝ) * powerfulRowWeight (squarePrimeBase (powerfulPart h)) a := by
    simpa only [R, Complex.norm_real, Real.norm_eq_abs] using
      firstCoefficientUntwistedIndexRow_abs_le hH hh a
  exact compact_schwartz_powerfulRow_lattice_bound (squarePrimeBase_squarefree _)
    hK hA hB (Nat.cast_nonneg _) R hR w hsupport

#print axioms untwistedHeadAverage
#print axioms untwistedHeadAverage_eq_row_and_remainder
#print axioms firstHeadRemainderAverage_one_eq_periodic
#print axioms firstHeadRowAverage_one_bound

end EllipticFirstMoment
