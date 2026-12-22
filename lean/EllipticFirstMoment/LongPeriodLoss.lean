import EllipticFirstMoment.PolynomialFullHeadSummation

set_option autoImplicit false

/-!
# Uniform period loss for the actual long-polynomial heads

The proved bound for the actual period times N/h removes the varying
head from the auxiliary small power. The same common factor can then
be extracted from a finite nonnegative weighted sum, or from a finite
complex sum after inserting separately proved bounds for its terms.
These are assembly lemmas, with the pointwise bounds explicit.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

namespace LongPeriodLoss

theorem period_height_length_rpow_le {h : ℕ} (hh : 0 < h)
    {Y N η : ℝ} (hY : 0 ≤ Y) (hN : 0 ≤ N) (hη : 0 ≤ η) :
    ((formalCoefficientPeriodNat h : ℝ) * Y * (N / (h : ℝ))) ^ η ≤
      PolynomialFullHead.periodConstant ^ η * (Y * N) ^ η := by
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hbase : (formalCoefficientPeriodNat h : ℝ) * Y * (N / (h : ℝ)) ≤
      PolynomialFullHead.periodConstant * (Y * N) := by
    calc
      _ = Y * ((formalCoefficientPeriodNat h : ℝ) * (N / (h : ℝ))) := by ring
      _ ≤ Y * (PolynomialFullHead.periodConstant * N) :=
        mul_le_mul_of_nonneg_left (PolynomialFullHead.period_length_le hh hN) hY
      _ = _ := by ring
  calc
    _ ≤ (PolynomialFullHead.periodConstant * (Y * N)) ^ η :=
      Real.rpow_le_rpow (by positivity) hbase hη
    _ = _ := Real.mul_rpow PolynomialFullHead.periodConstant_pos.le (mul_nonneg hY hN)

theorem sum_weighted_period_loss_le (s : Finset ℕ)
    (hs : ∀ h ∈ s, 0 < h) {Y N η : ℝ}
    (hY : 0 ≤ Y) (hN : 0 ≤ N) (hη : 0 ≤ η)
    (a : ℕ → ℝ) (ha : ∀ h ∈ s, 0 ≤ a h) :
    (∑ h ∈ s, a h *
      ((formalCoefficientPeriodNat h : ℝ) * Y * (N / (h : ℝ))) ^ η) ≤
      (PolynomialFullHead.periodConstant ^ η * (Y * N) ^ η) * ∑ h ∈ s, a h := by
  calc
    _ ≤ ∑ h ∈ s, a h *
        (PolynomialFullHead.periodConstant ^ η * (Y * N) ^ η) :=
      Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left
        (period_height_length_rpow_le (hs h hh) hY hN hη) (ha h hh))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring

theorem norm_sum_le_of_period_loss (s : Finset ℕ)
    (hs : ∀ h ∈ s, 0 < h) {Y N η : ℝ}
    (hY : 0 ≤ Y) (hN : 0 ≤ N) (hη : 0 ≤ η)
    (f : ℕ → ℂ) (a : ℕ → ℝ) (ha : ∀ h ∈ s, 0 ≤ a h)
    (hf : ∀ h ∈ s, ‖f h‖ ≤ a h *
      ((formalCoefficientPeriodNat h : ℝ) * Y * (N / (h : ℝ))) ^ η) :
    ‖∑ h ∈ s, f h‖ ≤
      (PolynomialFullHead.periodConstant ^ η * (Y * N) ^ η) * ∑ h ∈ s, a h := by
  calc
    _ ≤ ∑ h ∈ s, ‖f h‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ s, a h *
        ((formalCoefficientPeriodNat h : ℝ) * Y * (N / (h : ℝ))) ^ η :=
      Finset.sum_le_sum hf
    _ ≤ _ := sum_weighted_period_loss_le s hs hY hN hη a ha

end LongPeriodLoss

#print axioms LongPeriodLoss.period_height_length_rpow_le
#print axioms LongPeriodLoss.sum_weighted_period_loss_le
#print axioms LongPeriodLoss.norm_sum_le_of_period_loss

end EllipticFirstMoment
