import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Real.Basic
import EllipticFirstMoment.DivisorGrowth

/-! Exact finite integer-box counts, including removal of zero. -/

namespace EllipticFirstMoment

open Finset

theorem int_mem_centered_interval {A : ℝ} {x : ℤ} (hx : |(x : ℝ)| ≤ A) :
    x ∈ Icc (-⌊A⌋) ⌊A⌋ := by
  apply mem_Icc.mpr
  have hu : x ≤ ⌊A⌋ := Int.le_floor.mpr ((le_abs_self (x : ℝ)).trans hx)
  have hl : -x ≤ ⌊A⌋ := Int.le_floor.mpr (by
    push_cast
    exact (neg_le_abs (x : ℝ)).trans hx)
  omega

theorem integer_box_card_le {A : ℝ} (hA : 0 ≤ A) (s : Finset ℤ)
    (hs : ∀ x ∈ s, |(x : ℝ)| ≤ A) : (s.card : ℝ) ≤ 2 * A + 1 := by
  have hN : 0 ≤ ⌊A⌋ := Int.floor_nonneg.mpr hA
  have hsub : s ⊆ Icc (-⌊A⌋) ⌊A⌋ := fun x hx => int_mem_centered_interval (hs x hx)
  have hc : ((Icc (-⌊A⌋) ⌊A⌋).card : ℤ) = 2 * ⌊A⌋ + 1 := by
    rw [Int.card_Icc_of_le (a := -⌊A⌋) (b := ⌊A⌋) (by omega)]
    ring
  have hcount : (s.card : ℤ) ≤ 2 * ⌊A⌋ + 1 := by
    rw [← hc]
    exact_mod_cast card_le_card hsub
  have hcountR : (s.card : ℝ) ≤ 2 * (⌊A⌋ : ℝ) + 1 := by exact_mod_cast hcount
  nlinarith [Int.floor_le A]

theorem integer_box_card_nonzero_le {A : ℝ} (hA : 0 ≤ A) (s : Finset ℤ)
    (hzero : ∀ x ∈ s, x ≠ 0) (hs : ∀ x ∈ s, |(x : ℝ)| ≤ A) :
    (s.card : ℝ) ≤ 2 * A := by
  have hN : 0 ≤ ⌊A⌋ := Int.floor_nonneg.mpr hA
  have hsub : s ⊆ (Icc (-⌊A⌋) ⌊A⌋).erase 0 := by
    intro x hx
    exact mem_erase.mpr ⟨hzero x hx, int_mem_centered_interval (hs x hx)⟩
  have hmem : (0 : ℤ) ∈ Icc (-⌊A⌋) ⌊A⌋ := mem_Icc.mpr (by omega)
  have hc : ((Icc (-⌊A⌋) ⌊A⌋).card : ℤ) = 2 * ⌊A⌋ + 1 := by
    rw [Int.card_Icc_of_le (a := -⌊A⌋) (b := ⌊A⌋) (by omega)]
    ring
  have he := card_erase_add_one hmem
  have heZ : (((Icc (-⌊A⌋) ⌊A⌋).erase 0).card : ℤ) + 1 =
      ((Icc (-⌊A⌋) ⌊A⌋).card : ℤ) := by exact_mod_cast he
  have hcount : (s.card : ℤ) ≤ 2 * ⌊A⌋ := by
    have hh : (s.card : ℤ) ≤ ((Icc (-⌊A⌋) ⌊A⌋).erase 0).card := by
      exact_mod_cast card_le_card hsub
    omega
  have hcountR : (s.card : ℝ) ≤ 2 * (⌊A⌋ : ℝ) := by exact_mod_cast hcount
  nlinarith [Int.floor_le A]

end EllipticFirstMoment
