import EllipticFirstMoment.IntegerBox

/-! Uniform lattice count in an arbitrary real interval. -/

namespace EllipticFirstMoment

open Finset

theorem integer_interval_card_le {L U : ℝ} (hLU : L ≤ U) (s : Finset ℤ)
    (hs : ∀ x ∈ s, L ≤ (x : ℝ) ∧ (x : ℝ) ≤ U) :
    (s.card : ℝ) ≤ U - L + 1 := by
  have hsub : s ⊆ Icc ⌈L⌉ ⌊U⌋ := by
    intro x hx
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (hs x hx).1, Int.le_floor.mpr (hs x hx).2⟩
  have hends : ⌈L⌉ ≤ ⌊U⌋ + 1 := Int.ceil_le.mpr (by
    push_cast
    exact hLU.trans (Int.lt_floor_add_one U).le)
  have hc : ((Icc ⌈L⌉ ⌊U⌋).card : ℤ) = ⌊U⌋ + 1 - ⌈L⌉ :=
    Int.card_Icc_of_le ⌈L⌉ ⌊U⌋ hends
  have hcount : (s.card : ℤ) ≤ ⌊U⌋ + 1 - ⌈L⌉ := by
    rw [← hc]
    exact_mod_cast card_le_card hsub
  have hcountR : (s.card : ℝ) ≤ (⌊U⌋ : ℝ) + 1 - (⌈L⌉ : ℝ) := by
    exact_mod_cast hcount
  linarith [Int.floor_le U, Int.le_ceil L]

end EllipticFirstMoment
