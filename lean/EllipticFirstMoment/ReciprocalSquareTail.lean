import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace EllipticFirstMoment

/-- A finite subset of the inverse-square tail, with a real threshold. -/
theorem sum_reciprocal_square_tail_le (R : Finset ℕ) {T : ℝ} (hT : 1 ≤ T)
    (hR : ∀ r ∈ R, T < (r : ℝ)) :
    (∑ r ∈ R, ((r : ℝ) ^ 2)⁻¹) ≤ 2 / T := by
  have hsub : R ⊆ Finset.Ioo ⌊T⌋₊ (R.sup id + 1) := by
    intro r hr
    apply Finset.mem_Ioo.mpr
    exact ⟨(Nat.floor_lt (by linarith)).mpr (hR r hr),
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hr)⟩
  calc
    (∑ r ∈ R, ((r : ℝ) ^ 2)⁻¹) ≤
        ∑ r ∈ Finset.Ioo ⌊T⌋₊ (R.sup id + 1), ((r : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / ((⌊T⌋₊ : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
    _ ≤ 2 / T := div_le_div_of_nonneg_left (by norm_num) (by linarith)
      (Nat.lt_floor_add_one T).le

theorem nat_positive_interval_card_le (R : Finset ℕ) {Z : ℝ} (hZ : 0 ≤ Z)
    (hRpos : ∀ r ∈ R, 0 < r) (hRZ : ∀ r ∈ R, (r : ℝ) ≤ Z) :
    (R.card : ℝ) ≤ Z := by
  have hsub : R ⊆ Finset.Icc 1 ⌊Z⌋₊ := by
    intro r hr
    exact Finset.mem_Icc.mpr ⟨hRpos r hr, (Nat.le_floor_iff hZ).mpr (hRZ r hr)⟩
  have hc : R.card ≤ ⌊Z⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
  exact (show (R.card : ℝ) ≤ (⌊Z⌋₊ : ℝ) by exact_mod_cast hc).trans (Nat.floor_le hZ)

end EllipticFirstMoment
