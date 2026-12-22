import EllipticFirstMoment.IntegerInterval
import EllipticFirstMoment.TailRootCRT

namespace EllipticFirstMoment

theorem integer_residue_box_card_le {B : ℝ} (hB : 0 ≤ B) (m : ℕ) (hm : 0 < m)
    (c : ZMod m) (s : Finset ℤ) (hbox : ∀ b ∈ s, |(b : ℝ)| ≤ B)
    (hmod : ∀ b ∈ s, (b : ZMod m) = c) :
    (s.card : ℝ) ≤ 2 * B / m + 1 := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let q : ℤ → ℤ := fun b => (b - (c.val : ℤ)) / m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hrel (b : ℤ) (hb : b ∈ s) : q b * (m : ℤ) = b - c.val := by
    apply Int.ediv_mul_cancel
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self] using
      congrArg (fun z : ZMod m => z - c) (hmod b hb)
  have hinj : Set.InjOn q (↑s : Set ℤ) := by
    intro b hb d hd h
    have heq := congrArg (fun z : ℤ => z * (m : ℤ)) h
    rw [hrel b hb, hrel d hd] at heq
    omega
  have hlu : (-B - c.val) / m ≤ (B - c.val) / m := by
    apply div_le_div_of_nonneg_right _ hmR.le
    linarith
  have hc := integer_interval_card_le hlu (s.image q) (by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have heq := congrArg (fun z : ℤ => (z : ℝ)) (hrel b hb)
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] at heq
    obtain ⟨hl, hu⟩ := abs_le.mp (hbox b hb)
    constructor
    · apply (div_le_iff₀ hmR).mpr
      linarith
    · apply (le_div_iff₀ hmR).mpr
      linarith)
  rw [Finset.card_image_of_injOn hinj] at hc
  convert hc using 1; ring

/-- Root counts in the actual residue ring control an arbitrary finite interval section. -/
theorem tail_fixed_a_residue_box_le {B : ℝ} (hB : 0 ≤ B) (m : ℕ) (hm : 0 < m)
    (a : ℤ) (s : Finset ℤ) (hbox : ∀ b ∈ s, |(b : ℝ)| ≤ B)
    (hdiv : ∀ b ∈ s, (m : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2) :
    (s.card : ℝ) ≤ (tailResidueRootCount m a : ℝ) * (2 * B / m + 1) := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let f : ℤ → ZMod m := fun b => b
  have hroot (c : ZMod m) (hc : c ∈ s.image f) :
      4 * (a : ZMod m) ^ 3 + 27 * c ^ 2 = 0 := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * a ^ 3 + 27 * b ^ 2) m).mpr (hdiv b hb)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h
  let F : {c : ZMod m // c ∈ s.image f} →
      {c : ZMod m // 4 * (a : ZMod m) ^ 3 + 27 * c ^ 2 = 0} :=
    fun c => ⟨c.val, hroot c.val c.property⟩
  have hF : Function.Injective F := by
    intro x y heq
    apply Subtype.ext
    simpa only [F] using congrArg Subtype.val heq
  have hi : (s.image f).card ≤ tailResidueRootCount m a := by
    have h := Nat.card_le_card_of_injective F hF
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, tailResidueRootCount] using h
  have hfiber (c : ZMod m) (_ : c ∈ s.image f) :
      ((s.filter (fun b => f b = c)).card : ℝ) ≤ 2 * B / m + 1 :=
    integer_residue_box_card_le hB m hm c _
      (fun b hb => hbox b (Finset.mem_filter.mp hb).1)
      (fun _ hb => (Finset.mem_filter.mp hb).2)
  calc
    (s.card : ℝ) = ∑ c ∈ s.image f, ((s.filter (fun b => f b = c)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image f s
    _ ≤ ∑ _ ∈ s.image f, (2 * B / m + 1) := Finset.sum_le_sum hfiber
    _ = ((s.image f).card : ℝ) * (2 * B / m + 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (tailResidueRootCount m a : ℝ) * (2 * B / m + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

end EllipticFirstMoment
