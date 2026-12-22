import EllipticFirstMoment.SchwartzRowSlice
import EllipticFirstMoment.PeriodicRowCompletion
import EllipticFirstMoment.IntegerBox
import EllipticFirstMoment.PowerfulRowLattice

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-!
# Single-coordinate completion of the actual row-zero function

The existing one-dimensional Poisson theorem is applied to the actual
Schwartz slice. Zero row mean removes its zero Fourier frequency.
Only the remaining one-dimensional integer kernel is summed. Compact
support in the first coordinate then counts the original rows, without
a second Poisson completion and without c^2/(AB).
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap FourierTransform

noncomputable def normalizedPeriodicFourierOne {c : ℕ} [NeZero c]
    (G : ZMod c → ℂ) (k : ZMod c) : ℂ :=
  (∑ b : ZMod c, G b * ZMod.stdAddChar (k * b)) / (c : ℂ)

theorem normalizedPeriodicFourierOne_norm_le {c : ℕ} [NeZero c]
    (G : ZMod c → ℂ) {T : ℝ} (hG : ∀ b, ‖G b‖ ≤ T) (k : ZMod c) :
    ‖normalizedPeriodicFourierOne G k‖ ≤ T := by
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  rw [normalizedPeriodicFourierOne, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ b : ZMod c, ‖G b * ZMod.stdAddChar (k * b)‖ := norm_sum_le _ _
    _ ≤ ∑ _b : ZMod c, T := by
      apply Finset.sum_le_sum
      intro b hb
      simpa only [norm_mul, AddChar.norm_apply, mul_one] using hG b
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

theorem normalizedPeriodicFourierOne_zero {c : ℕ} [NeZero c]
    (G : ZMod c → ℂ) (hG : (∑ b : ZMod c, G b) = 0) :
    normalizedPeriodicFourierOne G 0 = 0 := by
  simp only [normalizedPeriodicFourierOne, zero_mul, AddChar.map_zero_eq_one, mul_one, hG, zero_div]

theorem one_coordinate_row_zero_bound (f : 𝓢(ℝ, ℂ)) {B : ℝ} (hB : 0 < B)
    (c : ℕ) [NeZero c] (G : ZMod c → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hG : ∀ b, ‖G b‖ ≤ T) (hrow : (∑ b : ZMod c, G b) = 0) :
    ‖(∑' b : ℤ, G (b : ZMod c) * f ((b : ℝ) / B)) / (B : ℂ)‖ ≤
      8 * ((Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) (𝓕 f) *
        T * (c : ℝ) / B := by
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  let M : ℝ := 4 * ((Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) (𝓕 f)
  let v : ℤ → ℝ := fun n => 1 / (1 + (B / c) * |(n : ℝ)|) ^ 2
  let v' : ℤ → ℝ := fun n => if n = 0 then 0 else v n
  let H : ℤ → ℂ := fun n => 𝓕 f (B * n / c) * normalizedPeriodicFourierOne G (n : ZMod c)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (apply_nonneg _ _)
  obtain ⟨hv, hvB⟩ := full_integer_kernel_summable_and_tsum_le (div_pos hB hc)
  have hv0 (n : ℤ) : 0 ≤ v n := by dsimp only [v]; positivity
  have hv'0 (n : ℤ) : 0 ≤ v' n := by
    dsimp only [v']
    split_ifs
    · exact le_refl 0
    · exact hv0 n
  have hv'le (n : ℤ) : v' n ≤ v n := by
    dsimp only [v']
    split_ifs
    · exact hv0 n
    · exact le_refl _
  have hv' : Summable v' := Summable.of_nonneg_of_le hv'0 hv'le hv
  have hv'B : (∑' n, v' n) ≤ 2 * c / B := by
    have hvzero : v 0 = 1 := by simp [v]
    have hsplit : (∑' n, v n) = 1 + ∑' n, v' n := by
      simpa only [v, v', Int.cast_zero, abs_zero, mul_zero, add_zero, one_pow, div_one]
        using hv.tsum_eq_add_tsum_ite 0
    change (∑' n, v n) ≤ 1 + 2 / (B / c) at hvB
    rw [hsplit] at hvB
    have he : 2 / (B / c) = 2 * c / B := by field_simp [hB.ne', hc.ne']
    rw [he] at hvB
    linarith
  have hpoint (n : ℤ) : ‖H n‖ ≤ (M * T) * v' n := by
    by_cases hn : n = 0
    · simp only [H, v', hn, Int.cast_zero, normalizedPeriodicFourierOne_zero G hrow,
        mul_zero, norm_zero, if_pos rfl, le_refl]
    have hf := SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℂ) (m := (2, 0)) (k := 2) (n := 0) le_rfl le_rfl (𝓕 f) (B * n / c)
    have he : |B * (n : ℝ) / c| = (B / c) * |(n : ℝ)| := by
      rw [abs_div, abs_mul, abs_of_pos hB, abs_of_pos hc]
      ring
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, he,
      show (2 : ℝ) ^ 2 = 4 by norm_num] at hf
    have hf' : ‖𝓕 f (B * n / c)‖ ≤ M * v n := by
      calc
        _ ≤ M / (1 + (B / c) * |(n : ℝ)|) ^ 2 :=
          (le_div_iff₀ (by positivity)).mpr (by
            convert hf using 1 <;> first | rfl | ring)
        _ = _ := by dsimp only [v]; ring
    calc
      _ = ‖𝓕 f (B * n / c)‖ * ‖normalizedPeriodicFourierOne G (n : ZMod c)‖ := norm_mul _ _
      _ ≤ (M * v n) * T := mul_le_mul hf' (normalizedPeriodicFourierOne_norm_le G hG _)
        (norm_nonneg _) (mul_nonneg hM (hv0 n))
      _ = _ := by simp only [v', if_neg hn]; ring
  have hHnorm : Summable (fun n => ‖H n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpoint (hv'.mul_left (M * T))
  have hpoisson : (∑' b : ℤ, G (b : ZMod c) * f ((b : ℝ) / B)) / (B : ℂ) =
      ∑' n, H n := by
    rw [schwartz_poisson_periodic f B hB c G]
    calc
      _ = (∑' n : ℤ, 𝓕 f (B * n / c) *
          ∑ b : ZMod c, G b * ZMod.stdAddChar ((n : ZMod c) * b)) / (c : ℂ) := by
        have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
        have hcc : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
        push_cast
        field_simp [hBc, hcc] <;> ring
      _ = ∑' n : ℤ, (𝓕 f (B * n / c) *
          ∑ b : ZMod c, G b * ZMod.stdAddChar ((n : ZMod c) * b)) / (c : ℂ) :=
        (tsum_div_const).symm
      _ = _ := tsum_congr (fun n => by dsimp only [H, normalizedPeriodicFourierOne]; ring)
  rw [hpoisson]
  calc
    _ ≤ ∑' n, ‖H n‖ := norm_tsum_le_tsum_norm hHnorm
    _ ≤ ∑' n, (M * T) * v' n := hHnorm.tsum_le_tsum hpoint (hv'.mul_left (M * T))
    _ = (M * T) * ∑' n, v' n := tsum_mul_left
    _ ≤ (M * T) * (2 * c / B) := mul_le_mul_of_nonneg_left hv'B (mul_nonneg hM hT)
    _ = _ := by dsimp only [M]; ring

theorem compact_one_coordinate_row_zero_bound :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ K A B : ℝ, 0 ≤ K → 1 ≤ A → 0 < B →
      (∀ z, w z ≠ 0 → |z.1| ≤ K) →
      ∀ c : ℕ, ∀ [NeZero c], ∀ G : ZMod c → ZMod c → ℂ,
      ∀ T : ℝ, 0 ≤ T → (∀ a b, ‖G a b‖ ≤ T) →
      (∀ a, (∑ b : ZMod c, G a b) = 0) →
      ‖(∑' z : ℤ × ℤ, G (z.1 : ZMod c) (z.2 : ZMod c) *
          w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ)‖ ≤
        C * (2 * K + 1) * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          T * (c : ℝ) / B := by
  obtain ⟨S, C₀, hC₀, hfourier⟩ := schwartzRowSlice_fourier_seminorm_bound 2 0
  refine ⟨S, 8 * C₀, by positivity, ?_⟩
  intro w K A B hK hA hB hsupport c hc G T hT hG hrow
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let Q := (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let M : ℝ := 8 * C₀ * Q * T * (c : ℝ) / B
  let F : ℤ × ℤ → ℂ := fun z => G (z.1 : ZMod c) (z.2 : ZMod c) *
    w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)
  let s : Finset ℤ := Finset.Icc (-⌊K * A⌋) ⌊K * A⌋
  have hQ : 0 ≤ Q := apply_nonneg _ _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hs : Summable F := by
    simpa only [F, mul_comm] using
      (schwartz_model_product_norm_summable w A B hA0 hB _
        (fun z : ℤ × ℤ => hG (z.1 : ZMod c) (z.2 : ZMod c))).of_norm
  have houter : (∑' a : ℤ, ∑' b : ℤ, F (a, b)) =
      ∑ a ∈ s, ∑' b : ℤ, F (a, b) := by
    apply tsum_eq_sum
    intro a ha
    have hzero (b : ℤ) : F (a, b) = 0 := by
      have hw : w ((a : ℝ) / A, (b : ℝ) / B) = 0 := by
        by_contra hw
        have hsupp := hsupport ((a : ℝ) / A, (b : ℝ) / B) hw
        change |(a : ℝ) / A| ≤ K at hsupp
        rw [abs_div, abs_of_pos hA0] at hsupp
        exact ha (int_mem_centered_interval ((div_le_iff₀ hA0).mp hsupp))
      simp only [F, hw, mul_zero]
    simp only [hzero, tsum_zero]
  have he : (∑' z, F z) / ((A * B : ℝ) : ℂ) =
      (∑ a ∈ s, (∑' b : ℤ, F (a, b)) / (B : ℂ)) / (A : ℂ) := by
    rw [hs.tsum_prod, houter, ← Finset.sum_div]
    push_cast
    ring
  have hpoint (a : ℤ) : ‖(∑' b : ℤ, F (a, b)) / (B : ℂ)‖ ≤ M := by
    have hb := one_coordinate_row_zero_bound (schwartzRowSlice w ((a : ℝ) / A))
      hB c (G (a : ZMod c)) hT (hG (a : ZMod c)) (hrow (a : ZMod c))
    calc
      _ ≤ 8 * ((Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ))
          (𝓕 (schwartzRowSlice w ((a : ℝ) / A))) * T * (c : ℝ) / B := by
        simpa only [F, schwartzRowSlice_apply] using hb
      _ ≤ 8 * (C₀ * Q) * T * (c : ℝ) / B := by
        apply div_le_div_of_nonneg_right _ hB.le
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg c)
        apply mul_le_mul_of_nonneg_right _ hT
        exact mul_le_mul_of_nonneg_left (hfourier w ((a : ℝ) / A)) (by norm_num)
      _ = M := by dsimp only [M]; ring
  have hcard : (s.card : ℝ) ≤ (2 * K + 1) * A := by
    have hb := integer_box_card_le (mul_nonneg hK hA0.le) s
      (fun a ha => abs_cast_le_of_mem_centered_interval ha)
    nlinarith
  change ‖(∑' z, F z) / ((A * B : ℝ) : ℂ)‖ ≤ _
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
  apply (div_le_iff₀ hA0).mpr
  calc
    _ ≤ ∑ a ∈ s, ‖(∑' b : ℤ, F (a, b)) / (B : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, M := Finset.sum_le_sum (fun a _ => hpoint a)
    _ = (s.card : ℝ) * M := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * K + 1) * A) * M := mul_le_mul_of_nonneg_right hcard hM
    _ = _ := by dsimp only [M, Q]; ring

#print axioms normalizedPeriodicFourierOne
#print axioms normalizedPeriodicFourierOne_norm_le
#print axioms normalizedPeriodicFourierOne_zero
#print axioms one_coordinate_row_zero_bound
#print axioms compact_one_coordinate_row_zero_bound

end EllipticFirstMoment
