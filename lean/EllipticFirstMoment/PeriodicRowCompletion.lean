import EllipticFirstMoment.CovarianceHeadCompletion

set_option autoImplicit false

/-!
# Removing the actual b-row mean before two-dimensional Poisson

The zero second Fourier frequency vanishes exactly after subtracting
the b-row mean. The remaining integer kernel gives c/B+c^2/(AB).
The second term is retained in the long-mean proof; this is not the
sharper one-coordinate completion estimate displayed in the manuscript.
Only the existing ordinary two-dimensional Poisson input is used.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def periodicRowMean {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (a : ZMod c) : ℂ :=
  (∑ b : ZMod c, G a b) / (c : ℂ)

noncomputable def periodicRowRemainder {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (a b : ZMod c) : ℂ := G a b - periodicRowMean G a

theorem periodicRowMean_norm_le {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) {C : ℝ} (hG : ∀ a b, ‖G a b‖ ≤ C) (a : ZMod c) :
    ‖periodicRowMean G a‖ ≤ C := by
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  rw [periodicRowMean, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ b : ZMod c, ‖G a b‖ := norm_sum_le _ _
    _ ≤ ∑ _b : ZMod c, C := Finset.sum_le_sum (fun b _ => hG a b)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

theorem periodicRowRemainder_norm_le {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) {C : ℝ} (hG : ∀ a b, ‖G a b‖ ≤ C) (a b : ZMod c) :
    ‖periodicRowRemainder G a b‖ ≤ 2 * C := by
  exact (norm_sub_le _ _).trans ((add_le_add (hG a b) (periodicRowMean_norm_le G hG a)).trans_eq
    (by ring))

theorem periodicRowRemainder_sum {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (a : ZMod c) :
    (∑ b : ZMod c, periodicRowRemainder G a b) = 0 := by
  have hc : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  simp only [periodicRowRemainder, periodicRowMean, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hc] <;> ring

theorem normalizedPeriodicFourier_norm_le_bound {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) {C : ℝ} (hG : ∀ a b, ‖G a b‖ ≤ C)
    (u v : ZMod c) : ‖normalizedPeriodicFourier G u v‖ ≤ C := by
  have hc : 0 < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  rw [normalizedPeriodicFourier, norm_div, norm_pow, Complex.norm_natCast]
  apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
  calc
    ‖periodicFourier G u v‖ ≤ ∑ a : ZMod c, ∑ b : ZMod c,
        ‖G a b * ZMod.stdAddChar (u * a + v * b)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _a : ZMod c, ∑ _b : ZMod c, C := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      simpa only [norm_mul, AddChar.norm_apply, mul_one] using hG a b
    _ = C * (c : ℝ) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]; ring

theorem normalizedPeriodicFourier_zero_second_of_row_zero {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (hrow : ∀ a, (∑ b : ZMod c, G a b) = 0)
    (u : ZMod c) : normalizedPeriodicFourier G u 0 = 0 := by
  simp only [normalizedPeriodicFourier, periodicFourier, zero_mul, add_zero,
    ← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero, zero_div]

/-- Exact row cancellation removes every dual mode whose second integer
coordinate is zero, leaving only the two stated completion errors. -/
theorem periodic_row_zero_poisson_bound (poisson : StandardPoissonTwo)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (c : ℕ) [NeZero c] (G : ZMod c → ZMod c → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hG : ∀ a b, ‖G a b‖ ≤ C)
    (hrow : ∀ a, (∑ b : ZMod c, G a b) = 0) :
    ‖(∑' z : ℤ × ℤ, G (z.1 : ZMod c) (z.2 : ZMod c) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ)‖ ≤
      (16 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) * C *
          (2 * c / B + 4 * (c : ℝ) ^ 2 / (A * B)) := by
  have hc : 0 < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  let F := fourierTwoSchwartzCLM w
  let M : ℝ := 16 * ((Finset.Iic (4, 0)).sup
    (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) F
  let u : ℤ → ℝ := fun n => 1 / (1 + (A / c) * |(n : ℝ)|) ^ 2
  let v : ℤ → ℝ := fun n => 1 / (1 + (B / c) * |(n : ℝ)|) ^ 2
  let v' : ℤ → ℝ := fun n => if n = 0 then 0 else v n
  let K : ℤ × ℤ → ℝ := fun h => u h.1 * v' h.2
  let H : ℤ × ℤ → ℂ := fun h => fourierTwo w (A * h.1 / c) (B * h.2 / c) *
    normalizedPeriodicFourier G (h.1 : ZMod c) (h.2 : ZMod c)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (apply_nonneg _ _)
  obtain ⟨hu, huB⟩ := full_integer_kernel_summable_and_tsum_le (div_pos hA hc)
  obtain ⟨hv, hvB⟩ := full_integer_kernel_summable_and_tsum_le (div_pos hB hc)
  have hu0 (n : ℤ) : 0 ≤ u n := by dsimp [u]; positivity
  have hv0 (n : ℤ) : 0 ≤ v n := by dsimp [v]; positivity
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
  have hv'B : (∑' n, v' n) ≤ 2 / (B / c) := by
    have hvzero : v 0 = 1 := by simp [v]
    have hsplit : (∑' n, v n) = 1 + ∑' n, v' n := by
      simpa only [v, v', Int.cast_zero, abs_zero, mul_zero, add_zero, one_pow, div_one]
        using hv.tsum_eq_add_tsum_ite 0
    change (∑' n, v n) ≤ 1 + 2 / (B / c) at hvB
    rw [hsplit] at hvB
    linarith
  have hK : Summable K := hu.mul_of_nonneg hv' hu0 hv'0
  have hK0 (h : ℤ × ℤ) : 0 ≤ K h := mul_nonneg (hu0 _) (hv'0 _)
  have hpoint (h : ℤ × ℤ) : ‖H h‖ ≤ (M * C) * K h := by
    by_cases hzero : h.2 = 0
    · simp only [H, K, v', hzero, Int.cast_zero,
        normalizedPeriodicFourier_zero_second_of_row_zero G hrow, mul_zero,
        norm_zero, ite_true, le_refl]
    · have hF := schwartz_two_product_bound F (A * h.1 / c) (B * h.2 / c)
      have he (D : ℝ) (hD : 0 < D) (n : ℤ) :
          |D * (n : ℝ) / c| = (D / c) * |(n : ℝ)| := by
        rw [abs_div, abs_mul, abs_of_pos hD, abs_of_pos hc]
        ring
      simp only [F, fourierTwoSchwartzCLM_apply, he A hA, he B hB,
        show (2 : ℝ) ^ 4 = 16 by norm_num] at hF
      have hk : K h = u h.1 * v h.2 := by simp only [K, v', if_neg hzero]
      calc
        ‖H h‖ = ‖fourierTwo w (A * h.1 / c) (B * h.2 / c)‖ *
            ‖normalizedPeriodicFourier G (h.1 : ZMod c) (h.2 : ZMod c)‖ := norm_mul _ _
        _ ≤ (M * K h) * C := mul_le_mul (by simpa only [hk, M, u, v] using hF)
            (normalizedPeriodicFourier_norm_le_bound G hG _ _) (norm_nonneg _)
            (mul_nonneg hM (hK0 h))
        _ = _ := by ring
  have hHnorm : Summable (fun h => ‖H h‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint (hK.mul_left (M * C))
  have hKB : (∑' h, K h) ≤ 2 * c / B + 4 * (c : ℝ) ^ 2 / (A * B) := by
    calc
      _ = (∑' h, u h) * ∑' k, v' k := (hu.tsum_mul_tsum hv' hK).symm
      _ ≤ (1 + 2 / (A / c)) * (2 / (B / c)) :=
        mul_le_mul huB hv'B (tsum_nonneg hv'0) (by positivity)
      _ = _ := by field_simp [hA.ne', hB.ne', hc.ne'] <;> ring
  have hpoisson :
      (∑' z : ℤ × ℤ, G (z.1 : ZMod c) (z.2 : ZMod c) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) = ∑' h, H h := by
    rw [schwartz_poisson_periodic_two poisson w A B hA hB c G]
    calc
      _ = (∑' h : ℤ × ℤ, fourierTwo w (A * h.1 / c) (B * h.2 / c) *
          periodicFourier G (h.1 : ZMod c) (h.2 : ZMod c)) / (c : ℂ) ^ 2 := by
        have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
        have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
        have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne c)
        push_cast
        field_simp [hAc, hBc, hcc] <;> ring
      _ = ∑' h : ℤ × ℤ, (fourierTwo w (A * h.1 / c) (B * h.2 / c) *
          periodicFourier G (h.1 : ZMod c) (h.2 : ZMod c)) / (c : ℂ) ^ 2 :=
        (tsum_div_const).symm
      _ = _ := tsum_congr (fun h => by dsimp [H, normalizedPeriodicFourier]; ring)
  rw [hpoisson]
  calc
    ‖∑' h, H h‖ ≤ ∑' h, ‖H h‖ := norm_tsum_le_tsum_norm hHnorm
    _ ≤ ∑' h, (M * C) * K h := hHnorm.tsum_le_tsum hpoint (hK.mul_left (M * C))
    _ = (M * C) * ∑' h, K h := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hKB (mul_nonneg hM hC)

theorem periodic_row_remainder_poisson_bound (poisson : StandardPoissonTwo)
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (c : ℕ) [NeZero c] (G : ZMod c → ZMod c → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hG : ∀ a b, ‖G a b‖ ≤ C) :
    ‖(∑' z : ℤ × ℤ, periodicRowRemainder G (z.1 : ZMod c) (z.2 : ZMod c) *
        w ((z.1 : ℝ) / A, (z.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ)‖ ≤
      (16 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) (fourierTwoSchwartzCLM w)) * (2 * C) *
          (2 * c / B + 4 * (c : ℝ) ^ 2 / (A * B)) :=
  periodic_row_zero_poisson_bound poisson w hA hB c (periodicRowRemainder G)
    (by positivity) (periodicRowRemainder_norm_le G hG) (periodicRowRemainder_sum G)

#print axioms periodicRowMean
#print axioms periodicRowRemainder
#print axioms periodicRowMean_norm_le
#print axioms periodicRowRemainder_norm_le
#print axioms periodicRowRemainder_sum
#print axioms normalizedPeriodicFourier_norm_le_bound
#print axioms normalizedPeriodicFourier_zero_second_of_row_zero
#print axioms periodic_row_zero_poisson_bound
#print axioms periodic_row_remainder_poisson_bound

end EllipticFirstMoment
