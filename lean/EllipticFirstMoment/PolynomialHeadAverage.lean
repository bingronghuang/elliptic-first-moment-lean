import EllipticFirstMoment.PolynomialLatticeReindex
import EllipticFirstMoment.RawFourierAxisBound

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The averaged r = 1 contributions of the actual polynomials

The full integer-lattice mass of a sampled Schwartz weight is bounded by
144 AB times a fixed fourth-order seminorm when A,B >= 1. This is proved
by two telescoping one-dimensional sums, including their zero terms.
It uses no Poisson formula and is uniform in the sampling scales.

The actual r = 1 head contributions of both polynomials then have their
proved small-power bound after averaging over all integer models. The
divisor and powerful-head sums are supplied by their project proofs.
The only external input in these two applications is the Hasse bound.

New source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem full_integer_kernel_summable_and_tsum_le {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℤ => 1 / (1 + β * |(n : ℝ)|) ^ 2) ∧
      (∑' n : ℤ, 1 / (1 + β * |(n : ℝ)|) ^ 2) ≤ 1 + 2 / β := by
  obtain ⟨hs, hb⟩ := RawFourierAxis.kernel_summable_and_tsum_le hβ
  have habs (n : ℕ) : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_pos (by positivity)
  have hp : Summable (fun n : ℕ =>
      1 / (1 + β * |(((n : ℤ) + 1 : ℤ) : ℝ)|) ^ 2) := by
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, habs] using hs
  have hn : Summable (fun n : ℕ =>
      1 / (1 + β * |((-((n : ℤ) + 1) : ℤ) : ℝ)|) ^ 2) := by
    simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg, habs] using hs
  refine ⟨Summable.of_add_one_of_neg_add_one
    (f := fun n : ℤ => 1 / (1 + β * |(n : ℝ)|) ^ 2) hp hn, ?_⟩
  rw [tsum_of_add_one_of_neg_add_one
    (f := fun n : ℤ => 1 / (1 + β * |(n : ℝ)|) ^ 2) hp hn]
  simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_zero,
    abs_zero, mul_zero, add_zero, one_pow, div_one, abs_neg, habs]
  convert add_le_add (add_le_add_right hb 1) hb using 1 <;> ring

theorem sampled_integer_kernel_summable_and_tsum_le {A : ℝ} (hA : 1 ≤ A) :
    Summable (fun n : ℤ => 1 / (1 + |(n : ℝ) / A|) ^ 2) ∧
      (∑' n : ℤ, 1 / (1 + |(n : ℝ) / A|) ^ 2) ≤ 3 * A := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨hs, hb⟩ := full_integer_kernel_summable_and_tsum_le (inv_pos.mpr hA0)
  have he (n : ℤ) : 1 / (1 + |(n : ℝ) / A|) ^ 2 =
      1 / (1 + A⁻¹ * |(n : ℝ)|) ^ 2 := by
    rw [abs_div, abs_of_pos hA0, div_eq_inv_mul (|(n : ℝ)|) A]
  refine ⟨by simpa only [he] using hs, ?_⟩
  simp_rw [he]
  calc
    _ ≤ 1 + 2 / A⁻¹ := hb
    _ = 1 + 2 * A := by rw [div_inv_eq_mul]
    _ ≤ 3 * A := by linarith

/-- The constant 144 includes the fourth-order product majorant and
the two complete one-dimensional lattice bounds. -/
theorem sampled_schwartz_lattice_norm_tsum_bound
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    Summable (fun n : ℤ × ℤ => ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)‖) ∧
      (∑' n : ℤ × ℤ, ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)‖) ≤
        144 * ((Finset.Iic (4, 0)).sup
          (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * (A * B) := by
  let u : ℤ → ℝ := fun n => 1 / (1 + |(n : ℝ) / A|) ^ 2
  let v : ℤ → ℝ := fun n => 1 / (1 + |(n : ℝ) / B|) ^ 2
  let M : ℝ := (2 : ℝ) ^ 4 * ((Finset.Iic (4, 0)).sup
    (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (apply_nonneg _ _)
  obtain ⟨hu, huBound⟩ := sampled_integer_kernel_summable_and_tsum_le hA
  obtain ⟨hv, hvBound⟩ := sampled_integer_kernel_summable_and_tsum_le hB
  have hu0 (n : ℤ) : 0 ≤ u n := by dsimp [u]; positivity
  have hv0 (n : ℤ) : 0 ≤ v n := by dsimp [v]; positivity
  have huv : Summable (fun n : ℤ × ℤ => u n.1 * v n.2) :=
    hu.mul_of_nonneg hv hu0 hv0
  have hmajorant := huv.mul_left M
  have hpoint (n : ℤ × ℤ) : ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)‖ ≤
      M * (u n.1 * v n.2) :=
    schwartz_two_product_bound w ((n.1 : ℝ) / A) ((n.2 : ℝ) / B)
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpoint hmajorant
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' n : ℤ × ℤ, M * (u n.1 * v n.2) := hs.tsum_le_tsum hpoint hmajorant
    _ = M * ((∑' n : ℤ, u n) * ∑' n : ℤ, v n) := by
      rw [tsum_mul_left, ← hu.tsum_mul_tsum hv huv]
    _ ≤ M * ((3 * A) * (3 * B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul huBound hvBound (tsum_nonneg hv0)
          (by have : 0 ≤ A := zero_le_one.trans hA; positivity)) hM
    _ = _ := by dsimp [M]; ring

/-- A bounded actual model function can be averaged with a uniform
constant after dividing by AB. Absolute convergence is proved here. -/
theorem sampled_schwartz_bounded_average_norm_le
    (w : 𝓢(ℝ × ℝ, ℂ)) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (F : ℤ × ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hF : ∀ n, ‖F n‖ ≤ C) :
    ‖(∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * F n) /
        ((A * B : ℝ) : ℂ)‖ ≤
      144 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * C := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨hw, hmass⟩ := sampled_schwartz_lattice_norm_tsum_bound w hA hB
  have hs := schwartz_model_product_norm_summable w A B hA0 hB0 F hF
  have hpoint (n : ℤ × ℤ) :
      ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * F n‖ ≤
        ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF n) (norm_nonneg _)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hA0 hB0)]
  apply (div_le_iff₀ (mul_pos hA0 hB0)).mpr
  calc
    _ ≤ ∑' n : ℤ × ℤ, ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * F n‖ :=
      norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℤ × ℤ, ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)‖ * C :=
      hs.tsum_le_tsum hpoint (hw.mul_right C)
    _ = (∑' n : ℤ × ℤ, ‖w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)‖) * C := tsum_mul_right
    _ ≤ (144 * ((Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * (A * B)) * C :=
      mul_le_mul_of_nonneg_right hmass hC
    _ = _ := by ring

theorem formalPolynomialHeadContribution_average_small_power
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ,
      1 ≤ A → 1 ≤ B → ∀ N : ℕ, 0 < N →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖(∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
          formalPolynomialHeadContribution n.1 n.2 N α) / ((A * B : ℝ) : ℂ)‖ ≤
        C * ((Finset.Iic (4, 0)).sup
          (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * (N : ℝ) ^ η := by
  obtain ⟨C, hC, hhead⟩ := formalPolynomialHeadContribution_small_power hH hη
  refine ⟨144 * C, by positivity, ?_⟩
  intro w A B hA hB N hN α hα
  have h := sampled_schwartz_bounded_average_norm_le w hA hB
    (fun n => formalPolynomialHeadContribution n.1 n.2 N α)
    (C := C * (N : ℝ) ^ η) (by positivity)
    (fun n => hhead N hN n.1 n.2 α hα)
  convert h using 1 <;> ring

theorem formalPolynomialSquareHeadContribution_average_small_power
    (hH : PrimeCubicHasseInput) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ,
      1 ≤ A → 1 ≤ B → ∀ N : ℕ, 0 < N →
      ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ‖(∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
          formalPolynomialSquareHeadContribution n.1 n.2 N α) / ((A * B : ℝ) : ℂ)‖ ≤
        C * ((Finset.Iic (4, 0)).sup
          (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * (N : ℝ) ^ η := by
  obtain ⟨C, hC, hhead⟩ := formalPolynomialSquareHeadContribution_small_power hH hη
  refine ⟨144 * C, by positivity, ?_⟩
  intro w A B hA hB N hN α hα
  have h := sampled_schwartz_bounded_average_norm_le w hA hB
    (fun n => formalPolynomialSquareHeadContribution n.1 n.2 N α)
    (C := C * (N : ℝ) ^ η) (by positivity)
    (fun n => hhead N hN n.1 n.2 α hα)
  convert h using 1 <;> ring

#print axioms full_integer_kernel_summable_and_tsum_le
#print axioms sampled_integer_kernel_summable_and_tsum_le
#print axioms sampled_schwartz_lattice_norm_tsum_bound
#print axioms sampled_schwartz_bounded_average_norm_le
#print axioms formalPolynomialHeadContribution_average_small_power
#print axioms formalPolynomialSquareHeadContribution_average_small_power

end EllipticFirstMoment
