import EllipticFirstMoment.RawPeriodicFourierLattice
import EllipticFirstMoment.SquarefreeGauss
import EllipticFirstMoment.RealDyadicLargeSieve
import EllipticFirstMoment.DivisorGrowth
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.PNat.Basic

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The actual h = 0 Fourier axis in the raw periodic estimate

A telescoping positive series gives the bound 2 / beta for the nonzero
integer lattice at every beta > 0. In particular no additive constant is
introduced when beta > 1. The actual Fourier transform supplies its own
second-order Schwartz decay, and the actual cubic multiplier vanishes at
k = 0 when r > 1.

The finite-r corollary retains the actual Moebius and Jacobi Gauss factors.
All constants precede the weight, moduli, scales and common coefficients.
No Poisson formula, Mellin estimate or raw moment bound is a premise.
This new file is outside the frozen batch 008 and awaits later compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators SchwartzMap

namespace RawFourierAxis

theorem kernel_le_telescoping {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    1 / (1 + β * ((n : ℝ) + 1)) ^ 2 ≤
      (1 / (1 + β * n) - 1 / (1 + β * ((n : ℝ) + 1))) / β := by
  have ha : 0 < 1 + β * (n : ℝ) := by positivity
  have hb : 0 < 1 + β * ((n : ℝ) + 1) := by positivity
  have he :
      (1 / (1 + β * n) - 1 / (1 + β * ((n : ℝ) + 1))) / β =
        1 / ((1 + β * n) * (1 + β * ((n : ℝ) + 1))) := by
    field_simp [hβ.ne', ha.ne', hb.ne']
    <;> ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos ha hb)
  calc
    _ ≤ (1 + β * ((n : ℝ) + 1)) * (1 + β * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hb.le
    _ = _ := by ring

theorem kernel_sum_range_le {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    (∑ n ∈ Finset.range N, 1 / (1 + β * ((n : ℝ) + 1)) ^ 2) ≤ 1 / β := by
  have htel : ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        (1 / (1 + β * n) - 1 / (1 + β * ((n : ℝ) + 1))) / β) =
        (1 - 1 / (1 + β * N)) / β := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + β * n) - 1 / (1 + β * ((n : ℝ) + 1))) / β :=
      Finset.sum_le_sum (fun n _ => kernel_le_telescoping hβ n)
    _ = (1 - 1 / (1 + β * N)) / β := htel N
    _ ≤ 1 / β := div_le_div_of_nonneg_right
      (by
        have hi : 0 ≤ 1 / (1 + β * (N : ℝ)) := by positivity
        linarith) hβ.le

theorem kernel_summable_and_tsum_le {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => 1 / (1 + β * ((n : ℝ) + 1)) ^ 2) ∧
      (∑' n : ℕ, 1 / (1 + β * ((n : ℝ) + 1)) ^ 2) ≤ 1 / β := by
  have hnonneg (n : ℕ) : 0 ≤ 1 / (1 + β * ((n : ℝ) + 1)) ^ 2 := by positivity
  exact ⟨summable_of_sum_range_le hnonneg (kernel_sum_range_le hβ),
    Real.tsum_le_of_sum_range_le hnonneg (kernel_sum_range_le hβ)⟩

/-- The zero term is excluded by an actual equality; the two half-lattices
are absolutely summable before the integer series is split. -/
theorem integer_norm_tsum_le {f : ℤ → ℂ} {β M : ℝ}
    (hβ : 0 < β) (hM : 0 ≤ M) (hzero : f 0 = 0)
    (hf : ∀ k : ℤ, k ≠ 0 → ‖f k‖ ≤ M / (1 + β * |(k : ℝ)|) ^ 2) :
    Summable (fun k : ℤ => ‖f k‖) ∧ (∑' k : ℤ, ‖f k‖) ≤ 2 * M / β := by
  obtain ⟨hkernel, hkernelBound⟩ := kernel_summable_and_tsum_le hβ
  have hmajorant : Summable (fun n : ℕ => M * (1 / (1 + β * ((n : ℝ) + 1)) ^ 2)) :=
    hkernel.mul_left M
  have hpos (n : ℕ) : ‖f ((n : ℤ) + 1)‖ ≤
      M * (1 / (1 + β * ((n : ℝ) + 1)) ^ 2) := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), div_eq_mul_inv, one_mul] using
      hf ((n : ℤ) + 1) hn
  have hneg (n : ℕ) : ‖f (-((n : ℤ) + 1))‖ ≤
      M * (1 / (1 + β * ((n : ℝ) + 1)) ^ 2) := by
    have hn : -((n : ℤ) + 1) ≠ 0 := by omega
    simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), div_eq_mul_inv, one_mul] using
      hf (-((n : ℤ) + 1)) hn
  have hposSum : Summable (fun n : ℕ => ‖f ((n : ℤ) + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpos hmajorant
  have hnegSum : Summable (fun n : ℕ => ‖f (-((n : ℤ) + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hneg hmajorant
  have hmajorantBound :
      (∑' n : ℕ, M * (1 / (1 + β * ((n : ℝ) + 1)) ^ 2)) ≤ M / β := by
    rw [tsum_mul_left]
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hkernelBound hM
  have hp := (hposSum.tsum_le_tsum hpos hmajorant).trans hmajorantBound
  have hn := (hnegSum.tsum_le_tsum hneg hmajorant).trans hmajorantBound
  refine ⟨Summable.of_add_one_of_neg_add_one hposSum hnegSum, ?_⟩
  rw [tsum_of_add_one_of_neg_add_one hposSum hnegSum, hzero, norm_zero, add_zero]
  calc
    _ ≤ M / β + M / β := add_le_add hp hn
    _ = _ := by ring

theorem positive_dyadic_card_le {P : ℝ} (hP : 0 < P) (s : Finset ℕ+)
    (hs : ∀ r ∈ s, P < ((r : ℕ) : ℝ) ∧ ((r : ℕ) : ℝ) ≤ 2 * P) :
    (s.card : ℝ) ≤ 2 * P := by
  have himage : ∀ n ∈ s.image PNat.val, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    exact hs r hr
  have hcardNat : (s.image PNat.val).card ≤ ⌊2 * P⌋₊ := by
    simpa using Finset.card_le_card
      (real_dyadic_subset_Icc_floor hP (s.image PNat.val) himage)
  have hcard : (s.image PNat.val).card = s.card :=
    Finset.card_image_of_injective s PNat.coe_injective
  rw [hcard] at hcardNat
  exact (Nat.cast_le.mpr hcardNat).trans (Nat.floor_le (by positivity))

/-- The actual divisor bound is absorbed uniformly before the finite
dyadic block and all of its complex coefficients are selected. -/
theorem divisor_weighted_dyadic_sum (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 0 < P → ∀ s : Finset ℕ+,
      (∀ r ∈ s, P < ((r : ℕ) : ℝ) ∧ ((r : ℕ) : ℝ) ≤ 2 * P) →
      ∀ b : ℕ+ → ℂ, (∀ r ∈ s, ‖b r‖ ≤ ((r : ℕ).divisors.card : ℝ) ^ d) →
      (∑ r ∈ s, ‖b r‖ / Real.sqrt (r : ℕ)) ≤ C * P ^ (1 / 2 + η) := by
  obtain ⟨D, hD, hdiv⟩ := card_divisors_pow_subpolynomial d hη
  refine ⟨2 * D * (2 : ℝ) ^ η, by positivity, ?_⟩
  intro P hP s hs b hb
  have hpoint (r : ℕ+) (hr : r ∈ s) :
      ‖b r‖ / Real.sqrt (r : ℕ) ≤ D * (2 * P) ^ η / Real.sqrt P := by
    have hcoeff : ‖b r‖ ≤ D * (2 * P) ^ η :=
      (hb r hr).trans ((hdiv r r.pos).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (hs r hr).2 hη.le) hD.le))
    exact div_le_div₀ (by positivity) hcoeff (Real.sqrt_pos.mpr hP)
      (Real.sqrt_le_sqrt (hs r hr).1.le)
  have hpower : P * P ^ η / Real.sqrt P = P ^ (1 / 2 + η) := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hP).ne').mpr
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP]
    have he : (1 / 2 + η) + 1 / 2 = 1 + η := by ring
    rw [he, Real.rpow_add hP, Real.rpow_one]
  calc
    _ ≤ ∑ _r ∈ s, D * (2 * P) ^ η / Real.sqrt P := Finset.sum_le_sum hpoint
    _ = (s.card : ℝ) * (D * (2 * P) ^ η / Real.sqrt P) := by simp
    _ ≤ (2 * P) * (D * (2 * P) ^ η / Real.sqrt P) :=
      mul_le_mul_of_nonneg_right (positive_dyadic_card_le hP s hs) (by positivity)
    _ = (2 * D * (2 : ℝ) ^ η) * (P * P ^ η / Real.sqrt P) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hP.le]
      ring
    _ = _ := by rw [hpower]

end RawFourierAxis

/-- Uniform control by finitely many seminorms of the original weight.
A is arbitrary because the first Fourier frequency is exactly zero. -/
theorem periodicCubicFourierTerm_axis_norm_tsum_bound :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ (c r : ℕ) [NeZero c] [NeZero r], 1 < r →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ A B : ℝ, 0 < B →
      Summable (fun k : ℤ => ‖periodicCubicFourierTerm (r := r) G w A B (0, k)‖) ∧
      (∑' k : ℤ, ‖periodicCubicFourierTerm (r := r) G w A B (0, k)‖) ≤
        C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * (c : ℝ) * r / B := by
  obtain ⟨S, C, hC, hFourier⟩ := fourierTwo_derivative_decay 2 0
  refine ⟨S, 2 * C, by positivity, ?_⟩
  intro w c r _ _ hr G hG A B hB
  let M : ℝ := C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hM : 0 ≤ M := mul_nonneg hC.le (apply_nonneg _ _)
  have hcpos : 0 < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hcr : 0 < (c : ℝ) * r := mul_pos hcpos hrpos
  have hβ : 0 < B / ((c : ℝ) * r) := div_pos hB hcr
  have hpoint (k : ℤ) (_hk : k ≠ 0) :
      ‖periodicCubicFourierTerm (r := r) G w A B (0, k)‖ ≤
        M / (1 + (B / ((c : ℝ) * r)) * |(k : ℝ)|) ^ 2 := by
    have hdecay := hFourier w (0, B * (k : ℝ) / ((c : ℝ) * r))
    simp only [norm_iteratedFDeriv_zero, Prod.norm_def, norm_zero,
      Real.norm_eq_abs] at hdecay
    have habs : |B * (k : ℝ) / ((c : ℝ) * r)| =
        (B / ((c : ℝ) * r)) * |(k : ℝ)| := by
      rw [abs_div, abs_mul, abs_of_pos hB, abs_of_pos hcr]
      ring
    rw [max_eq_right (abs_nonneg _), habs] at hdecay
    change ‖periodicCubicDual (r := r) G 0 k *
      fourierTwo w (A * (0 : ℝ) / ((c : ℝ) * r))
        (B * (k : ℝ) / ((c : ℝ) * r))‖ ≤ _
    rw [mul_zero, zero_div, norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (periodicCubicDual_norm_le_one (r := r) G hG 0 k) (norm_nonneg _)).trans
        (by simpa only [one_mul, M] using hdecay)
  obtain ⟨hsum, hbound⟩ := RawFourierAxis.integer_norm_tsum_le hβ hM
    (periodicCubicFourierTerm_zero_second hr G w A B 0) hpoint
  refine ⟨hsum, ?_⟩
  convert hbound using 1 <;> dsimp [M] <;> field_simp [hB.ne', hcr.ne'] <;> ring

theorem periodicCubicFourierTerm_axis_tsum_norm_bound :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ (c r : ℕ) [NeZero c] [NeZero r], 1 < r →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ A B : ℝ, 0 < B →
      ‖∑' k : ℤ, periodicCubicFourierTerm (r := r) G w A B (0, k)‖ ≤
        C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * (c : ℝ) * r / B := by
  obtain ⟨S, C, hC, haxis⟩ := periodicCubicFourierTerm_axis_norm_tsum_bound
  refine ⟨S, C, hC, ?_⟩
  intro w c r _ _ hr G hG A B hB
  obtain ⟨hsum, hbound⟩ := haxis w c r hr G hG A B hB
  exact (norm_tsum_le_tsum_norm hsum).trans hbound

/-- The exact Gauss magnitude in the original Poisson normalization. -/
theorem raw_axis_gauss_weight_norm (r : ℕ) [NeZero r]
    (hr : Squarefree r) (h6 : r.Coprime 6) :
    ‖(ArithmeticFunction.moebius r : ℂ) *
      gaussSum (jacobiChar r) ZMod.stdAddChar / (r : ℂ) ^ 2‖ =
        Real.sqrt r / (r : ℝ) ^ 2 := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    norm_jacobi_gaussSum_squarefree r hr h6]
  have hmu : ‖(ArithmeticFunction.moebius r : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hr
  rw [hmu, one_mul]

/-- The manuscript's actual h=0 axis over a finite squarefree dyadic
block, with the common coefficients still arbitrary within a fixed
divisor bound. There is no Poisson premise in this axis estimate. -/
theorem raw_periodic_axis_dyadic_bound (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ (c : ℕ) [NeZero c],
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ A B : ℝ, 0 < B → ∀ P : ℝ, 0 < P → ∀ s : Finset ℕ+,
      (∀ r ∈ s, P < ((r : ℕ) : ℝ) ∧ ((r : ℕ) : ℝ) ≤ 2 * P) →
      (∀ r ∈ s, 1 < (r : ℕ)) → (∀ r ∈ s, Squarefree (r : ℕ)) →
      (∀ r ∈ s, (r : ℕ).Coprime 6) →
      ∀ b : ℕ+ → ℂ, (∀ r ∈ s, ‖b r‖ ≤ ((r : ℕ).divisors.card : ℝ) ^ d) →
      ‖∑ r ∈ s, b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
        gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2) *
          ∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k)‖ ≤
        C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (c : ℝ) * P ^ (1 / 2 + η) / B := by
  obtain ⟨S, C_A, hC_A, haxis⟩ := periodicCubicFourierTerm_axis_tsum_norm_bound
  obtain ⟨C_D, hC_D, hdyadic⟩ := RawFourierAxis.divisor_weighted_dyadic_sum d hη
  refine ⟨S, C_A * C_D, mul_pos hC_A hC_D, ?_⟩
  intro w c _ G hG A B hB P hP s hs hr hsf h6 b hb
  let W : ℝ := C_A * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hW : 0 ≤ W := mul_nonneg hC_A.le (apply_nonneg _ _)
  have hpoint (r : ℕ+) (hmem : r ∈ s) :
      ‖b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
        gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2) *
          ∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k)‖ ≤
        (W * c / B) * (‖b r‖ / Real.sqrt (r : ℕ)) := by
    have hrpos : (0 : ℝ) < (r : ℕ) := Nat.cast_pos.mpr r.pos
    have hsqrt : 0 < Real.sqrt (r : ℕ) := Real.sqrt_pos.mpr hrpos
    have hcancel : Real.sqrt (r : ℕ) / ((r : ℕ) : ℝ) ^ 2 * (r : ℕ) =
        1 / Real.sqrt (r : ℕ) := by
      calc
        _ = Real.sqrt (r : ℕ) / (r : ℕ) := by field_simp [hrpos.ne'] <;> ring
        _ = _ := (div_eq_div_iff hrpos.ne' hsqrt.ne').mpr (by
          simpa only [one_mul, pow_two] using Real.sq_sqrt hrpos.le)
    rw [norm_mul, norm_mul, raw_axis_gauss_weight_norm (r : ℕ) (hsf r hmem) (h6 r hmem)]
    calc
      _ ≤ (‖b r‖ * (Real.sqrt (r : ℕ) / ((r : ℕ) : ℝ) ^ 2)) *
          (W * c * (r : ℕ) / B) :=
        mul_le_mul_of_nonneg_left (haxis w c r (hr r hmem) G hG A B hB) (by positivity)
      _ = (W * c / B) * ‖b r‖ *
          (Real.sqrt (r : ℕ) / ((r : ℕ) : ℝ) ^ 2 * (r : ℕ)) := by ring
      _ = _ := by rw [hcancel]; ring
  calc
    _ ≤ ∑ r ∈ s, ‖b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
        gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2) *
          ∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r ∈ s, (W * c / B) * (‖b r‖ / Real.sqrt (r : ℕ)) :=
      Finset.sum_le_sum hpoint
    _ = (W * c / B) * (∑ r ∈ s, ‖b r‖ / Real.sqrt (r : ℕ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (W * c / B) * (C_D * P ^ (1 / 2 + η)) :=
      mul_le_mul_of_nonneg_left (hdyadic P hP s hs b hb) (by positivity)
    _ = _ := by dsimp [W]; ring

/-- Homogeneity retains an arbitrary nonnegative fixed coefficient
constant, including its zero case, in the actual dyadic axis bound. -/
theorem raw_periodic_axis_dyadic_bound_with_constant (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ (c : ℕ) [NeZero c],
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ A B : ℝ, 0 < B → ∀ P : ℝ, 0 < P → ∀ s : Finset ℕ+,
      (∀ r ∈ s, P < ((r : ℕ) : ℝ) ∧ ((r : ℕ) : ℝ) ≤ 2 * P) →
      (∀ r ∈ s, 1 < (r : ℕ)) → (∀ r ∈ s, Squarefree (r : ℕ)) →
      (∀ r ∈ s, (r : ℕ).Coprime 6) → ∀ C_b : ℝ, 0 ≤ C_b →
      ∀ b : ℕ+ → ℂ,
      (∀ r ∈ s, ‖b r‖ ≤ C_b * ((r : ℕ).divisors.card : ℝ) ^ d) →
      ‖∑ r ∈ s, b r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
        gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2) *
          ∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k)‖ ≤
        C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (c : ℝ) * P ^ (1 / 2 + η) / B := by
  obtain ⟨S, C, hC, haxis⟩ := raw_periodic_axis_dyadic_bound d hη
  refine ⟨S, C, hC, ?_⟩
  intro w c _ G hG A B hB P hP s hs hr hsf h6 C_b hC_b b hb
  let F : ℕ+ → ℂ := fun r =>
    ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
      gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2) *
        ∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k)
  have hreassoc (a : ℕ+ → ℂ) :
      (∑ r ∈ s, a r * ((ArithmeticFunction.moebius (r : ℕ) : ℂ) *
        gaussSum (jacobiChar (r : ℕ)) ZMod.stdAddChar / ((r : ℕ) : ℂ) ^ 2) *
          ∑' k : ℤ, periodicCubicFourierTerm (r := (r : ℕ)) G w A B (0, k)) =
        ∑ r ∈ s, a r * F r := by
    apply Finset.sum_congr rfl
    intro r _
    exact mul_assoc _ _ _
  rw [hreassoc b]
  by_cases hzero : C_b = 0
  · subst C_b
    have hbzero (r : ℕ+) (hmem : r ∈ s) : b r = 0 :=
      norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hb r hmem)
        (norm_nonneg _))
    have hsum : (∑ r ∈ s, b r * F r) = 0 :=
      Finset.sum_eq_zero (fun r hmem => by rw [hbzero r hmem, zero_mul])
    simp only [hsum, norm_zero, mul_zero, zero_mul, zero_div, le_refl]
  · have hpos : 0 < C_b := lt_of_le_of_ne hC_b (Ne.symm hzero)
    let a : ℕ+ → ℂ := fun r => b r / (C_b : ℂ)
    have ha (r : ℕ+) (hmem : r ∈ s) : ‖a r‖ ≤ ((r : ℕ).divisors.card : ℝ) ^ d := by
      dsimp [a]
      rw [norm_div, Complex.norm_of_nonneg hC_b]
      exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hb r hmem)
    have hcoeff (r : ℕ+) : (C_b : ℂ) * a r = b r := by
      dsimp [a]
      field_simp [Complex.ofReal_ne_zero.mpr hzero] <;> ring
    have hsum : (∑ r ∈ s, b r * F r) =
        (C_b : ℂ) * ∑ r ∈ s, a r * F r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact (congrArg (fun z : ℂ => z * F r) (hcoeff r).symm).trans
        (mul_assoc _ _ _)
    have hbase := haxis w c G hG A B hB P hP s hs hr hsf h6 a ha
    rw [hreassoc a] at hbase
    calc
      _ = C_b * ‖∑ r ∈ s, a r * F r‖ := by
        rw [hsum, norm_mul, Complex.norm_of_nonneg hC_b]
      _ ≤ C_b * (C * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (c : ℝ) * P ^ (1 / 2 + η) / B) :=
        mul_le_mul_of_nonneg_left hbase hC_b
      _ = _ := by ring

#print axioms RawFourierAxis.kernel_le_telescoping
#print axioms RawFourierAxis.kernel_sum_range_le
#print axioms RawFourierAxis.kernel_summable_and_tsum_le
#print axioms RawFourierAxis.integer_norm_tsum_le
#print axioms RawFourierAxis.positive_dyadic_card_le
#print axioms RawFourierAxis.divisor_weighted_dyadic_sum
#print axioms periodicCubicFourierTerm_axis_norm_tsum_bound
#print axioms periodicCubicFourierTerm_axis_tsum_norm_bound
#print axioms raw_axis_gauss_weight_norm
#print axioms raw_periodic_axis_dyadic_bound
#print axioms raw_periodic_axis_dyadic_bound_with_constant

end EllipticFirstMoment
