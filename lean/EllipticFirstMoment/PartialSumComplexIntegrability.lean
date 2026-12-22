import EllipticFirstMoment.PartialSumIntegrability
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Complex coefficients in varying-length exponential smoothing

The cumulative sum is the actual finite sum over positive indices n+1
at most y. Its real and imaginary parts agree with the real cumulative
sums already defined in PartialSummation. Polynomial coefficient growth
proves the actual complex smoothed series absolutely summable and all
Bochner integrability required below.

Adding the two real Cauchy inequalities proves the norm-square estimate
with the original constant one. No integrability or moment estimate is
assumed, and the complex integral identity is proved separately.

New file, awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set

noncomputable def complexCumulativeSum (c : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range ⌊y⌋₊, c n

theorem complexCumulativeSum_re (c : ℕ → ℂ) (y : ℝ) :
    (complexCumulativeSum c y).re = cumulativeSum (fun n => (c n).re) y := by
  rw [complexCumulativeSum, Complex.re_sum, cumulativeSum_eq_range_all]

theorem complexCumulativeSum_im (c : ℕ → ℂ) (y : ℝ) :
    (complexCumulativeSum c y).im = cumulativeSum (fun n => (c n).im) y := by
  rw [complexCumulativeSum, Complex.im_sum, cumulativeSum_eq_range_all]

theorem complex_norm_sq_eq_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem complexCumulativeSum_norm_sq (c : ℕ → ℂ) (y : ℝ) :
    ‖complexCumulativeSum c y‖ ^ 2 =
      cumulativeSum (fun n => (c n).re) y ^ 2 +
        cumulativeSum (fun n => (c n).im) y ^ 2 := by
  rw [complex_norm_sq_eq_re_sq_add_im_sq, complexCumulativeSum_re, complexCumulativeSum_im]

theorem complexCumulativeSum_eq_re_add_im (c : ℕ → ℂ) (y : ℝ) :
    complexCumulativeSum c y =
      (cumulativeSum (fun n => (c n).re) y : ℂ) +
        (cumulativeSum (fun n => (c n).im) y : ℂ) * Complex.I := by
  rw [← complexCumulativeSum_re, ← complexCumulativeSum_im]
  exact (Complex.re_add_im _).symm

theorem complexCumulativeSum_measurable (c : ℕ → ℂ) :
    Measurable (complexCumulativeSum c) :=
  (measurable_of_countable (fun N : ℕ => ∑ n ∈ Finset.range N, c n)).comp Nat.measurable_floor

theorem complex_coefficient_re_polynomial_bound (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    ∀ n, |(c n).re| ≤ C * ((n : ℝ) + 1) ^ k :=
  fun n => (Complex.abs_re_le_norm _).trans (hc n)

theorem complex_coefficient_im_polynomial_bound (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    ∀ n, |(c n).im| ≤ C * ((n : ℝ) + 1) ^ k :=
  fun n => (Complex.abs_im_le_norm _).trans (hc n)

theorem complexCumulativeSum_norm_le_of_polynomial_bound
    (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) {y : ℝ} (hy : 1 ≤ y) :
    ‖complexCumulativeSum c y‖ ≤ C * y ^ (k + 1) := by
  have hcn : ∀ n, |‖c n‖| ≤ C * ((n : ℝ) + 1) ^ k := by
    intro n
    simpa only [abs_of_nonneg (norm_nonneg _)] using hc n
  calc
    _ ≤ ∑ n ∈ Finset.range ⌊y⌋₊, ‖c n‖ := norm_sum_le _ _
    _ = cumulativeSum (fun n => ‖c n‖) y := (cumulativeSum_eq_range_all _ _).symm
    _ ≤ |cumulativeSum (fun n => ‖c n‖) y| := le_abs_self _
    _ ≤ C * y ^ (k + 1) := cumulativeSum_abs_le_of_polynomial_bound _ C k hcn hy

theorem summable_complex_exponential_norm_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    Summable (fun n => ‖c n * (Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) : ℂ)‖) := by
  have hcn : ∀ n, |‖c n‖| ≤ C * ((n : ℝ) + 1) ^ k := by
    intro n
    simpa only [abs_of_nonneg (norm_nonneg _)] using hc n
  have h := summable_exponential_coefficients_of_polynomial_bound hT (fun n => ‖c n‖) C k hcn
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), abs_of_pos (Real.exp_pos _)] using h

theorem summable_complex_exponential_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    Summable (fun n => c n * (Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) : ℂ)) :=
  (summable_complex_exponential_norm_of_polynomial_bound hT c C k hc).of_norm

theorem complex_exponential_tsum_re_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    (∑' n, c n * (Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) : ℂ)).re =
      ∑' n, (c n).re * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) := by
  rw [Complex.re_tsum (summable_complex_exponential_of_polynomial_bound hT c C k hc)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem complex_exponential_tsum_im_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    (∑' n, c n * (Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) : ℂ)).im =
      ∑' n, (c n).im * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) := by
  rw [Complex.im_tsum (summable_complex_exponential_of_polynomial_bound hT c C k hc)]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

theorem complexCumulativeSum_kernel_integrable_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    IntegrableOn (fun y : ℝ =>
      complexCumulativeSum c y * (exponentialKernel T y : ℂ)) (Ioi 1) := by
  have hr := cumulativeSum_kernel_integrable_of_polynomial_bound hT (fun n => (c n).re) C k
    (complex_coefficient_re_polynomial_bound c C k hc)
  have hi := cumulativeSum_kernel_integrable_of_polynomial_bound hT (fun n => (c n).im) C k
    (complex_coefficient_im_polynomial_bound c C k hc)
  have hrC : IntegrableOn (fun y : ℝ =>
      ((cumulativeSum (fun n => (c n).re) y * exponentialKernel T y : ℝ) : ℂ)) (Ioi 1) := hr.ofReal
  have hiC : IntegrableOn (fun y : ℝ =>
      ((cumulativeSum (fun n => (c n).im) y * exponentialKernel T y : ℝ) : ℂ)) (Ioi 1) := hi.ofReal
  apply (hrC.add (hiC.mul_const Complex.I)).congr
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only [Pi.add_apply]
    rw [complexCumulativeSum_eq_re_add_im]
    push_cast
    ring)

theorem complexCumulativeSum_norm_sq_kernel_integrable_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    IntegrableOn (fun y : ℝ =>
      ‖complexCumulativeSum c y‖ ^ 2 * exponentialKernel T y) (Ioi 1) := by
  have hr := cumulativeSum_sq_kernel_integrable_of_polynomial_bound hT (fun n => (c n).re) C k
    (complex_coefficient_re_polynomial_bound c C k hc)
  have hi := cumulativeSum_sq_kernel_integrable_of_polynomial_bound hT (fun n => (c n).im) C k
    (complex_coefficient_im_polynomial_bound c C k hc)
  apply (hr.add hi).congr
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only [Pi.add_apply]
    rw [complexCumulativeSum_norm_sq]
    ring)

theorem complexCumulativeSum_norm_sq_envelope_integrable_of_polynomial_bound
    {V : ℝ} (hV : 0 < V) (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    IntegrableOn (fun y : ℝ =>
      ‖complexCumulativeSum c y‖ ^ 2 * exponentialEnvelope V y) (Ioi 1) := by
  have hr := cumulativeSum_sq_envelope_integrable_of_polynomial_bound hV (fun n => (c n).re) C k
    (complex_coefficient_re_polynomial_bound c C k hc)
  have hi := cumulativeSum_sq_envelope_integrable_of_polynomial_bound hV (fun n => (c n).im) C k
    (complex_coefficient_im_polynomial_bound c C k hc)
  apply (hr.add hi).congr
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only [Pi.add_apply]
    rw [complexCumulativeSum_norm_sq]
    ring)

/-- The complex Bochner integral is identified with the genuine complex
series after both projections and their integrability have been checked. -/
theorem complex_exponential_tsum_eq_integral_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    (∑' n, c n * (Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) : ℂ)) =
      ∫ y : ℝ in Ioi 1, complexCumulativeSum c y * (exponentialKernel T y : ℂ) := by
  have hint := complexCumulativeSum_kernel_integrable_of_polynomial_bound hT c C k hc
  have hre := integral_re hint
  have him := integral_im hint
  simp only [RCLike.re_to_complex] at hre
  simp only [RCLike.im_to_complex] at him
  apply Complex.ext
  · rw [complex_exponential_tsum_re_of_polynomial_bound hT c C k hc, ← hre]
    simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, complexCumulativeSum_re] using!
      exponential_tsum_eq_integral_of_polynomial_bound hT (fun n => (c n).re) C k
        (complex_coefficient_re_polynomial_bound c C k hc)
  · rw [complex_exponential_tsum_im_of_polynomial_bound hT c C k hc, ← him]
    simpa only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, complexCumulativeSum_im] using!
      exponential_tsum_eq_integral_of_polynomial_bound hT (fun n => (c n).im) C k
        (complex_coefficient_im_polynomial_bound c C k hc)

theorem complex_exponential_tsum_norm_sq_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    ‖∑' n, c n * (Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) : ℂ)‖ ^ 2 =
      (∑' n, (c n).re * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T))) ^ 2 +
        (∑' n, (c n).im * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T))) ^ 2 := by
  rw [complex_norm_sq_eq_re_sq_add_im_sq,
    complex_exponential_tsum_re_of_polynomial_bound hT c C k hc,
    complex_exponential_tsum_im_of_polynomial_bound hT c C k hc]

/-- The original constant one is retained: re² and im² add to the norm
square, so no factor two is lost in the complex extension. -/
theorem complex_exponential_tsum_norm_sq_le_envelope_of_polynomial_bound
    {T V : ℝ} (hT : 0 < T) (hTV : T ≤ V)
    (c : ℕ → ℂ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    ‖∑' n, c n * (Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) : ℂ)‖ ^ 2 ≤
      ∫ y : ℝ in Ioi 1, ‖complexCumulativeSum c y‖ ^ 2 * exponentialEnvelope V y := by
  have hcr := complex_coefficient_re_polynomial_bound c C k hc
  have hci := complex_coefficient_im_polynomial_bound c C k hc
  have hr := exponential_tsum_sq_le_envelope_of_polynomial_bound hT hTV (fun n => (c n).re) C k hcr
  have hi := exponential_tsum_sq_le_envelope_of_polynomial_bound hT hTV (fun n => (c n).im) C k hci
  have hrInt := cumulativeSum_sq_envelope_integrable_of_polynomial_bound
    (hT.trans_le hTV) (fun n => (c n).re) C k hcr
  have hiInt := cumulativeSum_sq_envelope_integrable_of_polynomial_bound
    (hT.trans_le hTV) (fun n => (c n).im) C k hci
  rw [complex_exponential_tsum_norm_sq_of_polynomial_bound hT c C k hc]
  calc
    _ ≤ (∫ y : ℝ in Ioi 1, cumulativeSum (fun n => (c n).re) y ^ 2 * exponentialEnvelope V y) +
        ∫ y : ℝ in Ioi 1, cumulativeSum (fun n => (c n).im) y ^ 2 * exponentialEnvelope V y :=
      add_le_add hr hi
    _ = _ := by
      rw [← integral_add hrInt hiInt]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp only
        rw [complexCumulativeSum_norm_sq]
        ring)

/-- The finite-family inequality for arbitrary complex coefficient
sequences. Each length and each polynomial coefficient bound can vary
with the family index; only the common upper length V is fixed. -/
theorem varyingLength_complex_exponential_tsum_norm_sq_le_envelope_of_polynomial_bound
    {ι : Type*} (S : Finset ι) (c : ι → ℕ → ℂ) (C : ι → ℝ) (k : ι → ℕ)
    {T W : ι → ℝ} {V : ℝ}
    (hT : ∀ i ∈ S, 0 < T i) (hTV : ∀ i ∈ S, T i ≤ V)
    (hW : ∀ i ∈ S, 0 ≤ W i)
    (hc : ∀ i ∈ S, ∀ n, ‖c i n‖ ≤ C i * ((n : ℝ) + 1) ^ k i) :
    (∑ i ∈ S, W i *
      ‖∑' n, c i n * (Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T i)) : ℂ)‖ ^ 2) ≤
    ∫ y : ℝ in Ioi 1, exponentialEnvelope V y *
      (∑ i ∈ S, W i * ‖complexCumulativeSum (c i) y‖ ^ 2) := by
  have hEnv (i : ι) (hi : i ∈ S) :=
    complexCumulativeSum_norm_sq_envelope_integrable_of_polynomial_bound
      ((hT i hi).trans_le (hTV i hi)) (c i) (C i) (k i) (hc i hi)
  calc
    _ ≤ ∑ i ∈ S, W i *
        (∫ y : ℝ in Ioi 1, ‖complexCumulativeSum (c i) y‖ ^ 2 * exponentialEnvelope V y) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (complex_exponential_tsum_norm_sq_le_envelope_of_polynomial_bound
          (hT i hi) (hTV i hi) (c i) (C i) (k i) (hc i hi)) (hW i hi)
    _ = ∫ y : ℝ in Ioi 1, ∑ i ∈ S,
        W i * (‖complexCumulativeSum (c i) y‖ ^ 2 * exponentialEnvelope V y) := by
      rw [integral_finsetSum S (fun i hi => (hEnv i hi).const_mul (W i))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp only
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring)

theorem complex_polynomial_bound_mul_bounded
    (a c : ℕ → ℂ) (C : ℝ) (k : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hc : ∀ n, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    ∀ n, ‖a n * c n‖ ≤ C * ((n : ℝ) + 1) ^ k := by
  intro n
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (ha n) (norm_nonneg (c n))).trans
    (by simpa only [one_mul] using hc n)

/-- The model-independent coefficients in the manuscript satisfy
norm(a_n)≤1. Multiplying by them leaves the same polynomial majorants,
so the inequality is uniform over all such complex coefficient choices. -/
theorem varyingLength_bounded_complex_coefficients_norm_sq_le_envelope
    {ι : Type*} (S : Finset ι) (c : ι → ℕ → ℂ) (C : ι → ℝ) (k : ι → ℕ)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {T W : ι → ℝ} {V : ℝ}
    (hT : ∀ i ∈ S, 0 < T i) (hTV : ∀ i ∈ S, T i ≤ V)
    (hW : ∀ i ∈ S, 0 ≤ W i)
    (hc : ∀ i ∈ S, ∀ n, ‖c i n‖ ≤ C i * ((n : ℝ) + 1) ^ k i) :
    (∑ i ∈ S, W i *
      ‖∑' n, (a n * c i n) * (Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T i)) : ℂ)‖ ^ 2) ≤
    ∫ y : ℝ in Ioi 1, exponentialEnvelope V y *
      (∑ i ∈ S, W i * ‖complexCumulativeSum (fun n => a n * c i n) y‖ ^ 2) :=
  varyingLength_complex_exponential_tsum_norm_sq_le_envelope_of_polynomial_bound
    S (fun i n => a n * c i n) C k hT hTV hW
      (fun i hi => complex_polynomial_bound_mul_bounded a (c i) (C i) (k i) ha (hc i hi))

#print axioms complexCumulativeSum_re
#print axioms complexCumulativeSum_im
#print axioms complex_norm_sq_eq_re_sq_add_im_sq
#print axioms complexCumulativeSum_norm_sq
#print axioms complexCumulativeSum_eq_re_add_im
#print axioms complexCumulativeSum_measurable
#print axioms complex_coefficient_re_polynomial_bound
#print axioms complex_coefficient_im_polynomial_bound
#print axioms complexCumulativeSum_norm_le_of_polynomial_bound
#print axioms summable_complex_exponential_norm_of_polynomial_bound
#print axioms summable_complex_exponential_of_polynomial_bound
#print axioms complex_exponential_tsum_re_of_polynomial_bound
#print axioms complex_exponential_tsum_im_of_polynomial_bound
#print axioms complexCumulativeSum_kernel_integrable_of_polynomial_bound
#print axioms complexCumulativeSum_norm_sq_kernel_integrable_of_polynomial_bound
#print axioms complexCumulativeSum_norm_sq_envelope_integrable_of_polynomial_bound
#print axioms complex_exponential_tsum_eq_integral_of_polynomial_bound
#print axioms complex_exponential_tsum_norm_sq_of_polynomial_bound
#print axioms complex_exponential_tsum_norm_sq_le_envelope_of_polynomial_bound
#print axioms varyingLength_complex_exponential_tsum_norm_sq_le_envelope_of_polynomial_bound
#print axioms complex_polynomial_bound_mul_bounded
#print axioms varyingLength_bounded_complex_coefficients_norm_sq_le_envelope

end EllipticFirstMoment
