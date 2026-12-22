import EllipticFirstMoment.PartialSummation
import EllipticFirstMoment.ExponentialMoments
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Automatic integrability of the actual cumulative sums

A polynomial bound on the coefficients proves measurability and a
polynomial bound for the cumulative sum already defined in
PartialSummation. The proved Gamma envelope moments then give every
positive integer power needed in the smoothing inequalities.

The final individual and finite-family inequalities concern the actual
exponentially smoothed coefficient series. No integrability premise or
polynomial moment estimate is assumed. The coefficients retain the
paper's indexing convention: Lean n denotes the positive index n+1.

New file, awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory Set

theorem cumulativeSum_eq_range_all (c : ℕ → ℝ) (y : ℝ) :
    cumulativeSum c y = ∑ n ∈ Finset.range ⌊y⌋₊, c n := by
  by_cases hy : 0 ≤ y
  · exact cumulativeSum_eq_range c hy
  · have hy' : y ≤ 0 := (lt_of_not_ge hy).le
    have hz (n : ℕ) : coefficientStep (c n) n y = 0 := by
      have hn : ¬(n : ℝ) + 1 ≤ y := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      simp only [coefficientStep, if_neg hn]
    simp only [cumulativeSum, hz, tsum_zero, Nat.floor_of_nonpos hy',
      Finset.range_zero, Finset.sum_empty]

theorem cumulativeSum_measurable (c : ℕ → ℝ) : Measurable (cumulativeSum c) := by
  have heq : cumulativeSum c =
      (fun y : ℝ => ∑ n ∈ Finset.range ⌊y⌋₊, c n) :=
    funext (cumulativeSum_eq_range_all c)
  rw [heq]
  exact (measurable_of_countable (fun N : ℕ => ∑ n ∈ Finset.range N, c n)).comp
    Nat.measurable_floor

theorem coefficient_polynomial_bound_nonneg (c : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1) ^ k) : 0 ≤ C := by
  simpa only [Nat.cast_zero, zero_add, one_pow, mul_one] using
    (abs_nonneg (c 0)).trans (hc 0)

theorem cumulativeSum_abs_le_of_polynomial_bound (c : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1) ^ k) {y : ℝ} (hy : 1 ≤ y) :
    |cumulativeSum c y| ≤ C * y ^ (k + 1) := by
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hC := coefficient_polynomial_bound_nonneg c C k hc
  rw [cumulativeSum_eq_range_all]
  calc
    _ ≤ ∑ n ∈ Finset.range ⌊y⌋₊, |c n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range ⌊y⌋₊, C * y ^ k := by
      apply Finset.sum_le_sum
      intro n hn
      have hny : (n : ℝ) + 1 ≤ y := by
        have hn' : n + 1 ≤ ⌊y⌋₊ := Nat.succ_le_iff.mpr (Finset.mem_range.mp hn)
        simpa only [Nat.cast_add, Nat.cast_one] using (Nat.le_floor_iff hy0).mp hn'
      exact (hc n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hny k) hC)
    _ = (⌊y⌋₊ : ℝ) * (C * y ^ k) := by simp
    _ ≤ y * (C * y ^ k) := mul_le_mul_of_nonneg_right (Nat.floor_le hy0)
      (mul_nonneg hC (pow_nonneg hy0 k))
    _ = C * y ^ (k + 1) := by rw [pow_succ]; ring

theorem exponentialEnvelope_measurable (V : ℝ) : Measurable (exponentialEnvelope V) := by
  unfold exponentialEnvelope
  fun_prop

theorem exponentialKernel_measurable (T : ℝ) : Measurable (exponentialKernel T) := by
  unfold exponentialKernel
  fun_prop

/-- The Gamma estimate handles every positive integer power. In
particular, m=1 and m=2 give all finiteness hypotheses used by Cauchy. -/
theorem cumulativeSum_pow_envelope_integrable_of_polynomial_bound
    {V : ℝ} (hV : 0 < V) (c : ℕ → ℝ) (C : ℝ) (k m : ℕ) (hm : 0 < m)
    (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1) ^ k) :
    IntegrableOn (fun y : ℝ => cumulativeSum c y ^ m * exponentialEnvelope V y) (Ioi 1) := by
  have hs : 0 < (((k + 1) * m : ℕ) : ℝ) := by positivity
  have hi : IntegrableOn
      (fun y : ℝ => C ^ m * (y ^ ((k + 1) * m) * exponentialEnvelope V y)) (Ioi 1) := by
    simpa only [Real.rpow_natCast] using!
      (exponentialEnvelope_rpow_integrable_one hV hs).const_mul (C ^ m)
  apply hi.mono'
    (((cumulativeSum_measurable c).pow_const m).mul
      (exponentialEnvelope_measurable V)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy1 : 1 ≤ y := (show (1 : ℝ) < y from hy).le
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  have hE : 0 ≤ exponentialEnvelope V y := by unfold exponentialEnvelope; positivity
  simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hE]
  calc
    _ ≤ (C * y ^ (k + 1)) ^ m * exponentialEnvelope V y :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (cumulativeSum_abs_le_of_polynomial_bound c C k hc hy1) m)
        hE
    _ = C ^ m * (y ^ ((k + 1) * m) * exponentialEnvelope V y) := by
      rw [mul_pow, ← pow_mul]
      ring

theorem cumulativeSum_pow_kernel_integrable_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℝ) (C : ℝ) (k m : ℕ) (hm : 0 < m)
    (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1) ^ k) :
    IntegrableOn (fun y : ℝ => cumulativeSum c y ^ m * exponentialKernel T y) (Ioi 1) := by
  have hi := cumulativeSum_pow_envelope_integrable_of_polynomial_bound hT c C k m hm hc
  apply hi.norm.mono'
    (((cumulativeSum_measurable c).pow_const m).mul
      (exponentialKernel_measurable T)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := zero_lt_one.trans (show (1 : ℝ) < y from hy)
  have hE : 0 ≤ exponentialEnvelope T y := by unfold exponentialEnvelope; positivity
  simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (exponentialKernel_nonneg hT y), abs_of_nonneg hE]
  exact mul_le_mul_of_nonneg_left (exponentialKernel_le_paperEnvelope hT le_rfl hy0)
    (pow_nonneg (abs_nonneg (cumulativeSum c y)) m)

theorem cumulativeSum_kernel_integrable_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1) ^ k) :
    IntegrableOn (fun y : ℝ => cumulativeSum c y * exponentialKernel T y) (Ioi 1) := by
  simpa only [pow_one] using
    cumulativeSum_pow_kernel_integrable_of_polynomial_bound hT c C k 1 (by norm_num) hc

theorem cumulativeSum_sq_kernel_integrable_of_polynomial_bound
    {T : ℝ} (hT : 0 < T) (c : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1) ^ k) :
    IntegrableOn (fun y : ℝ => cumulativeSum c y ^ 2 * exponentialKernel T y) (Ioi 1) :=
  cumulativeSum_pow_kernel_integrable_of_polynomial_bound hT c C k 2 (by norm_num) hc

theorem cumulativeSum_sq_envelope_integrable_of_polynomial_bound
    {V : ℝ} (hV : 0 < V) (c : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1) ^ k) :
    IntegrableOn (fun y : ℝ => cumulativeSum c y ^ 2 * exponentialEnvelope V y) (Ioi 1) :=
  cumulativeSum_pow_envelope_integrable_of_polynomial_bound hV c C k 2 (by norm_num) hc

/-- Cauchy for the true smoothed series, with all integrability derived
from a coefficient bound rather than supplied as independent inputs. -/
theorem exponential_tsum_sq_le_envelope_of_polynomial_bound
    {T V : ℝ} (hT : 0 < T) (hTV : T ≤ V)
    (c : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1) ^ k) :
    (∑' n, c n * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T))) ^ 2 ≤
      ∫ y : ℝ in Ioi 1, cumulativeSum c y ^ 2 * exponentialEnvelope V y := by
  rw [exponential_tsum_eq_integral_of_polynomial_bound hT c C k hc]
  exact exponentialKernel_integral_sq_le_envelope hT hTV
    (cumulativeSum_kernel_integrable_of_polynomial_bound hT c C k hc)
    (cumulativeSum_sq_kernel_integrable_of_polynomial_bound hT c C k hc)
    (cumulativeSum_sq_envelope_integrable_of_polynomial_bound (hT.trans_le hTV) c C k hc)

/-- The finite-family varying-length inequality for actual smoothed
coefficient series. The lengths may depend arbitrarily on the family
index. Polynomial bounds can also vary with that index. -/
theorem varyingLength_exponential_tsum_sq_le_envelope_of_polynomial_bound
    {ι : Type*} (S : Finset ι) (c : ι → ℕ → ℝ) (C : ι → ℝ) (k : ι → ℕ)
    {T W : ι → ℝ} {V : ℝ}
    (hT : ∀ i ∈ S, 0 < T i) (hTV : ∀ i ∈ S, T i ≤ V)
    (hW : ∀ i ∈ S, 0 ≤ W i)
    (hc : ∀ i ∈ S, ∀ n, |c i n| ≤ C i * ((n : ℝ) + 1) ^ k i) :
    (∑ i ∈ S, W i *
      (∑' n, c i n * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T i))) ^ 2) ≤
    ∫ y : ℝ in Ioi 1, exponentialEnvelope V y *
      (∑ i ∈ S, W i * cumulativeSum (c i) y ^ 2) := by
  calc
    _ = ∑ i ∈ S, W i *
        (∫ y : ℝ in Ioi 1, cumulativeSum (c i) y * exponentialKernel (T i) y) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [exponential_tsum_eq_integral_of_polynomial_bound
        (hT i hi) (c i) (C i) (k i) (hc i hi)]
    _ ≤ _ := varyingLength_sum_sq_le_envelope S hT hTV hW
      (fun i hi => cumulativeSum_kernel_integrable_of_polynomial_bound
        (hT i hi) (c i) (C i) (k i) (hc i hi))
      (fun i hi => cumulativeSum_sq_kernel_integrable_of_polynomial_bound
        (hT i hi) (c i) (C i) (k i) (hc i hi))
      (fun i hi => cumulativeSum_sq_envelope_integrable_of_polynomial_bound
        ((hT i hi).trans_le (hTV i hi)) (c i) (C i) (k i) (hc i hi))

#print axioms cumulativeSum_eq_range_all
#print axioms cumulativeSum_measurable
#print axioms coefficient_polynomial_bound_nonneg
#print axioms cumulativeSum_abs_le_of_polynomial_bound
#print axioms exponentialEnvelope_measurable
#print axioms exponentialKernel_measurable
#print axioms cumulativeSum_pow_envelope_integrable_of_polynomial_bound
#print axioms cumulativeSum_pow_kernel_integrable_of_polynomial_bound
#print axioms cumulativeSum_kernel_integrable_of_polynomial_bound
#print axioms cumulativeSum_sq_kernel_integrable_of_polynomial_bound
#print axioms cumulativeSum_sq_envelope_integrable_of_polynomial_bound
#print axioms exponential_tsum_sq_le_envelope_of_polynomial_bound
#print axioms varyingLength_exponential_tsum_sq_le_envelope_of_polynomial_bound

end EllipticFirstMoment
