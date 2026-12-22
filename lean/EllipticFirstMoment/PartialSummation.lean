import EllipticFirstMoment.Smoothing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Exponential partial summation

This file proves the analytic identity in `eq:kernel` for finite coefficient
sequences, and for infinite sequences with explicitly stated absolute
convergence. The Lean index `n : ℕ` denotes the paper's positive index `n+1`.
No elliptic-curve coefficient bound or moment estimate is postulated here.
-/

namespace EllipticFirstMoment

open Set MeasureTheory

/-- The contribution of the coefficient at the positive index `n+1`
to the ordinary partial sum with cutoff `y`. -/
noncomputable def coefficientStep (c : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  if (n : ℝ) + 1 ≤ y then c else 0

/-- An ordinary finite partial sum, indexed by an arbitrary finite support. -/
noncomputable def finitePartialSum (s : Finset ℕ) (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ s, coefficientStep (c n) n y

/-- A cumulative sum. Below we prove that at every nonnegative cutoff this
is exactly the usual finite sum over the positive indices at most `y`. -/
noncomputable def cumulativeSum (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' n, coefficientStep (c n) n y

theorem coefficientStep_mul_kernel_eq_indicator (c : ℝ) (n : ℕ) (T y : ℝ) :
    coefficientStep c n y * exponentialKernel T y =
      (Ici ((n : ℝ) + 1)).indicator (fun x => c * exponentialKernel T x) y := by
  classical
  by_cases hy : (n : ℝ) + 1 ≤ y
  · simp [coefficientStep, hy]
  · simp [coefficientStep, hy]

theorem coefficientStep_kernel_integrable {T : ℝ} (hT : 0 < T)
    (c : ℝ) (n : ℕ) :
    IntegrableOn (fun y => coefficientStep c n y * exponentialKernel T y) (Ioi 1) := by
  simp_rw [coefficientStep_mul_kernel_eq_indicator]
  exact ((exponentialKernel_integrableOn hT 1).const_mul c).indicator measurableSet_Ici

/-- Integrating one step gives its exact exponential smoothing factor. -/
theorem coefficientStep_kernel_integral {T : ℝ} (hT : 0 < T)
    (c : ℝ) (n : ℕ) :
    (∫ y : ℝ in Ioi 1, coefficientStep c n y * exponentialKernel T y) =
      c * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  rw [← integral_Ici_eq_integral_Ioi]
  simp_rw [coefficientStep_mul_kernel_eq_indicator]
  rw [setIntegral_indicator measurableSet_Ici, Ici_inter_Ici, max_eq_right hn,
    integral_const_mul, integral_Ici_eq_integral_Ioi, exponentialKernel_integral hT]

/-- The exact finite version of the paper's partial-summation identity. -/
theorem finite_exponential_sum_eq_integral {T : ℝ} (hT : 0 < T)
    (s : Finset ℕ) (c : ℕ → ℝ) :
    (∑ n ∈ s, c n * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T))) =
      ∫ y : ℝ in Ioi 1, finitePartialSum s c y * exponentialKernel T y := by
  unfold finitePartialSum
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum s (fun n _ => coefficientStep_kernel_integrable hT (c n) n)]
  apply Finset.sum_congr rfl
  intro n hn
  exact (coefficientStep_kernel_integral hT (c n) n).symm

/-- The cumulative sum really has finite support at each cutoff. -/
theorem cumulativeSum_eq_range (c : ℕ → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    cumulativeSum c y = ∑ n ∈ Finset.range ⌊y⌋₊, c n := by
  have hcut (n : ℕ) : n < ⌊y⌋₊ ↔ (n : ℝ) + 1 ≤ y := by
    rw [← Nat.succ_le_iff, Nat.le_floor_iff hy]
    simp
  unfold cumulativeSum
  rw [tsum_eq_sum (s := Finset.range ⌊y⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    simp [coefficientStep, (hcut n).mp (Finset.mem_range.mp hn)]
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp [coefficientStep, mt (hcut n).mpr hn]

/-- Exact absolute integral of a single step. This turns the infinite
interchange condition into weighted absolute convergence of coefficients. -/
theorem coefficientStep_kernel_integral_norm {T : ℝ} (hT : 0 < T)
    (c : ℝ) (n : ℕ) :
    (∫ y : ℝ in Ioi 1, ‖coefficientStep c n y * exponentialKernel T y‖) =
      |c| * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)) := by
  have hnorm (y : ℝ) : ‖coefficientStep c n y * exponentialKernel T y‖ =
      coefficientStep |c| n y * exponentialKernel T y := by
    by_cases hy : (n : ℝ) + 1 ≤ y
    · simp [coefficientStep, hy, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (exponentialKernel_nonneg hT y)]
    · simp [coefficientStep, hy]
  simp_rw [hnorm]
  exact coefficientStep_kernel_integral hT |c| n

/-- The infinite partial-summation identity under its natural absolute
convergence hypothesis. For the paper one takes `c n` to be
`λ(n+1)/sqrt(n+1)`; proving that those actual coefficients satisfy the
hypothesis remains separate from this analytic theorem. -/
theorem exponential_tsum_eq_integral {T : ℝ} (hT : 0 < T)
    (c : ℕ → ℝ)
    (hc : Summable (fun n => |c n| *
      Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T)))) :
    (∑' n, c n * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T))) =
      ∫ y : ℝ in Ioi 1, cumulativeSum c y * exponentialKernel T y := by
  have hnorm : Summable (fun n => ∫ y : ℝ in Ioi 1,
      ‖coefficientStep (c n) n y * exponentialKernel T y‖) := by
    simpa only [coefficientStep_kernel_integral_norm hT] using hc
  calc
    (∑' n, c n * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T))) =
        ∑' n, ∫ y : ℝ in Ioi 1, coefficientStep (c n) n y * exponentialKernel T y := by
      apply tsum_congr
      intro n
      exact (coefficientStep_kernel_integral hT (c n) n).symm
    _ = ∫ y : ℝ in Ioi 1, ∑' n, coefficientStep (c n) n y * exponentialKernel T y :=
      integral_tsum_of_summable_integral_norm
        (fun n => coefficientStep_kernel_integrable hT (c n) n) hnorm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp only
        rw [tsum_mul_right]
        rfl)

/-- Any fixed polynomial bound on the coefficients suffices for the
absolute-convergence hypothesis in the infinite identity. This theorem
does not assert that elliptic-curve coefficients satisfy that bound. -/
theorem summable_exponential_coefficients_of_polynomial_bound {T : ℝ}
    (hT : 0 < T) (c : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1) ^ k) :
    Summable (fun n => |c n| * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T))) := by
  have hphase (n : ℕ) : -(2 * Real.pi * ((n : ℝ) + 1) / T) =
      -(2 * Real.pi / T) * ((n : ℝ) + 1) := by ring
  simp_rw [hphase]
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k *
      Real.exp (-(2 * Real.pi / T) * ((n : ℝ) + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr
        (Real.summable_pow_mul_exp_neg_nat_mul k (show 0 < 2 * Real.pi / T by positivity))
  refine (hs.mul_left C).of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  calc
    |c n| * Real.exp (-(2 * Real.pi / T) * ((n : ℝ) + 1)) ≤
        (C * ((n : ℝ) + 1) ^ k) *
          Real.exp (-(2 * Real.pi / T) * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le
    _ = _ := by ring

/-- A version of `eq:kernel` with only an explicit polynomial coefficient
bound as input. The analytic interchange is proved in this project. -/
theorem exponential_tsum_eq_integral_of_polynomial_bound {T : ℝ}
    (hT : 0 < T) (c : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1) ^ k) :
    (∑' n, c n * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T))) =
      ∫ y : ℝ in Ioi 1, cumulativeSum c y * exponentialKernel T y :=
  exponential_tsum_eq_integral hT c
    (summable_exponential_coefficients_of_polynomial_bound hT c C k hc)

#print axioms coefficientStep_mul_kernel_eq_indicator
#print axioms coefficientStep_kernel_integrable
#print axioms coefficientStep_kernel_integral
#print axioms finite_exponential_sum_eq_integral
#print axioms cumulativeSum_eq_range
#print axioms coefficientStep_kernel_integral_norm
#print axioms exponential_tsum_eq_integral
#print axioms summable_exponential_coefficients_of_polynomial_bound
#print axioms exponential_tsum_eq_integral_of_polynomial_bound

end EllipticFirstMoment
