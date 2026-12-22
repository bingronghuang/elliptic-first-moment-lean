import EllipticFirstMoment.LocalMeanEuler
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries

set_option autoImplicit false

/-! # Convergence and positivity of the actual large-prime mean product

At each prime greater than three the factor is the complete local Euler
mean; all other natural indices have factor one. Thus the product is the
actual Euler product over those primes. Its logarithm is summable because
the proved error is bounded by `256/p²`, and its product is strictly positive.
No global main-term constant or product-convergence hypothesis is an input.
The finite factors at 2 and 3 and the real weight remain separate.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open Filter
open scoped BigOperators Classical Topology

noncomputable def largePrimeEulerFactor (n : ℕ) : ℝ :=
  if h : n.Prime ∧ 3 < n then @primeLocalEulerMean n ⟨h.1⟩ else 1

noncomputable def largePrimeFirstMomentProduct : ℝ := ∏' n : ℕ, largePrimeEulerFactor n

theorem largePrimeEulerFactor_eq {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    largePrimeEulerFactor p = primeLocalEulerMean p := by
  have hp' : p.Prime ∧ 3 < p := ⟨(Fact.out : p.Prime), hp⟩
  simp only [largePrimeEulerFactor, dif_pos hp']

theorem largePrimeEulerFactor_pos (hH : PrimeCubicHasseInput) (n : ℕ) :
    0 < largePrimeEulerFactor n := by
  by_cases hn : n.Prime ∧ 3 < n
  · letI : Fact n.Prime := ⟨hn.1⟩
    rw [largePrimeEulerFactor_eq hn.2]
    exact primeLocalEulerMean_pos hH hn.2
  · simp only [largePrimeEulerFactor, dif_neg hn]
    norm_num

theorem largePrimeEulerFactor_sub_one_abs_le (hH : PrimeCubicHasseInput) (n : ℕ) :
    |largePrimeEulerFactor n - 1| ≤ 256 / (n : ℝ) ^ 2 := by
  by_cases hn : n.Prime ∧ 3 < n
  · letI : Fact n.Prime := ⟨hn.1⟩
    rw [largePrimeEulerFactor_eq hn.2]
    exact primeLocalEulerMean_sub_one_abs_le hH hn.2
  · simp only [largePrimeEulerFactor, dif_neg hn, sub_self, abs_zero]
    positivity

theorem largePrimeEulerFactor_abs_error_summable (hH : PrimeCubicHasseInput) :
    Summable (fun n : ℕ => |largePrimeEulerFactor n - 1|) := by
  have hmajor : Summable (fun n : ℕ => 256 / (n : ℝ) ^ 2) := by
    have hh := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left (256 : ℝ)
    simpa only [mul_one_div] using hh
  exact Summable.of_nonneg_of_le (fun n => abs_nonneg _)
    (largePrimeEulerFactor_sub_one_abs_le hH) hmajor

theorem largePrimeEulerFactor_log_summable (hH : PrimeCubicHasseInput) :
    Summable (fun n : ℕ => Real.log (largePrimeEulerFactor n)) := by
  have hnorm : Summable (fun n : ℕ => ‖largePrimeEulerFactor n - 1‖) := by
    simpa only [Real.norm_eq_abs] using largePrimeEulerFactor_abs_error_summable hH
  have herr : Summable (fun n : ℕ => largePrimeEulerFactor n - 1) := hnorm.of_norm
  have he (n : ℕ) : 1 + (largePrimeEulerFactor n - 1) = largePrimeEulerFactor n := by ring
  simpa only [he] using Real.summable_log_one_add_of_summable herr

theorem largePrimeEulerFactor_multipliable (hH : PrimeCubicHasseInput) :
    Multipliable largePrimeEulerFactor :=
  Real.multipliable_of_summable_log (largePrimeEulerFactor_pos hH)
    (largePrimeEulerFactor_log_summable hH)

theorem largePrimeFirstMomentProduct_eq_exp (hH : PrimeCubicHasseInput) :
    largePrimeFirstMomentProduct =
      Real.exp (∑' n : ℕ, Real.log (largePrimeEulerFactor n)) :=
  (Real.rexp_tsum_eq_tprod (largePrimeEulerFactor_pos hH)
    (largePrimeEulerFactor_log_summable hH)).symm

theorem largePrimeFirstMomentProduct_pos (hH : PrimeCubicHasseInput) :
    0 < largePrimeFirstMomentProduct := by
  rw [largePrimeFirstMomentProduct_eq_exp hH]
  exact Real.exp_pos _

/-- The ordinary increasing finite Euler products converge to the same
strictly positive product, not merely to an unspecified subsequential limit. -/
theorem largePrimeFirstMomentProduct_tendsto (hH : PrimeCubicHasseInput) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, largePrimeEulerFactor n)
      atTop (𝓝 largePrimeFirstMomentProduct) :=
  (largePrimeEulerFactor_multipliable hH).hasProd.tendsto_prod_nat

#print axioms largePrimeEulerFactor_eq
#print axioms largePrimeEulerFactor_pos
#print axioms largePrimeEulerFactor_sub_one_abs_le
#print axioms largePrimeEulerFactor_abs_error_summable
#print axioms largePrimeEulerFactor_log_summable
#print axioms largePrimeEulerFactor_multipliable
#print axioms largePrimeFirstMomentProduct_eq_exp
#print axioms largePrimeFirstMomentProduct_pos
#print axioms largePrimeFirstMomentProduct_tendsto

end EllipticFirstMoment
