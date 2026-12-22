import EllipticFirstMoment.LocalMeanWeightedEuler
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order

set_option autoImplicit false

/-! # The weighted absolute large-prime Euler product

For `theta < 1/4`, the local error exponent `4*theta-2` is less than -1.
The actual absolute coefficient-mean factors therefore have a convergent
product. All finite products, with arbitrary prime and local exponent
cutoffs, are bounded by this one product; the bound is independent of the
cutoffs. This does not yet identify the mean of the global polynomial.
Draft pending coordinated build.
-/

namespace EllipticFirstMoment

open Filter
open scoped BigOperators Classical Topology

noncomputable def largePrimeAbsoluteEulerFactor (θ : ℝ) (n : ℕ) : ℝ :=
  if hn : n.Prime ∧ 3 < n then @primeLocalAbsoluteEulerMean n ⟨hn.1⟩ θ else 1

noncomputable def largePrimeAbsoluteEulerProduct (θ : ℝ) : ℝ :=
  ∏' n : ℕ, largePrimeAbsoluteEulerFactor θ n

theorem largePrimeAbsoluteEulerFactor_eq {p : ℕ} [Fact p.Prime] (hp : 3 < p) (θ : ℝ) :
    largePrimeAbsoluteEulerFactor θ p = primeLocalAbsoluteEulerMean p θ := by
  have hp' : p.Prime ∧ 3 < p := ⟨(Fact.out : p.Prime), hp⟩
  simp only [largePrimeAbsoluteEulerFactor, dif_pos hp']

theorem largePrimeAbsoluteEulerFactor_one_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 2) (n : ℕ) : 1 ≤ largePrimeAbsoluteEulerFactor θ n := by
  by_cases hn : n.Prime ∧ 3 < n
  · letI : Fact n.Prime := ⟨hn.1⟩
    rw [largePrimeAbsoluteEulerFactor_eq hn.2]
    exact primeLocalAbsoluteEulerMean_one_le hH hθ hn.2
  · simp only [largePrimeAbsoluteEulerFactor, dif_neg hn, le_refl]

theorem largePrimeAbsoluteEulerFactor_sub_one_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 2) (n : ℕ) :
    largePrimeAbsoluteEulerFactor θ n - 1 ≤
      localMeanWeightedTailConstant θ * (n : ℝ) ^ (4 * θ - 2) := by
  by_cases hn : n.Prime ∧ 3 < n
  · letI : Fact n.Prime := ⟨hn.1⟩
    rw [largePrimeAbsoluteEulerFactor_eq hn.2]
    exact primeLocalAbsoluteEulerMean_sub_one_le hH hθ hn.2
  · simp only [largePrimeAbsoluteEulerFactor, dif_neg hn, sub_self]
    exact mul_nonneg (localMeanWeightedTailConstant_pos θ).le
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem largePrimeAbsoluteEulerFactor_error_summable (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) :
    Summable (fun n : ℕ => largePrimeAbsoluteEulerFactor θ n - 1) := by
  have hhalf : θ < 1 / 2 := by linarith
  have hmajor : Summable (fun n : ℕ =>
      localMeanWeightedTailConstant θ * (n : ℝ) ^ (4 * θ - 2)) :=
    (Real.summable_nat_rpow.mpr (by linarith : 4 * θ - 2 < -1)).mul_left _
  exact Summable.of_nonneg_of_le
    (fun n => sub_nonneg.mpr (largePrimeAbsoluteEulerFactor_one_le hH hhalf n))
    (largePrimeAbsoluteEulerFactor_sub_one_le hH hhalf) hmajor

theorem largePrimeAbsoluteEulerFactor_log_summable (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) :
    Summable (fun n : ℕ => Real.log (largePrimeAbsoluteEulerFactor θ n)) := by
  have he (n : ℕ) : 1 + (largePrimeAbsoluteEulerFactor θ n - 1) =
      largePrimeAbsoluteEulerFactor θ n := by ring
  simpa only [he] using Real.summable_log_one_add_of_summable
    (largePrimeAbsoluteEulerFactor_error_summable hH hθ)

theorem largePrimeAbsoluteEulerFactor_multipliable (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) : Multipliable (largePrimeAbsoluteEulerFactor θ) :=
  Real.multipliable_of_summable_log
    (fun n => lt_of_lt_of_le zero_lt_one
      (largePrimeAbsoluteEulerFactor_one_le hH (θ := θ) (by linarith) n))
    (largePrimeAbsoluteEulerFactor_log_summable hH hθ)

theorem largePrimeAbsoluteEulerProduct_pos (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) : 0 < largePrimeAbsoluteEulerProduct θ := by
  have he := Real.rexp_tsum_eq_tprod
    (fun n => lt_of_lt_of_le zero_lt_one
      (largePrimeAbsoluteEulerFactor_one_le hH (θ := θ) (by linarith) n))
    (largePrimeAbsoluteEulerFactor_log_summable hH hθ)
  unfold largePrimeAbsoluteEulerProduct
  rw [← he]
  exact Real.exp_pos _

theorem largePrimeAbsoluteEulerProduct_finite_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) (P : Finset ℕ) :
    (∏ p ∈ P, largePrimeAbsoluteEulerFactor θ p) ≤ largePrimeAbsoluteEulerProduct θ := by
  have hhalf : θ < 1 / 2 := by linarith
  exact (largePrimeAbsoluteEulerFactor_multipliable hH hθ).prod_le_tprod_of_nonneg
    (fun n _ => zero_le_one.trans (largePrimeAbsoluteEulerFactor_one_le hH hhalf n))
    (fun n _ => largePrimeAbsoluteEulerFactor_one_le hH hhalf n)

/-- Each actual local exponent set may depend on the prime. Its cardinality
never enters the bound, because the full local absolute series is summable. -/
theorem primeLocalAbsoluteEulerMean_finite_le (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 2) {p : ℕ} [Fact p.Prime] (hp : 3 < p) (S : Finset ℕ) :
    (∑ n ∈ S, |covarianceLocalAverage p (fun _ _ => 1) n 0| *
      ((p : ℝ) ^ (θ - 1 / 2)) ^ n) ≤ primeLocalAbsoluteEulerMean p θ :=
  (primeLocalAbsoluteEulerMean_summable hH hθ hp).sum_le_tsum S (fun n _ => by positivity)

theorem largePrimeAbsoluteEulerProduct_tendsto (hH : PrimeCubicHasseInput)
    {θ : ℝ} (hθ : θ < 1 / 4) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, largePrimeAbsoluteEulerFactor θ n)
      atTop (𝓝 (largePrimeAbsoluteEulerProduct θ)) :=
  (largePrimeAbsoluteEulerFactor_multipliable hH hθ).hasProd.tendsto_prod_nat

#print axioms largePrimeAbsoluteEulerFactor_eq
#print axioms largePrimeAbsoluteEulerFactor_one_le
#print axioms largePrimeAbsoluteEulerFactor_sub_one_le
#print axioms largePrimeAbsoluteEulerFactor_error_summable
#print axioms largePrimeAbsoluteEulerFactor_log_summable
#print axioms largePrimeAbsoluteEulerFactor_multipliable
#print axioms largePrimeAbsoluteEulerProduct_pos
#print axioms largePrimeAbsoluteEulerProduct_finite_le
#print axioms primeLocalAbsoluteEulerMean_finite_le
#print axioms largePrimeAbsoluteEulerProduct_tendsto

end EllipticFirstMoment
