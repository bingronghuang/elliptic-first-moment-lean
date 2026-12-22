import EllipticFirstMoment.DeletedAFE
import EllipticFirstMoment.PartialSummation
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Finite Euler convolution and infinite exponential series

This module proves the coefficient convolution and justified infinite sum
rearrangement required before applying the stable DeletedAFE algebra.
-/

namespace EllipticFirstMoment.EulerDeletion

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponential series of the paper, with the natural-number index
shifted by one to exclude zero. In an application `λ` is the actual
normalized Dirichlet-coefficient sequence. -/
noncomputable def curveExponentialSeries (lam : ℕ → ℝ) (T : ℝ) : ℝ :=
  ∑' n : ℕ, (lam (n + 1) / Real.sqrt ((n : ℝ) + 1)) *
    Real.exp (-(2 * Real.pi * ((n : ℝ) + 1) / T))

/-- The actual coefficient contribution of the finite deletion polynomial,
before regrouping the double series by its output index `d*(n+1)`.
Identifying this with the paper's formal-model coefficients is separate. -/
noncomputable def deletionCoefficientSeries (p : ι → ℕ) (a : ι → ℝ)
    (g : ι → Bool) (lam : ℕ → ℝ) (U : ℝ) : ℝ :=
  ∑ d ∈ (∏ i, (p i) ^ 2).divisors,
    ∑' n : ℕ, (deletionCoeff p a g d * lam (n + 1) /
        Real.sqrt ((d : ℝ) * ((n : ℝ) + 1))) *
      Real.exp (-(2 * Real.pi * ((d : ℝ) * ((n : ℝ) + 1)) / U))

/-- Multiplying the Dirichlet coefficients by each deletion monomial gives
the smoothing length `U/d`, with exactly the coefficient `ρ(d)/sqrt(d)`.
The equality uses only scalar linearity of `tsum`; absolute convergence in
the elliptic-curve application must additionally be supplied or proved. -/
theorem deletionCoefficientSeries_eq_scaled (p : ι → ℕ) (a : ι → ℝ)
    (g : ι → Bool) (lam : ℕ → ℝ) (U : ℝ) :
    deletionCoefficientSeries p a g lam U =
      ∑ d ∈ (∏ i, (p i) ^ 2).divisors,
        (deletionCoeff p a g d / Real.sqrt d) * curveExponentialSeries lam (U / d) := by
  unfold deletionCoefficientSeries curveExponentialSeries
  apply Finset.sum_congr rfl
  intro d hd
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  exact (singleDeletionTerm_normalization (deletionCoeff p a g d)
    (lam (n + 1)) d ((n : ℝ) + 1) U (Nat.cast_nonneg d)).symm

/-- The deleted AFE specialized to the explicitly defined coefficient
series. The sole functional-equation hypothesis is the classical base AFE. -/
theorem deleted_AFE_series (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool)
    (lam : ℕ → ℝ) (hp : ∀ i, 0 < p i) {N ε L U : ℝ}
    (hU : 0 < U) (hbase : BaseAFE N ε L (curveExponentialSeries lam)) :
    deletionCenter p a g * L = deletionCoefficientSeries p a g lam U +
      ε * (∑ d ∈ (∏ i, (p i) ^ 2).divisors,
        (deletionCoeff p a g d / Real.sqrt d) * curveExponentialSeries lam (N * d / U)) := by
  rw [deletionCoefficientSeries_eq_scaled]
  exact deleted_AFE_divisors p a g hp hU hbase

/-- A summand with index zero defined by real division; its value at zero is
zero, so the resulting natural-number series equals the positive-index one. -/
noncomputable def exponentialSummand (lam : ℕ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  (lam n / Real.sqrt n) * Real.exp (-(2 * Real.pi * n / T))

theorem curveExponentialSeries_eq_tsum_nat (lam : ℕ → ℝ) (T : ℝ) :
    curveExponentialSeries lam T = ∑' n : ℕ, exponentialSummand lam T n := by
  have hz := tsum_pnat_eq_tsum_of_eq_zero (f := exponentialSummand lam T)
    (by simp [exponentialSummand])
  rw [tsum_pnat_eq_tsum_succ] at hz
  simpa only [curveExponentialSeries, exponentialSummand, Nat.cast_add, Nat.cast_one] using hz

/-- The Dirichlet coefficient produced by one monomial `ρ*d^{-s}`. -/
noncomputable def monomialCoefficient (d : ℕ) (ρ : ℝ) (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  if d ∣ n then ρ * lam (n / d) else 0

theorem monomialSummand_at_mul (d : ℕ) (hd : 0 < d) (ρ : ℝ)
    (lam : ℕ → ℝ) (U : ℝ) (m : ℕ) :
    exponentialSummand (monomialCoefficient d ρ lam) U (d * m) =
      (ρ / Real.sqrt d) * exponentialSummand lam (U / d) m := by
  simp only [exponentialSummand, monomialCoefficient, dvd_mul_right, ite_true,
    Nat.mul_div_cancel_left _ hd, Nat.cast_mul]
  exact (singleDeletionTerm_normalization ρ (lam m) d m U (Nat.cast_nonneg d)).symm

theorem monomialSummand_zero_outside (d : ℕ) (ρ : ℝ) (lam : ℕ → ℝ)
    (U : ℝ) {n : ℕ} (hn : n ∉ Set.range (fun m : ℕ => d * m)) :
    exponentialSummand (monomialCoefficient d ρ lam) U n = 0 := by
  have hnd : ¬d ∣ n := by
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩
  simp [exponentialSummand, monomialCoefficient, hnd]

theorem monomialCoefficient_series_eq_scaled (d : ℕ) (hd : 0 < d) (ρ : ℝ)
    (lam : ℕ → ℝ) (U : ℝ) :
    curveExponentialSeries (monomialCoefficient d ρ lam) U =
      (ρ / Real.sqrt d) * curveExponentialSeries lam (U / d) := by
  have hinj : Function.Injective (fun m : ℕ => d * m) := by
    intro m n h
    exact Nat.eq_of_mul_eq_mul_left hd h
  have hsupp : Function.support (exponentialSummand (monomialCoefficient d ρ lam) U) ⊆
      Set.range (fun m : ℕ => d * m) := by
    intro n hn
    by_contra hnot
    exact hn (monomialSummand_zero_outside d ρ lam U hnot)
  rw [curveExponentialSeries_eq_tsum_nat, curveExponentialSeries_eq_tsum_nat]
  calc
    _ = ∑' m : ℕ, exponentialSummand (monomialCoefficient d ρ lam) U (d * m) :=
      (hinj.tsum_eq hsupp).symm
    _ = ∑' m : ℕ, (ρ / Real.sqrt d) * exponentialSummand lam (U / d) m :=
      tsum_congr (fun m => monomialSummand_at_mul d hd ρ lam U m)
    _ = _ := tsum_mul_left

/-- Polynomial growth of the normalized summands gives genuine absolute
convergence, using the theorem already proved in `PartialSummation`. -/
theorem exponentialSummand_summable {T : ℝ} (hT : 0 < T)
    (lam : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (hlam : ∀ n, |lam (n + 1) / Real.sqrt ((n : ℝ) + 1)| ≤ C * ((n : ℝ) + 1) ^ k) :
    Summable (exponentialSummand lam T) := by
  have hs := EllipticFirstMoment.summable_exponential_coefficients_of_polynomial_bound
    hT (fun n => lam (n + 1) / Real.sqrt ((n : ℝ) + 1)) C k hlam
  have hnorm : Summable (fun n : ℕ => ‖exponentialSummand lam T (n + 1)‖) := by
    simpa only [exponentialSummand, Nat.cast_add, Nat.cast_one, norm_mul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hs
  exact (summable_nat_add_iff 1).mp hnorm.of_norm

theorem monomialSummand_summable (d : ℕ) (hd : 0 < d) (ρ : ℝ)
    (lam : ℕ → ℝ) {U : ℝ} (hU : 0 < U) (C : ℝ) (k : ℕ)
    (hlam : ∀ n, |lam (n + 1) / Real.sqrt ((n : ℝ) + 1)| ≤ C * ((n : ℝ) + 1) ^ k) :
    Summable (exponentialSummand (monomialCoefficient d ρ lam) U) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hinj : Function.Injective (fun m : ℕ => d * m) := by
    intro m n h
    exact Nat.eq_of_mul_eq_mul_left hd h
  apply (hinj.summable_iff (fun n hn => monomialSummand_zero_outside d ρ lam U hn)).mp
  have hs := (exponentialSummand_summable (div_pos hU hdR) lam C k hlam).mul_left
    (ρ / Real.sqrt d)
  exact hs.congr (fun m => (monomialSummand_at_mul d hd ρ lam U m).symm)

/-- The finite Dirichlet convolution with the concrete Euler-deletion
coefficients. This is a coefficient function on the actual output index n. -/
noncomputable def deletedDirichletCoeff (p : ι → ℕ) (a : ι → ℝ)
    (g : ι → Bool) (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ (∏ i, (p i) ^ 2).divisors, monomialCoefficient d (deletionCoeff p a g d) lam n

theorem deletedSummand_eq_sum (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool)
    (lam : ℕ → ℝ) (U : ℝ) (n : ℕ) :
    exponentialSummand (deletedDirichletCoeff p a g lam) U n =
      ∑ d ∈ (∏ i, (p i) ^ 2).divisors,
        exponentialSummand (monomialCoefficient d (deletionCoeff p a g d) lam) U n := by
  simp [exponentialSummand, deletedDirichletCoeff, Finset.sum_div, Finset.sum_mul]

/-- The finite convolution and infinite exponential series are genuinely
interchanged here, with summability proved from the explicit growth bound. -/
theorem deletedDirichletCoeff_series_eq_scaled (p : ι → ℕ) (a : ι → ℝ)
    (g : ι → Bool) (lam : ℕ → ℝ) {U : ℝ} (hU : 0 < U)
    (C : ℝ) (k : ℕ)
    (hlam : ∀ n, |lam (n + 1) / Real.sqrt ((n : ℝ) + 1)| ≤ C * ((n : ℝ) + 1) ^ k) :
    curveExponentialSeries (deletedDirichletCoeff p a g lam) U =
      ∑ d ∈ (∏ i, (p i) ^ 2).divisors,
        (deletionCoeff p a g d / Real.sqrt d) * curveExponentialSeries lam (U / d) := by
  rw [curveExponentialSeries_eq_tsum_nat]
  simp_rw [deletedSummand_eq_sum]
  rw [Summable.tsum_finsetSum (fun d hd =>
    monomialSummand_summable d (Nat.pos_of_mem_divisors hd)
      (deletionCoeff p a g d) lam hU C k hlam)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← curveExponentialSeries_eq_tsum_nat]
  exact monomialCoefficient_series_eq_scaled d (Nat.pos_of_mem_divisors hd)
    (deletionCoeff p a g d) lam U

/-- The classical base AFE now yields the deleted equation for the
explicit finite Dirichlet convolution, not for an arbitrary auxiliary S. -/
theorem deleted_AFE_convolution (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool)
    (lam : ℕ → ℝ) (hp : ∀ i, 0 < p i) {N ε L U : ℝ}
    (hU : 0 < U) (hbase : BaseAFE N ε L (curveExponentialSeries lam))
    (C : ℝ) (k : ℕ)
    (hlam : ∀ n, |lam (n + 1) / Real.sqrt ((n : ℝ) + 1)| ≤ C * ((n : ℝ) + 1) ^ k) :
    deletionCenter p a g * L =
      curveExponentialSeries (deletedDirichletCoeff p a g lam) U +
        ε * (∑ d ∈ (∏ i, (p i) ^ 2).divisors,
          (deletionCoeff p a g d / Real.sqrt d) * curveExponentialSeries lam (N * d / U)) := by
  rw [deletedDirichletCoeff_series_eq_scaled p a g lam hU C k hlam]
  exact deleted_AFE_divisors p a g hp hU hbase

#print axioms deletionCoefficientSeries_eq_scaled
#print axioms deleted_AFE_series
#print axioms curveExponentialSeries_eq_tsum_nat
#print axioms monomialSummand_at_mul
#print axioms monomialSummand_zero_outside
#print axioms monomialCoefficient_series_eq_scaled
#print axioms exponentialSummand_summable
#print axioms monomialSummand_summable
#print axioms deletedSummand_eq_sum
#print axioms deletedDirichletCoeff_series_eq_scaled
#print axioms deleted_AFE_convolution

end EllipticFirstMoment.EulerDeletion
