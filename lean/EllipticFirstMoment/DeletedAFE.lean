import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Euler deletion and the asymmetric functional equation

The reciprocal local factor in the paper's normalization is
`1 - a * z + g * z^2`, where `a = λ_E(p)` and `g` is the good-reduction
indicator. Its coefficients, their finite product, and their model-independent
majorants are constructed below. The base AFE is the explicit classical input
from Young (2006), Section 1.2, equation (1), with `G = 1`.

This module does not identify its local data with an actual elliptic curve:
that application needs the classical local Euler-factor theorem and Hasse.
It does prove the finite coefficient algebra and the deleted AFE, rather than
assuming them as fields of an interface.
-/

namespace EllipticFirstMoment.EulerDeletion

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficients of the actual-shaped reciprocal local Euler polynomial. -/
noncomputable def localCoeff (a : ℝ) (g : Bool) (j : Fin 3) : ℝ :=
  if j = 0 then 1 else if j = 1 then -a else if g then 1 else 0

/-- A coefficient majorant independent of both the curve and its reduction. -/
def localMajorant (j : Fin 3) : ℝ := if j = 1 then 2 else 1

/-- A monomial index in the expanded finite Euler product. -/
def choiceIndex (p : ι → ℕ) (ν : ι → Fin 3) : ℕ := ∏ i, p i ^ (ν i).val

noncomputable def choiceCoeff (a : ι → ℝ) (g : ι → Bool) (ν : ι → Fin 3) : ℝ :=
  ∏ i, localCoeff (a i) (g i) (ν i)

def choiceMajorant (ν : ι → Fin 3) : ℝ := ∏ i, localMajorant (ν i)

/-- The finite support allowed by the product, including any zero coefficients. -/
def deletionIndices (p : ι → ℕ) : Finset ℕ := univ.image (choiceIndex p)

/-- Group equal integer indices after multiplying the local polynomials. -/
noncomputable def aggregate (p : ι → ℕ) (c : (ι → Fin 3) → ℝ) (d : ℕ) : ℝ :=
  ∑ ν ∈ univ.filter (fun ν => choiceIndex p ν = d), c ν

noncomputable def deletionCoeff (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool)
    (d : ℕ) : ℝ := aggregate p (choiceCoeff a g) d

/-- This quantity depends only on the deleted primes and the output index. -/
noncomputable def deletionMajorant (p : ι → ℕ) (d : ℕ) : ℝ :=
  aggregate p choiceMajorant d

noncomputable def localCenter (p : ℕ) (a : ℝ) (g : Bool) : ℝ :=
  1 - a / Real.sqrt p + (if g then 1 else 0) / (p : ℝ)

noncomputable def deletionCenter (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool) : ℝ :=
  ∏ i, localCenter (p i) (a i) (g i)

theorem localCoeff_abs_le (a : ℝ) (g : Bool) (j : Fin 3) (ha : |a| ≤ 2) :
    |localCoeff a g j| ≤ localMajorant j := by
  fin_cases j <;> cases g <;> simp [localCoeff, localMajorant, ha]

theorem localMajorant_nonneg (j : Fin 3) : 0 ≤ localMajorant j := by
  fin_cases j <;> norm_num [localMajorant]

omit [DecidableEq ι] in
theorem choiceCoeff_abs_le (a : ι → ℝ) (g : ι → Bool)
    (ha : ∀ i, |a i| ≤ 2) (ν : ι → Fin 3) :
    |choiceCoeff a g ν| ≤ choiceMajorant ν := by
  unfold choiceCoeff choiceMajorant
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
    (fun i _ => localCoeff_abs_le (a i) (g i) (ν i) (ha i))

omit [DecidableEq ι] in
theorem choiceIndex_pos (p : ι → ℕ) (hp : ∀ i, 0 < p i) (ν : ι → Fin 3) :
    0 < choiceIndex p ν := by
  exact Finset.prod_pos (fun i _ => pow_pos (hp i) _)

theorem deletionIndices_pos (p : ι → ℕ) (hp : ∀ i, 0 < p i)
    {d : ℕ} (hd : d ∈ deletionIndices p) : 0 < d := by
  obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp hd
  exact choiceIndex_pos p hp ν

omit [DecidableEq ι] in
/-- Every expanded index divides the square of the product of the primes. -/
theorem choiceIndex_dvd_square_product (p : ι → ℕ) (ν : ι → Fin 3) :
    choiceIndex p ν ∣ ∏ i, (p i) ^ 2 := by
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  exact pow_dvd_pow (p i) (by omega)

/-- Exact finite regrouping; no arithmetic or injectivity of the prime labels
is required for this identity. -/
theorem aggregate_sum_mul (p : ι → ℕ) (c : (ι → Fin 3) → ℝ) (F : ℕ → ℝ) :
    (∑ d ∈ deletionIndices p, aggregate p c d * F d) =
      ∑ ν, c ν * F (choiceIndex p ν) := by
  unfold aggregate
  simp_rw [Finset.sum_mul]
  calc
    (∑ d ∈ deletionIndices p,
        ∑ ν ∈ univ.filter (fun ν => choiceIndex p ν = d), c ν * F d) =
        ∑ d ∈ deletionIndices p,
          ∑ ν ∈ univ.filter (fun ν => choiceIndex p ν = d), c ν * F (choiceIndex p ν) := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro ν hν
      rw [(Finset.mem_filter.mp hν).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun ν _ => Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, rfl⟩) _

/-- The constructed coefficients evaluate to the specified finite Euler
product for every multiplicative weight, not only at the central point. -/
theorem deletionCoeff_eval (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool)
    (ω : ℕ →* ℝ) :
    (∑ d ∈ deletionIndices p, deletionCoeff p a g d * ω d) =
      ∏ i, (1 - a i * ω (p i) + (if g i then 1 else 0) * ω (p i) ^ 2) := by
  calc
    _ = ∑ ν, choiceCoeff a g ν * ω (choiceIndex p ν) :=
      aggregate_sum_mul p (choiceCoeff a g) ω
    _ = ∑ ν : ι → Fin 3, ∏ i, localCoeff (a i) (g i) (ν i) *
        ω (p i) ^ (ν i).val := by
      apply Finset.sum_congr rfl
      intro ν hν
      simp [choiceCoeff, choiceIndex, map_prod, map_pow, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ j : Fin 3, localCoeff (a i) (g i) j * ω (p i) ^ j.val :=
      (Fintype.prod_sum (fun (i : ι) (j : Fin 3) =>
        localCoeff (a i) (g i) j * ω (p i) ^ j.val)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [Fin.sum_univ_three, localCoeff]
      ring

theorem aggregate_eq_zero_of_not_mem (p : ι → ℕ) (c : (ι → Fin 3) → ℝ)
    {d : ℕ} (hd : d ∉ deletionIndices p) : aggregate p c d = 0 := by
  unfold aggregate
  apply Finset.sum_eq_zero
  intro ν hν
  exfalso
  apply hd
  exact Finset.mem_image.mpr ⟨ν, Finset.mem_univ _, (Finset.mem_filter.mp hν).2⟩

theorem deletionIndices_subset_divisors (p : ι → ℕ) (hp : ∀ i, 0 < p i) :
    deletionIndices p ⊆ (∏ i, (p i) ^ 2).divisors := by
  intro d hd
  obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp hd
  apply Nat.mem_divisors.mpr
  exact ⟨choiceIndex_dvd_square_product p ν,
    ne_of_gt (Finset.prod_pos (fun i _ => pow_pos (hp i) 2))⟩

/-- Passing from the actual finite support to all `d | (∏ p)^2` adds only
zero coefficients. This does not assume unique factorization of the labels. -/
theorem aggregate_sum_divisors (p : ι → ℕ) (hp : ∀ i, 0 < p i)
    (c : (ι → Fin 3) → ℝ) (F : ℕ → ℝ) :
    (∑ d ∈ (∏ i, (p i) ^ 2).divisors, aggregate p c d * F d) =
      ∑ d ∈ deletionIndices p, aggregate p c d * F d := by
  symm
  apply Finset.sum_subset (deletionIndices_subset_divisors p hp)
  intro d hd hnot
  rw [aggregate_eq_zero_of_not_mem p c hnot, zero_mul]

theorem deletionCoeff_normalized_sum_divisors (p : ι → ℕ) (hp : ∀ i, 0 < p i)
    (a : ι → ℝ) (g : ι → Bool) (F : ℕ → ℝ) :
    (∑ d ∈ (∏ i, (p i) ^ 2).divisors,
        (deletionCoeff p a g d / Real.sqrt d) * F d) =
      ∑ d ∈ deletionIndices p, (deletionCoeff p a g d / Real.sqrt d) * F d := by
  simpa only [deletionCoeff, div_eq_mul_inv, mul_assoc] using
    aggregate_sum_divisors p hp (choiceCoeff a g) (fun d => (Real.sqrt d)⁻¹ * F d)

theorem deletionCoeff_abs_le (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool)
    (ha : ∀ i, |a i| ≤ 2) (d : ℕ) :
    |deletionCoeff p a g d| ≤ deletionMajorant p d := by
  unfold deletionCoeff deletionMajorant aggregate
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun ν _ => choiceCoeff_abs_le a g ha ν))

omit [DecidableEq ι] in
theorem normalized_choiceCoeff (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool)
    (ν : ι → Fin 3) :
    choiceCoeff a g ν / Real.sqrt (choiceIndex p ν) =
      ∏ i, localCoeff (a i) (g i) (ν i) /
        Real.sqrt ((p i : ℝ) ^ (ν i).val) := by
  unfold choiceCoeff choiceIndex
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Real.sqrt_prod _ (fun i _ => by positivity), Finset.prod_div_distrib]

omit [DecidableEq ι] in
theorem normalized_choiceMajorant (p : ι → ℕ) (ν : ι → Fin 3) :
    choiceMajorant ν / Real.sqrt (choiceIndex p ν) =
      ∏ i, localMajorant (ν i) / Real.sqrt ((p i : ℝ) ^ (ν i).val) := by
  unfold choiceMajorant choiceIndex
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Real.sqrt_prod _ (fun i _ => by positivity), Finset.prod_div_distrib]

theorem localCenter_eq_sum (p : ℕ) (a : ℝ) (g : Bool) :
    localCenter p a g =
      ∑ j : Fin 3, localCoeff a g j / Real.sqrt ((p : ℝ) ^ j.val) := by
  simp [Fin.sum_univ_three, localCoeff, localCenter, Real.sqrt_sq (Nat.cast_nonneg p)]
  ring

theorem localMajorant_sum (p : ℕ) :
    (∑ j : Fin 3, localMajorant j / Real.sqrt ((p : ℝ) ^ j.val)) =
      1 + 2 / Real.sqrt p + 1 / (p : ℝ) := by
  simp [Fin.sum_univ_three, localMajorant, Real.sqrt_sq (Nat.cast_nonneg p)]

theorem deletionCenter_eq_choice_sum (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool) :
    deletionCenter p a g = ∑ ν, choiceCoeff a g ν / Real.sqrt (choiceIndex p ν) := by
  unfold deletionCenter
  simp_rw [localCenter_eq_sum]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro ν hν
  exact (normalized_choiceCoeff p a g ν).symm

/-- The coefficient expansion of the concrete Euler deletion product at 1/2. -/
theorem deletionCenter_eq_coeff_sum (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool) :
    deletionCenter p a g =
      ∑ d ∈ deletionIndices p, deletionCoeff p a g d / Real.sqrt d := by
  rw [deletionCenter_eq_choice_sum]
  simpa only [deletionCoeff, div_eq_mul_inv] using
    (aggregate_sum_mul p (choiceCoeff a g) (fun d => (Real.sqrt d)⁻¹)).symm

/-- Summing the individual model-independent majorants gives exactly the
product used in `eq:rho-bound`, before the subsequent number-theoretic
`v^η` estimate. -/
theorem deletionMajorant_sum (p : ι → ℕ) :
    (∑ d ∈ deletionIndices p, deletionMajorant p d / Real.sqrt d) =
      ∏ i, (1 + 2 / Real.sqrt (p i) + 1 / (p i : ℝ)) := by
  calc
    _ = ∑ ν, choiceMajorant ν / Real.sqrt (choiceIndex p ν) := by
      simpa only [deletionMajorant, div_eq_mul_inv] using
        aggregate_sum_mul p choiceMajorant (fun d => (Real.sqrt d)⁻¹)
    _ = ∑ ν : ι → Fin 3, ∏ i,
        localMajorant (ν i) / Real.sqrt ((p i : ℝ) ^ (ν i).val) := by
      apply Finset.sum_congr rfl
      intro ν hν
      exact normalized_choiceMajorant p ν
    _ = ∏ i, ∑ j : Fin 3, localMajorant j / Real.sqrt ((p i : ℝ) ^ j.val) :=
      (Fintype.prod_sum (fun (i : ι) (j : Fin 3) =>
        localMajorant j / Real.sqrt ((p i : ℝ) ^ j.val))).symm
    _ = _ := by simp_rw [localMajorant_sum]

theorem deletionCoeff_weighted_abs_sum_le (p : ι → ℕ) (a : ι → ℝ)
    (g : ι → Bool) (ha : ∀ i, |a i| ≤ 2) :
    (∑ d ∈ deletionIndices p, |deletionCoeff p a g d| / Real.sqrt d) ≤
      ∏ i, (1 + 2 / Real.sqrt (p i) + 1 / (p i : ℝ)) := by
  rw [← deletionMajorant_sum p]
  apply Finset.sum_le_sum
  intro d hd
  exact div_le_div_of_nonneg_right (deletionCoeff_abs_le p a g ha d) (Real.sqrt_nonneg _)

theorem deletionMajorant_sum_divisors (p : ι → ℕ) (hp : ∀ i, 0 < p i) :
    (∑ d ∈ (∏ i, (p i) ^ 2).divisors, deletionMajorant p d / Real.sqrt d) =
      ∏ i, (1 + 2 / Real.sqrt (p i) + 1 / (p i : ℝ)) := by
  calc
    _ = ∑ d ∈ deletionIndices p, deletionMajorant p d / Real.sqrt d := by
      simpa only [deletionMajorant, div_eq_mul_inv] using
        aggregate_sum_divisors p hp choiceMajorant (fun d => (Real.sqrt d)⁻¹)
    _ = _ := deletionMajorant_sum p

/-- The full divisor-index form of the finite product bound in `eq:rho-bound`. -/
theorem deletionCoeff_weighted_abs_sum_divisors_le (p : ι → ℕ) (a : ι → ℝ)
    (g : ι → Bool) (hp : ∀ i, 0 < p i) (ha : ∀ i, |a i| ≤ 2) :
    (∑ d ∈ (∏ i, (p i) ^ 2).divisors, |deletionCoeff p a g d| / Real.sqrt d) ≤
      ∏ i, (1 + 2 / Real.sqrt (p i) + 1 / (p i : ℝ)) := by
  rw [← deletionMajorant_sum_divisors p hp]
  apply Finset.sum_le_sum
  intro d hd
  exact div_le_div_of_nonneg_right (deletionCoeff_abs_le p a g ha d) (Real.sqrt_nonneg _)

/-- Deleted primes in the paper satisfy `p > 3`, hence `p ≥ 5`.
In this range Hasse's uniform bound already proves strict positivity,
including both good and bad local factors. -/
theorem localCenter_pos_of_four_lt (p : ℕ) (a : ℝ) (g : Bool)
    (hp : 4 < p) (ha : |a| ≤ 2) : 0 < localCenter p a g := by
  have hs : (2 : ℝ) < Real.sqrt p := by
    apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr
    norm_num
    exact hp
  have hspos : 0 < Real.sqrt p := by linarith
  have hlt : a / Real.sqrt p < 1 :=
    (div_lt_one hspos).mpr ((le_abs_self a).trans ha |>.trans_lt hs)
  have hg : (0 : ℝ) ≤ (if g then 1 else 0) / (p : ℝ) := by positivity
  unfold localCenter
  linarith

omit [DecidableEq ι] in
theorem deletionCenter_pos (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool)
    (hp : ∀ i, 4 < p i) (ha : ∀ i, |a i| ≤ 2) : 0 < deletionCenter p a g := by
  exact Finset.prod_pos (fun i _ => localCenter_pos_of_four_lt (p i) (a i) (g i) (hp i) (ha i))

/-- Classical input: Young (2006), §1.2, equation (1), `G=1`.
Here `L` is the actual central value and `S` the actual exponential sum. -/
def BaseAFE (N ε L : ℝ) (S : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → L = S T + ε * S (N / T)

/-- The paper's deleted AFE is deduced from the base AFE at every `U/d`.
The dual length is exactly `N*d/U`. No deleted equation is assumed. -/
theorem deleted_AFE (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool)
    (hp : ∀ i, 0 < p i) {N ε L U : ℝ} {S : ℝ → ℝ}
    (hU : 0 < U) (hbase : BaseAFE N ε L S) :
    deletionCenter p a g * L =
      (∑ d ∈ deletionIndices p,
        (deletionCoeff p a g d / Real.sqrt d) * S (U / d)) +
      ε * (∑ d ∈ deletionIndices p,
        (deletionCoeff p a g d / Real.sqrt d) * S (N * d / U)) := by
  rw [deletionCenter_eq_coeff_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast deletionIndices_pos p hp hd
  have h := hbase (U / d) (div_pos hU hdR)
  rw [div_div_eq_mul_div] at h
  rw [h]
  ring

/-- Exactly the full divisor-index version of `eq:deleted-AFE`. In the
paper's application the labels are the distinct prime divisors of `v`, so
`∏ p^2 = rad(v)^2`. -/
theorem deleted_AFE_divisors (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool)
    (hp : ∀ i, 0 < p i) {N ε L U : ℝ} {S : ℝ → ℝ}
    (hU : 0 < U) (hbase : BaseAFE N ε L S) :
    deletionCenter p a g * L =
      (∑ d ∈ (∏ i, (p i) ^ 2).divisors,
        (deletionCoeff p a g d / Real.sqrt d) * S (U / d)) +
      ε * (∑ d ∈ (∏ i, (p i) ^ 2).divisors,
        (deletionCoeff p a g d / Real.sqrt d) * S (N * d / U)) := by
  rw [deletionCoeff_normalized_sum_divisors p hp a g (fun d => S (U / d)),
    deletionCoeff_normalized_sum_divisors p hp a g (fun d => S (N * d / U))]
  exact deleted_AFE p a g hp hU hbase

/-- A single Euler-deletion monomial changes the actual coefficient index
from `m` to `d*m` and the smoothing length from `U` to `U/d`.
This checks both square-root normalization and the exponential phase. -/
theorem singleDeletionTerm_normalization (ρ c d m U : ℝ) (hd : 0 ≤ d) :
    (ρ / Real.sqrt d) *
        ((c / Real.sqrt m) * Real.exp (-(2 * Real.pi * m / (U / d)))) =
      (ρ * c / Real.sqrt (d * m)) * Real.exp (-(2 * Real.pi * (d * m) / U)) := by
  have hphase : -(2 * Real.pi * m / (U / d)) =
      -(2 * Real.pi * (d * m) / U) := by
    rw [div_div_eq_mul_div]
    ring
  rw [hphase, Real.sqrt_mul hd]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The elementary scaling step in `eq:dual-length`, with its signs and
denominators explicit. The conductor-height relation is a separate input. -/
theorem deleted_dual_length_bound {N X U v d : ℝ}
    (hX : 0 ≤ X) (hU : 0 < U) (hv : 0 < v) (hd : 0 ≤ d)
    (hN : N ≤ X / v ^ 12) (hdv : d ≤ v ^ 2) :
    N * d / U ≤ X / (U * v ^ 10) := by
  calc
    N * d / U ≤ ((X / v ^ 12) * v ^ 2) / U :=
      div_le_div_of_nonneg_right
        (mul_le_mul hN hdv hd (by positivity)) hU.le
    _ = _ := by
      field_simp

#print axioms localCoeff_abs_le
#print axioms localMajorant_nonneg
#print axioms choiceCoeff_abs_le
#print axioms choiceIndex_pos
#print axioms deletionIndices_pos
#print axioms choiceIndex_dvd_square_product
#print axioms aggregate_sum_mul
#print axioms deletionCoeff_eval
#print axioms aggregate_eq_zero_of_not_mem
#print axioms deletionIndices_subset_divisors
#print axioms aggregate_sum_divisors
#print axioms deletionCoeff_normalized_sum_divisors
#print axioms deletionCoeff_abs_le
#print axioms normalized_choiceCoeff
#print axioms normalized_choiceMajorant
#print axioms localCenter_eq_sum
#print axioms localMajorant_sum
#print axioms deletionCenter_eq_choice_sum
#print axioms deletionCenter_eq_coeff_sum
#print axioms deletionMajorant_sum
#print axioms deletionCoeff_weighted_abs_sum_le
#print axioms deletionMajorant_sum_divisors
#print axioms deletionCoeff_weighted_abs_sum_divisors_le
#print axioms localCenter_pos_of_four_lt
#print axioms deletionCenter_pos
#print axioms deleted_AFE
#print axioms deleted_AFE_divisors
#print axioms singleDeletionTerm_normalization
#print axioms deleted_dual_length_bound

end EllipticFirstMoment.EulerDeletion
