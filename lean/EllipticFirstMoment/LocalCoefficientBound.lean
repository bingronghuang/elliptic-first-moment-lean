import EllipticFirstMoment.DeletionLocal
import Mathlib.Analysis.Complex.Norm

/-!
# Bounds for the normalized local Euler recurrence

For real `trace` with `|trace| ≤ 2`, the two roots of the good-reduction
Euler polynomial can be chosen on the complex unit circle. Its inverse
coefficients are the finite convolution of the powers of these roots,
so the coefficient at exponent `n` has absolute value at most `n + 1`.
When `good = 0`, the same recurrence is simply `trace ^ n`.

These results concern the existing explicit `localCoeff` recurrence.
Attaching its real trace to an elliptic curve and proving the Hasse bound
for that trace are separate arithmetic statements.
-/

namespace EllipticFirstMoment

open scoped BigOperators ComplexConjugate

section RootConvolution

variable {R : Type*} [CommRing R]

/-- The coefficient of the product of two geometric power series. -/
def localRootSum (α β : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j)

@[simp] theorem localRootSum_zero (α β : R) : localRootSum α β 0 = 1 := by
  simp [localRootSum]

@[simp] theorem localRootSum_one (α β : R) : localRootSum α β 1 = α + β := by
  simp [localRootSum, Finset.sum_range_succ, add_comm]

/-- Splitting off the last term gives a first-order identity for the sum. -/
theorem localRootSum_succ (α β : R) (n : ℕ) :
    localRootSum α β (n + 1) = α ^ (n + 1) + β * localRootSum α β n := by
  simp only [localRootSum]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
  ring

/-- The root convolution satisfies the same quadratic Euler recurrence. -/
theorem localRootSum_add_two (α β : R) (n : ℕ) :
    localRootSum α β (n + 2) =
      (α + β) * localRootSum α β (n + 1) - α * β * localRootSum α β n := by
  calc
    localRootSum α β (n + 2) =
        α ^ (n + 2) + β * localRootSum α β (n + 1) :=
      localRootSum_succ α β (n + 1)
    _ = (α + β) * localRootSum α β (n + 1) - α * β * localRootSum α β n := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
      simp only [localRootSum_succ α β n]
      ring

/-- Identification with the existing local recurrence uses only ring algebra. -/
theorem localCoeff_eq_rootSum (α β : R) (n : ℕ) :
    localCoeff (α + β) (α * β) n = localRootSum α β n := by
  have h : ∀ k,
      localCoeff (α + β) (α * β) k = localRootSum α β k ∧
      localCoeff (α + β) (α * β) (k + 1) = localRootSum α β (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      constructor
      · exact ih.2
      · rw [show k + 1 + 1 = k + 2 by omega, localCoeff_add_two,
          localRootSum_add_two, ih.1, ih.2]
  exact (h n).1

/-- With no quadratic Euler term, every coefficient is a power of the trace. -/
theorem localCoeff_of_good_zero (trace : R) (n : ℕ) :
    localCoeff trace 0 n = trace ^ n := by
  have h : ∀ k,
      localCoeff trace 0 k = trace ^ k ∧
      localCoeff trace 0 (k + 1) = trace ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      constructor
      · exact ih.2
      · rw [show k + 1 + 1 = k + 2 by omega, localCoeff_add_two,
          zero_mul, sub_zero, ih.2,
          show k + 2 = (k + 1) + 1 by omega]
        simp only [pow_succ]
        ring
  exact (h n).1

end RootConvolution

section UnitRoots

/-- A unit-circle root when the real trace lies in `[-2,2]`. -/
noncomputable def localUnitRoot (trace : ℝ) : ℂ :=
  ⟨trace / 2, Real.sqrt (1 - (trace / 2) ^ 2)⟩

theorem localUnitRoot_add_conj (trace : ℝ) :
    localUnitRoot trace + conj (localUnitRoot trace) = (trace : ℂ) := by
  have h : 2 * (localUnitRoot trace).re = trace := by
    dsimp [localUnitRoot]
    ring
  rw [Complex.add_conj, h]

theorem localUnitRoot_normSq {trace : ℝ} (htrace : |trace| ≤ 2) :
    Complex.normSq (localUnitRoot trace) = 1 := by
  have hsq : trace ^ 2 ≤ (2 : ℝ) ^ 2 :=
    sq_le_sq' (abs_le.mp htrace).1 (abs_le.mp htrace).2
  have hnonneg : 0 ≤ 1 - (trace / 2) ^ 2 := by nlinarith
  rw [Complex.normSq_apply]
  change trace / 2 * (trace / 2) +
    Real.sqrt (1 - (trace / 2) ^ 2) * Real.sqrt (1 - (trace / 2) ^ 2) = 1
  nlinarith [Real.sq_sqrt hnonneg]

theorem localUnitRoot_mul_conj {trace : ℝ} (htrace : |trace| ≤ 2) :
    localUnitRoot trace * conj (localUnitRoot trace) = 1 := by
  rw [Complex.mul_conj, localUnitRoot_normSq htrace, Complex.ofReal_one]

theorem localUnitRoot_norm {trace : ℝ} (htrace : |trace| ≤ 2) :
    ‖localUnitRoot trace‖ = 1 := by
  rw [Complex.norm_def, localUnitRoot_normSq htrace, Real.sqrt_one]

/-- There are `n + 1` terms, each of norm one. -/
theorem localRootSum_norm_le {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (n : ℕ) : ‖localRootSum α β n‖ ≤ (n : ℝ) + 1 := by
  unfold localRootSum
  calc
    ‖∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j)‖ ≤
        ∑ j ∈ Finset.range (n + 1), ‖α ^ j * β ^ (n - j)‖ :=
      norm_sum_le _ _
    _ = (n : ℝ) + 1 := by
      simp [Complex.norm_mul, Complex.norm_pow, hα, hβ]

/-- The sharp elementary divisor bound for the normalized good local factor. -/
theorem localCoeff_abs_le_succ {trace : ℝ} (htrace : |trace| ≤ 2) (n : ℕ) :
    |localCoeff trace 1 n| ≤ (n : ℝ) + 1 := by
  let α := localUnitRoot trace
  have hsum : α + conj α = (trace : ℂ) := localUnitRoot_add_conj trace
  have hprod : α * conj α = 1 := localUnitRoot_mul_conj htrace
  have hnorm : ‖α‖ = 1 := localUnitRoot_norm htrace
  have hcast : ((localCoeff trace 1 n : ℝ) : ℂ) = localCoeff (trace : ℂ) 1 n := by
    simpa using map_localCoeff Complex.ofRealHom trace (1 : ℝ) n
  calc
    |localCoeff trace 1 n| = ‖((localCoeff trace 1 n : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖localCoeff (trace : ℂ) 1 n‖ := congrArg norm hcast
    _ = ‖localCoeff (α + conj α) (α * conj α) n‖ := by rw [hsum, hprod]
    _ = ‖localRootSum α (conj α) n‖ := by rw [localCoeff_eq_rootSum]
    _ ≤ (n : ℝ) + 1 :=
      localRootSum_norm_le hnorm (by rw [Complex.norm_conj, hnorm]) n

/-- The normalized bad local factor has coefficients of absolute value at most one. -/
theorem localCoeff_abs_le_one_of_good_zero {trace : ℝ}
    (htrace : |trace| ≤ 1) (n : ℕ) : |localCoeff trace 0 n| ≤ 1 := by
  rw [localCoeff_of_good_zero, abs_pow]
  exact pow_le_one₀ (abs_nonneg trace) htrace

end UnitRoots

#print axioms localRootSum
#print axioms localRootSum_zero
#print axioms localRootSum_one
#print axioms localRootSum_succ
#print axioms localRootSum_add_two
#print axioms localCoeff_eq_rootSum
#print axioms localCoeff_of_good_zero
#print axioms localUnitRoot
#print axioms localUnitRoot_add_conj
#print axioms localUnitRoot_normSq
#print axioms localUnitRoot_mul_conj
#print axioms localUnitRoot_norm
#print axioms localRootSum_norm_le
#print axioms localCoeff_abs_le_succ
#print axioms localCoeff_abs_le_one_of_good_zero

end EllipticFirstMoment
