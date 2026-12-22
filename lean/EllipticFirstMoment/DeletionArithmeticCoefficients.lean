import EllipticFirstMoment.DeletedAFE
import EllipticFirstMoment.DeletedConvolution
import EllipticFirstMoment.DeletionPowerSeries
import Mathlib.Tactic

/-!
# Coefficients of the finite arithmetic Euler-deletion product

This identifies the standard `ArithmeticFunction` Dirichlet-convolution
product with the explicit finite exponent-vector aggregation used by
`DeletedAFE`. It supplies an equality of coefficient functions.
-/

namespace EllipticFirstMoment.EulerDeletion

open Finset

noncomputable def arithmeticMonomial (d : ℕ) (c : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = d then if d = 0 then 0 else c else 0, by
    by_cases hd : d = 0 <;> simp [hd, eq_comm]⟩

theorem arithmeticMonomial_apply {d : ℕ} (hd : 0 < d) (c : ℝ) (n : ℕ) :
    arithmeticMonomial d c n = if n = d then c else 0 := by
  simp [arithmeticMonomial, hd.ne']

theorem arithmeticMonomial_one : arithmeticMonomial 1 1 = 1 := by
  ext n
  simp [arithmeticMonomial_apply (by decide : 0 < 1), ArithmeticFunction.one_apply]

theorem arithmeticMonomial_mul {d e : ℕ} (hd : 0 < d) (he : 0 < e) (c b : ℝ) :
    arithmeticMonomial d c * arithmeticMonomial e b = arithmeticMonomial (d * e) (c * b) := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  simp only [arithmeticMonomial_apply hd, arithmeticMonomial_apply he,
    arithmeticMonomial_apply (Nat.mul_pos hd he)]
  by_cases hn : n = d * e
  · subst n
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single (d, e)]
    · simp
    · intro z _ hz
      by_cases hz1 : z.1 = d
      · have hz2 : z.2 ≠ e := by
          intro h
          exact hz (Prod.ext hz1 h)
        simp [hz1, hz2]
      · simp [hz1]
    · intro h
      exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hd he).ne'⟩)).elim
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro z hz
    by_cases hz1 : z.1 = d
    · have hz2 : z.2 ≠ e := by
        intro h
        exact hn ((Nat.mem_divisorsAntidiagonal.mp hz).1.symm.trans (by rw [hz1, h]))
      simp [hz1, hz2]
    · simp [hz1]

theorem arithmeticMonomial_prod {ι : Type*} (s : Finset ι) (d : ι → ℕ) (c : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) :
    (∏ i ∈ s, arithmeticMonomial (d i) (c i)) =
      arithmeticMonomial (∏ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, arithmeticMonomial_one]
  | @insert i s his ih =>
      rw [Finset.prod_insert his, Finset.prod_insert his, Finset.prod_insert his,
        ih (fun j hj => hd j (Finset.mem_insert_of_mem hj)),
        arithmeticMonomial_mul (hd i (Finset.mem_insert_self i s))
          (Finset.prod_pos (fun j hj => hd j (Finset.mem_insert_of_mem hj)))]

theorem ofPowerSeries_monomial {p : ℕ} (hp : 1 < p) (c : ℝ) (j : ℕ) :
    ArithmeticFunction.ofPowerSeries p (PowerSeries.C c * PowerSeries.X ^ j) =
      arithmeticMonomial (p ^ j) c := by
  ext n
  rw [arithmeticMonomial_apply (pow_pos (by omega : 0 < p) j)]
  by_cases hn : ∃ k, p ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [ArithmeticFunction.ofPowerSeries_apply_pow hp, PowerSeries.coeff_C_mul_X_pow]
    simp only [Nat.pow_right_inj hp]
  · rw [ArithmeticFunction.ofPowerSeries_apply hp, Function.extend_apply' _ _ _ hn]
    simp only [Pi.zero_apply]
    exact (ite_eq_right (fun h => hn ⟨j, h.symm⟩)).symm

theorem reciprocalEulerSeries_eq_sum (a : ℝ) (g : Bool) :
    reciprocalEulerSeries a (if g then 1 else 0) =
      ∑ j : Fin 3, PowerSeries.C (localCoeff a g j) * PowerSeries.X ^ j.val := by
  simp [Fin.sum_univ_three, localCoeff, reciprocalEulerSeries]
  ring

theorem localDeletionArithmetic_eq_sum {p : ℕ} (hp : 1 < p) (a : ℝ) (g : Bool) :
    localDeletionArithmetic p a (if g then 1 else 0) =
      ∑ j : Fin 3, arithmeticMonomial (p ^ j.val) (localCoeff a g j) := by
  rw [localDeletionArithmetic, reciprocalEulerSeries_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact ofPowerSeries_monomial hp _ _

/-- The standard arithmetic-function product has exactly the coefficients
constructed by the finite exponent-vector aggregation. -/
theorem finiteDeletionArithmetic_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 1 < p i) (a : ι → ℝ) (g : ι → Bool) (n : ℕ) :
    (∏ i, localDeletionArithmetic (p i) (a i) (if g i then 1 else 0)) n =
      deletionCoeff p a g n := by
  simp_rw [localDeletionArithmetic_eq_sum (hp _)]
  rw [Fintype.prod_sum]
  have hprod (ν : ι → Fin 3) :
      (∏ i, arithmeticMonomial (p i ^ (ν i).val) (localCoeff (a i) (g i) (ν i))) =
        arithmeticMonomial (choiceIndex p ν) (choiceCoeff a g ν) :=
    arithmeticMonomial_prod Finset.univ _ _
      (fun i _ => pow_pos (lt_trans Nat.zero_lt_one (hp i)) _)
  simp_rw [hprod]
  simp only [sum_apply]
  simp_rw [arithmeticMonomial_apply
    (choiceIndex_pos p (fun i => lt_trans Nat.zero_lt_one (hp i)) _)]
  simp only [deletionCoeff, aggregate, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ν _
  simp only [eq_comm]

/-- The arithmetic-function product acts on every coefficient exactly as
the explicit finite Dirichlet convolution used in `DeletedConvolution`. -/
theorem finiteDeletionArithmetic_mul_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 1 < p i) (a : ι → ℝ) (g : ι → Bool)
    (f : ArithmeticFunction ℝ) (n : ℕ) :
    ((∏ i, localDeletionArithmetic (p i) (a i) (if g i then 1 else 0)) * f) n =
      deletedDirichletCoeff p a g f n := by
  by_cases hn : n = 0
  · subst n
    simp [deletedDirichletCoeff, monomialCoefficient]
  have hp0 : ∀ i, 0 < p i := fun i => lt_trans Nat.zero_lt_one (hp i)
  let S := (∏ i, (p i) ^ 2).divisors
  have hzero {d : ℕ} (hd : d ∉ S) : deletionCoeff p a g d = 0 := by
    apply aggregate_eq_zero_of_not_mem
    intro hmem
    exact hd (deletionIndices_subset_divisors p hp0 hmem)
  have hrestrict :
      (∑ d ∈ n.divisors, deletionCoeff p a g d * f (n / d)) =
        ∑ d ∈ S.filter (fun d => d ∣ n), deletionCoeff p a g d * f (n / d) := by
    symm
    apply Finset.sum_subset
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hn⟩
    · intro d hd hnot
      have hnotS : d ∉ S := by
        intro hS
        exact hnot (Finset.mem_filter.mpr ⟨hS, (Nat.mem_divisors.mp hd).1⟩)
      rw [hzero hnotS, zero_mul]
  rw [ArithmeticFunction.mul_apply]
  simp_rw [finiteDeletionArithmetic_coeff p hp a g]
  rw [Nat.sum_divisorsAntidiagonal (fun d e => deletionCoeff p a g d * f e),
    hrestrict, Finset.sum_filter]
  rfl

#print axioms arithmeticMonomial_apply
#print axioms arithmeticMonomial_one
#print axioms arithmeticMonomial_mul
#print axioms arithmeticMonomial_prod
#print axioms ofPowerSeries_monomial
#print axioms reciprocalEulerSeries_eq_sum
#print axioms localDeletionArithmetic_eq_sum
#print axioms finiteDeletionArithmetic_coeff
#print axioms finiteDeletionArithmetic_mul_coeff

end EllipticFirstMoment.EulerDeletion
