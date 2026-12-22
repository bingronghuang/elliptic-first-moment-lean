import EllipticFirstMoment.LocalRecurrence
import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.Tactic

/-!
# Local Euler cancellation as a Dirichlet convolution

The recurrence defines an actual mathlib power series. Its explicit
degree-two reciprocal is proved to cancel it. The algebra map
`ArithmeticFunction.ofPowerSeries` then gives the same cancellation for
Dirichlet convolution on natural-number coefficients. No Euler identity
or coefficient convolution is assumed.
-/

namespace EllipticFirstMoment

open PowerSeries

noncomputable def eulerRecurrenceSeries (a g : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (localCoeff a g)

noncomputable def reciprocalEulerSeries (a g : ℝ) : PowerSeries ℝ :=
  1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C g * PowerSeries.X ^ 2

theorem eulerRecurrenceSeries_coeff (a g : ℝ) (n : ℕ) :
    (eulerRecurrenceSeries a g).coeff n = localCoeff a g n :=
  PowerSeries.coeff_mk _ _

theorem eulerRecurrenceSeries_constantCoeff (a g : ℝ) :
    (eulerRecurrenceSeries a g).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, eulerRecurrenceSeries_coeff, localCoeff_zero]

theorem reciprocalEulerSeries_constantCoeff (a g : ℝ) :
    (reciprocalEulerSeries a g).constantCoeff = 1 := by
  simp [reciprocalEulerSeries]

theorem reciprocalEulerSeries_coeff (a g : ℝ) (n : ℕ) :
    (reciprocalEulerSeries a g).coeff n =
      if n = 0 then 1 else if n = 1 then -a else if n = 2 then g else 0 := by
  simp only [reciprocalEulerSeries, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
  split_ifs <;> simp_all

theorem reciprocalEulerSeries_mul (a g : ℝ) :
    reciprocalEulerSeries a g * eulerRecurrenceSeries a g = 1 := by
  ext n
  simp only [reciprocalEulerSeries, add_mul, sub_mul, one_mul, mul_assoc,
    map_add, map_sub, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [eulerRecurrenceSeries_coeff]
  rcases n with _ | n
  · simp [PowerSeries.coeff_X_pow_mul', eulerRecurrenceSeries_coeff]
  have h2 : 2 ≤ n + 1 + 1 := by omega
  simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul,
    eulerRecurrenceSeries_coeff, h2, localCoeff]

theorem eulerRecurrenceSeries_mul_reciprocal (a g : ℝ) :
    eulerRecurrenceSeries a g * reciprocalEulerSeries a g = 1 := by
  rw [mul_comm, reciprocalEulerSeries_mul]

noncomputable def localEulerArithmetic (p : ℕ) (a g : ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.ofPowerSeries p (eulerRecurrenceSeries a g)

noncomputable def localDeletionArithmetic (p : ℕ) (a g : ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.ofPowerSeries p (reciprocalEulerSeries a g)

theorem localEulerArithmetic_prime_power {p : ℕ} (hp : 1 < p)
    (a g : ℝ) (n : ℕ) :
    localEulerArithmetic p a g (p ^ n) = localCoeff a g n := by
  rw [localEulerArithmetic, ArithmeticFunction.ofPowerSeries_apply_pow hp,
    eulerRecurrenceSeries_coeff]

theorem localDeletionArithmetic_prime_power {p : ℕ} (hp : 1 < p)
    (a g : ℝ) (n : ℕ) :
    localDeletionArithmetic p a g (p ^ n) =
      if n = 0 then 1 else if n = 1 then -a else if n = 2 then g else 0 := by
  rw [localDeletionArithmetic, ArithmeticFunction.ofPowerSeries_apply_pow hp,
    reciprocalEulerSeries_coeff]

theorem localDeletionArithmetic_zero_outside {p : ℕ} (hp : 1 < p)
    (a g : ℝ) {n : ℕ} (hn : ¬ ∃ i, p ^ i = n) :
    localDeletionArithmetic p a g n = 0 := by
  rw [localDeletionArithmetic, ArithmeticFunction.ofPowerSeries_apply hp,
    Function.extend_apply' _ _ _ hn]
  rfl

theorem localDeletionArithmetic_mul (p : ℕ) (a g : ℝ) :
    localDeletionArithmetic p a g * localEulerArithmetic p a g = 1 := by
  rw [localDeletionArithmetic, localEulerArithmetic, ← map_mul,
    reciprocalEulerSeries_mul, map_one]

theorem localEulerArithmetic_isMultiplicative {p : ℕ} (hp : p.Prime) (a g : ℝ) :
    (localEulerArithmetic p a g).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
    p hp.isPrimePow _ (eulerRecurrenceSeries_constantCoeff a g)

theorem localDeletionArithmetic_isMultiplicative {p : ℕ} (hp : p.Prime) (a g : ℝ) :
    (localDeletionArithmetic p a g).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
    p hp.isPrimePow _ (reciprocalEulerSeries_constantCoeff a g)

/-- The cancellation is evaluated using the actual finite sum over divisor
pairs of n, namely mathlib's Dirichlet-convolution multiplication. -/
theorem localDeletionArithmetic_divisor_convolution (p : ℕ) (a g : ℝ) (n : ℕ) :
    (∑ d ∈ n.divisorsAntidiagonal,
      localDeletionArithmetic p a g d.1 * localEulerArithmetic p a g d.2) =
        if n = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.mul_apply, localDeletionArithmetic_mul,
    ArithmeticFunction.one_apply]

/-- A finite family of local reciprocal factors cancels the matching
finite family of local Euler factors under Dirichlet convolution. -/
theorem finiteEulerArithmetic_deletion {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (a g : ι → ℝ) :
    (∏ i, localDeletionArithmetic (p i) (a i) (g i)) *
      (∏ i, localEulerArithmetic (p i) (a i) (g i)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  simp only [localDeletionArithmetic_mul, Finset.prod_const_one]

/-- Deleting a chosen finite subset of factors leaves exactly its
complement, as an equality of arithmetic functions with convolution. -/
theorem finiteEulerArithmetic_delete_subset {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (hst : s ⊆ t) (p : ι → ℕ) (a g : ι → ℝ) :
    (∏ i ∈ s, localDeletionArithmetic (p i) (a i) (g i)) *
      (∏ i ∈ t, localEulerArithmetic (p i) (a i) (g i)) =
        ∏ i ∈ t \ s, localEulerArithmetic (p i) (a i) (g i) := by
  have hc : (∏ i ∈ s, localDeletionArithmetic (p i) (a i) (g i)) *
      (∏ i ∈ s, localEulerArithmetic (p i) (a i) (g i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [localDeletionArithmetic_mul, Finset.prod_const_one]
  rw [← Finset.prod_sdiff hst, mul_left_comm, hc, mul_one]

/-- Finite Euler deletion commutes with the formal infinite Euler product.
The Northcott condition says that only finitely many labels p(i) lie below
any bound; it supplies coefficientwise stabilization, not an analytic
estimate or a hypothesis containing the desired coefficient identity. -/
theorem eulerArithmetic_delete_finite {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) [Northcott p] (a g : ι → ℝ) (s : Finset ι) :
    (∏ i ∈ s, localDeletionArithmetic (p i) (a i) (g i)) *
      ArithmeticFunction.eulerProduct (fun i => localEulerArithmetic (p i) (a i) (g i)) =
        ArithmeticFunction.eulerProduct (fun i =>
          ArithmeticFunction.ofPowerSeries (p i)
            (if i ∈ s then 1 else eulerRecurrenceSeries (a i) (g i))) := by
  classical
  let D := ∏ i ∈ s, localDeletionArithmetic (p i) (a i) (g i)
  let F := fun i => localEulerArithmetic (p i) (a i) (g i)
  let G := fun i => ArithmeticFunction.ofPowerSeries (p i)
    (if i ∈ s then 1 else eulerRecurrenceSeries (a i) (g i))
  have hfull (k : ℕ) : ∀ᶠ t : Finset ι in Filter.atTop,
      (∏ i ∈ t, F i) k = ArithmeticFunction.eulerProduct F k :=
    ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries p
      (fun i => eulerRecurrenceSeries (a i) (g i))
      (fun i => eulerRecurrenceSeries_constantCoeff (a i) (g i)) k
  have hremoved (k : ℕ) : ∀ᶠ t : Finset ι in Filter.atTop,
      (∏ i ∈ t, G i) k = ArithmeticFunction.eulerProduct G k := by
    apply ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
    intro i
    split_ifs <;> simp [eulerRecurrenceSeries_constantCoeff]
  have hGprod (t : Finset ι) : (∏ i ∈ t, G i) = ∏ i ∈ t \ s, F i := by
    calc
      _ = ∏ i ∈ t, if i ∉ s then F i else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ s <;> simp [G, F, hi, localEulerArithmetic]
      _ = ∏ i ∈ t.filter (fun i => i ∉ s), F i :=
        (Finset.prod_filter (fun i => i ∉ s) F).symm
      _ = _ := by
        congr 1
        ext i
        simp
  apply ArithmeticFunction.ext
  intro n
  have hdiv : ∀ᶠ t : Finset ι in Filter.atTop,
      ∀ d ∈ n.divisorsAntidiagonal,
        (∏ i ∈ t, F i) d.2 = ArithmeticFunction.eulerProduct F d.2 :=
    (Filter.eventually_all_finset n.divisorsAntidiagonal).mpr (fun d _ => hfull d.2)
  have hevent : ∀ᶠ t : Finset ι in Filter.atTop,
      (D * ArithmeticFunction.eulerProduct F) n = ArithmeticFunction.eulerProduct G n := by
    filter_upwards [hdiv, hremoved n, Filter.eventually_ge_atTop s] with t ht hGt hst
    calc
      _ = (D * ∏ i ∈ t, F i) n := by
        simp only [ArithmeticFunction.mul_apply]
        apply Finset.sum_congr rfl
        intro d hd
        rw [ht d hd]
      _ = (∏ i ∈ t \ s, F i) n := by
        rw [finiteEulerArithmetic_delete_subset s t hst p a g]
      _ = (∏ i ∈ t, G i) n := by rw [hGprod]
      _ = _ := hGt
  exact Filter.eventually_const.mp hevent

#print axioms eulerRecurrenceSeries_coeff
#print axioms eulerRecurrenceSeries_constantCoeff
#print axioms reciprocalEulerSeries_constantCoeff
#print axioms reciprocalEulerSeries_coeff
#print axioms reciprocalEulerSeries_mul
#print axioms eulerRecurrenceSeries_mul_reciprocal
#print axioms localEulerArithmetic_prime_power
#print axioms localDeletionArithmetic_prime_power
#print axioms localDeletionArithmetic_zero_outside
#print axioms localDeletionArithmetic_mul
#print axioms localEulerArithmetic_isMultiplicative
#print axioms localDeletionArithmetic_isMultiplicative
#print axioms localDeletionArithmetic_divisor_convolution
#print axioms finiteEulerArithmetic_deletion
#print axioms finiteEulerArithmetic_delete_subset
#print axioms eulerArithmetic_delete_finite

end EllipticFirstMoment
