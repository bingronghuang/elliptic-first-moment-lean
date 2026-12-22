import EllipticFirstMoment.TwistedLocalMeanEuler
import Mathlib.Topology.Algebra.InfiniteSum.Group

set_option autoImplicit false

/-! # The actual twisted large-prime Euler product

The factors are complete finite-field means of the actual quadratic-twisted
local series. The preceding local identities identify this factor sequence
with a one-point update of the untwisted sequence. Log summability proves
the convergence of the updated product, and `HasProd.update'` gives the
exact ratio `(1-1/d)/A_d`. This is only the large-prime part: the factors at
2 and 3, the kappa weight, and the global mean are not identified here.
Draft pending coordinated build.
-/

namespace EllipticFirstMoment

open Filter
open scoped BigOperators Classical Topology

noncomputable def twistedLargePrimeEulerFactor (d : ℕ) [Fact d.Prime] (n : ℕ) : ℝ :=
  if hn : n.Prime ∧ 3 < n then
    @primeTwistedLocalEulerMean n d ⟨hn.1⟩ inferInstance else 1

noncomputable def twistedLargePrimeFirstMomentProduct (d : ℕ) [Fact d.Prime] : ℝ :=
  ∏' n : ℕ, twistedLargePrimeEulerFactor d n

theorem twistedLargePrimeEulerFactor_eq_update (hH : PrimeCubicHasseInput)
    {d : ℕ} [Fact d.Prime] (hd : 3 < d) :
    twistedLargePrimeEulerFactor d =
      Function.update largePrimeEulerFactor d (1 - 1 / (d : ℝ)) := by
  funext n
  by_cases hnd : n = d
  · subst n
    rw [Function.update_self]
    have hd' : d.Prime ∧ 3 < d := ⟨(Fact.out : d.Prime), hd⟩
    simp only [twistedLargePrimeEulerFactor, dif_pos hd']
    exact primeTwistedLocalEulerMean_self hd
  · rw [Function.update_of_ne hnd]
    by_cases hn : n.Prime ∧ 3 < n
    · letI : Fact n.Prime := ⟨hn.1⟩
      simp only [twistedLargePrimeEulerFactor, largePrimeEulerFactor, dif_pos hn]
      exact primeTwistedLocalEulerMean_ne hH hn.2 hnd
    · simp only [twistedLargePrimeEulerFactor, dif_neg hn,
        largePrimeEulerFactor, dif_neg hn]

theorem positive_euler_update_log_summable {f : ℕ → ℝ}
    (hf : Summable (fun n : ℕ => Real.log (f n))) (d : ℕ) (y : ℝ) :
    Summable (fun n : ℕ => Real.log (Function.update f d y n)) := by
  have he : (fun n : ℕ => Real.log (Function.update f d y n)) =
      Function.update (fun n : ℕ => Real.log (f n)) d (Real.log y) := by
    funext n
    by_cases hn : n = d
    · subst n
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hn]
  rw [he]
  exact hf.update d (Real.log y)

theorem positive_euler_update_multipliable {f : ℕ → ℝ}
    (hfpos : ∀ n, 0 < f n) (hf : Summable (fun n : ℕ => Real.log (f n)))
    (d : ℕ) {y : ℝ} (hy : 0 < y) : Multipliable (Function.update f d y) := by
  have hpos (n : ℕ) : 0 < Function.update f d y n := by
    by_cases hn : n = d
    · subst n
      simpa only [Function.update_self] using hy
    · simpa only [Function.update_of_ne hn] using hfpos n
  exact Real.multipliable_of_summable_log hpos
    (positive_euler_update_log_summable hf d y)

/-- This uses the commutative-monoid update theorem, which applies to the
real multiplicative monoid including zero; no multiplicative-group instance
on the whole real field is assumed. Positivity supplies the division step. -/
theorem positive_euler_tprod_update_ratio {f : ℕ → ℝ}
    (hfpos : ∀ n, 0 < f n) (hf : Summable (fun n : ℕ => Real.log (f n)))
    (d : ℕ) {y : ℝ} (hy : 0 < y) :
    (∏' n : ℕ, Function.update f d y n) = y / f d * (∏' n : ℕ, f n) := by
  have hprod : Multipliable f := Real.multipliable_of_summable_log hfpos hf
  have hprod' := positive_euler_update_multipliable hfpos hf d hy
  have he := hprod.hasProd.update' d y hprod'.hasProd
  have hd0 : f d ≠ 0 := (hfpos d).ne'
  calc
    _ = ((∏' n : ℕ, f n) * y) / f d := (eq_div_iff hd0).mpr he.symm
    _ = y / f d * (∏' n : ℕ, f n) := by ring

theorem prime_good_reduction_density_pos {d : ℕ} [Fact d.Prime] :
    0 < 1 - 1 / (d : ℝ) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (Fact.out : d.Prime).one_lt
  exact sub_pos.mpr ((div_lt_one (lt_trans zero_lt_one hd1)).mpr hd1)

theorem twistedLargePrimeEulerFactor_multipliable (hH : PrimeCubicHasseInput)
    {d : ℕ} [Fact d.Prime] (hd : 3 < d) :
    Multipliable (twistedLargePrimeEulerFactor d) := by
  rw [twistedLargePrimeEulerFactor_eq_update hH hd]
  exact positive_euler_update_multipliable (largePrimeEulerFactor_pos hH)
    (largePrimeEulerFactor_log_summable hH) d
    (prime_good_reduction_density_pos (d := d))

theorem twistedLargePrimeFirstMomentProduct_ratio (hH : PrimeCubicHasseInput)
    {d : ℕ} [Fact d.Prime] (hd : 3 < d) :
    twistedLargePrimeFirstMomentProduct d =
      ((1 - 1 / (d : ℝ)) / primeLocalEulerMean d) * largePrimeFirstMomentProduct := by
  unfold twistedLargePrimeFirstMomentProduct
  rw [twistedLargePrimeEulerFactor_eq_update hH hd]
  simpa only [largePrimeEulerFactor_eq hd, largePrimeFirstMomentProduct] using
    positive_euler_tprod_update_ratio (largePrimeEulerFactor_pos hH)
      (largePrimeEulerFactor_log_summable hH) d
      (prime_good_reduction_density_pos (d := d))

theorem twistedLargePrimeFirstMomentProduct_pos (hH : PrimeCubicHasseInput)
    {d : ℕ} [Fact d.Prime] (hd : 3 < d) :
    0 < twistedLargePrimeFirstMomentProduct d := by
  rw [twistedLargePrimeFirstMomentProduct_ratio hH hd]
  exact mul_pos
    (div_pos (prime_good_reduction_density_pos (d := d)) (primeLocalEulerMean_pos hH hd))
    (largePrimeFirstMomentProduct_pos hH)

theorem twistedLargePrimeFirstMomentProduct_tendsto (hH : PrimeCubicHasseInput)
    {d : ℕ} [Fact d.Prime] (hd : 3 < d) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, twistedLargePrimeEulerFactor d n)
      atTop (𝓝 (twistedLargePrimeFirstMomentProduct d)) :=
  (twistedLargePrimeEulerFactor_multipliable hH hd).hasProd.tendsto_prod_nat

#print axioms twistedLargePrimeEulerFactor_eq_update
#print axioms positive_euler_update_log_summable
#print axioms positive_euler_update_multipliable
#print axioms positive_euler_tprod_update_ratio
#print axioms prime_good_reduction_density_pos
#print axioms twistedLargePrimeEulerFactor_multipliable
#print axioms twistedLargePrimeFirstMomentProduct_ratio
#print axioms twistedLargePrimeFirstMomentProduct_pos
#print axioms twistedLargePrimeFirstMomentProduct_tendsto

end EllipticFirstMoment
