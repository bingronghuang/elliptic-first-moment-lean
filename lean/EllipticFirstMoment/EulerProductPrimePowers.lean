import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.Tactic

/-!
# Extracting prime-power coefficients from the actual Euler product

The proof uses the public eventual finite-product API. In particular it
does not introduce a new topology and then unfold the private `tprod`
topology used in the definition of `ArithmeticFunction.eulerProduct`.

Uncompiled draft; this file is not yet part of the certified import graph.
-/

namespace EllipticFirstMoment.EulerProduct

open ArithmeticFunction Filter

variable {A : Type*} [CommSemiring A]

theorem ofPowerSeries_apply_of_dvd_prime_pow {p q n k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (f : PowerSeries A) (hf : f.constantCoeff = 1) (hn : n ∣ p ^ k) :
    ofPowerSeries q f n = (1 : ArithmeticFunction A) n := by
  by_cases hn1 : n = 1
  · subst n
    simp [hf]
  have hnot : ¬ ∃ j, q ^ j = n := by
    rintro ⟨j, rfl⟩
    have hj : j ≠ 0 := by
      intro hj
      apply hn1
      simp only [hj, pow_zero]
    have hqpow : q ∣ p ^ k := (dvd_pow_self q hj).trans hn
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpow))
  rw [ofPowerSeries_apply hq.one_lt, Function.extend_apply' _ _ _ hnot,
    Pi.zero_apply, one_apply_ne hn1]

theorem mul_ofPowerSeries_apply_prime_pow {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (f : PowerSeries A) (hf : f.constantCoeff = 1)
    (g : ArithmeticFunction A) (k : ℕ) :
    (ofPowerSeries q f * g) (p ^ k) = g (p ^ k) := by
  calc
    (ofPowerSeries q f * g) (p ^ k) = ((1 : ArithmeticFunction A) * g) (p ^ k) := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      apply Finset.sum_congr rfl
      intro ab hab
      rw [ofPowerSeries_apply_of_dvd_prime_pow hp hq hqp f hf
        (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hab)).1]
    _ = g (p ^ k) := by rw [one_mul]

variable {ι : Type*} (q : ι → ℕ) (hq : ∀ i, (q i).Prime)
  (hqi : Function.Injective q) (f : ι → PowerSeries A)
  (hf : ∀ i, (f i).constantCoeff = 1)

include hq hqi hf in
theorem finite_product_away_mul_prime_pow (i : ι) (s : Finset ι) (hi : i ∉ s)
    (g : ArithmeticFunction A) (k : ℕ) :
    ((∏ j ∈ s, ofPowerSeries (q j) (f j)) * g) ((q i) ^ k) = g ((q i) ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have hji : q j ≠ q i := by
        intro heq
        have : j = i := hqi heq
        subst j
        exact hi (Finset.mem_insert_self _ _)
      have his : i ∉ s := fun his => hi (Finset.mem_insert_of_mem his)
      rw [Finset.prod_insert hj, mul_assoc,
        mul_ofPowerSeries_apply_prime_pow (hq i) (hq j) hji (f j) (hf j), ih his]

include hq hqi hf in
theorem finite_product_apply_prime_pow (i : ι) (s : Finset ι) (hi : i ∈ s) (k : ℕ) :
    (∏ j ∈ s, ofPowerSeries (q j) (f j)) ((q i) ^ k) = (f i).coeff k := by
  classical
  rw [← Finset.insert_erase hi, Finset.prod_insert (Finset.notMem_erase i s), mul_comm,
    finite_product_away_mul_prime_pow q hq hqi f hf i (s.erase i)
      (Finset.notMem_erase i s), ofPowerSeries_apply_pow (hq i).one_lt]

include hqi in
theorem northcott_of_injective_prime_bases : Northcott q := by
  constructor
  intro n
  exact (Set.finite_Iic n).preimage hqi.injOn

include hq hqi hf in
theorem eulerProduct_apply_prime_pow (i : ι) (k : ℕ) :
    eulerProduct (fun j => ofPowerSeries (q j) (f j)) ((q i) ^ k) = (f i).coeff k := by
  classical
  letI : Northcott q := northcott_of_injective_prime_bases q hqi
  have hstable := tendsTo_eulerProduct_ofPowerSeries q f hf ((q i) ^ k)
  have hcontains : ∀ᶠ s : Finset ι in atTop, i ∈ s := by
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    exact hs (Finset.mem_singleton_self i)
  have heq : ∀ᶠ s : Finset ι in atTop,
      eulerProduct (fun j => ofPowerSeries (q j) (f j)) ((q i) ^ k) = (f i).coeff k := by
    filter_upwards [hstable, hcontains] with s hs hi
    exact hs.symm.trans (finite_product_apply_prime_pow q hq hqi f hf i s hi k)
  exact Filter.eventually_const.mp heq

#print axioms ofPowerSeries_apply_of_dvd_prime_pow
#print axioms mul_ofPowerSeries_apply_prime_pow
#print axioms finite_product_away_mul_prime_pow
#print axioms finite_product_apply_prime_pow
#print axioms northcott_of_injective_prime_bases
#print axioms eulerProduct_apply_prime_pow

end EllipticFirstMoment.EulerProduct
