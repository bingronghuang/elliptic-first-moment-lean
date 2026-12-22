import EllipticFirstMoment.PowerfulSquareCubeSplit

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Convergence over cubefull integers by three ordinary p-series

Every exponent at least three is a nonnegative multiple of three plus
either zero, four or five. The resulting injection into triples of
positive integers proves convergence of the actual cubefull series
for every real exponent greater than one third.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

def cubefullQuotientExponent (e : ℕ) : ℕ :=
  if e % 3 = 0 then e / 3 else e / 3 - 1

theorem cubefull_exponent_decomposition {e : ℕ} (he : 3 ≤ e) :
    cubefullQuotientExponent e * 3 +
      (if e % 3 = 1 then 1 else 0) * 4 +
      (if e % 3 = 2 then 1 else 0) * 5 = e := by
  have hr : e % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hdiv := Nat.mod_add_div e 3
  unfold cubefullQuotientExponent
  split_ifs <;> omega

theorem Cubefull.exists_cube_fourth_fifth {n : ℕ} (hn : Cubefull n) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 3 * b ^ 4 * c ^ 5 = n := by
  let a := ∏ p ∈ n.primeFactors, p ^ cubefullQuotientExponent (n.factorization p)
  let b := ∏ p ∈ n.primeFactors, p ^ (if n.factorization p % 3 = 1 then 1 else 0)
  let c := ∏ p ∈ n.primeFactors, p ^ (if n.factorization p % 3 = 2 then 1 else 0)
  have hpos (f : ℕ → ℕ) : 0 < ∏ p ∈ n.primeFactors, p ^ f p :=
    Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  refine ⟨a, b, c, hpos _, hpos _, hpos _, ?_⟩
  calc
    _ = ∏ p ∈ n.primeFactors,
        (p ^ cubefullQuotientExponent (n.factorization p)) ^ 3 *
          (p ^ (if n.factorization p % 3 = 1 then 1 else 0)) ^ 4 *
          (p ^ (if n.factorization p % 3 = 2 then 1 else 0)) ^ 5 := by
      simp only [a, b, c, Finset.prod_mul_distrib, Finset.prod_pow]
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
        cubefull_exponent_decomposition
          (hn.factorization_ge_three (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn.1.ne').symm

noncomputable def cubefullParameters (n : {n : ℕ // Cubefull n}) : ℕ × ℕ × ℕ :=
  let a := Classical.choose n.property.exists_cube_fourth_fifth
  let b := Classical.choose (Classical.choose_spec n.property.exists_cube_fourth_fifth)
  let c := Classical.choose (Classical.choose_spec
    (Classical.choose_spec n.property.exists_cube_fourth_fifth))
  (a, b, c)

theorem cubefullParameters_spec (n : {n : ℕ // Cubefull n}) :
    0 < (cubefullParameters n).1 ∧ 0 < (cubefullParameters n).2.1 ∧
      0 < (cubefullParameters n).2.2 ∧
      (cubefullParameters n).1 ^ 3 * (cubefullParameters n).2.1 ^ 4 *
        (cubefullParameters n).2.2 ^ 5 = n.val :=
  Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec n.property.exists_cube_fourth_fifth))

theorem cubefullParameters_injective : Function.Injective cubefullParameters := by
  intro n m h
  apply Subtype.ext
  rw [← (cubefullParameters_spec n).2.2.2,
    ← (cubefullParameters_spec m).2.2.2, h]

theorem cube_fourth_fifth_rpow {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (v : ℝ) :
    (((a ^ 3 * b ^ 4 * c ^ 5 : ℕ) : ℝ)) ^ (-v) =
      (a : ℝ) ^ (-3 * v) * ((b : ℝ) ^ (-4 * v) * (c : ℝ) ^ (-5 * v)) := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul haR.le, ← Real.rpow_natCast_mul hbR.le,
    ← Real.rpow_natCast_mul hcR.le]
  norm_num <;> ring

theorem cubefull_rpow_summable {v : ℝ} (hv : (1 / 3 : ℝ) < v) :
    Summable (fun n : {n : ℕ // Cubefull n} => (n.val : ℝ) ^ (-v)) := by
  have h3 : -3 * v < -1 := by linarith
  have h4 : -4 * v < -1 := by linarith
  have h5 : -5 * v < -1 := by linarith
  have hs45 : Summable (fun bc : ℕ × ℕ =>
      (bc.1 : ℝ) ^ (-4 * v) * (bc.2 : ℝ) ^ (-5 * v)) :=
    (Real.summable_nat_rpow.mpr h4).mul_of_nonneg (Real.summable_nat_rpow.mpr h5)
      (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hs : Summable (fun abc : ℕ × ℕ × ℕ =>
      (abc.1 : ℝ) ^ (-3 * v) *
        ((abc.2.1 : ℝ) ^ (-4 * v) * (abc.2.2 : ℝ) ^ (-5 * v))) :=
    (Real.summable_nat_rpow.mpr h3).mul_of_nonneg hs45
      (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun bc => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg bc.1) _)
        (Real.rpow_nonneg (Nat.cast_nonneg bc.2) _))
  have hs' := hs.comp_injective cubefullParameters_injective
  apply hs'.congr
  intro n
  obtain ⟨ha, hb, hc, he⟩ := cubefullParameters_spec n
  rw [← he]
  exact (cube_fourth_fifth_rpow ha hb hc v).symm

#print axioms cubefullQuotientExponent
#print axioms cubefull_exponent_decomposition
#print axioms Cubefull.exists_cube_fourth_fifth
#print axioms cubefullParameters
#print axioms cubefullParameters_spec
#print axioms cubefullParameters_injective
#print axioms cube_fourth_fifth_rpow
#print axioms cubefull_rpow_summable

end EllipticFirstMoment
