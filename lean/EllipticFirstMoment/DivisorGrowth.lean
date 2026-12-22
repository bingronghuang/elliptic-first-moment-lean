import EllipticFirstMoment.DeletionGrowth
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Uniform small-power bounds for the actual number of positive divisors.
The constant is chosen before the integer. No divisor estimate is assumed. -/

namespace EllipticFirstMoment

open Finset Filter

theorem nat_succ_le_geometric {r : ℝ} (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have hd : 0 < r - 1 := by linarith
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) a
  rw [add_sub_cancel] at hb
  have hp : 1 ≤ r ^ a := one_le_pow₀ hr.le
  have hi : (r - 1)⁻¹ * (r - 1) = 1 := inv_mul_cancel₀ hd.ne'
  have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hd.le)
  nlinarith [inv_pos.mpr hd]

theorem nat_succ_le_two_pow (a : ℕ) : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
  simpa only [mul_one, one_add_one_eq_two, add_comm] using
    (one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) a)

theorem finset_real_rpow_product {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (η : ℝ) :
    (∏ i ∈ s, f i ^ η) = (∏ i ∈ s, f i) ^ η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, ih,
        Real.mul_rpow (hf a) (prod_nonneg (fun i _ => hf i))]

theorem card_divisors_subpolynomial {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  let K : ℝ := 1 + ((2 : ℝ) ^ η - 1)⁻¹
  have hr : 1 < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη
  have hK : 1 ≤ K := by
    dsimp [K]
    have hi := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    linarith
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hη).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
  obtain ⟨N, hN⟩ := exists_nat_ge B
  have hlarge (p : ℕ) (hp : N ≤ p) : (2 : ℝ) ≤ (p : ℝ) ^ η :=
    hB p (hN.trans (by exact_mod_cast hp))
  refine ⟨K ^ N, by positivity, ?_⟩
  intro n hn
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℝ) + 1) ≤
        (if p < N then K else 1) * ((p : ℝ) ^ η) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with hsmall
    · exact (nat_succ_le_geometric hr _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow (by norm_num) hp2 hη.le) _) (by positivity))
    · simpa only [one_mul] using (nat_succ_le_two_pow (n.factorization p)).trans
        (pow_le_pow_left₀ (by norm_num) (hlarge p (by omega)) _)
  have hc : (n.primeFactors.filter (fun p => p < N)).card ≤ N := by
    have hs : n.primeFactors.filter (fun p => p < N) ⊆ range N := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card hs
  have hs : (∏ p ∈ n.primeFactors, if p < N then K else 1) ≤ K ^ N := by
    rw [← prod_filter (fun p => p < N) (fun _ => K), prod_const]
    exact pow_le_pow_right₀ hK hc
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ η) ^ n.factorization p) =
      (n : ℝ) ^ η := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm η,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [finset_real_rpow_product _ _ (fun p => pow_nonneg (Nat.cast_nonneg p) _) η]
    have hp : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn.ne'
    have hpc : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
      exact_mod_cast hp
    rw [hpc]
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        ((if p < N then K else 1) * ((p : ℝ) ^ η) ^ n.factorization p) :=
      prod_le_prod₀ (fun p _ => by positivity) hlocal
    _ = (∏ p ∈ n.primeFactors, if p < N then K else 1) * (n : ℝ) ^ η := by
      rw [prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem one_add_log_le_rpow {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + η⁻¹) * x ^ η := by
  have hp := Real.one_le_rpow hx hη.le
  have hl := Real.log_le_rpow_div (by linarith : 0 ≤ x) hη
  rw [div_eq_mul_inv] at hl
  nlinarith

theorem card_divisors_pow_subpolynomial (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) ^ k ≤ C * (n : ℝ) ^ η := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, by norm_num, ?_⟩
    intro n hn
    simpa using Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) hη.le
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  obtain ⟨C, hC, hb⟩ := card_divisors_subpolynomial (div_pos hη hkpos)
  refine ⟨C ^ k, by positivity, ?_⟩
  intro n hn
  have he : ((n : ℝ) ^ (η / k)) ^ k = (n : ℝ) ^ η := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), div_mul_cancel₀ _ hkpos.ne']
  calc
    _ ≤ (C * (n : ℝ) ^ (η / k)) ^ k := pow_le_pow_left₀ (by positivity) (hb n hn) _
    _ = _ := by rw [mul_pow, he]

end EllipticFirstMoment
