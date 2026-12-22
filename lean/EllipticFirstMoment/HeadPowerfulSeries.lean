import EllipticFirstMoment.PowerfulDivisorSeries
import EllipticFirstMoment.PowerfulIndexDecomposition

set_option autoImplicit false

/-! Bounds for the actual heads k₀s in the polynomial expansion.
Multiplication by 36 sends every positive integer with squarefreePart = 1
injectively to a powerful integer. Thus the fixed small primes are included
in the actual finite sums, without an assumed geometric-series input.
Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators

theorem squarefreePart_head_eq_one (n : ℕ) :
    squarefreePart (smallPrimePart n * powerfulPart n) = 1 := by
  apply Nat.eq_of_factorization_eq (squarefreePart_pos _).ne' one_ne_zero
  intro p
  simp only [squarefreePart, primeFactorPart_factorization,
    Nat.factorization_one, Finsupp.zero_apply]
  by_cases h2 : p = 2
  · simp [h2]
  by_cases h3 : p = 3
  · simp [h3]
  have he : (smallPrimePart n * powerfulPart n).factorization p =
      if 2 ≤ n.factorization p then n.factorization p else 0 := by
    rw [Nat.factorization_mul (smallPrimePart_pos n).ne' (powerfulPart_pos n).ne']
    simp only [Finsupp.add_apply, smallPrimePart, powerfulPart,
      primeFactorPart_factorization, ne_eq, h2, h3, false_or, ite_false,
      not_false_eq_true, true_and, zero_add]
  have hne : (smallPrimePart n * powerfulPart n).factorization p ≠ 1 := by
    rw [he]
    split_ifs <;> omega
  simp [h2, h3, hne]

theorem powerful_mul36_of_squarefreePart_eq_one {n : ℕ} (hn : 0 < n)
    (hr : squarefreePart n = 1) : Powerful (36 * n) := by
  refine ⟨by omega, ?_⟩
  intro p hp hpd
  by_cases h2 : p = 2
  · subst p
    exact dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ^ 2 ∣ 36) n
  by_cases h3 : p = 3
  · subst p
    exact dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ^ 2 ∣ 36) n
  have hp36 : ¬ p ∣ 36 := by
    intro h
    rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
  have hpn : p ∣ n := (hp.dvd_mul.mp hpd).resolve_left hp36
  have he1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn.ne').mp hpn
  have he2 : 2 ≤ n.factorization p := by
    by_contra h
    have he : n.factorization p = 1 := by omega
    have hpr : p ∣ squarefreePart n :=
      (primeFactorPart_prime_dvd hn hp).mpr ⟨⟨h2, h3, he⟩, hpn⟩
    rw [hr] at hpr
    exact hp.ne_one (Nat.dvd_one.mp hpr)
  exact dvd_mul_of_dvd_right ((hp.pow_dvd_iff_le_factorization hn.ne').mpr he2) 36

theorem headWeight_mul36_le (k : ℕ) {u v : ℝ} (hu : 0 ≤ u)
    {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) ^ k * powerfulWeight u v n ≤
      (36 : ℝ) ^ v *
        (((36 * n).divisors.card : ℝ) ^ k * powerfulWeight u v (36 * n)) := by
  have hn36 : 0 < 36 * n := by omega
  have hd : n ∣ 36 * n := dvd_mul_left n 36
  have hτ : (n.divisors.card : ℝ) ≤ (36 * n).divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn36.ne' hd)
  have hτpow := pow_le_pow_left₀ (Nat.cast_nonneg n.divisors.card) hτ k
  have hradNat : (∏ p ∈ n.primeFactors, p) ≤ ∏ p ∈ (36 * n).primeFactors, p := by
    apply Nat.le_of_dvd
    · exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    · exact Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
        (Nat.primeFactors_mono hd hn36.ne')
  have hrad : (((∏ p ∈ n.primeFactors, p : ℕ) : ℝ)) ≤
      (((∏ p ∈ (36 * n).primeFactors, p : ℕ) : ℝ)) := by exact_mod_cast hradNat
  have hradpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad hu
  have he : (n : ℝ) ^ (-v) = (36 : ℝ) ^ v * ((36 * n : ℕ) : ℝ) ^ (-v) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg n),
      ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 36),
      add_neg_cancel, Real.rpow_zero, one_mul]
  unfold powerfulWeight
  calc
    _ ≤ ((36 * n).divisors.card : ℝ) ^ k *
        ((((∏ p ∈ (36 * n).primeFactors, p : ℕ) : ℝ)) ^ u * (n : ℝ) ^ (-v)) :=
      mul_le_mul hτpow
        (mul_le_mul_of_nonneg_right hradpow (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        (by positivity) (by positivity)
    _ = _ := by rw [he]; ring

/-- The constant is uniform over every finite set of actual heads.
No restriction to a particular dyadic interval is needed. -/
theorem headWeight_divisor_uniform_nat_sum (k : ℕ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : u + 1 < 2 * v) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u v n) ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := powerfulWeight_divisor_uniform_nat_sum k hu hv
  refine ⟨(36 : ℝ) ^ v * C, mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC, ?_⟩
  intro s hs
  have himage : ∀ m ∈ s.image (fun n : ℕ => 36 * n), Powerful m := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    exact powerful_mul36_of_squarefreePart_eq_one (hs n hn).1 (hs n hn).2
  calc
    _ ≤ ∑ n ∈ s, (36 : ℝ) ^ v *
        (((36 * n).divisors.card : ℝ) ^ k * powerfulWeight u v (36 * n)) :=
      Finset.sum_le_sum (fun n hn => headWeight_mul36_le k hu (hs n hn).1)
    _ = (36 : ℝ) ^ v * ∑ m ∈ s.image (fun n : ℕ => 36 * n),
        (m.divisors.card : ℝ) ^ k * powerfulWeight u v m := by
      rw [← Finset.mul_sum, Finset.sum_image]
      intro a ha b hb hab
      change 36 * a = 36 * b at hab
      omega
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound _ himage) (by positivity)

theorem headWeight_divisor_head_bound (k : ℕ) {u v δ : ℝ}
    (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hv : u + 1 < 2 * (v + δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ (n : ℝ) ≤ M) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u v n) ≤ C * M ^ δ := by
  obtain ⟨C, hC, hbound⟩ := headWeight_divisor_uniform_nat_sum k hu hv
  refine ⟨C, hC, ?_⟩
  intro M hM s hs
  calc
    _ ≤ ∑ n ∈ s, M ^ δ * ((n.divisors.card : ℝ) ^ k * powerfulWeight u (v + δ) n) := by
      apply Finset.sum_le_sum
      intro n hn
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left
        (powerfulWeight_rankin hδ hM (hs n hn).1 (hs n hn).2.2)
        (by positivity : 0 ≤ (n.divisors.card : ℝ) ^ k)
    _ = M ^ δ * ∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u (v + δ) n :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ M ^ δ * C := mul_le_mul_of_nonneg_left
      (hbound s (fun n hn => ⟨(hs n hn).1, (hs n hn).2.1⟩))
      (Real.rpow_nonneg hM.le _)
    _ = _ := mul_comm _ _

/-- The r = 1 contribution, including fixed divisor powers from the
coefficients and from the number of allocations in the square. -/
theorem head_divisor_sqrt_bound (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ (n : ℝ) ≤ M) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k / Real.sqrt n) ≤ C * M ^ η := by
  obtain ⟨C, hC, hbound⟩ := headWeight_divisor_head_bound k
    (u := 0) (v := 1 / 2) (δ := η) (by norm_num) hη.le (by linarith)
  refine ⟨C, hC, ?_⟩
  intro M hM s hs
  have he (n : ℕ) : powerfulWeight 0 (1 / 2) n = (Real.sqrt n)⁻¹ := by
    simp only [powerfulWeight, Real.rpow_zero, one_mul,
      Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
  have hb := hbound M hM s hs
  simp_rw [he] at hb
  simpa only [div_eq_mul_inv] using hb

theorem head_raw_rad_three_halves_sum (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight (3 / 2) (3 / 2) n) ≤ C :=
  headWeight_divisor_uniform_nat_sum k (by norm_num) (by norm_num)

theorem head_raw_rad_half_sum (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight (1 / 2) 1 n) ≤ C :=
  headWeight_divisor_uniform_nat_sum k (by norm_num) (by norm_num)

theorem head_raw_rad_three_head (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ (n : ℝ) ≤ M) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight 3 2 n) ≤ C * M ^ η :=
  headWeight_divisor_head_bound k (by norm_num) hη.le (by linarith)

theorem head_raw_rad_one_head (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ (n : ℝ) ≤ M) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight 1 1 n) ≤ C * M ^ η :=
  headWeight_divisor_head_bound k (by norm_num) hη.le (by linarith)

#print axioms squarefreePart_head_eq_one
#print axioms powerful_mul36_of_squarefreePart_eq_one
#print axioms headWeight_mul36_le
#print axioms headWeight_divisor_uniform_nat_sum
#print axioms headWeight_divisor_head_bound
#print axioms head_divisor_sqrt_bound
#print axioms head_raw_rad_three_halves_sum
#print axioms head_raw_rad_half_sum
#print axioms head_raw_rad_three_head
#print axioms head_raw_rad_one_head

end EllipticFirstMoment
