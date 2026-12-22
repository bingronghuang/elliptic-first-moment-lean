import EllipticFirstMoment.PowerfulNumbers

/-! The actual prime-power decomposition `n = k₀ * s * r` used in both
polynomial moments. The parts are defined from the factorization of `n`;
their support, squarefreeness, powerfulness and coprimality are proved. -/

namespace EllipticFirstMoment

open Finset
open scoped Classical

noncomputable def primeFactorPart (P : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact (n.factorization.filter P).prod (· ^ ·)

theorem primeFactorPart_pos (P : ℕ → Prop) (n : ℕ) :
    0 < primeFactorPart P n := by
  classical
  apply Nat.pos_of_ne_zero
  apply Finsupp.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors
    (Finset.mem_filter.mp hp).1).ne_zero

theorem primeFactorPart_factorization (P : ℕ → Prop) (n p : ℕ) :
    (primeFactorPart P n).factorization p = if P p then n.factorization p else 0 := by
  classical
  have hle : n.factorization.filter P ≤ n.factorization := by
    intro q
    simp only [Finsupp.filter_apply]
    split <;> omega
  rw [primeFactorPart, Nat.factorization_prod_pow_eq_self_of_le_factorization hle,
    Finsupp.filter_apply]

theorem primeFactorPart_prime_dvd {P : ℕ → Prop} {n p : ℕ}
    (hn : 0 < n) (hp : p.Prime) :
    p ∣ primeFactorPart P n ↔ P p ∧ p ∣ n := by
  classical
  rw [hp.dvd_iff_one_le_factorization (primeFactorPart_pos P n).ne',
    primeFactorPart_factorization, hp.dvd_iff_one_le_factorization hn.ne']
  split <;> simp_all

theorem primeFactorPart_dvd (P : ℕ → Prop) (n : ℕ) :
    primeFactorPart P n ∣ n := by
  classical
  apply Nat.prod_pow_dvd_of_le_factorization
  intro p
  simp only [Finsupp.filter_apply]
  split <;> omega

noncomputable def smallPrimePart (n : ℕ) : ℕ :=
  primeFactorPart (fun p => p = 2 ∨ p = 3) n

noncomputable def powerfulPart (n : ℕ) : ℕ :=
  primeFactorPart (fun p => p ≠ 2 ∧ p ≠ 3 ∧ 2 ≤ n.factorization p) n

noncomputable def squarefreePart (n : ℕ) : ℕ :=
  primeFactorPart (fun p => p ≠ 2 ∧ p ≠ 3 ∧ n.factorization p = 1) n

theorem smallPrimePart_pos (n : ℕ) : 0 < smallPrimePart n := primeFactorPart_pos _ _

theorem powerfulPart_pos (n : ℕ) : 0 < powerfulPart n := primeFactorPart_pos _ _

theorem squarefreePart_pos (n : ℕ) : 0 < squarefreePart n := primeFactorPart_pos _ _

theorem smallPrimePart_support {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ smallPrimePart n) : p = 2 ∨ p = 3 :=
  ((primeFactorPart_prime_dvd hn hp).mp hpn).1

theorem powerfulPart_powerful (n : ℕ) : Powerful (powerfulPart n) := by
  refine ⟨powerfulPart_pos n, ?_⟩
  intro p hp hpn
  have hfac : 1 ≤ (powerfulPart n).factorization p :=
    (hp.dvd_iff_one_le_factorization (powerfulPart_pos n).ne').mp hpn
  rw [powerfulPart, primeFactorPart_factorization] at hfac
  have hcondition : p ≠ 2 ∧ p ≠ 3 ∧ 2 ≤ n.factorization p := by
    split at hfac <;> simp_all
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero)
    (powerfulPart_pos n).ne').mp
  intro q
  rw [hp.factorization_pow, powerfulPart, primeFactorPart_factorization]
  by_cases hq : q = p
  · subst q
    simp [hcondition]
  · simp [Finsupp.single_apply, hq]

theorem squarefreePart_squarefree (n : ℕ) : Squarefree (squarefreePart n) := by
  apply Nat.squarefree_of_factorization_le_one (squarefreePart_pos n).ne'
  intro p
  rw [squarefreePart, primeFactorPart_factorization]
  split <;> simp_all

theorem powerful_index_decomposition {n : ℕ} (hn : 0 < n) :
    smallPrimePart n * powerfulPart n * squarefreePart n = n := by
  apply Nat.eq_of_factorization_eq (by
    exact (mul_pos (mul_pos (smallPrimePart_pos n) (powerfulPart_pos n))
      (squarefreePart_pos n)).ne') hn.ne'
  intro p
  rw [Nat.factorization_mul (mul_ne_zero (smallPrimePart_pos n).ne'
      (powerfulPart_pos n).ne') (squarefreePart_pos n).ne',
    Nat.factorization_mul (smallPrimePart_pos n).ne' (powerfulPart_pos n).ne']
  simp only [Finsupp.add_apply, smallPrimePart, powerfulPart, squarefreePart,
    primeFactorPart_factorization]
  by_cases h2 : p = 2
  · simp [h2]
  by_cases h3 : p = 3
  · simp [h3]
  simp only [h2, h3, false_or, ite_false, not_false_eq_true, true_and, zero_add]
  split <;> split <;> omega

theorem powerfulPart_coprime_six {n : ℕ} (hn : 0 < n) :
    (powerfulPart n).Coprime 6 := by
  apply Nat.coprime_of_dvd
  intro p hp hps hp6
  have hs := ((primeFactorPart_prime_dvd hn hp).mp hps).1
  have hdiv : p ∣ 2 ∨ p ∣ 3 := hp.dvd_mul.mp (show p ∣ 2 * 3 from hp6)
  rcases hdiv with h | h
  · exact hs.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact hs.2.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)

theorem squarefreePart_coprime_six {n : ℕ} (hn : 0 < n) :
    (squarefreePart n).Coprime 6 := by
  apply Nat.coprime_of_dvd
  intro p hp hpr hp6
  have hr := ((primeFactorPart_prime_dvd hn hp).mp hpr).1
  have hdiv : p ∣ 2 ∨ p ∣ 3 := hp.dvd_mul.mp (show p ∣ 2 * 3 from hp6)
  rcases hdiv with h | h
  · exact hr.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact hr.2.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)

theorem squarefreePart_coprime_powerfulPart {n : ℕ} (hn : 0 < n) :
    (squarefreePart n).Coprime (powerfulPart n) := by
  apply Nat.coprime_of_dvd
  intro p hp hpr hps
  have hr := ((primeFactorPart_prime_dvd hn hp).mp hpr).1.2.2
  have hs := ((primeFactorPart_prime_dvd hn hp).mp hps).1.2.2
  omega

theorem squarefreePart_coprime_six_mul {n : ℕ} (hn : 0 < n) :
    (squarefreePart n).Coprime (6 * powerfulPart n) :=
  (squarefreePart_coprime_six hn).mul_right (squarefreePart_coprime_powerfulPart hn)

theorem exists_powerful_index_decomposition {n : ℕ} (hn : 0 < n) :
    ∃ k₀ s r : ℕ, 0 < k₀ ∧ Powerful s ∧ Squarefree r ∧
      (∀ p : ℕ, p.Prime → p ∣ k₀ → p = 2 ∨ p = 3) ∧
      s.Coprime 6 ∧ r.Coprime (6 * s) ∧ k₀ * s * r = n := by
  exact ⟨smallPrimePart n, powerfulPart n, squarefreePart n,
    smallPrimePart_pos n, powerfulPart_powerful n, squarefreePart_squarefree n,
    fun _ hp hpn => smallPrimePart_support hn hp hpn,
    powerfulPart_coprime_six hn, squarefreePart_coprime_six_mul hn,
    powerful_index_decomposition hn⟩

end EllipticFirstMoment
