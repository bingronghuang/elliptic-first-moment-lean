import EllipticFirstMoment.DirichletPolynomialMoment
import EllipticFirstMoment.DivisorGrowth

/-! The manuscript's finite-polynomial character moment with real dyadic
length and every fixed divisor-power bound. Constants are selected before
the length, modulus, coefficients, index subset and imaginary part. -/

namespace EllipticFirstMoment

open Finset

theorem dirichletPolynomial_moment_real_dyadic {q : ℕ} [NeZero q]
    {P : ℝ} (hP : 1 ≤ P) (s : Finset ℕ)
    (hs : ∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P)
    (a : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ n ∈ s, ‖a n‖ ≤ A)
    {z : ℂ} (hz : z.re = 1 / 2) :
    (∑ χ : DirichletCharacter ℂ q, ‖dirichletPolynomial χ a s z‖ ^ 2) ≤
      9 * ((q : ℝ) + P) * A ^ 2 := by
  have hPpos : 0 < P := by linarith
  let N := ⌊2 * P⌋₊ + 1
  have hsr : s ⊆ range N := by
    intro n hn
    apply mem_range.mpr
    have hnf : n ≤ ⌊2 * P⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (hs n hn).2
    dsimp [N]
    omega
  have hN : (N : ℝ) ≤ 3 * P := by
    have hf := Nat.floor_le (show 0 ≤ 2 * P by positivity)
    dsimp [N]
    push_cast
    linarith
  have hcard : (s.card : ℝ) ≤ 3 * P := by
    have hc : s.card ≤ N := by simpa using card_le_card hsr
    exact (Nat.cast_le.mpr hc).trans hN
  have henergy : (∑ n ∈ s, ‖LSeries.term a z n‖ ^ 2) ≤ 3 * A ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ s, A ^ 2 / P := by
        apply sum_le_sum
        intro n hn
        have hnpos : 0 < n := Nat.cast_pos.mp (hPpos.trans (hs n hn).1)
        rw [norm_LSeries_term_sq_of_re_half a hz hnpos]
        exact div_le_div₀ (sq_nonneg _) ((sq_le_sq₀ (norm_nonneg _) hA).mpr (ha n hn))
          hPpos (hs n hn).1.le
      _ = (s.card : ℝ) * (A ^ 2 / P) := by simp
      _ ≤ (3 * P) * (A ^ 2 / P) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg (sq_nonneg _) hPpos.le)
      _ = 3 * A ^ 2 := by field_simp
  have hcoeff : ((q + N : ℕ) : ℝ) ≤ 3 * ((q : ℝ) + P) := by
    push_cast
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  simp_rw [dirichletPolynomial_eq_sum]
  calc
    _ ≤ ((q + N : ℕ) : ℝ) * ∑ n ∈ s, ‖LSeries.term a z n‖ ^ 2 :=
      dirichlet_character_moment_range_le s N hsr (LSeries.term a z)
    _ ≤ (3 * ((q : ℝ) + P)) * (3 * A ^ 2) :=
      mul_le_mul hcoeff henergy (by positivity) (by positivity)
    _ = _ := by ring

theorem dirichletPolynomial_divisor_moment (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ P : ℝ, 1 ≤ P →
      ∀ s : Finset ℕ, (∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, (∀ n ∈ s, ‖a n‖ ≤ (n.divisors.card : ℝ) ^ k) →
      ∀ z : ℂ, z.re = 1 / 2 →
      (∑ χ : DirichletCharacter ℂ q, ‖dirichletPolynomial χ a s z‖ ^ 2) ≤
        C * ((q : ℝ) + P) * P ^ η := by
  obtain ⟨C₀, hC₀, hdiv⟩ := card_divisors_pow_subpolynomial k (show 0 < η / 2 by linarith)
  refine ⟨9 * C₀ ^ 2 * (2 : ℝ) ^ η, by positivity, ?_⟩
  intro q _ P hP s hs a ha z hz
  have hPpos : 0 < P := by linarith
  have hnorm (n : ℕ) (hn : n ∈ s) : ‖a n‖ ≤ C₀ * (2 * P) ^ (η / 2) := by
    have hnpos : 0 < n := Nat.cast_pos.mp (hPpos.trans (hs n hn).1)
    exact (ha n hn).trans ((hdiv n hnpos).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg n) (hs n hn).2 (by linarith)) hC₀.le))
  have hbound := dirichletPolynomial_moment_real_dyadic (q := q) hP s hs a
    (by positivity) hnorm hz
  have hpow : (C₀ * (2 * P) ^ (η / 2)) ^ 2 = C₀ ^ 2 * (2 : ℝ) ^ η * P ^ η := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 2 * P)]
    norm_num
    rw [Real.mul_rpow (by norm_num) hPpos.le]
    ring
  rw [hpow] at hbound
  convert hbound using 1 <;> ring

end EllipticFirstMoment
