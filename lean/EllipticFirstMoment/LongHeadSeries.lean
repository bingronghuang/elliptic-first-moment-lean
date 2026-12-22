import EllipticFirstMoment.HeadPowerfulSeries

set_option autoImplicit false

/-!
# The long-mean Rankin sums for the actual complete heads

The index h includes its powers of 2 and 3. The proved injection
h -> 36h handles those primes inside the finite sums. The four
head powers and the two fallback tails therefore apply directly to
the existing exact polynomial decomposition, without an extra input
for a geometric series or a replacement of the original coefficients.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators

theorem headWeight_divisor_tail_bound (k : ℕ) {u v δ : ℝ}
    (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hv : u + 1 < 2 * (v - δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ S ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u v n) ≤ C * S ^ (-δ) := by
  obtain ⟨C, hC, hbound⟩ := headWeight_divisor_uniform_nat_sum k hu hv
  refine ⟨C, hC, ?_⟩
  intro S hS s hs
  calc
    _ ≤ ∑ n ∈ s, S ^ (-δ) * ((n.divisors.card : ℝ) ^ k * powerfulWeight u (v - δ) n) := by
      apply Finset.sum_le_sum
      intro n hn
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left
        (powerfulWeight_tail_rankin hδ hS (hs n hn).1 (hs n hn).2.2)
        (by positivity : 0 ≤ (n.divisors.card : ℝ) ^ k)
    _ = S ^ (-δ) * ∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u (v - δ) n :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ S ^ (-δ) * C := mul_le_mul_of_nonneg_left
      (hbound s (fun n hn => ⟨(hs n hn).1, (hs n hn).2.1⟩)) (Real.rpow_nonneg hS.le _)
    _ = _ := mul_comm _ _

theorem head_long_rad_seven_head (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ (n : ℝ) ≤ S) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight 7 (5 / 2) n) ≤ C * S ^ (3 / 2 + η) :=
  headWeight_divisor_head_bound k (by norm_num) (by positivity) (by linarith)

theorem head_long_rad_three_head (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ (n : ℝ) ≤ S) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight 3 1 n) ≤ C * S ^ (1 + η) :=
  headWeight_divisor_head_bound k (by norm_num) (by positivity) (by linarith)

theorem head_long_rad_twenty_three_eighths_head (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ (n : ℝ) ≤ S) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight (23 / 8) (7 / 8) n) ≤
        C * S ^ (17 / 16 + η) :=
  headWeight_divisor_head_bound k (by norm_num) (by positivity) (by linarith)

theorem head_long_rad_thirty_nine_eighths_head (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ (n : ℝ) ≤ S) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight (39 / 8) (11 / 8) n) ≤
        C * S ^ (25 / 16 + η) :=
  headWeight_divisor_head_bound k (by norm_num) (by positivity) (by linarith)

theorem head_fallback_rad_three_halves_tail (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδmax : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ S ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight (3 / 2) (3 / 2) n) ≤ C * S ^ (-δ) :=
  headWeight_divisor_tail_bound k (by norm_num) hδ (by linarith)

theorem head_fallback_rad_half_tail (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδmax : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ S ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight (1 / 2) 1 n) ≤ C * S ^ (-δ) :=
  headWeight_divisor_tail_bound k (by norm_num) hδ (by linarith)

#print axioms headWeight_divisor_tail_bound
#print axioms head_long_rad_seven_head
#print axioms head_long_rad_three_head
#print axioms head_long_rad_twenty_three_eighths_head
#print axioms head_long_rad_thirty_nine_eighths_head
#print axioms head_fallback_rad_three_halves_tail
#print axioms head_fallback_rad_half_tail

end EllipticFirstMoment
