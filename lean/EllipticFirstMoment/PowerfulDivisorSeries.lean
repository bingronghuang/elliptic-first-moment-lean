import EllipticFirstMoment.PowerfulSeries

/-! Uniform head and tail estimates including every fixed divisor power. -/

namespace EllipticFirstMoment

open Finset

theorem powerfulWeight_divisor_uniform_nat_sum (k : ℕ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : u + 1 < 2 * v) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, (∀ n ∈ s, Powerful n) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u v n) ≤ C := by
  classical
  let G (n : {n : ℕ // Powerful n}) :=
    (n.val.divisors.card : ℝ) ^ k * powerfulWeight u v n.val
  have hG (n : {n : ℕ // Powerful n}) : 0 ≤ G n :=
    mul_nonneg (by positivity) (powerfulWeight_nonneg _ _ _)
  have hsum : Summable G := powerfulWeight_divisor_summable k hu hv
  have htotal : 0 ≤ ∑' n, G n := tsum_nonneg hG
  refine ⟨1 + ∑' n, G n, by linarith, ?_⟩
  intro s hs
  let f : {n // n ∈ s} ↪ {n : ℕ // Powerful n} :=
    ⟨fun n => ⟨n.val, hs n.val n.property⟩, by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun x : {n : ℕ // Powerful n} => x.val) h⟩
  have h := hsum.sum_le_tsum (s.attach.map f) (fun n _ => hG n)
  rw [Finset.sum_map] at h
  change (∑ n ∈ s.attach, (n.val.divisors.card : ℝ) ^ k * powerfulWeight u v n.val) ≤ _ at h
  rw [Finset.sum_attach s (fun n : ℕ =>
    (n.divisors.card : ℝ) ^ k * powerfulWeight u v n)] at h
  linarith

theorem powerfulWeight_divisor_head_bound (k : ℕ) {u v δ : ℝ}
    (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hv : u + 1 < 2 * (v + δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ s : Finset ℕ,
      (∀ n ∈ s, Powerful n ∧ (n : ℝ) ≤ M) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u v n) ≤ C * M ^ δ := by
  obtain ⟨C, hC, hbound⟩ := powerfulWeight_divisor_uniform_nat_sum k hu hv
  refine ⟨C, hC, ?_⟩
  intro M hM s hs
  calc
    (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u v n) ≤
        ∑ n ∈ s, M ^ δ * ((n.divisors.card : ℝ) ^ k * powerfulWeight u (v + δ) n) := by
      apply sum_le_sum
      intro n hn
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left
        (powerfulWeight_rankin hδ hM (hs n hn).1.1 (hs n hn).2)
        (by positivity : 0 ≤ (n.divisors.card : ℝ) ^ k)
    _ = M ^ δ * ∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u (v + δ) n :=
      (mul_sum _ _ _).symm
    _ ≤ M ^ δ * C := mul_le_mul_of_nonneg_left
      (hbound s (fun n hn => (hs n hn).1)) (Real.rpow_nonneg hM.le _)
    _ = C * M ^ δ := mul_comm _ _

theorem powerfulWeight_divisor_tail_bound (k : ℕ) {u v δ : ℝ}
    (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hv : u + 1 < 2 * (v - δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, Powerful n ∧ S ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u v n) ≤ C * S ^ (-δ) := by
  obtain ⟨C, hC, hbound⟩ := powerfulWeight_divisor_uniform_nat_sum k hu hv
  refine ⟨C, hC, ?_⟩
  intro S hS s hs
  calc
    (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u v n) ≤
        ∑ n ∈ s, S ^ (-δ) * ((n.divisors.card : ℝ) ^ k * powerfulWeight u (v - δ) n) := by
      apply sum_le_sum
      intro n hn
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left
        (powerfulWeight_tail_rankin hδ hS (hs n hn).1.1 (hs n hn).2)
        (by positivity : 0 ≤ (n.divisors.card : ℝ) ^ k)
    _ = S ^ (-δ) * ∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulWeight u (v - δ) n :=
      (mul_sum _ _ _).symm
    _ ≤ S ^ (-δ) * C := mul_le_mul_of_nonneg_left
      (hbound s (fun n hn => (hs n hn).1)) (Real.rpow_nonneg hS.le _)
    _ = C * S ^ (-δ) := mul_comm _ _

end EllipticFirstMoment
