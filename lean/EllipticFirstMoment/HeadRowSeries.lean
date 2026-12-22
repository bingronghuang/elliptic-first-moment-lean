import EllipticFirstMoment.PowerfulRowSeries
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# The row tail over complete heads, including the primes two and three

An actual head has squarefreePart equal to one. Its small prime part is
exactly a power of two times a power of three. Two geometric series and
the proved powerful row series yield the tail with the original head
variable and the square base of its powerful part.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem smallPrimePart_eq_two_pow_mul_three_pow (n : ℕ) :
    smallPrimePart n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
  apply Nat.eq_of_factorization_eq (smallPrimePart_pos n).ne' (by positivity)
  intro p
  rw [smallPrimePart, primeFactorPart_factorization,
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h2 : p = 2
  · subst p
    simp
  by_cases h3 : p = 3
  · subst p
    simp
  simp [h2, h3, Ne.symm h2, Ne.symm h3]

theorem head_two_three_powerful_decomposition {n : ℕ}
    (hn : 0 < n) (hr : squarefreePart n = 1) :
    2 ^ n.factorization 2 * 3 ^ n.factorization 3 * powerfulPart n = n := by
  have h := powerful_index_decomposition hn
  rwa [hr, mul_one, smallPrimePart_eq_two_pow_mul_three_pow] at h

noncomputable def headRowSeriesWeight (η : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (η - 1 / 2) / (squarePrimeBase (powerfulPart n) : ℝ)

theorem headRowSeriesWeight_nonneg (η : ℝ) (n : ℕ) :
    0 ≤ headRowSeriesWeight η n := by
  unfold headRowSeriesWeight
  positivity

theorem headRowSeriesWeight_eq_sqrt {n : ℕ} (hn : 0 < n) (η : ℝ) :
    headRowSeriesWeight η n =
      (n : ℝ) ^ η / (Real.sqrt n * (squarePrimeBase (powerfulPart n) : ℝ)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold headRowSeriesWeight
  rw [Real.rpow_sub hnR, ← Real.sqrt_eq_rpow]
  ring

theorem headRowSeriesWeight_decomposition {n : ℕ}
    (hn : 0 < n) (hr : squarefreePart n = 1) (η : ℝ) :
    headRowSeriesWeight η n =
      (((2 : ℝ) ^ (η - 1 / 2)) ^ n.factorization 2 *
        ((3 : ℝ) ^ (η - 1 / 2)) ^ n.factorization 3) *
          powerfulRowSeriesWeight η (powerfulPart n) := by
  have he : (n : ℝ) = (2 : ℝ) ^ n.factorization 2 *
      (3 : ℝ) ^ n.factorization 3 * (powerfulPart n : ℝ) := by
    exact_mod_cast (head_two_three_powerful_decomposition hn hr).symm
  unfold headRowSeriesWeight powerfulRowSeriesWeight
  rw [he, Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3),
    mul_comm (n.factorization 2 : ℝ) (η - 1 / 2),
    mul_comm (n.factorization 3 : ℝ) (η - 1 / 2),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem headRowSeriesWeight_mul_rpow {n : ℕ} (hn : 0 < n) (η ε : ℝ) :
    (n : ℝ) ^ ε * headRowSeriesWeight η n = headRowSeriesWeight (η + ε) n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold headRowSeriesWeight
  rw [← mul_div_assoc, ← Real.rpow_add hnR]
  congr 1
  congr 1
  ring

theorem headRowSeriesWeight_summable {η : ℝ} (hη : η < 1 / 6) :
    Summable (fun n : {n : ℕ // 0 < n ∧ squarefreePart n = 1} =>
      headRowSeriesWeight η n.val) := by
  have h2 : Summable (fun a : ℕ => ((2 : ℝ) ^ (η - 1 / 2)) ^ a) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h3 : Summable (fun b : ℕ => ((3 : ℝ) ^ (η - 1 / 2)) ^ b) :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h23 : Summable (fun ab : ℕ × ℕ =>
      ((2 : ℝ) ^ (η - 1 / 2)) ^ ab.1 * ((3 : ℝ) ^ (η - 1 / 2)) ^ ab.2) :=
    h2.mul_of_nonneg h3 (fun _ => by positivity) (fun _ => by positivity)
  have hsum : Summable (fun z : (ℕ × ℕ) × {s : ℕ // Powerful s} =>
      (((2 : ℝ) ^ (η - 1 / 2)) ^ z.1.1 *
        ((3 : ℝ) ^ (η - 1 / 2)) ^ z.1.2) * powerfulRowSeriesWeight η z.2.val) :=
    h23.mul_of_nonneg (powerfulRowSeriesWeight_summable hη)
      (fun _ => by positivity) (fun _ => powerfulRowSeriesWeight_nonneg _ _)
  let f (n : {n : ℕ // 0 < n ∧ squarefreePart n = 1}) :
      (ℕ × ℕ) × {s : ℕ // Powerful s} :=
    ((n.val.factorization 2, n.val.factorization 3),
      ⟨powerfulPart n.val, powerfulPart_powerful n.val⟩)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have he := congrArg (fun z : (ℕ × ℕ) × {s : ℕ // Powerful s} =>
      2 ^ z.1.1 * 3 ^ z.1.2 * z.2.val) hab
    simpa only [f, head_two_three_powerful_decomposition a.property.1 a.property.2,
      head_two_three_powerful_decomposition b.property.1 b.property.2] using he
  apply (hsum.comp_injective hf).congr
  intro n
  exact (headRowSeriesWeight_decomposition n.property.1 n.property.2 η).symm

theorem headRowSeriesWeight_divisor_summable (k : ℕ) {η : ℝ} (hη : η < 1 / 6) :
    Summable (fun n : {n : ℕ // 0 < n ∧ squarefreePart n = 1} =>
      (n.val.divisors.card : ℝ) ^ k * headRowSeriesWeight η n.val) := by
  let ε := (1 / 6 - η) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hηε : η + ε < 1 / 6 := by dsimp [ε]; linarith
  obtain ⟨C, hC, hbound⟩ := card_divisors_pow_subpolynomial k hε
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (headRowSeriesWeight_nonneg _ _)) _
    ((headRowSeriesWeight_summable hηε).mul_left C)
  intro n
  calc
    (n.val.divisors.card : ℝ) ^ k * headRowSeriesWeight η n.val ≤
        (C * (n.val : ℝ) ^ ε) * headRowSeriesWeight η n.val :=
      mul_le_mul_of_nonneg_right (hbound n.val n.property.1)
        (headRowSeriesWeight_nonneg _ _)
    _ = C * headRowSeriesWeight (η + ε) n.val := by
      rw [mul_assoc, headRowSeriesWeight_mul_rpow n.property.1]

theorem headRowSeriesWeight_divisor_uniform_nat_sum (k : ℕ) {η : ℝ}
    (hη : η < 1 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * headRowSeriesWeight η n) ≤ C := by
  let G (n : {n : ℕ // 0 < n ∧ squarefreePart n = 1}) :=
    (n.val.divisors.card : ℝ) ^ k * headRowSeriesWeight η n.val
  have hG (n : {n : ℕ // 0 < n ∧ squarefreePart n = 1}) : 0 ≤ G n :=
    mul_nonneg (by positivity) (headRowSeriesWeight_nonneg _ _)
  have hsum : Summable G := headRowSeriesWeight_divisor_summable k hη
  have htotal : 0 ≤ ∑' n, G n := tsum_nonneg hG
  refine ⟨1 + ∑' n, G n, by linarith, ?_⟩
  intro s hs
  let f : {n // n ∈ s} ↪ {n : ℕ // 0 < n ∧ squarefreePart n = 1} :=
    ⟨fun n => ⟨n.val, hs n.val n.property⟩, by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun x : {n : ℕ // 0 < n ∧ squarefreePart n = 1} => x.val) h⟩
  have h := hsum.sum_le_tsum (s.attach.map f) (fun n _ => hG n)
  rw [Finset.sum_map] at h
  change (∑ n ∈ s.attach,
    (n.val.divisors.card : ℝ) ^ k * headRowSeriesWeight η n.val) ≤ _ at h
  rw [Finset.sum_attach s (fun n : ℕ =>
    (n.divisors.card : ℝ) ^ k * headRowSeriesWeight η n)] at h
  linarith

theorem headRowSeriesWeight_tail_rankin {η δ : ℝ} (hδ : 0 ≤ δ)
    {S : ℝ} (hS : 0 < S) {n : ℕ} (hn : 0 < n) (hSn : S ≤ (n : ℝ)) :
    headRowSeriesWeight η n ≤ S ^ (-δ) * headRowSeriesWeight (η + δ) n := by
  have he : headRowSeriesWeight η n =
      (n : ℝ) ^ (-δ) * headRowSeriesWeight (η + δ) n := by
    rw [headRowSeriesWeight_mul_rpow hn]
    congr 1
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hS hSn (neg_nonpos.mpr hδ))
    (headRowSeriesWeight_nonneg _ _)

theorem headRowSeriesWeight_divisor_tail_bound (k : ℕ) {η δ : ℝ}
    (hδ : 0 ≤ δ) (hηδ : η + δ < 1 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ S ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * headRowSeriesWeight η n) ≤
        C * S ^ (-δ) := by
  obtain ⟨C, hC, hbound⟩ := headRowSeriesWeight_divisor_uniform_nat_sum k hηδ
  refine ⟨C, hC, ?_⟩
  intro S hS s hs
  calc
    (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * headRowSeriesWeight η n) ≤
        ∑ n ∈ s, S ^ (-δ) *
          ((n.divisors.card : ℝ) ^ k * headRowSeriesWeight (η + δ) n) := by
      apply Finset.sum_le_sum
      intro n hn
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left
        (headRowSeriesWeight_tail_rankin hδ hS (hs n hn).1 (hs n hn).2.2)
        (by positivity : 0 ≤ (n.divisors.card : ℝ) ^ k)
    _ = S ^ (-δ) * ∑ n ∈ s,
        (n.divisors.card : ℝ) ^ k * headRowSeriesWeight (η + δ) n :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ S ^ (-δ) * C := mul_le_mul_of_nonneg_left
      (hbound s (fun n hn => ⟨(hs n hn).1, (hs n hn).2.1⟩))
      (Real.rpow_nonneg hS.le _)
    _ = C * S ^ (-δ) := mul_comm _ _

theorem head_divisor_sqrt_squareBase_tail_bound (k : ℕ) {η δ : ℝ}
    (hδ : 0 ≤ δ) (hηδ : η + δ < 1 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ squarefreePart n = 1 ∧ S ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * (n : ℝ) ^ η /
        (Real.sqrt n * (squarePrimeBase (powerfulPart n) : ℝ))) ≤ C * S ^ (-δ) := by
  obtain ⟨C, hC, hbound⟩ := headRowSeriesWeight_divisor_tail_bound k hδ hηδ
  refine ⟨C, hC, ?_⟩
  intro S hS s hs
  calc
    _ = ∑ n ∈ s, (n.divisors.card : ℝ) ^ k * headRowSeriesWeight η n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [headRowSeriesWeight_eq_sqrt (hs n hn).1]
      ring
    _ ≤ C * S ^ (-δ) := hbound S hS s hs

#print axioms smallPrimePart_eq_two_pow_mul_three_pow
#print axioms head_two_three_powerful_decomposition
#print axioms headRowSeriesWeight
#print axioms headRowSeriesWeight_nonneg
#print axioms headRowSeriesWeight_eq_sqrt
#print axioms headRowSeriesWeight_decomposition
#print axioms headRowSeriesWeight_mul_rpow
#print axioms headRowSeriesWeight_summable
#print axioms headRowSeriesWeight_divisor_summable
#print axioms headRowSeriesWeight_divisor_uniform_nat_sum
#print axioms headRowSeriesWeight_tail_rankin
#print axioms headRowSeriesWeight_divisor_tail_bound
#print axioms head_divisor_sqrt_squareBase_tail_bound

end EllipticFirstMoment
