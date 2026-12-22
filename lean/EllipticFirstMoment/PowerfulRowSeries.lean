import EllipticFirstMoment.CubefullSeries

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# The powerful tail arising from the actual row average

For `s = m²t`, where `m` is the product of primes of exact exponent two,
the row average has weight `s^(η-1/2)/m`. Its series converges for
`η < 1/6`. The proof uses the actual square/cubefull decomposition,
the cubefull series and an ordinary p-series. Fixed divisor powers
are absorbed before applying Rankin's argument to arbitrary finite tails.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def powerfulRowSeriesWeight (η : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (η - 1 / 2) / (squarePrimeBase n : ℝ)

theorem powerfulRowSeriesWeight_nonneg (η : ℝ) (n : ℕ) :
    0 ≤ powerfulRowSeriesWeight η n := by
  unfold powerfulRowSeriesWeight
  positivity

theorem powerfulRowSeriesWeight_eq_sqrt {n : ℕ} (hn : 0 < n) (η : ℝ) :
    powerfulRowSeriesWeight η n =
      (n : ℝ) ^ η / (Real.sqrt n * (squarePrimeBase n : ℝ)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold powerfulRowSeriesWeight
  rw [Real.rpow_sub hnR, ← Real.sqrt_eq_rpow]
  ring

theorem powerfulRowSeriesWeight_decomposition {n : ℕ} (hn : Powerful n) (η : ℝ) :
    powerfulRowSeriesWeight η n =
      (squarePrimeBase n : ℝ) ^ (2 * η - 2) *
        (cubeFullPart n : ℝ) ^ (η - 1 / 2) := by
  have hm : (0 : ℝ) < squarePrimeBase n := Nat.cast_pos.mpr (squarePrimeBase_pos n)
  have ht : (0 : ℝ) < cubeFullPart n := Nat.cast_pos.mpr (cubeFullPart_pos n)
  have he : (n : ℝ) = (squarePrimeBase n : ℝ) ^ 2 * (cubeFullPart n : ℝ) := by
    exact_mod_cast hn.squarePrimeBase_sq_mul_cubeFullPart.symm
  unfold powerfulRowSeriesWeight
  rw [he, Real.mul_rpow (by positivity) ht.le,
    ← Real.rpow_natCast_mul hm.le,
    show 2 * η - 2 = 2 * (η - 1 / 2) - 1 by ring,
    Real.rpow_sub_one hm.ne']
  ring

theorem powerfulRowSeriesWeight_mul_rpow {n : ℕ} (hn : 0 < n) (η ε : ℝ) :
    (n : ℝ) ^ ε * powerfulRowSeriesWeight η n =
      powerfulRowSeriesWeight (η + ε) n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold powerfulRowSeriesWeight
  rw [← mul_div_assoc, ← Real.rpow_add hnR]
  congr 1
  congr 1
  ring

theorem powerfulRowSeriesWeight_summable {η : ℝ} (hη : η < 1 / 6) :
    Summable (fun n : {n : ℕ // Powerful n} => powerfulRowSeriesWeight η n.val) := by
  have hm : 2 * η - 2 < -1 := by linarith
  have ht : (1 / 3 : ℝ) < 1 / 2 - η := by linarith
  have htSum : Summable (fun t : {t : ℕ // Cubefull t} =>
      (t.val : ℝ) ^ (η - 1 / 2)) := by
    simpa only [show -(1 / 2 - η) = η - 1 / 2 by ring] using
      (cubefull_rpow_summable ht)
  have hsum : Summable (fun mt : ℕ × {t : ℕ // Cubefull t} =>
      (mt.1 : ℝ) ^ (2 * η - 2) * (mt.2.val : ℝ) ^ (η - 1 / 2)) :=
    (Real.summable_nat_rpow.mpr hm).mul_of_nonneg htSum
      (fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
      (fun t => Real.rpow_nonneg (Nat.cast_nonneg t.val) _)
  let f (n : {n : ℕ // Powerful n}) : ℕ × {t : ℕ // Cubefull t} :=
    (squarePrimeBase n.val, ⟨cubeFullPart n.val, cubeFullPart_cubefull n.val⟩)
  have hf : Function.Injective f := by
    intro a b hab
    apply powerfulSquareCubeParameters_injective
    exact congrArg (fun mt : ℕ × {t : ℕ // Cubefull t} => (mt.1, mt.2.val)) hab
  apply (hsum.comp_injective hf).congr
  intro n
  exact (powerfulRowSeriesWeight_decomposition n.property η).symm

theorem powerfulRowSeriesWeight_divisor_summable (k : ℕ) {η : ℝ}
    (hη : η < 1 / 6) :
    Summable (fun n : {n : ℕ // Powerful n} =>
      (n.val.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight η n.val) := by
  let ε := (1 / 6 - η) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hηε : η + ε < 1 / 6 := by dsimp [ε]; linarith
  obtain ⟨C, hC, hbound⟩ := card_divisors_pow_subpolynomial k hε
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (powerfulRowSeriesWeight_nonneg _ _)) _
    ((powerfulRowSeriesWeight_summable hηε).mul_left C)
  intro n
  calc
    (n.val.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight η n.val ≤
        (C * (n.val : ℝ) ^ ε) * powerfulRowSeriesWeight η n.val :=
      mul_le_mul_of_nonneg_right (hbound n.val n.property.1)
        (powerfulRowSeriesWeight_nonneg _ _)
    _ = C * powerfulRowSeriesWeight (η + ε) n.val := by
      rw [mul_assoc, powerfulRowSeriesWeight_mul_rpow n.property.1]

theorem powerfulRowSeriesWeight_divisor_uniform_nat_sum (k : ℕ) {η : ℝ}
    (hη : η < 1 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, (∀ n ∈ s, Powerful n) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight η n) ≤ C := by
  let G (n : {n : ℕ // Powerful n}) :=
    (n.val.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight η n.val
  have hG (n : {n : ℕ // Powerful n}) : 0 ≤ G n :=
    mul_nonneg (by positivity) (powerfulRowSeriesWeight_nonneg _ _)
  have hsum : Summable G := powerfulRowSeriesWeight_divisor_summable k hη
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
  change (∑ n ∈ s.attach,
    (n.val.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight η n.val) ≤ _ at h
  rw [Finset.sum_attach s (fun n : ℕ =>
    (n.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight η n)] at h
  linarith

theorem powerfulRowSeriesWeight_tail_rankin {η δ : ℝ} (hδ : 0 ≤ δ)
    {S : ℝ} (hS : 0 < S) {n : ℕ} (hn : 0 < n) (hSn : S ≤ (n : ℝ)) :
    powerfulRowSeriesWeight η n ≤ S ^ (-δ) * powerfulRowSeriesWeight (η + δ) n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : powerfulRowSeriesWeight η n =
      (n : ℝ) ^ (-δ) * powerfulRowSeriesWeight (η + δ) n := by
    rw [powerfulRowSeriesWeight_mul_rpow hn]
    congr 1
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hS hSn (neg_nonpos.mpr hδ))
    (powerfulRowSeriesWeight_nonneg _ _)

theorem powerfulRowSeriesWeight_divisor_tail_bound (k : ℕ) {η δ : ℝ}
    (hδ : 0 ≤ δ) (hηδ : η + δ < 1 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, Powerful n ∧ S ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight η n) ≤
        C * S ^ (-δ) := by
  obtain ⟨C, hC, hbound⟩ := powerfulRowSeriesWeight_divisor_uniform_nat_sum k hηδ
  refine ⟨C, hC, ?_⟩
  intro S hS s hs
  calc
    (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight η n) ≤
        ∑ n ∈ s, S ^ (-δ) *
          ((n.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight (η + δ) n) := by
      apply Finset.sum_le_sum
      intro n hn
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left
        (powerfulRowSeriesWeight_tail_rankin hδ hS (hs n hn).1.1 (hs n hn).2)
        (by positivity : 0 ≤ (n.divisors.card : ℝ) ^ k)
    _ = S ^ (-δ) * ∑ n ∈ s,
        (n.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight (η + δ) n :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ S ^ (-δ) * C := mul_le_mul_of_nonneg_left
      (hbound s (fun n hn => (hs n hn).1)) (Real.rpow_nonneg hS.le _)
    _ = C * S ^ (-δ) := mul_comm _ _

theorem powerful_divisor_sqrt_squareBase_tail_bound (k : ℕ) {η δ : ℝ}
    (hδ : 0 ≤ δ) (hηδ : η + δ < 1 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ s : Finset ℕ,
      (∀ n ∈ s, Powerful n ∧ S ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ k * (n : ℝ) ^ η /
        (Real.sqrt n * (squarePrimeBase n : ℝ))) ≤ C * S ^ (-δ) := by
  obtain ⟨C, hC, hbound⟩ := powerfulRowSeriesWeight_divisor_tail_bound k hδ hηδ
  refine ⟨C, hC, ?_⟩
  intro S hS s hs
  calc
    _ = ∑ n ∈ s, (n.divisors.card : ℝ) ^ k * powerfulRowSeriesWeight η n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [powerfulRowSeriesWeight_eq_sqrt (hs n hn).1.1]
      ring
    _ ≤ C * S ^ (-δ) := hbound S hS s hs

#print axioms powerfulRowSeriesWeight
#print axioms powerfulRowSeriesWeight_nonneg
#print axioms powerfulRowSeriesWeight_eq_sqrt
#print axioms powerfulRowSeriesWeight_decomposition
#print axioms powerfulRowSeriesWeight_mul_rpow
#print axioms powerfulRowSeriesWeight_summable
#print axioms powerfulRowSeriesWeight_divisor_summable
#print axioms powerfulRowSeriesWeight_divisor_uniform_nat_sum
#print axioms powerfulRowSeriesWeight_tail_rankin
#print axioms powerfulRowSeriesWeight_divisor_tail_bound
#print axioms powerful_divisor_sqrt_squareBase_tail_bound

end EllipticFirstMoment
