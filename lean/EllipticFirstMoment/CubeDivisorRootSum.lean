import EllipticFirstMoment.CubeDivisorRoot
import EllipticFirstMoment.DivisorGrowth
import Mathlib.Analysis.PSeries

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The actual g0^{-1/2} branch sum

For each fixed g0=n, every positive g in its fiber divides n^3.
This gives a divisor bound for that actual fiber. A Rankin comparison
with a convergent p-series proves the required J^{1/2+eta} estimate,
without replacing cubeDivisorRoot by an ordinary real cube root.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

/-- The exact divisibility fact needed to count a root fiber. -/
theorem dvd_cubeDivisorRoot_cube {g : ℕ} (hg : 0 < g) :
    g ∣ cubeDivisorRoot g ^ 3 :=
  (dvd_cube_iff_cubeDivisorRoot_dvd hg _).mpr (dvd_refl _)

/-- A finite actual root fiber injects into the positive divisors of n^3. -/
theorem card_cubeDivisorRoot_fiber_le (S : Finset ℕ)
    (hS : ∀ g ∈ S, 0 < g) {n : ℕ} (hn : 0 < n) :
    (S.filter (fun g => cubeDivisorRoot g = n)).card ≤ (n ^ 3).divisors.card := by
  apply Finset.card_le_card
  intro g hg
  obtain ⟨hgS, hroot⟩ := Finset.mem_filter.mp hg
  exact Nat.mem_divisors.mpr ⟨by simpa only [hroot] using dvd_cubeDivisorRoot_cube (hS g hgS),
    (pow_pos hn 3).ne'⟩

/-- The manuscript's lf:g-sum, for every finite family of its actual
positive gcd branches. The constant precedes J and the family. -/
theorem cubeDivisorRoot_sqrt_sum {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J → ∀ S : Finset ℕ,
      (∀ g ∈ S, 0 < g) → (∀ g ∈ S, (cubeDivisorRoot g : ℝ) ≤ J) →
      (∑ g ∈ S, (1 : ℝ) / Real.sqrt (cubeDivisorRoot g)) ≤ C * J ^ (1 / 2 + η) := by
  obtain ⟨C₀, hC₀, hdiv⟩ := card_divisors_subpolynomial (show 0 < η / 6 by positivity)
  let Z := ∑' n : ℕ, (n : ℝ) ^ (-1 - η / 2)
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - η / 2)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hZ : 0 ≤ Z := tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨C₀ * (1 + Z), by positivity, ?_⟩
  intro J hJ S hS hroot
  let N := S.image cubeDivisorRoot
  have hN (n : ℕ) (hn : n ∈ N) : 0 < n ∧ (n : ℝ) ≤ J := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨cubeDivisorRoot_pos g, hroot g hg⟩
  have hfiber (n : ℕ) (hn : n ∈ N) :
      ((S.filter (fun g => cubeDivisorRoot g = n)).card : ℝ) ≤ C₀ * (n : ℝ) ^ (η / 2) := by
    have hcard : ((S.filter (fun g => cubeDivisorRoot g = n)).card : ℝ) ≤
        ((n ^ 3).divisors.card : ℝ) := by
      exact_mod_cast card_cubeDivisorRoot_fiber_le S hS (hN n hn).1
    have hpow : ((n ^ 3 : ℕ) : ℝ) ^ (η / 6) = (n : ℝ) ^ (η / 2) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
      congr 1
      norm_num
      ring
    exact hcard.trans (by simpa only [hpow] using hdiv (n ^ 3) (pow_pos (hN n hn).1 3))
  have hpoint (n : ℕ) (hn : n ∈ N) :
      ((S.filter (fun g => cubeDivisorRoot g = n)).card : ℝ) * (1 / Real.sqrt n) ≤
        C₀ * J ^ (1 / 2 + η) * (n : ℝ) ^ (-1 - η / 2) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hN n hn).1
    have hRankin : (n : ℝ) ^ (η / 2) / Real.sqrt n =
        (n : ℝ) ^ (1 / 2 + η) * (n : ℝ) ^ (-1 - η / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0, ← Real.rpow_add hn0]
      congr 1
      ring
    calc
      _ ≤ (C₀ * (n : ℝ) ^ (η / 2)) * (1 / Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (hfiber n hn) (by positivity)
      _ = C₀ * ((n : ℝ) ^ (η / 2) / Real.sqrt n) := by ring
      _ = C₀ * ((n : ℝ) ^ (1 / 2 + η) * (n : ℝ) ^ (-1 - η / 2)) := by rw [hRankin]
      _ ≤ C₀ * (J ^ (1 / 2 + η) * (n : ℝ) ^ (-1 - η / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hn0.le (hN n hn).2 (by positivity)) (by positivity)) hC₀.le
      _ = _ := by ring
  have hgroup : (∑ g ∈ S, (1 : ℝ) / Real.sqrt (cubeDivisorRoot g)) =
      ∑ n ∈ N, ((S.filter (fun g => cubeDivisorRoot g = n)).card : ℝ) * (1 / Real.sqrt n) := by
    symm
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_fiberwise_of_maps_to' (s := S) (t := N) (g := cubeDivisorRoot)
        (fun g hg => Finset.mem_image.mpr ⟨g, hg, rfl⟩) (fun n => (1 : ℝ) / Real.sqrt n))
  rw [hgroup]
  calc
    _ ≤ ∑ n ∈ N, C₀ * J ^ (1 / 2 + η) * (n : ℝ) ^ (-1 - η / 2) := Finset.sum_le_sum hpoint
    _ = (C₀ * J ^ (1 / 2 + η)) * ∑ n ∈ N, (n : ℝ) ^ (-1 - η / 2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (C₀ * J ^ (1 / 2 + η)) * Z :=
      mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum N (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)) (by positivity)
    _ ≤ _ := by
      have hh : 0 ≤ C₀ * J ^ (1 / 2 + η) := by positivity
      nlinarith

#print axioms dvd_cubeDivisorRoot_cube
#print axioms card_cubeDivisorRoot_fiber_le
#print axioms cubeDivisorRoot_sqrt_sum

end EllipticFirstMoment
