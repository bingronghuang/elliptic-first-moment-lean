import EllipticFirstMoment.LogSmallConductorParameters
import EllipticFirstMoment.ActualSmallConductorSummation

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-! A common natural cutoff for the logarithmic small-scaling branch.
The cutoff may be longer than the actual exponential length; its
completion error still saves a fixed power. This source awaits compilation. -/

namespace EllipticFirstMoment

theorem log_small_conductor_cutoff_data {H r K D : ℝ}
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hKH : 16 * K ≤ H)
    (hr : 1 ≤ r) (hrH : r ≤ H ^ (1 / 100000000 : ℝ))
    (hD : 0 ≤ D) (hDH : D ≤ H ^ (1 / 100000000 : ℝ)) :
    let Y := H / r ^ 12
    let M := 4 * K * H ^ (1 / 3 - 1 / 1000 + 2 / 100000000 + 1 / 4000 : ℝ) / r ^ 10
    let N := ⌈M⌉₊ + 2
    let L := ((K * H / H ^ (2 / 3 + 1 / 1000 : ℝ)) / r ^ 10) * (2 * D) ^ 2
    2 ≤ N ∧ 2 ≤ Y ∧
      (Y * D * N) ^ (1 / 100000 : ℝ) * D ^ 8 * CovarianceFamily.heightShape Y N ≤
        ((32 * K) ^ (1 / 100000 : ℝ) * (16 * K + (16 * K) ^ 2 + (16 * K) ^ 3)) *
          H ^ (-(1 / 2000 : ℝ)) ∧
      Real.log (2 * N) ≤ 2 * Real.log (2 * H) ∧
      L * H ^ (1 / 4000 : ℝ) ≤ (N : ℝ) ∧ L ≤ H ^ (2 : ℕ) := by
  dsimp only
  let a : ℝ := 1 / 3 - 1 / 1000 + 2 / 100000000 + 1 / 4000
  let Y : ℝ := H / r ^ 12
  let M : ℝ := 4 * K * H ^ a / r ^ 10
  let N : ℕ := ⌈M⌉₊ + 2
  let L : ℝ := ((K * H / H ^ (2 / 3 + 1 / 1000 : ℝ)) / r ^ 10) * (2 * D) ^ 2
  have hHpos := zero_lt_one.trans_le hH
  have hrpos := zero_lt_one.trans_le hr
  have hKpos := zero_lt_one.trans_le hK
  have hcut := small_conductor_natural_cutoff_spec hH hK (by linarith) hr hrH le_rfl
    (by positivity : 0 ≤ 2 * D) (mul_le_mul_of_nonneg_left hDH (by norm_num : (0 : ℝ) ≤ 2))
  have heq : (2 : ℝ) * (1 / 100000000) = 2 / 100000000 := by ring
  simp only [heq] at hcut
  change 2 ≤ N ∧ (N : ℝ) ≤ 16 * K * H ^ a / r ^ 10 ∧
    L * H ^ (1 / 4000 : ℝ) ≤ (N : ℝ) ∧ L ≤ H ^ (2 : ℕ) ∧
    Y * (2 * D) * N ≤ 32 * K * H ^ (3 : ℕ) at hcut
  have hY2 : 2 ≤ Y := small_scaling_height_ge_two (by linarith) hr hrH le_rfl
  have hprod : Y * D * N ≤ 32 * K * H ^ (3 : ℕ) := by
    calc
      _ ≤ Y * (2 * D) * N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : D ≤ 2 * D) (by positivity)) (Nat.cast_nonneg N)
      _ ≤ _ := hcut.2.2.2.2
  have herr := log_small_covariance_error_bound hH hr
    (by positivity : 0 ≤ 16 * K) (by positivity : 0 ≤ 32 * K) hD (Nat.cast_nonneg N)
    hDH hcut.2.1 hprod
  have hNbound : (N : ℝ) ≤ H ^ 2 := by
    calc
      _ ≤ 16 * K * H ^ a / r ^ 10 := hcut.2.1
      _ ≤ 16 * K * H ^ a := div_le_self (by positivity) (one_le_pow₀ hr)
      _ ≤ 16 * K * H := mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hH (by dsimp only [a]; norm_num : a ≤ 1))
        (by positivity)
      _ ≤ H * H := mul_le_mul_of_nonneg_right hKH hHpos.le
      _ = _ := (pow_two H).symm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2N : 2 * (N : ℝ) ≤ (2 * H) ^ 2 := by
    nlinarith only [hNbound, sq_nonneg H]
  have hlog : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (2 * H) := by
    have h := Real.log_le_log (by positivity : 0 < 2 * (N : ℝ)) h2N
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  exact ⟨hcut.1, hY2, herr, hlog, hcut.2.2.1, hcut.2.2.2.1⟩

#print axioms log_small_conductor_cutoff_data

end EllipticFirstMoment
