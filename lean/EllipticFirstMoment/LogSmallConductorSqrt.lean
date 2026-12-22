import EllipticFirstMoment.LogSmallConductorCutoff

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace EllipticFirstMoment

/-- The precise complete term survives at the actual common cutoff:
the square-root loss is sqrt(K log(2H)), with K the number of primes. -/
theorem log_small_conductor_cutoff_sqrt {H r K D Ktw : ℝ}
    (hH : 2 ≤ H) (hK : 1 ≤ K) (hKH : 16 * K ≤ H)
    (hr : 1 ≤ r) (hrH : r ≤ H ^ (1 / 100000000 : ℝ))
    (hD : 0 ≤ D) (hDH : D ≤ H ^ (1 / 100000000 : ℝ)) (hKtw : 1 ≤ Ktw) :
    let Y := H / r ^ 12
    let M := 4 * K * H ^ (1 / 3 - 1 / 1000 + 2 / 100000000 + 1 / 4000 : ℝ) / r ^ 10
    let N := ⌈M⌉₊ + 2
    let C := (32 * K) ^ (1 / 100000 : ℝ) * (16 * K + (16 * K) ^ 2 + (16 * K) ^ 3)
    Real.sqrt (Ktw * Real.log (2 * N) +
      (Y * D * N) ^ (1 / 100000 : ℝ) * D ^ 8 * CovarianceFamily.heightShape Y N) ≤
        Real.sqrt (2 + C) * Real.sqrt (Ktw * Real.log (2 * H)) := by
  dsimp only
  let Y : ℝ := H / r ^ 12
  let M : ℝ := 4 * K * H ^ (1 / 3 - 1 / 1000 + 2 / 100000000 + 1 / 4000 : ℝ) / r ^ 10
  let N : ℕ := ⌈M⌉₊ + 2
  let C : ℝ := (32 * K) ^ (1 / 100000 : ℝ) * (16 * K + (16 * K) ^ 2 + (16 * K) ^ 3)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hdata := log_small_conductor_cutoff_data (by linarith : 1 ≤ H) hK hKH hr hrH hD hDH
  change 2 ≤ N ∧ 2 ≤ Y ∧
    (Y * D * N) ^ (1 / 100000 : ℝ) * D ^ 8 * CovarianceFamily.heightShape Y N ≤
      C * H ^ (-(1 / 2000 : ℝ)) ∧ Real.log (2 * N) ≤ 2 * Real.log (2 * H) ∧ _ at hdata
  have hlogpos : 0 < Real.log (2 * H) := Real.log_pos (by linarith)
  have hlogone : 1 ≤ Real.log (2 * H) :=
    (div_le_one hlogpos).mp (covariance_log_line_range hH).2
  have hKlog : 1 ≤ Ktw * Real.log (2 * H) := one_le_mul_of_one_le_of_one_le hKtw hlogone
  have herr : (Y * D * N) ^ (1 / 100000 : ℝ) * D ^ 8 * CovarianceFamily.heightShape Y N ≤
      C * (Ktw * Real.log (2 * H)) := by
    calc
      _ ≤ C * H ^ (-(1 / 2000 : ℝ)) := hdata.2.2.1
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ H) (by norm_num)) hC
      _ ≤ _ := mul_le_mul_of_nonneg_left hKlog hC
  have hmain : Ktw * Real.log (2 * N) ≤ 2 * (Ktw * Real.log (2 * H)) := by
    exact (mul_le_mul_of_nonneg_left hdata.2.2.2.1 (by linarith : 0 ≤ Ktw)).trans_eq (by ring)
  calc
    _ ≤ Real.sqrt ((2 + C) * (Ktw * Real.log (2 * H))) :=
      Real.sqrt_le_sqrt ((add_le_add hmain herr).trans_eq (by ring))
    _ = _ := Real.sqrt_mul (by positivity) _

#print axioms log_small_conductor_cutoff_sqrt

end EllipticFirstMoment
