import EllipticFirstMoment.DivisorGrowth
import EllipticFirstMoment.QuadraticUnits

namespace EllipticFirstMoment

/-- A common factor for the real, imaginary, and split norm-equation counts. -/
noncomputable def normEquationLogFactor (H : ℝ) : ℕ :=
  10 + 2 * (⌊(2 * Real.log (57 * H)) / Real.log 2⌋₊ + 1)

theorem normEquationLogFactor_le {H : ℝ} (hH : 1 ≤ H) :
    (normEquationLogFactor H : ℝ) ≤
      (12 + 4 * (Real.log 57 + 1) / Real.log 2) * (1 + Real.log H) := by
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH
  have hlog57 : 0 ≤ Real.log 57 := Real.log_nonneg (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog57H : 0 ≤ Real.log (57 * H) := Real.log_nonneg (by nlinarith)
  have hfloor := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog57H) hlog2.le)
  rw [Real.log_mul (by norm_num) hHpos.ne'] at hfloor
  simp only [normEquationLogFactor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [Real.log_mul (by norm_num) hHpos.ne']
  simp only [div_eq_mul_inv] at hfloor ⊢
  have hbase : 0 ≤ 12 + 4 * Real.log 57 * (Real.log 2)⁻¹ := by positivity
  have hprod := mul_nonneg hbase hlogH
  nlinarith only [hfloor, hprod, inv_nonneg.mpr hlog2.le]

theorem divisors_square_logFactor_subpolynomial {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∀ n : ℕ, 0 < n →
      (n : ℝ) ≤ 108 * H ^ 2 →
      (n.divisors.card : ℝ) ^ 2 * (normEquationLogFactor H : ℝ) ≤ C * H ^ η := by
  have hquarter : 0 < η / 4 := by positivity
  have hhalf : 0 < η / 2 := by positivity
  obtain ⟨C, hC, hdiv⟩ := card_divisors_pow_subpolynomial 2 hquarter
  let L : ℝ := 12 + 4 * (Real.log 57 + 1) / Real.log 2
  have hL : 0 < L := by
    have hlog57 : 0 ≤ Real.log 57 := Real.log_nonneg (by norm_num)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [L]
    positivity
  refine ⟨C * (108 : ℝ) ^ (η / 4) * (L * (1 + (η / 2)⁻¹)), by positivity, ?_⟩
  intro H hH n hn hsize
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hpower : (108 * H ^ 2) ^ (η / 4) =
      (108 : ℝ) ^ (η / 4) * H ^ (η / 2) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg H), ← Real.rpow_natCast_mul hHpos.le]
    congr 1
    congr 1
    ring
  have hdivH : (n.divisors.card : ℝ) ^ 2 ≤
      (C * (108 : ℝ) ^ (η / 4)) * H ^ (η / 2) := by
    calc
      _ ≤ C * (n : ℝ) ^ (η / 4) := hdiv n hn
      _ ≤ C * (108 * H ^ 2) ^ (η / 4) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hsize hquarter.le) hC.le
      _ = _ := by rw [hpower]; ring
  have hlogH : (normEquationLogFactor H : ℝ) ≤
      (L * (1 + (η / 2)⁻¹)) * H ^ (η / 2) := by
    calc
      _ ≤ L * (1 + Real.log H) := normEquationLogFactor_le hH
      _ ≤ L * ((1 + (η / 2)⁻¹) * H ^ (η / 2)) :=
        mul_le_mul_of_nonneg_left (one_add_log_le_rpow hhalf hH) hL.le
      _ = _ := by ring
  calc
    _ ≤ ((C * (108 : ℝ) ^ (η / 4)) * H ^ (η / 2)) *
        ((L * (1 + (η / 2)⁻¹)) * H ^ (η / 2)) :=
      mul_le_mul hdivH hlogH (Nat.cast_nonneg _) (by positivity)
    _ = (C * (108 : ℝ) ^ (η / 4) * (L * (1 + (η / 2)⁻¹))) * H ^ η := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hHpos]
      congr 1
      congr 1
      ring

end EllipticFirstMoment
