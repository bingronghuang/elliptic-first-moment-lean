import EllipticFirstMoment.LogSmallConductorParameters
import EllipticFirstMoment.LogUpperLoss
import EllipticFirstMoment.HeightExponentialTruncation

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace EllipticFirstMoment

theorem log_dual_length_identity {H v K D : ℝ} (hH : 0 < H) :
    (K * H * D ^ 2 / H ^ (2 / 3 + 1 / 1000 : ℝ)) / v ^ 10 =
      K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / v ^ 10 := by
  have hp : H / H ^ (2 / 3 + 1 / 1000 : ℝ) = H ^ (1 / 3 - 1 / 1000 : ℝ) := by
    calc
      _ = H ^ (1 : ℝ) / H ^ (2 / 3 + 1 / 1000 : ℝ) := by rw [Real.rpow_one]
      _ = H ^ (1 - (2 / 3 + 1 / 1000) : ℝ) := (Real.rpow_sub hH _ _).symm
      _ = _ := by congr 1; norm_num
  calc
    _ = K * (H / H ^ (2 / 3 + 1 / 1000 : ℝ)) * D ^ 2 / v ^ 10 := by ring
    _ = _ := by rw [hp]

/-- The individual short second moment on all nonnegligible scales.
The twist size is allowed to grow with H; its logarithmic choices satisfy
the displayed small-power bound. No upper bound on v is imposed here. -/
theorem log_individual_choice_bounds (K : ℝ) (hK : 0 < K) :
    ∃ C H₀ : ℝ, 0 < C ∧ 2 ≤ H₀ ∧ ∀ H D : ℝ, H₀ ≤ H →
      1 ≤ D → D ≤ H ^ (1 / 100000000 : ℝ) →
      ∀ v : ℕ, 0 < v →
      let Y := H / (v : ℝ) ^ 12
      let V := K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10
      let R := max 2 (V * H ^ (1 / 4000 : ℝ))
      2 ≤ Y → 1 ≤ V * H ^ (1 / 4000 : ℝ) →
      2 ≤ R ∧ V ≤ (2 * H) ^ (2 : ℝ) ∧
      ((1 + Real.log (Real.log (2 * H))) *
        Real.sqrt (Real.log (⌊R⌋₊ : ℝ) + (Y * (⌊R⌋₊ : ℝ)) ^ (1 / 100000 : ℝ) *
          CovarianceFamily.heightShape Y (⌊R⌋₊ : ℝ)) +
        (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V)) ≤ C * logUpperLoss H := by
  obtain ⟨Cₜ, hCₜ, htail⟩ := height_exponential_tail_arbitrary_power
    (B := 2) (ξ := 1 / 4000) (A := 0) (by norm_num) (by norm_num)
  let A : ℝ := 2 * K
  let E : ℝ := A + A ^ 2 + A ^ 3
  have hA : 0 < A := by dsimp only [A]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨Real.sqrt (2 + E) + Cₜ, max 2 A, by positivity, le_max_left _ _, ?_⟩
  intro H D hH hD hDH v hv
  dsimp only
  intro hY hVR
  let Y := H / (v : ℝ) ^ 12
  let V := K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / (v : ℝ) ^ 10
  let R := max 2 (V * H ^ (1 / 4000 : ℝ))
  change 1 ≤ V * H ^ (1 / 4000 : ℝ) at hVR
  let a : ℝ := 1 / 3 - 1 / 1000 + 2 / 100000000 + 1 / 4000
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hAH : A ≤ H := (le_max_right _ _).trans hH
  have hKH : K ≤ H := (by dsimp only [A]; linarith : K ≤ A).trans hAH
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hDpos : 0 < D := by linarith
  have hVpos : 0 < V := by dsimp only [V]; positivity
  have hR2 : 2 ≤ R := le_max_left _ _
  have hD2 : D ^ 2 ≤ H ^ (2 / 100000000 : ℝ) := by
    calc
      _ ≤ (H ^ (1 / 100000000 : ℝ)) ^ 2 := pow_le_pow_left₀ hDpos.le hDH 2
      _ = _ := by rw [← Real.rpow_mul_natCast hHpos.le]; norm_num
  have hcut : V * H ^ (1 / 4000 : ℝ) ≤ K * H ^ a / (v : ℝ) ^ 10 := by
    calc
      _ ≤ (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * H ^ (2 / 100000000 : ℝ) /
          (v : ℝ) ^ 10) * H ^ (1 / 4000 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD2 (by positivity))
            (by positivity)) (by positivity)
      _ = _ := by dsimp only [a]; simp only [Real.rpow_add hHpos]; ring
  have hRlength : R ≤ A * H ^ a / (v : ℝ) ^ 10 := by
    have hRtwice : R ≤ 2 * (V * H ^ (1 / 4000 : ℝ)) := by
      apply max_le
      · linarith only [hVR]
      · have hp : 0 ≤ V * H ^ (1 / 4000 : ℝ) := by positivity
        linarith
    exact hRtwice.trans ((mul_le_mul_of_nonneg_left hcut (by norm_num)).trans_eq
      (by dsimp only [A]; ring))
  have hRpoly : R ≤ H ^ (2 : ℝ) := by
    calc
      _ ≤ A * H ^ a / (v : ℝ) ^ 10 := hRlength
      _ ≤ A * H ^ a := div_le_self (by positivity) (one_le_pow₀ hv1)
      _ ≤ H * H ^ (1 : ℝ) := mul_le_mul hAH
        (Real.rpow_le_rpow_of_exponent_le hH1 (by dsimp only [a]; norm_num))
        (by positivity) hHpos.le
      _ = _ := by rw [Real.rpow_one, Real.rpow_ofNat, pow_two]
  have hVpoly0 : V ≤ H ^ (2 : ℝ) := by
    calc
      V ≤ V * H ^ (1 / 4000 : ℝ) := le_mul_of_one_le_right hVpos.le
        (Real.one_le_rpow hH1 (by norm_num))
      _ ≤ R := le_max_right _ _
      _ ≤ _ := hRpoly
  have hVpoly : V ≤ (2 * H) ^ (2 : ℝ) := hVpoly0.trans
    (Real.rpow_le_rpow hHpos.le (by linarith) (by norm_num))
  have hN : 2 ≤ ⌊R⌋₊ := Nat.le_floor hR2
  have hNpos : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast (show 0 < ⌊R⌋₊ by omega)
  have hNR : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hproduct : Y * 1 * (⌊R⌋₊ : ℝ) ≤ 1 * H ^ 3 := by
    have hYH : Y ≤ H := div_le_self hHpos.le (one_le_pow₀ hv1)
    have hh := mul_le_mul hYH (hNR.trans hRpoly) (Nat.cast_nonneg _) hHpos.le
    simpa only [mul_one, one_mul, Real.rpow_ofNat, pow_succ, mul_comm] using hh
  have herr : (Y * (⌊R⌋₊ : ℝ)) ^ (1 / 100000 : ℝ) *
      CovarianceFamily.heightShape Y (⌊R⌋₊ : ℝ) ≤ E := by
    have hh := log_small_covariance_error_bound hH1 hv1 hA.le (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg ⌊R⌋₊)
      (Real.one_le_rpow hH1 (by norm_num)) (hNR.trans hRlength) hproduct
    have hpow : H ^ (-(1 / 2000 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hH1 (by norm_num)
    have hh' : (Y * (⌊R⌋₊ : ℝ)) ^ (1 / 100000 : ℝ) *
        CovarianceFamily.heightShape Y (⌊R⌋₊ : ℝ) ≤ E * H ^ (-(1 / 2000 : ℝ)) := by
      simpa only [Y, E, mul_one, one_mul, one_pow, Real.one_rpow] using hh
    exact hh'.trans ((mul_le_mul_of_nonneg_left hpow hE).trans_eq (mul_one _))
  have hlog : Real.log (⌊R⌋₊ : ℝ) ≤ 2 * Real.log (2 * H) := by
    calc
      _ ≤ Real.log (H ^ (2 : ℝ)) := Real.log_le_log hNpos (hNR.trans hRpoly)
      _ = 2 * Real.log H := Real.log_rpow hHpos _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log hHpos (by linarith)) (by norm_num)
  have hlog1 := logUpper_log_ge_one hH2
  have hbracket : Real.log (⌊R⌋₊ : ℝ) +
      (Y * (⌊R⌋₊ : ℝ)) ^ (1 / 100000 : ℝ) * CovarianceFamily.heightShape Y ⌊R⌋₊ ≤
      (2 + E) * Real.log (2 * H) := by
    have hh := mul_le_mul_of_nonneg_left hlog1 hE
    nlinarith [add_le_add hlog herr]
  have hsqrt := Real.sqrt_le_sqrt hbracket
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 + E)] at hsqrt
  have hJ : 0 ≤ 1 + Real.log (Real.log (2 * H)) :=
    add_nonneg zero_le_one (Real.log_nonneg hlog1)
  have ht : (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V) ≤ Cₜ := by
    simpa only [neg_zero, Real.rpow_zero, mul_one, Real.rpow_ofNat] using
      htail H hH1 V R hVpos hVpoly0 (le_max_right 2 _)
  refine ⟨hR2, hVpoly, ?_⟩
  calc
    _ ≤ (1 + Real.log (Real.log (2 * H))) *
        (Real.sqrt (2 + E) * Real.sqrt (Real.log (2 * H))) + Cₜ :=
      add_le_add (mul_le_mul_of_nonneg_left hsqrt hJ) ht
    _ = Real.sqrt (2 + E) * logUpperLoss H + Cₜ := by unfold logUpperLoss; ring
    _ ≤ Real.sqrt (2 + E) * logUpperLoss H + Cₜ * logUpperLoss H :=
      add_le_add le_rfl (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (logUpperLoss_ge_one hH2) hCₜ.le)
    _ = _ := by ring

#print axioms log_dual_length_identity
#print axioms log_individual_choice_bounds

end EllipticFirstMoment
