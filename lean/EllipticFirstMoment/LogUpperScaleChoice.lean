import EllipticFirstMoment.LogUpperScales
import EllipticFirstMoment.LogUpperLoss
import EllipticFirstMoment.HeightExponentialTruncation

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace EllipticFirstMoment
namespace LogUpperScales

theorem cutoff_identity {X v D : ℝ} (hX : 0 < X) :
    (D * X ^ (1 / 3 - 1 / 1000 : ℝ) / v ^ 10) * X ^ (1 / 4000 : ℝ) =
      D * X ^ (1 / 3 - 3 / 4000 : ℝ) / v ^ 10 := by
  calc
    _ = D * (X ^ (1 / 3 - 1 / 1000 : ℝ) * X ^ (1 / 4000 : ℝ)) / v ^ 10 := by ring
    _ = _ := by rw [← Real.rpow_add hX]; norm_num

/-- The complete numerical upper-bound choice. The small-length and
bounded-height branches are handled separately by the existing kernels. -/
theorem choice_bounds (D : ℝ) (hD : 0 < D) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ v : ℕ, 0 < v →
      let Y := X / (v : ℝ) ^ 12
      let V := D * X ^ (1 / 3 - 1 / 1000 : ℝ) / (v : ℝ) ^ 10
      let R := V * X ^ (1 / 4000 : ℝ)
      2 ≤ Y → 1 < V →
      2 ≤ R ∧ V ≤ (2 * X) ^ (2 : ℝ) ∧
      ((1 + Real.log (Real.log (2 * X))) *
        Real.sqrt (Real.log (⌊R⌋₊ : ℝ) + (Y * (⌊R⌋₊ : ℝ)) ^ (1 / 10000 : ℝ) *
          CovarianceFamily.heightShape Y (⌊R⌋₊ : ℝ)) +
        (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V)) ≤ C * logUpperLoss X := by
  obtain ⟨Cₜ, hCₜ, htail⟩ := height_exponential_tail_arbitrary_power
    (B := 2) (ξ := 1 / 4000) (A := 0) (by norm_num) (by norm_num)
  let E := D ^ (1 / 10000 : ℝ) * (D + D ^ 2 + D ^ 3)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨Real.sqrt (3 + E) + Cₜ, max (max 2 D) ((2 : ℝ) ^ (4000 : ℝ)),
    by positivity, (le_max_left 2 D).trans (le_max_left _ _), ?_⟩
  intro X hX v hv
  dsimp only
  intro hY hV1
  let Y := X / (v : ℝ) ^ 12
  let V := D * X ^ (1 / 3 - 1 / 1000 : ℝ) / (v : ℝ) ^ 10
  let R := V * X ^ (1 / 4000 : ℝ)
  have hX2 : 2 ≤ X := ((le_max_left 2 D).trans (le_max_left _ _)).trans hX
  have hX1 : 1 ≤ X := (by norm_num : (1 : ℝ) ≤ 2).trans hX2
  have hX0 : 0 < X := (by norm_num : (0 : ℝ) < 2).trans_le hX2
  have hX2X : X ≤ 2 * X := by linarith only [hX0]
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hDX : D ≤ X := ((le_max_right 2 D).trans (le_max_left _ _)).trans hX
  have hXlarge : (2 : ℝ) ^ (4000 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hXξ : 2 ≤ X ^ (1 / 4000 : ℝ) := by
    calc
      2 = ((2 : ℝ) ^ (4000 : ℝ)) ^ (1 / 4000 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hXlarge (by norm_num)
  have hV0 : 0 < V := by dsimp [V]; positivity
  have hR2 : 2 ≤ R := by
    calc
      2 ≤ 1 * X ^ (1 / 4000 : ℝ) := by simpa only [one_mul] using hXξ
      _ ≤ R := mul_le_mul_of_nonneg_right hV1.le (by positivity)
  have hVXX : V ≤ X ^ 2 := by
    calc
      V ≤ D * X ^ (1 / 3 - 1 / 1000 : ℝ) :=
        div_le_self (by positivity) (one_le_pow₀ hv1)
      _ ≤ X * X ^ (1 : ℝ) := mul_le_mul hDX
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by positivity) hX0.le
      _ = X ^ 2 := by rw [Real.rpow_one, pow_two]
  have hVpoly : V ≤ (2 * X) ^ (2 : ℝ) := by
    rw [Real.rpow_ofNat]
    exact hVXX.trans (pow_le_pow_left₀ hX0.le hX2X 2)
  have hRpoly : R ≤ X ^ (3 : ℝ) := by
    calc
      R ≤ X ^ 2 * X ^ (1 / 4000 : ℝ) :=
        mul_le_mul_of_nonneg_right hVXX (by positivity)
      _ = X ^ (2 + 1 / 4000 : ℝ) := by rw [Real.rpow_add hX0, Real.rpow_ofNat]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hN : 2 ≤ ⌊R⌋₊ := Nat.le_floor hR2
  have hN0 : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast (show 0 < ⌊R⌋₊ by omega)
  have hNR : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le ((by norm_num : (0 : ℝ) ≤ 2).trans hR2)
  have hlength : (⌊R⌋₊ : ℝ) ≤ D * X ^ (1 / 3 - 3 / 4000 : ℝ) / (v : ℝ) ^ 10 := by
    exact hNR.trans_eq (cutoff_identity hX0)
  have herr : (Y * (⌊R⌋₊ : ℝ)) ^ (1 / 10000 : ℝ) *
      CovarianceFamily.heightShape Y (⌊R⌋₊ : ℝ) ≤ E := by
    exact error_uniform hX1 hv1 hD.le hD.le (Nat.cast_nonneg _) hlength
      (product_le hX1 hv1 hD.le (Nat.cast_nonneg _) hlength)
  have hlog : Real.log (⌊R⌋₊ : ℝ) ≤ 3 * Real.log (2 * X) := by
    calc
      _ ≤ Real.log (X ^ (3 : ℝ)) := Real.log_le_log hN0 (hNR.trans hRpoly)
      _ = 3 * Real.log X := Real.log_rpow hX0 _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.log_le_log hX0 hX2X) (by norm_num)
  have hlog1 := logUpper_log_ge_one hX2
  have hbracket : Real.log (⌊R⌋₊ : ℝ) +
      (Y * (⌊R⌋₊ : ℝ)) ^ (1 / 10000 : ℝ) *
        CovarianceFamily.heightShape Y (⌊R⌋₊ : ℝ) ≤ (3 + E) * Real.log (2 * X) := by
    calc
      _ ≤ 3 * Real.log (2 * X) + E := add_le_add hlog herr
      _ ≤ 3 * Real.log (2 * X) + E * Real.log (2 * X) :=
        add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog1 hE)
      _ = _ := by ring
  have hsqrt := Real.sqrt_le_sqrt hbracket
  rw [Real.sqrt_mul (by positivity : 0 ≤ 3 + E)] at hsqrt
  have hJ : 0 ≤ 1 + Real.log (Real.log (2 * X)) := by
    exact add_nonneg zero_le_one (Real.log_nonneg hlog1)
  have ht : (2 * V) * Real.exp (-R / (2 * V)) * (1 + 2 * V) ≤ Cₜ := by
    simpa only [neg_zero, Real.rpow_zero, mul_one, Real.rpow_ofNat] using
      htail X hX1 V R hV0 (by simpa only [Real.rpow_ofNat] using hVXX) le_rfl
  refine ⟨hR2, hVpoly, ?_⟩
  calc
    _ ≤ (1 + Real.log (Real.log (2 * X))) *
        (Real.sqrt (3 + E) * Real.sqrt (Real.log (2 * X))) + Cₜ :=
      add_le_add (mul_le_mul_of_nonneg_left hsqrt hJ) ht
    _ = Real.sqrt (3 + E) * logUpperLoss X + Cₜ := by unfold logUpperLoss; ring
    _ ≤ Real.sqrt (3 + E) * logUpperLoss X + Cₜ * logUpperLoss X :=
      add_le_add le_rfl (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (logUpperLoss_ge_one hX2) hCₜ.le)
    _ = _ := by ring

#print axioms cutoff_identity
#print axioms choice_bounds

end LogUpperScales
end EllipticFirstMoment
