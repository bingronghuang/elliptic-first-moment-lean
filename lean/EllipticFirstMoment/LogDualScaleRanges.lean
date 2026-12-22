import EllipticFirstMoment.LogIndividualParameters

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace EllipticFirstMoment

open Filter

theorem log_dual_constants_eventually (K S : ℝ) (hK : 0 < K) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      K ≤ H ^ (1 / 12 : ℝ) ∧ S / K ≤ H ^ (1 / 8000 : ℝ) := by
  obtain ⟨H₁, h₁⟩ := eventually_atTop.mp
    ((_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually
      (eventually_ge_atTop K))
  obtain ⟨H₂, h₂⟩ := eventually_atTop.mp
    ((_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8000)).eventually
      (eventually_ge_atTop (S / K)))
  refine ⟨max 4 (max H₁ H₂), le_max_left _ _, ?_⟩
  intro H hH
  have hm := (le_max_right _ _).trans hH
  exact ⟨h₁ H ((le_max_left _ _).trans hm), h₂ H ((le_max_right _ _).trans hm)⟩

/-- The nonnegligible exponential cutoff forces the scaled height to
be at least two, uniformly through the whole scaling range. -/
theorem log_nonnegligible_scale_height {H K D r : ℝ}
    (hH : 4 ≤ H) (hK : 0 < K) (hKH : K ≤ H ^ (1 / 12 : ℝ))
    (hD : 0 ≤ D) (hDH : D ≤ H ^ (1 / 100000000 : ℝ)) (hr : 1 ≤ r)
    (hlarge : 1 ≤ (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / r ^ 10) *
      H ^ (1 / 4000 : ℝ)) : 2 ≤ H / r ^ 12 := by
  have hHpos : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hrpos : 0 < r := by linarith
  have hD2 : D ^ 2 ≤ H ^ (2 / 100000000 : ℝ) := by
    calc
      _ ≤ (H ^ (1 / 100000000 : ℝ)) ^ 2 := pow_le_pow_left₀ hD hDH 2
      _ = _ := by rw [← Real.rpow_mul_natCast hHpos.le]; norm_num
  have hnum : K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 * H ^ (1 / 4000 : ℝ) ≤
      H ^ (5 / 12 : ℝ) := by
    calc
      _ ≤ H ^ (1 / 12 : ℝ) * H ^ (1 / 3 - 1 / 1000 : ℝ) *
          H ^ (2 / 100000000 : ℝ) * H ^ (1 / 4000 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right hKH (by positivity)) hD2
            (sq_nonneg _) (by positivity)) (by positivity)
      _ = H ^ (1 / 12 + (1 / 3 - 1 / 1000) + 2 / 100000000 + 1 / 4000 : ℝ) := by
        rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
  have h10 : r ^ (10 : ℕ) ≤ H ^ (5 / 12 : ℝ) := by
    have hh : 1 ≤ (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 *
        H ^ (1 / 4000 : ℝ)) / r ^ 10 := by convert hlarge using 1 <;> ring
    have hd := (le_div_iff₀ (pow_pos hrpos 10)).mp hh
    have hd' : r ^ (10 : ℕ) ≤ K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 *
        H ^ (1 / 4000 : ℝ) := by simpa only [one_mul] using hd
    exact hd'.trans hnum
  have h12 : r ^ (12 : ℕ) ≤ Real.sqrt H := by
    have hh := Real.rpow_le_rpow (pow_nonneg hrpos.le 10) h10
      (by norm_num : (0 : ℝ) ≤ 6 / 5)
    rw [← Real.rpow_natCast_mul hrpos.le, ← Real.rpow_mul hHpos.le] at hh
    norm_num at hh
    simpa only [Real.sqrt_eq_rpow, one_div] using hh
  have hsqrt : 2 ≤ Real.sqrt H := by
    have hh := Real.sqrt_le_sqrt hH
    norm_num at hh
    exact hh
  apply (le_div_iff₀ (pow_pos hrpos 12)).mpr
  nlinarith [Real.sq_sqrt hHpos.le]

/-- A fixed ratio of valid length constants is absorbed by halving the
positive truncation exponent. This avoids identifying existential constants. -/
theorem log_short_scale_change_constant {H K S D r : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hS : 0 ≤ S) (hr : 0 < r)
    (hratio : S / K ≤ H ^ (1 / 8000 : ℝ))
    (hsmall : (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / r ^ 10) *
      H ^ (1 / 4000 : ℝ) ≤ 1) :
    (S * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / r ^ 10) *
      H ^ (1 / 8000 : ℝ) ≤ 1 := by
  have hpow : H ^ (1 / 8000 : ℝ) * H ^ (1 / 8000 : ℝ) =
      H ^ (1 / 4000 : ℝ) := by rw [← Real.rpow_add hH]; norm_num
  calc
    _ = (S / K) * (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / r ^ 10) *
        H ^ (1 / 8000 : ℝ) := by field_simp [hK.ne', hr.ne'] <;> ring
    _ ≤ H ^ (1 / 8000 : ℝ) *
        (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / r ^ 10) *
          H ^ (1 / 8000 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio (by positivity)) (by positivity)
    _ = (K * H ^ (1 / 3 - 1 / 1000 : ℝ) * D ^ 2 / r ^ 10) *
        (H ^ (1 / 8000 : ℝ) * H ^ (1 / 8000 : ℝ)) := by ring
    _ = _ := by rw [hpow]
    _ ≤ 1 := hsmall

#print axioms log_dual_constants_eventually
#print axioms log_nonnegligible_scale_height
#print axioms log_short_scale_change_constant

end EllipticFirstMoment
