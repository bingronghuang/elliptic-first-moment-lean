import EllipticFirstMoment.SmallConductorCutoff
import EllipticFirstMoment.LogUnsignedPrimeSum

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-! Strict power decay of the completion error for logarithmic twists.
The small positive power is applied only to that error. Prime cardinality
and the logarithmic complete mean are left untouched. This source still
requires coordinated compilation. -/

namespace EllipticFirstMoment

theorem log_scaled_covariance_monomial_bound {H r A D δ a b e : ℝ} {n : ℕ}
    (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hDheight : D ≤ H ^ δ) (hheight : (n : ℝ) * a - b + 8 * δ ≤ e)
    (hscale : 12 * b - 10 * (n : ℝ) ≤ 0) :
    D ^ 8 * ((A * H ^ a / r ^ 10) ^ n * (H / r ^ 12) ^ (-b)) ≤
      A ^ n * H ^ e := by
  have hHpos := zero_lt_one.trans_le hH
  have hrpos := zero_lt_one.trans_le hr
  have hD8 : D ^ 8 ≤ H ^ (8 * δ) := by
    calc
      _ ≤ (H ^ δ) ^ 8 := pow_le_pow_left₀ hD hDheight 8
      _ = _ := by rw [← Real.rpow_mul_natCast hHpos.le]; congr 1; norm_num; ring
  have hHp : H ^ (8 * δ + ((n : ℝ) * a - b)) ≤ H ^ e :=
    Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hrp : r ^ (12 * b - 10 * (n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr hscale
  rw [scaled_covariance_monomial hHpos hrpos hA a b n]
  calc
    _ ≤ H ^ (8 * δ) *
        (A ^ n * H ^ ((n : ℝ) * a - b) * r ^ (12 * b - 10 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hD8 (by positivity)
    _ = A ^ n * H ^ (8 * δ + ((n : ℝ) * a - b)) *
        r ^ (12 * b - 10 * (n : ℝ)) := by rw [Real.rpow_add hHpos]; ring
    _ ≤ (A ^ n * H ^ e) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hHp (pow_nonneg hA n)) hrp
        (by positivity) (by positivity)
    _ = _ := mul_one _

theorem log_small_covariance_error_shape {H r A D M : ℝ}
    (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hDheight : D ≤ H ^ (1 / 100000000 : ℝ))
    (hMlength : M ≤ A *
      H ^ (1 / 3 - 1 / 1000 + 2 / 100000000 + 1 / 4000 : ℝ) / r ^ 10) :
    D ^ 8 * CovarianceFamily.heightShape (H / r ^ 12) M ≤
      (A + A ^ 2 + A ^ 3) * H ^ (-(7 / 10000 : ℝ)) := by
  let a : ℝ := 1 / 3 - 1 / 1000 + 2 / 100000000 + 1 / 4000
  let M₀ : ℝ := A * H ^ a / r ^ 10
  have hm := CovarianceFamily.heightShape_mono (by positivity : 0 ≤ H / r ^ 12) hM hMlength
  have h₁ : D ^ 8 * (M₀ * (H / r ^ 12) ^ (-(1 / 3 : ℝ))) ≤
      A * H ^ (-(7 / 10000 : ℝ)) := by
    have h := log_scaled_covariance_monomial_bound (n := 1) (a := a) (b := (1 / 3 : ℝ))
      (e := -(7 / 10000 : ℝ))
      hH hr hA hD hDheight (by dsimp only [a]; norm_num) (by norm_num)
    simpa only [pow_one, M₀] using h
  have h₂ : D ^ 8 * (M₀ ^ 2 * (H / r ^ 12) ^ (-(2 / 3 : ℝ))) ≤
      A ^ 2 * H ^ (-(7 / 10000 : ℝ)) :=
    log_scaled_covariance_monomial_bound (n := 2) (a := a) (b := (2 / 3 : ℝ))
      (e := -(7 / 10000 : ℝ))
      hH hr hA hD hDheight (by dsimp only [a]; norm_num) (by norm_num)
  have h₃ : D ^ 8 * (M₀ ^ 3 * (H / r ^ 12) ^ (-(7 / 6 : ℝ))) ≤
      A ^ 3 * H ^ (-(7 / 10000 : ℝ)) :=
    log_scaled_covariance_monomial_bound (n := 3) (a := a) (b := (7 / 6 : ℝ))
      (e := -(7 / 10000 : ℝ))
      hH hr hA hD hDheight (by dsimp only [a]; norm_num) (by norm_num)
  calc
    _ ≤ D ^ 8 * CovarianceFamily.heightShape (H / r ^ 12) M₀ :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = D ^ 8 * (M₀ * (H / r ^ 12) ^ (-(1 / 3 : ℝ))) +
        D ^ 8 * (M₀ ^ 2 * (H / r ^ 12) ^ (-(2 / 3 : ℝ))) +
        D ^ 8 * (M₀ ^ 3 * (H / r ^ 12) ^ (-(7 / 6 : ℝ))) := by
      unfold CovarianceFamily.heightShape
      ring
    _ ≤ A * H ^ (-(7 / 10000 : ℝ)) + A ^ 2 * H ^ (-(7 / 10000 : ℝ)) +
        A ^ 3 * H ^ (-(7 / 10000 : ℝ)) := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

theorem log_small_covariance_error_bound {H r A B D M : ℝ}
    (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hDheight : D ≤ H ^ (1 / 100000000 : ℝ))
    (hMlength : M ≤ A *
      H ^ (1 / 3 - 1 / 1000 + 2 / 100000000 + 1 / 4000 : ℝ) / r ^ 10)
    (hproduct : (H / r ^ 12) * D * M ≤ B * H ^ 3) :
    ((H / r ^ 12) * D * M) ^ (1 / 100000 : ℝ) * D ^ 8 *
        CovarianceFamily.heightShape (H / r ^ 12) M ≤
      (B ^ (1 / 100000 : ℝ) * (A + A ^ 2 + A ^ 3)) * H ^ (-(1 / 2000 : ℝ)) := by
  have hHpos := zero_lt_one.trans_le hH
  have hp : ((H / r ^ 12) * D * M) ^ (1 / 100000 : ℝ) ≤
      B ^ (1 / 100000 : ℝ) * H ^ (3 / 100000 : ℝ) := by
    calc
      _ ≤ (B * H ^ 3) ^ (1 / 100000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hproduct (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hB (by positivity), ← Real.rpow_natCast_mul hHpos.le]
        norm_num
  have hs := log_small_covariance_error_shape hH hr hA hD hM hDheight hMlength
  calc
    _ = ((H / r ^ 12) * D * M) ^ (1 / 100000 : ℝ) *
        (D ^ 8 * CovarianceFamily.heightShape (H / r ^ 12) M) := by ring
    _ ≤ (B ^ (1 / 100000 : ℝ) * H ^ (3 / 100000 : ℝ)) *
        ((A + A ^ 2 + A ^ 3) * H ^ (-(7 / 10000 : ℝ))) :=
      mul_le_mul hp hs
        (mul_nonneg (by positivity) (CovarianceFamily.heightShape_nonneg (by positivity) hM))
        (by positivity)
    _ = (B ^ (1 / 100000 : ℝ) * (A + A ^ 2 + A ^ 3)) *
        H ^ (3 / 100000 - 7 / 10000 : ℝ) := by
      rw [show (3 / 100000 - 7 / 10000 : ℝ) = 3 / 100000 + -(7 / 10000) by ring,
        Real.rpow_add hHpos]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hH (by norm_num)) (by positivity)

/-- The fixed positive power used only for completion errors eventually
dominates every prescribed power of log H, including both paper cutoffs. -/
theorem log_small_parameters_eventually {α β : ℝ} :
    ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      (Real.log H) ^ α ≤ H ^ (1 / 100000000 : ℝ) ∧
      (Real.log H) ^ β ≤ H ^ (1 / 100000000 : ℝ) := by
  obtain ⟨H₁, hH₁, hb₁⟩ := log_power_mul_rpow_neg_eventually_le α
    (c := (1 / 100000000 : ℝ)) (C := 1) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨H₂, hH₂, hb₂⟩ := log_power_mul_rpow_neg_eventually_le β
    (c := (1 / 100000000 : ℝ)) (C := 1) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), ?_⟩
  intro H hH
  have hHpos : 0 < H := by have := hH₁.trans ((le_max_left _ _).trans hH); linarith
  have convert_bound (s : ℝ) (hb : (Real.log H) ^ s * H ^ (-(1 / 100000000 : ℝ)) ≤ 1) :
      (Real.log H) ^ s ≤ H ^ (1 / 100000000 : ℝ) := by
    rw [Real.rpow_neg hHpos.le, ← div_eq_mul_inv] at hb
    exact (div_le_one (Real.rpow_pos_of_pos hHpos _)).mp hb
  exact ⟨convert_bound α (by simpa only [one_mul] using hb₁ H ((le_max_left _ _).trans hH)),
    convert_bound β (by simpa only [one_mul] using hb₂ H ((le_max_right _ _).trans hH))⟩

#print axioms log_scaled_covariance_monomial_bound
#print axioms log_small_covariance_error_shape
#print axioms log_small_covariance_error_bound
#print axioms log_small_parameters_eventually

end EllipticFirstMoment
