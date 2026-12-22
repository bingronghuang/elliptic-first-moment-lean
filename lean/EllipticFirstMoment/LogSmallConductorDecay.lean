import EllipticFirstMoment.LogLowerParameters
import EllipticFirstMoment.LogSmallConductorParameters

set_option autoImplicit false
set_option maxHeartbeats 800000

/-! Quantitative decay of the small-conductor bound.  The only prime
count used below is the previously isolated fixed-modulus PNT input. -/

namespace EllipticFirstMoment

open scoped BigOperators

theorem log_small_sqrt_card_bound {L l R K δ : ℝ}
    (hL : 0 < L) (hl : 0 ≤ l) (hK : 0 ≤ K)
    (hR : R ≤ 2 * L) (hcard : L ^ (1 + δ) ≤ 64 * l * K) :
    Real.sqrt (K * R) ≤ 16 * K * L ^ (-δ / 2) * Real.sqrt l := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hid : L ^ (1 + δ) * L ^ (-δ) = L := by
    rw [← Real.rpow_add hL]
    convert Real.rpow_one L using 1 <;> congr 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_right hcard
    (mul_nonneg (by positivity : 0 ≤ 4 * K) (Real.rpow_nonneg hL.le (-δ)))
  have hmain : 4 * K * L ≤ 256 * K ^ 2 * L ^ (-δ) * l := by
    calc
      _ = 4 * K * (L ^ (1 + δ) * L ^ (-δ)) := by rw [hid]
      _ = L ^ (1 + δ) * (4 * K * L ^ (-δ)) := by ring
      _ ≤ (64 * l * K) * (4 * K * L ^ (-δ)) := hmul
      _ = _ := by ring
  have hpow : (L ^ (-δ / 2)) ^ (2 : ℕ) = L ^ (-δ) := by
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    norm_num <;> ring
  calc
    K * R ≤ K * (2 * L) := mul_le_mul_of_nonneg_left hR hK
    _ ≤ 4 * K * L := by nlinarith only [mul_nonneg hK hL.le]
    _ ≤ 256 * K ^ 2 * L ^ (-δ) * l := hmain
    _ = (16 * K * L ^ (-δ / 2) * Real.sqrt l) ^ (2 : ℕ) := by
      rw [mul_pow, mul_pow, mul_pow, hpow, Real.sq_sqrt hl]
      ring

theorem log_small_conductor_relative_bound {H K δ : ℝ}
    (hH : 2 ≤ H) (hl : 1 ≤ Real.log (Real.log H))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hK : 0 ≤ K)
    (hcard : (Real.log H) ^ (1 + δ) ≤ 64 * Real.log (Real.log H) * K)
    (hT : (Real.log H) ^ (1 + δ) ≤ H ^ (1 / 4 : ℝ)) :
    (1 + Real.log (Real.log (2 * H))) * Real.sqrt (K * Real.log (2 * H)) *
        ((1 + Real.log ((Real.log H) ^ (1 + δ))) ^ 2 +
          H ^ (-(1 / 4 : ℝ)) * (Real.log H) ^ (1 + δ) *
            (1 + Real.log ((Real.log H) ^ (1 + δ)))) ≤
      576 * K * (Real.log H) ^ (-δ / 2) *
        (Real.log (Real.log H)) ^ (7 / 2 : ℝ) := by
  have hHpos : 0 < H := by linarith
  have hL : 0 < Real.log H := Real.log_pos (by linarith)
  have hlpos : 0 < Real.log (Real.log H) := zero_lt_one.trans_le hl
  have hlog2 : Real.log (2 * H) ≤ 2 * Real.log H := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hHpos.ne']
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hH
    linarith only [hm]
  have hlog2pos : 0 < Real.log (2 * H) := Real.log_pos (by linarith)
  have hlogtwo : Real.log 2 ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1 <;> norm_num
  have hJ : 1 + Real.log (Real.log (2 * H)) ≤ 3 * Real.log (Real.log H) := by
    have hb := Real.log_le_log hlog2pos hlog2
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL.ne'] at hb
    linarith only [hb, hlogtwo, hl]
  have hJ0 : 0 ≤ 1 + Real.log (Real.log (2 * H)) := by
    have hm : Real.log H ≤ Real.log (2 * H) :=
      Real.log_le_log hHpos (by linarith)
    have hm' := Real.log_le_log hL hm
    linarith only [hm', hl]
  have hlogT : Real.log ((Real.log H) ^ (1 + δ)) =
      (1 + δ) * Real.log (Real.log H) := Real.log_rpow hL _
  have hB0 : 0 ≤ 1 + Real.log ((Real.log H) ^ (1 + δ)) := by
    rw [hlogT]
    positivity
  have hB : 1 + Real.log ((Real.log H) ^ (1 + δ)) ≤
      3 * Real.log (Real.log H) := by
    rw [hlogT]
    have hm := mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 2) hlpos.le
    linarith only [hm, hl]
  have hHT : H ^ (-(1 / 4 : ℝ)) * (Real.log H) ^ (1 + δ) ≤ 1 := by
    calc
      _ ≤ H ^ (-(1 / 4 : ℝ)) * H ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      _ = 1 := by rw [← Real.rpow_add hHpos]; norm_num
  have hbracket : (1 + Real.log ((Real.log H) ^ (1 + δ))) ^ 2 +
      H ^ (-(1 / 4 : ℝ)) * (Real.log H) ^ (1 + δ) *
        (1 + Real.log ((Real.log H) ^ (1 + δ))) ≤
      12 * (Real.log (Real.log H)) ^ (2 : ℕ) := by
    have hsq := pow_le_pow_left₀ hB0 hB 2
    have ht := mul_le_mul_of_nonneg_right hHT hB0
    have hl2 : Real.log (Real.log H) ≤ (Real.log (Real.log H)) ^ (2 : ℕ) := by
      nlinarith only [mul_nonneg hlpos.le (sub_nonneg.mpr hl)]
    nlinarith only [hsq, ht, hB, hl2]
  have hsqrt := log_small_sqrt_card_bound hL hlpos.le hK hlog2 hcard
  have hpower : Real.sqrt (Real.log (Real.log H)) *
      (Real.log (Real.log H)) ^ (3 : ℕ) =
      (Real.log (Real.log H)) ^ (7 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hlpos]
    norm_num
  calc
    _ ≤ (3 * Real.log (Real.log H)) *
        (16 * K * (Real.log H) ^ (-δ / 2) * Real.sqrt (Real.log (Real.log H))) *
          (12 * (Real.log (Real.log H)) ^ (2 : ℕ)) := by
      exact mul_le_mul (mul_le_mul hJ hsqrt (Real.sqrt_nonneg _) (by positivity))
        hbracket (by positivity) (by positivity)
    _ = 576 * K * (Real.log H) ^ (-δ / 2) *
        (Real.sqrt (Real.log (Real.log H)) * (Real.log (Real.log H)) ^ (3 : ℕ)) := by ring
    _ = _ := by rw [hpower]

/-- All parameter ranges and the relative small-class error at the actual
prime set. This is a consequence of the fixed-modulus PNT and the proved
logarithmic estimates, not an input about the paper's dual sum. -/
theorem log_small_conductor_error_eventually_le
    (hPNT : FixedModTwentyFourPNTInput) {δ C ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 < C) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      2 ≤ (Real.log H) ^ (1 + δ) ∧
      1 ≤ (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card ∧
      (Real.log H) ^ (1 + δ) ≤ H ^ (1 / 100000000 : ℝ) ∧
      (Real.log H) ^ (11 / 18 + δ / 2) ≤ H ^ (1 / 100000000 : ℝ) ∧
      C * ((1 + Real.log (Real.log (2 * H))) *
          Real.sqrt (((primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card : ℝ) *
            Real.log (2 * H)) *
          ((1 + Real.log ((Real.log H) ^ (1 + δ))) ^ 2 +
            H ^ (-(1 / 4 : ℝ)) * (Real.log H) ^ (1 + δ) *
              (1 + Real.log ((Real.log H) ^ (1 + δ)))) +
          ((primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card : ℝ) *
            H ^ (-(1 : ℝ))) ≤
        ε * ((primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card : ℝ) := by
  have hα : 0 < 1 + δ := by linarith
  obtain ⟨H₁, hH₁, hprime⟩ := primesOneModTwentyFourDyadic_log_power_lower hPNT hα
  obtain ⟨H₂, hH₂, hlarge⟩ := log_power_eventually_ge (1 + δ) hα 2
  obtain ⟨H₃, hH₃, hrange⟩ := log_small_parameters_eventually
    (α := 1 + δ) (β := 11 / 18 + δ / 2)
  obtain ⟨H₄, hH₄, hsmall⟩ := LogLowerParameters.relative_log_error_eventually_le
    hδ (by positivity : 0 < ε / (1152 * C))
  obtain ⟨H₅, hH₅, htail⟩ := log_power_mul_rpow_neg_eventually_le
    0 (c := 1) (by norm_num) hC (by positivity : 0 < ε / 2)
  refine ⟨max 4 (max (Real.exp (Real.exp 1)) (max H₁ (max H₂ (max H₃ (max H₄ H₅))))),
    le_max_left _ _, ?_⟩
  intro H hH₀
  have hH4 : 4 ≤ H := (le_max_left _ _).trans hH₀
  have hH : 2 ≤ H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hb := (le_max_right _ _).trans hH₀
  have he : Real.exp (Real.exp 1) ≤ H := (le_max_left _ _).trans hb
  have hb₁ := (le_max_right _ _).trans hb
  have h₁ : H₁ ≤ H := (le_max_left _ _).trans hb₁
  have hb₂ := (le_max_right _ _).trans hb₁
  have h₂ : H₂ ≤ H := (le_max_left _ _).trans hb₂
  have hb₃ := (le_max_right _ _).trans hb₂
  have h₃ : H₃ ≤ H := (le_max_left _ _).trans hb₃
  have hb₄ := (le_max_right _ _).trans hb₃
  have h₄ : H₄ ≤ H := (le_max_left _ _).trans hb₄
  have h₅ : H₅ ≤ H := (le_max_right _ _).trans hb₄
  have hL : 0 < Real.log H := Real.log_pos (by linarith)
  have hl : 1 ≤ Real.log (Real.log H) :=
    (Real.le_log_iff_exp_le hL).mpr ((Real.le_log_iff_exp_le hHpos).mpr he)
  have hlpos : 0 < Real.log (Real.log H) := zero_lt_one.trans_le hl
  let K : ℝ := (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hp := (div_le_iff₀ (mul_pos hα hlpos)).mp (hprime H h₁)
  have hcard : (Real.log H) ^ (1 + δ) ≤ 64 * Real.log (Real.log H) * K := by
    have hp' : (Real.log H) ^ (1 + δ) ≤ 32 * K * ((1 + δ) * Real.log (Real.log H)) := by
      dsimp only [K]
      linarith only [hp]
    have hm := mul_le_mul_of_nonneg_left (by linarith : 1 + δ ≤ 2)
      (mul_nonneg (by positivity : 0 ≤ 32 * K) hlpos.le)
    nlinarith only [hp', hm]
  have hKpos : 0 < K := by
    by_contra hn
    have hK0 : K = 0 := le_antisymm (le_of_not_gt hn) hK
    rw [hK0, mul_zero] at hcard
    exact (Real.rpow_pos_of_pos hL (1 + δ)).not_ge hcard
  have hcardNat : 1 ≤ (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card := by
    have hn : 0 < (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card := by
      have hKpos' : (0 : ℝ) <
          (primesOneModTwentyFourDyadic ((Real.log H) ^ (1 + δ))).card := hKpos
      exact_mod_cast hKpos'
    omega
  obtain ⟨hDheight, hWheight⟩ := hrange H h₃
  refine ⟨hlarge H h₂, hcardNat, hDheight, hWheight, ?_⟩
  have hT : (Real.log H) ^ (1 + δ) ≤ H ^ (1 / 4 : ℝ) :=
    hDheight.trans (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num))
  have hrel := log_small_conductor_relative_bound hH hl hδ.le hδ1 hK hcard hT
  have hs := hsmall H h₄
  have ht : C * H ^ (-(1 : ℝ)) ≤ ε / 2 := by
    simpa only [Real.rpow_zero, mul_one] using htail H h₅
  have hs' : C * (576 * K * (Real.log H) ^ (-δ / 2) *
      (Real.log (Real.log H)) ^ (7 / 2 : ℝ)) ≤ (ε / 2) * K := by
    calc
      _ = (576 * C * K) * ((Real.log H) ^ (-δ / 2) *
          (Real.log (Real.log H)) ^ (7 / 2 : ℝ)) := by ring
      _ ≤ (576 * C * K) * (ε / (1152 * C)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp [hC.ne'] <;> ring
  have ht' : C * (K * H ^ (-(1 : ℝ))) ≤ (ε / 2) * K := by
    calc
      _ = (C * H ^ (-(1 : ℝ))) * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht hK
  have hm := mul_le_mul_of_nonneg_left hrel hC.le
  change C * (_ + K * H ^ (-(1 : ℝ))) ≤ ε * K
  nlinarith only [hm, hs', ht']

#print axioms log_small_sqrt_card_bound
#print axioms log_small_conductor_relative_bound
#print axioms log_small_conductor_error_eventually_le

end EllipticFirstMoment
