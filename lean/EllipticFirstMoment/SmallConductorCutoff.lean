import EllipticFirstMoment.SmallConductorParameters

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# A natural truncation cutoff for the actual small-scaling dual

The cutoff is the ceiling of the common exponential length times
H^(1/4000), with two additional terms. Its lower bound justifies the
proved exponential-tail theorem and its upper bound justifies the
proved covariance estimate. All fixed multiplicative constants are
retained. Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

theorem small_conductor_natural_cutoff_spec
    {H r K Q δ : ℝ} (hH : 1 ≤ H) (hK : 1 ≤ K) (hKH : 4 * K ≤ H)
    (hr : 1 ≤ r) (hrH : r ≤ H ^ δ) (hδ : δ ≤ (1 / 100000000 : ℝ))
    (hQ : 0 ≤ Q) (hQD : Q ≤ 2 * H ^ δ) :
    let M := 4 * K * H ^ (1 / 3 - 1 / 1000 + 2 * δ + 1 / 4000 : ℝ) / r ^ 10
    let N := ⌈M⌉₊ + 2
    let L := ((K * H / H ^ (2 / 3 + 1 / 1000 : ℝ)) / r ^ 10) * Q ^ 2
    2 ≤ N ∧
      (N : ℝ) ≤ 16 * K * H ^ (1 / 3 - 1 / 1000 + 2 * δ + 1 / 4000 : ℝ) / r ^ 10 ∧
      L * H ^ (1 / 4000 : ℝ) ≤ (N : ℝ) ∧ L ≤ H ^ (2 : ℕ) ∧
      (H / r ^ 12) * Q * N ≤ 32 * K * H ^ (3 : ℕ) := by
  dsimp only
  let a : ℝ := 1 / 3 - 1 / 1000 + 2 * δ + 1 / 4000
  let c : ℝ := 1 / 3 - 1 / 1000 + 2 * δ
  let M : ℝ := 4 * K * H ^ a / r ^ 10
  let N : ℕ := ⌈M⌉₊ + 2
  let L : ℝ := ((K * H / H ^ (2 / 3 + 1 / 1000 : ℝ)) / r ^ 10) * Q ^ 2
  let L₀ : ℝ := 4 * K * H ^ c / r ^ 10
  have hHpos := zero_lt_one.trans_le hH
  have hrpos := zero_lt_one.trans_le hr
  have hKpos := zero_lt_one.trans_le hK
  have hr10 : 0 < r ^ (10 : ℕ) := pow_pos hrpos _
  have hr10one : 1 ≤ r ^ (10 : ℕ) := one_le_pow₀ hr
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith
  have hc1 : c ≤ 1 := by dsimp only [c]; linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hrHa : r ^ (10 : ℕ) ≤ H ^ a := by
    calc
      _ ≤ (H ^ δ) ^ (10 : ℕ) := pow_le_pow_left₀ hrpos.le hrH 10
      _ = H ^ (δ * 10) := (Real.rpow_mul_natCast hHpos.le δ 10).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH (by dsimp only [a]; linarith)
  have hM : 1 ≤ M := by
    apply (le_div_iff₀ hr10).mpr
    calc
      1 * r ^ (10 : ℕ) = r ^ (10 : ℕ) := one_mul _
      _ ≤ H ^ a := hrHa
      _ ≤ 4 * K * H ^ a := le_mul_of_one_le_left (by positivity) (by linarith)
  have hNlow : M ≤ (N : ℝ) := by
    have hn := Nat.le_ceil M
    dsimp only [N]
    push_cast
    linarith
  have hNhigh : (N : ℝ) ≤ 4 * M := by
    have hn := Nat.ceil_lt_add_one (zero_le_one.trans hM)
    dsimp only [N]
    push_cast
    linarith
  have hQ2 : Q ^ 2 ≤ 4 * H ^ (2 * δ) := by
    calc
      _ ≤ (2 * H ^ δ) ^ 2 := pow_le_pow_left₀ hQ hQD 2
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hHpos.le]
        norm_num
        rw [mul_comm δ (2 : ℝ)]
  have hHexp : H / H ^ (2 / 3 + 1 / 1000 : ℝ) = H ^ (1 / 3 - 1 / 1000 : ℝ) := by
    calc
      _ = H ^ (1 : ℝ) / H ^ (2 / 3 + 1 / 1000 : ℝ) := by rw [Real.rpow_one]
      _ = H ^ ((1 : ℝ) - (2 / 3 + 1 / 1000)) := (Real.rpow_sub hHpos _ _).symm
      _ = _ := by congr 1; norm_num
  have hL : L ≤ L₀ := by
    calc
      _ ≤ ((K * H / H ^ (2 / 3 + 1 / 1000 : ℝ)) / r ^ 10) * (4 * H ^ (2 * δ)) :=
        mul_le_mul_of_nonneg_left hQ2 (by positivity)
      _ = (4 * K / r ^ 10) *
          ((H / H ^ (2 / 3 + 1 / 1000 : ℝ)) * H ^ (2 * δ)) := by ring
      _ = (4 * K / r ^ 10) * H ^ c := by
        rw [hHexp, ← Real.rpow_add hHpos]
      _ = _ := by dsimp only [L₀]; ring
  have hLξ : L₀ * H ^ (1 / 4000 : ℝ) = M := by
    calc
      _ = (4 * K / r ^ 10) * (H ^ c * H ^ (1 / 4000 : ℝ)) := by
        dsimp only [L₀]
        ring
      _ = _ := by rw [← Real.rpow_add hHpos]; dsimp only [M, a, c]; ring
  have hLH2 : L ≤ H ^ (2 : ℕ) := by
    apply hL.trans
    calc
      _ ≤ 4 * K * H ^ c := div_le_self (by positivity) hr10one
      _ ≤ H * H := mul_le_mul hKH
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH hc1)
        (by positivity) hHpos.le
      _ = _ := (pow_two H).symm
  have hNH : (N : ℝ) ≤ 16 * K * H := by
    apply hNhigh.trans
    calc
      _ ≤ 4 * (4 * K * H ^ a) := mul_le_mul_of_nonneg_left
        (div_le_self (by positivity : 0 ≤ 4 * K * H ^ a) hr10one) (by norm_num)
      _ ≤ 4 * (4 * K * H) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH ha1)
          (by positivity)) (by norm_num)
      _ = _ := by ring
  have hQH : Q ≤ 2 * H := hQD.trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH hδ1) (by norm_num))
  refine ⟨by omega, ?_, ?_, hLH2, ?_⟩
  · exact hNhigh.trans_eq (by dsimp only [M]; ring)
  · calc
      _ ≤ L₀ * H ^ (1 / 4000 : ℝ) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = M := hLξ
      _ ≤ _ := hNlow
  · calc
      _ ≤ (H * (2 * H)) * (16 * K * H) :=
        mul_le_mul (mul_le_mul (div_le_self hHpos.le (one_le_pow₀ hr)) hQH hQ hHpos.le)
          hNH (Nat.cast_nonneg N) (by positivity)
      _ = _ := by ring

#print axioms small_conductor_natural_cutoff_spec

end EllipticFirstMoment
