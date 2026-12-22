import EllipticFirstMoment.ActualDeletedDualBound
import EllipticFirstMoment.CovarianceHybrid
import EllipticFirstMoment.HeightExponentialTruncation

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The manuscript's small-scaling covariance parameters

These scalar estimates are applied to the already proved actual
covariance bound. They implement sigma=1/1000, xi=sigma/4 and
0<delta<=10^(-8), including the factors from Q<=2 H^delta.
They do not assume a covariance or a signed-dual estimate.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

theorem scaled_covariance_monomial {H r K : ℝ}
    (hH : 0 < H) (hr : 0 < r) (hK : 0 ≤ K) (a b : ℝ) (n : ℕ) :
    (K * H ^ a / r ^ 10) ^ n * (H / r ^ 12) ^ (-b) =
      K ^ n * H ^ ((n : ℝ) * a - b) * r ^ (12 * b - 10 * (n : ℝ)) := by
  have hn : (K * H ^ a / r ^ 10) ^ n =
      K ^ n * H ^ (a * (n : ℝ)) * r ^ (-(10 * (n : ℝ))) := by
    calc
      _ = (K * H ^ a) ^ (n : ℝ) * r ^ (-(10 * (n : ℝ))) := by
        simpa only [Real.rpow_natCast, Nat.cast_ofNat] using
          ActualDeletedDualBound.scaled_div_rpow
            (mul_nonneg hK (Real.rpow_nonneg hH.le a)) hr 10 (n : ℝ)
      _ = _ := by rw [Real.rpow_natCast, mul_pow, ← Real.rpow_mul_natCast hH.le]
  have hy := ActualDeletedDualBound.scaled_div_rpow hH.le hr 12 (-b)
  rw [hn, hy]
  calc
    _ = K ^ n * (H ^ (a * (n : ℝ)) * H ^ (-b)) *
        (r ^ (-(10 * (n : ℝ))) * r ^ (-((12 : ℝ) * (-b)))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hH, ← Real.rpow_add hr]
      have h₁ : a * (n : ℝ) + -b = (n : ℝ) * a - b := by ring
      have h₂ : -(10 * (n : ℝ)) + -((12 : ℝ) * (-b)) = 12 * b - 10 * (n : ℝ) := by ring
      rw [h₁, h₂]

/-- A single manuscript error monomial, including the Q^8 factor.
The two exponent inequalities express precisely its height decay and
its nonpositive scaling-integer power. -/
theorem scaled_covariance_monomial_bound {H r K Q δ a b : ℝ} {n : ℕ}
    (hH : 1 ≤ H) (hr : 1 ≤ r) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hQD : Q ≤ 2 * H ^ δ)
    (hheight : (n : ℝ) * a - b + 7 * δ ≤ 0)
    (hscale : 12 * b - 10 * (n : ℝ) ≤ 0) :
    Q ^ 8 * ((K * H ^ a / r ^ 10) ^ n * (H / r ^ 12) ^ (-b)) ≤
      256 * K ^ n * H ^ δ := by
  have hHpos := zero_lt_one.trans_le hH
  have hrpos := zero_lt_one.trans_le hr
  have hQ8 : Q ^ 8 ≤ 256 * H ^ (8 * δ) := by
    calc
      _ ≤ (2 * H ^ δ) ^ 8 := pow_le_pow_left₀ hQ hQD 8
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hHpos.le]
        norm_num
        rw [mul_comm δ (8 : ℝ)]
  have hHpow : H ^ (8 * δ + ((n : ℝ) * a - b)) ≤ H ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hrpow : r ^ (12 * b - 10 * (n : ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hr hscale
  rw [scaled_covariance_monomial hHpos hrpos hK a b n]
  calc
    _ ≤ (256 * H ^ (8 * δ)) *
        (K ^ n * H ^ ((n : ℝ) * a - b) * r ^ (12 * b - 10 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hQ8 (by positivity)
    _ = (256 * K ^ n) * H ^ (8 * δ + ((n : ℝ) * a - b)) *
        r ^ (12 * b - 10 * (n : ℝ)) := by
      rw [Real.rpow_add hHpos]
      ring
    _ ≤ (256 * K ^ n) * H ^ δ * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hHpow (by positivity)) hrpow
        (by positivity) (by positivity)
    _ = _ := mul_one _

/-- The complete covariance bracket is O(H^delta) for the paper's
parameters. N is the actual natural truncation cutoff; its upper bound
can include any fixed enlargement of the smoothing constant K. -/
theorem manuscript_small_conductor_covariance_shape
    {H r K Q δ : ℝ} {N : ℕ}
    (hH : 1 ≤ H) (hr : 1 ≤ r) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hδ : δ ≤ (1 / 100000000 : ℝ)) (hQD : Q ≤ 2 * H ^ δ)
    (hN : (N : ℝ) ≤ K * H ^ (1 / 3 - 1 / 1000 + 2 * δ + 1 / 4000 : ℝ) / r ^ 10) :
    Q + Q ^ 8 * CovarianceFamily.heightShape (H / r ^ 12) N ≤
      (2 + 256 * (K + K ^ 2 + K ^ 3)) * H ^ δ := by
  let a : ℝ := 1 / 3 - 1 / 1000 + 2 * δ + 1 / 4000
  let M : ℝ := K * H ^ a / r ^ 10
  have hHpos := zero_lt_one.trans_le hH
  have hrpos := zero_lt_one.trans_le hr
  have hmono := CovarianceFamily.heightShape_mono
    (by positivity : 0 ≤ H / r ^ 12) (Nat.cast_nonneg N) hN
  have h₁ : Q ^ 8 * (M * (H / r ^ 12) ^ (-(1 / 3 : ℝ))) ≤ 256 * K * H ^ δ := by
    have hb := scaled_covariance_monomial_bound (n := 1) (a := a) (b := (1 / 3 : ℝ))
      hH hr hK hQ hQD (by dsimp only [a]; linarith) (by norm_num)
    simpa only [pow_one, M] using hb
  have h₂ : Q ^ 8 * (M ^ 2 * (H / r ^ 12) ^ (-(2 / 3 : ℝ))) ≤ 256 * K ^ 2 * H ^ δ :=
    scaled_covariance_monomial_bound (n := 2) (a := a) (b := (2 / 3 : ℝ))
      hH hr hK hQ hQD (by dsimp only [a]; norm_num; linarith) (by norm_num)
  have h₃ : Q ^ 8 * (M ^ 3 * (H / r ^ 12) ^ (-(7 / 6 : ℝ))) ≤ 256 * K ^ 3 * H ^ δ :=
    scaled_covariance_monomial_bound (n := 3) (a := a) (b := (7 / 6 : ℝ))
      hH hr hK hQ hQD (by dsimp only [a]; norm_num; linarith) (by norm_num)
  calc
    _ ≤ 2 * H ^ δ + Q ^ 8 * CovarianceFamily.heightShape (H / r ^ 12) M :=
      add_le_add hQD (mul_le_mul_of_nonneg_left hmono (by positivity))
    _ = 2 * H ^ δ +
        (Q ^ 8 * (M * (H / r ^ 12) ^ (-(1 / 3 : ℝ))) +
          Q ^ 8 * (M ^ 2 * (H / r ^ 12) ^ (-(2 / 3 : ℝ))) +
          Q ^ 8 * (M ^ 3 * (H / r ^ 12) ^ (-(7 / 6 : ℝ)))) := by
      unfold CovarianceFamily.heightShape
      ring
    _ ≤ 2 * H ^ δ +
        (256 * K * H ^ δ + 256 * K ^ 2 * H ^ δ + 256 * K ^ 3 * H ^ δ) :=
      add_le_add le_rfl (add_le_add (add_le_add h₁ h₂) h₃)
    _ = _ := by ring

#print axioms scaled_covariance_monomial
#print axioms scaled_covariance_monomial_bound
#print axioms manuscript_small_conductor_covariance_shape

end EllipticFirstMoment
