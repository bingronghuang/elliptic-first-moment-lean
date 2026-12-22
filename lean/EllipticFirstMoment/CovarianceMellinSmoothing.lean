import EllipticFirstMoment.FiniteExponentialMellin
import Mathlib.Tactic.Positivity

/-! The finite double sum in `cov:mellin-smoothing`, with its actual
positive scales. The coefficient can be instantiated with
`b_d χ_d(Δ) λ_E(n) χ_d(n) / sqrt(n)`. No covariance estimate is assumed.
The infinite exponential tail and the arithmetic coefficient identification
are separate obligations. Draft until an actual successful build. -/

namespace EllipticFirstMoment

open MeasureTheory

theorem positive_twist_scale_cpow {n V d : ℝ}
    (hn : 0 < n) (hV : 0 < V) (hd : 0 < d) (z : ℂ) :
    ((n / (V * d ^ 2) : ℝ) : ℂ) ^ (-z) =
      (V : ℂ) ^ z * (d : ℂ) ^ (2 * z) * (n : ℂ) ^ (-z) := by
  have hp : ((V * d ^ 2 : ℝ) : ℂ) ^ z =
      (V : ℂ) ^ z * (d : ℂ) ^ (2 * z) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hV.le (sq_nonneg d) z]
    congr 1
    rw [pow_two, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hd.le hd.le z,
      show 2 * z = z + z by ring, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
  rw [Complex.ofReal_div, Complex.cpow_neg,
    Complex.div_cpow_ofReal_nonneg hn.le (by positivity) z, inv_div, hp,
    Complex.cpow_neg, div_eq_mul_inv]

/-- The common Mellin line for the actual dependence `n / (V d²)`.
Every index is positive and both sums are finite. Vertical integrability
comes from `finite_exponential_mellin`, proved using the Gamma integral. -/
theorem finite_twist_exponential_mellin (D S : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℕ → ℂ) {V σ : ℝ}
    (hV : 0 < V) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    (∑ d ∈ D, ∑ n ∈ S, a d n *
      (Real.exp (-((n : ℝ) / (V * (d : ℝ) ^ 2))) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
          (V : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
            ∑ d ∈ D, (d : ℂ) ^ (2 * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              ∑ n ∈ S, a d n *
                (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hx (i : ℕ × ℕ) (hi : i ∈ D.product S) :
      0 < (i.2 : ℝ) / (V * (i.1 : ℝ) ^ 2) := by
    have hd : (0 : ℝ) < i.1 := Nat.cast_pos.mpr (hD i.1 (Finset.mem_product.mp hi).1)
    have hn : (0 : ℝ) < i.2 := Nat.cast_pos.mpr (hS i.2 (Finset.mem_product.mp hi).2)
    positivity
  have he := finite_exponential_mellin (D.product S)
    (fun i => a i.1 i.2) (fun i => (i.2 : ℝ) / (V * (i.1 : ℝ) ^ 2)) hx hσ hσ₁
  rw [Finset.product_eq_sprod, Finset.sum_product] at he
  rw [he]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [Finset.sum_product, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [positive_twist_scale_cpow (Nat.cast_pos.mpr (hS n hn)) hV
    (Nat.cast_pos.mpr (hD d hd))]
  push_cast
  ring

/-- The displayed scales in the manuscript, including the factor `2π`.
The central coefficient has been left as an arbitrary `a d n`, so it can
be the actual elliptic coefficient without a change in the analytic proof. -/
theorem covariance_mellin_smoothing (D S : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℕ → ℂ) {N k U σ : ℝ}
    (hN : 0 < N) (hk : 0 < k) (hU : 0 < U)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    (∑ d ∈ D, ∑ n ∈ S, a d n *
      (Real.exp (-(2 * Real.pi * (n : ℝ) * U / (N * (d : ℝ) ^ 2 * k))) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
          ((N * k / (2 * Real.pi * U) : ℝ) : ℂ) ^
            ((σ : ℂ) + (t : ℂ) * Complex.I) *
              ∑ d ∈ D, (d : ℂ) ^ (2 * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
                ∑ n ∈ S, a d n *
                  (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have he := finite_twist_exponential_mellin D S hD hS a
    (show 0 < N * k / (2 * Real.pi * U) by positivity) hσ hσ₁
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro n hn
  congr 3
  field_simp
  <;> ring

/-- Taking the absolute value removes the entire common imaginary phase
of the conductor scale; this equality is uniform in the real frequency. -/
theorem covariance_mellin_scale_norm {V : ℝ} (hV : 0 < V)
    (σ t : ℝ) (P : ℂ) :
    ‖(V : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * P‖ = V ^ σ * ‖P‖ := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hV]
  simp

/-- The common coefficient `n^(-σ)` has modulus at most one. -/
theorem covariance_mellin_coefficient_norm_le {n : ℕ} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖(n : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR]
  simp only [Complex.neg_re, Complex.ofReal_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr hσ)

#print axioms positive_twist_scale_cpow
#print axioms finite_twist_exponential_mellin
#print axioms covariance_mellin_smoothing
#print axioms covariance_mellin_scale_norm
#print axioms covariance_mellin_coefficient_norm_le

end EllipticFirstMoment
