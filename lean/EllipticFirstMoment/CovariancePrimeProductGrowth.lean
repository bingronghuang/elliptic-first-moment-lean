import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

/-! The product of the actual numerical local covariance majorants is
bounded by every positive power of the index cutoff. Only mathlib's
proved Chebyshev bound and Abel summation are used. No Mertens theorem,
prime-number theorem, or covariance estimate is assumed. Draft. -/

namespace EllipticFirstMoment

open Finset Real MeasureTheory
open scoped BigOperators

private theorem covariance_theta_div_sq_integrable (x : ℝ) :
    IntegrableOn (fun t => Chebyshev.theta t / t ^ 2) (Set.Icc 2 x) volume := by
  conv => arg 1; ext t; rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter,
    div_eq_mul_one_div, mul_comm]
  refine integrableOn_mul_sum_Icc _ (by norm_num) ?_
  refine ContinuousOn.integrableOn_Icc ?_
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  exact (continuousAt_const.div (continuousAt_id.pow 2)
    (pow_ne_zero 2 ht0)).continuousWithinAt

/-- Abel summation for the logarithmically weighted prime reciprocal
sum, with the actual Chebyshev step function inside the integral. -/
theorem covariance_prime_log_reciprocal_sum_eq {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / (p : ℝ)) =
      Chebyshev.theta x / x + ∫ t in 2..x, Chebyshev.theta t / t ^ 2 := by
  let a : ℕ → ℝ := fun n => if n.Prime then Real.log n else 0
  have ha (t : ℝ) : (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, a n) = Chebyshev.theta t := by
    simp only [a, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  calc
    _ = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (n : ℝ)⁻¹ * a n := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hp : n.Prime <;> simp [a, hp, div_eq_mul_inv, mul_comm]
    _ = _ := by
      have h := sum_mul_eq_sub_integral_mul₁ a (f := fun t : ℝ => t⁻¹)
        (by simp [a]) (by simp [a]) x
        (fun t ht => differentiableAt_id.inv (by linarith [ht.1])) (by
          rw [deriv_inv']
          refine ContinuousOn.integrableOn_Icc ?_
          intro t ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).neg.continuousWithinAt)
      rw [← intervalIntegral.integral_of_le hx] at h
      simp_rw [ha, deriv_inv] at h
      have hi : (∫ t in 2..x, -(t ^ 2)⁻¹ * Chebyshev.theta t) =
          -(∫ t in 2..x, Chebyshev.theta t / t ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro t ht
        simp only [div_eq_mul_inv]
        ring
      rw [hi, sub_neg_eq_add] at h
      simpa only [div_eq_mul_inv, mul_comm] using h

/-- A sufficient elementary bound. Its logarithmic order is all that
is needed after separating a fixed set of small primes. -/
theorem covariance_prime_log_reciprocal_sum_le {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / (p : ℝ)) ≤
      Real.log 4 * (1 + Real.log x) := by
  have hx0 : 0 < x := by linarith
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hfirst : Chebyshev.theta x / x ≤ Real.log 4 :=
    (div_le_iff₀ hx0).mpr (Chebyshev.theta_le_log4_mul_x hx0.le)
  have hf : IntervalIntegrable (fun t => Chebyshev.theta t / t ^ 2) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (covariance_theta_div_sq_integrable x)
  have hg : IntervalIntegrable (fun t : ℝ => Real.log 4 * (1 / t)) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    fun_prop
  have hint : (∫ t in 2..x, Chebyshev.theta t / t ^ 2) ≤
      Real.log 4 * Real.log (x / 2) := by
    calc
      _ ≤ ∫ t in 2..x, Real.log 4 * (1 / t) :=
        intervalIntegral.integral_mono_on hx hf hg (fun t ht => by
          have ht0 : 0 < t := by linarith [ht.1]
          calc
            _ ≤ (Real.log 4 * t) / t ^ 2 :=
              div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x ht0.le)
                (sq_nonneg t)
            _ = _ := by field_simp)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          integral_one_div_of_pos (by norm_num : (0 : ℝ) < 2) hx0]
  have hlog : Real.log (x / 2) ≤ Real.log x :=
    Real.log_le_log (div_pos hx0 (by norm_num)) (by linarith)
  rw [covariance_prime_log_reciprocal_sum_eq hx]
  have hlog' := mul_le_mul_of_nonneg_left hlog h4
  nlinarith

theorem covariance_prime_log_reciprocal_subset_le {x : ℝ} (hx : 2 ≤ x)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hpx : ∀ p ∈ S, (p : ℝ) ≤ x) :
    (∑ p ∈ S, Real.log p / (p : ℝ)) ≤ Real.log 4 * (1 + Real.log x) := by
  have hsub : S ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hmem
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr
      (hpx p hmem), hp p hmem⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans
    (covariance_prime_log_reciprocal_sum_le hx)
  intro p hmem hnot
  have hp' := (Nat.mem_primesLE.mp hmem).2
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp'.one_le)) (Nat.cast_nonneg p)

/-- Constants are chosen before the real cutoff and before its arbitrary
finite set of prime labels. The proof only uses elementary Chebyshev. -/
theorem covariance_prime_reciprocal_small_log (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 2 ≤ x → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, (p : ℝ) ≤ x) →
        (∑ p ∈ S, 1 / (p : ℝ)) ≤ C + ε * Real.log x := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let δ := ε / Real.log 4
  have hδ : 0 < δ := div_pos hε h4
  have hδ4 : δ * Real.log 4 = ε := by dsimp [δ]; field_simp
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp δ⁻¹)
  let A : ℝ := ∑ p ∈ Finset.range (K + 1), 1 / (p : ℝ)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun p hp => by positivity)
  refine ⟨A + ε + 1, by positivity, ?_⟩
  intro x hx S hp hpx
  have hpoint (p : ℕ) (hmem : p ∈ S) :
      1 / (p : ℝ) ≤ (if p ≤ K then 1 / (p : ℝ) else 0) +
        δ * (Real.log p / (p : ℝ)) := by
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (hp p hmem).pos
    have hplog : 0 ≤ Real.log p := Real.log_nonneg
      (by exact_mod_cast (hp p hmem).one_le)
    by_cases hpk : p ≤ K
    · rw [if_pos hpk]
      exact le_add_of_nonneg_right (mul_nonneg hδ.le (div_nonneg hplog hp0.le))
    · rw [if_neg hpk, zero_add]
      have hexp : Real.exp δ⁻¹ ≤ (p : ℝ) :=
        hK.le.trans (by exact_mod_cast (show K ≤ p by omega))
      have hl := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hl
      have hdl : 1 ≤ δ * Real.log p := by
        have h := mul_le_mul_of_nonneg_left hl hδ.le
        rw [mul_inv_cancel₀ hδ.ne'] at h
        exact h
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hdl hp0.le
  have hsmall : (∑ p ∈ S, if p ≤ K then 1 / (p : ℝ) else 0) ≤ A := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp'
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp').2; omega)
    · intro p hp' hnot
      positivity
  calc
    _ ≤ ∑ p ∈ S, ((if p ≤ K then 1 / (p : ℝ) else 0) +
        δ * (Real.log p / (p : ℝ))) := Finset.sum_le_sum hpoint
    _ = (∑ p ∈ S, if p ≤ K then 1 / (p : ℝ) else 0) +
        δ * ∑ p ∈ S, Real.log p / (p : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ A + δ * (Real.log 4 * (1 + Real.log x)) :=
      add_le_add hsmall (mul_le_mul_of_nonneg_left
        (covariance_prime_log_reciprocal_subset_le hx S hp hpx) hδ.le)
    _ ≤ A + ε + 1 + ε * Real.log x := by
      rw [← mul_assoc, hδ4]
      nlinarith

private theorem covariance_prime_factor_le_exp {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2 ≤ Real.exp (257 / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hi : 1 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) :=
    one_div_le_one_div_of_le hp0 (by nlinarith)
  have hi' : 256 / (p : ℝ) ^ 2 ≤ 256 / (p : ℝ) := by
    convert mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 256) using 1 <;> ring
  calc
    _ ≤ 1 + 1 / (p : ℝ) + 256 / (p : ℝ) := add_le_add le_rfl hi'
    _ = 257 / (p : ℝ) + 1 := by ring
    _ ≤ _ := Real.add_one_le_exp _

/-- The covariance Euler majorant is bounded by every positive power,
uniformly over all subsets of the actual primes up to the cutoff. -/
theorem covariance_prime_product_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 2 ≤ M → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, (p : ℝ) ≤ M) →
        (∏ p ∈ S, (1 + 1 / (p : ℝ) + 256 / (p : ℝ) ^ 2)) ≤ C * M ^ ε := by
  obtain ⟨C₀, hC₀, hrec⟩ := covariance_prime_reciprocal_small_log (ε / 257) (by positivity)
  refine ⟨Real.exp (257 * C₀), Real.exp_pos _, ?_⟩
  intro M hM S hp hpM
  have hM0 : 0 < M := by linarith
  have he : 257 * (C₀ + ε / 257 * Real.log M) = 257 * C₀ + Real.log M * ε := by ring
  calc
    _ ≤ ∏ p ∈ S, Real.exp (257 / (p : ℝ)) :=
      Finset.prod_le_prod₀ (fun p hmem => by positivity)
        (fun p hmem => covariance_prime_factor_le_exp (hp p hmem))
    _ = Real.exp (257 * ∑ p ∈ S, 1 / (p : ℝ)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hmem
      ring
    _ ≤ Real.exp (257 * (C₀ + ε / 257 * Real.log M)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hrec M hM S hp hpM) (by norm_num))
    _ = Real.exp (257 * C₀) * M ^ ε := by
      rw [he, Real.exp_add, Real.rpow_def_of_pos hM0]

#print axioms covariance_prime_log_reciprocal_sum_eq
#print axioms covariance_prime_log_reciprocal_sum_le
#print axioms covariance_prime_log_reciprocal_subset_le
#print axioms covariance_prime_reciprocal_small_log
#print axioms covariance_prime_product_small_power

end EllipticFirstMoment
