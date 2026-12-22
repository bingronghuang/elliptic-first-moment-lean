import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Polynomial remainders for repeated longitudinal integration by parts

The polynomials below are defined by an explicit recurrence. For an actual
jet f_k with adjacent derivatives, the quotient of the j-th remainder by
1+z differentiates to the (j+1)-st remainder when z'=3z. The recurrence,
differentiation identity and uniform remainder bound are conclusions.

This foundation does not yet identify the jet with iteratedDeriv, specialize
z to 3*alpha*exp(3*x)/t, or prove an iterated integral identity. Those analytic
connections are separate obligations. This source awaits root-controlled
compilation and axiom audit.
-/

namespace EllipticFirstMoment.YoungLongitudinal

open Set Polynomial
open scoped BigOperators

/-- The coefficient of the k-th jet in the j-th remainder. The zero-th
predecessor is explicitly zero; natural subtraction alone would be wrong. -/
noncomputable def coefficient : ℕ → ℕ → Polynomial ℝ
  | 0, k => if k = 0 then 1 else 0
  | j + 1, k =>
      (C 3 * X) * ((1 + X) * (coefficient j k).derivative -
        C ((2 * j + 1 : ℕ) : ℝ) * coefficient j k) +
      (1 + X) * (if k = 0 then 0 else coefficient j (k - 1))

@[simp] theorem coefficient_zero (k : ℕ) :
    coefficient 0 k = if k = 0 then 1 else 0 := rfl

theorem coefficient_eq_zero_of_lt (j k : ℕ) (hjk : j < k) :
    coefficient j k = 0 := by
  induction j generalizing k with
  | zero =>
      have hk : k ≠ 0 := by omega
      simp [coefficient, hk]
  | succ j ih =>
      cases k with
      | zero => omega
      | succ k =>
          have h₁ := ih (k + 1) (by omega)
          have h₂ := ih k (by omega)
          simp [coefficient, h₁, h₂]

theorem coefficient_support_subset (j : ℕ) :
    Function.support (coefficient j) ⊆ (Finset.range (j + 1) : Set ℕ) := by
  intro k hk
  change coefficient j k ≠ 0 at hk
  apply Finset.mem_range.mpr
  by_contra h
  exact hk (coefficient_eq_zero_of_lt j k (by omega))

theorem coefficient_finite_support (j : ℕ) :
    (Function.support (coefficient j)).Finite :=
  (Finset.finite_toSet (Finset.range (j + 1))).subset (coefficient_support_subset j)

theorem coefficient_succ_eval (j k : ℕ) (u : ℝ) :
    (coefficient (j + 1) k).eval u =
      (3 * u) * ((1 + u) * (coefficient j k).derivative.eval u -
        ((2 * j + 1 : ℕ) : ℝ) * (coefficient j k).eval u) +
      (1 + u) * (if k = 0 then 0 else (coefficient j (k - 1)).eval u) := by
  by_cases hk : k = 0 <;> simp [coefficient, hk]

theorem coefficient_succ_eval_complex (j k : ℕ) (u : ℝ) :
    Complex.ofReal ((coefficient (j + 1) k).eval u) =
      ((3 * u : ℝ) : ℂ) *
        (((1 + u : ℝ) : ℂ) * Complex.ofReal ((coefficient j k).derivative.eval u) -
          ((2 * j + 1 : ℕ) : ℂ) * Complex.ofReal ((coefficient j k).eval u)) +
      ((1 + u : ℝ) : ℂ) *
        (if k = 0 then 0 else Complex.ofReal ((coefficient j (k - 1)).eval u)) := by
  rw [coefficient_succ_eval]
  split_ifs <;> push_cast <;> ring

/-- The finite numerator, evaluated on actual complex jet values. -/
noncomputable def numerator (j : ℕ) (u : ℝ) (v : ℕ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (j + 1), Complex.ofReal ((coefficient j k).eval u) * v k

/-- The derivative numerator when u'=3u and the derivative of v_k is v_(k+1). -/
noncomputable def numeratorDerivative (j : ℕ) (u : ℝ) (v : ℕ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (j + 1),
    ((Complex.ofReal ((coefficient j k).derivative.eval u) * ((3 * u : ℝ) : ℂ)) * v k +
      Complex.ofReal ((coefficient j k).eval u) * v (k + 1))

/-- The actual rational remainder; division is used only away from -1
in the differentiation and compact-interval estimates below. -/
noncomputable def remainder (j : ℕ) (u : ℝ) (v : ℕ → ℂ) : ℂ :=
  numerator j u v / ((1 + u : ℝ) : ℂ) ^ (2 * j)

@[simp] theorem remainder_zero (u : ℝ) (v : ℕ → ℂ) :
    remainder 0 u v = v 0 := by
  simp [remainder, numerator, coefficient]

/-- The finite-sum recurrence, including the necessary shift of the jet index. -/
theorem numerator_succ (j : ℕ) (u : ℝ) (v : ℕ → ℂ) :
    numerator (j + 1) u v =
      ((1 + u : ℝ) : ℂ) * numeratorDerivative j u v -
        (((2 * j + 1 : ℕ) : ℂ) * ((3 * u : ℝ) : ℂ)) * numerator j u v := by
  let p : ℕ → ℂ := fun k => Complex.ofReal ((coefficient j k).eval u)
  let dp : ℕ → ℂ := fun k => Complex.ofReal ((coefficient j k).derivative.eval u)
  let d : ℂ := ((1 + u : ℝ) : ℂ)
  let r : ℂ := ((3 * u : ℝ) : ℂ)
  let m : ℂ := ((2 * j + 1 : ℕ) : ℂ)
  let first : ℕ → ℂ := fun k => r * (d * dp k - m * p k) * v k
  let shifted : ℕ → ℂ := fun k =>
    d * (if k = 0 then 0 else p (k - 1)) * v k
  have htop : first (j + 1) = 0 := by
    simp [first, p, dp, coefficient_eq_zero_of_lt j (j + 1) (by omega)]
  have hshift : (∑ k ∈ Finset.range (j + 2), shifted k) =
      d * (∑ k ∈ Finset.range (j + 1), p k * v (k + 1)) := by
    rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_range_succ']
    simp [shifted, Finset.mul_sum, mul_assoc]
  calc
    numerator (j + 1) u v =
        ∑ k ∈ Finset.range (j + 2), (first k + shifted k) := by
      unfold numerator
      apply Finset.sum_congr rfl
      intro k hk
      rw [coefficient_succ_eval_complex]
      dsimp only [first, shifted, p, dp, d, r, m]
      ring
    _ = (∑ k ∈ Finset.range (j + 1), first k) +
        d * (∑ k ∈ Finset.range (j + 1), p k * v (k + 1)) := by
      rw [Finset.sum_add_distrib,
        show j + 2 = (j + 1) + 1 by omega,
        Finset.sum_range_succ, htop, add_zero]
      exact congrArg ((∑ k ∈ Finset.range (j + 1), first k) + ·) hshift
    _ = _ := by
      change (∑ k ∈ Finset.range (j + 1), first k) +
        d * (∑ k ∈ Finset.range (j + 1), p k * v (k + 1)) =
          d * (∑ k ∈ Finset.range (j + 1),
            ((dp k * r) * v k + p k * v (k + 1))) -
            (m * r) * (∑ k ∈ Finset.range (j + 1), p k * v k)
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [first]
      ring

/-- Differentiate the actual finite numerator, with only the adjacent
derivatives through the required jet order as hypotheses. -/
theorem numerator_hasDerivAt (j : ℕ) {z : ℝ → ℝ} {f : ℕ → ℝ → ℂ} {x : ℝ}
    (hz : HasDerivAt z (3 * z x) x)
    (hf : ∀ k : ℕ, k ≤ j → HasDerivAt (f k) (f (k + 1) x) x) :
    HasDerivAt (fun y => numerator j (z y) (fun k => f k y))
      (numeratorDerivative j (z x) (fun k => f k x)) x := by
  unfold numerator numeratorDerivative
  apply HasDerivAt.fun_sum
  intro k hk
  have hp : HasDerivAt (fun y : ℝ => Complex.ofReal ((coefficient j k).eval (z y)))
      (Complex.ofReal ((coefficient j k).derivative.eval (z x)) * ((3 * z x : ℝ) : ℂ)) x := by
    simpa only [Function.comp_def, Complex.ofReal_mul] using!
      (((coefficient j k).hasDerivAt (z x)).comp x hz).ofReal_comp
  simpa only [Pi.mul_apply] using!
    hp.mul (hf k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- Quotient differentiation with one extra denominator power factored out. -/
theorem quotient_power_hasDerivAt (n : ℕ) {N D : ℝ → ℂ} {N' D' : ℂ} {x : ℝ}
    (hN : HasDerivAt N N' x) (hD : HasDerivAt D D' x) (hD0 : D x ≠ 0) :
    HasDerivAt (fun y => N y / D y ^ (n + 1))
      ((D x * N' - ((n + 1 : ℕ) : ℂ) * D' * N x) / D x ^ (n + 2)) x := by
  convert! hN.div (hD.pow (n + 1)) (pow_ne_zero (n + 1) hD0) using 1 <;>
    (try funext y) <;>
    simp only [Pi.div_apply, Pi.pow_apply, Nat.add_sub_cancel, pow_succ] <;>
    field_simp [hD0] <;> ring

/-- The genuine first quotient derivative equals the explicitly constructed
next remainder. No remainder or derivative identity is an input. -/
theorem remainder_quotient_hasDerivAt (j : ℕ)
    {z : ℝ → ℝ} {f : ℕ → ℝ → ℂ} {x : ℝ}
    (hz : HasDerivAt z (3 * z x) x)
    (hf : ∀ k : ℕ, k ≤ j → HasDerivAt (f k) (f (k + 1) x) x)
    (hz0 : 1 + z x ≠ 0) :
    HasDerivAt
      (fun y => remainder j (z y) (fun k => f k y) / ((1 + z y : ℝ) : ℂ))
      (remainder (j + 1) (z x) (fun k => f k x)) x := by
  have hd : HasDerivAt (fun y : ℝ => ((1 + z y : ℝ) : ℂ))
      ((3 * z x : ℝ) : ℂ) x := by
    simpa only [zero_add] using! ((hasDerivAt_const x 1).add hz).ofReal_comp
  have hd0 : ((1 + z x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0
  have hfun :
      (fun y => remainder j (z y) (fun k => f k y) / ((1 + z y : ℝ) : ℂ)) =
      (fun y => numerator j (z y) (fun k => f k y) /
        ((1 + z y : ℝ) : ℂ) ^ (2 * j + 1)) := by
    funext y
    simp only [remainder, div_div, pow_succ]
  rw [hfun]
  have hnext : remainder (j + 1) (z x) (fun k => f k x) =
      ((((1 + z x : ℝ) : ℂ) * numeratorDerivative j (z x) (fun k => f k x) -
        ((2 * j + 1 : ℕ) : ℂ) * ((3 * z x : ℝ) : ℂ) *
          numerator j (z x) (fun k => f k x)) /
        ((1 + z x : ℝ) : ℂ) ^ (2 * j + 2)) := by
    rw [remainder, numerator_succ, show 2 * (j + 1) = 2 * j + 2 by omega]
  rw [hnext]
  exact quotient_power_hasDerivAt (2 * j) (numerator_hasDerivAt j hz hf) hd hd0

/-- The coefficients are bounded on the fixed compact interval by a
constant selected before all phase, amplitude and jet parameters. -/
theorem coefficient_compact_bound (j : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ, k ≤ j → ∀ u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |(coefficient j k).eval u| ≤ B := by
  let S : ℝ → ℝ := fun u =>
    ∑ k ∈ Finset.range (j + 1), ‖(coefficient j k).eval u‖
  have hS : Continuous S := by
    dsimp only [S]
    exact continuous_finsetSum _ (fun k _ => (coefficient j k).continuous.norm)
  have hS0 (u : ℝ) : 0 ≤ S u := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_Icc : IsCompact (Icc (-(1 / 2 : ℝ)) (1 / 2))).exists_bound_of_continuousOn
      hS.continuousOn
  refine ⟨max C₀ 1, le_max_right _ _, ?_⟩
  intro k hk u hu
  have hsum : S u ≤ C₀ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hS0 u)] using hC₀ u hu
  calc
    |(coefficient j k).eval u| = ‖(coefficient j k).eval u‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ S u := Finset.single_le_sum (fun i _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    _ ≤ C₀ := hsum
    _ ≤ max C₀ 1 := le_max_left _ _

/-- The complete finite remainder is bounded linearly by the jet bound.
Its constant depends only on j, and the case M=0 is included. -/
theorem remainder_compact_bound (j : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      ∀ M : ℝ, 0 ≤ M → ∀ v : ℕ → ℂ,
        (∀ k : ℕ, k ≤ j → ‖v k‖ ≤ M) → ‖remainder j u v‖ ≤ C₀ * M := by
  obtain ⟨B, hB, hb⟩ := coefficient_compact_bound j
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨(2 : ℝ) ^ (2 * j) * ((j + 1 : ℕ) : ℝ) * B, by positivity, ?_⟩
  intro u hu M hM v hv
  have hd : (1 / 2 : ℝ) ≤ ‖((1 + u : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hu.1] : 0 < 1 + u)]
    linarith [hu.1]
  have hd0 : 0 < ‖((1 + u : ℝ) : ℂ)‖ := lt_of_lt_of_le (by norm_num) hd
  have hnum : ‖numerator j u v‖ ≤ ((j + 1 : ℕ) : ℝ) * B * M := by
    calc
      ‖numerator j u v‖ ≤ ∑ k ∈ Finset.range (j + 1),
          ‖Complex.ofReal ((coefficient j k).eval u) * v k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (j + 1), B * M := by
        apply Finset.sum_le_sum
        intro k hk
        have hkj := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hb k hkj u hu) (hv k hkj) (norm_nonneg _) hB0.le
      _ = _ := by simp [mul_assoc]
  have hden : 1 ≤ (2 : ℝ) ^ (2 * j) * ‖((1 + u : ℝ) : ℂ)‖ ^ (2 * j) := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * ‖((1 + u : ℝ) : ℂ)‖)
  rw [remainder, norm_div, norm_pow]
  apply (div_le_iff₀ (pow_pos hd0 _)).mpr
  calc
    ‖numerator j u v‖ ≤ ((j + 1 : ℕ) : ℝ) * B * M := hnum
    _ ≤ (((j + 1 : ℕ) : ℝ) * B * M) *
        ((2 : ℝ) ^ (2 * j) * ‖((1 + u : ℝ) : ℂ)‖ ^ (2 * j)) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ) * B * M)
    _ = _ := by ring

#print axioms coefficient
#print axioms coefficient_zero
#print axioms coefficient_eq_zero_of_lt
#print axioms coefficient_support_subset
#print axioms coefficient_finite_support
#print axioms coefficient_succ_eval
#print axioms coefficient_succ_eval_complex
#print axioms numerator
#print axioms numeratorDerivative
#print axioms remainder
#print axioms remainder_zero
#print axioms numerator_succ
#print axioms numerator_hasDerivAt
#print axioms quotient_power_hasDerivAt
#print axioms remainder_quotient_hasDerivAt
#print axioms coefficient_compact_bound
#print axioms remainder_compact_bound

end EllipticFirstMoment.YoungLongitudinal
