import EllipticFirstMoment.ActualSignedDualCauchy

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The actual signed dual in covariance Mellin normalization

The individual smoothing length is N_E*d^2*k/U. Its exponential scale
is N_E*k/(2*pi*U), multiplied by d^2. The identities below establish
this normalization for the actual coefficients, remove the zero index,
and apply the already proved exponential tail and finite-family Mellin
smoothing theorems to the same fixed v,k,r twist sum.

The model subset is enlarged only after squaring a finite polynomial.
No covariance bound or truncation-negligibility claim is assumed.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open MeasureTheory
open scoped BigOperators Classical

noncomputable def actualDeletedCovarianceScale (E : ShortModel) (k : ℕ) (U : ℝ) : ℝ :=
  (ellipticFEConductor E.curve : ℝ) * k / (2 * Real.pi * U)

noncomputable def actualDeletedCovariancePolynomial (D : Finset ℕ) (v k r : ℕ)
    (U : ℝ) (N : ℕ) (E : ShortModel) : ℂ :=
  ∑ d ∈ D, ∑ n ∈ Finset.Icc 1 N,
    actualCovarianceCoefficient (deletedTwistCovarianceWeight v k r) E d n *
      (Real.exp (-((n : ℝ) / (actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2))) : ℂ)

/-- This identity is valid also at zero denominators under Lean's
field convention. Positive scales are asserted separately below. -/
theorem actual_deleted_covariance_kernel (E : ShortModel) (k d n : ℕ) (U : ℝ) :
    -(2 * Real.pi * (n : ℝ) /
      ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)) =
      -(n : ℝ) / (actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2) := by
  simp only [actualDeletedCovarianceScale, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem actualDeletedCovarianceScale_pos (hFE : EllipticFunctionalEquationInput)
    (E : ShortModel) (hΔ : E.discriminant ≠ 0) {k : ℕ} (hk : 0 < k)
    {U : ℝ} (hU : 0 < U) : 0 < actualDeletedCovarianceScale E k U := by
  have hN := (ellipticFEConductor_spec (hFE E.curve (E.curve_isElliptic hΔ))).positive
  unfold actualDeletedCovarianceScale
  positivity

theorem actualDeletedCovarianceSum_eq_exponential
    (D : Finset ℕ) (v k r : ℕ) (U : ℝ) (E : ShortModel) :
    actualDeletedCovarianceSum D v k r U E =
      ∑ d ∈ D, deletedTwistCovarianceWeight v k r d * (jacobiSym E.discriminant d : ℂ) *
        ∑' n : ℕ, ((E.curve.LFunction n : ℂ) / (n : ℂ)) *
          (jacobiSym (n : ℤ) d : ℂ) *
          (Real.exp (-(n : ℝ) / (actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2)) : ℂ) := by
  unfold actualDeletedCovarianceSum actualSmoothedPolynomial
  apply Finset.sum_congr rfl
  intro d _hd
  congr 1
  apply tsum_congr
  intro n
  rw [actual_deleted_covariance_kernel]

/-- The coefficient at n=0 vanishes, so truncation by range N+1
is exactly the positive-index polynomial used by covariance smoothing. -/
theorem actualDeletedCovariancePolynomial_eq_range
    (D : Finset ℕ) (v k r : ℕ) (U : ℝ) (N : ℕ) (E : ShortModel) :
    actualDeletedCovariancePolynomial D v k r U N E =
      ∑ d ∈ D, deletedTwistCovarianceWeight v k r d * (jacobiSym E.discriminant d : ℂ) *
        ∑ n ∈ Finset.range (N + 1), ((E.curve.LFunction n : ℂ) / (n : ℂ)) *
          (jacobiSym (n : ℤ) d : ℂ) *
          (Real.exp (-(n : ℝ) / (actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2)) : ℂ) := by
  unfold actualDeletedCovariancePolynomial
  apply Finset.sum_congr rfl
  intro d _hd
  rw [Finset.mul_sum]
  have hzero : (∑ n ∈ Finset.Icc 1 N,
      actualCovarianceCoefficient (deletedTwistCovarianceWeight v k r) E d n *
        (Real.exp (-((n : ℝ) / (actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2))) : ℂ)) =
      ∑ n ∈ Finset.range (N + 1),
        actualCovarianceCoefficient (deletedTwistCovarianceWeight v k r) E d n *
          (Real.exp (-((n : ℝ) / (actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2))) : ℂ) := by
    apply Finset.sum_subset
    · intro n hn
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
    · intro n hn hnot
      have hn0 : n = 0 := by
        have hnN := Finset.mem_range.mp hn
        simp only [Finset.mem_Icc] at hnot
        omega
      subst n
      simp only [actualCovarianceCoefficient, Nat.cast_zero, div_zero, mul_zero, zero_mul]
  rw [hzero]
  apply Finset.sum_congr rfl
  intro n _hn
  simp only [actualCovarianceCoefficient, neg_div]
  ring

/-- The actual infinite covariance sum and its finite polynomial differ
by the explicitly proved exponential tail, with the twist cardinality
retained. No implicit limit interchange is used. -/
theorem actualDeletedCovarianceSum_truncation_le
    (hH : PrimeCubicHasseInput) (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (D : Finset ℕ) (v k r : ℕ) (U : ℝ) {L R : ℝ} (hL : 0 < L)
    (hV : ∀ d ∈ D, 0 < actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2)
    (hVL : ∀ d ∈ D, actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ L) :
    ‖actualDeletedCovarianceSum D v k r U E -
      actualDeletedCovariancePolynomial D v k r U ⌊R⌋₊ E‖ ≤
      (D.card : ℝ) * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)) := by
  have h := actual_covariance_twist_tail_le hH E hE hΔ D
    (deletedTwistCovarianceWeight v k r)
    (fun d _hd => norm_deletedTwistCovarianceWeight_le_one v k r d)
    (fun d => actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2) hL hV hVL (R := R)
  rw [actualDeletedCovarianceSum_eq_exponential, actualDeletedCovariancePolynomial_eq_range]
  simpa only [mul_sub, Finset.sum_sub_distrib] using h

/-- Finite-family Mellin smoothing for this actual fixed v,k,r object.
The larger family appears only in a nonnegative square of the formal
polynomial. The geometric upper bound for N_E*k/(2*pi*U) remains explicit. -/
theorem actualDeletedCovariancePolynomial_moment_le
    (hFE : EllipticFunctionalEquationInput)
    (s t : Finset ShortModel) (hst : s ⊆ t)
    (hprimitive : ∀ E ∈ s, E.Primitive) (hΔ : ∀ E ∈ s, E.discriminant ≠ 0)
    (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (N v k r : ℕ) (hk : 0 < k)
    {U : ℝ} (hU : 0 < U) (W : ShortModel → ℝ) (hW : ∀ E ∈ t, 0 ≤ W E)
    {Vmax σ : ℝ} (hVmax : 0 < Vmax)
    (hscale : ∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    (∑ E ∈ s, W E * ‖actualDeletedCovariancePolynomial D v k r U N E‖ ^ 2) ≤
      (1 / (2 * Real.pi)) ^ 2 * (3 * Real.pi / σ) * Vmax ^ (2 * σ) *
        ∫ u : ℝ, ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ *
          ∑ E ∈ t, W E *
            ‖twistMellinPolynomial D (Finset.Icc 1 N)
              (formalCovarianceCoefficient (deletedTwistCovarianceWeight v k r) E) σ u‖ ^ 2 := by
  exact actual_covariance_family_smoothing_le s t hst hprimitive hΔ D (Finset.Icc 1 N)
    hD (fun n hn => (Finset.mem_Icc.mp hn).1) (deletedTwistCovarianceWeight v k r)
    W (fun E => actualDeletedCovarianceScale E k U) hW
    (fun E hE => actualDeletedCovarianceScale_pos hFE E (hΔ E hE) hk hU)
    hVmax hscale hσ hσ₁

#print axioms actualDeletedCovarianceScale
#print axioms actualDeletedCovariancePolynomial
#print axioms actual_deleted_covariance_kernel
#print axioms actualDeletedCovarianceScale_pos
#print axioms actualDeletedCovarianceSum_eq_exponential
#print axioms actualDeletedCovariancePolynomial_eq_range
#print axioms actualDeletedCovarianceSum_truncation_le
#print axioms actualDeletedCovariancePolynomial_moment_le

end EllipticFirstMoment
