import EllipticFirstMoment.ActualExponentialTruncation
import EllipticFirstMoment.CovarianceFamilySmoothing
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! The covariance smoothing step on actual primitive elliptic models.
Only the nonnegative finite polynomial sum is enlarged to all integer models.
The coefficient identification is proved, not an input. No covariance estimate
or conductor bound is assumed here. Development draft pending compilation. -/

namespace EllipticFirstMoment

open MeasureTheory

theorem norm_jacobi_intCast_le_one (a : ℤ) (d : ℕ) :
    ‖(jacobiSym a d : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy a d with h | h | h <;> simp [h]

noncomputable def formalCovarianceCoefficient (b : ℕ → ℂ)
    (E : ShortModel) (d n : ℕ) : ℂ :=
  b d * (jacobiSym E.discriminant d : ℂ) *
    formalTwistedCentralCoefficient E.a E.b (fun m => (jacobiSym (m : ℤ) d : ℂ)) n

noncomputable def actualCovarianceCoefficient (b : ℕ → ℂ)
    (E : ShortModel) (d n : ℕ) : ℂ :=
  b d * (jacobiSym E.discriminant d : ℂ) *
    (((E.curve.LFunction n : ℂ) / (n : ℂ)) * (jacobiSym (n : ℤ) d : ℂ))

theorem formalCovarianceCoefficient_eq_actual (b : ℕ → ℂ)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0) (d n : ℕ) :
    formalCovarianceCoefficient b E d n = actualCovarianceCoefficient b E d n := by
  simp only [formalCovarianceCoefficient, actualCovarianceCoefficient,
    formalTwistedCentralCoefficient_eq_actual E hE hΔ]

/-- The varying positive scale may be the actual N_E*k/(2*pi*U).
Its imaginary power disappears before extending the polynomial family. -/
theorem actual_covariance_family_smoothing_le
    (s t : Finset ShortModel) (hst : s ⊆ t)
    (hprimitive : ∀ E ∈ s, E.Primitive)
    (hnonsingular : ∀ E ∈ s, E.discriminant ≠ 0)
    (D S : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (b : ℕ → ℂ) (W V : ShortModel → ℝ) (hW : ∀ E ∈ t, 0 ≤ W E)
    {Vmax σ : ℝ} (hV : ∀ E ∈ s, 0 < V E) (hVmax : 0 < Vmax)
    (hscale : ∀ E ∈ s, V E ≤ Vmax) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    (∑ E ∈ s, W E * ‖∑ d ∈ D, ∑ n ∈ S,
      actualCovarianceCoefficient b E d n *
        (Real.exp (-((n : ℝ) / (V E * (d : ℝ) ^ 2))) : ℂ)‖ ^ 2) ≤
      (1 / (2 * Real.pi)) ^ 2 * (3 * Real.pi / σ) * Vmax ^ (2 * σ) *
        ∫ u : ℝ, ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ *
          ∑ E ∈ t, W E *
            ‖twistMellinPolynomial D S (formalCovarianceCoefficient b E) σ u‖ ^ 2 := by
  have h := finite_twist_family_smoothing_le s t hst D S hD hS
    (formalCovarianceCoefficient b) W V hW hV hVmax hscale hσ hσ₁
  have heq : (∑ E ∈ s, W E * ‖∑ d ∈ D, ∑ n ∈ S,
      formalCovarianceCoefficient b E d n *
        (Real.exp (-((n : ℝ) / (V E * (d : ℝ) ^ 2))) : ℂ)‖ ^ 2) =
      ∑ E ∈ s, W E * ‖∑ d ∈ D, ∑ n ∈ S,
        actualCovarianceCoefficient b E d n *
          (Real.exp (-((n : ℝ) / (V E * (d : ℝ) ^ 2))) : ℂ)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro E hE
    simp_rw [formalCovarianceCoefficient_eq_actual b E (hprimitive E hE)
      (hnonsingular E hE)]
  rw [heq] at h
  exact h

/-- The omitted actual exponential tails, summed over the full finite twist
family. All d-dependent lengths are bounded by one common L, and the number
of twists is retained explicitly. -/
theorem actual_covariance_twist_tail_le (hH : PrimeCubicHasseInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    (D : Finset ℕ) (b : ℕ → ℂ) (hb : ∀ d ∈ D, ‖b d‖ ≤ 1)
    (V : ℕ → ℝ) {L R : ℝ} (hL : 0 < L)
    (hV : ∀ d ∈ D, 0 < V d) (hVL : ∀ d ∈ D, V d ≤ L) :
    ‖∑ d ∈ D, b d * (jacobiSym E.discriminant d : ℂ) *
      ((∑' n : ℕ, ((E.curve.LFunction n : ℂ) / (n : ℂ)) *
          (jacobiSym (n : ℤ) d : ℂ) * (Real.exp (-(n : ℝ) / V d) : ℂ)) -
        ∑ n ∈ Finset.range (⌊R⌋₊ + 1),
          ((E.curve.LFunction n : ℂ) / (n : ℂ)) *
            (jacobiSym (n : ℤ) d : ℂ) * (Real.exp (-(n : ℝ) / V d) : ℂ))‖ ≤
      (D.card : ℝ) * ((2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L)) := by
  calc
    _ ≤ ∑ d ∈ D, ‖b d * (jacobiSym E.discriminant d : ℂ) *
        ((∑' n : ℕ, ((E.curve.LFunction n : ℂ) / (n : ℂ)) *
            (jacobiSym (n : ℤ) d : ℂ) * (Real.exp (-(n : ℝ) / V d) : ℂ)) -
          ∑ n ∈ Finset.range (⌊R⌋₊ + 1),
            ((E.curve.LFunction n : ℂ) / (n : ℂ)) *
              (jacobiSym (n : ℤ) d : ℂ) * (Real.exp (-(n : ℝ) / V d) : ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _d ∈ D, (2 * L) * Real.exp (-R / (2 * L)) * (1 + 2 * L) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_mul]
      have hbχ : ‖b d * (jacobiSym E.discriminant d : ℂ)‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_mul (hb d hd) (norm_jacobi_intCast_le_one _ _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_of_le_one_left (norm_nonneg _) hbχ).trans
        (actual_coefficient_exponential_tail_le hH E hE hΔ
          (fun n => (jacobiSym (n : ℤ) d : ℂ))
          (fun n => norm_jacobi_intCast_le_one (n : ℤ) d) hL (hV d hd) (hVL d hd)).2
    _ = _ := by simp

#print axioms norm_jacobi_intCast_le_one
#print axioms formalCovarianceCoefficient
#print axioms actualCovarianceCoefficient
#print axioms formalCovarianceCoefficient_eq_actual
#print axioms actual_covariance_family_smoothing_le
#print axioms actual_covariance_twist_tail_le

end EllipticFirstMoment
