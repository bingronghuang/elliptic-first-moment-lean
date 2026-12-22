import EllipticFirstMoment.GammaLogSmoothing
import EllipticFirstMoment.ActualCovarianceSmoothing
import EllipticFirstMoment.ActualSignedDualSmoothing

set_option autoImplicit false

/-! The actual Mellin smoothing proofs with an explicit Gamma mass.
The model-dependent conductor remains on the actual family. Only the
nonnegative squared polynomial is enlarged. These are generalizations
of existing proofs, and require fresh compilation. -/

namespace EllipticFirstMoment
open MeasureTheory

theorem finite_twist_smoothing_sq_le_of_mass (D S : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℕ → ℂ) {V σ MΓ : ℝ}
    (hV : 0 < V) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hΓ : 0 < MΓ)
    (hMass : (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ) :
    ‖∑ d ∈ D, ∑ n ∈ S, a d n *
      (Real.exp (-((n : ℝ) / (V * (d : ℝ) ^ 2))) : ℂ)‖ ^ 2 ≤
      (1 / (2 * Real.pi)) ^ 2 * MΓ * V ^ (2 * σ) *
        ∫ t : ℝ, ‖twistMellinPolynomial D S a σ t‖ ^ 2 *
          ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  let P := twistMellinPolynomial D S a σ
  let Q (t : ℝ) := (V : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * P t
  have hP : Continuous P := twistMellinPolynomial_continuous D S hD hS a σ
  have hQ : Continuous Q :=
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hV.ne'))).mul hP
  have hbound (t : ℝ) : ‖Q t‖ ≤ V ^ σ * twistMellinCoefficientMass D S a σ := by
    dsimp only [Q]
    rw [covariance_mellin_scale_norm hV]
    exact mul_le_mul_of_nonneg_left (twistMellinPolynomial_norm_le D S hD hS a σ t)
      (Real.rpow_nonneg hV.le _)
  have hc := Gamma_integral_norm_sq_le_of_mass hσ hσ₁ hΓ hMass hQ hbound
  have hpow : (V ^ σ) ^ (2 : ℕ) = V ^ (2 * σ) := by
    rw [← Real.rpow_mul_natCast hV.le]
    congr 1
    norm_num
    ring
  have hqnorm (t : ℝ) : ‖Q t‖ ^ 2 = V ^ (2 * σ) * ‖P t‖ ^ 2 := by
    dsimp only [Q]
    rw [covariance_mellin_scale_norm hV, mul_pow, hpow]
  simp_rw [hqnorm] at hc
  have he (t : ℝ) : V ^ (2 * σ) * ‖P t‖ ^ 2 *
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      V ^ (2 * σ) * (‖P t‖ ^ 2 *
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
  simp_rw [he] at hc
  rw [integral_const_mul] at hc
  rw [finite_twist_exponential_mellin D S hD hS a hV hσ hσ₁]
  have hi : (∫ t : ℝ, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
      (V : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        twistMellinPolynomial D S a σ t) =
      ∫ t : ℝ, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) * Q t := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by dsimp [Q, P]; ring)
  change ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ t : ℝ, Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
      (V : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        twistMellinPolynomial D S a σ t)‖ ^ 2 ≤ _
  rw [hi, norm_mul, Complex.norm_of_nonneg (by positivity), mul_pow]
  convert mul_le_mul_of_nonneg_left hc (sq_nonneg (1 / (2 * Real.pi))) using 1 <;> ring

theorem finite_twist_family_smoothing_le_of_mass {ι : Type*}
    (s t : Finset ι) (hst : s ⊆ t) (D S : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (a : ι → ℕ → ℕ → ℂ) (W V : ι → ℝ)
    (hW : ∀ i ∈ t, 0 ≤ W i) {Vmax σ MΓ : ℝ}
    (hV : ∀ i ∈ s, 0 < V i) (hVmax : 0 < Vmax)
    (hscale : ∀ i ∈ s, V i ≤ Vmax) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hΓ : 0 < MΓ)
    (hMass : (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ) :
    (∑ i ∈ s, W i * ‖∑ d ∈ D, ∑ n ∈ S, a i d n *
      (Real.exp (-((n : ℝ) / (V i * (d : ℝ) ^ 2))) : ℂ)‖ ^ 2) ≤
      (1 / (2 * Real.pi)) ^ 2 * MΓ * Vmax ^ (2 * σ) *
        ∫ u : ℝ, ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ *
          ∑ i ∈ t, W i * ‖twistMellinPolynomial D S (a i) σ u‖ ^ 2 := by
  classical
  let G (u : ℝ) := ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖
  let P (i : ι) := twistMellinPolynomial D S (a i) σ
  let K := (1 / (2 * Real.pi)) ^ 2 * MΓ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hInt (i : ι) : Integrable (fun u : ℝ => ‖P i u‖ ^ 2 * G u) :=
    Gamma_weighted_sq_integrable hσ hσ₁
      (twistMellinPolynomial_continuous D S hD hS (a i) σ)
      (twistMellinPolynomial_norm_le D S hD hS (a i) σ)
  have hnonneg (i : ι) : 0 ≤ ∫ u : ℝ, ‖P i u‖ ^ 2 * G u :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have hsumInt (r : Finset ι) :
      (∑ i ∈ r, W i * ∫ u : ℝ, ‖P i u‖ ^ 2 * G u) =
        ∫ u : ℝ, G u * ∑ i ∈ r, W i * ‖P i u‖ ^ 2 := by
    calc
      _ = ∫ u : ℝ, ∑ i ∈ r, W i * (‖P i u‖ ^ 2 * G u) := by
        rw [integral_finsetSum r (fun i _ => (hInt i).const_mul (W i))]
        simp_rw [integral_const_mul]
      _ = _ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro u
        dsimp only
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  calc
    _ ≤ ∑ i ∈ s, W i * (K * Vmax ^ (2 * σ) *
        ∫ u : ℝ, ‖P i u‖ ^ 2 * G u) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hW i (hst hi))
      calc
        _ ≤ K * (V i) ^ (2 * σ) * ∫ u : ℝ, ‖P i u‖ ^ 2 * G u :=
          finite_twist_smoothing_sq_le_of_mass D S hD hS (a i) (hV i hi) hσ hσ₁ hΓ hMass
        _ ≤ K * Vmax ^ (2 * σ) * ∫ u : ℝ, ‖P i u‖ ^ 2 * G u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hV i hi).le (hscale i hi) (by positivity)) hK)
            (hnonneg i)
    _ = (K * Vmax ^ (2 * σ)) *
        ∑ i ∈ s, W i * ∫ u : ℝ, ‖P i u‖ ^ 2 * G u := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ (K * Vmax ^ (2 * σ)) *
        ∑ i ∈ t, W i * ∫ u : ℝ, ‖P i u‖ ^ 2 * G u :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hst
          (fun i hi _ => mul_nonneg (hW i hi) (hnonneg i)))
        (mul_nonneg hK (Real.rpow_nonneg hVmax.le _))
    _ = _ := by rw [hsumInt]

theorem actual_covariance_family_smoothing_le_of_mass
    (s t : Finset ShortModel) (hst : s ⊆ t)
    (hprimitive : ∀ E ∈ s, E.Primitive)
    (hnonsingular : ∀ E ∈ s, E.discriminant ≠ 0)
    (D S : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (hS : ∀ n ∈ S, 0 < n)
    (b : ℕ → ℂ) (W V : ShortModel → ℝ) (hW : ∀ E ∈ t, 0 ≤ W E)
    {Vmax σ MΓ : ℝ} (hV : ∀ E ∈ s, 0 < V E) (hVmax : 0 < Vmax)
    (hscale : ∀ E ∈ s, V E ≤ Vmax) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hΓ : 0 < MΓ)
    (hMass : (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ) :
    (∑ E ∈ s, W E * ‖∑ d ∈ D, ∑ n ∈ S,
      actualCovarianceCoefficient b E d n *
        (Real.exp (-((n : ℝ) / (V E * (d : ℝ) ^ 2))) : ℂ)‖ ^ 2) ≤
      (1 / (2 * Real.pi)) ^ 2 * MΓ * Vmax ^ (2 * σ) *
        ∫ u : ℝ, ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ *
          ∑ E ∈ t, W E *
            ‖twistMellinPolynomial D S (formalCovarianceCoefficient b E) σ u‖ ^ 2 := by
  have h := finite_twist_family_smoothing_le_of_mass s t hst D S hD hS
    (formalCovarianceCoefficient b) W V hW hV hVmax hscale hσ hσ₁ hΓ hMass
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


theorem actualDeletedCovariancePolynomial_moment_le_of_mass
    (hFE : EllipticFunctionalEquationInput)
    (s t : Finset ShortModel) (hst : s ⊆ t)
    (hprimitive : ∀ E ∈ s, E.Primitive) (hΔ : ∀ E ∈ s, E.discriminant ≠ 0)
    (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (N v k r : ℕ) (hk : 0 < k)
    {U : ℝ} (hU : 0 < U) (W : ShortModel → ℝ) (hW : ∀ E ∈ t, 0 ≤ W E)
    {Vmax σ MΓ : ℝ} (hVmax : 0 < Vmax)
    (hscale : ∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hΓ : 0 < MΓ)
    (hMass : (∫ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ MΓ) :
    (∑ E ∈ s, W E * ‖actualDeletedCovariancePolynomial D v k r U N E‖ ^ 2) ≤
      (1 / (2 * Real.pi)) ^ 2 * MΓ * Vmax ^ (2 * σ) *
        ∫ u : ℝ, ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ *
          ∑ E ∈ t, W E *
            ‖twistMellinPolynomial D (Finset.Icc 1 N)
              (formalCovarianceCoefficient (deletedTwistCovarianceWeight v k r) E) σ u‖ ^ 2 := by
  exact actual_covariance_family_smoothing_le_of_mass s t hst hprimitive hΔ D (Finset.Icc 1 N)
    hD (fun n hn => (Finset.mem_Icc.mp hn).1) (deletedTwistCovarianceWeight v k r)
    W (fun E => actualDeletedCovarianceScale E k U) hW
    (fun E hE => actualDeletedCovarianceScale_pos hFE E (hΔ E hE) hk hU)
    hVmax hscale hσ hσ₁ hΓ hMass

#print axioms actualDeletedCovariancePolynomial_moment_le_of_mass
#print axioms finite_twist_smoothing_sq_le_of_mass
#print axioms finite_twist_family_smoothing_le_of_mass
#print axioms actual_covariance_family_smoothing_le_of_mass

end EllipticFirstMoment
