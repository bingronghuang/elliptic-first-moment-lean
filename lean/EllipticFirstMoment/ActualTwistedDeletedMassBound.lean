import EllipticFirstMoment.ActualLargeConductorDual
import EllipticFirstMoment.BoundedHeightLinear

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# The actual twisted deleted dual with the full compact family mass

For height at least two, the true varying-length second moment and the
compact model count give the full-family bound. At smaller heights the
support lies in one fixed integer box and the actual linear smoothing
bound is used. Every finite deletion index is summed in both branches.
These are estimates of the actual dual, with no central-moment input.
Development source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem compact_scaledModelWeight_bounded_mass (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 < Y → Y ≤ 2 → ∀ s : Finset ShortModel,
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      (∑ E ∈ s, (scaledModelWeight w Y E).re) ≤ C := by
  obtain ⟨R, hR, hcoord⟩ := compact_scaledModelWeight_coordinate_bounds hc
  obtain ⟨W, hW, hweight⟩ := compact_scaledModelWeight_norm_bound hw hc
  refine ⟨W * (4 * R + 1) ^ 2, by positivity, ?_⟩
  intro Y hY hY2 s hs
  have ha : Y ^ (1 / 3 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hY.le hY2 (by norm_num)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hb : Y ^ (1 / 2 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hY.le hY2 (by norm_num)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hcard := ActualWeightedSmoothedBound.model_card_le
    (by positivity : 0 ≤ 2 * R) (by positivity : 0 ≤ 2 * R) s (by
      intro E hE
      have he := hcoord Y hY E (hs E hE)
      exact ⟨he.1.trans ((mul_le_mul_of_nonneg_left ha hR.le).trans_eq (mul_comm _ _)),
        he.2.trans ((mul_le_mul_of_nonneg_left hb hR.le).trans_eq (mul_comm _ _))⟩)
  calc
    _ ≤ ∑ _E ∈ s, W := Finset.sum_le_sum
      (fun E hE => (Complex.re_le_norm _).trans (hweight Y E))
    _ = (s.card : ℝ) * W := by simp
    _ ≤ ((2 * (2 * R) + 1) * (2 * (2 * R) + 1)) * W :=
      mul_le_mul_of_nonneg_right hcard hW.le
    _ = _ := by ring

/-- The original signed family at height Y>=2, with the actual compact
mass inserted into the proved varying-length moment. -/
theorem actual_twisted_deleted_family_full_mass_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y V : ℝ, 2 ≤ Y → 0 < V →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      ∀ d v : ℕ, d.Prime → d % 24 = 1 → 0 < v → v.Coprime 6 →
      (∀ E ∈ s, ¬ (d : ℤ) ∣ E.discriminant) → ∀ U : ℝ,
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        0 < (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U) →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U ≤ V) →
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
        C * (v : ℝ) ^ η * Y ^ (5 / 6 : ℝ) * (Y * (1 + V)) ^ η *
          (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbound⟩ := actual_twisted_deleted_family_smoothing_bound
    poisson hMS hH hFE hTw hη w hw hw0
  obtain ⟨C₁, hC₁, hmass⟩ := compact_scaledModelWeight_mass_bound w w.continuous hc
  refine ⟨C₀ * Real.sqrt C₁, by positivity, ?_⟩
  intro Y V hY hV s hs hweight d v hd hd24 hv hv6 hgood U hT hTV
  have hYpos : 0 < Y := by linarith
  have hypow : (Y ^ (5 / 12 : ℝ)) ^ 2 = Y ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_mul_natCast hYpos.le]
    norm_num
  have hm : Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re) ≤
      Real.sqrt C₁ * Y ^ (5 / 12 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hC₁.le, hypow] using hmass Y (by linarith) s hweight
  have hb := hbound Y V hY hV s hs d v hd hd24 hv hv6 hgood U hT hTV
  apply hb.trans
  calc
    _ ≤ C₀ * (v : ℝ) ^ η * (Real.sqrt C₁ * Y ^ (5 / 12 : ℝ)) *
        Y ^ (5 / 12 : ℝ) * (Y * (1 + V)) ^ η *
        (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
          Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by gcongr
    _ = (C₀ * Real.sqrt C₁) * (v : ℝ) ^ η * (Y ^ (5 / 12 : ℝ)) ^ 2 *
        (Y * (1 + V)) ^ η *
        (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
          Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by ring
    _ = _ := by rw [hypow]

/-- The actual signed dual at every positive bounded height. A uniform
linear estimate for each actual smoothed polynomial and the fixed
compact box give C*v^eta*V, including all deletion indices. -/
theorem actual_twisted_deleted_family_bounded_height_bound
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y V : ℝ, 0 < Y → Y ≤ 2 → 0 < V →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      ∀ d v : ℕ, d.Prime → d % 24 = 1 → 0 < v → v.Coprime 6 →
      (∀ E ∈ s, ¬ (d : ℤ) ∣ E.discriminant) → ∀ U : ℝ,
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        0 < (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U) →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U ≤ V) →
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
        C * (v : ℝ) ^ η * V := by
  obtain ⟨C₀, hC₀, hpoly⟩ := actualSmoothedPolynomial_norm_le_linear hH
  obtain ⟨C₁, hC₁, hmass⟩ := compact_scaledModelWeight_bounded_mass w w.continuous hc
  obtain ⟨C₂, hC₂, hdiv⟩ := EulerDeletion.primeDeletionMajorant_subpolynomial hη
  refine ⟨C₀ * C₁ * C₂, by positivity, ?_⟩
  intro Y V hY hY2 hV s hs hweight d v hd hd24 hv hv6 hgood U hT hTV
  let M : ℕ → ℝ := fun k =>
    EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k
  have hM (k : ℕ) : 0 ≤ M k := div_nonneg
    (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _)
  have hpoint (E : ShortModel) (hE : E ∈ s) :
      ‖actualTwistedDeletedDual E d v U‖ ≤
        (C₀ * V) * (C₂ * (v : ℝ) ^ η) := by
    calc
      _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k *
          ‖actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
            ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖ :=
        actualTwistedDeletedDual_norm_le_majorant hH hFE hTw E (hs E hE).1 (hs E hE).2
          hd hd24 (hgood E hE) hv6 U
      _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k * (C₀ * V) := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (hM k)
        exact (hpoly E (hs E hE).1 (hs E hE).2 _ (fun n => norm_jacobi_intCast_le_one _ _)
          _ (hT k hk E hE)).trans (mul_le_mul_of_nonneg_left (hTV k hk E hE) hC₀.le)
      _ = (C₀ * V) * ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdiv v hv) (by positivity)
  calc
    _ ≤ ∑ E ∈ s, ‖((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ :=
      norm_sum_le _ _
    _ ≤ ∑ E ∈ s, (scaledModelWeight w Y E).re * ((C₀ * V) * (C₂ * (v : ℝ) ^ η)) := by
      apply Finset.sum_le_sum
      intro E hE
      have hW : 0 ≤ (scaledModelWeight w Y E).re := hw0 _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW]
      exact mul_le_mul_of_nonneg_left (hpoint E hE) hW
    _ = (∑ E ∈ s, (scaledModelWeight w Y E).re) * ((C₀ * V) * (C₂ * (v : ℝ) ^ η)) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ C₁ * ((C₀ * V) * (C₂ * (v : ℝ) ^ η)) :=
      mul_le_mul_of_nonneg_right (hmass Y hY hY2 s hweight) (by positivity)
    _ = _ := by ring

#print axioms compact_scaledModelWeight_bounded_mass
#print axioms actual_twisted_deleted_family_full_mass_bound
#print axioms actual_twisted_deleted_family_bounded_height_bound

end EllipticFirstMoment
