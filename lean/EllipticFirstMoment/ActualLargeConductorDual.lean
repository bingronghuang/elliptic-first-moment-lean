import EllipticFirstMoment.ActualConductorClassMass
import EllipticFirstMoment.ActualScaledSmoothedMoment
import EllipticFirstMoment.ReciprocalSquareTail

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# The actual signed dual on large conductor square classes

The left sides contain the actual root numbers, deletion coefficients
and quadratic-twist series. In the large-class branch the triangle
inequality in the twists is legitimate; Cauchy's inequality is then
applied in the original weighted model family. Its two factors are
bounded by the proved actual conductor tail and varying-length moment.
All deletion indices and all twists are summed. No family estimate is
supplied as a premise. Development source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actualTwistedDeletedDual_norm_le_majorant
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d v : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1)
    (hgood : ¬ (d : ℤ) ∣ E.discriminant) (hv6 : v.Coprime 6) (U : ℝ) :
    ‖actualTwistedDeletedDual E d v U‖ ≤
      ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
          ‖actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
            ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖ := by
  unfold actualTwistedDeletedDual
  simp_rw [actualSmoothedPolynomial_prime_twist hTw E hE hΔ hd hd24 hgood]
  simp only [one_mul]
  rw [norm_mul, norm_mul, actual_root_number_norm hFE E hΔ, one_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _)
    (norm_jacobi_intCast_le_one _ _)).trans
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg (k : ℝ))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ |ActualDeletedDualBound.modelDeletionCoeff E v k| * 1 :=
      mul_le_mul_of_nonneg_left (show |(jacobiSym (k : ℤ) d : ℝ)| ≤ 1 from by
        rcases jacobiSym.trichotomy (k : ℤ) d with h | h | h <;> rw [h] <;> norm_num)
        (abs_nonneg _)
    _ ≤ _ := by
      simpa only [mul_one] using ActualDeletedDualBound.modelDeletionCoeff_abs_le hH E hv6 k

/-- The original complex signed sum is on the left. Its majorant uses
the actual weighted mass and the actual original-curve square moment. -/
theorem actual_twisted_deleted_family_le_cauchy
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput)
    (s : Finset ShortModel) (hs : ∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0)
    (W : ShortModel → ℝ) (hW : ∀ E ∈ s, 0 ≤ W E)
    {d v : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1)
    (hgood : ∀ E ∈ s, ¬ (d : ℤ) ∣ E.discriminant) (hv6 : v.Coprime 6) (U : ℝ) :
    ‖∑ E ∈ s, (W E : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
      ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
          Real.sqrt (∑ E ∈ s, W E) *
          Real.sqrt (∑ E ∈ s, W E *
            ‖actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
              ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖ ^ 2) := by
  let M (k : ℕ) : ℝ :=
    EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k
  let F (k : ℕ) (E : ShortModel) : ℝ :=
    ‖actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
      ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖
  have hM (k : ℕ) : 0 ≤ M k := div_nonneg
    (ActualDeletedDualBound.deletionMajorant_nonneg v k) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ E ∈ s, ‖(W E : ℂ) * actualTwistedDeletedDual E d v U‖ := norm_sum_le _ _
    _ ≤ ∑ E ∈ s, W E * ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k * F k E := by
      apply Finset.sum_le_sum
      intro E hE
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW E hE)]
      exact mul_le_mul_of_nonneg_left
        (actualTwistedDeletedDual_norm_le_majorant hH hFE hTw E (hs E hE).1
          (hs E hE).2 hd hd24 (hgood E hE) hv6 U) (hW E hE)
    _ = ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors, M k * ∑ E ∈ s, W E * F k E := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro E hE
      ring
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        M k * (Real.sqrt (∑ E ∈ s, W E) * Real.sqrt (∑ E ∈ s, W E * F k E ^ 2)) :=
      Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left
        (ActualWeightedSmoothedBound.weighted_cauchy s W (F k) hW) (hM k))
    _ = _ := by simp only [M, F, mul_assoc]

/-- Every deletion index is summed using its model-independent Euler
majorant. The displayed length hypotheses concern the concrete actual
conductor lengths and will be discharged from compact support below. -/
theorem actual_twisted_deleted_family_smoothing_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) {η : ℝ} (hη : 0 < η)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y V : ℝ, 2 ≤ Y → 0 < V →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ d v : ℕ, d.Prime → d % 24 = 1 → 0 < v → v.Coprime 6 →
      (∀ E ∈ s, ¬ (d : ℤ) ∣ E.discriminant) → ∀ U : ℝ,
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        0 < (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U) →
      (∀ k ∈ (EulerDeletion.radical v ^ 2).divisors, ∀ E ∈ s,
        (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U ≤ V) →
      ‖∑ E ∈ s, ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
        C * (v : ℝ) ^ η * Real.sqrt (∑ E ∈ s, (scaledModelWeight w Y E).re) *
          Y ^ (5 / 12 : ℝ) * (Y * (1 + V)) ^ η *
          (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hmoment⟩ := actual_varyingLength_sqrt_scaled_bound
    poisson hMS hH hη w hw hw0
  obtain ⟨C₁, hC₁, hdiv⟩ := EulerDeletion.primeDeletionMajorant_subpolynomial hη
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro Y V hY hV s hs d v hd hd24 hv hv6 hgood U hT hTV
  let W : ShortModel → ℝ := fun E => (scaledModelWeight w Y E).re
  let B : ℝ := C₀ * Y ^ (5 / 12 : ℝ) * (Y * (1 + V)) ^ η *
    (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
      Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hW : ∀ E ∈ s, 0 ≤ W E := fun E hE => hw0 _
  have hm (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors) :
      Real.sqrt (∑ E ∈ s, W E *
        ‖actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
          ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖ ^ 2) ≤ B :=
    hmoment Y hY V hV s hs
      (fun E => (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)
      (hT k hk) (hTV k hk) _ (fun n => norm_jacobi_intCast_le_one _ _)
  calc
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
          Real.sqrt (∑ E ∈ s, W E) *
          Real.sqrt (∑ E ∈ s, W E *
            ‖actualSmoothedPolynomial E (fun n => (jacobiSym (n : ℤ) d : ℂ))
              ((ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U)‖ ^ 2) :=
      actual_twisted_deleted_family_le_cauchy hH hFE hTw s hs W hW hd hd24 hgood hv6 U
    _ ≤ ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
          Real.sqrt (∑ E ∈ s, W E) * B := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hm k hk)
        (mul_nonneg (div_nonneg (ActualDeletedDualBound.deletionMajorant_nonneg v k)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    _ = (∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
          (Real.sqrt (∑ E ∈ s, W E) * B) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ (C₁ * (v : ℝ) ^ η) * (Real.sqrt (∑ E ∈ s, W E) * B) :=
      mul_le_mul_of_nonneg_right (hdiv v hv) (mul_nonneg (Real.sqrt_nonneg _) hB)
    _ = _ := by dsimp only [B, W]; ring

/-- At the raw scale Y, the actual length is at most K*Y*D^2*v^2/U.
Putting Y=Y0/v^12 gives exactly the manuscript's v^(-10) length. -/
theorem actualTwistedDeletedLength_on_scaled_support
    (hcond : EllipticArithmeticConductorInput) (w : ℝ × ℝ → ℂ)
    (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ K : ℝ, 0 < K ∧ ∀ Y D U : ℝ, 0 < Y → 0 < D → 0 < U →
      ∀ v : ℕ, 0 < v → ∀ k ∈ (EulerDeletion.radical v ^ 2).divisors,
      ∀ d : ℕ, 0 < d → (d : ℝ) ≤ 2 * D →
      ∀ E : ShortModel, E.discriminant ≠ 0 → scaledModelWeight w Y E ≠ 0 →
      0 < (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U ∧
      (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U ≤
        K * Y * D ^ 2 * (v : ℝ) ^ 2 / U := by
  obtain ⟨K, W, hK, hW, hcontrol⟩ := compact_scaledModelWeight_control hw hc
  refine ⟨128 * K, by positivity, ?_⟩
  intro Y D U hY hD hU v hv k hk d hd hdD E hΔ hweight
  have hN := ActualConductorDualSum.conductor_pos_and_le_height hcond E hΔ
  have hNpos := hN.1
  have hheight := (hcontrol Y hY).2.2 E hweight
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hk)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hkupper : (k : ℝ) ≤ (v : ℝ) ^ 2 := by
    exact_mod_cast EulerDeletion.primeDeletionIndex_le hv hk
  have hNY : (ellipticFEConductor E.curve : ℝ) ≤ 32 * K * Y := by
    exact hN.2.trans ((mul_le_mul_of_nonneg_left hheight (by norm_num)).trans_eq (by ring))
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ((32 * K * Y) * (2 * D) ^ 2 * (v : ℝ) ^ 2) / U :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul hNY (pow_le_pow_left₀ hdpos.le hdD 2)
          (sq_nonneg _) (by positivity)) hkupper hkpos.le (by positivity)) hU.le
    _ = _ := by ring

/-- The whole actual large-squareclass branch for fixed v. The good
model set varies with d. The root numbers remain in the signed left
side; only the proven large-class tail is used for their absolute bound.
Constants precede Y,D,U,R,v,the model subset and the prime subset. -/
theorem actual_largeConductor_twisted_deleted_dual_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (hTw : EllipticPrimeQuadraticTwistInput) (hcond : EllipticArithmeticConductorInput)
    {η : ℝ} (hη : 0 < η) (w : 𝓢(ℝ × ℝ, ℂ))
    (hw : ∀ z, w z = ((w z).re : ℂ)) (hw0 : ∀ z, 0 ≤ (w z).re)
    (hc : HasCompactSupport (w : ℝ × ℝ → ℂ)) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ Y D U R : ℝ,
      2 ≤ Y → 0 < D → 0 < U → 1 ≤ R → ∀ v : ℕ, 0 < v → v.Coprime 6 →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      (∀ E ∈ s, scaledModelWeight w Y E ≠ 0) →
      (∀ E ∈ s, R < (conductorSquarefreePart E : ℝ)) →
      ∀ P : Finset ℕ, (∀ d ∈ P, d.Prime ∧ d % 24 = 1 ∧ (d : ℝ) ≤ 2 * D) →
      let V := K * Y * D ^ 2 * (v : ℝ) ^ 2 / U
      ‖∑ d ∈ P, ∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
        C * D * (v : ℝ) ^ η *
          Real.sqrt (Y ^ (2 * η) * (Y ^ (5 / 6 : ℝ) / R + Y ^ (2 / 3 : ℝ))) *
          Y ^ (5 / 12 : ℝ) * (Y * (1 + V)) ^ η *
          (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
  obtain ⟨K, hK, hlength⟩ := actualTwistedDeletedLength_on_scaled_support
    hcond w w.continuous hc
  obtain ⟨C₀, hC₀, hbound⟩ := actual_twisted_deleted_family_smoothing_bound
    poisson hMS hH hFE hTw hη w hw hw0
  obtain ⟨C₁, hC₁, htail⟩ := compact_scaledModelWeight_conductor_tail_mass
    hcond w w.continuous hc (by positivity : 0 < 2 * η)
  refine ⟨K, 2 * C₀ * Real.sqrt C₁, hK, by positivity, ?_⟩
  intro Y D U R hY hD hU hR v hv hv6 s hs hweight hclass P hP
  dsimp only
  let V : ℝ := K * Y * D ^ 2 * (v : ℝ) ^ 2 / U
  have hYpos : 0 < Y := by linarith
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hV : 0 < V := by dsimp only [V]; positivity
  let F : ℝ := Real.sqrt (Y ^ (2 * η) * (Y ^ (5 / 6 : ℝ) / R + Y ^ (2 / 3 : ℝ))) *
    Y ^ (5 / 12 : ℝ) * (Y * (1 + V)) ^ η *
    (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
      Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ))
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hpoint (d : ℕ) (hdP : d ∈ P) :
      ‖∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ ≤
      (C₀ * Real.sqrt C₁) * (v : ℝ) ^ η * F := by
    let s₀ := s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant)
    have hs₀ (E : ShortModel) (hE : E ∈ s₀) : E ∈ s ∧ ¬ (d : ℤ) ∣ E.discriminant :=
      Finset.mem_filter.mp hE
    have hm : Real.sqrt (∑ E ∈ s₀, (scaledModelWeight w Y E).re) ≤
        Real.sqrt C₁ *
          Real.sqrt (Y ^ (2 * η) * (Y ^ (5 / 6 : ℝ) / R + Y ^ (2 / 3 : ℝ))) := by
      have ht := htail Y R (by linarith) hR s₀
        (fun E hE => (hs E (hs₀ E hE).1).2)
        (fun E hE => hweight E (hs₀ E hE).1)
        (fun E hE => hclass E (hs₀ E hE).1)
      calc
        _ ≤ Real.sqrt (C₁ * (Y ^ (2 * η) *
            (Y ^ (5 / 6 : ℝ) / R + Y ^ (2 / 3 : ℝ)))) :=
          Real.sqrt_le_sqrt (by simpa only [mul_assoc] using ht)
        _ = _ := Real.sqrt_mul hC₁.le _
    have hlen (k : ℕ) (hk : k ∈ (EulerDeletion.radical v ^ 2).divisors)
        (E : ShortModel) (hE : E ∈ s₀) :
        0 < (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U ∧
        (ellipticFEConductor E.curve : ℝ) * (d : ℝ) ^ 2 * k / U ≤ V :=
      hlength Y D U hYpos hD hU v hv k hk d (hP d hdP).1.pos (hP d hdP).2.2 E
        (hs E (hs₀ E hE).1).2 (hweight E (hs₀ E hE).1)
    have hb := hbound Y V hY hV s₀ (fun E hE => hs E (hs₀ E hE).1)
      d v (hP d hdP).1 (hP d hdP).2.1 hv hv6
      (fun E hE => (hs₀ E hE).2) U
      (fun k hk E hE => (hlen k hk E hE).1)
      (fun k hk E hE => (hlen k hk E hE).2)
    apply hb.trans
    calc
      _ ≤ C₀ * (v : ℝ) ^ η *
          (Real.sqrt C₁ * Real.sqrt (Y ^ (2 * η) *
            (Y ^ (5 / 6 : ℝ) / R + Y ^ (2 / 3 : ℝ)))) *
          Y ^ (5 / 12 : ℝ) * (Y * (1 + V)) ^ η *
          (1 + Y ^ (-(1 / 3 : ℝ)) * V + Y ^ (-(1 / 6 : ℝ)) * Real.sqrt V +
            Y ^ (-(7 / 12 : ℝ)) * V ^ (3 / 2 : ℝ)) := by
        gcongr
      _ = _ := by dsimp only [F]; ring
  have hcard : (P.card : ℝ) ≤ 2 * D :=
    nat_positive_interval_card_le P (by positivity)
      (fun d hd => (hP d hd).1.pos) (fun d hd => (hP d hd).2.2)
  calc
    _ ≤ ∑ d ∈ P, ‖∑ E ∈ s.filter (fun E => ¬ (d : ℤ) ∣ E.discriminant),
        ((scaledModelWeight w Y E).re : ℂ) * actualTwistedDeletedDual E d v U‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ P, (C₀ * Real.sqrt C₁) * (v : ℝ) ^ η * F := Finset.sum_le_sum hpoint
    _ = (P.card : ℝ) * ((C₀ * Real.sqrt C₁) * (v : ℝ) ^ η * F) := by simp
    _ ≤ (2 * D) * ((C₀ * Real.sqrt C₁) * (v : ℝ) ^ η * F) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp only [F, V]; ring

#print axioms actualTwistedDeletedDual_norm_le_majorant
#print axioms actual_twisted_deleted_family_le_cauchy
#print axioms actual_twisted_deleted_family_smoothing_bound
#print axioms actualTwistedDeletedLength_on_scaled_support
#print axioms actual_largeConductor_twisted_deleted_dual_bound

end EllipticFirstMoment
