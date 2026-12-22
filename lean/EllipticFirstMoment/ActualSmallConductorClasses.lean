import EllipticFirstMoment.ActualSmallConductorMellin
import EllipticFirstMoment.ActualSignedDualTruncation
import EllipticFirstMoment.ActualConductorClassMass

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-!
# The actual signed dual partitioned into small conductor classes

The primitive model sum is exactly partitioned by its canonical actual
conductor square class. The original good-twist filters are removed only
by the proved zero-character identity. Weighted Cauchy and the proved
Mellin covariance bound then permit the sum of square roots of the class
masses. All finite deletion indices are retained until their true Euler
majorant is summed. Source awaiting compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem coprime_six_of_one_mod_twentyfour {d : ℕ} (hd : d % 24 = 1) : d.Coprime 6 := by
  have h6 : d % 6 = 1 := by omega
  change d.gcd 6 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec, h6]
  decide

/-- The original actual dual is exactly a sum over canonical square
classes and finite deletion indices. No inequality is used in this step. -/
theorem actual_smallConductor_dual_eq_classes
    (hcond : EllipticArithmeticConductorInput) (hTw : EllipticPrimeQuadraticTwistInput)
    (s : Finset ShortModel) (hs : ∀ E ∈ s, E.Primitive ∧ E.discriminant < 0)
    (W : ShortModel → ℝ) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d.Prime) (hD24 : ∀ d ∈ D, d % 24 = 1)
    (v : ℕ) (U : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hclass : ∀ E ∈ s, (conductorSquarefreePart E : ℝ) ≤ T) :
    (∑ E ∈ s, (W E : ℂ) *
      ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
        actualTwistedDeletedDual E d v U) =
      ∑ r ∈ Finset.Icc 1 ⌊T⌋₊, ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
        ∑ E ∈ s.filter (fun E => conductorSquarefreePart E = r),
          ((W E : ℂ) * ellipticFERootNumber E.curve *
            ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
              actualDeletedCovarianceSum D v k r U E := by
  have hmap (E : ShortModel) (hE : E ∈ s) :
      conductorSquarefreePart E ∈ Finset.Icc 1 ⌊T⌋₊ :=
    Finset.mem_Icc.mpr ⟨(conductorSquareclass_spec hcond E (ne_of_lt (hs E hE).2)).2.1,
      (Nat.le_floor_iff hT).mpr (hclass E hE)⟩
  calc
    _ = ∑ r ∈ Finset.Icc 1 ⌊T⌋₊,
        ∑ E ∈ s.filter (fun E => conductorSquarefreePart E = r), (W E : ℂ) *
          ∑ d ∈ D.filter (fun d => v.Coprime d ∧ ¬ (d : ℤ) ∣ E.discriminant),
            actualTwistedDeletedDual E d v U :=
      (Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.Icc 1 ⌊T⌋₊)
        (g := conductorSquarefreePart) hmap _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      calc
        _ = ∑ E ∈ s.filter (fun E => conductorSquarefreePart E = r),
            ∑ k ∈ (EulerDeletion.radical v ^ 2).divisors,
              ((W E : ℂ) * ellipticFERootNumber E.curve *
                ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
                  actualDeletedCovarianceSum D v k r U E := by
          apply Finset.sum_congr rfl
          intro E hE
          obtain ⟨hEs, hEr⟩ := Finset.mem_filter.mp hE
          rw [actual_good_twist_dual_sum_eq_deleted_covariance hcond hTw E
            (hs E hEs).1 (hs E hEs).2 D hD hD24 v r hEr U]
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring
        _ = _ := Finset.sum_comm

/-- Fixed-k class summation with the explicit truncation error. The
finite covariance estimate is proved in ActualSmallConductorMellin;
neither a class moment nor a bound for the signed family is a premise. -/
theorem actual_smallConductor_fixed_index_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ Q N : ℕ, 0 < Q → 2 ≤ N →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 Q → (∀ d ∈ D, Squarefree d ∧ d.Coprime 6) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ v k : ℕ, v.Coprime 6 → 0 < k → ∀ U Vmax σ T : ℝ,
      0 < U → 0 < Vmax → 0 < σ → σ ≤ 1 → 0 ≤ T →
      (∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax) →
      let W := fun E => (scaledModelWeight w Y E).re
      let L := Vmax * (Q : ℝ) ^ 2
      (∑ r ∈ Finset.Icc 1 ⌊T⌋₊,
        ‖∑ E ∈ s.filter (fun E => conductorSquarefreePart E = r),
          ((W E : ℂ) * ellipticFERootNumber E.curve *
            ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
              actualDeletedCovarianceSum D v k r U E‖) ≤
      (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
        ((C / σ) * Vmax ^ σ * (Q : ℝ) ^ (2 * σ) * Y ^ (5 / 12 : ℝ) *
          (Y * Q * N) ^ κ *
          Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N) *
          Real.sqrt T * Real.sqrt (∑ E ∈ s, W E) +
          (Q : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L)) *
            (∑ E ∈ s, W E)) := by
  obtain ⟨C, hC, hmoment⟩ := actualDeletedCovariancePolynomial_sqrt_hybrid_bound
    poisson hMS hH hFE w hw hw0 hκ
  refine ⟨C, hC, ?_⟩
  intro Y hY Q N hQ hN D hDQ hD s hs v k hv6 hk U Vmax σ T hU hV hσ hσ1 hT hscale
  dsimp only
  let W : ShortModel → ℝ := fun E => (scaledModelWeight w Y E).re
  let L : ℝ := Vmax * (Q : ℝ) ^ 2
  let M : ℝ := EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k
  let B : ℝ := (C / σ) * Vmax ^ σ * (Q : ℝ) ^ (2 * σ) * Y ^ (5 / 12 : ℝ) *
    (Y * Q * N) ^ κ *
    Real.sqrt ((Q : ℝ) + (Q : ℝ) ^ 8 * CovarianceFamily.heightShape Y N)
  let Z : ℝ := (Q : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L))
  have hYpos : 0 < Y := by linarith
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hL : 0 < L := by dsimp only [L]; positivity
  have hW : ∀ E ∈ s, 0 ≤ W E := fun E hE => hw0 _
  have hM : 0 ≤ M := div_nonneg (ActualDeletedDualBound.deletionMajorant_nonneg v k)
    (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hDcard : (D.card : ℝ) ≤ Q := by
    have hcard := Finset.card_le_card hDQ
    have hc' : D.card ≤ Q := by simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcard
    exact_mod_cast hc'
  have hpoint (r : ℕ) :
      ‖∑ E ∈ s.filter (fun E => conductorSquarefreePart E = r),
        ((W E : ℂ) * ellipticFERootNumber E.curve *
          ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
            actualDeletedCovarianceSum D v k r U E‖ ≤
        M * Real.sqrt (conductorClassMass s W r) * B + M * Z * conductorClassMass s W r := by
    let sr := s.filter (fun E => conductorSquarefreePart E = r)
    have hsr (E : ShortModel) (hE : E ∈ sr) : E ∈ s := (Finset.mem_filter.mp hE).1
    have hscalePos (E : ShortModel) (hE : E ∈ sr) :=
      actualDeletedCovarianceScale_pos hFE E (hs E (hsr E hE)).2 hk hU
    have hdpos (d : ℕ) (hd : d ∈ D) : (0 : ℝ) < d :=
      Nat.cast_pos.mpr (Finset.mem_Icc.mp (hDQ hd)).1
    have hlen (E : ShortModel) (hE : E ∈ sr) (d : ℕ) (hd : d ∈ D) :
        actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ L := by
      have hdQ : (d : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp (hDQ hd)).2
      exact mul_le_mul (hscale E (hsr E hE)) (pow_le_pow_left₀ (hdpos d hd).le hdQ 2)
        (sq_nonneg _) hV.le
    have hb := actual_deleted_signed_family_truncation_cauchy hH hFE sr
      (fun E hE => (hs E (hsr E hE)).1) (fun E hE => (hs E (hsr E hE)).2)
      W (fun E hE => hW E (hsr E hE)) D hv6 k r U hL
      (fun E hE d hd => mul_pos (hscalePos E hE) (pow_pos (hdpos d hd) 2)) hlen
      (R := (N : ℝ))
    have hpoly := hmoment Y hY Q N hQ hN D hDQ hD sr
      (fun E hE => hs E (hsr E hE)) v k r hk U Vmax σ hU hV hσ hσ1
      (fun E hE => hscale E (hsr E hE))
    simp only [Nat.floor_natCast] at hb
    apply hb.trans
    change M * Real.sqrt (conductorClassMass s W r) * _ +
      M * (D.card : ℝ) * _ * conductorClassMass s W r ≤ _
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hpoly (mul_nonneg hM (Real.sqrt_nonneg _))
    · dsimp only [Z]
      have htail : 0 ≤ (2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L) := by
        positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDcard hM) htail)
        (conductorClassMass_nonneg s W hW r)
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 ⌊T⌋₊,
        (M * Real.sqrt (conductorClassMass s W r) * B + M * Z * conductorClassMass s W r) :=
      Finset.sum_le_sum (fun r hr => hpoint r)
    _ = (M * B) * (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, Real.sqrt (conductorClassMass s W r)) +
        (M * Z) * ∑ r ∈ Finset.Icc 1 ⌊T⌋₊, conductorClassMass s W r := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ ≤ (M * B) * (Real.sqrt T * Real.sqrt (∑ E ∈ s, W E)) +
        (M * Z) * (∑ E ∈ s, W E) :=
      add_le_add (mul_le_mul_of_nonneg_left (sum_sqrt_conductorClassMass_le s W hW hT)
        (mul_nonneg hM hB))
        (mul_le_mul_of_nonneg_left (sum_conductorClassMass_le s W hW (Finset.Icc 1 ⌊T⌋₊))
          (mul_nonneg hM hZ))
    _ = _ := by dsimp only [M, B, Z, W, L]; ring

#print axioms coprime_six_of_one_mod_twentyfour
#print axioms actual_smallConductor_dual_eq_classes
#print axioms actual_smallConductor_fixed_index_bound

end EllipticFirstMoment
