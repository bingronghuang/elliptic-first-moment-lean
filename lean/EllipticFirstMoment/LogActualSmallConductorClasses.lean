import EllipticFirstMoment.LogActualPrimeLogLine
import EllipticFirstMoment.ActualSmallConductorClasses

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

/-! Summing the actual signed dual over small conductor square classes.
The sharper sum of square roots is retained for the next arithmetic step.
The original root numbers, deletion coefficients and infinite sums remain
on the left; their proved exponential truncation error is explicit.
This development source requires fresh compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem actual_smallConductor_fixed_index_prime_logarithmic
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hHasse : PrimeCubicHasseInput) (hMertens : ClassicalMertensProductInput)
    (hG : ClassicalGammaVerticalLogInput) (hFE : EllipticFunctionalEquationInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (hw : ∀ z, w z = ((w z).re : ℂ))
    (hw0 : ∀ z, 0 ≤ (w z).re) {κ : ℝ} (hκ : 0 < κ) (A₀ B₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y D : ℝ, 2 ≤ H → 2 ≤ Y → 2 ≤ D →
      2 * D ≤ (2 * H) ^ A₀ → ∀ N : ℕ, 2 ≤ N → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ p.Coprime 6 ∧ D < (p : ℝ) ∧ (p : ℝ) ≤ 2 * D) →
      ∀ s : Finset ShortModel, (∀ E ∈ s, E.Primitive ∧ E.discriminant ≠ 0) →
      ∀ v k : ℕ, v.Coprime 6 → 0 < k → ∀ U Vmax T : ℝ,
      0 < U → 0 < Vmax → Vmax ≤ (2 * H) ^ B₀ → 0 ≤ T →
      (∀ E ∈ s, actualDeletedCovarianceScale E k U ≤ Vmax) →
      let W := fun E => (scaledModelWeight w Y E).re
      let L := Vmax * (2 * D) ^ 2
      (∑ r ∈ Finset.Icc 1 ⌊T⌋₊,
        ‖∑ E ∈ s.filter (fun E => conductorSquarefreePart E = r),
          ((W E : ℂ) * ellipticFERootNumber E.curve *
            ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
              actualDeletedCovarianceSum F v k r U E‖) ≤
      (EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k) *
        (C * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
          Real.sqrt ((F.card : ℝ) * Real.log (2 * N) +
            (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N) *
          (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, Real.sqrt (conductorClassMass s W r)) +
          (F.card : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L)) *
            (∑ E ∈ s, W E)) := by
  obtain ⟨C, hC, hmoment⟩ := actualDeletedCovariancePolynomial_sqrt_prime_loglog_bound
    poisson hMS hHasse hMertens hG hFE w hw hw0 hκ A₀ B₀
  refine ⟨C, hC, ?_⟩
  intro H Y D hH hY hD hDA N hN F hF s hs v k hv6 hk U Vmax T hU hV hVB hT hscale
  dsimp only
  let W : ShortModel → ℝ := fun E => (scaledModelWeight w Y E).re
  let L : ℝ := Vmax * (2 * D) ^ 2
  let M : ℝ := EulerDeletion.deletionMajorant (EulerDeletion.primeLabel v) k / Real.sqrt k
  let B : ℝ := C * (1 + Real.log (Real.log (2 * H))) * Y ^ (5 / 12 : ℝ) *
    Real.sqrt ((F.card : ℝ) * Real.log (2 * N) +
      (Y * D * N) ^ κ * D ^ 8 * CovarianceFamily.heightShape Y N)
  let Z : ℝ := (F.card : ℝ) * ((2 * L) * Real.exp (-(N : ℝ) / (2 * L)) * (1 + 2 * L))
  have hYpos : 0 < Y := by linarith
  have hDpos : 0 < D := by linarith
  have hL : 0 < L := by dsimp only [L]; positivity
  have hW : ∀ E ∈ s, 0 ≤ W E := fun E hE => hw0 _
  have hM : 0 ≤ M := div_nonneg (ActualDeletedDualBound.deletionMajorant_nonneg v k)
    (Real.sqrt_nonneg _)
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    exact mul_nonneg (Nat.cast_nonneg F.card)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) (Real.exp_pos _).le)
        (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hL.le)))
  have hpoint (r : ℕ) :
      ‖∑ E ∈ s.filter (fun E => conductorSquarefreePart E = r),
        ((W E : ℂ) * ellipticFERootNumber E.curve *
          ((ActualDeletedDualBound.modelDeletionCoeff E v k / Real.sqrt k : ℝ) : ℂ)) *
            actualDeletedCovarianceSum F v k r U E‖ ≤
        M * Real.sqrt (conductorClassMass s W r) * B + M * Z * conductorClassMass s W r := by
    let sr := s.filter (fun E => conductorSquarefreePart E = r)
    have hsr (E : ShortModel) (hE : E ∈ sr) : E ∈ s := (Finset.mem_filter.mp hE).1
    have hscalePos (E : ShortModel) (hE : E ∈ sr) :=
      actualDeletedCovarianceScale_pos hFE E (hs E (hsr E hE)).2 hk hU
    have hdpos (d : ℕ) (hd : d ∈ F) : (0 : ℝ) < d := Nat.cast_pos.mpr (hF d hd).1.pos
    have hlen (E : ShortModel) (hE : E ∈ sr) (d : ℕ) (hd : d ∈ F) :
        actualDeletedCovarianceScale E k U * (d : ℝ) ^ 2 ≤ L :=
      mul_le_mul (hscale E (hsr E hE))
        (pow_le_pow_left₀ (hdpos d hd).le (hF d hd).2.2.2 2) (sq_nonneg _) hV.le
    have hb := actual_deleted_signed_family_truncation_cauchy hHasse hFE sr
      (fun E hE => (hs E (hsr E hE)).1) (fun E hE => (hs E (hsr E hE)).2)
      W (fun E hE => hW E (hsr E hE)) F hv6 k r U hL
      (fun E hE d hd => mul_pos (hscalePos E hE) (pow_pos (hdpos d hd) 2)) hlen
      (R := (N : ℝ))
    have hpoly := hmoment H Y D hH hY hD hDA N hN F hF sr
      (fun E hE => hs E (hsr E hE)) v k r hk U Vmax hU hV hVB
      (fun E hE => hscale E (hsr E hE))
    simp only [Nat.floor_natCast] at hb
    apply hb.trans
    change M * Real.sqrt (conductorClassMass s W r) * _ +
      M * (F.card : ℝ) * _ * conductorClassMass s W r ≤ _
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hpoly (mul_nonneg hM (Real.sqrt_nonneg _))
    · exact le_of_eq (by dsimp only [Z]; ring)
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
    _ ≤ (M * B) * (∑ r ∈ Finset.Icc 1 ⌊T⌋₊, Real.sqrt (conductorClassMass s W r)) +
        (M * Z) * (∑ E ∈ s, W E) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sum_conductorClassMass_le s W hW (Finset.Icc 1 ⌊T⌋₊))
          (mul_nonneg hM hZ))
    _ = _ := by dsimp only [M, B, Z, W, L]; ring

#print axioms actual_smallConductor_fixed_index_prime_logarithmic

end EllipticFirstMoment
