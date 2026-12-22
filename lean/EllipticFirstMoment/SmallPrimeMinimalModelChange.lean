import EllipticFirstMoment.SmallPrimeIntegralChange

/-!
# Integral changes between nonsingular minimal models

The unit scaling is derived from actual discriminant minimality. The
nonsingularity hypothesis is used to cancel the discriminant valuation;
no invariance of local Euler data is assumed here.
-/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve
open scoped WithZero

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem minimal_discriminant_valuation_ge (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (C : VariableChange K)
    [WeierstrassCurve.IsIntegral R (C • W)] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
  have hmax := WeierstrassCurve.IsMinimal.val_Δ_maximal (R := R) (W := W)
  have h : valuation_Δ_aux R (C • W) ≤
      valuation_Δ_aux R ((1 : VariableChange K) • W) := by
    rcases le_total (valuation_Δ_aux R (C • W))
      (valuation_Δ_aux R ((1 : VariableChange K) • W)) with h | h
    · exact h
    · exact hmax.2 (j := C) (inferInstance : WeierstrassCurve.IsIntegral R (C • W)) h
  change (valuation_Δ_aux R (C • W) : ℤᵐ⁰) ≤
    (valuation_Δ_aux R ((1 : VariableChange K) • W) : ℤᵐ⁰) at h
  simpa only [one_smul, valuation_Δ_aux_eq_of_isIntegral] using h

theorem minimal_discriminant_valuation_eq (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (C : VariableChange K)
    [WeierstrassCurve.IsMinimal R (C • W)] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
  apply le_antisymm (minimal_discriminant_valuation_ge W C)
  let : WeierstrassCurve.IsIntegral R (C⁻¹ • (C • W)) := by
    simpa only [inv_smul_smul] using
      (inferInstance : WeierstrassCurve.IsIntegral R W)
  simpa only [inv_smul_smul] using
    minimal_discriminant_valuation_ge (R := R) (C • W) C⁻¹

theorem minimal_scaling_valuation_eq_one (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (C : VariableChange K)
    [WeierstrassCurve.IsMinimal R (C • W)] (hΔ : W.Δ ≠ 0) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.u : K) = 1 := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have heq := minimal_discriminant_valuation_eq (R := R) W C
  rw [variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at heq
  have hvΔ : v W.Δ ≠ 0 := (map_ne_zero v).mpr hΔ
  have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    apply mul_right_cancel₀ hvΔ
    simpa only [one_mul] using heq
  have hu : (v (C.u : K))⁻¹ = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le (by decide : (12 : ℕ) ≠ 0)).mp hpow
  simpa only [inv_eq_one] using hu

theorem minimal_change_descends (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (C : VariableChange K)
    [WeierstrassCurve.IsMinimal R (C • W)] (hΔ : W.Δ ≠ 0) :
    ∃ D : VariableChange R, D.baseChange K = C := by
  have hu := minimal_scaling_valuation_eq_one (R := R) W C hΔ
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_valuation_eq
    (A := R) (K := K) 1 (C.u : K) (by simpa only [map_one] using hu.symm)
  have hu' : algebraMap R K (u : R) = (C.u : K) := by
    simpa only [Units.smul_def, Algebra.smul_def, mul_one] using hu
  exact variableChange_integral_of_u_integral (R := R) (W := W) rfl hu'

theorem integralModel_change_of_descent (W : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral R W] (C : VariableChange K)
    [WeierstrassCurve.IsIntegral R (C • W)] (D : VariableChange R)
    (hD : D.baseChange K = C) :
    integralModel R (C • W) = D • integralModel R W := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
  change (integralModel R (C • W)).map (algebraMap R K) =
    (D • integralModel R W).map (algebraMap R K)
  rw [← map_variableChange]
  change (integralModel R (C • W)).baseChange K =
    D.baseChange K • (integralModel R W).baseChange K
  rw [baseChange_integralModel_eq, baseChange_integralModel_eq, hD]

theorem reduction_change_of_descent (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (C : VariableChange K)
    [WeierstrassCurve.IsMinimal R (C • W)] (D : VariableChange R)
    (hD : D.baseChange K = C) :
    (C • W).reduction R = D.map (IsLocalRing.residue R) • W.reduction R := by
  rw [reduction, integralModel_change_of_descent W C D hD, ← map_variableChange]
  rfl

#print axioms minimal_discriminant_valuation_ge
#print axioms minimal_discriminant_valuation_eq
#print axioms minimal_scaling_valuation_eq_one
#print axioms minimal_change_descends
#print axioms integralModel_change_of_descent
#print axioms reduction_change_of_descent

end EllipticFirstMoment.SmallPrime
