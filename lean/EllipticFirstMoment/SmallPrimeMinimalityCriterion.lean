import EllipticFirstMoment.SmallPrimeIntegralChange

/-!
# A criterion for actual minimality over a discrete valuation ring

The valuation is multiplicative. A change improving the discriminant has
valuation of its scaling parameter strictly less than one. This criterion
uses mathlib's `IsMinimal` and is independent of any finite search.
-/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve
open scoped WithZero

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W]

theorem isMinimal_of_scaling_valuation_ge_one
    (h : ∀ C : WeierstrassCurve.VariableChange K,
      WeierstrassCurve.IsIntegral R (C • W) →
        1 ≤ (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.u : K)) :
    WeierstrassCurve.IsMinimal R W := by
  constructor
  rw [maximalFor_iff_forall_gt]
  refine ⟨by simpa only [one_smul] using
    (inferInstance : WeierstrassCurve.IsIntegral R W), ?_⟩
  intro C hlt hC
  letI : WeierstrassCurve.IsIntegral R (C • W) := hC
  have hlt' : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ <
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ := by
    change (valuation_Δ_aux R (1 • W) : ℤᵐ⁰) <
      (valuation_Δ_aux R (C • W) : ℤᵐ⁰) at hlt
    simpa only [one_smul, valuation_Δ_aux_eq_of_isIntegral] using hlt
  have hu := h C hC
  have hΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
    rw [variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    exact mul_le_of_le_one_left zero_le
      (pow_le_one₀ zero_le ((inv_le_one₀ (zero_lt_one.trans_le hu)).mpr hu))
  exact (not_lt_of_ge hΔ) hlt'

theorem exists_small_scaling_of_not_isMinimal
    (h : ¬ WeierstrassCurve.IsMinimal R W) :
    ∃ C : WeierstrassCurve.VariableChange K,
      WeierstrassCurve.IsIntegral R (C • W) ∧
        (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.u : K) < 1 := by
  by_contra hn
  push_neg at hn
  exact h (isMinimal_of_scaling_valuation_ge_one W hn)

#print axioms isMinimal_of_scaling_valuation_ge_one
#print axioms exists_small_scaling_of_not_isMinimal

end EllipticFirstMoment.SmallPrime
