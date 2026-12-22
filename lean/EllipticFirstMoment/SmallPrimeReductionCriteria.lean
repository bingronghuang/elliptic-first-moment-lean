import EllipticFirstMoment.SmallPrimeMinimalModelChange

/-! Valuation reduction classes expressed by the actual residue curve. -/

namespace EllipticFirstMoment.SmallPrime

open WeierstrassCurve

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem residue_eq_zero_iff_valuation_lt_one (x : R) :
    IsLocalRing.residue R x = 0 ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K x) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff,
    IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
  rfl

theorem residue_ne_zero_iff_valuation_eq_one (x : R) :
    IsLocalRing.residue R x ≠ 0 ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K x) = 1 := by
  rw [ne_eq, IsLocalRing.residue_eq_zero_iff,
    IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  rfl

variable (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W]

theorem reduction_discriminant_zero_iff :
    (W.reduction R).Δ = 0 ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ < 1 := by
  rw [reduction, map_Δ, residue_eq_zero_iff_valuation_lt_one (R := R) (K := K),
    integralModel_Δ_eq]

theorem reduction_c4_zero_iff :
    (W.reduction R).c₄ = 0 ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ < 1 := by
  rw [reduction, map_c₄, residue_eq_zero_iff_valuation_lt_one (R := R) (K := K),
    integralModel_c₄_eq]

theorem reduction_c4_ne_zero_iff :
    (W.reduction R).c₄ ≠ 0 ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = 1 := by
  rw [reduction, map_c₄, residue_ne_zero_iff_valuation_eq_one (R := R) (K := K),
    integralModel_c₄_eq]

theorem goodReduction_iff_reduction_discriminant :
    W.HasGoodReduction R ↔ (W.reduction R).Δ ≠ 0 := by
  rw [hasGoodReduction_iff_isElliptic_reduction, isElliptic_iff, isUnit_iff_ne_zero]

theorem multiplicativeReduction_iff_reduction_invariants :
    W.HasMultiplicativeReduction R ↔
      (W.reduction R).Δ = 0 ∧ (W.reduction R).c₄ ≠ 0 := by
  rw [reduction_discriminant_zero_iff, reduction_c4_ne_zero_iff]
  constructor
  · intro h
    exact ⟨h.badReduction, h.multiplicativeReduction⟩
  · rintro ⟨hd, hc⟩
    exact { badReduction := hd, multiplicativeReduction := hc }

theorem additiveReduction_iff_reduction_invariants :
    W.HasAdditiveReduction R ↔
      (W.reduction R).Δ = 0 ∧ (W.reduction R).c₄ = 0 := by
  rw [reduction_discriminant_zero_iff, reduction_c4_zero_iff]
  constructor
  · intro h
    exact ⟨h.badReduction, h.additiveReduction⟩
  · rintro ⟨hd, hc⟩
    exact { badReduction := hd, additiveReduction := hc }

#print axioms residue_eq_zero_iff_valuation_lt_one
#print axioms residue_ne_zero_iff_valuation_eq_one
#print axioms reduction_discriminant_zero_iff
#print axioms reduction_c4_zero_iff
#print axioms reduction_c4_ne_zero_iff
#print axioms goodReduction_iff_reduction_discriminant
#print axioms multiplicativeReduction_iff_reduction_invariants
#print axioms additiveReduction_iff_reduction_invariants

end EllipticFirstMoment.SmallPrime
