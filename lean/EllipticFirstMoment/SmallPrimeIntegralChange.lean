import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-!
# Integral translations for an integral scaling parameter

The three monic-polynomial arguments in mathlib's `Reduction` file only
require that the scaling parameter lifts to the valuation ring. They do
not require that this lift be a unit. This version includes the nonunit
scaling parameters needed when passing to a minimal model.

The polynomial identities are those in Silverman, Arithmetic of Elliptic
Curves, Proposition VII.1.3(d); they are proved here, not assumed.
-/

namespace EllipticFirstMoment.SmallPrime

open Polynomial WeierstrassCurve

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {W W' : WeierstrassCurve K} [WeierstrassCurve.IsIntegral R W]
  [WeierstrassCurve.IsIntegral R W'] {C : WeierstrassCurve.VariableChange K}
  (hC : C • W = W') {u : R} (hu : algebraMap R K u = C.u)

include hC hu

theorem r_integral_of_integral_scaling : ∃ r : R, algebraMap R K r = C.r := by
  refine IsIntegrallyClosed.isIntegral_iff.mp
    ⟨X ^ 4 - Polynomial.C (integralModel R W).b₄ * X ^ 2 -
      Polynomial.C (u ^ 6 * (integralModel R W').b₆ + 2 * (integralModel R W).b₆) * X -
      Polynomial.C ((integralModel R W).b₈ - u ^ 8 * (integralModel R W').b₈),
      by monicity!, ?_⟩
  simp [map_ofNat, hu, ← hC, integralModel_b₄_eq, integralModel_b₆_eq,
    integralModel_b₈_eq, variableChange_b₆, variableChange_b₈]
  ring1

theorem s_integral_of_integral_scaling : ∃ s : R, algebraMap R K s = C.s := by
  rcases r_integral_of_integral_scaling hC hu with ⟨r, hr⟩
  refine IsIntegrallyClosed.isIntegral_iff.mp
    ⟨X ^ 2 + Polynomial.C (integralModel R W).a₁ * X +
      Polynomial.C (u ^ 2 * (integralModel R W').a₂ - (integralModel R W).a₂ - 3 * r),
      by monicity!, ?_⟩
  simp [map_ofNat, hu, hr, ← hC, integralModel_a₁_eq, integralModel_a₂_eq,
    variableChange_a₂]
  ring1

theorem t_integral_of_integral_scaling : ∃ t : R, algebraMap R K t = C.t := by
  rcases r_integral_of_integral_scaling hC hu with ⟨r, hr⟩
  refine IsIntegrallyClosed.isIntegral_iff.mp
    ⟨X ^ 2 + Polynomial.C ((integralModel R W).a₃ + r * (integralModel R W).a₁) * X +
      Polynomial.C (u ^ 6 * (integralModel R W').a₆ - (integralModel R W).a₆ -
        r * (integralModel R W).a₄ - r ^ 2 * (integralModel R W).a₂ - r ^ 3),
      by monicity!, ?_⟩
  simp [hu, hr, ← hC, integralModel_a₁_eq, integralModel_a₂_eq, integralModel_a₃_eq,
    integralModel_a₄_eq, integralModel_a₆_eq, variableChange_a₆]
  ring1

theorem translations_integral_of_integral_scaling :
    (∃ r : R, algebraMap R K r = C.r) ∧
      (∃ s : R, algebraMap R K s = C.s) ∧
      (∃ t : R, algebraMap R K t = C.t) :=
  ⟨r_integral_of_integral_scaling hC hu,
    s_integral_of_integral_scaling hC hu, t_integral_of_integral_scaling hC hu⟩

theorem integral_c4_scaling_identity :
    u ^ 4 * (integralModel R W').c₄ = (integralModel R W).c₄ := by
  apply IsFractionRing.injective R K
  simp only [map_mul, map_pow, hu, integralModel_c₄_eq, ← hC, variableChange_c₄]
  rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

theorem integral_c6_scaling_identity :
    u ^ 6 * (integralModel R W').c₆ = (integralModel R W).c₆ := by
  apply IsFractionRing.injective R K
  simp only [map_mul, map_pow, hu, integralModel_c₆_eq, ← hC, variableChange_c₆]
  rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

#print axioms r_integral_of_integral_scaling
#print axioms s_integral_of_integral_scaling
#print axioms t_integral_of_integral_scaling
#print axioms translations_integral_of_integral_scaling
#print axioms integral_c4_scaling_identity
#print axioms integral_c6_scaling_identity

end EllipticFirstMoment.SmallPrime
