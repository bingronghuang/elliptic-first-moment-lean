import EllipticFirstMoment.QuadraticOrderModels
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

namespace EllipticFirstMoment

/-- The explicitly constructed maximal quadratic orders are Dedekind domains. -/
theorem maximal_quadratic_isDedekindDomain {A B : ℤ}
    (hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr A B))
    (hns : ¬ IsSquare (QuadraticAlgebra.discr A B)) :
    IsDedekindDomain (QuadraticAlgebra ℤ A B) := by
  let : IsDomain (QuadraticAlgebra ℤ A B) := QuadraticAlgebra.Int.isDomain_iff.mpr hns
  let : IsIntegrallyClosed (QuadraticAlgebra ℤ A B) :=
    QuadraticAlgebra.Int.isIntegrallyClosed_iff.mpr hfund
  let : IsNoetherianRing (QuadraticAlgebra ℤ A B) :=
    IsNoetherianRing.of_finite ℤ (QuadraticAlgebra ℤ A B)
  let : Ring.DimensionLEOne (QuadraticAlgebra ℤ A B) :=
    Ring.DimensionLEOne.of_isIntegral ℤ (QuadraticAlgebra ℤ A B)
  exact { (inferInstance : IsNoetherianRing (QuadraticAlgebra ℤ A B)),
    (inferInstance : Ring.DimensionLEOne (QuadraticAlgebra ℤ A B)),
    (inferInstance : IsIntegrallyClosed (QuadraticAlgebra ℤ A B)) with }

end EllipticFirstMoment
