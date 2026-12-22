import EllipticFirstMoment.DirichletLFunctionResidue
import EllipticFirstMoment.PrincipalBranchReindex

set_option autoImplicit false

/-! The actual Dirichlet residue inserted into the genuine Gauss branch.
The pure analytic residue declarations are imported from
DirichletLFunctionResidue. No mathematical statement has been changed.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open scoped Classical

/-- Inserting the genuine principal L-function residue into a branch
coefficient preserves the domination required by the pole-polynomial theorem. -/
theorem principalGaussBranch_residue_coefficient_norm_le
    {c d : ℕ} [NeZero c] (x : PrincipalGaussBranchDatum c d)
    (b : ℂ) (hb : ‖b‖ ≤ 1) :
    ‖principalGaussFamilyCoefficient x.val.1 *
      ((principalDirichletResidue ((c * (x.val.1.1 : ℕ) ^ 2 / x.val.1.2.1.val).lcm d) : ℂ) * b) /
        (x.val.2 : ℂ)‖ ≤ principalGaussFamilyWeight x.val.1 :=
  principalGaussBranch_coefficient_norm_le x _
    (principalDirichletResidue_mul_norm_le_one _ b hb)

#print axioms principalGaussBranch_residue_coefficient_norm_le

end EllipticFirstMoment
