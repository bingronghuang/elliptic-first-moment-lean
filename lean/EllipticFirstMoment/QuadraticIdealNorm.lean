import EllipticFirstMoment.QuadraticOrderModels
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

namespace EllipticFirstMoment

/-- The concrete quadratic norm is the standard algebra norm, computed in the integral basis. -/
theorem quadratic_algebra_norm {A B : ℤ} (z : QuadraticAlgebra ℤ A B) :
    Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis A B), Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis_apply_zero,
    QuadraticAlgebra.basis_apply_one, QuadraticAlgebra.basis_repr_apply, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
    QuadraticAlgebra.norm_def]
  ring

theorem quadratic_principal_absNorm {A B : ℤ} [IsDedekindDomain (QuadraticAlgebra ℤ A B)]
    (z : QuadraticAlgebra ℤ A B) : Ideal.absNorm (Ideal.span {z}) = z.norm.natAbs := by
  rw [Ideal.absNorm_span_singleton, quadratic_algebra_norm]

/-- The principal ideals in the paper's norm equation have the claimed exact ideal norm. -/
theorem tail_principal_absNorm {A B : ℤ} [IsDedekindDomain (QuadraticAlgebra ℤ A B)]
    (w : QuadraticAlgebra ℤ A B) {a b ell q : ℤ}
    (ht : w.trace = 0) (hn : w.norm = -3 * ell)
    (hF : 4 * a ^ 3 + 27 * b ^ 2 = ell * q ^ 2) :
    Ideal.absNorm (Ideal.span {tailElementInOrder w b q}) = 108 * a.natAbs ^ 3 := by
  rw [quadratic_principal_absNorm, tailElementInOrder_norm w ht hn hF]
  simp only [Int.natAbs_mul, Int.natAbs_pow]
  norm_num

#print axioms quadratic_algebra_norm
#print axioms quadratic_principal_absNorm
#print axioms tail_principal_absNorm

end EllipticFirstMoment
