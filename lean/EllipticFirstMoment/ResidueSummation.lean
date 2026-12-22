import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Exact absolutely convergent integer-sum reindexing by residue classes.
Used to derive periodic Poisson from the progression formula. -/

namespace EllipticFirstMoment

open scoped BigOperators

def integerResidueEquiv (q : ℕ) [NeZero q] : ℤ ≃ Fin q × ℤ :=
  (Int.divModEquiv q).trans (Equiv.prodComm ℤ (Fin q))

@[simp] theorem integerResidueEquiv_symm (q : ℕ) [NeZero q] (a : Fin q) (k : ℤ) :
    (integerResidueEquiv q).symm (a, k) = k * q + a.val := rfl

theorem integer_sum_residues (q : ℕ) [NeZero q] (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑ a : Fin q, ∑' k : ℤ, f (k * q + a.val) := by
  let e := integerResidueEquiv q
  have hs : Summable (fun p : Fin q × ℤ => f (e.symm p)) :=
    e.symm.summable_iff.mpr hf
  calc
    _ = ∑' p : Fin q × ℤ, f (e.symm p) := (e.symm.tsum_eq f).symm
    _ = ∑' a : Fin q, ∑' k : ℤ, f (e.symm (a, k)) := hs.tsum_prod
    _ = _ := by rw [tsum_fintype]; rfl

theorem periodic_weight_summable (q : ℕ) [NeZero q] (G : ZMod q → ℂ)
    (f : ℤ → ℂ) (hf : Summable f) :
    Summable (fun n : ℤ => G (n : ZMod q) * f n) := by
  let C : ℝ := ∑ a : ZMod q, ‖G a‖
  have hG (n : ℤ) : ‖G (n : ZMod q)‖ ≤ C :=
    Finset.single_le_sum (fun a _ => norm_nonneg (G a)) (Finset.mem_univ _)
  apply (hf.norm.mul_left C).of_norm_bounded
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hG n) (norm_nonneg _)

theorem periodic_weight_sum_residues (q : ℕ) [NeZero q] (G : ZMod q → ℂ)
    (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, G (n : ZMod q) * f n) =
      ∑ a : Fin q, G (a.val : ZMod q) * ∑' k : ℤ, f (k * q + a.val) := by
  rw [integer_sum_residues q _ (periodic_weight_summable q G f hf)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, zero_add, tsum_mul_left]

end EllipticFirstMoment
