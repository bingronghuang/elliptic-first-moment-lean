import EllipticFirstMoment.ResidueSummation

/-! Exact two-dimensional reindexing by residue pairs. -/

namespace EllipticFirstMoment

open scoped BigOperators

def integerPairResidueEquiv (q : ℕ) [NeZero q] :
    ℤ × ℤ ≃ (Fin q × Fin q) × (ℤ × ℤ) :=
  ((integerResidueEquiv q).prodCongr (integerResidueEquiv q)).trans
    (Equiv.prodProdProdComm (Fin q) ℤ (Fin q) ℤ)

@[simp] theorem integerPairResidueEquiv_symm (q : ℕ) [NeZero q]
    (a : Fin q × Fin q) (n : ℤ × ℤ) :
    (integerPairResidueEquiv q).symm (a, n) =
      (n.1 * q + a.1.val, n.2 * q + a.2.val) := rfl

theorem integer_pair_sum_residues (q : ℕ) [NeZero q]
    (f : ℤ × ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ × ℤ, f n) = ∑ a : Fin q × Fin q, ∑' n : ℤ × ℤ,
      f (n.1 * q + a.1.val, n.2 * q + a.2.val) := by
  let e := integerPairResidueEquiv q
  have hs : Summable (fun p => f (e.symm p)) := e.symm.summable_iff.mpr hf
  calc
    _ = ∑' p, f (e.symm p) := (e.symm.tsum_eq f).symm
    _ = ∑' a, ∑' n, f (e.symm (a, n)) := hs.tsum_prod
    _ = _ := by rw [tsum_fintype]; rfl

theorem finite_weight_summable {ι κ : Type*} [Fintype κ]
    (G : κ → ℂ) (r : ι → κ) (f : ι → ℂ) (hf : Summable f) :
    Summable (fun n => G (r n) * f n) := by
  let C : ℝ := ∑ a : κ, ‖G a‖
  have hG (n : ι) : ‖G (r n)‖ ≤ C :=
    Finset.single_le_sum (fun a _ => norm_nonneg (G a)) (Finset.mem_univ _)
  apply (hf.norm.mul_left C).of_norm_bounded
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hG n) (norm_nonneg _)

theorem periodic_weight_pair_sum_residues (q : ℕ) [NeZero q]
    (G : ZMod q → ZMod q → ℂ) (f : ℤ × ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ × ℤ, G (n.1 : ZMod q) (n.2 : ZMod q) * f n) =
      ∑ a : Fin q × Fin q, G (a.1.val : ZMod q) (a.2.val : ZMod q) *
        ∑' n : ℤ × ℤ, f (n.1 * q + a.1.val, n.2 * q + a.2.val) := by
  rw [integer_pair_sum_residues q _
    (finite_weight_summable (fun a : ZMod q × ZMod q => G a.1 a.2)
      (fun n : ℤ × ℤ => ((n.1 : ZMod q), (n.2 : ZMod q))) f hf)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, zero_add, tsum_mul_left]

end EllipticFirstMoment
