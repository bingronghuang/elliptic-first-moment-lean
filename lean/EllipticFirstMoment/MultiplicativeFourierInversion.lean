import EllipticFirstMoment.MultiplicativeParseval

/-! # Exact inversion for the actual normalized multiplicative transform

The existing coefficient uses a positive character kernel. Its inversion
therefore uses the conjugate kernel. Reindexing both characters by inversion
gives precisely the positive-character convention in the manuscript.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem unitCharacterKernel_star
    (χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n)
    (u : (ZMod m)ˣ × (ZMod n)ˣ) :
    star (unitCharacterKernel χ u) = unitCharacterKernel χ⁻¹ u := by
  change star (χ.1 (u.1 : ZMod m) * χ.2 (u.2 : ZMod n)) =
    χ.1⁻¹ (u.1 : ZMod m) * χ.2⁻¹ (u.2 : ZMod n)
  rw [star_mul, MulChar.star_apply', MulChar.star_apply']
  exact mul_comm _ _

/-- Exact inversion with the conjugate kernel and the normalization
`φ(m)φ(n)` already present in `unitFourierCoeff`. -/
theorem unitFourierCoeff_inversion
    (G : (ZMod m)ˣ × (ZMod n)ˣ → ℂ) (u : (ZMod m)ˣ × (ZMod n)ˣ) :
    (∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
      unitFourierCoeff G χ * star (unitCharacterKernel χ u)) = G u := by
  have hC : (((m.totient * n.totient : ℕ) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _))
  have hC' : (m.totient : ℂ) * (n.totient : ℂ) ≠ 0 := by
    simpa only [Nat.cast_mul] using hC
  calc
    _ = (∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
        ∑ v : (ZMod m)ˣ × (ZMod n)ˣ,
          G v * unitCharacterKernel χ v * star (unitCharacterKernel χ u)) /
        ((m.totient * n.totient : ℕ) : ℂ) := by
      simp only [unitFourierCoeff, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    _ = (∑ v : (ZMod m)ˣ × (ZMod n)ˣ, G v *
        ∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
          star (unitCharacterKernel χ u) * unitCharacterKernel χ v) /
        ((m.totient * n.totient : ℕ) : ℂ) := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ hχ
      ring
    _ = G u := by
      simp_rw [unitCharacterKernel_orthogonality]
      simp [mul_ite, eq_comm, hC']

/-- Invert both character indices so that the reconstruction uses positive
characters, as in `ρ_χ = χ̄³ ξ` in the manuscript. -/
theorem unitFourierCoeff_inversion_positive
    (G : (ZMod m)ˣ × (ZMod n)ˣ → ℂ) (u : (ZMod m)ˣ × (ZMod n)ˣ) :
    (∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
      unitFourierCoeff G χ⁻¹ * unitCharacterKernel χ u) = G u := by
  calc
    _ = ∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
        unitFourierCoeff G χ * star (unitCharacterKernel χ u) := by
      apply Fintype.sum_equiv (Equiv.inv _) _ _
      intro χ
      change unitFourierCoeff G χ⁻¹ * unitCharacterKernel χ u =
        unitFourierCoeff G χ⁻¹ * star (unitCharacterKernel χ⁻¹ u)
      rw [unitCharacterKernel_star, inv_inv]
    _ = _ := unitFourierCoeff_inversion G u

/-- The explicit two-character form. The Fourier coefficient must carry
the indices `(ξ⁻¹, ψ⁻¹)` when the factors in the variables are `ξ(z)ψ(r)`. -/
theorem unitFourierCoeff_positive_expansion
    (G : (ZMod m)ˣ × (ZMod n)ˣ → ℂ) (z : (ZMod m)ˣ) (r : (ZMod n)ˣ) :
    G (z, r) = ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ n,
      unitFourierCoeff G (ξ⁻¹, ψ⁻¹) * ξ (z : ZMod m) * ψ (r : ZMod n) := by
  simpa only [Fintype.sum_prod_type, Prod.inv_mk, unitCharacterKernel, mul_assoc] using
    (unitFourierCoeff_inversion_positive G (z, r)).symm

/-- The inverse reindexing preserves exactly the L1 cost already proved
for the normalized Fourier coefficients. -/
theorem unitFourierCoeff_inverse_l1
    (G : (ZMod m)ˣ × (ZMod n)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
      ‖unitFourierCoeff G χ⁻¹‖) =
      ∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
        ‖unitFourierCoeff G χ‖ := by
  exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)

#print axioms unitFourierCoeff_inversion
#print axioms unitFourierCoeff_positive_expansion
#print axioms unitFourierCoeff_inverse_l1

end EllipticFirstMoment
