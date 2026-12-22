import EllipticFirstMoment.PeriodicParseval

/-! The two-variable multiplicative Parseval and Cauchy step in
`raw:fourier-l1`. The residue-map fiber estimate is a separate arithmetic
step; the Fourier coefficients here use actual Dirichlet characters. -/

namespace EllipticFirstMoment

open scoped BigOperators

variable {m n : ℕ} [NeZero m] [NeZero n]

noncomputable def unitCharacterKernel
    (χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n)
    (u : (ZMod m)ˣ × (ZMod n)ˣ) : ℂ :=
  χ.1 (u.1 : ZMod m) * χ.2 (u.2 : ZMod n)

theorem unitCharacterKernel_orthogonality (a b : (ZMod m)ˣ × (ZMod n)ˣ) :
    (∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
      star (unitCharacterKernel χ a) * unitCharacterKernel χ b) =
      if a = b then ((m.totient * n.totient : ℕ) : ℂ) else 0 := by
  simp only [Fintype.sum_prod_type, unitCharacterKernel, star_mul]
  calc
    _ = (∑ χ : DirichletCharacter ℂ m,
          star (χ (a.1 : ZMod m)) * χ (b.1 : ZMod m)) *
        (∑ ψ : DirichletCharacter ℂ n,
          star (ψ (a.2 : ZMod n)) * ψ (b.2 : ZMod n)) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro ψ _
      ring
    _ = _ := by
      rw [dirichlet_unit_orthogonality, dirichlet_unit_orthogonality]
      by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;>
        simp [h1, h2, Prod.ext_iff]

/-- Normalized coefficients of the two-variable character expansion. -/
noncomputable def unitFourierCoeff (G : (ZMod m)ˣ × (ZMod n)ˣ → ℂ)
    (χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n) : ℂ :=
  (∑ u : (ZMod m)ˣ × (ZMod n)ˣ, G u * unitCharacterKernel χ u) /
    ((m.totient * n.totient : ℕ) : ℂ)

theorem unitFourierCoeff_parseval (G : (ZMod m)ˣ × (ZMod n)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
      ‖unitFourierCoeff G χ‖ ^ 2) =
      (∑ u : (ZMod m)ˣ × (ZMod n)ˣ, ‖G u‖ ^ 2) /
        ((m.totient * n.totient : ℕ) : ℝ) := by
  have hC : (((m.totient * n.totient : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _))
  have hp := finite_transform_parseval unitCharacterKernel
    (((m.totient * n.totient : ℕ) : ℝ))
    (by intro a b; simpa using unitCharacterKernel_orthogonality a b) G
  simp only [unitFourierCoeff, norm_div, Complex.norm_natCast, div_pow,
    ← Finset.sum_div]
  rw [hp]
  field_simp

theorem card_complexDirichletCharacter (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  simpa only [Nat.card_eq_fintype_card] using
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

/-- Squared L1 cost of the normalized character coefficients is at most
the unnormalized L2 mass on unit residue pairs. -/
theorem unitFourierCoeff_l1_sq_le (G : (ZMod m)ˣ × (ZMod n)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
      ‖unitFourierCoeff G χ‖) ^ 2 ≤
      ∑ u : (ZMod m)ˣ × (ZMod n)ˣ, ‖G u‖ ^ 2 := by
  have hC : (((m.totient * n.totient : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (DirichletCharacter ℂ m × DirichletCharacter ℂ n))
    (fun _ => (1 : ℝ)) (fun χ => ‖unitFourierCoeff G χ‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Fintype.card_prod, card_complexDirichletCharacter] at hcs
  rw [unitFourierCoeff_parseval] at hcs
  simpa only [mul_div_cancel₀ _ hC] using hcs

/-- The Cauchy step used after the arithmetic fiber bound. Every character
and coefficient is concrete; only the bound for the sampled periodic mass
is left as a hypothesis of this analytic lemma. -/
theorem unitFourierCoeff_l1_le_sqrt (G : (ZMod m)ˣ × (ZMod n)ˣ → ℂ)
    (B : ℝ) (hB : ∑ u : (ZMod m)ˣ × (ZMod n)ˣ, ‖G u‖ ^ 2 ≤ B) :
    (∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ n,
      ‖unitFourierCoeff G χ‖) ≤ Real.sqrt B := by
  have hnonneg : 0 ≤ B :=
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hB
  have hsq := (unitFourierCoeff_l1_sq_le G).trans hB
  nlinarith [Real.sq_sqrt hnonneg, Real.sqrt_nonneg B]

end EllipticFirstMoment
