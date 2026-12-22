import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic

set_option autoImplicit false

/-! # The genuine Dirichlet L-function residue in the principal branches

The residue is obtained from mathlib's analytic continuation of the
Dirichlet L-function. Its Euler product is positive and at most one.
Nonprincipal characters have zero residue. These statements identify
the actual pole multiplier; no residue value is assumed as an input.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter Filter
open scoped BigOperators Classical Topology

noncomputable def principalDirichletResidue (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)

theorem principalDirichletResidue_pos (q : ℕ) : 0 < principalDirichletResidue q := by
  apply Finset.prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hi : (p : ℝ)⁻¹ < 1 := by
    simpa only [one_div] using (div_lt_one hp0).mpr hp1
  exact sub_pos.mpr hi

theorem principalDirichletResidue_le_one (q : ℕ) : principalDirichletResidue q ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
    have hi : (p : ℝ)⁻¹ < 1 := by
      simpa only [one_div] using (div_lt_one hp0).mpr hp1
    exact (sub_pos.mpr hi).le
  · intro p _
    exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg p))

theorem principalDirichletResidue_complex (q : ℕ) :
    (principalDirichletResidue q : ℂ) = ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹) := by
  simp only [principalDirichletResidue, Complex.ofReal_prod, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast]

theorem principalDirichletResidue_norm_le_one (q : ℕ) :
    ‖(principalDirichletResidue q : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (principalDirichletResidue_pos q)]
  exact principalDirichletResidue_le_one q

/-- The actual principal-character L-function has this residue. The
punctured complex limit is supplied by mathlib, with its exact normalization. -/
theorem principalDirichlet_LFunction_residue (q : ℕ) [NeZero q] :
    Tendsto (fun s : ℂ => (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s)
      (𝓝[≠] 1) (𝓝 (principalDirichletResidue q : ℂ)) := by
  rw [principalDirichletResidue_complex]
  exact LFunctionTrivChar_residue_one

theorem nonprincipalDirichlet_LFunction_residue {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Tendsto (fun s : ℂ => (s - 1) * χ.LFunction s) (𝓝[≠] 1) (𝓝 0) := by
  have hcont : ContinuousAt χ.LFunction 1 :=
    (differentiableAt_LFunction χ 1 (Or.inr hχ)).continuousAt
  have hsub : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1 : ℂ)) :=
    tendsto_id.sub tendsto_const_nhds
  have hh : Tendsto (fun s : ℂ => (s - 1) * χ.LFunction s) (𝓝 1) (𝓝 0) := by
    simpa only [sub_self, zero_mul] using hsub.mul hcont.tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds hh

theorem dirichlet_LFunction_residue {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Tendsto (fun s : ℂ => (s - 1) * χ.LFunction s) (𝓝[≠] 1)
      (𝓝 (if χ = 1 then (principalDirichletResidue q : ℂ) else 0)) := by
  by_cases hχ : χ = 1
  · subst χ
    simp only [if_pos rfl]
    exact principalDirichlet_LFunction_residue q
  · rw [if_neg hχ]
    exact nonprincipalDirichlet_LFunction_residue χ hχ

/-- Apply the residue formula to the actual lifted cubic Mellin character.
Its displayed level is the least common multiple, including every Euler zero. -/
theorem principalMellin_LFunction_residue {q d : ℕ} [NeZero q] [NeZero d]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1) :
    letI : NeZero (q.lcm d) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne d)⟩
    let ρ := (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ
    Tendsto (fun s : ℂ => (s - 1) * ρ.LFunction s) (𝓝[≠] 1)
      (𝓝 (principalDirichletResidue (q.lcm d) : ℂ)) := by
  haveI : NeZero (q.lcm d) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne d)⟩
  dsimp only
  rw [hprincipal]
  exact principalDirichlet_LFunction_residue (q.lcm d)

theorem principalDirichletResidue_mul_norm_le_one (q : ℕ) (b : ℂ) (hb : ‖b‖ ≤ 1) :
    ‖(principalDirichletResidue q : ℂ) * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (principalDirichletResidue_norm_le_one q) hb
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

#print axioms principalDirichletResidue
#print axioms principalDirichletResidue_pos
#print axioms principalDirichletResidue_le_one
#print axioms principalDirichletResidue_complex
#print axioms principalDirichletResidue_norm_le_one
#print axioms principalDirichlet_LFunction_residue
#print axioms nonprincipalDirichlet_LFunction_residue
#print axioms dirichlet_LFunction_residue
#print axioms principalMellin_LFunction_residue
#print axioms principalDirichletResidue_mul_norm_le_one

end EllipticFirstMoment
