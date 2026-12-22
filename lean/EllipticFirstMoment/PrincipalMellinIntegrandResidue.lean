import EllipticFirstMoment.DirichletLFunctionResidue
import EllipticFirstMoment.PrincipalResidueMellinKernel
import EllipticFirstMoment.CompactMellinAnalytic

set_option autoImplicit false

/-! # The residue of the actual Mellin integrand

The cubic kernel is entire in the first Mellin variable. Multiplication
with the genuine Dirichlet L-function residue therefore identifies the
punctured limit of the entire original integrand. The principal case is
then normalized using the proved positive changes of variables.
This proves a local residue identity, not a contour-shift theorem or the
rapid decay in the normalized oscillation parameter.
Draft pending coordinated build.
-/

namespace EllipticFirstMoment

open DirichletCharacter Filter
open scoped Classical Topology

theorem youngCubicDirichlet_integrand_residue
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ)
    (χ : DirichletCharacter ℂ Q) (a : ℕ → ℂ) (ns : Finset ℕ) (s₂ : ℂ) :
    Tendsto (fun s₁ : ℂ => (s₁ - 1) *
      (ρ.LFunction s₁ * (dirichletPolynomial χ a ns s₂ *
        youngCubicMellinKernel F U V q s₁ s₂)))
      (𝓝[≠] 1)
      (𝓝 ((if ρ = 1 then (principalDirichletResidue ℓ : ℂ) else 0) *
        (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q 1 s₂))) := by
  have hkernel : Tendsto (fun s₁ : ℂ => youngCubicMellinKernel F U V q s₁ s₂)
      (𝓝[≠] 1) (𝓝 (youngCubicMellinKernel F U V q 1 s₂)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((youngCubicMellinKernel_differentiable_first hL hU hV hF hsupport q hq s₂ 1).continuousAt.tendsto)
  have hfactor : Tendsto (fun s₁ : ℂ => dirichletPolynomial χ a ns s₂ *
      youngCubicMellinKernel F U V q s₁ s₂) (𝓝[≠] 1)
      (𝓝 (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q 1 s₂)) :=
    tendsto_const_nhds.mul hkernel
  have he (s₁ : ℂ) : (s₁ - 1) *
      (ρ.LFunction s₁ * (dirichletPolynomial χ a ns s₂ *
        youngCubicMellinKernel F U V q s₁ s₂)) =
      ((s₁ - 1) * ρ.LFunction s₁) *
        (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q s₁ s₂) := by ring
  simp_rw [he]
  exact (dirichlet_LFunction_residue ρ).mul hfactor

theorem youngCubicDirichlet_nonprincipal_integrand_residue
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (hρ : ρ ≠ 1)
    (χ : DirichletCharacter ℂ Q) (a : ℕ → ℂ) (ns : Finset ℕ) (s₂ : ℂ) :
    Tendsto (fun s₁ : ℂ => (s₁ - 1) *
      (ρ.LFunction s₁ * (dirichletPolynomial χ a ns s₂ *
        youngCubicMellinKernel F U V q s₁ s₂))) (𝓝[≠] 1) (𝓝 0) := by
  simpa only [if_neg hρ, zero_mul] using
    youngCubicDirichlet_integrand_residue hL hU hV hF hsupport q hq ρ χ a ns s₂

/-- The character at the first Mellin variable is the actual lifted cubic
character at `lcm(q₀,d)`, retaining all displayed-modulus Euler zeros. -/
theorem principalMellin_integrand_normalized_residue
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0)
    {q₀ d Q : ℕ} [NeZero q₀] [NeZero d]
    (χ₀ : DirichletCharacter ℂ q₀) (ξ : DirichletCharacter ℂ d)
    (hprincipal : (changeLevel (Nat.dvd_lcm_left q₀ d) χ₀)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q₀ d) ξ = 1)
    (χ : DirichletCharacter ℂ Q) (a : ℕ → ℂ) (ns : Finset ℕ) (s₂ : ℂ) :
    letI : NeZero (q₀.lcm d) := ⟨Nat.lcm_ne_zero (NeZero.ne q₀) (NeZero.ne d)⟩
    let ρ := (changeLevel (Nat.dvd_lcm_left q₀ d) χ₀)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q₀ d) ξ
    Tendsto (fun s₁ : ℂ => (s₁ - 1) *
      (ρ.LFunction s₁ * (dirichletPolynomial χ a ns s₂ *
        youngCubicMellinKernel F U V q s₁ s₂)))
      (𝓝[≠] 1)
      (𝓝 ((principalDirichletResidue (q₀.lcm d) : ℂ) *
        (dirichletPolynomial χ a ns s₂ * (((U : ℂ) * (V : ℂ) ^ s₂) *
          normalizedPrincipalResidueKernel F (U ^ 3 / (V * (q : ℝ))) s₂)))) := by
  letI : NeZero (q₀.lcm d) := ⟨Nat.lcm_ne_zero (NeZero.ne q₀) (NeZero.ne d)⟩
  dsimp only
  have hres := youngCubicDirichlet_integrand_residue hL hU hV hF hsupport q hq
    ((changeLevel (Nat.dvd_lcm_left q₀ d) χ₀)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q₀ d) ξ) χ a ns s₂
  simpa only [hprincipal, if_pos rfl, ite_true, principal_residue_kernel_scale F hU hV] using hres

theorem principalMellin_integrand_residue_norm_le
    (F : ℝ × ℝ → ℂ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (q : ℚ) (ℓ : ℕ) {Q : ℕ} (χ : DirichletCharacter ℂ Q)
    (a : ℕ → ℂ) (ns : Finset ℕ) {s₂ : ℂ} (hs₂ : s₂.re = 1 / 2) :
    ‖(principalDirichletResidue ℓ : ℂ) *
      (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q 1 s₂)‖ ≤
        U * Real.sqrt V * ‖dirichletPolynomial χ a ns s₂‖ *
          ‖normalizedPrincipalResidueKernel F (U ^ 3 / (V * (q : ℝ))) s₂‖ := by
  rw [norm_mul, norm_mul, principal_residue_kernel_scale_norm F hU hV q hs₂]
  calc
    _ ≤ 1 * (‖dirichletPolynomial χ a ns s₂‖ *
        (U * Real.sqrt V * ‖normalizedPrincipalResidueKernel F (U ^ 3 / (V * (q : ℝ))) s₂‖)) :=
      mul_le_mul_of_nonneg_right (principalDirichletResidue_norm_le_one ℓ) (by positivity)
    _ = _ := by ring

#print axioms youngCubicDirichlet_integrand_residue
#print axioms youngCubicDirichlet_nonprincipal_integrand_residue
#print axioms principalMellin_integrand_normalized_residue
#print axioms principalMellin_integrand_residue_norm_le

end EllipticFirstMoment
