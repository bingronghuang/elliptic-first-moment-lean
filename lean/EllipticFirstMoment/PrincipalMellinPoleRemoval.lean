import EllipticFirstMoment.PrincipalMellinIntegrandResidue
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit false

/-! # Removing the pole of the actual first Mellin integrand

For the genuine Dirichlet L-function and the cubic Mellin kernel, the
residue proved in `PrincipalMellinIntegrandResidue` determines an entire
extension of `(s - 1) * f s`. The divided difference of that extension
is an entire extension of `f s - r / (s - 1)`.

This supplies the analytic removal of the principal pole at `s = 1`.
The finite rectangle identity, bounds on its horizontal edges, and rapid
decay of the residue kernel remain separate tasks. In particular, this
file does not assume or prove the final contour shift.

Subtracting `r / (s - 1)` generally leaves a regular part with a
`1 / |Im s|` tail. No vertical integrability or rapid decay of this
regular part is asserted. A contour shift must first handle the pole on
a finite rectangle and then estimate the original integrand at infinity.

New source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter Filter Set
open scoped Classical Topology

/-- The value at the possible pole is the independently proved residue. -/
noncomputable def mellinPoleNumerator (f : ℂ → ℂ) (r : ℂ) : ℂ → ℂ :=
  Function.update (fun s : ℂ => (s - 1) * f s) 1 r

theorem mellinPoleNumerator_one (f : ℂ → ℂ) (r : ℂ) :
    mellinPoleNumerator f r 1 = r := by
  simp only [mellinPoleNumerator, Function.update_self]

theorem mellinPoleNumerator_of_ne (f : ℂ → ℂ) (r : ℂ)
    {s : ℂ} (hs : s ≠ 1) :
    mellinPoleNumerator f r s = (s - 1) * f s := by
  exact Function.update_of_ne hs ..

/-- A proved residue limit removes the singularity of the numerator.
The hypotheses are discharged for the actual Mellin integrand below. -/
theorem mellinPoleNumerator_differentiable {f : ℂ → ℂ} {r : ℂ}
    (hf : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s)
    (hres : Tendsto (fun s : ℂ => (s - 1) * f s) (𝓝[≠] 1) (𝓝 r)) :
    Differentiable ℂ (mellinPoleNumerator f r) := by
  unfold mellinPoleNumerator
  rw [← differentiableOn_univ,
    ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (c := 1) Filter.univ_mem]
  refine ⟨?_, continuousAt_update_same.mpr hres⟩
  refine DifferentiableOn.congr (f := fun s : ℂ => (s - 1) * f s) ?_ ?_
  · intro s hs
    exact ((differentiableAt_id.sub_const 1).mul
      (hf s (Set.mem_sdiff_singleton.mp hs).2)).differentiableWithinAt
  · intro s hs
    exact Function.update_of_ne (Set.mem_sdiff_singleton.mp hs).2 ..

/-- The regular part takes its derivative-defined value at the pole. -/
noncomputable def mellinPoleRegularPart (f : ℂ → ℂ) (r : ℂ) : ℂ → ℂ :=
  dslope (mellinPoleNumerator f r) 1

theorem mellinPoleRegularPart_one (f : ℂ → ℂ) (r : ℂ) :
    mellinPoleRegularPart f r 1 = deriv (mellinPoleNumerator f r) 1 := by
  exact dslope_same _ _

theorem mellinPoleRegularPart_eq_of_ne (f : ℂ → ℂ) (r : ℂ)
    {s : ℂ} (hs : s ≠ 1) :
    mellinPoleRegularPart f r s = f s - r / (s - 1) := by
  unfold mellinPoleRegularPart
  rw [dslope_of_ne _ hs]
  simp only [slope, vsub_eq_sub, smul_eq_mul,
    mellinPoleNumerator_of_ne f r hs, mellinPoleNumerator_one]
  field_simp [sub_ne_zero.mpr hs] <;> ring

theorem mellinPoleRegularPart_differentiable {f : ℂ → ℂ} {r : ℂ}
    (hf : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s)
    (hres : Tendsto (fun s : ℂ => (s - 1) * f s) (𝓝[≠] 1) (𝓝 r)) :
    Differentiable ℂ (mellinPoleRegularPart f r) := by
  unfold mellinPoleRegularPart
  apply differentiableOn_univ.mp
  exact (Complex.differentiableOn_dslope (c := 1) (s := Set.univ)
    Filter.univ_mem).mpr (mellinPoleNumerator_differentiable hf hres).differentiableOn

/-- The regular part of the original first Mellin integrand, with its
actual character, coefficient polynomial, and oscillatory kernel. -/
noncomputable def youngCubicDirichletRegularPart
    (F : ℝ × ℝ → ℂ) (U V : ℝ) (q : ℚ)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (χ : DirichletCharacter ℂ Q)
    (a : ℕ → ℂ) (ns : Finset ℕ) (s₂ : ℂ) : ℂ → ℂ :=
  mellinPoleRegularPart
    (fun s₁ : ℂ => ρ.LFunction s₁ *
      (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q s₁ s₂))
    ((if ρ = 1 then (principalDirichletResidue ℓ : ℂ) else 0) *
      (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q 1 s₂))

/-- All analytic hypotheses of the general pole removal are proved for
the actual integrand; its residue is not an additional assumption. -/
theorem youngCubicDirichletRegularPart_differentiable
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hF : Continuous F)
    (hsupport : SupportedInPositiveBox L F) (q : ℚ) (hq : q ≠ 0)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ)
    (χ : DirichletCharacter ℂ Q) (a : ℕ → ℂ) (ns : Finset ℕ) (s₂ : ℂ) :
    Differentiable ℂ (youngCubicDirichletRegularPart F U V q ρ χ a ns s₂) := by
  unfold youngCubicDirichletRegularPart
  apply mellinPoleRegularPart_differentiable
  · intro s₁ hs₁
    exact (DirichletCharacter.differentiableAt_LFunction ρ s₁ (Or.inl hs₁)).mul
      (((youngCubicMellinKernel_differentiable_first hL hU hV hF hsupport q hq s₂)
        s₁).const_mul (dirichletPolynomial χ a ns s₂))
  · exact youngCubicDirichlet_integrand_residue hL hU hV hF hsupport q hq ρ χ a ns s₂

theorem youngCubicDirichletRegularPart_eq_of_ne
    (F : ℝ × ℝ → ℂ) (U V : ℝ) (q : ℚ)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (χ : DirichletCharacter ℂ Q)
    (a : ℕ → ℂ) (ns : Finset ℕ) (s₂ : ℂ) {s₁ : ℂ} (hs₁ : s₁ ≠ 1) :
    youngCubicDirichletRegularPart F U V q ρ χ a ns s₂ s₁ =
      ρ.LFunction s₁ *
        (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q s₁ s₂) -
      ((if ρ = 1 then (principalDirichletResidue ℓ : ℂ) else 0) *
        (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q 1 s₂)) /
        (s₁ - 1) := by
  exact mellinPoleRegularPart_eq_of_ne _ _ hs₁

/-- The exact decomposition to be used on contour edges avoiding `1`. -/
theorem youngCubicDirichlet_integrand_eq_regularPart_add_pole
    (F : ℝ × ℝ → ℂ) (U V : ℝ) (q : ℚ)
    {Q ℓ : ℕ} [NeZero ℓ] (ρ : DirichletCharacter ℂ ℓ) (χ : DirichletCharacter ℂ Q)
    (a : ℕ → ℂ) (ns : Finset ℕ) (s₂ : ℂ) {s₁ : ℂ} (hs₁ : s₁ ≠ 1) :
    ρ.LFunction s₁ *
        (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q s₁ s₂) =
      youngCubicDirichletRegularPart F U V q ρ χ a ns s₂ s₁ +
        ((if ρ = 1 then (principalDirichletResidue ℓ : ℂ) else 0) *
          (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q 1 s₂)) /
          (s₁ - 1) := by
  rw [youngCubicDirichletRegularPart_eq_of_ne F U V q ρ χ a ns s₂ hs₁]
  ring

/-- In the principal case the pole coefficient includes the exact
`U * V ^ s₂` scale and the normalized residue kernel. -/
theorem principalMellin_integrand_eq_regularPart_add_normalized_pole
    (F : ℝ × ℝ → ℂ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : ℚ)
    {Q ℓ : ℕ} [NeZero ℓ] (χ : DirichletCharacter ℂ Q)
    (a : ℕ → ℂ) (ns : Finset ℕ) (s₂ : ℂ) {s₁ : ℂ} (hs₁ : s₁ ≠ 1) :
    (1 : DirichletCharacter ℂ ℓ).LFunction s₁ *
        (dirichletPolynomial χ a ns s₂ * youngCubicMellinKernel F U V q s₁ s₂) =
      youngCubicDirichletRegularPart F U V q (1 : DirichletCharacter ℂ ℓ) χ a ns s₂ s₁ +
        ((principalDirichletResidue ℓ : ℂ) *
          (dirichletPolynomial χ a ns s₂ * (((U : ℂ) * (V : ℂ) ^ s₂) *
            normalizedPrincipalResidueKernel F (U ^ 3 / (V * (q : ℝ))) s₂))) /
          (s₁ - 1) := by
  have h := youngCubicDirichlet_integrand_eq_regularPart_add_pole F U V q
    (1 : DirichletCharacter ℂ ℓ) χ a ns s₂ hs₁
  simpa only [if_pos rfl, ite_true, principal_residue_kernel_scale F hU hV] using h

#print axioms mellinPoleNumerator_one
#print axioms mellinPoleNumerator_of_ne
#print axioms mellinPoleNumerator_differentiable
#print axioms mellinPoleRegularPart_one
#print axioms mellinPoleRegularPart_eq_of_ne
#print axioms mellinPoleRegularPart_differentiable
#print axioms youngCubicDirichletRegularPart_differentiable
#print axioms youngCubicDirichletRegularPart_eq_of_ne
#print axioms youngCubicDirichlet_integrand_eq_regularPart_add_pole
#print axioms principalMellin_integrand_eq_regularPart_add_normalized_pole

end EllipticFirstMoment
