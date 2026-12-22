import EllipticFirstMoment.AnalyticNonzero
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The unique modulus of the actual weight-two functional equation

Static draft: this file has not yet been compiled or included in the root target.
The equation is imposed only on 0 < re s < 1, where both Gamma factors are
regular. It is not a claim that a raw Gamma product fills its removable
singularities at all points. Existence is an explicit classical upstream
input; uniqueness is to be proved here from the actual Euler continuation.

The arithmetic-conductor comparison is not part of the definition. See
FUNCTIONAL_EQUATION_CONDUCTOR_DESIGN_ZH.md for its separate source boundary.
-/

namespace EllipticFirstMoment

open Complex

noncomputable def ellipticArchimedeanFactor (s : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + (1 / 2 : ℂ))) *
    Complex.Gamma (s + (1 / 2 : ℂ))

noncomputable def ellipticCompletedOnRegularStrip
    (W : WeierstrassCurve ℚ) (N : ℕ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s * (1 / 2 : ℂ)) *
    (ellipticArchimedeanFactor s * normalizedEllipticL W s)

/-- The raw classical completion at the arithmetic argument s + 1/2.
As above, this definition does not fill Gamma's removable singularities. -/
noncomputable def ellipticArithmeticCompletedAtShift
    (W : WeierstrassCurve ℚ) (N : ℕ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ ((s + (1 / 2 : ℂ)) * (1 / 2 : ℂ)) *
    (ellipticArchimedeanFactor s * normalizedEllipticL W s)

theorem ellipticArithmeticCompletedAtShift_eq
    (W : WeierstrassCurve ℚ) {N : ℕ} (hN : 0 < N) (s : ℂ) :
    ellipticArithmeticCompletedAtShift W N s =
      (N : ℂ) ^ (1 / 4 : ℂ) * ellipticCompletedOnRegularStrip W N s := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold ellipticArithmeticCompletedAtShift ellipticCompletedOnRegularStrip
  rw [show (s + (1 / 2 : ℂ)) * (1 / 2 : ℂ) =
    (1 / 4 : ℂ) + s * (1 / 2 : ℂ) by ring, Complex.cpow_add _ _ hN0]
  ring

theorem ellipticArithmeticCompletedAtShift_fe_iff
    (W : WeierstrassCurve ℚ) {N : ℕ} (hN : 0 < N) (ε s : ℂ) :
    (ellipticArithmeticCompletedAtShift W N s =
      ε * ellipticArithmeticCompletedAtShift W N (1 - s)) ↔
    (ellipticCompletedOnRegularStrip W N s =
      ε * ellipticCompletedOnRegularStrip W N (1 - s)) := by
  have hc : (N : ℂ) ^ (1 / 4 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hN.ne'))
  rw [ellipticArithmeticCompletedAtShift_eq W hN,
    ellipticArithmeticCompletedAtShift_eq W hN]
  constructor
  · intro h
    apply mul_left_cancel₀ hc
    calc
      (N : ℂ) ^ (1 / 4 : ℂ) * ellipticCompletedOnRegularStrip W N s =
          ε * ((N : ℂ) ^ (1 / 4 : ℂ) *
            ellipticCompletedOnRegularStrip W N (1 - s)) := h
      _ = (N : ℂ) ^ (1 / 4 : ℂ) *
          (ε * ellipticCompletedOnRegularStrip W N (1 - s)) := by ring
  · intro h
    rw [h]
    ring

/-- The specification includes a genuine entire continuation of the actual
Euler series. Thus a zero fallback cannot supply a functional equation. -/
structure IsNormalizedEllipticFE (W : WeierstrassCurve ℚ) (N : ℕ) (ε : ℂ) : Prop where
  continuation : IsNormalizedEllipticContinuation W (normalizedEllipticL W)
  positive : 0 < N
  sign : ε = 1 ∨ ε = -1
  equation : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    ellipticCompletedOnRegularStrip W N s =
      ε * ellipticCompletedOnRegularStrip W N (1 - s)

theorem ellipticArchimedeanFactor_ne_zero {s : ℂ} (hs : 0 < s.re) :
    ellipticArchimedeanFactor s ≠ 0 := by
  apply mul_ne_zero
  · apply Complex.cpow_ne_zero_iff.mpr
    left
    exact Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) Real.pi_pos).ne'
  · apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.add_re]
    norm_num
    linarith

theorem norm_ellipticCompletedOnRegularStrip
    (W : WeierstrassCurve ℚ) {N : ℕ} (hN : 0 < N) (s : ℂ) :
    ‖ellipticCompletedOnRegularStrip W N s‖ =
      (N : ℝ) ^ (s.re / 2) *
        ‖ellipticArchimedeanFactor s * normalizedEllipticL W s‖ := by
  unfold ellipticCompletedOnRegularStrip
  rw [norm_mul]
  congr 1
  simpa [Complex.mul_re, div_eq_mul_inv] using
    Complex.norm_cpow_eq_rpow_re_of_pos
      (show (0 : ℝ) < N by exact_mod_cast hN) (s * (1 / 2 : ℂ))

theorem IsNormalizedEllipticFE.norm_equation
    {W : WeierstrassCurve ℚ} {N : ℕ} {ε s : ℂ}
    (h : IsNormalizedEllipticFE W N ε) (hs : 0 < s.re) (hs' : s.re < 1) :
    (N : ℝ) ^ (s.re / 2) *
        ‖ellipticArchimedeanFactor s * normalizedEllipticL W s‖ =
      (N : ℝ) ^ ((1 - s.re) / 2) *
        ‖ellipticArchimedeanFactor (1 - s) * normalizedEllipticL W (1 - s)‖ := by
  have hε : ‖ε‖ = 1 := by rcases h.sign with rfl | rfl <;> simp
  have heq := congrArg norm (h.equation s hs hs')
  simpa only [norm_mul, hε, one_mul,
    norm_ellipticCompletedOnRegularStrip W h.positive,
    Complex.sub_re, Complex.one_re] using heq

private theorem real_functional_equation_rescale
    {N a b σ : ℝ} (hN : 0 < N)
    (h : N ^ (σ / 2) * a = N ^ ((1 - σ) / 2) * b) :
    N ^ (σ - 1 / 2) * a = b := by
  have hpow : N ^ ((1 - σ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  calc
    N ^ (σ - 1 / 2) * a =
        (N ^ (σ / 2) * a) / N ^ ((1 - σ) / 2) := by
      rw [show σ - 1 / 2 = σ / 2 - (1 - σ) / 2 by ring,
        Real.rpow_sub hN]
      ring
    _ = b := (div_eq_iff hpow).mpr (by simpa only [mul_comm b] using h)

theorem normalizedEllipticFE_modulus_unique
    {W : WeierstrassCurve ℚ} {N M : ℕ} {ε δ : ℂ}
    (hN : IsNormalizedEllipticFE W N ε)
    (hM : IsNormalizedEllipticFE W M δ) : N = M := by
  obtain ⟨s, hs, hs', hLs⟩ :=
    normalizedEllipticContinuation_exists_ne_zero_right_strip hN.continuation
  have hs0 : 0 < s.re := lt_trans (by norm_num) hs
  have ha : ‖ellipticArchimedeanFactor s * normalizedEllipticL W s‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mul_ne_zero (ellipticArchimedeanFactor_ne_zero hs0) hLs)
  have hNr := real_functional_equation_rescale
    (show (0 : ℝ) < N by exact_mod_cast hN.positive) (hN.norm_equation hs0 hs')
  have hMr := real_functional_equation_rescale
    (show (0 : ℝ) < M by exact_mod_cast hM.positive) (hM.norm_equation hs0 hs')
  have hp : (N : ℝ) ^ (s.re - 1 / 2) = (M : ℝ) ^ (s.re - 1 / 2) :=
    mul_right_cancel₀ ha (hNr.trans hMr.symm)
  have hreal : (N : ℝ) = (M : ℝ) :=
    (Real.rpow_left_inj (Nat.cast_nonneg N) (Nat.cast_nonneg M)
      (sub_pos.mpr hs).ne').mp hp
  exact_mod_cast hreal

theorem normalizedEllipticFE_rootNumber_unique
    {W : WeierstrassCurve ℚ} {N : ℕ} {ε δ : ℂ}
    (hε : IsNormalizedEllipticFE W N ε)
    (hδ : IsNormalizedEllipticFE W N δ) : ε = δ := by
  obtain ⟨s, hs, hs', hLs⟩ :=
    normalizedEllipticContinuation_exists_ne_zero_right_strip hε.continuation
  have hs0 : 0 < s.re := lt_trans (by norm_num) hs
  have hNs : (N : ℂ) ^ (s * (1 / 2 : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hε.positive.ne'))
  have hcs : ellipticCompletedOnRegularStrip W N s ≠ 0 :=
    mul_ne_zero hNs (mul_ne_zero (ellipticArchimedeanFactor_ne_zero hs0) hLs)
  have hcr : ellipticCompletedOnRegularStrip W N (1 - s) ≠ 0 := by
    intro hz
    have heq := hε.equation s hs0 hs'
    rw [hz, mul_zero] at heq
    exact hcs heq
  exact mul_right_cancel₀ hcr ((hε.equation s hs0 hs').symm.trans (hδ.equation s hs0 hs'))

/-- The least positive modulus satisfying the actual functional equation.
Its zero fallback has no analytic or arithmetic specification. -/
noncomputable def ellipticFEConductor (W : WeierstrassCurve ℚ) : ℕ := by
  classical
  exact if h : ∃ N, ∃ ε, IsNormalizedEllipticFE W N ε then Nat.find h else 0

noncomputable def ellipticFERootNumber (W : WeierstrassCurve ℚ) : ℂ := by
  classical
  exact if h : ∃ N, ∃ ε, IsNormalizedEllipticFE W N ε then
    Classical.choose (Nat.find_spec h) else 0

theorem ellipticFEConductor_spec {W : WeierstrassCurve ℚ}
    (h : ∃ N, ∃ ε, IsNormalizedEllipticFE W N ε) :
    IsNormalizedEllipticFE W (ellipticFEConductor W) (ellipticFERootNumber W) := by
  classical
  unfold ellipticFEConductor ellipticFERootNumber
  rw [dite_eq_left h, dite_eq_left h]
  exact Classical.choose_spec (Nat.find_spec h)

theorem ellipticFEConductor_eq_of_FE {W : WeierstrassCurve ℚ} {N : ℕ} {ε : ℂ}
    (h : IsNormalizedEllipticFE W N ε) : ellipticFEConductor W = N :=
  normalizedEllipticFE_modulus_unique (ellipticFEConductor_spec ⟨N, ε, h⟩) h

theorem ellipticFERootNumber_eq_of_FE {W : WeierstrassCurve ℚ} {N : ℕ} {ε : ℂ}
    (h : IsNormalizedEllipticFE W N ε) : ellipticFERootNumber W = ε := by
  have hspec := ellipticFEConductor_spec ⟨N, ε, h⟩
  rw [ellipticFEConductor_eq_of_FE h] at hspec
  exact normalizedEllipticFE_rootNumber_unique hspec h

/-- Classical existence only: Silverman, Arithmetic of Elliptic Curves,
2nd ed., Appendix C, Theorem 16.3, after the shift s ↦ s + 1/2.
This proposition is not asserted as an axiom or proved in this project. -/
def EllipticFunctionalEquationInput : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.IsElliptic → ∃ N, ∃ ε, IsNormalizedEllipticFE W N ε

theorem EllipticFunctionalEquationInput.continuation
    (input : EllipticFunctionalEquationInput) : EllipticContinuationInput := by
  intro W hW
  obtain ⟨N, ε, h⟩ := input W hW
  exact ⟨normalizedEllipticL W, h.continuation⟩

end EllipticFirstMoment
