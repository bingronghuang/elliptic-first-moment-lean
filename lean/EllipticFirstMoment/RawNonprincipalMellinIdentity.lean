import EllipticFirstMoment.RawNonprincipalCompleteSupport
import EllipticFirstMoment.YoungCubicShiftedFormula

set_option autoImplicit false

/-!
# The actual complete signed lattice sum on the central Mellin lines

The finite support is the specified complete signed support, not an arbitrary
set. The original r,Q filter, common coefficient, lifted character, phase
denominator and scale H/D are retained. The nonprincipal condition is obtained
from membership in the actual character fiber.

The exact shifted formula has t₂ outside and t₁ inside and keeps (2π)⁻².
The kernel proposition remains an explicit premise until its independent
compact-support proof has passed the complete build. No Dirichlet mean-square
bound or original-block identity is assumed here. Joint integrability and
the finite weighted character estimate are separate subsequent steps.

Development source awaiting compilation; not part of the certified scope.
-/

namespace EllipticFirstMoment

open MeasureTheory DirichletCharacter
open scoped BigOperators Classical SchwartzMap ContDiff

/-- The actual inner Mellin row with the original common coefficient. -/
noncomputable def rawSignedCharacterMellinRow
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m] [NeZero (q.lcm m)]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) (Q D : ℕ) (k ε : ℤ)
    (R : Finset ℕ) (b : ℕ → ℂ) (t₂ t₁ : ℝ) : ℂ :=
  ((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
    changeLevel (Nat.dvd_lcm_right q m) ξ).LFunction
      ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I) *
    (dirichletPolynomial χ (RawMellin.commonCoefficient b k ψ)
      (R.filter (fun r => r.Coprime Q)) ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I) *
      youngCubicMellinKernel (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
        (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
        ((1 / 2 : ℂ) + (t₁ : ℂ) * Complex.I)
        ((1 / 2 : ℂ) + (t₂ : ℂ) * Complex.I))

/-- The outer integral is genuinely integrable, by the proved contour
formula on each row and absolute integrability on the initial line. -/
theorem rawSignedCharacterMellinRow_outer_integrable
    (hYoung : YoungCubicMellinKernelInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m] [NeZero (q.lcm m)]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (hχ : χ ∈ rawNonprincipalMellinCharacters q m ξ)
    (ψ : DirichletCharacter ℂ c) (Q D : ℕ) (hQ : 0 < Q) (hD : 0 < D)
    (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (R : Finset ℕ) (b : ℕ → ℂ) :
    Integrable (fun t₂ : ℝ => ∫ t₁ : ℝ,
      rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁) := by
  have hν : (changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ ≠ 1 := (Finset.mem_filter.mp hχ).2
  have hs : SupportedInPositiveBox 4 (RawDyadic.amplitude w X Y κ (ε : ℝ) εK) := by
    simpa only [SupportedInPositiveBox, one_div] using
      RawDyadic.amplitude_support_subset_positiveBoxFour w X Y κ (ε : ℝ) εK
  simpa only [rawSignedCharacterMellinRow, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using
    youngCubicDirichlet_nonprincipal_outer_integrable hYoung (by norm_num : (1 : ℝ) < 4)
    (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
    (RawDyadic.amplitude_contDiff w X Y κ (ε : ℝ) εK) hs
    (div_pos hH (Nat.cast_pos.mpr hD)) hP (rawSignedPhaseDenominator Q D ε)
    (rawSignedPhaseDenominator_ne_zero hQ hD hε) _ hν χ
    (RawMellin.commonCoefficient b k ψ) (R.filter (fun r => r.Coprime Q))
    (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2)

/-- The specified original finite support gives the exact shifted Mellin
identity. The supplied kernel premise is the only analytic premise here. -/
theorem rawSignedCharacterLatticeSum_complete_eq_mellin
    (hYoung : YoungCubicMellinKernelInput)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m] [NeZero (q.lcm m)]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (hχ : χ ∈ rawNonprincipalMellinCharacters q m ξ)
    (ψ : DirichletCharacter ℂ c) (Q D : ℕ) (hQ : 0 < Q) (hD : 0 < D)
    (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (R : Finset ℕ) (b : ℕ → ℂ) :
    rawSignedCharacterLatticeSum w X Y κ εK H P χ ξ ψ Q D k ε
        (rawSignedCompleteSupport H ε) R b =
      (((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ t₂ : ℝ, ∫ t₁ : ℝ,
          rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁)) := by
  rw [rawSignedCharacterLatticeSum_complete_eq_tsum w X Y κ εK hH hP
    χ ξ ψ Q D hD k hε R b]
  have hν : (changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ ≠ 1 := (Finset.mem_filter.mp hχ).2
  have hs : SupportedInPositiveBox 4 (RawDyadic.amplitude w X Y κ (ε : ℝ) εK) := by
    simpa only [SupportedInPositiveBox, one_div] using
      RawDyadic.amplitude_support_subset_positiveBoxFour w X Y κ (ε : ℝ) εK
  simpa only [rawSignedCharacterMellinRow, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using
    (youngCubicDirichlet_nonprincipal_hasSum_shifted_iterated hYoung
    (by norm_num : (1 : ℝ) < 4) (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
    (RawDyadic.amplitude_contDiff w X Y κ (ε : ℝ) εK) hs
    (div_pos hH (Nat.cast_pos.mpr hD)) hP (rawSignedPhaseDenominator Q D ε)
    (rawSignedPhaseDenominator_ne_zero hQ hD hε) _ hν χ
    (RawMellin.commonCoefficient b k ψ) (R.filter (fun r => r.Coprime Q))
    (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2)).tsum_eq

#print axioms rawSignedCharacterMellinRow
#print axioms rawSignedCharacterMellinRow_outer_integrable
#print axioms rawSignedCharacterLatticeSum_complete_eq_mellin

end EllipticFirstMoment
