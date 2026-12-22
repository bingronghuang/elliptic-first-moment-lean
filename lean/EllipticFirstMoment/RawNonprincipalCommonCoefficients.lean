import EllipticFirstMoment.RawPrincipalDyadicBlock
import EllipticFirstMoment.RawSignedCharacterWeight
import EllipticFirstMoment.YoungCubicAmplitude
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

set_option autoImplicit false

/-!
# Common coefficients and finite support in the actual nonprincipal bridge

The common r coefficient retains the normalized Gauss factor, the periodic
character psi, and the original signed Jacobi factor. It is independent of
chi. The remaining chi-dependent sign constants are exactly the bounded
weights accepted by RawWeightedMellinKernel.

The finite-support lemmas distinguish a proved zero condition from a claim
that an arbitrary original finite set contains the full dyadic support.
The actual amplitude gives a concrete finite natural range. No equality
with an arbitrary finite h set, Mellin inversion, contour shift, or
nonprincipal estimate is asserted here.
-/

namespace EllipticFirstMoment

open DirichletCharacter Set
open scoped BigOperators Classical SchwartzMap

namespace RawMellin

/-- All factors except chi(r) enter one common coefficient sequence.
The required r,Q coprimality mask remains in the finite r set. -/
noncomputable def commonCoefficient {c : ℕ} [NeZero c]
    (b : ℕ → ℂ) (k : ℤ) (ψ : DirichletCharacter ℂ c) (r : ℕ) : ℂ :=
  rawPrincipalNormalizedCoefficient b r * ψ (r : ZMod c) *
    rawPrincipalJacobiFactor c k r

theorem commonCoefficient_zero {c : ℕ} [NeZero c]
    (b : ℕ → ℂ) (k : ℤ) (ψ : DirichletCharacter ℂ c) :
    commonCoefficient b k ψ 0 = 0 := by
  simp [commonCoefficient, rawPrincipalNormalizedCoefficient]

/-- On the original squarefree support the common sequence satisfies the
same bound as b. Quadratic reciprocity is not needed for this conclusion. -/
theorem commonCoefficient_norm_le {c : ℕ} [NeZero c]
    (b : ℕ → ℂ) (k : ℤ) (ψ : DirichletCharacter ℂ c) {r : ℕ}
    (hr : 0 < r) (hsf : Squarefree r) (h6 : r.Coprime 6) :
    ‖commonCoefficient b k ψ r‖ ≤ ‖b r‖ := by
  rw [commonCoefficient, norm_mul, norm_mul,
    rawPrincipalNormalizedCoefficient_norm b hr hsf h6]
  calc
    _ ≤ (‖b r‖ * 1) * 1 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (ψ.norm_le_one _) (norm_nonneg _))
        (rawPrincipalJacobiFactor_norm_le c k r) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) zero_le_one)
    _ = _ := by ring

theorem commonCoefficient_divisor_bound {c : ℕ} [NeZero c]
    (b : ℕ → ℂ) (k : ℤ) (ψ : DirichletCharacter ℂ c) {r : ℕ}
    (hr : 0 < r) (hsf : Squarefree r) (h6 : r.Coprime 6)
    (C_b : ℝ) (j : ℕ) (hb : ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ j) :
    ‖commonCoefficient b k ψ r‖ ≤ C_b * (r.divisors.card : ℝ) ^ j :=
  (commonCoefficient_norm_le b k ψ hr hsf h6).trans hb

/-- This identity explicitly keeps the same common coefficient for every
chi; neither psi(r) nor the signed Jacobi value is lost. -/
theorem commonCoefficient_character_factor {c q : ℕ} [NeZero c]
    (b : ℕ → ℂ) (k : ℤ) (ψ : DirichletCharacter ℂ c)
    (χ : DirichletCharacter ℂ q) (r : ℕ) :
    rawPrincipalNormalizedCoefficient b r *
        (χ (r : ZMod q) * ψ (r : ZMod c)) * rawPrincipalJacobiFactor c k r =
      commonCoefficient b k ψ r * χ (r : ZMod q) := by
  unfold commonCoefficient
  ring

/-- The literal coefficient, multiplied by the signed z-character value,
factors into a chi-independent Fourier coefficient and the existing weight. -/
theorem originalCharacterCoeff_signed_factorization {c q m : ℕ}
    [NeZero c] [NeZero q] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (d0 e a₀ : ℕ) (k ε : ℤ)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) :
    rawOriginalCharacterCoeff G d0 e a₀ k χ ξ ψ *
        ((star (χ (ε : ZMod q))) ^ 3 * ξ (ε : ZMod m)) =
      (unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (d0 * e) k)
        (ξ⁻¹, ψ⁻¹) * ξ (ε : ZMod m)) *
      (signedCharacterWeight χ a₀ e ε *
        (gaussSum χ ZMod.stdAddChar / (q.totient : ℂ))) := by
  simp only [rawOriginalCharacterCoeff, signedCharacterWeight, div_eq_mul_inv]
  ring

/-- The original signed weight, specialized to a₀=d₀³/d, has norm at most
one even on the branches where a₀ or e is not a unit modulo q. -/
theorem originalSignedCharacterWeight_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (d e : ℕ) (ε : ℤ) :
    ‖signedCharacterWeight χ (cubeDivisorRoot d ^ 3 / d) e ε‖ ≤ 1 :=
  signedCharacterWeight_norm_le χ (cubeDivisorRoot d ^ 3 / d) e ε

end RawMellin

/-- This is a finite-support identity, with its pointwise zero premise
displayed. It does not certify that an arbitrary original h set is complete. -/
theorem finite_lattice_sum_eq_tsum_of_amplitude_vanishing
    (F : ℝ × ℝ → ℂ) (U V : ℝ) (β : ℚ)
    (N R : Finset ℕ) (coeff : ℕ → ℕ → ℂ)
    (hzero : ∀ n : ℕ, n ∉ N → ∀ r ∈ R,
      youngCubicAmplitude F U V β ((n : ℝ), (r : ℝ)) = 0) :
    (∑ n ∈ N, ∑ r ∈ R,
      coeff n r * youngCubicAmplitude F U V β ((n : ℝ), (r : ℝ))) =
      ∑' n : ℕ, ∑ r ∈ R,
        coeff n r * youngCubicAmplitude F U V β ((n : ℝ), (r : ℝ)) := by
  symm
  apply tsum_eq_sum
  intro n hn
  apply Finset.sum_eq_zero
  intro r hr
  rw [hzero n hn r hr, mul_zero]

/-- Positive-box support proves a concrete finite natural range.
This conclusion has no vanishing premise and no smoothness premise. -/
theorem youngCubicAmplitude_zero_outside_nat_range
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hsupport : SupportedInPositiveBox L F)
    (β : ℚ) (N : ℕ) (hN : U * L ≤ (N : ℝ)) (n : ℕ)
    (hn : n ∉ Finset.range (N + 1)) (r : ℕ) :
    youngCubicAmplitude F U V β ((n : ℝ), (r : ℝ)) = 0 := by
  by_contra hne
  have hbox := youngCubicAmplitude_support hU hV hsupport β hne
  have hnN : n ≤ N := Nat.cast_le.mp (hbox.1.2.trans hN)
  exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hnN))

theorem youngCubic_lattice_range_sum_eq_tsum
    {F : ℝ × ℝ → ℂ} {L U V : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hsupport : SupportedInPositiveBox L F)
    (β : ℚ) (N : ℕ) (hN : U * L ≤ (N : ℝ))
    (R : Finset ℕ) (coeff : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.range (N + 1), ∑ r ∈ R,
      coeff n r * youngCubicAmplitude F U V β ((n : ℝ), (r : ℝ))) =
      ∑' n : ℕ, ∑ r ∈ R,
        coeff n r * youngCubicAmplitude F U V β ((n : ℝ), (r : ℝ)) :=
  finite_lattice_sum_eq_tsum_of_amplitude_vanishing F U V β
    (Finset.range (N + 1)) R coeff
    (fun n hn r _ => youngCubicAmplitude_zero_outside_nat_range hU hV hsupport β N hN n hn r)

/-- The actual raw amplitude supplies its own support proof. This equality
uses the explicit range ceil(4U)+1; it says nothing about an arbitrary S. -/
theorem raw_actual_lattice_range_sum_eq_tsum
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK : ℝ)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (β : ℚ)
    (R : Finset ℕ) (coeff : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.range (⌈U * 4⌉₊ + 1), ∑ r ∈ R,
      coeff n r *
        youngCubicAmplitude (RawDyadic.amplitude w X Y κ εH εK) U V β
          ((n : ℝ), (r : ℝ))) =
      ∑' n : ℕ, ∑ r ∈ R,
        coeff n r *
          youngCubicAmplitude (RawDyadic.amplitude w X Y κ εH εK) U V β
            ((n : ℝ), (r : ℝ)) :=
  youngCubic_lattice_range_sum_eq_tsum (L := 4) hU hV
    (by simpa only [SupportedInPositiveBox, one_div] using
      RawDyadic.amplitude_support_subset_positiveBoxFour w X Y κ εH εK)
    β ⌈U * 4⌉₊ (Nat.le_ceil (U * 4)) R coeff

#print axioms RawMellin.commonCoefficient
#print axioms RawMellin.commonCoefficient_zero
#print axioms RawMellin.commonCoefficient_norm_le
#print axioms RawMellin.commonCoefficient_divisor_bound
#print axioms RawMellin.commonCoefficient_character_factor
#print axioms RawMellin.originalCharacterCoeff_signed_factorization
#print axioms RawMellin.originalSignedCharacterWeight_norm_le
#print axioms finite_lattice_sum_eq_tsum_of_amplitude_vanishing
#print axioms youngCubicAmplitude_zero_outside_nat_range
#print axioms youngCubic_lattice_range_sum_eq_tsum
#print axioms raw_actual_lattice_range_sum_eq_tsum

end EllipticFirstMoment
