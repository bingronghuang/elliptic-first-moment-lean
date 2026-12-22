import EllipticFirstMoment.RawNonprincipalReindex
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false

/-!
# Complete finite support for the actual signed nonprincipal lattice sum

The original integer set is the interval from -ceil(4H) to ceil(4H),
restricted to one sign. A nonzero actual Young amplitude forces
n <= 4H/D and hence |epsilon D n| <= 4H. Its natural index therefore
belongs to the exact image of this specified integer set.

This proves the zero terms needed to pass from the actual finite lattice
sum to its natural-number tsum. The original r set, its Q-coprimality
filter, the lifted character and the common signed Jacobi coefficient
are all retained. No arbitrary finite support, inversion formula,
integral estimate or support-completeness premise is supplied as input.

New source awaiting root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical SchwartzMap

/-- An explicit complete integer support for one signed h branch. -/
noncomputable def rawSignedCompleteSupport (H : ℝ) (ε : ℤ) : Finset ℤ :=
  (Finset.Icc (-(⌈4 * H⌉₊ : ℤ)) (⌈4 * H⌉₊ : ℤ)).filter
    (fun h => h = ε * |h|)

theorem rawSignedCompleteSupport_sign (H : ℝ) (ε : ℤ) {h : ℤ}
    (hh : h ∈ rawSignedCompleteSupport H ε) : h = ε * |h| :=
  (Finset.mem_filter.mp hh).2

/-- The ceiling is only used to enclose the proved real support bound. -/
theorem rawSignedCompleteSupport_mem_of_abs_le (H : ℝ) (ε h : ℤ)
    (hsign : h = ε * |h|) (hbound : |(h : ℝ)| ≤ 4 * H) :
    h ∈ rawSignedCompleteSupport H ε := by
  have hreal : |(h : ℝ)| ≤ (⌈4 * H⌉₊ : ℝ) :=
    hbound.trans (Nat.le_ceil (4 * H))
  have hint : |h| ≤ (⌈4 * H⌉₊ : ℤ) := by
    exact_mod_cast hreal
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hint), hsign⟩

/-- A nonzero actual amplitude bounds the original signed integer h.
The phase denominator may be arbitrary: only the actual amplitude's
proved support is used here. -/
theorem raw_actual_young_amplitude_signed_frequency_bound
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {D : ℕ} (hD : 0 < D) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (β : ℚ) (n r : ℕ)
    (hne : youngCubicAmplitude (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
      (H / (D : ℝ)) P β ((n : ℝ), (r : ℝ)) ≠ 0) :
    |((ε * (D : ℤ) * (n : ℤ) : ℤ) : ℝ)| ≤ 4 * H := by
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsupport : SupportedInPositiveBox 4 (RawDyadic.amplitude w X Y κ (ε : ℝ) εK) := by
    simpa only [SupportedInPositiveBox, one_div] using
      RawDyadic.amplitude_support_subset_positiveBoxFour w X Y κ (ε : ℝ) εK
  have hbox := youngCubicAmplitude_support (div_pos hH hDR) hP hsupport β hne
  have hn : (n : ℝ) ≤ (H / (D : ℝ)) * 4 := hbox.1.2
  rw [raw_signed_nat_frequency_abs D n hε]
  calc
    (D : ℝ) * (n : ℝ) ≤ (D : ℝ) * ((H / (D : ℝ)) * 4) :=
      mul_le_mul_of_nonneg_left hn hDR.le
    _ = 4 * H := by
      field_simp [hDR.ne']
      <;> ring

/-- The omitted natural indices have zero actual amplitude; this is
derived from the specified integer support, rather than assumed. -/
theorem raw_actual_young_amplitude_zero_outside_complete_support
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {D : ℕ} (hD : 0 < D) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (β : ℚ) (n r : ℕ)
    (hn : n ∉ rawSignedNatSupport (rawSignedCompleteSupport H ε) D ε) :
    youngCubicAmplitude (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
      (H / (D : ℝ)) P β ((n : ℝ), (r : ℝ)) = 0 := by
  by_contra hne
  apply hn
  apply (rawSignedNatSupport_mem_iff (rawSignedCompleteSupport H ε) D hD hε n).mpr
  exact rawSignedCompleteSupport_mem_of_abs_le H ε _
    (raw_signed_nat_frequency_sign D n hε)
    (raw_actual_young_amplitude_signed_frequency_bound w X Y κ εK hH hP hD hε β n r hne)

/-- The actual amplitude gives an unconditional finite-support identity
for any coefficient sequence on the retained finite r set. -/
theorem raw_actual_complete_support_lattice_sum_eq_tsum
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {D : ℕ} (hD : 0 < D) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (β : ℚ) (R : Finset ℕ) (coeff : ℕ → ℕ → ℂ) :
    (∑ n ∈ rawSignedNatSupport (rawSignedCompleteSupport H ε) D ε,
      ∑ r ∈ R, coeff n r *
        youngCubicAmplitude (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
          (H / (D : ℝ)) P β ((n : ℝ), (r : ℝ))) =
      ∑' n : ℕ, ∑ r ∈ R, coeff n r *
        youngCubicAmplitude (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
          (H / (D : ℝ)) P β ((n : ℝ), (r : ℝ)) :=
  finite_lattice_sum_eq_tsum_of_amplitude_vanishing
    (RawDyadic.amplitude w X Y κ (ε : ℝ) εK) (H / (D : ℝ)) P β
    (rawSignedNatSupport (rawSignedCompleteSupport H ε) D ε) R coeff
    (fun n hn r _ => raw_actual_young_amplitude_zero_outside_complete_support
      w X Y κ εK hH hP hD hε β n r hn)

/-- The genuine signed lattice sum becomes a tsum in n with its original
r filter, lifted character, common coefficient and phase unchanged. -/
theorem rawSignedCharacterLatticeSum_complete_eq_tsum
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) (Q D : ℕ) (hD : 0 < D)
    (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (R : Finset ℕ) (b : ℕ → ℂ) :
    rawSignedCharacterLatticeSum w X Y κ εK H P χ ξ ψ Q D k ε
        (rawSignedCompleteSupport H ε) R b =
      ∑' n : ℕ, ∑ r ∈ R.filter (fun r => r.Coprime Q),
        (((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right q m) ξ) (n : ZMod (q.lcm m))) *
          (RawMellin.commonCoefficient b k ψ r * χ (r : ZMod q)) *
          youngCubicAmplitude (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
            (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
            ((n : ℝ), (r : ℝ)) := by
  unfold rawSignedCharacterLatticeSum
  exact raw_actual_complete_support_lattice_sum_eq_tsum w X Y κ εK hH hP hD hε
    (rawSignedPhaseDenominator Q D ε) (R.filter (fun r => r.Coprime Q))
    (fun n r =>
      (((changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right q m) ξ) (n : ZMod (q.lcm m))) *
        (RawMellin.commonCoefficient b k ψ r * χ (r : ZMod q)))

#print axioms rawSignedCompleteSupport
#print axioms rawSignedCompleteSupport_sign
#print axioms rawSignedCompleteSupport_mem_of_abs_le
#print axioms raw_actual_young_amplitude_signed_frequency_bound
#print axioms raw_actual_young_amplitude_zero_outside_complete_support
#print axioms raw_actual_complete_support_lattice_sum_eq_tsum
#print axioms rawSignedCharacterLatticeSum_complete_eq_tsum

end EllipticFirstMoment
