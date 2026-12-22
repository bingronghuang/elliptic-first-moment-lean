import EllipticFirstMoment.RawNonprincipalMellinIdentity
import EllipticFirstMoment.RawPrincipalResidueIntegral

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The original principal block equals its shifted part plus its residue

The complete signed lattice support is the existing original support.
Its principal character is obtained from the original character fiber.
The proved contour shift gives the actual central double integral and
the actual residue, retaining P^(-3/2)/(2*pi)^2 and P^(-3/2)/(2*pi).

The finite original g,e,xi,psi,chi sums and the original k profile are
preserved. The Boolean component selector is false for the shifted
double integral and true for the residue integral. It only shares the
original finite indexing between these two explicitly defined values.

The residue component is identified term by term with the previously
bounded rawPrincipalResidueBranchTerm and its fixed-label integral.
Reindexing the full residue block by fixed Fourier labels, summing these
labels and the H scales, and estimating the shifted part remain separate.
Source awaiting root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open MeasureTheory DirichletCharacter
open scoped BigOperators Classical SchwartzMap ContDiff

/-- The actual residue row before multiplication by the original
constant character coefficient. -/
noncomputable def rawSignedPrincipalResidueRow
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ c)
    (Q D : ℕ) (k ε : ℤ) (R : Finset ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  (principalDirichletResidue (q.lcm m) : ℂ) *
    (dirichletPolynomial χ (RawMellin.commonCoefficient b k ψ)
      (R.filter (fun r => r.Coprime Q)) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      RawDyadic.actualMellinKernel w X Y κ (ε : ℝ) εK
        (H / (D : ℝ)) P (rawSignedPhaseDenominator Q D ε)
        1 ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))

/-- The original complete lattice sum, with the actual principal
condition, has the proved shifted formula. No contour premise is used. -/
theorem rawSignedCharacterLatticeSum_complete_eq_principal_mellin
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (hχ : χ ∈ principalMellinCharacters q m ξ)
    (ψ : DirichletCharacter ℂ c) (Q D : ℕ) (hQ : 0 < Q) (hD : 0 < D)
    (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (R : Finset ℕ) (b : ℕ → ℂ) :
    letI : NeZero (q.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne m)⟩
    rawSignedCharacterLatticeSum w X Y κ εK H P χ ξ ψ Q D k ε
        (rawSignedCompleteSupport H ε) R b =
      (((1 / (2 * Real.pi)) ^ 2 : ℝ) •
        (∫ t₂ : ℝ, ∫ t₁ : ℝ,
          rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q D k ε R b t₂ t₁)) +
      ((1 / (2 * Real.pi) : ℝ) •
        (∫ t : ℝ, rawSignedPrincipalResidueRow (m := m)
          w X Y κ εK H P χ ψ Q D k ε R b t)) := by
  letI : NeZero (q.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne m)⟩
  have hν : (changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q m) ξ = 1 := (Finset.mem_filter.mp hχ).2
  rw [rawSignedCharacterLatticeSum_complete_eq_tsum w X Y κ εK hH hP
    χ ξ ψ Q D hD k hε R b]
  simpa only [rawSignedCharacterMellinRow, rawSignedPrincipalResidueRow,
    RawDyadic.actualMellinKernel, hν, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using
    (youngCubicDirichlet_principal_hasSum_shifted_iterated
      (by norm_num : (1 : ℝ) < 4) (RawDyadic.amplitude w X Y κ (ε : ℝ) εK)
      (RawDyadic.amplitude_contDiff w X Y κ (ε : ℝ) εK)
      (RawDyadic.amplitude_supportedInPositiveBox_four w X Y κ (ε : ℝ) εK)
      (div_pos hH (Nat.cast_pos.mpr hD)) hP (rawSignedPhaseDenominator Q D ε)
      (rawSignedPhaseDenominator_ne_zero hQ hD hε) (ℓ := q.lcm m) χ
      (RawMellin.commonCoefficient b k ψ) (R.filter (fun r => r.Coprime Q))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (1 / 2)).tsum_eq

/-- Both components keep the literal original coefficient and its sign
value. False selects the central double integral; true selects the
principal residue integral with the single factor 1/(2*pi). -/
noncomputable def rawPrincipalSignedCharacterComponent (residue : Bool)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c q m : ℕ} [NeZero c] [NeZero q] [NeZero m]
    (G : ZMod c → ZMod c → ℂ)
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) (Q d e : ℕ) (k ε : ℤ)
    (R : Finset ℕ) (b : ℕ → ℂ) : ℂ := by
  letI : NeZero (q.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne m)⟩
  let A₀ := rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
      (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ *
    ((star (χ (ε : ZMod q))) ^ 3 * ξ (ε : ZMod m))
  exact if residue then
    ((P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) : ℝ) : ℂ) * A₀ *
      (∫ t : ℝ, rawSignedPrincipalResidueRow (m := m)
        w X Y κ εK H P χ ψ Q (cubeDivisorRoot d * e) k ε R b t)
  else
    ((P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) ^ 2 : ℝ) : ℂ) * A₀ *
      (∫ t₂ : ℝ, ∫ t₁ : ℝ,
        rawSignedCharacterMellinRow w X Y κ εK H P χ ξ ψ Q
          (cubeDivisorRoot d * e) k ε R b t₂ t₁)

/-- This is the original gcd-masked character sum, with both masks
discharged by its actual original coefficient before Mellin inversion. -/
theorem rawOriginalCharacterCoeff_mul_characterSum_eq_principal_components
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c d e : ℕ} [NeZero c] (k : ℤ) (hk : k ≠ 0)
    [NeZero (c * k.natAbs ^ 2 / d)]
    [NeZero ((c / c.gcd (cubeDivisorRoot d)) / e)]
    (hd : 0 < d) (hdQ : d ∣ c * k.natAbs ^ 2) (he : 0 < e)
    (hep : e ∣ c / c.gcd (cubeDivisorRoot d))
    (G : ZMod c → ZMod c → ℂ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (χ : DirichletCharacter ℂ (c * k.natAbs ^ 2 / d))
    (ξ : DirichletCharacter ℂ ((c / c.gcd (cubeDivisorRoot d)) / e))
    (hχ : χ ∈ principalMellinCharacters (c * k.natAbs ^ 2 / d)
      ((c / c.gcd (cubeDivisorRoot d)) / e) ξ)
    (ψ : DirichletCharacter ℂ c) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawOriginalCharacterCoeff G (cubeDivisorRoot d) e
        (cubeDivisorRoot d ^ 3 / d) k χ ξ ψ *
      rawPrincipalCharacterSum w X Y κ (ε : ℝ) εK H P χ ξ ψ
        (c * k.natAbs ^ 2) d e k (rawSignedCompleteSupport H ε) R b =
      rawPrincipalSignedCharacterComponent false w X Y κ εK H P G χ ξ ψ
        (c * k.natAbs ^ 2) d e k ε R b +
      rawPrincipalSignedCharacterComponent true w X Y κ εK H P G χ ξ ψ
        (c * k.natAbs ^ 2) d e k ε R b := by
  have hQ : 0 < c * k.natAbs ^ 2 :=
    Nat.mul_pos (NeZero.pos c) (pow_pos (Int.natAbs_pos.mpr hk) 2)
  have hD : 0 < cubeDivisorRoot d * e := Nat.mul_pos (cubeDivisorRoot_pos d) he
  have halg := rawOriginalCharacterCoeff_mul_characterSum_eq_signed
    w X Y κ εK H P k hk hd hdQ he hep G hε χ ξ ψ
    (rawSignedCompleteSupport H ε) R (fun h hh => rawSignedCompleteSupport_sign H ε hh) b
  dsimp only at halg
  rw [halg, rawSignedCharacterLatticeSum_complete_eq_principal_mellin
    w X Y κ εK hH hP χ ξ hχ ψ (c * k.natAbs ^ 2) (cubeDivisorRoot d * e)
    hQ hD k hε R b]
  simp only [rawPrincipalSignedCharacterComponent, Bool.coe_false, Bool.coe_true, if_false, if_true,
    Complex.real_smul, RawMellin.originalCharacterCoeff_signed_factorization,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_mul_inv, inv_pow]
  ring

/-- The original principal fiber at a fixed g,e, with only the value
of each character term changed to its specified contour component. -/
noncomputable def rawPrincipalContourBranch (residue : Bool)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k ε : ℤ)
    (g : (c * k.natAbs ^ 2).divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (R : Finset ℕ) (b : ℕ → ℂ) : ℂ := by
  letI : NeZero (c * k.natAbs ^ 2) := ⟨(Nat.mem_divisors.mp g.property).2⟩
  let q := c * k.natAbs ^ 2 / g.val
  let p := c / c.gcd (cubeDivisorRoot g.val)
  let m := p / e.val
  letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
  exact ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
    ∑ χ ∈ principalMellinCharacters q m ξ,
      rawPrincipalSignedCharacterComponent residue w X Y κ εK H P G χ ξ ψ
        (c * k.natAbs ^ 2) g.val e.val k ε R b

/-- The actual expanded g,e branch equals its two explicit contour
components. The principal condition is extracted from its finite fiber. -/
theorem rawPrincipalExpandedBranch_complete_eq_components
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (k : ℤ) (hk : k ≠ 0) [NeZero k.natAbs]
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (g : (c * k.natAbs ^ 2).divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (R : Finset ℕ) (b : ℕ → ℂ) :
    let p := c / c.gcd (cubeDivisorRoot g.val)
    letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
    letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
    rawPrincipalExpandedBranch (m := p / e.val)
      w X Y κ (ε : ℝ) εK H P G k g e.val (rawSignedCompleteSupport H ε) R b =
      rawPrincipalContourBranch false w X Y κ εK H P G k ε g e R b +
      rawPrincipalContourBranch true w X Y κ εK H P G k ε g e R b := by
  dsimp only
  let p := c / c.gcd (cubeDivisorRoot g.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
  letI : NeZero (c * k.natAbs ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  unfold rawPrincipalExpandedBranch rawPrincipalContourBranch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ hχ
  exact rawOriginalCharacterCoeff_mul_characterSum_eq_principal_components
    w X Y κ εK hH hP k hk
    (Nat.pos_of_mem_divisors g.property) (Nat.dvd_of_mem_divisors g.property)
    (Nat.pos_of_mem_divisors e.property) (Nat.dvd_of_mem_divisors e.property)
    G hε χ ξ hχ ψ R b

/-- Original g,e sums at one signed frequency, including its zero
convention. Both contour components use exactly the same indexing. -/
noncomputable def rawPrincipalContourFrequency (residue : Bool)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k ε : ℤ)
    (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  if k = 0 then 0 else
    ∑ g : (c * k.natAbs ^ 2).divisors,
      ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
        rawPrincipalContourBranch residue w X Y κ εK H P G k ε g e R b

theorem rawPrincipalExpandedFrequency_complete_eq_components
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k : ℤ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalExpandedFrequency w X Y κ (ε : ℝ) εK H P G k
        (rawSignedCompleteSupport H ε) R b =
      rawPrincipalContourFrequency false w X Y κ εK H P G k ε R b +
      rawPrincipalContourFrequency true w X Y κ εK H P G k ε R b := by
  by_cases hk : k = 0
  · simp only [rawPrincipalExpandedFrequency, rawPrincipalContourFrequency,
      dif_pos hk, if_pos hk, zero_add]
  · letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    simp only [rawPrincipalExpandedFrequency, rawPrincipalContourFrequency,
      dif_neg hk, if_neg hk]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    unfold rawPrincipalExpandedGcd
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    exact rawPrincipalExpandedBranch_complete_eq_components w X Y κ εK hH hP G k hk hε g e R b

/-- The full original finite k sum of an explicit contour component,
with its literal outside profile. No fixed-label reindexing is built in. -/
noncomputable def rawPrincipalContourDyadicBlock (residue : Bool)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (ε : ℤ)
    (T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ k ∈ T, (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
    rawPrincipalContourFrequency residue w X Y (|(k : ℝ)| / K) εK H P G k ε R b

/-- Exact contour decomposition of the original complete principal
dyadic block, before any triangle inequality or pole estimate. -/
theorem rawPrincipalDyadicBlock_complete_eq_mellin_add_residue
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P) (K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalDyadicBlock w X Y (ε : ℝ) εK H P K G
        (rawSignedCompleteSupport H ε) T R b =
      rawPrincipalContourDyadicBlock false w X Y εK H P K G ε T R b +
      rawPrincipalContourDyadicBlock true w X Y εK H P K G ε T R b := by
  unfold rawPrincipalDyadicBlock rawPrincipalContourDyadicBlock
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [rawPrincipalExpandedFrequency_complete_eq_components w X Y (|(k : ℝ)| / K)
    εK hH hP G k hε R b, mul_add]

theorem rawPrincipalPointwiseBlock_complete_eq_mellin_add_residue
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK : ℝ)
    {H P : ℝ} (hH : 0 < H) (hP : 0 < P) (K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalPointwiseBlock w X Y (ε : ℝ) εK H P K G
        (rawSignedCompleteSupport H ε) T R b =
      rawPrincipalContourDyadicBlock false w X Y εK H P K G ε T R b +
      rawPrincipalContourDyadicBlock true w X Y εK H P K G ε T R b := by
  rw [rawPrincipalPointwiseBlock_eq_expanded]
  exact rawPrincipalDyadicBlock_complete_eq_mellin_add_residue w X Y εK hH hP K G hε T R b

/-- The literal residue component is exactly the earlier fixed-label
integrand after restoring the original outside k profile. -/
theorem rawPrincipalSignedCharacterComponent_residue_eq_branch_integral
    {c m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ)
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ) (y : PrincipalGaussFamilyDatum c) (e : ℕ) :
    letI : NeZero (c * (y.1 : ℕ) ^ 2 / y.2.1.val) := ⟨(divisorQuotient_pos y.2.1).ne'⟩
    (RawDyadic.positiveProfile (((y.1 : ℕ) : ℝ) / K) : ℂ) *
      rawPrincipalSignedCharacterComponent true w X Y (((y.1 : ℕ) : ℝ) / K)
        (if neg then -1 else 1) H P G y.2.2 ξ ψ
        (c * (y.1 : ℕ) ^ 2) y.2.1.val e
        (if neg then -((y.1 : ℕ) : ℤ) else ((y.1 : ℕ) : ℤ)) ε R b =
      ((P ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, rawPrincipalResidueBranchTerm G ξ ψ
          w X Y H P K neg ε t b R y e) := by
  letI : NeZero (c * (y.1 : ℕ) ^ 2 / y.2.1.val) := ⟨(divisorQuotient_pos y.2.1).ne'⟩
  let k : ℤ := if neg then -((y.1 : ℕ) : ℤ) else ((y.1 : ℕ) : ℤ)
  let A₀ : ℂ := (RawDyadic.positiveProfile (((y.1 : ℕ) : ℝ) / K) : ℂ) *
    (rawOriginalCharacterCoeff G (cubeDivisorRoot y.2.1.val) e
      (cubeDivisorRoot y.2.1.val ^ 3 / y.2.1.val) k y.2.2 ξ ψ *
        ((star (y.2.2 (ε : ZMod (c * (y.1 : ℕ) ^ 2 / y.2.1.val)))) ^ 3 *
          ξ (ε : ZMod m)))
  have heq : (fun t : ℝ => rawPrincipalResidueBranchTerm G ξ ψ
      w X Y H P K neg ε t b R y e) =
      (fun t : ℝ => A₀ * rawSignedPrincipalResidueRow (m := m)
        w X Y (((y.1 : ℕ) : ℝ) / K) (if neg then -1 else 1) H P y.2.2 ψ
        (c * (y.1 : ℕ) ^ 2) (cubeDivisorRoot y.2.1.val * e) k ε R b t) := by
    funext t
    simp only [rawPrincipalResidueBranchTerm, rawSignedPrincipalResidueRow,
      rawPrincipalResidueKernel, A₀, k]
    ring
  rw [heq, integral_const_mul]
  simp only [rawPrincipalSignedCharacterComponent, Bool.coe_true, if_true, A₀, k]
  ring

/-- Every finite fixed-Fourier sum of the residue components is the
already defined and bounded branch integral, with unchanged constants. -/
theorem rawPrincipalSignedCharacterComponent_sum_eq_branchIntegral
    {c m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ)
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y H P K : ℝ) (neg : Bool) (ε : ℤ)
    (b : ℕ → ℂ) (R : Finset ℕ) (S : Finset (PrincipalGaussBranchDatum c m)) :
    (∑ x ∈ S, by
      letI : NeZero (c * (x.val.1.1 : ℕ) ^ 2 / x.val.1.2.1.val) :=
        ⟨(divisorQuotient_pos x.val.1.2.1).ne'⟩
      exact (RawDyadic.positiveProfile (((x.val.1.1 : ℕ) : ℝ) / K) : ℂ) *
        rawPrincipalSignedCharacterComponent true w X Y (((x.val.1.1 : ℕ) : ℝ) / K)
          (if neg then -1 else 1) H P G x.val.1.2.2 ξ ψ
          (c * (x.val.1.1 : ℕ) ^ 2) x.val.1.2.1.val x.val.2
          (if neg then -((x.val.1.1 : ℕ) : ℤ) else ((x.val.1.1 : ℕ) : ℤ)) ε R b) =
      rawPrincipalResidueBranchIntegral G ξ ψ w X Y H P K neg ε b R S := by
  unfold rawPrincipalResidueBranchIntegral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact rawPrincipalSignedCharacterComponent_residue_eq_branch_integral
    G ξ ψ w X Y H P K neg ε b R x.val.1 x.val.2

#print axioms rawSignedPrincipalResidueRow
#print axioms rawSignedCharacterLatticeSum_complete_eq_principal_mellin
#print axioms rawPrincipalSignedCharacterComponent
#print axioms rawOriginalCharacterCoeff_mul_characterSum_eq_principal_components
#print axioms rawPrincipalContourBranch
#print axioms rawPrincipalExpandedBranch_complete_eq_components
#print axioms rawPrincipalContourFrequency
#print axioms rawPrincipalExpandedFrequency_complete_eq_components
#print axioms rawPrincipalContourDyadicBlock
#print axioms rawPrincipalDyadicBlock_complete_eq_mellin_add_residue
#print axioms rawPrincipalPointwiseBlock_complete_eq_mellin_add_residue
#print axioms rawPrincipalSignedCharacterComponent_residue_eq_branch_integral
#print axioms rawPrincipalSignedCharacterComponent_sum_eq_branchIntegral

end EllipticFirstMoment
