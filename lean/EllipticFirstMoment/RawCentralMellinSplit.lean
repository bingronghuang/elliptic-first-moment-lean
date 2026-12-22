import EllipticFirstMoment.RawLargeGCentralBlock

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Exact recovery of the complete original central contour

The all-character central component is the sum of the nonprincipal
central contour and the principal central contour. Thus the original
finite h sum equals this all-character central component plus the
actual principal residue. No mean bound is used in these identities.
The compact Mellin input is supplied by its internal proof.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical SchwartzMap

theorem rawNonprincipalSignedBranch_eq_central_components
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ) {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k : ℤ) [NeZero k.natAbs]
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (g : (c * k.natAbs ^ 2).divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors) (R : Finset ℕ) (b : ℕ → ℂ) :
    let q := c * k.natAbs ^ 2 / g.val
    let p := c / c.gcd (cubeDivisorRoot g.val)
    letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
    letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
    letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
    rawNonprincipalSignedBranch w X Y κ εK H P G k ε g e (rawSignedCompleteSupport H ε) R b =
      ∑ ξ : DirichletCharacter ℂ (p / e.val), ∑ ψ : DirichletCharacter ℂ c,
        ∑ χ ∈ rawNonprincipalMellinCharacters q (p / e.val) ξ,
          rawPrincipalSignedCharacterComponent false w X Y κ εK H P G χ ξ ψ
            (c * k.natAbs ^ 2) g.val e.val k ε R b := by
  dsimp only
  let q := c * k.natAbs ^ 2 / g.val
  let p := c / c.gcd (cubeDivisorRoot g.val)
  let m := p / e.val
  letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
  letI : NeZero (q.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne m)⟩
  unfold rawNonprincipalSignedBranch
  apply Finset.sum_congr rfl
  intro ξ _
  apply Finset.sum_congr rfl
  intro ψ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [rawSignedCharacterLatticeSum_complete_eq_mellin youngCubicMellinKernelInput_proved
    w X Y κ εK hH hP χ ξ hχ ψ (c * k.natAbs ^ 2) (cubeDivisorRoot g.val * e.val)
    (Nat.mul_pos (NeZero.pos c) (pow_pos (NeZero.pos k.natAbs) 2))
    (Nat.mul_pos (cubeDivisorRoot_pos g.val) (Nat.pos_of_mem_divisors e.property)) k hε R b]
  simp only [rawPrincipalSignedCharacterComponent, Bool.coe_false, if_false,
    Complex.real_smul, RawMellin.originalCharacterCoeff_signed_factorization,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_mul_inv, inv_pow]
  ring

/-- The principal central component has not been discarded. -/
theorem rawAllCentralSignedBranch_eq_nonprincipal_add_principal
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ) {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k : ℤ) [NeZero k.natAbs]
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (g : (c * k.natAbs ^ 2).divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawAllCentralSignedBranch w X Y κ εK H P G k ε g e R b =
      rawNonprincipalSignedBranch w X Y κ εK H P G k ε g e (rawSignedCompleteSupport H ε) R b +
        rawPrincipalContourBranch false w X Y κ εK H P G k ε g e R b := by
  rw [rawNonprincipalSignedBranch_eq_central_components w X Y κ εK hH hP G k hε g e R b]
  unfold rawAllCentralSignedBranch rawPrincipalContourBranch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ψ _
  simp only [rawNonprincipalMellinCharacters, principalMellinCharacters, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  split_ifs <;> simp_all

noncomputable def rawAllCentralSignedFrequency
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k ε : ℤ)
    (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ g : (c * k.natAbs ^ 2).divisors,
    ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
      rawAllCentralSignedBranch w X Y κ εK H P G k ε g e R b

theorem rawAllCentralSignedFrequency_eq_nonprincipal_add_principal
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εK : ℝ) {H P : ℝ} (hH : 0 < H) (hP : 0 < P)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k : ℤ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawAllCentralSignedFrequency w X Y κ εK H P G k ε R b =
      rawNonprincipalSignedFrequency w X Y κ εK H P G k ε (rawSignedCompleteSupport H ε) R b +
        rawPrincipalContourFrequency false w X Y κ εK H P G k ε R b := by
  by_cases hk : k = 0
  · subst k
    simp [rawAllCentralSignedFrequency, rawNonprincipalSignedFrequency, rawPrincipalContourFrequency]
    apply Finset.sum_eq_zero
    intro g _
    exact ((Nat.mem_divisors.mp g.property).2 rfl).elim
  · letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    rw [rawNonprincipalSignedFrequency, dif_neg hk, rawPrincipalContourFrequency, if_neg hk]
    unfold rawAllCentralSignedFrequency
    simp_rw [rawAllCentralSignedBranch_eq_nonprincipal_add_principal w X Y κ εK hH hP G k hε]
    simp only [Finset.sum_add_distrib]

noncomputable def rawAllCentralPointwiseBlock
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (ε : ℤ)
    (T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ k ∈ T, (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
    rawAllCentralSignedFrequency w X Y (|(k : ℝ)| / K) εK H P G k ε R b

theorem rawAllCentralPointwiseBlock_eq_nonprincipal_add_principal
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK : ℝ) {H P : ℝ} (hH : 0 < H) (hP : 0 < P) (K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawAllCentralPointwiseBlock w X Y εK H P K G ε T R b =
      rawNonprincipalPointwiseBlock w X Y (ε : ℝ) εK H P K G
        (rawSignedCompleteSupport H ε) T R b +
      rawPrincipalContourDyadicBlock false w X Y εK H P K G ε T R b := by
  rw [rawNonprincipalPointwiseBlock_eq_signed w X Y εK H P K G hε
    (rawSignedCompleteSupport H ε) T R (fun _ hh => rawSignedCompleteSupport_sign H ε hh) b]
  unfold rawAllCentralPointwiseBlock rawPrincipalContourDyadicBlock
  simp_rw [rawAllCentralSignedFrequency_eq_nonprincipal_add_principal w X Y _ εK hH hP G _ hε]
  simp only [mul_add, Finset.sum_add_distrib]

/-- The original principal and nonprincipal h sums are exactly the
full central contour plus the literal residue, at the same support. -/
theorem raw_original_split_eq_allcentral_add_residue
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK : ℝ) {H P : ℝ} (hH : 0 < H) (hP : 0 < P) (K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalPointwiseBlock w X Y (ε : ℝ) εK H P K G (rawSignedCompleteSupport H ε) T R b +
      rawNonprincipalPointwiseBlock w X Y (ε : ℝ) εK H P K G (rawSignedCompleteSupport H ε) T R b =
      rawAllCentralPointwiseBlock w X Y εK H P K G ε T R b +
        rawPrincipalContourDyadicBlock true w X Y εK H P K G ε T R b := by
  rw [rawPrincipalPointwiseBlock_complete_eq_mellin_add_residue w X Y εK hH hP K G hε T R b,
    rawAllCentralPointwiseBlock_eq_nonprincipal_add_principal w X Y εK hH hP K G hε T R b]
  ring

#print axioms rawNonprincipalSignedBranch_eq_central_components
#print axioms rawAllCentralSignedBranch_eq_nonprincipal_add_principal
#print axioms rawAllCentralSignedFrequency
#print axioms rawAllCentralSignedFrequency_eq_nonprincipal_add_principal
#print axioms rawAllCentralPointwiseBlock
#print axioms rawAllCentralPointwiseBlock_eq_nonprincipal_add_principal
#print axioms raw_original_split_eq_allcentral_add_residue

end EllipticFirstMoment
