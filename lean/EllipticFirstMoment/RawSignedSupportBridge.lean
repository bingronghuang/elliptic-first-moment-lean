import EllipticFirstMoment.RawNonprincipalCompleteSupport

set_option autoImplicit false

/-!
# Exact profile support for the actual signed blocks

The complete signed interval used by Mellin inversion includes zero and
the ceiling shell beyond 4H. The actual positive profile kills these terms.
The principal block can therefore use its required nonzero bounded support,
while the nonprincipal block keeps precisely its original complete support.

The original block first discards the zero outer k-profile terms, then uses
the proved principal/nonprincipal split. All changes are equalities of
actual sums; no monotonicity of the norm of a complex sum is used.
This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open Set
open scoped BigOperators Classical SchwartzMap

/-- The actual nonzero profile inside the complete signed interval. -/
noncomputable def rawSignedProfileSupport (H : ℝ) (ε : ℤ) : Finset ℤ :=
  (rawSignedCompleteSupport H ε).filter
    (fun h => RawDyadic.positiveProfile (|(h : ℝ)| / H) ≠ 0)

theorem rawSignedCompleteSupport_real_sign (H : ℝ) (ε : ℤ) {h : ℤ}
    (hh : h ∈ rawSignedCompleteSupport H ε) :
    (h : ℝ) = (ε : ℝ) * |(h : ℝ)| := by
  have hs := congrArg (fun z : ℤ => (z : ℝ)) (rawSignedCompleteSupport_sign H ε hh)
  simpa only [Int.cast_mul, Int.cast_abs] using hs

/-- These are exactly the nonzero, band and sign conditions required by
the principal block estimate. No integer ceiling is used for the bound. -/
theorem rawSignedProfileSupport_spec {H : ℝ} (hH : 0 < H) (ε : ℤ) {h : ℤ}
    (hh : h ∈ rawSignedProfileSupport H ε) :
    h ≠ 0 ∧ |(h : ℝ)| / H ∈ Icc (1 : ℝ) 4 ∧
      |(h : ℝ)| ≤ 4 * H ∧ (h : ℝ) = (ε : ℝ) * |(h : ℝ)| := by
  obtain ⟨hc, hp⟩ := Finset.mem_filter.mp hh
  have hband := RawDyadic.positiveProfile_support hp
  refine ⟨?_, ⟨hband.1.le, hband.2.le⟩,
    (div_le_iff₀ hH).mp hband.2.le, rawSignedCompleteSupport_real_sign H ε hc⟩
  intro hz
  subst h
  norm_num at hband

/-- The vanishing factor occurs in the actual amplitude definition. -/
theorem raw_signed_amplitude_zero_of_profile_zero
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ) (h : ℤ) (r : ℕ)
    (hp : RawDyadic.positiveProfile (|(h : ℝ)| / H) = 0) :
    RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) = 0 := by
  simp only [RawDyadic.amplitude, hp, Complex.ofReal_zero, mul_zero, zero_mul]

/-- Every character term of the actual principal projection has that same
zero amplitude; the gcd and r-coprimality masks are unchanged. -/
theorem rawPrincipalPointwiseTerm_zero_of_profile_zero
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (h k : ℤ) (r : ℕ) (b : ℕ → ℂ)
    (hp : RawDyadic.positiveProfile (|(h : ℝ)| / H) = 0) :
    rawPrincipalPointwiseTerm w X Y κ εH εK H P G h k r b = 0 := by
  have ha := raw_signed_amplitude_zero_of_profile_zero w X Y κ εH εK H P h r hp
  by_cases hk : k = 0
  · simp only [rawPrincipalPointwiseTerm, dif_pos hk]
  · simp [rawPrincipalPointwiseTerm, hk, rawPrincipalProjectedBranchTerm, ha]

/-- The expanded principal block equals the block on the actual profile
support. This removes zero and the ceiling shell by exact zero terms. -/
theorem rawPrincipalDyadicBlock_completeSupport_eq_profileSupport
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εH εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (ε : ℤ)
    (T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalDyadicBlock w X Y εH εK H P K G
        (rawSignedCompleteSupport H ε) T R b =
      rawPrincipalDyadicBlock w X Y εH εK H P K G
        (rawSignedProfileSupport H ε) T R b := by
  rw [← rawPrincipalPointwiseBlock_eq_expanded, ← rawPrincipalPointwiseBlock_eq_expanded]
  unfold rawPrincipalPointwiseBlock
  apply Finset.sum_congr rfl
  intro k _hk
  congr 1
  rw [rawSignedProfileSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h _hh
  by_cases hp : RawDyadic.positiveProfile (|(h : ℝ)| / H) = 0
  · rw [if_neg (not_not_intro hp)]
    exact Finset.sum_eq_zero (fun r _hr =>
      rawPrincipalPointwiseTerm_zero_of_profile_zero w X Y (|(k : ℝ)| / K)
        εH εK H P G h k r b hp)
  · rw [if_pos hp]

/-- The outside k profile is present even before character expansion. -/
theorem rawPeriodicOriginalDyadicTerm_zero_of_second_profile_zero
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B H K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (h k : ℤ) (r : ℕ) (b : ℕ → ℂ)
    (hp : RawDyadic.positiveProfile (|(k : ℝ)| / K) = 0) :
    rawPeriodicOriginalDyadicTerm w A B H K G h k r b = 0 := by
  unfold rawPeriodicOriginalDyadicTerm
  split_ifs with hr
  · rfl
  · simp only [hp, Complex.ofReal_zero, zero_mul]

/-- Exact removal of zero outer-profile terms from the original block. -/
theorem rawPeriodicOriginalDyadicBlock_completeSecond_eq_profileSupport
    (w : 𝓢(ℝ × ℝ, ℂ)) (A B H K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (S : Finset ℤ) (ε : ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPeriodicOriginalDyadicBlock w A B H K G S (rawSignedCompleteSupport K ε) R b =
      rawPeriodicOriginalDyadicBlock w A B H K G S (rawSignedProfileSupport K ε) R b := by
  unfold rawPeriodicOriginalDyadicBlock rawSignedProfileSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _hk
  by_cases hp : RawDyadic.positiveProfile (|(k : ℝ)| / K) = 0
  · rw [if_neg (not_not_intro hp)]
    apply Finset.sum_eq_zero
    intro h _hh
    exact Finset.sum_eq_zero (fun r _hr =>
      rawPeriodicOriginalDyadicTerm_zero_of_second_profile_zero w A B H K G h k r b hp)
  · rw [if_pos hp]

/-- One original complete signed block is the sum of the principal block
on its required support and the nonprincipal block on the exact complete
h support required by Mellin inversion. There is no analytic input. -/
theorem rawPeriodicOriginalDyadicBlock_complete_eq_supported_split
    (w : 𝓢(ℝ × ℝ, ℂ)) (b : ℕ → ℂ) (A B H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (hH : 0 < H) (hP : 0 < P) (hK : 0 < K) (εH εK : ℤ)
    (R : Finset ℕ)
    (hR : ∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ c.Coprime r) :
    rawPeriodicOriginalDyadicBlock w A B H K G
        (rawSignedCompleteSupport H εH) (rawSignedCompleteSupport K εK) R b =
      rawPrincipalDyadicBlock w (A * H / ((c : ℝ) * P))
        (B * K / ((c : ℝ) * P)) (εH : ℝ) (εK : ℝ) H P K G
        (rawSignedProfileSupport H εH) (rawSignedProfileSupport K εK) R b +
      rawNonprincipalPointwiseBlock w (A * H / ((c : ℝ) * P))
        (B * K / ((c : ℝ) * P)) (εH : ℝ) (εK : ℝ) H P K G
        (rawSignedCompleteSupport H εH) (rawSignedProfileSupport K εK) R b := by
  rw [rawPeriodicOriginalDyadicBlock_completeSecond_eq_profileSupport]
  have hsplit := rawPeriodicOriginalDyadicBlock_eq_principal_add_nonprincipal
    w b A B (εH : ℝ) (εK : ℝ) H P K G hG hH hP hK
    (rawSignedCompleteSupport H εH) (rawSignedProfileSupport K εK) R
    (fun h hh => rawSignedCompleteSupport_real_sign H εH hh)
    (fun k hk => ⟨(rawSignedProfileSupport_spec hK εK hk).1,
      (rawSignedProfileSupport_spec hK εK hk).2.2.2⟩) hR
  rw [hsplit, rawPrincipalDyadicBlock_completeSupport_eq_profileSupport]

#print axioms rawSignedProfileSupport
#print axioms rawSignedCompleteSupport_real_sign
#print axioms rawSignedProfileSupport_spec
#print axioms raw_signed_amplitude_zero_of_profile_zero
#print axioms rawPrincipalPointwiseTerm_zero_of_profile_zero
#print axioms rawPrincipalDyadicBlock_completeSupport_eq_profileSupport
#print axioms rawPeriodicOriginalDyadicTerm_zero_of_second_profile_zero
#print axioms rawPeriodicOriginalDyadicBlock_completeSecond_eq_profileSupport
#print axioms rawPeriodicOriginalDyadicBlock_complete_eq_supported_split

end EllipticFirstMoment
