import EllipticFirstMoment.RawCentralHeightBound
import EllipticFirstMoment.RawPrincipalPoleDivisorBound

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# The original four-sign dyadic block equals central plus residue

The complete and profile supports differ only by actual zero terms.
Restoring them after the principal/nonprincipal split lets the full
central and full residue bounds act on exactly the original block.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem rawAllCentralPointwiseBlock_completeSupport_eq_profileSupport
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (ε ε' : ℤ)
    (R : Finset ℕ) (b : ℕ → ℂ) :
    rawAllCentralPointwiseBlock w X Y εK H P K G ε (rawSignedCompleteSupport K ε') R b =
      rawAllCentralPointwiseBlock w X Y εK H P K G ε (rawSignedProfileSupport K ε') R b := by
  unfold rawAllCentralPointwiseBlock rawSignedProfileSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hp : RawDyadic.positiveProfile (|(k : ℝ)| / K) = 0
  · simp only [hp, ne_eq, not_true_eq_false, if_false, Complex.ofReal_zero, zero_mul]
  · rw [if_pos hp]

theorem rawPrincipalContourDyadicBlock_completeSupport_eq_profileSupport (residue : Bool)
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (ε ε' : ℤ)
    (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalContourDyadicBlock residue w X Y εK H P K G ε (rawSignedCompleteSupport K ε') R b =
      rawPrincipalContourDyadicBlock residue w X Y εK H P K G ε (rawSignedProfileSupport K ε') R b := by
  unfold rawPrincipalContourDyadicBlock rawSignedProfileSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hp : RawDyadic.positiveProfile (|(k : ℝ)| / K) = 0
  · simp only [hp, ne_eq, not_true_eq_false, if_false, Complex.ofReal_zero, zero_mul]
  · rw [if_pos hp]

theorem rawPeriodicOriginalDyadicBlock_complete_eq_central_add_residue
    (w : 𝓢(ℝ × ℝ, ℂ)) (b : ℕ → ℂ) (A B H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (hH : 0 < H) (hP : 0 < P) (hK : 0 < K)
    (εH εK : ℤ) (hεH : εH = 1 ∨ εH = -1) (R : Finset ℕ)
    (hR : ∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ c.Coprime r) :
    rawPeriodicOriginalDyadicBlock w A B H K G
        (rawSignedCompleteSupport H εH) (rawSignedCompleteSupport K εK) R b =
      rawAllCentralPointwiseBlock w (A * H / ((c : ℝ) * P))
        (B * K / ((c : ℝ) * P)) (εK : ℝ) H P K G εH (rawSignedCompleteSupport K εK) R b +
      rawPrincipalContourDyadicBlock true w (A * H / ((c : ℝ) * P))
        (B * K / ((c : ℝ) * P)) (εK : ℝ) H P K G εH (rawSignedCompleteSupport K εK) R b := by
  rw [rawPeriodicOriginalDyadicBlock_complete_eq_supported_split w b A B H P K G hG hH hP hK εH εK R hR,
    ← rawPrincipalDyadicBlock_completeSupport_eq_profileSupport,
    ← rawPrincipalPointwiseBlock_eq_expanded,
    raw_original_split_eq_allcentral_add_residue w _ _ _ hH hP K G hεH,
    ← rawAllCentralPointwiseBlock_completeSupport_eq_profileSupport,
    ← rawPrincipalContourDyadicBlock_completeSupport_eq_profileSupport]

/-- All four signs, in the original Poisson block's original order. -/
theorem rawPeriodicFourSignedDyadicBlock_eq_central_add_residue
    (w : 𝓢(ℝ × ℝ, ℂ)) (Y P : ℝ) (p : ℕ × ℕ) (hP : 0 < P)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (R : Finset ℕ) (b : ℕ → ℂ)
    (hR : ∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ c.Coprime r) :
    rawPeriodicFourSignedDyadicBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) p G R b =
      rawAllCentralFourSignedHeightBlock w Y P G p R b +
        RawPrincipalPole.fourSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P G p R b := by
  have hsign (εH εK : ℤ) (hεH : εH = 1 ∨ εH = -1) :=
    rawPeriodicOriginalDyadicBlock_complete_eq_central_add_residue w b
      (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) (RawDyadic.length p.1) P (RawDyadic.length p.2)
      G hG (RawDyadic.length_pos p.1) hP (RawDyadic.length_pos p.2) εH εK hεH R hR
  unfold rawPeriodicFourSignedDyadicBlock rawAllCentralFourSignedHeightBlock
    RawPrincipalPole.fourSignedBlock RawPrincipalPole.signedBlock
  dsimp only
  rw [hsign 1 1 (Or.inl rfl), hsign (-1) 1 (Or.inr rfl),
    hsign 1 (-1) (Or.inl rfl), hsign (-1) (-1) (Or.inr rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, RawPrincipalFourier.frequencySign,
    Bool.coe_false, Bool.coe_true, if_false, if_true]
  push_cast
  ring

#print axioms rawAllCentralPointwiseBlock_completeSupport_eq_profileSupport
#print axioms rawPrincipalContourDyadicBlock_completeSupport_eq_profileSupport
#print axioms rawPeriodicOriginalDyadicBlock_complete_eq_central_add_residue
#print axioms rawPeriodicFourSignedDyadicBlock_eq_central_add_residue

end EllipticFirstMoment
