import EllipticFirstMoment.RawSignedSupportBridge
import EllipticFirstMoment.RawProvedNonprincipalBound

set_option autoImplicit false

/-!
# A bound for the actual complete signed original block

The proved support split connects the original Fourier block to the actual
principal and nonprincipal estimates. Only the classical Dirichlet mean
square remains an upstream parameter. The complete original h and k supports,
the common r coefficients, and every Gauss and Fourier normalization remain.

The two finite Schwartz seminorm families and two positive constants are
retained separately. They are chosen before all scales, varying periods
c and c₁, signs, finite sets and coefficients; they may depend on fixed c₀.
They can be combined later when summing the dyadic scales. No epsilon
absorption or dyadic summation is asserted here.
This development source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open Set
open scoped BigOperators Classical SchwartzMap

/-- The actual complete signed block has the sum of the principal and
nonprincipal bounds. The eta, delta, sixteen and inverse-Mellin factors
are displayed without a change of exponents or normalization. -/
theorem rawPeriodicOriginalDyadicBlock_complete_bound
    (hMS : DirichletMeanSquareInput)
    (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower J : ℕ) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) :
    ∃ S_pr S_np : Finset (ℕ × ℕ), ∃ C_pr C_np : ℝ,
      0 < C_pr ∧ 0 < C_np ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B H P K : ℝ,
        0 < A → 0 < B → 0 < H → 1 ≤ P → 0 < K →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ →
      ∀ εH εK : ℤ, (εH = 1 ∨ εH = -1) → (εK = 1 ∨ εK = -1) →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
        (∀ r ∈ R, r.Coprime c) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ‖rawPeriodicOriginalDyadicBlock w A B H K G
          (rawSignedCompleteSupport H εH) (rawSignedCompleteSupport K εK) R b‖ ≤
        (C_pr * C_b * (S_pr.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
          (1 + A * H / ((c : ℝ) * P) + B * K / ((c : ℝ) * P)) ^ J) *
          (c : ℝ) ^ (-(1 / 2 : ℝ)) * H * P ^ (-(1 / 2 : ℝ) + η) *
            ((c : ℝ) * K) ^ η +
        ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
          (C_np * C_b * (S_np.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + A * H / ((c : ℝ) * P) + B * K / ((c : ℝ) * P)) ^ J) *
          (Real.sqrt H / P) *
          (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * δ) * P ^ δ *
          K * (c : ℝ) ^ (2 * η) * (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
          Real.sqrt (16 * (c : ℝ) * K ^ 2 + P) := by
  obtain ⟨S_pr, C_pr, hC_pr, hprincipal⟩ :=
    rawPrincipalDyadicBlock_bound divisorPower J hη c₀ hc₀
  obtain ⟨S_np, C_np, hC_np, hnonprincipal⟩ :=
    rawNonprincipalPointwiseBlock_complete_bound_proved
      hMS c₀ hc₀ divisorPower J hη hδ hδ₁
  refine ⟨S_pr, S_np, C_pr, C_np, hC_pr, hC_np, ?_⟩
  intro w A B H P K hA hB hH hP hK c c₁ _ hc hc₁ hcop hsf
    εH εK hεH hεK G hG R hR hRc C_b hC_b b hb
  let X := A * H / ((c : ℝ) * P)
  let Y := B * K / ((c : ℝ) * P)
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hεHR : (εH : ℝ) = 1 ∨ (εH : ℝ) = -1 := by
    rcases hεH with rfl | rfl <;> norm_num
  have hεKR : (εK : ℝ) = 1 ∨ (εK : ℝ) = -1 := by
    rcases hεK with rfl | rfl <;> norm_num
  have hpr := hprincipal X Y (εH : ℝ) (εK : ℝ) H P K
    hX hY hεHR hεKR hH hPpos hK w c c₁ hc hsf G hG
    (rawSignedProfileSupport H εH) (rawSignedProfileSupport K εK) R
    (fun h hh => ⟨(rawSignedProfileSupport_spec hH εH hh).1,
      (rawSignedProfileSupport_spec hH εH hh).2.2.1,
      (rawSignedProfileSupport_spec hH εH hh).2.2.2⟩)
    (fun k hk => ⟨(rawSignedProfileSupport_spec hK εK hk).1,
      (rawSignedProfileSupport_spec hK εK hk).2.1,
      (rawSignedProfileSupport_spec hK εK hk).2.2.2⟩)
    hR C_b hC_b b hb
  have hnp := hnonprincipal X Y (εK : ℝ) hX hY hεKR w H P K hH hP hK
    c c₁ hc hc₁ hcop hsf εH hεH (rawSignedProfileSupport K εK) R hR C_b hC_b b hb G hG
  rw [rawPeriodicOriginalDyadicBlock_complete_eq_supported_split
    w b A B H P K G hG hH hPpos hK εH εK R
    (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1, (hRc r hr).symm⟩)]
  exact (norm_add_le _ _).trans (add_le_add hpr hnp)

#print axioms rawPeriodicOriginalDyadicBlock_complete_bound

end EllipticFirstMoment
