import EllipticFirstMoment.RawPrincipalFourierReindex

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The actual principal residue after summing all Fourier labels

The label fibers are constructed from the original signed finite block,
not supplied as arbitrary families. Their profile support and principal
condition are recovered from the original index set. The fixed-label
integral theorem then applies uniformly to every label.

The existing exact cardinal c*phi(c) is bounded by c^2 in the actual
finite sum. Thus the displayed bound is for the original whole signed
residue block. Summation over H and K scales remains subsequent work.
Source awaiting root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- The whole original signed residue block, including all its actual
Fourier labels. Only the classical Gallagher large sieve is an input. -/
theorem rawPrincipalContourDyadicBlock_residue_bound
    (hLS : GallagherOrdinaryLargeSieveInput) {η : ℝ} (hη : 0 < η) (J B : ℕ) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K : ℝ, 0 < H → 0 < P → 0 < K →
      ∀ (c : ℕ) [NeZero c], 16 ∣ c → 3 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (neg : Bool) (ε : ℤ), (ε = 1 ∨ ε = -1) →
      ∀ T : Finset ℤ,
        (∀ k ∈ T, k = RawPrincipalFourier.frequencySign neg * |k|) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ r ∈ R, ‖b r‖ ≤ A) →
      ‖rawPrincipalContourDyadicBlock true w X Y
        (RawPrincipalFourier.frequencySign neg : ℝ) H P K G ε T R b‖ ≤
        (c : ℝ) ^ 2 *
          ((C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
            (H / P) / (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J *
            ((c : ℝ) * K) ^ η * K ^ (-1 / 8 : ℝ) *
            Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A) := by
  obtain ⟨U, C, hC, hbound⟩ := rawPrincipalResidueBranchIntegral_bound hLS hη J B
  refine ⟨U, C, hC, ?_⟩
  intro X Y hX hY w H P K hH hP hK c _ hc16 hc3 G hG neg ε hε T hT R hR b A hA hb
  let N := RawPrincipalFourier.positiveSupport T K neg
  let S := RawPrincipalFourier.indices c N
  let F : PeriodicFourierLabels c → ℂ := fun l => by
    letI : NeZero l.1.1.val := ⟨(Nat.pos_of_mem_divisors l.1.1.property).ne'⟩
    exact rawPrincipalResidueBranchIntegral G l.1.2 l.2 w X Y H P K neg ε b R
      (RawPrincipalFourier.branchSet S l)
  let M : ℝ :=
    (C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
      (H / P) / (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ J *
      ((c : ℝ) * K) ^ η * K ^ (-1 / 8 : ℝ) *
      Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A
  have hM : 0 ≤ M := by
    have hw := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    dsimp only [M]
    positivity
  have hF (l : PeriodicFourierLabels c) : ‖F l‖ ≤ M := by
    letI : NeZero l.1.1.val := ⟨(Nat.pos_of_mem_divisors l.1.1.property).ne'⟩
    apply hbound X Y hX hY w H P K hH hP hK c l.1.1.val hc16 hc3
      (Nat.dvd_of_mem_divisors l.1.1.property) G hG l.1.2 l.2 neg ε hε
      (RawPrincipalFourier.branchSet S l)
    · intro x hx
      exact RawPrincipalFourier.positiveSupport_profile T K neg
        (RawPrincipalFourier.branchSet_spec N l hx).1
    · intro x hx
      exact (RawPrincipalFourier.branchSet_spec N l hx).2
    · exact hR
    · exact hA
    · exact hb
  have hcard : (Fintype.card (PeriodicFourierLabels c) : ℝ) ≤ (c : ℝ) ^ 2 := by
    exact_mod_cast (card_periodicFourierLabels_le (c := c))
  calc
    _ = ‖∑ l : PeriodicFourierLabels c, F l‖ :=
      congrArg (fun z : ℂ => ‖z‖)
        (RawPrincipalFourier.block_eq_label_branchIntegrals G w X Y H P K neg ε T hT R b)
    _ ≤ ∑ l : PeriodicFourierLabels c, ‖F l‖ := norm_sum_le _ _
    _ ≤ ∑ _l : PeriodicFourierLabels c, M := Finset.sum_le_sum (fun l _ => hF l)
    _ = (Fintype.card (PeriodicFourierLabels c) : ℝ) * M := by simp
    _ ≤ (c : ℝ) ^ 2 * M := mul_le_mul_of_nonneg_right hcard hM

#print axioms rawPrincipalContourDyadicBlock_residue_bound

end EllipticFirstMoment
