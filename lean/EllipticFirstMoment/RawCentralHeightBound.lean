import EllipticFirstMoment.RawCentralCutoffReindex
import EllipticFirstMoment.RawLargeGHeight

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-!
# The complete central contour series in the long first mean

The exact small/large cutoff identity is used before the triangle
inequality. The two established bounds apply to the same original
finite frequency supports and every H,K scale, with four signs.
All central characters, including the principal central terms, are
therefore covered by the final three-term height estimate.
This is the central part only; principal residues and axes are separate.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

noncomputable def rawAllCentralFourSignedHeightBlock
    (w : 𝓢(ℝ × ℝ, ℂ)) (Y P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (p : ℕ × ℕ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  let H := RawDyadic.length p.1
  let K := RawDyadic.length p.2
  ∑ σ : Bool × Bool,
    rawAllCentralPointwiseBlock w (Y ^ (1 / 3 : ℝ) * H / ((c : ℝ) * P))
      (Real.sqrt Y * K / ((c : ℝ) * P)) (RawPrincipalFourier.frequencySign σ.2 : ℝ)
      H P K G (RawPrincipalFourier.frequencySign σ.1)
      (rawSignedCompleteSupport K (RawPrincipalFourier.frequencySign σ.2)) R b

theorem rawAllCentralFourSignedHeightBlock_eq_small_add_large
    (w : 𝓢(ℝ × ℝ, ℂ)) (Y P J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (p : ℕ × ℕ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawAllCentralFourSignedHeightBlock w Y P G p R b =
      RawJoint.smallGFourSignedBlock w Y P J G p R b +
        rawLargeGFourSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P J G p R b := by
  unfold rawAllCentralFourSignedHeightBlock RawJoint.smallGFourSignedBlock
    RawJoint.smallGSignedBlock rawLargeGFourSignedBlock
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  exact rawAllCentralPointwiseBlock_eq_joint_add_large w _ _ _ P _ J G σ.2
    (RawPrincipalFourier.frequencySign σ.1)
    (rawSignedCompleteSupport (RawDyadic.length p.2) (RawPrincipalFourier.frequencySign σ.2))
    (fun _ hk => rawSignedCompleteSupport_sign _ _ hk) R b

/-- The full central series satisfies the manuscript small-g and
large-g estimates with one uniform Schwartz seminorm and constant. -/
theorem rawAllCentralFourSignedHeightBlock_bound
    (hMS : DirichletMeanSquareInput) (hLS : GallagherHybridLargeSieveInput)
    (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ P Y J : ℝ, 1 ≤ P → 1 ≤ Y → 1 ≤ J → J ≤ Y →
      ∀ (c c₁ : ℕ) [NeZero c], c = (2 ^ 7 * 3 ^ 7) * c₁ → 0 < c₁ →
        (2 ^ 7 * 3 ^ 7).Coprime c₁ → Squarefree c₁ → 8 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b →
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ D) →
      let F := fun p => rawAllCentralFourSignedHeightBlock w Y P G p R b
      let M := C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * Y * P) ^ η *
        (Real.sqrt J * ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
            (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ)) +
          ((c : ℝ) ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) +
            (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ)) / Real.sqrt J)
      Summable (fun p : ℕ × ℕ => ‖F p‖) ∧
        (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖F p‖) ≤ M) ∧
        (∑' p : ℕ × ℕ, ‖F p‖) ≤ M ∧ ‖∑' p : ℕ × ℕ, F p‖ ≤ M := by
  obtain ⟨U_s, C_s, hC_s, hsmall⟩ := RawJoint.smallGFourSignedBlock_manuscript_bound hMS hLS D hη
  obtain ⟨U_l, C_l, hC_l, hlarge⟩ := rawLargeGFourSignedBlock_height_bound
    hMS (2 ^ 7 * 3 ^ 7) (by norm_num) D hη
  let U := U_s ∪ U_l
  refine ⟨U, C_s + C_l, by positivity, ?_⟩
  intro w P Y J hP hY hJ hJY c c₁ _ hc hc₁ hcop hsf hc8 G hG R hR b C_b hC_b hb
  dsimp only
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  obtain ⟨hs, hsf', hst, hsn⟩ := hsmall w P Y J hP hY hJ hJY c c₁ hc hc₁ hcop hsf hc8 G hG R hR b C_b hC_b hb
  obtain ⟨hl, hlf, hlt, hln⟩ := hlarge w P Y J hP hY hJ0 c c₁ hc hc₁ hcop hsf G hG R hR b C_b hC_b hb
  let S₀ := Real.sqrt J * ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
    (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ))
  let L₀ := ((c : ℝ) ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) +
    (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ)) / Real.sqrt J
  let M₀ := C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * ((c : ℝ) * Y * P) ^ η
  have hS₀ : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hsu : (U_s.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤
      (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show U_s ⊆ U from Finset.subset_union_left)) w
  have hlu : (U_l.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤
      (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w :=
    Seminorm.le_def.mp (Finset.sup_mono (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show U_l ⊆ U from Finset.subset_union_right)) w
  have hst' : (∑' p : ℕ × ℕ, ‖RawJoint.smallGFourSignedBlock w Y P J G p R b‖) ≤ C_s * M₀ * S₀ := by
    refine hst.trans ?_
    have hh := mul_le_mul_of_nonneg_left hsu
      (show 0 ≤ C_s * C_b * ((c : ℝ) * Y * P) ^ η * S₀ by positivity)
    convert hh using 1 <;> (try dsimp only [S₀, M₀]) <;> ring
  have hlt' : (∑' p : ℕ × ℕ,
      ‖rawLargeGFourSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P J G p R b‖) ≤ C_l * M₀ * L₀ := by
    refine hlt.trans ?_
    have hh := mul_le_mul_of_nonneg_left hlu
      (show 0 ≤ C_l * C_b * ((c : ℝ) * Y * P) ^ η * L₀ by positivity)
    convert hh using 1 <;> (try dsimp only [L₀, M₀]) <;> ring
  let F : ℕ × ℕ → ℂ := fun p => rawAllCentralFourSignedHeightBlock w Y P G p R b
  have hpoint (p : ℕ × ℕ) : ‖F p‖ ≤
      ‖RawJoint.smallGFourSignedBlock w Y P J G p R b‖ +
      ‖rawLargeGFourSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P J G p R b‖ := by
    rw [show F p = RawJoint.smallGFourSignedBlock w Y P J G p R b +
      rawLargeGFourSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P J G p R b from
      rawAllCentralFourSignedHeightBlock_eq_small_add_large w Y P J G p R b]
    exact norm_add_le _ _
  have hmajor := hs.add hl
  have hsum : Summable (fun p : ℕ × ℕ => ‖F p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hmajor
  have htotal : (∑' p : ℕ × ℕ, ‖F p‖) ≤ (C_s + C_l) * M₀ * (S₀ + L₀) := by
    calc
      _ ≤ ∑' p : ℕ × ℕ, (‖RawJoint.smallGFourSignedBlock w Y P J G p R b‖ +
          ‖rawLargeGFourSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P J G p R b‖) :=
        hsum.tsum_le_tsum hpoint hmajor
      _ = (∑' p : ℕ × ℕ, ‖RawJoint.smallGFourSignedBlock w Y P J G p R b‖) +
          (∑' p : ℕ × ℕ, ‖rawLargeGFourSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P J G p R b‖) :=
        hs.tsum_add hl
      _ ≤ C_s * M₀ * S₀ + C_l * M₀ * L₀ := add_le_add hst' hlt'
      _ ≤ _ := by
        have hcross : 0 ≤ C_s * M₀ * L₀ + C_l * M₀ * S₀ := by positivity
        nlinarith
  have htotal' : (∑' p : ℕ × ℕ, ‖F p‖) ≤
      (C_s + C_l) * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * Y * P) ^ η *
        (Real.sqrt J * ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
            (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ)) +
          ((c : ℝ) ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) +
            (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ)) / Real.sqrt J) := by
    convert htotal using 1 <;> (try dsimp only [M₀, S₀, L₀]) <;> ring
  exact ⟨hsum, fun S => (hsum.sum_le_tsum S (fun p _ => norm_nonneg _)).trans htotal',
    htotal', (norm_tsum_le_tsum_norm hsum).trans htotal'⟩

#print axioms rawAllCentralFourSignedHeightBlock
#print axioms rawAllCentralFourSignedHeightBlock_eq_small_add_large
#print axioms rawAllCentralFourSignedHeightBlock_bound

end EllipticFirstMoment
