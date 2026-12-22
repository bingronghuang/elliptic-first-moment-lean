import EllipticFirstMoment.RawJointSmallGHeight
import EllipticFirstMoment.DivisorGrowth

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The complete four-sign small-g estimate with the manuscript coefficients

The actual coefficient bound is C_b*tau(r)^D. Its uniform subpower
loss uses half the requested epsilon; the other half is assigned to
the established signed series. All four original frequency signs
are included, with their finite k supports and gcd/Fourier sums.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open scoped BigOperators Classical SchwartzMap

noncomputable def smallGFourSignedBlock (w : 𝓢(ℝ × ℝ, ℂ)) (Y P J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (p : ℕ × ℕ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ σ : Bool × Bool, smallGSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P J G
    (RawPrincipalFourier.frequencySign σ.1) σ.2 p R b

/-- The manuscript's lf:small-g for the full original central series.
The only classical analytic inputs are the two named mean squares. -/
theorem smallGFourSignedBlock_manuscript_bound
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
      let F := fun p => smallGFourSignedBlock w Y P J G p R b
      let M := C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * Y * P) ^ η * Real.sqrt J *
        ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
          (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ))
      Summable (fun p : ℕ × ℕ => ‖F p‖) ∧
        (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖F p‖) ≤ M) ∧
        (∑' p : ℕ × ℕ, ‖F p‖) ≤ M ∧ ‖∑' p : ℕ × ℕ, F p‖ ≤ M := by
  have hhalf : 0 < η / 2 := by positivity
  obtain ⟨U, C₀, hC₀, hsum⟩ := smallGSignedBlock_height_bound hMS hLS hhalf
  obtain ⟨B, hB, hdiv⟩ := card_divisors_pow_subpolynomial D hhalf
  refine ⟨U, 4 * C₀ * B * (2 : ℝ) ^ (η / 2), by positivity, ?_⟩
  intro w P Y J hP hY hJ hJY c c₁ _ hc hc₁ hcop hsf hc8 G hG R hR b C_b hC_b hb
  dsimp only
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hbound (r : ℕ) (hr : r ∈ R) : ‖b r‖ ≤ C_b * B * (2 * P) ^ (η / 2) := by
    have hr0 : 0 < r := Nat.cast_pos.mp (hP0.trans (hR r hr).1)
    calc
      _ ≤ C_b * (r.divisors.card : ℝ) ^ D := hb r hr
      _ ≤ C_b * (B * (r : ℝ) ^ (η / 2)) := mul_le_mul_of_nonneg_left (hdiv r hr0) hC_b
      _ ≤ C_b * (B * (2 * P) ^ (η / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg r) (hR r hr).2.1 hhalf.le) hB.le) hC_b
      _ = _ := by ring
  let M₀ := C₀ * (C_b * B * (2 * P) ^ (η / 2)) *
    (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
    ((c : ℝ) * Y * P) ^ (η / 2) * Real.sqrt J *
    ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
      (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ))
  let F : Bool × Bool → ℕ × ℕ → ℝ := fun σ p =>
    ‖smallGSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P J G
      (RawPrincipalFourier.frequencySign σ.1) σ.2 p R b‖
  have hF (σ : Bool × Bool) : Summable (F σ) ∧ (∑' p, F σ p) ≤ M₀ := by
    have hh := hsum w P Y J hP hY hJ hJY c c₁ hc hc₁ hcop hsf hc8 G hG
      (RawPrincipalFourier.frequencySign σ.1) σ.2 (RawPrincipalFourier.frequencySign_spec σ.1)
      R hR b (C_b * B * (2 * P) ^ (η / 2)) (by positivity) hbound
    exact ⟨hh.1, hh.2.2.1⟩
  have hmajor : Summable (fun p : ℕ × ℕ => ∑ σ : Bool × Bool, F σ p) :=
    summable_sum (fun σ _ => (hF σ).1)
  have hpoint (p : ℕ × ℕ) : ‖smallGFourSignedBlock w Y P J G p R b‖ ≤
      ∑ σ : Bool × Bool, F σ p := norm_sum_le _ _
  have hs : Summable (fun p : ℕ × ℕ => ‖smallGFourSignedBlock w Y P J G p R b‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hmajor
  have htotal : (∑' p : ℕ × ℕ, ‖smallGFourSignedBlock w Y P J G p R b‖) ≤ 4 * M₀ := by
    calc
      _ ≤ ∑' p : ℕ × ℕ, ∑ σ : Bool × Bool, F σ p := hs.tsum_le_tsum hpoint hmajor
      _ = ∑ σ : Bool × Bool, ∑' p : ℕ × ℕ, F σ p :=
        Summable.tsum_finsetSum (fun σ _ => (hF σ).1)
      _ ≤ ∑ _σ : Bool × Bool, M₀ := Finset.sum_le_sum (fun σ _ => (hF σ).2)
      _ = 4 * M₀ := by simp
  have hc1 : (1 : ℝ) ≤ c := Nat.cast_le.mpr (NeZero.pos c)
  have hbase : P ≤ (c : ℝ) * Y * P := by
    have hcy : 1 ≤ (c : ℝ) * Y := hc1.trans (le_mul_of_one_le_right (by positivity) hY)
    exact le_mul_of_one_le_left hP0.le hcy
  have hbase0 : 0 < (c : ℝ) * Y * P := hP0.trans_le hbase
  have hloss : (2 * P) ^ (η / 2) * ((c : ℝ) * Y * P) ^ (η / 2) ≤
      (2 : ℝ) ^ (η / 2) * ((c : ℝ) * Y * P) ^ η := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hP0.le]
    calc
      _ ≤ ((2 : ℝ) ^ (η / 2) * ((c : ℝ) * Y * P) ^ (η / 2)) *
          ((c : ℝ) * Y * P) ^ (η / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP0.le hbase hhalf.le) (by positivity))
          (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hbase0]
        congr 2
        ring
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hmul := mul_le_mul_of_nonneg_left hloss
    (show 0 ≤ 4 * C₀ * C_b * B * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
      Real.sqrt J * ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
        (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ)) by positivity)
  have hfinal : 4 * M₀ ≤
      (4 * C₀ * B * (2 : ℝ) ^ (η / 2)) * C_b *
        (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * Y * P) ^ η * Real.sqrt J *
        ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
          (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ)) := by
    convert hmul using 1 <;> (try dsimp only [M₀]) <;> ring
  have htotal' := htotal.trans hfinal
  exact ⟨hs, fun S => (hs.sum_le_tsum S (fun p _ => norm_nonneg _)).trans htotal',
    htotal', (norm_tsum_le_tsum_norm hs).trans htotal'⟩

#print axioms smallGFourSignedBlock
#print axioms smallGFourSignedBlock_manuscript_bound

end EllipticFirstMoment.RawJoint
