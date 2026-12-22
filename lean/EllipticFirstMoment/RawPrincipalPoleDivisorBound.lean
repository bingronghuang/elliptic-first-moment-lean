import EllipticFirstMoment.RawPrincipalPoleBound
import EllipticFirstMoment.RawPrincipalFiniteSums

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# The original divisor-bounded residue coefficients

The bound in RawPrincipalPoleBound applies to a uniformly bounded
coefficient sequence. Here the fixed divisor bound in the manuscript
is retained on the original sharp support P<r<=2P. Half the requested
epsilon absorbs that coefficient loss; the other half is assigned to
the actual residue estimate. Both constants are selected before P.

The final theorem is the original four-sign pole series, with all
Fourier labels and both dyadic indices retained. Its only analytic
large-sieve input is GallagherOrdinaryLargeSieveInput. The non-residue
part of lf:main is not a hypothesis or a conclusion of this file.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace RawPrincipalPole

/-- The coefficient epsilon budget uses P<=cP on c>=1. -/
theorem coefficient_loss_le {c P ε : ℝ} (hc : 1 ≤ c) (hP : 0 < P)
    (hε : 0 < ε) :
    (2 * P) ^ (ε / 2) * (c * P) ^ (ε / 2) ≤
      (2 : ℝ) ^ (ε / 2) * (c * P) ^ ε := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hcP : 0 < c * P := mul_pos hc0 hP
  have hPcP : P ≤ c * P := le_mul_of_one_le_left hP.le hc
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hP.le]
  calc
    _ ≤ ((2 : ℝ) ^ (ε / 2) * (c * P) ^ (ε / 2)) * (c * P) ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP.le hPcP (by positivity))
          (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hcP]
      congr 2
      ring

/-- The actual residue series satisfies the two pole powers for every
fixed divisor exponent. No residue-bound hypothesis is introduced. -/
theorem fourSignedBlock_divisor_height_bound
    (hLS : GallagherOrdinaryLargeSieveInput) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A Y P : ℝ, 0 ≤ A → 1 ≤ Y → 1 ≤ P →
      ∀ (c : ℕ) [NeZero c], 16 ∣ c → 3 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b →
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ D) →
      let M := C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ ε *
        ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
          (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ))
      Summable (fun p : ℕ × ℕ => ‖fourSignedBlock w A (Real.sqrt Y) P G p R b‖) ∧
      (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖fourSignedBlock w A (Real.sqrt Y) P G p R b‖) ≤ M) ∧
      (∑' p : ℕ × ℕ, ‖fourSignedBlock w A (Real.sqrt Y) P G p R b‖) ≤ M ∧
      ‖∑' p : ℕ × ℕ, fourSignedBlock w A (Real.sqrt Y) P G p R b‖ ≤ M := by
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨U, C₀, hC₀, hsum⟩ := fourSignedBlock_height_bound hLS hhalf
  obtain ⟨B, hB, hdiv⟩ := card_divisors_pow_subpolynomial D hhalf
  refine ⟨U, C₀ * B * (2 : ℝ) ^ (ε / 2), by positivity, ?_⟩
  intro w A Y P hA hY hP c _ hc16 hc3 G hG R hR b C_b hC_b hb
  dsimp only
  have hc1 : (1 : ℝ) ≤ c := Nat.cast_le.mpr (NeZero.pos c)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hbound (r : ℕ) (hr : r ∈ R) :
      ‖b r‖ ≤ C_b * B * (2 * P) ^ (ε / 2) := by
    have hr0 : 0 < r := Nat.cast_pos.mp (hP0.trans (hR r hr).1)
    calc
      _ ≤ C_b * (r.divisors.card : ℝ) ^ D := hb r hr
      _ ≤ C_b * (B * (r : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left (hdiv r hr0) hC_b
      _ ≤ C_b * (B * (2 * P) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg r) (hR r hr).2.1 hhalf.le) hB.le) hC_b
      _ = _ := by ring
  obtain ⟨hs, hfinite, htotal, hnorm⟩ :=
    hsum w A Y P hA hY hP c hc16 hc3 G hG R hR b
      (C_b * B * (2 * P) ^ (ε / 2)) (by positivity) hbound
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hloss := coefficient_loss_le hc1 hP0 hε
  have hfinal :
      C₀ * (C_b * B * (2 * P) ^ (ε / 2)) *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ (ε / 2) *
        ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
          (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ)) ≤
      (C₀ * B * (2 : ℝ) ^ (ε / 2)) * C_b *
          (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ ε *
        ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
          (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hloss
      (show 0 ≤ C₀ * C_b * B * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
          (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ)) by positivity)
    convert hh using 1 <;> ring
  exact ⟨hs, fun S => (hfinite S).trans hfinal, htotal.trans hfinal, hnorm.trans hfinal⟩

/-- The manuscript's lf:pole-bound for the complete actual residue
series, in its displayed (cYP)^epsilon form. -/
theorem fourSignedBlock_manuscript_pole_bound
    (hLS : GallagherOrdinaryLargeSieveInput) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A Y P : ℝ, 0 ≤ A → 1 ≤ Y → 1 ≤ P →
      ∀ (c : ℕ) [NeZero c], 16 ∣ c → 3 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b →
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ D) →
      ‖∑' p : ℕ × ℕ, fourSignedBlock w A (Real.sqrt Y) P G p R b‖ ≤
        C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * Y * P) ^ ε *
          ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
            (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ)) := by
  obtain ⟨U, C, hC, hsum⟩ := fourSignedBlock_divisor_height_bound hLS D hε
  refine ⟨U, C, hC, ?_⟩
  intro w A Y P hA hY hP c _ hc16 hc3 G hG R hR b C_b hC_b hb
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hh := (hsum w A Y P hA hY hP c hc16 hc3 G hG R hR b C_b hC_b hb).2.2.2
  apply hh.trans
  apply mul_le_mul_of_nonneg_right
  · apply mul_le_mul_of_nonneg_left
    · apply Real.rpow_le_rpow (by positivity) ?_ hε.le
      calc
        (c : ℝ) * P ≤ ((c : ℝ) * P) * Y :=
          le_mul_of_one_le_right (by positivity) hY
        _ = _ := by ring
    · positivity
  · positivity

#print axioms coefficient_loss_le
#print axioms fourSignedBlock_divisor_height_bound
#print axioms fourSignedBlock_manuscript_pole_bound

end RawPrincipalPole
end EllipticFirstMoment
