import EllipticFirstMoment.RawPrincipalFourierBound
import EllipticFirstMoment.RawPrincipalPoleEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# Actual H,K summation of the principal residue

The summand is the residue component of the original complete signed
block, at the actual scaled Fourier coordinates. Its complete k support
and every original arithmetic and Fourier index are retained.

The whole-block Fourier bound is split into its two positive K powers.
The proved cubic/Schwartz envelope then gives a genuine norm-summable
double series and one bound for all finite sets of dyadic scales.
The final essential-length expression is converted to the displayed
manuscript powers in the subsequent exponent-absorption step.
Source awaiting root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace RawPrincipalPole

/-- The actual residue part of one complete signed original block. -/
noncomputable def signedBlock (w : 𝓢(ℝ × ℝ, ℂ)) (A B P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (ε : ℤ) (neg : Bool) (p : ℕ × ℕ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  let H := RawDyadic.length p.1
  let K := RawDyadic.length p.2
  rawPrincipalContourDyadicBlock true w (A * H / ((c : ℝ) * P))
    (B * K / ((c : ℝ) * P)) (RawPrincipalFourier.frequencySign neg : ℝ)
    H P K G ε (rawSignedCompleteSupport K (RawPrincipalFourier.frequencySign neg)) R b

/-- The square-root factor yields precisely the two pole monomials.
This is an algebraic bound for the proved whole-block envelope. -/
theorem shape_le_envelopes {c P H K D M t : ℝ}
    (hc : 0 < c) (hP : 0 < P) (hH : 0 < H) (hK : 0 < K)
    (hD : 0 < D) (hM : 0 ≤ M) :
    c ^ 2 * (M / D ^ 4) * (H / P) / (1 + H ^ 3 / (c * P * K ^ 2)) ^ 2 *
        (c * K) ^ t * K ^ (-1 / 8 : ℝ) * Real.sqrt ((2 * c * K) ^ 2 + P) ≤
      (M * c ^ 2 * c ^ t / P) *
        (Real.sqrt P * envelope (t - 1 / 8) (c * P) D H K +
          2 * c * envelope (t + 7 / 8) (c * P) D H K) := by
  have hsqrt : Real.sqrt ((2 * c * K) ^ 2 + P) ≤ 2 * c * K + Real.sqrt P := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have hcross : 0 ≤ 2 * c * K * Real.sqrt P := by positivity
    nlinarith [Real.sq_sqrt hP.le]
  let W := c ^ 2 * (M / D ^ 4) * (H / P) /
    (1 + H ^ 3 / (c * P * K ^ 2)) ^ 2 * (c * K) ^ t * K ^ (-1 / 8 : ℝ)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hk₀ : K ^ (t - 1 / 8) = K ^ t * K ^ (-1 / 8 : ℝ) := by
    rw [← Real.rpow_add hK]
    congr 1
    ring
  have hk₁ : K ^ (t + 7 / 8) = K ^ t * K ^ (-1 / 8 : ℝ) * K := by
    calc
      _ = K ^ ((t - 1 / 8) + 1) := by congr 1 <;> ring
      _ = K ^ (t - 1 / 8) * K ^ (1 : ℝ) := Real.rpow_add hK _ _
      _ = _ := by rw [hk₀, Real.rpow_one]
  calc
    _ ≤ W * (2 * c * K + Real.sqrt P) := mul_le_mul_of_nonneg_left hsqrt hW
    _ = _ := by
      dsimp only [W, envelope]
      rw [Real.mul_rpow hc.le hK.le, hk₀, hk₁]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Genuine norm summability of the original full Fourier residue
over every H,K scale. Essential lengths below one are included. -/
theorem signedBlock_essential_summation
    (hLS : GallagherOrdinaryLargeSieveInput) {t : ℝ} (ht : 0 < t) (htmax : t ≤ 1 / 4) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B P : ℝ, 0 ≤ A → 0 < B → 0 < P →
      ∀ (c : ℕ) [NeZero c], 16 ∣ c → 3 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (ε : ℤ) (neg : Bool), (ε = 1 ∨ ε = -1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b → (∀ r ∈ R, ‖b r‖ ≤ C_b) →
      Summable (fun p : ℕ × ℕ => ‖signedBlock w A B P G ε neg p R b‖) ∧
      (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖signedBlock w A B P G ε neg p R b‖) ≤
        C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (c : ℝ) ^ 2 * (c : ℝ) ^ t / P * ((c : ℝ) * P) ^ ((1 + t) / 3) *
          (Real.sqrt P * ((c : ℝ) * P / B) ^ (13 / 24 + 8 * t / 3) +
            2 * (c : ℝ) * ((c : ℝ) * P / B) ^ (37 / 24 + 8 * t / 3))) ∧
      (∑' p : ℕ × ℕ, ‖signedBlock w A B P G ε neg p R b‖) ≤
        C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          (c : ℝ) ^ 2 * (c : ℝ) ^ t / P * ((c : ℝ) * P) ^ ((1 + t) / 3) *
          (Real.sqrt P * ((c : ℝ) * P / B) ^ (13 / 24 + 8 * t / 3) +
            2 * (c : ℝ) * ((c : ℝ) * P / B) ^ (37 / 24 + 8 * t / 3)) := by
  obtain ⟨U, C₀, hC₀, hblock⟩ := rawPrincipalContourDyadicBlock_residue_bound hLS ht 2 4
  obtain ⟨C₁, hC₁, henv⟩ := envelope_summation ht htmax
  refine ⟨U, C₀ * C₁, by positivity, ?_⟩
  intro w A B P hA hB hP c _ hc16 hc3 G hG ε neg hε R hR b C_b hC_b hb
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let V := (c : ℝ) * P
  let K₀ := V / B
  let D : ℕ × ℕ → ℝ := fun p =>
    1 + A * RawDyadic.length p.1 / V + B * RawDyadic.length p.2 / V
  let f₀ : ℕ × ℕ → ℝ := fun p =>
    envelope (t - 1 / 8) V (D p) (RawDyadic.length p.1) (RawDyadic.length p.2)
  let f₁ : ℕ × ℕ → ℝ := fun p =>
    envelope (t + 7 / 8) V (D p) (RawDyadic.length p.1) (RawDyadic.length p.2)
  have hV : 0 < V := mul_pos hc hP
  have hK₀ : 0 < K₀ := div_pos hV hB
  have hD (p : ℕ × ℕ) : 1 ≤ D p := by
    have hH := RawDyadic.length_pos p.1
    have hK := RawDyadic.length_pos p.2
    have hx : 0 ≤ A * RawDyadic.length p.1 / V := by positivity
    have hy : 0 ≤ B * RawDyadic.length p.2 / V := by positivity
    dsimp only [D]
    linarith
  have hKD (p : ℕ × ℕ) : RawDyadic.length p.2 / K₀ ≤ D p := by
    have hH := RawDyadic.length_pos p.1
    have he : RawDyadic.length p.2 / K₀ = B * RawDyadic.length p.2 / V := by
      dsimp only [K₀]
      field_simp [hV.ne', hB.ne']
      <;> ring
    have hx : 0 ≤ A * RawDyadic.length p.1 / V := by positivity
    rw [he]
    dsimp only [D]
    linarith
  obtain ⟨hs₀, _, hb₀⟩ := henv (t - 1 / 8) V K₀ hV hK₀ (by linarith) (by linarith) D hD hKD
  obtain ⟨hs₁, _, hb₁⟩ := henv (t + 7 / 8) V K₀ hV hK₀ (by linarith) (by linarith) D hD hKD
  have hexp₀ : t - 1 / 8 + 2 * ((1 + t) / 3) + t = 13 / 24 + 8 * t / 3 := by ring
  have hexp₁ : t + 7 / 8 + 2 * ((1 + t) / 3) + t = 37 / 24 + 8 * t / 3 := by ring
  rw [hexp₀] at hb₀
  rw [hexp₁] at hb₁
  let M := C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
    (c : ℝ) ^ 2 * (c : ℝ) ^ t / P
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hmajor : Summable (fun p : ℕ × ℕ => M * (Real.sqrt P * f₀ p + 2 * (c : ℝ) * f₁ p)) :=
    ((hs₀.mul_left (Real.sqrt P)).add (hs₁.mul_left (2 * (c : ℝ)))).mul_left M
  have hpoint (p : ℕ × ℕ) : ‖signedBlock w A B P G ε neg p R b‖ ≤
      M * (Real.sqrt P * f₀ p + 2 * (c : ℝ) * f₁ p) := by
    let H := RawDyadic.length p.1
    let K := RawDyadic.length p.2
    have hH : 0 < H := RawDyadic.length_pos p.1
    have hK : 0 < K := RawDyadic.length_pos p.2
    have hh := hblock (A * H / V) (B * K / V) (by positivity) (by positivity)
      w H P K hH hP hK c hc16 hc3 G hG neg ε hε
      (rawSignedCompleteSupport K (RawPrincipalFourier.frequencySign neg))
      (fun k hk => rawSignedCompleteSupport_sign K (RawPrincipalFourier.frequencySign neg) hk)
      R hR b C_b hC_b hb
    calc
      _ ≤ (c : ℝ) ^ 2 *
          ((C₀ * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (D p) ^ 4) *
            (H / P) / (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ 2 *
            ((c : ℝ) * K) ^ t * K ^ (-1 / 8 : ℝ) *
            Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * C_b) := hh
      _ = (c : ℝ) ^ 2 *
          ((C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w) / (D p) ^ 4) *
          (H / P) / (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ 2 *
          ((c : ℝ) * K) ^ t * K ^ (-1 / 8 : ℝ) *
          Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) := by ring
      _ ≤ _ := shape_le_envelopes hc hP hH hK (zero_lt_one.trans_le (hD p)) (by positivity)
  have hs : Summable (fun p : ℕ × ℕ => ‖signedBlock w A B P G ε neg p R b‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hmajor
  have htotal : (∑' p : ℕ × ℕ, ‖signedBlock w A B P G ε neg p R b‖) ≤
      (C₀ * C₁) * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        (c : ℝ) ^ 2 * (c : ℝ) ^ t / P * V ^ ((1 + t) / 3) *
        (Real.sqrt P * K₀ ^ (13 / 24 + 8 * t / 3) +
          2 * (c : ℝ) * K₀ ^ (37 / 24 + 8 * t / 3)) := by
    calc
      _ ≤ ∑' p : ℕ × ℕ, M * (Real.sqrt P * f₀ p + 2 * (c : ℝ) * f₁ p) :=
        hs.tsum_le_tsum hpoint hmajor
      _ = M * (Real.sqrt P * (∑' p : ℕ × ℕ, f₀ p) +
          2 * (c : ℝ) * (∑' p : ℕ × ℕ, f₁ p)) := by
        rw [tsum_mul_left, (hs₀.mul_left (Real.sqrt P)).tsum_add
          (hs₁.mul_left (2 * (c : ℝ))), tsum_mul_left, tsum_mul_left]
      _ ≤ M * (Real.sqrt P * (C₁ * V ^ ((1 + t) / 3) * K₀ ^ (13 / 24 + 8 * t / 3)) +
          2 * (c : ℝ) * (C₁ * V ^ ((1 + t) / 3) * K₀ ^ (37 / 24 + 8 * t / 3))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hb₀ (Real.sqrt_nonneg P))
            (mul_le_mul_of_nonneg_left hb₁ (by positivity))) hM
      _ = _ := by dsimp only [M]; ring
  exact ⟨hs, fun S => (hs.sum_le_tsum S (fun p _ => norm_nonneg _)).trans htotal, htotal⟩

#print axioms signedBlock
#print axioms shape_le_envelopes
#print axioms signedBlock_essential_summation

end RawPrincipalPole
end EllipticFirstMoment
