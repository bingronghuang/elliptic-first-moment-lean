import EllipticFirstMoment.RawPrincipalPoleSummation

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# The manuscript's pole powers for the actual residue sum

The preceding modules identify the residue of the original principal
block, reindex all its actual Fourier labels, and prove H,K norm
summability. This module substitutes K0=cP/B and absorbs only the
explicit small powers. The bases c,P,B are at least one where used.

For B=sqrt(Y), the resulting powers are exactly c^(23/8)P^(3/8)
Y^(-13/48) and c^(39/8)P^(7/8)Y^(-37/48). No pole bound is assumed.
The remaining non-residue contribution to lf:main is separate.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

namespace RawPrincipalPole

private theorem monomial_scaling {c P B : ℝ} (hc : 0 < c) (hP : 0 < P) (hB : 0 < B)
    (u v e d : ℝ) :
    c ^ u * P ^ v * (c * P) ^ e * (c * P / B) ^ d =
      c ^ (u + e + d) * P ^ (v + e + d) / B ^ d := by
  rw [Real.div_rpow (mul_pos hc hP).le hB.le,
    Real.mul_rpow hc.le hP.le, Real.mul_rpow hc.le hP.le]
  simp only [Real.rpow_add hc, Real.rpow_add hP]
  ring

/-- The two essential-length monomials give the two displayed pole
exponents before any epsilon loss is absorbed. -/
theorem baseline_eq {c P B : ℝ} (hc : 0 < c) (hP : 0 < P) (hB : 0 < B) :
    c ^ 2 / P * (c * P) ^ (1 / 3 : ℝ) *
      (Real.sqrt P * (c * P / B) ^ (13 / 24 : ℝ) +
        2 * c * (c * P / B) ^ (37 / 24 : ℝ)) =
      c ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / B ^ (13 / 24 : ℝ) +
        2 * (c ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / B ^ (37 / 24 : ℝ)) := by
  have hsqrt : Real.sqrt P / P = P ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_div_self, Real.sqrt_eq_rpow]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hP.le]
  have h₀ : c ^ 2 / P * (c * P) ^ (1 / 3 : ℝ) * Real.sqrt P *
      (c * P / B) ^ (13 / 24 : ℝ) =
      c ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / B ^ (13 / 24 : ℝ) := by
    calc
      _ = c ^ (2 : ℝ) * P ^ (-1 / 2 : ℝ) * (c * P) ^ (1 / 3 : ℝ) *
          (c * P / B) ^ (13 / 24 : ℝ) := by
        rw [← hsqrt, Real.rpow_two]
        ring
      _ = _ := by
        convert monomial_scaling hc hP hB 2 (-1 / 2) (1 / 3) (13 / 24) using 1 <;> norm_num
  have h₁ : c ^ 2 / P * (c * P) ^ (1 / 3 : ℝ) * c *
      (c * P / B) ^ (37 / 24 : ℝ) =
      c ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / B ^ (37 / 24 : ℝ) := by
    calc
      _ = c ^ (3 : ℝ) * P ^ (-1 : ℝ) * (c * P) ^ (1 / 3 : ℝ) *
          (c * P / B) ^ (37 / 24 : ℝ) := by
        simp only [Real.rpow_ofNat, Real.rpow_neg_one]
        ring
      _ = _ := by
        convert monomial_scaling hc hP hB 3 (-1) (1 / 3) (37 / 24) using 1 <;> norm_num
  calc
    _ = (c ^ 2 / P * (c * P) ^ (1 / 3 : ℝ) * Real.sqrt P * (c * P / B) ^ (13 / 24 : ℝ)) +
        2 * (c ^ 2 / P * (c * P) ^ (1 / 3 : ℝ) * c * (c * P / B) ^ (37 / 24 : ℝ)) := by ring
    _ = _ := by rw [h₀, h₁]

/-- All extra factors are bounded on bases at least one. In particular
K0 may be below one: its small power is compared by monotonicity in the
base K0<=cP, rather than by monotonicity in its exponent. -/
theorem essential_shape_le {c P B t ε : ℝ}
    (hc : 1 ≤ c) (hP : 1 ≤ P) (hB : 1 ≤ B) (ht : 0 < t) (hbudget : 4 * t ≤ ε) :
    c ^ 2 * c ^ t / P * (c * P) ^ ((1 + t) / 3) *
      (Real.sqrt P * (c * P / B) ^ (13 / 24 + 8 * t / 3) +
        2 * c * (c * P / B) ^ (37 / 24 + 8 * t / 3)) ≤
      2 * (c * P) ^ ε *
        (c ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / B ^ (13 / 24 : ℝ) +
          c ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / B ^ (37 / 24 : ℝ)) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hV : 0 < c * P := mul_pos hc0 hP0
  have hV1 : 1 ≤ c * P := hc.trans (le_mul_of_one_le_right hc0.le hP)
  have hK : 0 < c * P / B := div_pos hV hB0
  have hcV : c ≤ c * P := le_mul_of_one_le_right hc0.le hP
  have hKV : c * P / B ≤ c * P := div_le_self hV.le hB
  let W := c ^ t * (c * P) ^ (t / 3) * (c * P / B) ^ (8 * t / 3)
  have hW : W ≤ (c * P) ^ ε := by
    calc
      _ ≤ (c * P) ^ t * (c * P) ^ (t / 3) * (c * P) ^ (8 * t / 3) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hc0.le hcV ht.le) (by positivity))
          (Real.rpow_le_rpow hK.le hKV (by positivity)) (by positivity) (by positivity)
      _ = (c * P) ^ (4 * t) := by
        rw [← Real.rpow_add hV, ← Real.rpow_add hV]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hV1 hbudget
  let Q := c ^ 2 / P * (c * P) ^ (1 / 3 : ℝ) *
    (Real.sqrt P * (c * P / B) ^ (13 / 24 : ℝ) + 2 * c * (c * P / B) ^ (37 / 24 : ℝ))
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have he : (c * P) ^ ((1 + t) / 3) =
      (c * P) ^ (1 / 3 : ℝ) * (c * P) ^ (t / 3) := by
    rw [← Real.rpow_add hV]
    congr 1
    ring
  have hfactor : c ^ 2 * c ^ t / P * (c * P) ^ ((1 + t) / 3) *
      (Real.sqrt P * (c * P / B) ^ (13 / 24 + 8 * t / 3) +
        2 * c * (c * P / B) ^ (37 / 24 + 8 * t / 3)) = W * Q := by
    rw [he, Real.rpow_add hK, Real.rpow_add hK]
    dsimp only [W, Q]
    ring
  rw [hfactor]
  calc
    _ ≤ (c * P) ^ ε * Q := mul_le_mul_of_nonneg_right hW hQ
    _ = (c * P) ^ ε *
        (c ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / B ^ (13 / 24 : ℝ) +
          2 * (c ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / B ^ (37 / 24 : ℝ))) := by
      dsimp only [Q]
      rw [baseline_eq hc0 hP0 hB0]
    _ ≤ _ := by
      have hfirst : 0 ≤ c ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / B ^ (13 / 24 : ℝ) := by positivity
      have hpow : 0 ≤ (c * P) ^ ε := by positivity
      nlinarith [mul_nonneg hpow hfirst]

/-- The actual signed residue sum has the manuscript's two pole
powers, with an explicit epsilon budget and all dyadic scales retained. -/
theorem signedBlock_summation_bound
    (hLS : GallagherOrdinaryLargeSieveInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B P : ℝ, 0 ≤ A → 1 ≤ B → 1 ≤ P →
      ∀ (c : ℕ) [NeZero c], 16 ∣ c → 3 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (σ : ℤ) (neg : Bool), (σ = 1 ∨ σ = -1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b → (∀ r ∈ R, ‖b r‖ ≤ C_b) →
      let M := C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ ε *
        ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / B ^ (13 / 24 : ℝ) +
          (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / B ^ (37 / 24 : ℝ))
      Summable (fun p : ℕ × ℕ => ‖signedBlock w A B P G σ neg p R b‖) ∧
      (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖signedBlock w A B P G σ neg p R b‖) ≤ M) ∧
      (∑' p : ℕ × ℕ, ‖signedBlock w A B P G σ neg p R b‖) ≤ M := by
  let t := min (ε / 8) (1 / 4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htmax : t ≤ 1 / 4 := min_le_right _ _
  have hbudget : 4 * t ≤ ε := by
    have htε : t ≤ ε / 8 := min_le_left _ _
    linarith
  obtain ⟨U, C₀, hC₀, hsum⟩ := signedBlock_essential_summation hLS ht htmax
  refine ⟨U, 2 * C₀, by positivity, ?_⟩
  intro w A B P hA hB hP c _ hc16 hc3 G hG σ neg hσ R hR b C_b hC_b hb
  dsimp only
  have hc1 : (1 : ℝ) ≤ c := Nat.cast_le.mpr (NeZero.pos c)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  obtain ⟨hs, hfinite, htotal⟩ := hsum w A B P hA hB0 hP0 c hc16 hc3 G hG σ neg hσ R hR b C_b hC_b hb
  have hshape := essential_shape_le hc1 hP hB ht hbudget
  have hfinal : C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
      (c : ℝ) ^ 2 * (c : ℝ) ^ t / P * ((c : ℝ) * P) ^ ((1 + t) / 3) *
      (Real.sqrt P * ((c : ℝ) * P / B) ^ (13 / 24 + 8 * t / 3) +
        2 * (c : ℝ) * ((c : ℝ) * P / B) ^ (37 / 24 + 8 * t / 3)) ≤
      (2 * C₀) * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ ε *
        ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / B ^ (13 / 24 : ℝ) +
          (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / B ^ (37 / 24 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hshape
      (show 0 ≤ C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w by positivity)
    convert hh using 1 <;> ring
  exact ⟨hs, fun S => (hfinite S).trans hfinal, htotal.trans hfinal⟩

/-- Substituting the original second height length B=sqrt(Y) gives
the two Y powers in lf:pole-bound for each actual signed residue sum. -/
theorem signedBlock_height_bound
    (hLS : GallagherOrdinaryLargeSieveInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A Y P : ℝ, 0 ≤ A → 1 ≤ Y → 1 ≤ P →
      ∀ (c : ℕ) [NeZero c], 16 ∣ c → 3 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (σ : ℤ) (neg : Bool), (σ = 1 ∨ σ = -1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b → (∀ r ∈ R, ‖b r‖ ≤ C_b) →
      let M := C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ ε *
        ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
          (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ))
      Summable (fun p : ℕ × ℕ => ‖signedBlock w A (Real.sqrt Y) P G σ neg p R b‖) ∧
      (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖signedBlock w A (Real.sqrt Y) P G σ neg p R b‖) ≤ M) ∧
      (∑' p : ℕ × ℕ, ‖signedBlock w A (Real.sqrt Y) P G σ neg p R b‖) ≤ M := by
  obtain ⟨U, C, hC, hsum⟩ := signedBlock_summation_bound hLS hε
  refine ⟨U, C, hC, ?_⟩
  intro w A Y P hA hY hP c _ hc16 hc3 G hG σ neg hσ R hR b C_b hC_b hb
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hB : 1 ≤ Real.sqrt Y := by simpa using Real.sqrt_le_sqrt hY
  have hpow₀ : (Real.sqrt Y) ^ (13 / 24 : ℝ) = Y ^ (13 / 48 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY0]
    norm_num
  have hpow₁ : (Real.sqrt Y) ^ (37 / 24 : ℝ) = Y ^ (37 / 48 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY0]
    norm_num
  simpa only [hpow₀, hpow₁] using
    hsum w A (Real.sqrt Y) P hA hB hP c hc16 hc3 G hG σ neg hσ R hR b C_b hC_b hb

/-- All four original frequency-sign choices of the residue component. -/
noncomputable def fourSignedBlock (w : 𝓢(ℝ × ℝ, ℂ)) (A B P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (p : ℕ × ℕ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ σ : Bool × Bool, signedBlock w A B P G (RawPrincipalFourier.frequencySign σ.1) σ.2 p R b

/-- The actual four-sign residue contribution satisfies lf:pole-bound.
The norm series is summable and bounds both every finite scale sum and
the norm of the actual complex residue series. -/
theorem fourSignedBlock_height_bound
    (hLS : GallagherOrdinaryLargeSieveInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A Y P : ℝ, 0 ≤ A → 1 ≤ Y → 1 ≤ P →
      ∀ (c : ℕ) [NeZero c], 16 ∣ c → 3 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b → (∀ r ∈ R, ‖b r‖ ≤ C_b) →
      let M := C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ ε *
        ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
          (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ))
      Summable (fun p : ℕ × ℕ => ‖fourSignedBlock w A (Real.sqrt Y) P G p R b‖) ∧
      (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖fourSignedBlock w A (Real.sqrt Y) P G p R b‖) ≤ M) ∧
      (∑' p : ℕ × ℕ, ‖fourSignedBlock w A (Real.sqrt Y) P G p R b‖) ≤ M ∧
      ‖∑' p : ℕ × ℕ, fourSignedBlock w A (Real.sqrt Y) P G p R b‖ ≤ M := by
  obtain ⟨U, C₀, hC₀, hsum⟩ := signedBlock_height_bound hLS hε
  refine ⟨U, 4 * C₀, by positivity, ?_⟩
  intro w A Y P hA hY hP c _ hc16 hc3 G hG R hR b C_b hC_b hb
  dsimp only
  let M := C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
    ((c : ℝ) * P) ^ ε *
    ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
      (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ))
  let F : Bool × Bool → ℕ × ℕ → ℝ := fun σ p =>
    ‖signedBlock w A (Real.sqrt Y) P G (RawPrincipalFourier.frequencySign σ.1) σ.2 p R b‖
  have hF (σ : Bool × Bool) : Summable (F σ) ∧ (∑' p, F σ p) ≤ M := by
    have hh := hsum w A Y P hA hY hP c hc16 hc3 G hG
      (RawPrincipalFourier.frequencySign σ.1) σ.2
      (RawPrincipalFourier.frequencySign_spec σ.1) R hR b C_b hC_b hb
    exact ⟨hh.1, hh.2.2⟩
  have hmajor : Summable (fun p : ℕ × ℕ => ∑ σ : Bool × Bool, F σ p) :=
    summable_sum (fun σ _ => (hF σ).1)
  have hpoint (p : ℕ × ℕ) : ‖fourSignedBlock w A (Real.sqrt Y) P G p R b‖ ≤
      ∑ σ : Bool × Bool, F σ p := norm_sum_le _ _
  have hs : Summable (fun p : ℕ × ℕ => ‖fourSignedBlock w A (Real.sqrt Y) P G p R b‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hmajor
  have htotal : (∑' p : ℕ × ℕ, ‖fourSignedBlock w A (Real.sqrt Y) P G p R b‖) ≤ 4 * M := by
    calc
      _ ≤ ∑' p : ℕ × ℕ, ∑ σ : Bool × Bool, F σ p := hs.tsum_le_tsum hpoint hmajor
      _ = ∑ σ : Bool × Bool, ∑' p : ℕ × ℕ, F σ p :=
        Summable.tsum_finsetSum (fun σ _ => (hF σ).1)
      _ ≤ ∑ _σ : Bool × Bool, M := Finset.sum_le_sum (fun σ _ => (hF σ).2)
      _ = 4 * M := by simp
  have hfinal : 4 * M =
      (4 * C₀) * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ ε *
        ((c : ℝ) ^ (23 / 8 : ℝ) * P ^ (3 / 8 : ℝ) / Y ^ (13 / 48 : ℝ) +
          (c : ℝ) ^ (39 / 8 : ℝ) * P ^ (7 / 8 : ℝ) / Y ^ (37 / 48 : ℝ)) := by
    dsimp only [M]
    ring
  rw [hfinal] at htotal
  exact ⟨hs, fun S => (hs.sum_le_tsum S (fun p _ => norm_nonneg _)).trans htotal,
    htotal, (norm_tsum_le_tsum_norm hs).trans htotal⟩

#print axioms baseline_eq
#print axioms essential_shape_le
#print axioms signedBlock_summation_bound
#print axioms signedBlock_height_bound
#print axioms fourSignedBlock
#print axioms fourSignedBlock_height_bound

end RawPrincipalPole
end EllipticFirstMoment
