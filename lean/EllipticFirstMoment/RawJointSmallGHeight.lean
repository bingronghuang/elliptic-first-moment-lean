import EllipticFirstMoment.RawJointSmallGSummation

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# The two manuscript powers in the actual small-g series

The essential lengths are cP/Y^{1/3} and cP/sqrt(Y). The three
monomials give two equal c^6 P^2 Y^{-17/12} terms and one
c^3 P^{1/2}Y^{-5/12} term. The manuscript's c^7 bound is then
obtained by c>=1. The cutoff is 1<=J<=Y and all explicit small
powers are absorbed before introducing divisor-bounded coefficients.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open scoped BigOperators Classical SchwartzMap

private theorem monomial_height {c P Y : ℝ} (hc : 0 < c) (hP : 0 < P) (hY : 0 < Y)
    (u v a b : ℝ) :
    c ^ u * P ^ v * (c * P / Y ^ (1 / 3 : ℝ)) ^ a * (c * P / Real.sqrt Y) ^ b =
      c ^ (u + a + b) * P ^ (v + a + b) / Y ^ (a / 3 + b / 2) := by
  have hA : (Y ^ (1 / 3 : ℝ)) ^ a = Y ^ (a / 3) := by
    rw [← Real.rpow_mul hY.le]
    congr 1
    ring
  have hB : (Real.sqrt Y) ^ b = Y ^ (b / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le]
    congr 1
    ring
  rw [Real.div_rpow (mul_pos hc hP).le (Real.rpow_nonneg hY.le _),
    Real.div_rpow (mul_pos hc hP).le (Real.sqrt_nonneg Y), hA, hB,
    Real.mul_rpow hc.le hP.le, Real.mul_rpow hc.le hP.le]
  simp only [Real.rpow_add hc, Real.rpow_add hP, Real.rpow_add hY]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem smallG_height_baseline_eq {c P Y : ℝ} (hc : 0 < c) (hP : 0 < P) (hY : 0 < Y) :
    (c ^ 3 / P) * (c * P / Y ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) * (c * P / Real.sqrt Y) ^ (5 / 2 : ℝ) +
      (c ^ 2 * Real.sqrt c / (P * Real.sqrt P)) * (c * P / Y ^ (1 / 3 : ℝ)) ^ 2 *
        (c * P / Real.sqrt Y) ^ (3 / 2 : ℝ) +
      (c ^ 2 / Real.sqrt P) * (c * P / Y ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) *
        (c * P / Real.sqrt Y) ^ (1 / 2 : ℝ) =
      2 * (c ^ 6 * P ^ 2 / Y ^ (17 / 12 : ℝ)) +
        c ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ) := by
  have h₀ : (c ^ 3 / P) * (c * P / Y ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) *
      (c * P / Real.sqrt Y) ^ (5 / 2 : ℝ) = c ^ 6 * P ^ 2 / Y ^ (17 / 12 : ℝ) := by
    have hh := monomial_height hc hP hY 3 (-1) (1 / 2) (5 / 2)
    norm_num only [Real.rpow_ofNat, Real.rpow_neg_one] at hh
    simpa only [div_eq_mul_inv] using hh
  have hcPow : c ^ (5 / 2 : ℝ) = c ^ 2 * Real.sqrt c := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hc,
      Real.rpow_two, ← Real.sqrt_eq_rpow]
  have hPpow : P ^ (-(3 / 2 : ℝ)) = (P * Real.sqrt P)⁻¹ := by
    rw [show (-(3 / 2 : ℝ)) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hP.le,
      Real.rpow_add hP, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h₁ : (c ^ 2 * Real.sqrt c / (P * Real.sqrt P)) * (c * P / Y ^ (1 / 3 : ℝ)) ^ 2 *
      (c * P / Real.sqrt Y) ^ (3 / 2 : ℝ) = c ^ 6 * P ^ 2 / Y ^ (17 / 12 : ℝ) := by
    have hh := monomial_height hc hP hY (5 / 2) (-(3 / 2)) 2 (3 / 2)
    rw [hcPow, hPpow] at hh
    norm_num only [Real.rpow_ofNat] at hh
    simpa only [div_eq_mul_inv] using hh
  have hPneg : P ^ (-1 / 2 : ℝ) = (Real.sqrt P)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hP.le, ← Real.sqrt_eq_rpow]
  have h₂ : (c ^ 2 / Real.sqrt P) * (c * P / Y ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) *
      (c * P / Real.sqrt Y) ^ (1 / 2 : ℝ) = c ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ) := by
    have hh := monomial_height hc hP hY 2 (-1 / 2) (1 / 2) (1 / 2)
    rw [hPneg] at hh
    norm_num only [Real.rpow_ofNat] at hh
    simpa only [div_eq_mul_inv, Real.sqrt_eq_rpow] using hh
  rw [h₀, h₁, h₂]
  ring

/-- No bound H0,K0>=1 is used: both are compared above by cP. -/
theorem smallG_height_small_power_le {c P Y J t η : ℝ}
    (hc : 1 ≤ c) (hP : 1 ≤ P) (hY : 1 ≤ Y) (hJ : 1 ≤ J) (hJY : J ≤ Y)
    (ht : 0 ≤ t) (hbudget : 20 * t ≤ η) :
    (c * P) ^ (6 * t) * J ^ (1 / 2 + 20 * t) *
        (c * P / Y ^ (1 / 3 : ℝ)) ^ (7 * t) * (c * P / Real.sqrt Y) ^ (7 * t) ≤
      (c * Y * P) ^ η * Real.sqrt J := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hV : 1 ≤ c * P := hc.trans (le_mul_of_one_le_right hc0.le hP)
  have hA : 1 ≤ Y ^ (1 / 3 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hB : 1 ≤ Real.sqrt Y := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hY
  have ha := Real.rpow_le_rpow (by positivity : 0 ≤ c * P / Y ^ (1 / 3 : ℝ))
    (div_le_self (by positivity) hA) (show 0 ≤ 7 * t by positivity)
  have hb := Real.rpow_le_rpow (by positivity : 0 ≤ c * P / Real.sqrt Y)
    (div_le_self (by positivity) hB) (show 0 ≤ 7 * t by positivity)
  have hj := Real.rpow_le_rpow hJ0.le hJY (show 0 ≤ 20 * t by positivity)
  have hcommon : 1 ≤ c * Y * P := by
    have hh : 1 ≤ (c * P) * Y := hV.trans (le_mul_of_one_le_right (by positivity) hY)
    convert hh using 1 <;> ring
  have hpower : (c * P) ^ (6 * t) * (c * P) ^ (7 * t) * (c * P) ^ (7 * t) =
      (c * P) ^ (20 * t) := by
    rw [← Real.rpow_add (mul_pos hc0 hP0), ← Real.rpow_add (mul_pos hc0 hP0)]
    congr 1
    ring
  rw [Real.rpow_add hJ0, ← Real.sqrt_eq_rpow J]
  calc
    _ ≤ (c * P) ^ (6 * t) * (Real.sqrt J * Y ^ (20 * t)) *
        (c * P) ^ (7 * t) * (c * P) ^ (7 * t) := by gcongr
    _ = ((c * P) ^ (6 * t) * (c * P) ^ (7 * t) * (c * P) ^ (7 * t)) *
        Y ^ (20 * t) * Real.sqrt J := by ring
    _ = (c * Y * P) ^ (20 * t) * Real.sqrt J := by
      rw [hpower, ← Real.mul_rpow (mul_pos hc0 hP0).le hY0.le]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hcommon hbudget) (Real.sqrt_nonneg J)

/-- The exact lf:small-g two powers for every actual signed series,
with an arbitrary positive epsilon and the full range 1<=J<=Y. -/
theorem smallGSignedBlock_height_bound
    (hMS : DirichletMeanSquareInput) (hLS : GallagherHybridLargeSieveInput)
    {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ P Y J : ℝ, 1 ≤ P → 1 ≤ Y → 1 ≤ J → J ≤ Y →
      ∀ (c c₁ : ℕ) [NeZero c], c = (2 ^ 7 * 3 ^ 7) * c₁ → 0 < c₁ →
        (2 ^ 7 * 3 ^ 7).Coprime c₁ → Squarefree c₁ → 8 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (ε : ℤ) (neg : Bool), (ε = 1 ∨ ε = -1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b → (∀ r ∈ R, ‖b r‖ ≤ C_b) →
      let F := fun p => smallGSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P J G ε neg p R b
      let M := C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * Y * P) ^ η * Real.sqrt J *
        ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
          (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ))
      Summable (fun p : ℕ × ℕ => ‖F p‖) ∧
        (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖F p‖) ≤ M) ∧
        (∑' p : ℕ × ℕ, ‖F p‖) ≤ M ∧ ‖∑' p : ℕ × ℕ, F p‖ ≤ M := by
  let t := min (η / 20) (1 / 4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htmax : t ≤ 1 / 4 := min_le_right _ _
  have hbudget : 20 * t ≤ η := by have hh := min_le_left (η / 20) (1 / 4); dsimp only [t]; linarith
  obtain ⟨U, C₀, hC₀, hsum⟩ := smallGSignedBlock_essential_summation hMS hLS ht htmax
  refine ⟨U, 2 * C₀, by positivity, ?_⟩
  intro w P Y J hP hY hJ hJY c c₁ _ hc hc₁ hcop hsf hc8 G hG ε neg hε R hR b C_b hC_b hb
  dsimp only
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hc1 : (1 : ℝ) ≤ c := Nat.cast_le.mpr (NeZero.pos c)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hA : 0 < Y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hB : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  obtain ⟨hs, hf, ht', hn⟩ := hsum w P J ((c : ℝ) * P / Y ^ (1 / 3 : ℝ))
    ((c : ℝ) * P / Real.sqrt Y) hP hJ (by positivity) (by positivity)
    c c₁ hc hc₁ hcop hsf hc8 G hG ε neg hε R hR b C_b hC_b hb
  have hAeq : (c : ℝ) * P / ((c : ℝ) * P / Y ^ (1 / 3 : ℝ)) = Y ^ (1 / 3 : ℝ) := by
    field_simp [hc0.ne', hP0.ne', hA.ne']
  have hBeq : (c : ℝ) * P / ((c : ℝ) * P / Real.sqrt Y) = Real.sqrt Y := by
    field_simp [hc0.ne', hP0.ne', hB.ne']
  simp only [hAeq, hBeq] at hs hf ht' hn
  have hloss := smallG_height_small_power_le hc1 hP hY hJ hJY ht.le hbudget
  have hbase := smallG_height_baseline_eq hc0 hP0 hY0
  have hseven : (c : ℝ) ^ 6 * P ^ 2 / Y ^ (17 / 12 : ℝ) ≤
      (c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (by decide : 6 ≤ 7)) (sq_nonneg P))
      (Real.rpow_nonneg hY0.le _)
  have hbaseLe :
      2 * ((c : ℝ) ^ 6 * P ^ 2 / Y ^ (17 / 12 : ℝ)) +
        (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ) ≤
      2 * ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
        (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ)) := by
    have hpos : 0 ≤ (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ) := by positivity
    linarith
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hfinal := mul_le_mul_of_nonneg_left
    (mul_le_mul hloss hbaseLe (by positivity) (by positivity))
    (show 0 ≤ C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w by positivity)
  rw [hbase] at hf ht' hn
  have hfinal' :
      C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * P) ^ (6 * t) * J ^ (1 / 2 + 20 * t) *
        ((c : ℝ) * P / Y ^ (1 / 3 : ℝ)) ^ (7 * t) * ((c : ℝ) * P / Real.sqrt Y) ^ (7 * t) *
        (2 * ((c : ℝ) ^ 6 * P ^ 2 / Y ^ (17 / 12 : ℝ)) +
          (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ)) ≤
      (2 * C₀) * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * Y * P) ^ η * Real.sqrt J *
        ((c : ℝ) ^ 7 * P ^ 2 / Y ^ (17 / 12 : ℝ) +
          (c : ℝ) ^ 3 * Real.sqrt P / Y ^ (5 / 12 : ℝ)) := by
    convert hfinal using 1 <;> ring
  exact ⟨hs, fun S => (hf S).trans hfinal', ht'.trans hfinal', hn.trans hfinal'⟩

#print axioms smallG_height_baseline_eq
#print axioms smallG_height_small_power_le
#print axioms smallGSignedBlock_height_bound

end EllipticFirstMoment.RawJoint
