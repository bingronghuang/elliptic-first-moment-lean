import EllipticFirstMoment.RawLargeGSummation

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The manuscript large-g bound at the actual height lengths

The four central monomials pair into two copies of the two powers
in lf:large-g. All divisor-bounded coefficients, four signs, original
finite frequency supports and infinite H,K sums are retained.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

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

theorem rawLargeG_height_baseline_eq {c P Y : ℝ} (hc : 0 < c) (hP : 0 < P) (hY : 0 < Y) :
    Real.sqrt c * Real.sqrt (c * P / Y ^ (1 / 3 : ℝ)) * (c * P / Real.sqrt Y) ^ 2 / P +
      Real.sqrt (c * P / Y ^ (1 / 3 : ℝ)) * (c * P / Real.sqrt Y) / Real.sqrt P +
      (c * P / Y ^ (1 / 3 : ℝ)) ^ 2 * (c * P / Real.sqrt Y) / P ^ (3 / 2 : ℝ) +
      (c * P / Y ^ (1 / 3 : ℝ)) ^ 2 / (Real.sqrt c * P) =
      2 * (c ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) +
        c ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ)) := by
  have h₀ := monomial_height hc hP hY (1 / 2) (-1) (1 / 2) 2
  have h₁ := monomial_height hc hP hY 0 (-1 / 2) (1 / 2) 1
  have h₂ := monomial_height hc hP hY 0 (-(3 / 2)) 2 1
  have h₃ := monomial_height hc hP hY (-1 / 2) (-1) 2 0
  norm_num only [show (1 / 2 : ℝ) + 1 / 2 + 2 = 3 by norm_num,
    show (-1 : ℝ) + 1 / 2 + 2 = 3 / 2 by norm_num,
    show (1 / 2 : ℝ) / 3 + 2 / 2 = 7 / 6 by norm_num,
    show (0 : ℝ) + 1 / 2 + 1 = 3 / 2 by norm_num,
    show (-1 / 2 : ℝ) + 1 / 2 + 1 = 1 by norm_num,
    show (1 / 2 : ℝ) / 3 + 1 / 2 = 2 / 3 by norm_num,
    show (0 : ℝ) + 2 + 1 = 3 by norm_num,
    show (-(3 / 2 : ℝ)) + 2 + 1 = 3 / 2 by norm_num,
    show (2 : ℝ) / 3 + 1 / 2 = 7 / 6 by norm_num,
    show (-1 / 2 : ℝ) + 2 + 0 = 3 / 2 by norm_num,
    show (-1 : ℝ) + 2 + 0 = 1 by norm_num,
    show (2 : ℝ) / 3 + 0 / 2 = 2 / 3 by norm_num,
    Real.rpow_zero, Real.rpow_one, Real.rpow_two, Real.rpow_natCast, Real.rpow_ofNat, Real.rpow_neg_one,
    Real.rpow_neg hc.le, Real.rpow_neg hP.le, ← Real.sqrt_eq_rpow] at h₀ h₁ h₂ h₃
  have ht₀ : Real.sqrt c * Real.sqrt (c * P / Y ^ (1 / 3 : ℝ)) * (c * P / Real.sqrt Y) ^ 2 / P =
      c ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ) := by convert h₀ using 1 <;> ring
  have ht₁ : Real.sqrt (c * P / Y ^ (1 / 3 : ℝ)) * (c * P / Real.sqrt Y) / Real.sqrt P =
      c ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) := by convert h₁ using 1 <;> ring
  have ht₂ : (c * P / Y ^ (1 / 3 : ℝ)) ^ 2 * (c * P / Real.sqrt Y) / P ^ (3 / 2 : ℝ) =
      c ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ) := by convert h₂ using 1 <;> ring
  have ht₃ : (c * P / Y ^ (1 / 3 : ℝ)) ^ 2 / (Real.sqrt c * P) =
      c ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) := by convert h₃ using 1 <;> ring
  rw [ht₀, ht₁, ht₂, ht₃]
  ring

/-- The manuscript lf:large-g for the literal four-sign central series.
The only remaining analytic input is the cited Dirichlet mean square. -/
theorem rawLargeGFourSignedBlock_height_bound
    (hMS : DirichletMeanSquareInput) (c₀ : ℕ) (hc₀ : 0 < c₀) (divisorPower : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ P Y J : ℝ, 1 ≤ P → 1 ≤ Y → 0 < J →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ → c₀.Coprime c₁ → Squarefree c₁ →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ C_b : ℝ, 0 ≤ C_b →
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      let F := fun p => rawLargeGFourSignedBlock w (Y ^ (1 / 3 : ℝ)) (Real.sqrt Y) P J G p R b
      let M := C * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * Y * P) ^ η *
        ((c : ℝ) ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) +
          (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ)) / Real.sqrt J
      Summable (fun p : ℕ × ℕ => ‖F p‖) ∧
        (∀ S : Finset (ℕ × ℕ), (∑ p ∈ S, ‖F p‖) ≤ M) ∧
        (∑' p : ℕ × ℕ, ‖F p‖) ≤ M ∧ ‖∑' p : ℕ × ℕ, F p‖ ≤ M := by
  let t := min (η / 20) (1 / 4)
  have ht : 0 < t := (raw_dyadic_epsilon_budget hη).1
  have htmax : t ≤ 1 / 4 := (raw_dyadic_epsilon_budget hη).2.1
  obtain ⟨U, C₀, hC₀, hsum⟩ := rawLargeGFourSignedBlock_essential_summation hMS c₀ hc₀ divisorPower ht htmax
  refine ⟨U, 2 * C₀, by positivity, ?_⟩
  intro w P Y J hP hY hJ c c₁ _ hc hc₁ hcop hsf G hG R hR b C_b hC_b hb
  dsimp only
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hc1 : (1 : ℝ) ≤ c := Nat.cast_le.mpr (NeZero.pos c)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hA : 0 < Y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hB : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hA1 : 1 ≤ Y ^ (1 / 3 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hB1 : 1 ≤ Real.sqrt Y := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hY
  obtain ⟨hs, hf, ht', hn⟩ := hsum w P J ((c : ℝ) * P / Y ^ (1 / 3 : ℝ))
    ((c : ℝ) * P / Real.sqrt Y) hP hJ (by positivity) (by positivity)
    c c₁ hc hc₁ hcop hsf G hG R hR b C_b hC_b hb
  have hAeq : (c : ℝ) * P / ((c : ℝ) * P / Y ^ (1 / 3 : ℝ)) = Y ^ (1 / 3 : ℝ) := by
    field_simp [hc0.ne', hP0.ne', hA.ne']
  have hBeq : (c : ℝ) * P / ((c : ℝ) * P / Real.sqrt Y) = Real.sqrt Y := by
    field_simp [hc0.ne', hP0.ne', hB.ne']
  simp only [hAeq, hBeq] at hs hf ht' hn
  have hAB : Y ^ (1 / 3 : ℝ) * Real.sqrt Y ≤ Y := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    calc
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
      _ = Y := Real.rpow_one Y
  have hloss : (c : ℝ) ^ (5 * t) * P ^ t *
      ((c : ℝ) * P / Y ^ (1 / 3 : ℝ)) ^ (7 * t) * ((c : ℝ) * P / Real.sqrt Y) ^ (7 * t) ≤
      ((c : ℝ) * Y * P) ^ η := by
    refine (raw_dyadic_essential_small_power_le hc1 hP hA1 hB1 hη).trans ?_
    apply Real.rpow_le_rpow (by positivity) _ hη.le
    have hh := mul_le_mul_of_nonneg_left hAB (show 0 ≤ (c : ℝ) * P by positivity)
    convert hh using 1 <;> ring
  have hbase := rawLargeG_height_baseline_eq hc0 hP0 hY0
  rw [hbase] at hf ht' hn
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hm := mul_le_mul_of_nonneg_left hloss
    (show 0 ≤ (2 * C₀) * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
      ((c : ℝ) ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) +
        (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ)) / Real.sqrt J by positivity)
  have hfinal :
      C₀ * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        (c : ℝ) ^ (5 * t) * P ^ t *
        ((c : ℝ) * P / Y ^ (1 / 3 : ℝ)) ^ (7 * t) * ((c : ℝ) * P / Real.sqrt Y) ^ (7 * t) *
        (2 * ((c : ℝ) ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) +
          (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ))) / Real.sqrt J ≤
      (2 * C₀) * C_b * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
        ((c : ℝ) * Y * P) ^ η *
        ((c : ℝ) ^ (3 / 2 : ℝ) * P / Y ^ (2 / 3 : ℝ) +
          (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) / Y ^ (7 / 6 : ℝ)) / Real.sqrt J := by
    convert hm using 1 <;> ring
  exact ⟨hs, fun S => (hf S).trans hfinal, ht'.trans hfinal, hn.trans hfinal⟩

#print axioms rawLargeG_height_baseline_eq
#print axioms rawLargeGFourSignedBlock_height_bound

end EllipticFirstMoment
