import EllipticFirstMoment.LogTailSmallDivisor
import EllipticFirstMoment.LogTailLargeDivisor
import EllipticFirstMoment.TailSquareDivisor

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace EllipticFirstMoment

open scoped BigOperators

theorem log_tail_nonzero_a_square_divisor_split (hdivisor : LogDivisorMeanInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ A T Z : ℝ,
      1 ≤ A → 1 ≤ T → 1 ≤ Z → ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, ab.1 ≠ 0) →
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ≤ A) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ Y) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt Y) →
      (∀ ab ∈ s, ∃ r : ℕ, T < (r : ℝ) ∧ Squarefree r ∧ r.Coprime 6 ∧
        (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) →
      (s.card : ℝ) ≤ C * (A * Real.sqrt Y / T * (1 + Real.log T) ^ 3 +
        A * Z * (1 + Real.log Z) ^ 3 +
        A * (Y / Z ^ 2) * (1 + Real.log A) ^ 3 * (1 + Real.log Y)) := by
  classical
  obtain ⟨Cs, hCs, hsmall⟩ := log_tail_small_divisor_sum_le hdivisor
  obtain ⟨Cl, hCl, hlarge⟩ := log_tail_large_square_divisor_bound hdivisor
  refine ⟨Cs + Cl, by positivity, ?_⟩
  intro Y hY A T Z hA hT hZ s ha0 hF0 haA haY hb htail
  have hZpos : 0 < Z := by linarith
  let R := (Finset.Icc 1 ⌊Z⌋₊).filter
    (fun r : ℕ => T < (r : ℝ) ∧ Squarefree r ∧ r.Coprime 6)
  let P : ℤ × ℤ → Prop := fun ab =>
    ∃ r ∈ R, (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2
  have hR (r : ℕ) (hr : r ∈ R) :
      T < (r : ℝ) ∧ (r : ℝ) ≤ Z ∧ Squarefree r ∧ r.Coprime 6 := by
    obtain ⟨hi, ht, hs, hc⟩ := Finset.mem_filter.mp hr
    exact ⟨ht, (Nat.le_floor_iff hZpos.le).mp (Finset.mem_Icc.mp hi).2, hs, hc⟩
  have hs : ((s.filter P).card : ℝ) ≤
      Cs * (A * Real.sqrt Y / T * (1 + Real.log T) ^ 3 +
        A * Z * (1 + Real.log Z) ^ 3) := by
    have hu : ((s.filter P).card : ℝ) ≤
        ∑ r ∈ R, ((s.filter (fun ab =>
          (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2)).card : ℝ) := by
      exact_mod_cast tail_small_divisor_union_card_le s R
    exact hu.trans (hsmall A (Real.sqrt Y) T Z (by linarith)
      (Real.sqrt_nonneg Y) hT hZ R hR s ha0 haA hb)
  have hl : ((s.filter (fun ab => ¬ P ab)).card : ℝ) ≤
      Cl * A * (Y / Z ^ 2) * (1 + Real.log A) ^ 3 * (1 + Real.log Y) := by
    apply hlarge Y hY A hA Z hZpos (s.filter (fun ab => ¬ P ab))
    · exact fun ab hab => ha0 ab (Finset.mem_filter.mp hab).1
    · exact fun ab hab => hF0 ab (Finset.mem_filter.mp hab).1
    · exact fun ab hab => haA ab (Finset.mem_filter.mp hab).1
    · exact fun ab hab => haY ab (Finset.mem_filter.mp hab).1
    · exact fun ab hab => hb ab (Finset.mem_filter.mp hab).1
    · intro ab hab
      obtain ⟨hab', hnot⟩ := Finset.mem_filter.mp hab
      obtain ⟨r, hrT, hrs, hr6, hdvd⟩ := htail ab hab'
      have hrZ : Z < (r : ℝ) := by
        by_contra h
        have hrR : r ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hrs.ne_zero,
            (Nat.le_floor_iff hZpos.le).mpr (le_of_not_gt h)⟩, hrT, hrs, hr6⟩
        exact hnot ⟨r, hrR, hdvd⟩
      exact ⟨(r : ℤ), by exact_mod_cast hrZ, hdvd⟩
  have hsplit : (s.card : ℝ) = ((s.filter P).card : ℝ) +
      ((s.filter (fun ab => ¬ P ab)).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s) P).symm
  rw [hsplit]
  have hlogA := Real.log_nonneg hA
  have hlogT := Real.log_nonneg hT
  have hlogZ := Real.log_nonneg hZ
  have hlogY := Real.log_nonneg hY
  have h₁ : 0 ≤ Cs * (A * (Y / Z ^ 2) *
      (1 + Real.log A) ^ 3 * (1 + Real.log Y)) := by positivity
  have h₂ : 0 ≤ Cl * (A * Real.sqrt Y / T * (1 + Real.log T) ^ 3 +
      A * Z * (1 + Real.log Z) ^ 3) := by positivity
  nlinarith [add_le_add hs hl]

/-- The new logarithmic square-divisor tail in the normalized height box,
including the zero first-coefficient row and every nonsingular pair. -/
theorem log_tail_square_divisor_bound (hdivisor : LogDivisorMeanInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ Y) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt Y) →
      (∀ ab ∈ s, ∃ r : ℕ, T < (r : ℝ) ∧ Squarefree r ∧ r.Coprime 6 ∧
        (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) →
      (s.card : ℝ) ≤ C * (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by
  classical
  obtain ⟨C₀, hC₀, hsplit⟩ := log_tail_nonzero_a_square_divisor_split hdivisor
  refine ⟨2 * C₀ + 2, by positivity, ?_⟩
  intro Y hY T hT s hF0 ha hb htail
  have hYpos : 0 < Y := by linarith
  let Z : ℝ := Y ^ (1 / 3 : ℝ)
  have hZ : 1 ≤ Z := Real.one_le_rpow hY (by norm_num)
  have hZpos : 0 < Z := by linarith
  have hZY : Z ≤ Y := Real.rpow_le_self_of_one_le hY (by norm_num)
  have haZ (ab : ℤ × ℤ) (hab : ab ∈ s) : |(ab.1 : ℝ)| ≤ Z := by
    have hpow : |(ab.1 : ℝ)| ^ (3 : ℝ) = |(ab.1 : ℝ)| ^ (3 : ℕ) :=
      Real.rpow_natCast _ 3
    have h := (Real.le_rpow_inv_iff_of_pos (abs_nonneg (ab.1 : ℝ)) hYpos.le
      (by norm_num : (0 : ℝ) < 3)).mpr (by rw [hpow]; exact ha ab hab)
    simpa only [Z, one_div] using h
  have hZcube : Z ^ 3 = Y := by
    simpa only [Z, one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (x := Y) (n := 3) hYpos.le (by decide))
  have hZsq : Z ^ 2 = Y ^ (2 / 3 : ℝ) := by
    have h := Real.rpow_mul_natCast hYpos.le (1 / 3 : ℝ) 2
    norm_num at h
    exact h.symm
  have hprod : Z * Real.sqrt Y = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    dsimp [Z]
    rw [← Real.rpow_add hYpos]
    norm_num
  have hratio : Z * (Y / Z ^ 2) = Y ^ (2 / 3 : ℝ) := by
    rw [← hZsq, ← hZcube]
    field_simp [hZpos.ne']
  have hnonzero := hsplit Y hY Z T Z hZ hT hZ
    (s.filter (fun ab => ab.1 ≠ 0))
    (fun _ hab => (Finset.mem_filter.mp hab).2)
    (fun ab hab => hF0 ab (Finset.mem_filter.mp hab).1)
    (fun ab hab => haZ ab (Finset.mem_filter.mp hab).1)
    (fun ab hab => ha ab (Finset.mem_filter.mp hab).1)
    (fun ab hab => hb ab (Finset.mem_filter.mp hab).1)
    (fun ab hab => htail ab (Finset.mem_filter.mp hab).1)
  rw [hprod, hratio, ← pow_two Z, hZsq] at hnonzero
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hlogZY : Real.log Z ≤ Real.log Y := Real.log_le_log hZpos hZY
  have hL3 : (1 + Real.log Z) ^ 3 ≤ (1 + Real.log Y) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hL4 : 1 ≤ (1 + Real.log Y) ^ 4 := one_le_pow₀ (by linarith)
  have hL34 : (1 + Real.log Y) ^ 3 ≤ (1 + Real.log Y) ^ 4 := by
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + Real.log Y by linarith)
      (show 0 ≤ (1 + Real.log Y) ^ 3 by positivity)
    nlinarith only [h]
  have hsmallLog : Y ^ (2 / 3 : ℝ) * (1 + Real.log Z) ^ 3 ≤
      Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4 :=
    mul_le_mul_of_nonneg_left (hL3.trans hL34) (by positivity)
  have hlargeLog : Y ^ (2 / 3 : ℝ) * (1 + Real.log Z) ^ 3 * (1 + Real.log Y) ≤
      Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL3 (show 0 ≤ Y ^ (2 / 3 : ℝ) by positivity))
      (show 0 ≤ 1 + Real.log Y by linarith)
    convert h using 1 <;> ring
  have hmain : 0 ≤ Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 := by
    have hlogT := Real.log_nonneg hT
    positivity
  have hrest : ((s.filter (fun ab => ab.1 ≠ 0)).card : ℝ) ≤
      (2 * C₀) * (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by
    have hbound := add_le_add
      (add_le_add (le_rfl (a := Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3)) hsmallLog)
      hlargeLog
    have h := hnonzero.trans (mul_le_mul_of_nonneg_left hbound hC₀.le)
    nlinarith
  have hzero := tail_zero_a_card_le (Real.sqrt_nonneg Y)
    (s.filter (fun ab => ab.1 = 0))
    (fun _ hab => (Finset.mem_filter.mp hab).2)
    (fun ab hab => hF0 ab (Finset.mem_filter.mp hab).1)
    (fun ab hab => hb ab (Finset.mem_filter.mp hab).1)
  have hsqrt : Real.sqrt Y ≤ Y ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hrow : ((s.filter (fun ab => ab.1 = 0)).card : ℝ) ≤
      2 * (Y ^ (5 / 6 : ℝ) / T * (1 + Real.log T) ^ 3 +
        Y ^ (2 / 3 : ℝ) * (1 + Real.log Y) ^ 4) := by
    have hm := mul_le_mul_of_nonneg_left hL4 (show 0 ≤ Y ^ (2 / 3 : ℝ) by positivity)
    nlinarith
  have hcard : (s.card : ℝ) = ((s.filter (fun ab => ab.1 = 0)).card : ℝ) +
      ((s.filter (fun ab => ab.1 ≠ 0)).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s) (fun ab => ab.1 = 0)).symm
  rw [hcard]
  have h := add_le_add hrow hrest
  convert h using 1 <;> ring

#print axioms log_tail_nonzero_a_square_divisor_split
#print axioms log_tail_square_divisor_bound

end EllipticFirstMoment
