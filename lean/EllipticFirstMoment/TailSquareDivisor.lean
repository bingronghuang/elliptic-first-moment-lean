import EllipticFirstMoment.TailLargeDivisor
import EllipticFirstMoment.TailSmallDivisor

namespace EllipticFirstMoment

/-- The zero first-coefficient row is counted separately; nonsingularity removes `b = 0`. -/
theorem tail_zero_a_card_le {B : ℝ} (hB : 0 ≤ B) (s : Finset (ℤ × ℤ))
    (ha : ∀ ab ∈ s, ab.1 = 0)
    (hF : ∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0)
    (hb : ∀ ab ∈ s, |(ab.2 : ℝ)| ≤ B) : (s.card : ℝ) ≤ 2 * B := by
  classical
  have hinj : Set.InjOn Prod.snd (↑s : Set (ℤ × ℤ)) := by
    intro ab hab cd hcd heq
    exact Prod.ext ((ha ab hab).trans (ha cd hcd).symm) heq
  have hc := integer_box_card_nonzero_le hB (s.image Prod.snd)
    (by
      intro b hb'
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hb'
      intro hb0
      exact hF ab hab (by simp [ha ab hab, hb0]))
    (by
      intro b hb'
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hb'
      exact hb ab hab)
  rwa [Finset.card_image_of_injOn hinj] at hc

/-- A finite union bound for the small square divisors of the actual cubic discriminant. -/
theorem tail_small_divisor_union_card_le (s : Finset (ℤ × ℤ)) (R : Finset ℕ) :
    (s.filter (fun ab => ∃ r ∈ R, (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2)).card ≤
      ∑ r ∈ R, (s.filter (fun ab => (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2)).card := by
  classical
  have hsub : s.filter (fun ab => ∃ r ∈ R, (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) ⊆
      R.biUnion (fun r => s.filter (fun ab => (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2)) := by
    intro ab hab
    obtain ⟨hs, r, hr, hdvd⟩ := Finset.mem_filter.mp hab
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hs, hdvd⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- The actual finite-set split at `Z`.  It also covers `T ≥ Z`, when the small-divisor set is empty. -/
theorem tail_nonzero_a_square_divisor_split {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ A T Z : ℝ,
      0 ≤ A → 1 ≤ T → 0 < Z → Z ≤ Y → ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, ab.1 ≠ 0) →
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ≤ A) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ Y) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt Y) →
      (∀ ab ∈ s, ∃ r : ℕ, T < (r : ℝ) ∧ Squarefree r ∧ r.Coprime 6 ∧
        (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) →
      (s.card : ℝ) ≤ C * Y ^ η * (A * Real.sqrt Y / T + A * Z + A * (Y / Z ^ 2)) := by
  classical
  obtain ⟨Cs, hCs, hsmall⟩ := tail_small_divisor_sum_le hη
  obtain ⟨Cl, hCl, hlarge⟩ := tail_large_square_divisor_bound hη
  refine ⟨Cs + Cl, by positivity, ?_⟩
  intro Y hY A T Z hA hT hZ hZY s ha0 hF0 haA haY hb htail
  let R := (Finset.Icc 1 ⌊Z⌋₊).filter (fun r : ℕ => T < (r : ℝ) ∧ Squarefree r ∧ r.Coprime 6)
  let P : ℤ × ℤ → Prop := fun ab => ∃ r ∈ R, (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2
  have hR (r : ℕ) (hr : r ∈ R) :
      T < (r : ℝ) ∧ (r : ℝ) ≤ Z ∧ Squarefree r ∧ r.Coprime 6 := by
    obtain ⟨hi, ht, hs, hc⟩ := Finset.mem_filter.mp hr
    exact ⟨ht, (Nat.le_floor_iff hZ.le).mp (Finset.mem_Icc.mp hi).2, hs, hc⟩
  have hs : ((s.filter P).card : ℝ) ≤ Cs * Y ^ η * (A * Real.sqrt Y / T + A * Z) := by
    have hu : ((s.filter P).card : ℝ) ≤
        ∑ r ∈ R, ((s.filter (fun ab => (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2)).card : ℝ) := by
      exact_mod_cast tail_small_divisor_union_card_le s R
    exact hu.trans (hsmall Y hY A (Real.sqrt Y) T Z hA (Real.sqrt_nonneg Y)
      hT hZ.le hZY R hR s ha0 haA hb)
  have hl : ((s.filter (fun ab => ¬ P ab)).card : ℝ) ≤ Cl * A * (Y / Z ^ 2) * Y ^ η := by
    apply hlarge Y hY A hA Z hZ (s.filter (fun ab => ¬ P ab))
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
            (Nat.le_floor_iff hZ.le).mpr (le_of_not_gt h)⟩, hrT, hrs, hr6⟩
        exact hnot ⟨r, hrR, hdvd⟩
      exact ⟨(r : ℤ), by exact_mod_cast hrZ, hdvd⟩
  have hsplit : (s.card : ℝ) = ((s.filter P).card : ℝ) + ((s.filter (fun ab => ¬ P ab)).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s) P).symm
  rw [hsplit]
  calc
    ((s.filter P).card : ℝ) + ((s.filter (fun ab => ¬ P ab)).card : ℝ) ≤
        Cs * Y ^ η * (A * Real.sqrt Y / T + A * Z) + Cl * A * (Y / Z ^ 2) * Y ^ η :=
      add_le_add hs hl
    _ ≤ (Cs + Cl) * Y ^ η * (A * Real.sqrt Y / T + A * Z + A * (Y / Z ^ 2)) := by
      have h₁ : 0 ≤ Cs * Y ^ η * (A * (Y / Z ^ 2)) := by positivity
      have h₂ : 0 ≤ Cl * Y ^ η * (A * Real.sqrt Y / T + A * Z) := by positivity
      nlinarith

/-- The square-divisor tail in the normalized coefficient box.  It counts
actual nonsingular integer pairs and makes no primitivity assumption. -/
theorem tail_square_divisor_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ Y) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt Y) →
      (∀ ab ∈ s, ∃ r : ℕ, T < (r : ℝ) ∧ Squarefree r ∧ r.Coprime 6 ∧
        (r : ℤ) ^ 2 ∣ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) →
      (s.card : ℝ) ≤ C * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hsplit⟩ := tail_nonzero_a_square_divisor_split hη
  refine ⟨2 * C₀ + 2, by positivity, ?_⟩
  intro Y hY T hT s hF0 ha hb htail
  have hYpos : 0 < Y := by linarith
  have hTpos : 0 < T := by linarith
  let Z : ℝ := Y ^ (1 / 3 : ℝ)
  have hZpos : 0 < Z := Real.rpow_pos_of_pos hYpos _
  have hZY : Z ≤ Y := Real.rpow_le_self_of_one_le hY (by norm_num)
  have haZ (ab : ℤ × ℤ) (hab : ab ∈ s) : |(ab.1 : ℝ)| ≤ Z := by
    have hpow : |(ab.1 : ℝ)| ^ (3 : ℝ) = |(ab.1 : ℝ)| ^ (3 : ℕ) := Real.rpow_natCast _ 3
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
  have hnonzero := hsplit Y hY Z T Z hZpos.le hT hZpos hZY
    (s.filter (fun ab => ab.1 ≠ 0))
    (fun _ hab => (Finset.mem_filter.mp hab).2)
    (fun ab hab => hF0 ab (Finset.mem_filter.mp hab).1)
    (fun ab hab => haZ ab (Finset.mem_filter.mp hab).1)
    (fun ab hab => ha ab (Finset.mem_filter.mp hab).1)
    (fun ab hab => hb ab (Finset.mem_filter.mp hab).1)
    (fun ab hab => htail ab (Finset.mem_filter.mp hab).1)
  rw [hprod, hratio, ← pow_two Z, hZsq] at hnonzero
  have hzero := tail_zero_a_card_le (Real.sqrt_nonneg Y)
    (s.filter (fun ab => ab.1 = 0))
    (fun _ hab => (Finset.mem_filter.mp hab).2)
    (fun ab hab => hF0 ab (Finset.mem_filter.mp hab).1)
    (fun ab hab => hb ab (Finset.mem_filter.mp hab).1)
  have hYη : 1 ≤ Y ^ η := Real.one_le_rpow hY hη.le
  have hsqrt : Real.sqrt Y ≤ Y ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hmain : 0 ≤ Y ^ (5 / 6 : ℝ) / T := by positivity
  have hrow : 2 * Real.sqrt Y ≤
      2 * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
    have hle : Real.sqrt Y ≤ Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hYη
      (show 0 ≤ Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ) by positivity)
    nlinarith
  have hrest : ((s.filter (fun ab => ab.1 ≠ 0)).card : ℝ) ≤
      (2 * C₀) * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
    have hCpos : 0 ≤ C₀ * Y ^ η := by positivity
    have hle : Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ) + Y ^ (2 / 3 : ℝ) ≤
        2 * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by linarith
    have h := hnonzero.trans (mul_le_mul_of_nonneg_left hle hCpos)
    convert h using 1; ring
  have hcard : (s.card : ℝ) = ((s.filter (fun ab => ab.1 = 0)).card : ℝ) +
      ((s.filter (fun ab => ab.1 ≠ 0)).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s) (fun ab => ab.1 = 0)).symm
  rw [hcard]
  have h := add_le_add (hzero.trans hrow) hrest
  convert h using 1; ring

end EllipticFirstMoment
