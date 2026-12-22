import EllipticFirstMoment.FunctionalConductorArithmetic

/-!
# The conductor-squareclass tail for the fixed functional-equation modulus

Static draft, not compiled or imported by the root target.
The only external input is the named classical conductor-arithmetic boundary.
The counting estimate itself uses the proved square-divisor tail. Bounded
thresholds are handled by actual integer-box counts, including zero rows.
-/

namespace EllipticFirstMoment

theorem integer_pair_box_card_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (s : Finset (ℤ × ℤ)) (ha : ∀ ab ∈ s, |(ab.1 : ℝ)| ≤ A)
    (hb : ∀ ab ∈ s, |(ab.2 : ℝ)| ≤ B) :
    (s.card : ℝ) ≤ (2 * A + 1) * (2 * B + 1) := by
  classical
  have hsub : s ⊆ (s.image Prod.fst).product (s.image Prod.snd) := by
    intro ab hab
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨ab, hab, rfl⟩,
      Finset.mem_image.mpr ⟨ab, hab, rfl⟩⟩
  have hca := integer_box_card_le hA (s.image Prod.fst) (by
    intro a ha'
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp ha'
    exact ha ab hab)
  have hcb := integer_box_card_le hB (s.image Prod.snd) (by
    intro b hb'
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hb'
    exact hb ab hab)
  calc
    (s.card : ℝ) ≤ ((s.image Prod.fst).card : ℝ) * ((s.image Prod.snd).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
    _ ≤ (2 * A + 1) * (2 * B + 1) :=
      mul_le_mul hca hcb (Nat.cast_nonneg _) (by positivity)

theorem normalized_integer_pair_box_card_le {Y : ℝ} (hY : 1 ≤ Y)
    (s : Finset (ℤ × ℤ)) (ha : ∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ Y)
    (hb : ∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt Y) :
    (s.card : ℝ) ≤ 9 * Y ^ (5 / 6 : ℝ) := by
  have hYpos : 0 < Y := by linarith
  let A : ℝ := Y ^ (1 / 3 : ℝ)
  have hA : 1 ≤ A := Real.one_le_rpow hY (by norm_num)
  have hApos : 0 < A := by linarith
  have hB : 1 ≤ Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow hY (by norm_num)
  have haA (ab : ℤ × ℤ) (hab : ab ∈ s) : |(ab.1 : ℝ)| ≤ A := by
    have hpow : |(ab.1 : ℝ)| ^ (3 : ℝ) = |(ab.1 : ℝ)| ^ (3 : ℕ) :=
      Real.rpow_natCast _ 3
    have h := (Real.le_rpow_inv_iff_of_pos (abs_nonneg (ab.1 : ℝ)) hYpos.le
      (by norm_num : (0 : ℝ) < 3)).mpr (by rw [hpow]; exact ha ab hab)
    simpa only [A, one_div] using h
  have hprod : A * Real.sqrt Y = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    dsimp [A]
    rw [← Real.rpow_add hYpos]
    norm_num
  calc
    (s.card : ℝ) ≤ (2 * A + 1) * (2 * Real.sqrt Y + 1) :=
      integer_pair_box_card_le (by linarith) (Real.sqrt_nonneg Y) s haA hb
    _ ≤ (3 * A) * (3 * Real.sqrt Y) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 9 * Y ^ (5 / 6 : ℝ) := by rw [← hprod]; ring

theorem tail_conductor_squareclass_bound
    (input : EllipticArithmeticConductorInput) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ Y) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt Y) →
      (∀ ab ∈ s, T < (conductorSquarefreePart (⟨ab.1, ab.2⟩ : ShortModel) : ℝ)) →
      (s.card : ℝ) ≤ C * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
  obtain ⟨C₀, hC₀, htail⟩ := tail_square_divisor_bound hη
  refine ⟨6 * C₀ + 54, by positivity, ?_⟩
  intro Y hY T hT s hF ha hb hR
  have hYpos : 0 < Y := by linarith
  have hTpos : 0 < T := by linarith
  have hmain : 0 ≤ Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ) := by positivity
  by_cases hT6 : 6 ≤ T
  · have hc := htail Y hY (T / 6) (by linarith) s hF ha hb (by
      intro ab hab
      apply exists_squarefree_divisor_of_large_conductorSquareclass input
        (⟨ab.1, ab.2⟩ : ShortModel)
      · exact mul_ne_zero (by norm_num) (hF ab hab)
      · exact hR ab hab)
    have hdiv : Y ^ (5 / 6 : ℝ) / (T / 6) = 6 * (Y ^ (5 / 6 : ℝ) / T) := by
      field_simp
    rw [hdiv] at hc
    calc
      (s.card : ℝ) ≤ C₀ * Y ^ η *
          (6 * (Y ^ (5 / 6 : ℝ) / T) + Y ^ (2 / 3 : ℝ)) := hc
      _ ≤ C₀ * Y ^ η *
          (6 * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [Real.rpow_nonneg hYpos.le (2 / 3 : ℝ)]
      _ = (6 * C₀) * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by ring
      _ ≤ (6 * C₀ + 54) * Y ^ η *
          (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hmain
  · have hT6' : T ≤ 6 := le_of_lt (lt_of_not_ge hT6)
    have hc := normalized_integer_pair_box_card_le hY s ha hb
    have hdiv : Y ^ (5 / 6 : ℝ) / 6 ≤ Y ^ (5 / 6 : ℝ) / T :=
      div_le_div_of_nonneg_left (by positivity) hTpos hT6'
    have hη1 : 1 ≤ Y ^ η := Real.one_le_rpow hY hη.le
    calc
      (s.card : ℝ) ≤ 9 * Y ^ (5 / 6 : ℝ) := hc
      _ ≤ 54 * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
        nlinarith [Real.rpow_nonneg hYpos.le (2 / 3 : ℝ)]
      _ ≤ 54 * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hη1 hmain]
      _ ≤ (6 * C₀ + 54) * Y ^ η *
          (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hmain

/-- Fixed enlargement of the height box. The constant is chosen before
Y, T and the finite set, and may depend only on η and the fixed κ. -/
theorem tail_conductor_squareclass_scaled_bound
    (input : EllipticArithmeticConductorInput) {η : ℝ} (hη : 0 < η)
    (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ^ 3 ≤ κ * Y) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ Real.sqrt (κ * Y)) →
      (∀ ab ∈ s, T < (conductorSquarefreePart (⟨ab.1, ab.2⟩ : ShortModel) : ℝ)) →
      (s.card : ℝ) ≤ C * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
  obtain ⟨C₀, hC₀, htail⟩ := tail_conductor_squareclass_bound input hη
  have hκpos : 0 < κ := by linarith
  refine ⟨C₀ * κ ^ η * κ ^ (5 / 6 : ℝ), by positivity, ?_⟩
  intro Y hY T hT s hF ha hb hR
  have hYpos : 0 < Y := by linarith
  have hκY : 1 ≤ κ * Y := one_le_mul_of_one_le_of_one_le hκ hY
  have hc := htail (κ * Y) hκY T hT s hF ha hb hR
  have hκpow : κ ^ (2 / 3 : ℝ) ≤ κ ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hκ (by norm_num)
  rw [Real.mul_rpow hκpos.le hYpos.le, Real.mul_rpow hκpos.le hYpos.le,
    Real.mul_rpow hκpos.le hYpos.le] at hc
  calc
    (s.card : ℝ) ≤ C₀ * (κ ^ η * Y ^ η) *
        (κ ^ (5 / 6 : ℝ) * Y ^ (5 / 6 : ℝ) / T +
          κ ^ (2 / 3 : ℝ) * Y ^ (2 / 3 : ℝ)) := hc
    _ ≤ C₀ * (κ ^ η * Y ^ η) *
        (κ ^ (5 / 6 : ℝ) * Y ^ (5 / 6 : ℝ) / T +
          κ ^ (5 / 6 : ℝ) * Y ^ (2 / 3 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_right hκpow (Real.rpow_nonneg hYpos.le (2 / 3 : ℝ)))
    _ = (C₀ * κ ^ η * κ ^ (5 / 6 : ℝ)) * Y ^ η *
        (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by ring

/-- The manuscript's fixed proportional boxes. Only the upper comparison
constants are needed; no primitivity condition is imposed. -/
theorem tail_conductor_squareclass_proportional_bound
    (input : EllipticArithmeticConductorInput) {η : ℝ} (hη : 0 < η)
    (cA cB : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∀ s : Finset (ℤ × ℤ),
      (∀ ab ∈ s, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0) →
      (∀ ab ∈ s, |(ab.1 : ℝ)| ≤ cA * Y ^ (1 / 3 : ℝ)) →
      (∀ ab ∈ s, |(ab.2 : ℝ)| ≤ cB * Real.sqrt Y) →
      (∀ ab ∈ s, T < (conductorSquarefreePart (⟨ab.1, ab.2⟩ : ShortModel) : ℝ)) →
      (s.card : ℝ) ≤ C * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
  let κ : ℝ := max 1 (max (cA ^ 3) (cB ^ 2))
  have hκ : 1 ≤ κ := le_max_left _ _
  have hκA : cA ^ 3 ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hκB : cB ^ 2 ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, htail⟩ := tail_conductor_squareclass_scaled_bound input hη κ hκ
  refine ⟨C, hC, ?_⟩
  intro Y hY T hT s hF ha hb hR
  have hYpos : 0 < Y := by linarith
  have hcube : (Y ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = Y := by
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (x := Y) (n := 3) hYpos.le (by decide))
  apply htail Y hY T hT s hF _ _ hR
  · intro ab hab
    calc
      |(ab.1 : ℝ)| ^ 3 ≤ (cA * Y ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (ha ab hab) 3
      _ = cA ^ 3 * Y := by rw [mul_pow, hcube]
      _ ≤ κ * Y := mul_le_mul_of_nonneg_right hκA hYpos.le
  · intro ab hab
    apply Real.le_sqrt_of_sq_le
    calc
      |(ab.2 : ℝ)| ^ 2 ≤ (cB * Real.sqrt Y) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hb ab hab) 2
      _ = cB ^ 2 * Y := by rw [mul_pow, Real.sq_sqrt hYpos.le]
      _ ≤ κ * Y := mul_le_mul_of_nonneg_right hκB hYpos.le

/-- The full finite set counted in the manuscript's conductor-squareclass
tail, using the conductor fixed by the actual functional equation. -/
noncomputable def conductorTailBox (A B T : ℝ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (-⌊A⌋) ⌊A⌋).product (Finset.Icc (-⌊B⌋) ⌊B⌋)).filter
    (fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧
      T < (conductorSquarefreePart (⟨ab.1, ab.2⟩ : ShortModel) : ℝ))

private theorem conductor_integer_centered_interval_iff (A : ℝ) (a : ℤ) :
    a ∈ Finset.Icc (-⌊A⌋) ⌊A⌋ ↔ |(a : ℝ)| ≤ A := by
  constructor
  · intro ha
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ha
    have hl' : -(⌊A⌋ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hl
    have hu' : (a : ℝ) ≤ (⌊A⌋ : ℝ) := by exact_mod_cast hu
    exact abs_le.mpr ⟨by linarith [Int.floor_le A], hu'.trans (Int.floor_le A)⟩
  · exact int_mem_centered_interval

theorem mem_conductorTailBox (A B T : ℝ) (ab : ℤ × ℤ) :
    ab ∈ conductorTailBox A B T ↔
      |(ab.1 : ℝ)| ≤ A ∧ |(ab.2 : ℝ)| ≤ B ∧
      4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧
      T < (conductorSquarefreePart (⟨ab.1, ab.2⟩ : ShortModel) : ℝ) := by
  classical
  simp only [conductorTailBox, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    conductor_integer_centered_interval_iff, and_assoc]

/-- The actual complete-box form of `tail:ratio`, with fixed upper
comparison constants and with all nonsingular, possibly nonprimitive models. -/
theorem tail_conductor_squareclass_box_bound
    (input : EllipticArithmeticConductorInput) {η : ℝ} (hη : 0 < η) (cA cB : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ((conductorTailBox (cA * Y ^ (1 / 3 : ℝ)) (cB * Real.sqrt Y) T).card : ℝ) ≤
        C * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC, htail⟩ := tail_conductor_squareclass_proportional_bound input hη cA cB
  refine ⟨C, hC, ?_⟩
  intro Y hY T hT
  apply htail Y hY T hT (conductorTailBox _ _ _)
  · intro ab hab
    exact ((mem_conductorTailBox _ _ _ ab).mp hab).2.2.1
  · intro ab hab
    exact ((mem_conductorTailBox _ _ _ ab).mp hab).1
  · intro ab hab
    exact ((mem_conductorTailBox _ _ _ ab).mp hab).2.1
  · intro ab hab
    exact ((mem_conductorTailBox _ _ _ ab).mp hab).2.2.2

/-- The original `A,B` formulation of `tail:ratio`. Fixed upper comparison
constants suffice; the matching lower comparisons in `A ≍ Y^(1/3)` and
`B ≍ Y^(1/2)` are not needed for this upper bound. -/
theorem tail_conductor_squareclass_box_bound_of_le
    (input : EllipticArithmeticConductorInput) {η : ℝ} (hη : 0 < η) (cA cB : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∀ A B : ℝ, A ≤ cA * Y ^ (1 / 3 : ℝ) → B ≤ cB * Real.sqrt Y →
      ((conductorTailBox A B T).card : ℝ) ≤
        C * Y ^ η * (Y ^ (5 / 6 : ℝ) / T + Y ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC, htail⟩ := tail_conductor_squareclass_proportional_bound input hη cA cB
  refine ⟨C, hC, ?_⟩
  intro Y hY T hT A B hA hB
  apply htail Y hY T hT (conductorTailBox A B T)
  · intro ab hab
    exact ((mem_conductorTailBox A B T ab).mp hab).2.2.1
  · intro ab hab
    exact ((mem_conductorTailBox A B T ab).mp hab).1.trans hA
  · intro ab hab
    exact ((mem_conductorTailBox A B T ab).mp hab).2.1.trans hB
  · intro ab hab
    exact ((mem_conductorTailBox A B T ab).mp hab).2.2.2

end EllipticFirstMoment
