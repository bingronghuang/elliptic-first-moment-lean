import EllipticFirstMoment.LocalSecondMoment

/-!
# Exact local row identities

The quadratic-character identities and the row computation are proved for
finite fields, using explicit changes of variables and finite counting.
-/

namespace EllipticFirstMoment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_square_eq_indicator (hF : ringChar F ≠ 2) (t : F) :
    (∑ x : F, if x ^ 2 = t then (1 : ℤ) else 0) = quadraticChar F t + 1 := by
  simpa using quadraticChar_card_sqrts hF t

omit [Fintype F] [DecidableEq F] in
/-- The invertible linear change from a difference of squares to a product. -/
def differenceSquaresEquiv (h2 : (2 : F) ≠ 0) : (F × F) ≃ (F × F) where
  toFun xy := (xy.1 - xy.2, xy.1 + xy.2)
  invFun uv := ((uv.1 + uv.2) / 2, (uv.2 - uv.1) / 2)
  left_inv xy := by rcases xy with ⟨x,y⟩; dsimp; ext <;> field_simp <;> ring
  right_inv uv := by rcases uv with ⟨u,v⟩; dsimp; ext <;> field_simp <;> ring

theorem sum_product_eq_indicator (k : F) :
    (∑ u : F, ∑ v : F, if u * v = k then (1 : ℤ) else 0) =
      Fintype.card F + (if k = 0 then (Fintype.card F : ℤ) else 0) - 1 := by
  have h (u : F) : (∑ v : F, if u * v = k then (1 : ℤ) else 0) =
      1 + if u = 0 then (if k = 0 then (Fintype.card F : ℤ) else 0) - 1 else 0 := by
    by_cases hu : u = 0
    · by_cases hk : k = 0 <;> simp [hu, hk, eq_comm]
    · simp only [hu, ite_false, add_zero]
      calc
        _ = ∑ v : F, if v = k then (1 : ℤ) else 0 :=
          Equiv.sum_comp (Equiv.mulLeft₀ u hu) (fun v => if v = k then (1 : ℤ) else 0)
        _ = 1 := by simp
  simp_rw [h]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem sum_difference_squares_indicator (h2 : (2 : F) ≠ 0) (k : F) :
    (∑ x : F, ∑ y : F, if x ^ 2 - y ^ 2 = k then (1 : ℤ) else 0) =
      Fintype.card F + (if k = 0 then (Fintype.card F : ℤ) else 0) - 1 := by
  have h (x y : F) : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
  have hs := Equiv.sum_comp (differenceSquaresEquiv h2)
    (fun uv : F × F => if uv.1 * uv.2 = k then (1 : ℤ) else 0)
  change (∑ xy : F × F, if (xy.1 - xy.2) * (xy.1 + xy.2) = k then (1 : ℤ) else 0) = _ at hs
  simp only [h, Fintype.sum_prod_type] at hs
  exact hs.trans (sum_product_eq_indicator k)

/-- The elementary quadratic character sum, with its exceptional zero parameter. -/
theorem sum_quadraticChar_sq_sub (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0) (k : F) :
    (∑ x : F, quadraticChar F (x ^ 2 - k)) =
      (if k = 0 then (Fintype.card F : ℤ) else 0) - 1 := by
  have hroot (x : F) : (∑ y : F, if x ^ 2 - y ^ 2 = k then (1 : ℤ) else 0) =
      quadraticChar F (x ^ 2 - k) + 1 := by
    have heq (y : F) : x ^ 2 - y ^ 2 = k ↔ y ^ 2 = x ^ 2 - k := by
      constructor <;> intro h <;> linear_combination -h
    simp_rw [heq]
    simpa using quadraticChar_card_sqrts hF (x ^ 2 - k)
  have hc := sum_difference_squares_indicator h2 k
  simp_rw [hroot] at hc
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hc
  omega

/-- A scaled quadratic polynomial has the same exceptional-parameter character sum. -/
theorem sum_quadraticChar_mul_sq_add (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0)
    (c t : F) (hc : c ≠ 0) :
    (∑ x : F, quadraticChar F (c * x ^ 2 + t)) =
      quadraticChar F c * ((if t = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
  have heq (x : F) : c * x ^ 2 + t = c * (x ^ 2 - (-t / c)) := by
    field_simp
    ring
  simp_rw [heq, map_mul]
  rw [← Finset.mul_sum, sum_quadraticChar_sq_sub hF h2]
  simp only [div_eq_zero_iff, neg_eq_zero, hc, or_false]

/-- The exact b-row of the discriminant character in `cov:discriminant-average`. -/
theorem sum_discriminantChar_right (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (a : F) :
    (∑ b : F, quadraticChar F (4 * a ^ 3 + 27 * b ^ 2)) =
      quadraticChar F (27 : F) * ((if a = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
  have h27 : (27 : F) ≠ 0 := by
    have heq : (27 : F) = 3 ^ 3 := by ring
    rw [heq]
    exact pow_ne_zero _ h3
  have h4 : (4 : F) ≠ 0 := by
    have heq : (4 : F) = 2 ^ 2 := by ring
    rw [heq]
    exact pow_ne_zero _ h2
  have hs := sum_quadraticChar_mul_sq_add hF h2 (27 : F) (4 * a ^ 3) h27
  simpa only [add_comm (4 * a ^ 3), mul_eq_zero, h4, false_or,
    pow_eq_zero_iff (by omega : 3 ≠ 0)] using hs

/-- The complete discriminant-character average vanishes for every characteristic > 3. -/
theorem sum_discriminantChar (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) :
    (∑ a : F, ∑ b : F, quadraticChar F (4 * a ^ 3 + 27 * b ^ 2)) = 0 := by
  simp_rw [sum_discriminantChar_right hF h2 h3]
  rw [← Finset.mul_sum]
  simp [Finset.sum_sub_distrib]

/-- Complete shifted quadratic-character correlation, including the diagonal. -/
theorem sum_quadraticChar_shift_mul (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0)
    (u v : F) :
    (∑ b : F, quadraticChar F (b + u) * quadraticChar F (b + v)) =
      (if u = v then (Fintype.card F : ℤ) else 0) - 1 := by
  have h4 : quadraticChar F (4 : F) = 1 := by
    have heq : (4 : F) = 2 ^ 2 := by ring
    rw [heq]
    exact quadraticChar_sq_one' h2
  have hpoint (b : F) : quadraticChar F (b + u) * quadraticChar F (b + v) =
      quadraticChar F ((2 * b + (u + v)) ^ 2 - (u - v) ^ 2) := by
    have heq : (2 * b + (u + v)) ^ 2 - (u - v) ^ 2 =
        4 * ((b + u) * (b + v)) := by ring
    rw [heq, map_mul, map_mul, h4, one_mul]
  simp_rw [hpoint]
  calc
    _ = ∑ x : F, quadraticChar F (x ^ 2 - (u - v) ^ 2) :=
      Equiv.sum_comp ((Equiv.mulLeft₀ (2 : F) h2).trans (Equiv.addRight (u + v)))
        (fun x => quadraticChar F (x ^ 2 - (u - v) ^ 2))
    _ = _ := by
      rw [sum_quadraticChar_sq_sub hF h2]
      simp only [sq_eq_zero_iff, sub_eq_zero]

/-- The three finite counts used in the manuscript's row calculation. -/
def cubicCollisionCount (a : F) : ℤ :=
  ∑ x : F, ∑ y : F, if x ^ 3 + a * x = y ^ 3 + a * y then 1 else 0

def cubicConicCount (a : F) : ℤ :=
  ∑ x : F, ∑ y : F, if x ^ 2 + x * y + y ^ 2 = -a then 1 else 0

def cubicCriticalCount (a : F) : ℤ :=
  ∑ x : F, if a = -3 * x ^ 2 then 1 else 0

theorem cubicTrace_row_second (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0) (a : F) :
    (∑ b : F, cubicTrace a b ^ 2) =
      Fintype.card F * cubicCollisionCount a - (Fintype.card F : ℤ) ^ 2 := by
  have hexpand (b : F) : cubicTrace a b ^ 2 =
      ∑ xy : F × F, quadraticChar F (xy.1 ^ 3 + a * xy.1 + b) *
        quadraticChar F (xy.2 ^ 3 + a * xy.2 + b) := by
    simp only [cubicTrace, pow_two, neg_mul_neg, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    exact mul_comm _ _
  have hpair (xy : F × F) :
      (∑ b : F, quadraticChar F (xy.1 ^ 3 + a * xy.1 + b) *
        quadraticChar F (xy.2 ^ 3 + a * xy.2 + b)) =
      (Fintype.card F : ℤ) *
        (if xy.1 ^ 3 + a * xy.1 = xy.2 ^ 3 + a * xy.2 then 1 else 0) - 1 := by
    have hswap (b : F) :
        quadraticChar F (xy.1 ^ 3 + a * xy.1 + b) *
          quadraticChar F (xy.2 ^ 3 + a * xy.2 + b) =
        quadraticChar F (b + (xy.1 ^ 3 + a * xy.1)) *
          quadraticChar F (b + (xy.2 ^ 3 + a * xy.2)) := by
      rw [add_comm (xy.1 ^ 3 + a * xy.1) b, add_comm (xy.2 ^ 3 + a * xy.2) b]
    simp_rw [hswap]
    rw [sum_quadraticChar_shift_mul hF h2]
    split_ifs <;> ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  simp only [hpair, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one,
    Nat.cast_mul, Fintype.sum_prod_type, cubicCollisionCount, pow_two]

theorem cubicConicCount_eq (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (a : F) :
    cubicConicCount a = Fintype.card F +
      quadraticChar F (-3 : F) * ((if a = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
  have h4 : (4 : F) ≠ 0 := by
    have heq : (4 : F) = 2 ^ 2 := by ring
    rw [heq]
    exact pow_ne_zero _ h2
  have heq (x y : F) : x ^ 2 + x * y + y ^ 2 = -a ↔
      (2 * x + y) ^ 2 = -3 * y ^ 2 - 4 * a := by
    constructor
    · intro h; linear_combination 4 * h
    · intro h
      apply mul_left_cancel₀ h4
      linear_combination h
  have hrow (y : F) : (∑ x : F, if x ^ 2 + x * y + y ^ 2 = -a then (1 : ℤ) else 0) =
      quadraticChar F (-3 * y ^ 2 - 4 * a) + 1 := by
    simp_rw [heq]
    calc
      _ = ∑ z : F, if z ^ 2 = -3 * y ^ 2 - 4 * a then (1 : ℤ) else 0 :=
        Equiv.sum_comp ((Equiv.mulLeft₀ (2 : F) h2).trans (Equiv.addRight y))
          (fun z => if z ^ 2 = -3 * y ^ 2 - 4 * a then (1 : ℤ) else 0)
      _ = _ := sum_square_eq_indicator hF _
  unfold cubicConicCount
  rw [Finset.sum_comm]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  have hs := sum_quadraticChar_mul_sq_add hF h2 (-3 : F) (-4 * a) (neg_ne_zero.mpr h3)
  have hsum : (∑ y : F, quadraticChar F (-3 * y ^ 2 - 4 * a)) =
      quadraticChar F (-3 : F) * ((if a = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
    simpa only [sub_eq_add_neg, neg_mul, neg_eq_zero, mul_eq_zero, h4,
      false_or] using hs
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

omit [Fintype F] [DecidableEq F] in
theorem cubic_collision_iff (a x y : F) :
    x ^ 3 + a * x = y ^ 3 + a * y ↔
      x = y ∨ x ^ 2 + x * y + y ^ 2 = -a := by
  have heq : x ^ 3 + a * x - (y ^ 3 + a * y) =
      (x - y) * (x ^ 2 + x * y + y ^ 2 + a) := by ring
  rw [← sub_eq_zero, heq, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem cubicCollisionCount_eq (a : F) :
    cubicCollisionCount a = Fintype.card F + cubicConicCount a - cubicCriticalCount a := by
  have hpoint (x y : F) :
      (if x ^ 3 + a * x = y ^ 3 + a * y then (1 : ℤ) else 0) =
      (if x = y then 1 else 0) +
        (if x ^ 2 + x * y + y ^ 2 = -a then 1 else 0) -
        (if x = y then (if a = -3 * x ^ 2 then 1 else 0) else 0) := by
    simp only [cubic_collision_iff]
    by_cases hxy : x = y
    · subst y
      have heq : x ^ 2 + x * x + x ^ 2 = -a ↔ a = -3 * x ^ 2 := by
        constructor <;> intro h <;> linear_combination h
      simp only [heq, true_or, ite_true]
      ring
    · simp [hxy]
  unfold cubicCollisionCount
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rfl

theorem singular_short_indicator (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b : F) :
    (if 4 * a ^ 3 + 27 * b ^ 2 = 0 then (1 : ℤ) else 0) =
      ∑ r : F, if a = -3 * r ^ 2 ∧ b = 2 * r ^ 3 then 1 else 0 := by
  by_cases hd : 4 * a ^ 3 + 27 * b ^ 2 = 0
  · obtain ⟨r, ha, hb⟩ := (singular_short_iff h2 h3 a b).mp hd
    simp only [hd, ite_true]
    symm
    rw [Finset.sum_eq_single r]
    · simp only [ha, hb, and_self, ite_true]
    · intro s _ hsr
      have hs : ¬(a = -3 * s ^ 2 ∧ b = 2 * s ^ 3) := by
        rintro ⟨has, hbs⟩
        apply hsr
        exact singular_short_parameter_injective h2 h3
          (Prod.ext (has.symm.trans ha) (hbs.symm.trans hb))
      simp only [hs, ite_false]
    · intro hnot
      exact (hnot (Finset.mem_univ r)).elim
  · simp only [hd, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hr : ¬(a = -3 * r ^ 2 ∧ b = 2 * r ^ 3) := by
      intro h
      exact hd ((singular_short_iff h2 h3 a b).mpr ⟨r, h⟩)
    simp only [hr, ite_false]

theorem cubicGood_row (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a : F) :
    (∑ b : F, cubicGood a b) = Fintype.card F - cubicCriticalCount a := by
  have hpoint (b : F) : cubicGood a b =
      1 - if 4 * a ^ 3 + 27 * b ^ 2 = 0 then 1 else 0 := by
    by_cases hd : 4 * a ^ 3 + 27 * b ^ 2 = 0 <;> simp [cubicGood, hd]
  have hrow (r : F) :
      (∑ b : F, if a = -3 * r ^ 2 ∧ b = 2 * r ^ 3 then (1 : ℤ) else 0) =
      if a = -3 * r ^ 2 then 1 else 0 := by
    by_cases ha : a = -3 * r ^ 2
    · simp only [ha, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [ha, false_and, ite_false, Finset.sum_const_zero]
  simp_rw [hpoint, singular_short_indicator h2 h3]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    cubicCriticalCount]

/-- The unnormalized integer version of the exact row identity `lf:row-identity`. -/
theorem cubicLocalCoeff_two_row (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (a : F) :
    (∑ b : F, cubicLocalCoeff a b 2) =
      Fintype.card F * quadraticChar F (-3 : F) *
        ((if a = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
  have hpoint (b : F) : cubicLocalCoeff a b 2 =
      cubicTrace a b ^ 2 - Fintype.card F * cubicGood a b := by
    simp [cubicLocalCoeff, localCoeff, pow_two]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, cubicTrace_row_second hF h2, ← Finset.mul_sum,
    cubicGood_row h2 h3, cubicCollisionCount_eq, cubicConicCount_eq hF h2 h3]
  ring

/-- The normalized row identity in the manuscript, valid over every finite field
of characteristic different from 2 and 3. -/
theorem normalizedCubicLocalCoeff_two_row (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (a : F) :
    (∑ b : F, (cubicLocalCoeff a b 2 : ℝ) / Fintype.card F) =
      (quadraticChar F (-3 : F) : ℝ) *
        ((if a = 0 then (Fintype.card F : ℝ) else 0) - 1) := by
  have hs : (∑ b : F, (cubicLocalCoeff a b 2 : ℝ)) =
      Fintype.card F * (quadraticChar F (-3 : F) : ℝ) *
        ((if a = 0 then (Fintype.card F : ℝ) else 0) - 1) := by
    exact_mod_cast cubicLocalCoeff_two_row hF h2 h3 a
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hs]
  field_simp

/-- The same vanishing for the actual short-equation discriminant `-16(4a³+27b²)`. -/
theorem sum_shortDiscriminantChar (hF : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) :
    (∑ a : F, ∑ b : F, quadraticChar F (-16 * (4 * a ^ 3 + 27 * b ^ 2))) = 0 := by
  simp_rw [map_mul, ← Finset.mul_sum]
  rw [sum_discriminantChar hF h2 h3, mul_zero]

end EllipticFirstMoment
