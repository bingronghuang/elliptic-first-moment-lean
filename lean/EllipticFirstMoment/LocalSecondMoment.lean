import EllipticFirstMoment.LocalRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic

/-!
# Complete second moments of the cubic trace

These identities concern concrete finite-field character sums. In particular,
no estimate on elliptic curves or on analytic L-functions is an input.
-/

namespace EllipticFirstMoment

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_quadraticChar_sq :
    ∑ z : F, quadraticChar F z ^ 2 = (Fintype.card F : ℤ) - 1 := by
  have h (z : F) : quadraticChar F z ^ 2 = 1 - if z = 0 then 1 else 0 := by
    by_cases hz : z = 0
    · simp [hz]
    · simp only [hz, ite_false, sub_zero]
      exact quadraticChar_sq_one hz
  simp_rw [h]
  simp [Finset.sum_sub_distrib]

omit [Fintype F] [DecidableEq F] in
/-- Evaluation at two distinct x-coordinates is an affine bijection in `(a,b)`. -/
def cubicEvaluationEquiv (x y : F) (hxy : x ≠ y) : (F × F) ≃ (F × F) where
  toFun ab := (x ^ 3 + ab.1 * x + ab.2, y ^ 3 + ab.1 * y + ab.2)
  invFun uv :=
    let a := (uv.2 - uv.1 - y ^ 3 + x ^ 3) / (y - x)
    (a, uv.1 - x ^ 3 - a * x)
  left_inv ab := by
    have h : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    rcases ab with ⟨a, b⟩
    dsimp
    ext <;> field_simp <;> ring
  right_inv uv := by
    have h : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    rcases uv with ⟨u, v⟩
    dsimp
    ext <;> field_simp <;> ring

/-- Off the diagonal, the two cubic values become independent under the affine bijection. -/
theorem sum_cubic_values_mul_ne (hF : ringChar F ≠ 2) {x y : F} (hxy : x ≠ y) :
    ∑ ab : F × F,
      quadraticChar F (x ^ 3 + ab.1 * x + ab.2) *
        quadraticChar F (y ^ 3 + ab.1 * y + ab.2) = 0 := by
  calc
    _ = ∑ uv : F × F, quadraticChar F uv.1 * quadraticChar F uv.2 :=
      Equiv.sum_comp (cubicEvaluationEquiv x y hxy)
        (fun uv => quadraticChar F uv.1 * quadraticChar F uv.2)
    _ = 0 := by
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, quadraticChar_sum_zero hF,
        mul_zero, Finset.sum_const_zero]

/-- The diagonal contribution is `q(q-1)`. -/
theorem sum_cubic_values_sq (x : F) :
    ∑ ab : F × F, quadraticChar F (x ^ 3 + ab.1 * x + ab.2) ^ 2 =
      (Fintype.card F : ℤ) * (Fintype.card F - 1) := by
  rw [Fintype.sum_prod_type]
  have h (a : F) : (∑ b : F, quadraticChar F (x ^ 3 + a * x + b) ^ 2) =
      (Fintype.card F : ℤ) - 1 := by
    calc
      _ = ∑ b : F, quadraticChar F b ^ 2 :=
        Equiv.sum_comp (Equiv.addLeft (x ^ 3 + a * x))
          (fun b => quadraticChar F b ^ 2)
      _ = _ := sum_quadraticChar_sq
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The full second moment of the actual unnormalized cubic trace. -/
theorem sum_cubicTrace_sq (hF : ringChar F ≠ 2) :
    (∑ a : F, ∑ b : F, cubicTrace a b ^ 2) =
      (Fintype.card F : ℤ) ^ 2 * (Fintype.card F - 1) := by
  have hexpand (ab : F × F) : cubicTrace ab.1 ab.2 ^ 2 =
      ∑ xy : F × F,
        quadraticChar F (xy.1 ^ 3 + ab.1 * xy.1 + ab.2) *
          quadraticChar F (xy.2 ^ 3 + ab.1 * xy.2 + ab.2) := by
    simp only [cubicTrace, pow_two, neg_mul_neg, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    exact mul_comm _ _
  have hpair (xy : F × F) :
      (∑ ab : F × F,
        quadraticChar F (xy.1 ^ 3 + ab.1 * xy.1 + ab.2) *
          quadraticChar F (xy.2 ^ 3 + ab.1 * xy.2 + ab.2)) =
      if xy.1 = xy.2 then
        (Fintype.card F : ℤ) * (Fintype.card F - 1) else 0 := by
    by_cases hxy : xy.1 = xy.2
    · simp only [hxy, ite_true, ← pow_two]
      exact sum_cubic_values_sq _
    · simp only [hxy, ite_false]
      exact sum_cubic_values_mul_ne hF hxy
  calc
    _ = ∑ ab : F × F, cubicTrace ab.1 ab.2 ^ 2 := (Fintype.sum_prod_type _).symm
    _ = ∑ xy : F × F, ∑ ab : F × F,
        quadraticChar F (xy.1 ^ 3 + ab.1 * xy.1 + ab.2) *
          quadraticChar F (xy.2 ^ 3 + ab.1 * xy.2 + ab.2) := by
      simp_rw [hexpand]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [hpair, Fintype.sum_prod_type]
      simp [pow_two, mul_assoc]

omit [Fintype F] [DecidableEq F] in
theorem singular_short_iff (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b : F) :
    4 * a ^ 3 + 27 * b ^ 2 = 0 ↔ ∃ r : F, a = -3 * r ^ 2 ∧ b = 2 * r ^ 3 := by
  constructor
  · intro hd
    by_cases ha : a = 0
    · have h27 : (27 : F) ≠ 0 := by
        have heq : (27 : F) = 3 ^ 3 := by ring
        rw [heq]
        exact pow_ne_zero _ h3
      have hb : b = 0 := by
        simp only [ha, zero_pow (by omega : 3 ≠ 0), mul_zero, zero_add] at hd
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hd).resolve_left h27)
      exact ⟨0, by simp [ha], by simp [hb]⟩
    · refine ⟨-3 * b / (2 * a), ?_, ?_⟩
      · field_simp
        linear_combination hd
      · field_simp
        linear_combination b * hd
  · rintro ⟨r, rfl, rfl⟩
    ring

omit [Fintype F] [DecidableEq F] in
theorem singular_short_parameter_injective (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Function.Injective (fun r : F => (-3 * r ^ 2, 2 * r ^ 3)) := by
  intro r s hrs
  have hs2 : r ^ 2 = s ^ 2 := by
    have h := congrArg Prod.fst hrs
    exact mul_left_cancel₀ (neg_ne_zero.mpr h3) h
  have hs3 : r ^ 3 = s ^ 3 := by
    have h := congrArg Prod.snd hrs
    exact mul_left_cancel₀ h2 h
  by_cases hr : r = 0
  · simpa [hr] using (sq_eq_zero_iff.mp (by simpa [hr] using hs2.symm)).symm
  · apply mul_right_cancel₀ (pow_ne_zero 2 hr)
    calc
      r * r ^ 2 = r ^ 3 := by ring
      _ = s ^ 3 := hs3
      _ = s * r ^ 2 := by rw [hs2]; ring

/-- The singular short cubics are parametrized uniquely by their double root. -/
noncomputable def singularShortEquiv (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    F ≃ {ab : F × F // 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0} :=
  Equiv.ofBijective
    (fun r => ⟨(-3 * r ^ 2, 2 * r ^ 3), by dsimp; ring⟩)
    ⟨fun _ _ h => singular_short_parameter_injective h2 h3 (congrArg Subtype.val h),
      fun ab => by
        obtain ⟨r, ha, hb⟩ := (singular_short_iff h2 h3 ab.1.1 ab.1.2).mp ab.2
        refine ⟨r, ?_⟩
        apply Subtype.ext
        exact Prod.ext ha.symm hb.symm⟩

/-- Exactly `q²-q` short cubics have nonzero discriminant, in characteristic > 3. -/
theorem sum_cubicGood (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∑ a : F, ∑ b : F, cubicGood a b) =
      (Fintype.card F : ℤ) ^ 2 - Fintype.card F := by
  have hcard : Fintype.card {ab : F × F // 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0} =
      Fintype.card F := (Fintype.card_congr (singularShortEquiv h2 h3)).symm
  have hsum : (∑ ab : F × F, if 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0 then (1 : ℤ) else 0) =
      Fintype.card F := by
    rw [← hcard]
    simp [Fintype.card_subtype]
  have h (a b : F) : cubicGood a b =
      1 - if 4 * a ^ 3 + 27 * b ^ 2 = 0 then 1 else 0 := by
    by_cases hd : 4 * a ^ 3 + 27 * b ^ 2 = 0 <;> simp [cubicGood, hd]
  calc
    _ = ∑ ab : F × F, cubicGood ab.1 ab.2 := (Fintype.sum_prod_type _).symm
    _ = _ := by
      simp only [h, Finset.sum_sub_distrib, hsum, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one, Nat.cast_mul]
      ring

/-- The complete local coefficient mean at exponent two is exactly zero. -/
theorem sum_cubicLocalCoeff_two (hF : ringChar F ≠ 2)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ∑ a : F, ∑ b : F, cubicLocalCoeff a b 2 = 0 := by
  have h (a b : F) : cubicLocalCoeff a b 2 =
      cubicTrace a b ^ 2 - Fintype.card F * cubicGood a b := by
    simp [cubicLocalCoeff, localCoeff, pow_two]
  simp_rw [h, Finset.sum_sub_distrib]
  rw [sum_cubicTrace_sq hF]
  simp_rw [← Finset.mul_sum]
  rw [sum_cubicGood h2 h3]
  ring

/-- The exact normalized square coefficient average in the paper.
At a prime field of order `p`, the summand is `lambda_(a,b)(p^2)`. -/
theorem sum_normalizedCubicLocalCoeff_two (hF : ringChar F ≠ 2)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∑ a : F, ∑ b : F, (cubicLocalCoeff a b 2 : ℝ) / Fintype.card F) = 0 := by
  have h : (∑ a : F, ∑ b : F, (cubicLocalCoeff a b 2 : ℝ)) = 0 := by
    exact_mod_cast sum_cubicLocalCoeff_two hF h2 h3
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [h, zero_mul]

end FiniteField

end EllipticFirstMoment
