import EllipticFirstMoment.PowerfulRowDivisorAverage
import EllipticFirstMoment.IntegerBox
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Compact lattice averages of the actual powerful row weight

The finite estimate uses the proved divisor expansion and integer box
count, including the row a=0. Compact support then turns the original
integer double tsum into a literal finite rectangle. Only a pointwise
row bound is assumed here; the local coefficient calculation supplies
that bound in the subsequent application.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem abs_cast_le_of_mem_centered_interval {P : ℝ} {a : ℤ}
    (ha : a ∈ Finset.Icc (-⌊P⌋) ⌊P⌋) : |(a : ℝ)| ≤ P := by
  have hl : -(⌊P⌋ : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp ha).1
  have hu : (a : ℝ) ≤ (⌊P⌋ : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp ha).2
  have hf := Int.floor_le P
  exact abs_le.mpr ⟨by linarith, hu.trans hf⟩

theorem powerfulRow_finite_rectangle_bound {m : ℕ} (hm : Squarefree m)
    {P Q T W : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (s t : Finset ℤ) (hs : ∀ a ∈ s, |(a : ℝ)| ≤ P)
    (ht : ∀ b ∈ t, |(b : ℝ)| ≤ Q)
    (R : ℤ → ℂ) (hR : ∀ a, ‖R a‖ ≤ T * powerfulRowWeight m a)
    (v : ℤ → ℤ → ℂ) (hv : ∀ a ∈ s, ∀ b ∈ t, ‖v a b‖ ≤ W) :
    ‖∑ a ∈ s, ∑ b ∈ t, R a * v a b‖ ≤
      T * W * (m.divisors.card : ℝ) * (2 * P / (m : ℝ) + 1) * (2 * Q + 1) := by
  have hrow := powerfulRowWeight_sum_box_le hm hP s hs
  have hcol := integer_box_card_le hQ t ht
  have hsum0 : 0 ≤ ∑ a ∈ s, powerfulRowWeight m a :=
    Finset.sum_nonneg (fun a _ => powerfulRowWeight_nonneg m a)
  calc
    _ ≤ ∑ a ∈ s, ‖∑ b ∈ t, R a * v a b‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, ‖R a * v a b‖ :=
      Finset.sum_le_sum (fun a _ => norm_sum_le _ _)
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, T * powerfulRowWeight m a * W := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_mul]
      exact mul_le_mul (hR a) (hv a ha b hb) (norm_nonneg _) (by
        exact mul_nonneg hT (powerfulRowWeight_nonneg m a))
    _ = (T * W) * ((∑ a ∈ s, powerfulRowWeight m a) * (t.card : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        _ = ∑ a ∈ s, (T * W * (t.card : ℝ)) * powerfulRowWeight m a :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by rw [← Finset.mul_sum]; ring
    _ ≤ (T * W) * (((m.divisors.card : ℝ) * (2 * P / (m : ℝ) + 1)) * (2 * Q + 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hrow hcol (Nat.cast_nonneg t.card) (by positivity))
        (mul_nonneg hT hW)
    _ = _ := by ring

theorem compact_powerfulRow_lattice_bound {m : ℕ} (hm : Squarefree m)
    {K A B T W : ℝ} (hK : 0 ≤ K) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hT : 0 ≤ T) (hW : 0 ≤ W)
    (R : ℤ → ℂ) (hR : ∀ a, ‖R a‖ ≤ T * powerfulRowWeight m a)
    (w : ℝ × ℝ → ℂ) (hw : ∀ z, ‖w z‖ ≤ W)
    (hsupport : ∀ z, w z ≠ 0 → |z.1| ≤ K ∧ |z.2| ≤ K) :
    ‖(∑' n : ℤ × ℤ, R n.1 * w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) /
        ((A * B : ℝ) : ℂ)‖ ≤
      (2 * K + 1) ^ 2 * T * W * (m.divisors.card : ℝ) *
        (1 / (m : ℝ) + 1 / A) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.ne_zero)
  let s : Finset ℤ := Finset.Icc (-⌊K * A⌋) ⌊K * A⌋
  let t : Finset ℤ := Finset.Icc (-⌊K * B⌋) ⌊K * B⌋
  have hscaled (n : ℤ × ℤ)
      (hn : w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) ≠ 0) : n ∈ s.product t := by
    obtain ⟨ha, hb⟩ := hsupport _ hn
    rw [abs_div, abs_of_pos hA0] at ha
    rw [abs_div, abs_of_pos hB0] at hb
    exact Finset.mem_product.mpr
      ⟨int_mem_centered_interval ((div_le_iff₀ hA0).mp ha),
        int_mem_centered_interval ((div_le_iff₀ hB0).mp hb)⟩
  have he : (∑' n : ℤ × ℤ, R n.1 * w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) =
      ∑ n ∈ s.product t, R n.1 * w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) := by
    apply tsum_eq_sum
    intro n hn
    have hw0 : w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) = 0 := by
      by_contra h
      exact hn (hscaled n h)
    rw [hw0, mul_zero]
  have hb := powerfulRow_finite_rectangle_bound hm
    (mul_nonneg hK hA0.le) (mul_nonneg hK hB0.le) hT hW s t
    (fun _ ha => abs_cast_le_of_mem_centered_interval ha)
    (fun _ hb => abs_cast_le_of_mem_centered_interval hb)
    R hR (fun a b => w ((a : ℝ) / A, (b : ℝ) / B)) (fun _ _ _ _ => hw _)
  have hcA : 2 * (K * A) / (m : ℝ) + 1 ≤
      (2 * K + 1) * (A / (m : ℝ) + 1) := by
    have hdiv : 0 ≤ A / (m : ℝ) := div_nonneg hA0.le hm0.le
    simp only [div_eq_mul_inv] at hdiv ⊢
    nlinarith
  have hcB : 2 * (K * B) + 1 ≤ (2 * K + 1) * B := by nlinarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hA0 hB0), he, Finset.product_eq_sprod, Finset.sum_product]
  apply (div_le_iff₀ (mul_pos hA0 hB0)).mpr
  calc
    _ ≤ T * W * (m.divisors.card : ℝ) *
        (2 * (K * A) / (m : ℝ) + 1) * (2 * (K * B) + 1) := hb
    _ ≤ (T * W * (m.divisors.card : ℝ)) *
        (((2 * K + 1) * (A / (m : ℝ) + 1)) * ((2 * K + 1) * B)) := by
      rw [mul_assoc (T * W * (m.divisors.card : ℝ))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hcA hcB (by positivity) (by positivity)) (by positivity)
    _ = _ := by field_simp [hA0.ne', hm0.ne']

theorem compact_schwartz_powerfulRow_lattice_bound {m : ℕ} (hm : Squarefree m)
    {K A B T : ℝ} (hK : 0 ≤ K) (hA : 1 ≤ A) (hB : 1 ≤ B) (hT : 0 ≤ T)
    (R : ℤ → ℂ) (hR : ∀ a, ‖R a‖ ≤ T * powerfulRowWeight m a)
    (w : 𝓢(ℝ × ℝ, ℂ))
    (hsupport : ∀ z, w z ≠ 0 → |z.1| ≤ K ∧ |z.2| ≤ K) :
    ‖(∑' n : ℤ × ℤ, R n.1 * w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) /
        ((A * B : ℝ) : ℂ)‖ ≤
      (2 * K + 1) ^ 2 * T * (SchwartzMap.seminorm ℂ 0 0) w *
        (m.divisors.card : ℝ) * (1 / (m : ℝ) + 1 / A) :=
  compact_powerfulRow_lattice_bound hm hK hA hB hT (apply_nonneg _ _)
    R hR w (SchwartzMap.norm_le_seminorm ℂ w) hsupport

#print axioms abs_cast_le_of_mem_centered_interval
#print axioms powerfulRow_finite_rectangle_bound
#print axioms compact_powerfulRow_lattice_bound
#print axioms compact_schwartz_powerfulRow_lattice_bound

end EllipticFirstMoment
