import EllipticFirstMoment.QuadraticNormEquation
import Mathlib.NumberTheory.Divisors

/-!
# The split square class in the conductor-tail norm equation

For `ell = 3`, the difference of squares factors over the integers.
The factor and its sign give an injection into the signed divisors of
the fixed nonzero integer `-108*a^3`.
-/

namespace EllipticFirstMoment

def tailSplitFactor (bq : ℤ × ℤ) : ℤ := 27 * bq.1 - 9 * bq.2

theorem tail_split_product {a : ℤ} {bq : ℤ × ℤ}
    (hF : 4 * a ^ 3 + 27 * bq.1 ^ 2 = 3 * bq.2 ^ 2) :
    tailSplitFactor bq * (27 * bq.1 + 9 * bq.2) = -108 * a ^ 3 := by
  dsimp [tailSplitFactor]
  nlinarith only [hF]

theorem tailSplitFactor_ne_zero {a : ℤ} (ha : a ≠ 0) {bq : ℤ × ℤ}
    (hF : 4 * a ^ 3 + 27 * bq.1 ^ 2 = 3 * bq.2 ^ 2) : tailSplitFactor bq ≠ 0 := by
  have hn : -108 * a ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  intro h
  have hp := tail_split_product hF
  rw [h, zero_mul] at hp
  exact hn hp.symm

theorem tailSplitFactor_injective {a : ℤ} (ha : a ≠ 0) {x y : ℤ × ℤ}
    (hx : 4 * a ^ 3 + 27 * x.1 ^ 2 = 3 * x.2 ^ 2)
    (hy : 4 * a ^ 3 + 27 * y.1 ^ 2 = 3 * y.2 ^ 2)
    (hxy : tailSplitFactor x = tailSplitFactor y) : x = y := by
  have hx0 := tailSplitFactor_ne_zero ha hx
  have hprod := (tail_split_product hx).trans (tail_split_product hy).symm
  rw [← hxy] at hprod
  have hother := mul_left_cancel₀ hx0 hprod
  dsimp [tailSplitFactor] at hxy
  exact Prod.ext (by omega) (by omega)

theorem int_eq_of_natAbs_sign {x y : ℤ} (ha : x.natAbs = y.natAbs)
    (hs : decide (0 ≤ x) = decide (0 ≤ y)) : x = y := by
  rcases Int.natAbs_eq_natAbs_iff.mp ha with h | h
  · exact h
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp only [hx, hy, decide_true, decide_false] at hs
  · omega
  · contradiction
  · contradiction
  · omega

/-- All integer solutions in the split case are controlled by actual integer divisors. -/
theorem card_tail_pairs_split {a : ℤ} (ha : a ≠ 0) (s : Finset (ℤ × ℤ))
    (hF : ∀ bq ∈ s, 4 * a ^ 3 + 27 * bq.1 ^ 2 = 3 * bq.2 ^ 2) :
    s.card ≤ 2 * (108 * a.natAbs ^ 3).divisors.card := by
  classical
  let key (bq : ℤ × ℤ) : ℕ × Bool :=
    ((tailSplitFactor bq).natAbs, decide (0 ≤ tailSplitFactor bq))
  let target : Finset (ℕ × Bool) := (108 * a.natAbs ^ 3).divisors ×ˢ Finset.univ
  have hn : -108 * a ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  have hmaps : Set.MapsTo key s target := by
    intro bq hbq
    simp only [target, key, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
    apply Nat.mem_divisors.mpr
    have hdiv : tailSplitFactor bq ∣ -108 * a ^ 3 :=
      ⟨27 * bq.1 + 9 * bq.2, (tail_split_product (hF bq hbq)).symm⟩
    have hd := Int.natAbs_dvd_natAbs.mpr hdiv
    have hnorm : (-108 * a ^ 3).natAbs = 108 * a.natAbs ^ 3 := by
      simp only [Int.natAbs_mul, Int.natAbs_pow]
      norm_num
    refine ⟨?_, ?_⟩
    · rwa [hnorm] at hd
    · rw [← hnorm]
      exact Int.natAbs_ne_zero.mpr hn
  have hinj : Set.InjOn key s := by
    intro x hx y hy heq
    apply tailSplitFactor_injective ha (hF x hx) (hF y hy)
    exact int_eq_of_natAbs_sign (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have h := Finset.card_le_card_of_injOn key hmaps hinj
  simpa only [target, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] using h

end EllipticFirstMoment
