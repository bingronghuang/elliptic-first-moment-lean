import EllipticFirstMoment.SmallPrimeTwistCharacter

set_option autoImplicit false

/-! # The complete small-prime Euler mean with the actual kappa weight

Both selected-model local series are averaged over the paper's fixed period
`smallPrimePeriod = 2^7 * 3^7`, with its actual small-primitivity indicator.
Every summand is nonnegative and the residue class `(1,0)` is positive.
For primes congruent to one modulo 24, the genuine character twist preserves
both local series, hence preserves this complete mean.
Draft pending coordinated build.
-/

namespace EllipticFirstMoment.SmallPrime

open scoped BigOperators Classical

local instance : NeZero smallPrimePeriod.natAbs := ⟨by norm_num [smallPrimePeriod]⟩

noncomputable def extendedLocalEulerValue (p : ℕ) [NeZero p] (a b : ℤ) : ℝ :=
  ∑' n : ℕ, ((extendedLocalCoefficient p a b n : ℝ) / (Real.sqrt p) ^ n) *
    (1 / Real.sqrt (p : ℝ)) ^ n

noncomputable def extendedTwistedLocalEulerValue (p d : ℕ)
    [NeZero p] [Fact d.Prime] (a b : ℤ) : ℝ :=
  ∑' n : ℕ, ((extendedLocalCoefficient p a b n : ℝ) / (Real.sqrt p) ^ n) *
    (quadraticChar (ZMod d) (p : ZMod d) : ℝ) ^ n *
      (1 / Real.sqrt (p : ℝ)) ^ n

noncomputable def completeSmallPrimeEulerMean : ℝ :=
  (∑ a : ZMod smallPrimePeriod.natAbs, ∑ b : ZMod smallPrimePeriod.natAbs,
    (smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
      extendedLocalEulerValue 2 (a.val : ℤ) (b.val : ℤ) *
        extendedLocalEulerValue 3 (a.val : ℤ) (b.val : ℤ)) /
    (smallPrimePeriod : ℝ) ^ 2

noncomputable def completeTwistedSmallPrimeEulerMean (d : ℕ) [Fact d.Prime] : ℝ :=
  (∑ a : ZMod smallPrimePeriod.natAbs, ∑ b : ZMod smallPrimePeriod.natAbs,
    (smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
      extendedTwistedLocalEulerValue 2 d (a.val : ℤ) (b.val : ℤ) *
        extendedTwistedLocalEulerValue 3 d (a.val : ℤ) (b.val : ℤ)) /
    (smallPrimePeriod : ℝ) ^ 2

theorem extendedLocalEulerValue_pos {p : ℕ} [NeZero p]
    (hp : p = 2 ∨ p = 3) (a b : ℤ) : 0 < extendedLocalEulerValue p a b :=
  (extended_local_euler_positive hp a b).2

theorem extendedTwistedLocalEulerValue_eq {d p : ℕ} [Fact d.Prime] [NeZero p]
    (hd : d % 24 = 1) (hp : p = 2 ∨ p = 3) (a b : ℤ) :
    extendedTwistedLocalEulerValue p d a b = extendedLocalEulerValue p a b :=
  extended_local_euler_twist_eq hd hp a b

theorem smallKappa_nonneg (a b : ℤ) : 0 ≤ smallKappa a b := by
  unfold smallKappa
  split_ifs <;> norm_num

theorem smallKappa_one_zero : smallKappa 1 0 = 1 := by
  norm_num [smallKappa, PrimitiveAt]

theorem smallPrimePeriod_pos : 0 < smallPrimePeriod := by
  norm_num [smallPrimePeriod]

-- Avoid eager reduction of the fixed large ZMod enumeration in the name linter.
set_option linter.constructorNameAsVariable false in
theorem completeSmallPrimeEulerMean_pos : 0 < completeSmallPrimeEulerMean := by
  let f (a b : ZMod smallPrimePeriod.natAbs) : ℝ :=
    (smallKappa (a.val : ℤ) (b.val : ℤ) : ℝ) *
      extendedLocalEulerValue 2 (a.val : ℤ) (b.val : ℤ) *
        extendedLocalEulerValue 3 (a.val : ℤ) (b.val : ℤ)
  have hnonneg (a b : ZMod smallPrimePeriod.natAbs) : 0 ≤ f a b :=
    mul_nonneg
      (mul_nonneg (Int.cast_nonneg (smallKappa_nonneg _ _))
        (extendedLocalEulerValue_pos (Or.inl rfl) _ _).le)
      (extendedLocalEulerValue_pos (Or.inr rfl) _ _).le
  have hpoint : 0 < f 1 0 := by
    have ha : (((1 : ZMod smallPrimePeriod.natAbs).val : ℕ) : ℤ) = 1 := by
      rw [ZMod.val_one_eq_one_mod]
      norm_num [smallPrimePeriod]
    have hb : (((0 : ZMod smallPrimePeriod.natAbs).val : ℕ) : ℤ) = 0 := by simp
    dsimp only [f]
    rw [ha, hb, smallKappa_one_zero, Int.cast_one, one_mul]
    exact mul_pos (extendedLocalEulerValue_pos (Or.inl rfl) _ _)
      (extendedLocalEulerValue_pos (Or.inr rfl) _ _)
  have hinner : f 1 0 ≤ ∑ b : ZMod smallPrimePeriod.natAbs, f 1 b :=
    Finset.single_le_sum (fun b _ => hnonneg 1 b) (Finset.mem_univ 0)
  have houter : (∑ b : ZMod smallPrimePeriod.natAbs, f 1 b) ≤
      ∑ a : ZMod smallPrimePeriod.natAbs, ∑ b : ZMod smallPrimePeriod.natAbs, f a b :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hnonneg a b))
      (Finset.mem_univ 1)
  have hsum : 0 < ∑ a : ZMod smallPrimePeriod.natAbs,
      ∑ b : ZMod smallPrimePeriod.natAbs, f a b := by
    with_reducible
      exact lt_of_lt_of_le (a := (0 : ℝ)) (b := f 1 0)
        (c := ∑ a : ZMod smallPrimePeriod.natAbs,
          ∑ b : ZMod smallPrimePeriod.natAbs, f a b) hpoint
        (le_trans (a := f 1 0)
          (b := ∑ b : ZMod smallPrimePeriod.natAbs, f 1 b)
          (c := ∑ a : ZMod smallPrimePeriod.natAbs,
            ∑ b : ZMod smallPrimePeriod.natAbs, f a b) hinner houter)
  change 0 < (∑ a : ZMod smallPrimePeriod.natAbs,
    ∑ b : ZMod smallPrimePeriod.natAbs, f a b) / (smallPrimePeriod : ℝ) ^ 2
  with_reducible
    exact div_pos hsum (pow_pos (Int.cast_pos.mpr smallPrimePeriod_pos) 2)

theorem completeTwistedSmallPrimeEulerMean_eq {d : ℕ} [Fact d.Prime]
    (hd : d % 24 = 1) : completeTwistedSmallPrimeEulerMean d = completeSmallPrimeEulerMean := by
  simp only [completeTwistedSmallPrimeEulerMean, completeSmallPrimeEulerMean,
    extendedTwistedLocalEulerValue_eq hd (Or.inl rfl),
    extendedTwistedLocalEulerValue_eq hd (Or.inr rfl)]

theorem completeTwistedSmallPrimeEulerMean_pos {d : ℕ} [Fact d.Prime]
    (hd : d % 24 = 1) : 0 < completeTwistedSmallPrimeEulerMean d := by
  with_reducible
    exact Eq.mpr (congrArg (fun x : ℝ => 0 < x)
      (completeTwistedSmallPrimeEulerMean_eq hd)) completeSmallPrimeEulerMean_pos

#print axioms extendedLocalEulerValue_pos
#print axioms extendedTwistedLocalEulerValue_eq
#print axioms smallKappa_nonneg
#print axioms smallKappa_one_zero
#print axioms smallPrimePeriod_pos
#print axioms completeSmallPrimeEulerMean_pos
#print axioms completeTwistedSmallPrimeEulerMean_eq
#print axioms completeTwistedSmallPrimeEulerMean_pos

end EllipticFirstMoment.SmallPrime
