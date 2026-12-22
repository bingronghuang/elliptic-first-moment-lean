import EllipticFirstMoment.FullCoprimalityExpansion

/-! # Exact divisor scaling of the common residue polynomials

For each radical divisor `z`, the original finite index set is filtered
by `z | n` and then mapped to `n / z`. Reconstruction proves the required
injection. The identity retains the outer factor `χ*(z) / sqrt(z)`;
the inner coefficients and their index set depend only on `z`, the
original coefficient sequence, and the original finite cutoff.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

def divisibleQuotientIndices (s : Finset ℕ) (z : ℕ) : Finset ℕ :=
  (s.filter (fun n => z ∣ n)).image (fun n => n / z)

theorem sum_divisible_eq_sum_quotient (s : Finset ℕ) (z : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ s, if z ∣ n then f n else 0) =
      ∑ l ∈ divisibleQuotientIndices s z, f (z * l) := by
  rw [← Finset.sum_filter, divisibleQuotientIndices, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
  · intro a ha b hb hab
    calc
      a = z * (a / z) := (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm
      _ = z * (b / z) := congrArg (fun n : ℕ => z * n) hab
      _ = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2

theorem mem_divisibleQuotientIndices {s : Finset ℕ} {z l : ℕ} :
    l ∈ divisibleQuotientIndices s z ↔ ∃ n ∈ s, z ∣ n ∧ n / z = l := by
  simp only [divisibleQuotientIndices, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem divisibleQuotientIndices_reconstruct {s : Finset ℕ} {z l : ℕ}
    (hl : l ∈ divisibleQuotientIndices s z) : z * l ∈ s := by
  obtain ⟨n, hn, hzn, hnl⟩ := mem_divisibleQuotientIndices.mp hl
  have he : z * l = n := by rw [← hnl, Nat.mul_div_cancel' hzn]
  rwa [he]

/-- The square-root coefficient splits exactly, including any zero
index under Lean's field convention. No estimate discards the `z` factor. -/
theorem sqrt_weighted_character_mul {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (z l : ℕ) :
    (a (z * l) / (Real.sqrt ((z * l : ℕ) : ℝ) : ℂ)) * χ ((z * l : ℕ) : ZMod q) =
      (χ (z : ZMod q) / (Real.sqrt (z : ℝ) : ℂ)) *
        ((a (z * l) / (Real.sqrt (l : ℝ) : ℂ)) * χ (l : ZMod q)) := by
  have hroot : (Real.sqrt ((z * l : ℕ) : ℝ) : ℂ) =
      (Real.sqrt (z : ℝ) : ℂ) * (Real.sqrt (l : ℝ) : ℂ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg z), Complex.ofReal_mul]
  rw [hroot, Nat.cast_mul, map_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem sqrt_weighted_character_mask_reindex {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : Finset ℕ) (a : ℕ → ℂ) (z : ℕ) :
    (∑ n ∈ s, ((a n / (Real.sqrt (n : ℝ) : ℂ)) *
      (if z ∣ n then 1 else 0)) * χ (n : ZMod q)) =
      (χ (z : ZMod q) / (Real.sqrt (z : ℝ) : ℂ)) *
        ∑ l ∈ divisibleQuotientIndices s z,
          (a (z * l) / (Real.sqrt (l : ℝ) : ℂ)) * χ (l : ZMod q) := by
  calc
    _ = ∑ n ∈ s, if z ∣ n then
        (a n / (Real.sqrt (n : ℝ) : ℂ)) * χ (n : ZMod q) else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp only [mul_one, mul_zero, zero_mul]
    _ = ∑ l ∈ divisibleQuotientIndices s z,
        (a (z * l) / (Real.sqrt ((z * l : ℕ) : ℝ) : ℂ)) *
          χ ((z * l : ℕ) : ZMod q) :=
      sum_divisible_eq_sum_quotient s z
        (fun n => (a n / (Real.sqrt (n : ℝ) : ℂ)) * χ (n : ZMod q))
    _ = ∑ l ∈ divisibleQuotientIndices s z,
        (χ (z : ZMod q) / (Real.sqrt (z : ℝ) : ℂ)) *
          ((a (z * l) / (Real.sqrt (l : ℝ) : ℂ)) * χ (l : ZMod q)) :=
      Finset.sum_congr rfl (fun l _ => sqrt_weighted_character_mul χ a z l)
    _ = _ := by rw [Finset.mul_sum]

/-- The exact common-polynomial identity for the actual principal
residue character. For fixed `z`, the inner coefficients and finite
indices are independent of the displayed denominator and its character.
The factor `1 / sqrt(z)` remains in the outer coefficient. -/
theorem denominatorTwistedCharacter_sqrt_common_polynomials
    {q c k : ℕ} [NeZero c] [NeZero k] (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (neg : Bool) (v m : ℕ) [NeZero m]
    (hm : 8 * m ∣ c * k ^ 2) (ψ : DirichletCharacter ℂ c)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    let θ := denominatorTwistedCharacter hq χ neg v m hm ψ
    (∑ n ∈ s, (a n / (Real.sqrt (n : ℝ) : ℂ)) * θ (n : ZMod (c * k ^ 2))) =
      ∑ z ∈ (∏ p ∈ (c * k).primeFactors, p).divisors,
        ((-1 : ℂ) ^ z.primeFactors.card * θ.primitiveCharacter (z : ZMod θ.conductor) /
          (Real.sqrt (z : ℝ) : ℂ)) *
          ∑ l ∈ divisibleQuotientIndices s z,
            (a (z * l) / (Real.sqrt (l : ℝ) : ℂ)) *
              θ.primitiveCharacter (l : ZMod θ.conductor) := by
  let θ := denominatorTwistedCharacter hq χ neg v m hm ψ
  change (∑ n ∈ s, (a n / (Real.sqrt (n : ℝ) : ℂ)) * θ (n : ZMod (c * k ^ 2))) = _
  haveI : NeZero θ.conductor := ⟨θ.conductor_ne_zero⟩
  rw [denominatorTwistedCharacter_full_divisor_expansion]
  apply Finset.sum_congr rfl
  intro z _
  rw [sqrt_weighted_character_mask_reindex]
  simp only [div_eq_mul_inv]
  ring

#print axioms sum_divisible_eq_sum_quotient
#print axioms divisibleQuotientIndices_reconstruct
#print axioms sqrt_weighted_character_mul
#print axioms sqrt_weighted_character_mask_reindex
#print axioms denominatorTwistedCharacter_sqrt_common_polynomials

end EllipticFirstMoment
