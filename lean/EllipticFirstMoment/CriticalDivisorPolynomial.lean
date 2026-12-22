import EllipticFirstMoment.DivisorPolynomialScaling
import EllipticFirstMoment.RealDyadicLargeSieve
import Mathlib.NumberTheory.DirichletCharacter.Bounds

set_option autoImplicit false

/-! # Common divisor polynomials on the whole critical line

The exact full-coprimality expansion is expressed using `LSeries.term`.
The divisor factor has squared norm at most `1/r`; the common inner
polynomial has actual index set `divisibleQuotientIndices s r`, of
dyadic length `P/r`. No varying character is absorbed into its coefficients.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

theorem LSeries_term_mul_index (a : ℕ → ℂ) (u : ℂ) {r : ℕ}
    (hr : 0 < r) (n : ℕ) :
    LSeries.term a u (r * n) =
      ((r : ℂ) ^ u)⁻¹ * LSeries.term (fun l => a (r * l)) u n := by
  by_cases hn : n = 0
  · subst n
    simp
  have hmul : r * n ≠ 0 := Nat.mul_ne_zero hr.ne' hn
  have hpow : ((r * n : ℕ) : ℂ) ^ u = (r : ℂ) ^ u * (n : ℂ) ^ u := by
    rw [Nat.cast_mul]
    simpa only [Complex.ofReal_natCast] using
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg n) u
  rw [LSeries.term_of_ne_zero hmul, LSeries.term_of_ne_zero hn, hpow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem LSeries_character_mask_reindex {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : Finset ℕ) (a : ℕ → ℂ)
    (u : ℂ) {r : ℕ} (hr : 0 < r) :
    (∑ n ∈ s, ((LSeries.term a u n) * (if r ∣ n then 1 else 0)) *
      χ (n : ZMod q)) =
      (χ (r : ZMod q) / (r : ℂ) ^ u) *
        dirichletPolynomial χ (fun l => a (r * l)) (divisibleQuotientIndices s r) u := by
  calc
    _ = ∑ n ∈ s, if r ∣ n then LSeries.term a u n * χ (n : ZMod q) else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp only [mul_one, mul_zero, zero_mul]
    _ = ∑ l ∈ divisibleQuotientIndices s r,
        LSeries.term a u (r * l) * χ ((r * l : ℕ) : ZMod q) :=
      sum_divisible_eq_sum_quotient s r (fun n => LSeries.term a u n * χ (n : ZMod q))
    _ = _ := by
      rw [dirichletPolynomial_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [LSeries_term_mul_index a u hr l, Nat.cast_mul, map_mul]
      simp only [div_eq_mul_inv]
      ring

theorem divisor_character_factor_norm_sq_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {r : ℕ} (hr : 0 < r)
    {u : ℂ} (hu : u.re = 1 / 2) :
    ‖(-1 : ℂ) ^ r.primeFactors.card * χ (r : ZMod q) / (r : ℂ) ^ u‖ ^ 2 ≤
      1 / (r : ℝ) := by
  have he : (-1 : ℂ) ^ r.primeFactors.card * χ (r : ZMod q) / (r : ℂ) ^ u =
      ((-1 : ℂ) ^ r.primeFactors.card * χ (r : ZMod q)) *
        LSeries.term (fun _ => 1) u r := by
    rw [LSeries.term_of_ne_zero hr.ne']
    ring
  have hχ : ‖χ (r : ZMod q)‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (χ.norm_le_one (r : ZMod q)) 2
  have hterm : ‖LSeries.term (fun _ => 1) u r‖ ^ 2 = 1 / (r : ℝ) := by
    simpa using norm_LSeries_term_sq_of_re_half (fun _ => 1) hu hr
  rw [he]
  simp only [norm_mul, mul_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hterm]
  exact mul_le_of_le_one_left (by positivity) hχ

theorem denominatorTwistedCharacter_critical_common_polynomials
    {q c k : ℕ} [NeZero c] [NeZero k] (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (neg : Bool) (v m : ℕ) [NeZero m]
    (hm : 8 * m ∣ c * k ^ 2) (ψ : DirichletCharacter ℂ c)
    (s : Finset ℕ) (a : ℕ → ℂ) (u : ℂ) :
    let θ := denominatorTwistedCharacter hq χ neg v m hm ψ
    dirichletPolynomial θ a s u =
      ∑ r ∈ (∏ p ∈ (c * k).primeFactors, p).divisors,
        ((-1 : ℂ) ^ r.primeFactors.card * θ.primitiveCharacter (r : ZMod θ.conductor) /
          (r : ℂ) ^ u) *
          dirichletPolynomial θ.primitiveCharacter (fun l => a (r * l))
            (divisibleQuotientIndices s r) u := by
  let θ := denominatorTwistedCharacter hq χ neg v m hm ψ
  haveI : NeZero θ.conductor := ⟨θ.conductor_ne_zero⟩
  change dirichletPolynomial θ a s u = _
  rw [dirichletPolynomial_eq_sum, denominatorTwistedCharacter_full_divisor_expansion]
  apply Finset.sum_congr rfl
  intro r hr
  rw [LSeries_character_mask_reindex _ _ _ _ (Nat.pos_of_mem_divisors hr)]
  ring

/-- Cauchy's inequality keeps the outer divisor square norm `1/r`.
The character in every inner polynomial is the full primitive output. -/
theorem denominatorTwistedCharacter_critical_norm_sq_le
    {q c k : ℕ} [NeZero c] [NeZero k] (hq : q ∣ c * k ^ 2)
    (χ : DirichletCharacter ℂ q) (neg : Bool) (v m : ℕ) [NeZero m]
    (hm : 8 * m ∣ c * k ^ 2) (ψ : DirichletCharacter ℂ c)
    (s : Finset ℕ) (a : ℕ → ℂ) {u : ℂ} (hu : u.re = 1 / 2) :
    let θ := denominatorTwistedCharacter hq χ neg v m hm ψ
    ‖dirichletPolynomial θ a s u‖ ^ 2 ≤
      ((∏ p ∈ (c * k).primeFactors, p).divisors.card : ℝ) *
        ∑ r ∈ (∏ p ∈ (c * k).primeFactors, p).divisors,
          ‖dirichletPolynomial θ.primitiveCharacter (fun l => a (r * l))
            (divisibleQuotientIndices s r) u‖ ^ 2 / (r : ℝ) := by
  let θ := denominatorTwistedCharacter hq χ neg v m hm ψ
  haveI : NeZero θ.conductor := ⟨θ.conductor_ne_zero⟩
  change ‖dirichletPolynomial θ a s u‖ ^ 2 ≤ _
  rw [denominatorTwistedCharacter_critical_common_polynomials]
  apply (complex_norm_sum_sq_le_card_mul_sum_sq _ _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro r hr
  rw [norm_mul, mul_pow]
  calc
    _ ≤ (1 / (r : ℝ)) *
        ‖dirichletPolynomial θ.primitiveCharacter (fun l => a (r * l))
          (divisibleQuotientIndices s r) u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (divisor_character_factor_norm_sq_le θ.primitiveCharacter (Nat.pos_of_mem_divisors hr) hu)
        (sq_nonneg _)
    _ = _ := by ring

theorem divisibleQuotientIndices_dyadic {P : ℝ} (hP : 0 < P)
    (s : Finset ℕ) (hs : ∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P)
    {r : ℕ} (hr : 0 < r) :
    ∀ l ∈ divisibleQuotientIndices s r,
      P / (r : ℝ) < (l : ℝ) ∧ (l : ℝ) ≤ 2 * (P / (r : ℝ)) := by
  intro l hl
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrl := hs (r * l) (divisibleQuotientIndices_reconstruct hl)
  rw [Nat.cast_mul] at hrl
  refine ⟨(div_lt_iff₀ hrR).mpr (by nlinarith [hrl.1]), ?_⟩
  rw [show 2 * (P / (r : ℝ)) = (2 * P) / (r : ℝ) by ring]
  apply (le_div_iff₀ hrR).mpr
  convert hrl.2 using 1 <;> ring

/-- Uniform coefficient energy including the external divisor factor.
The original coefficient envelope is restricted to the actual index set. -/
theorem divisibleQuotientIndices_scaled_energy
    {P : ℝ} (hP : 0 < P) (s : Finset ℕ)
    (hs : ∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P)
    (a : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ n ∈ s, ‖a n‖ ≤ A)
    {r : ℕ} (hr : 0 < r) {u : ℂ} (hu : u.re = 1 / 2) :
    (∑ l ∈ divisibleQuotientIndices s r,
      ‖LSeries.term (fun l => a (r * l)) u l‖ ^ 2) / (r : ℝ) ≤
        2 * A ^ 2 / (r : ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
  exact dirichletPolynomial_coefficient_energy_real
    (div_pos hP (Nat.cast_pos.mpr hr)) (divisibleQuotientIndices s r)
    (divisibleQuotientIndices_dyadic hP s hs hr) (fun l => a (r * l)) hA
    (fun l hl => ha (r * l) (divisibleQuotientIndices_reconstruct hl)) hu

#print axioms LSeries_term_mul_index
#print axioms LSeries_character_mask_reindex
#print axioms divisor_character_factor_norm_sq_le
#print axioms denominatorTwistedCharacter_critical_common_polynomials
#print axioms denominatorTwistedCharacter_critical_norm_sq_le
#print axioms divisibleQuotientIndices_dyadic
#print axioms divisibleQuotientIndices_scaled_energy

end EllipticFirstMoment
