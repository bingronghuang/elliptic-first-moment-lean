import EllipticFirstMoment.ActualFiberSums
import EllipticFirstMoment.CommonCoefficientNorm

/-! # The joint finite moment for the actual twisted characters

The original moduli, reciprocity twists, primitive data and common masks
are the concrete objects already constructed. This is the finite step
before integration and application of the classical hybrid large sieve.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

theorem divisibilityMask_eq_zero_or_one (t : Finset ℕ) (n : ℕ) :
    divisibilityMask t n = 0 ∨ divisibilityMask t n = 1 := by
  by_cases h : ∀ p ∈ t, p ∣ n
  · right
    exact Finset.prod_eq_one fun p hp => if_pos (h p hp)
  · left
    push_neg at h
    obtain ⟨p, hp, hpn⟩ := h
    exact Finset.prod_eq_zero hp (if_neg hpn)

theorem divisibilityMask_norm_le_one (t : Finset ℕ) (n : ℕ) :
    ‖divisibilityMask t n‖ ≤ 1 := by
  rcases divisibilityMask_eq_zero_or_one t n with h | h <;> simp [h]

/-- Masking the common arithmetic coefficients cannot increase the
nonnegative energy appearing in the ordinary or hybrid large sieve. -/
theorem masked_coefficient_energy_le (t r : Finset ℕ) (a : ℕ → ℂ)
    (w : ℕ → ℝ) (hw : ∀ n ∈ r, 0 ≤ w n) :
    (∑ n ∈ r, w n * ‖a n * divisibilityMask t n‖ ^ 2) ≤
      ∑ n ∈ r, w n * ‖a n‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (hw n hn)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (divisibilityMask_norm_le_one t n)

noncomputable def denominatorTwistedCharacterTotal (c g : ℕ)
    (ψ : ∀ k : ℕ, DirichletCharacter ℂ (c * k ^ 2))
    (x : Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)) :
    DirichletCharacter ℂ (c * x.1 ^ 2) :=
  if h : g ∣ c * x.1 ^ 2 then
    changeLevel (Nat.div_dvd_of_dvd h) x.2 * ψ x.1
  else 1

set_option maxHeartbeats 800000 in
/-- Cauchy in the actual common coefficients, followed by the proved
primitive-data fiber bound. One powerset factor is outside the sum; the
second remains as the number of common sequences to which a large sieve
will be applied. -/
theorem actual_joint_common_coefficients_norm_sq_le
    {c c₁ g : ℕ} [NeZero c] [NeZero g]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (neg : Bool) (v m : ℕ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c)
    (s : Finset (Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)))
    (hpos : ∀ x ∈ s, 0 < x.1) (hdiv : ∀ x ∈ s, g ∣ c * x.1 ^ 2)
    (hgauss : ∀ x ∈ s, ∀ [NeZero (c * x.1 ^ 2 / g)],
      gaussSum x.2 ZMod.stdAddChar ≠ 0)
    (r : Finset ℕ) (a : ℕ → ℂ) :
    let ψ := denominatorReciprocityTwists c neg v m hm ξ
    let θ := denominatorTwistedCharacterTotal c g ψ
    let δ := denominatorPrimitiveDataTotal c g ψ
    (∑ x ∈ s, ‖∑ n ∈ r, a n * θ x (n : ZMod (c * x.1 ^ 2))‖ ^ 2) ≤
      ((c * g).primeFactors.powerset.card : ℝ) *
        ((2 ^ 8 * 3 ^ 8 * ∏ p ∈ (c * g).primeFactors, p).divisors.card : ℝ) ^ 2 *
          ∑ t ∈ (c * g).primeFactors.powerset, ∑ d ∈ s.image δ,
            ‖∑ n ∈ r, (a n * divisibilityMask t n) * d.2 (n : ZMod d.1)‖ ^ 2 := by
  dsimp only
  let ψ := denominatorReciprocityTwists c neg v m hm ξ
  let θ := denominatorTwistedCharacterTotal c g ψ
  let δ := denominatorPrimitiveDataTotal c g ψ
  let T := (c * g).primeFactors
  let M := 2 ^ 8 * 3 ^ 8 * ∏ p ∈ T, p
  let L : ℝ := T.powerset.card
  let B : ℝ := (M.divisors.card : ℝ) ^ 2
  let w (t : Finset ℕ) (d : Σ f : ℕ, DirichletCharacter ℂ f) : ℝ :=
    ‖∑ n ∈ r, (a n * divisibilityMask t n) * d.2 (n : ZMod d.1)‖ ^ 2
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hpoint (x) (hx : x ∈ s) :
      ‖∑ n ∈ r, a n * θ x (n : ZMod (c * x.1 ^ 2))‖ ^ 2 ≤
        L * ∑ t ∈ T.powerset, w t (δ x) := by
    haveI : NeZero x.1 := ⟨(hpos x hx).ne'⟩
    have hQ : 0 < c * x.1 ^ 2 := Nat.mul_pos
      (Nat.pos_of_ne_zero (NeZero.ne c)) (pow_pos (hpos x hx) _)
    haveI : NeZero (c * x.1 ^ 2 / g) := ⟨(Nat.div_pos
      (Nat.le_of_dvd hQ (hdiv x hx))
      (Nat.pos_of_ne_zero (NeZero.ne g))).ne'⟩
    let χ₀ : DirichletCharacter ℂ (c * x.1 ^ 2) :=
      changeLevel (Nat.div_dvd_of_dvd (hdiv x hx)) x.2 * ψ x.1
    have hθ : θ x = χ₀ := by
      simp only [θ, denominatorTwistedCharacterTotal, dif_pos (hdiv x hx), χ₀]
    have hδ : δ x = ⟨χ₀.conductor, χ₀.primitiveCharacter⟩ := by
      change denominatorPrimitiveDataTotal c g ψ x = _
      exact (denominatorPrimitiveDataTotal_eq c g ψ x (hdiv x hx)).trans (by rfl)
    have hsupport : removedConductorPrimes χ₀ ⊆ T := by
      change removedConductorPrimes
        (denominatorTwistedCharacter (Nat.div_dvd_of_dvd (hdiv x hx))
          x.2 neg (v x.1) (m x.1) (hm x.1) ξ) ⊆ (c * g).primeFactors
      exact actual_twisted_removedPrimes_subset_cg hc hs
        (Nat.div_mul_cancel (hdiv x hx)) (Nat.div_dvd_of_dvd (hdiv x hx))
        x.2 (hgauss x hx) neg (v x.1) (m x.1) (hm x.1) ξ
    rw [hθ, hδ]
    dsimp only [w, L]
    exact dirichletPolynomial_common_coefficients_norm_sq_le χ₀ T hsupport r a
  have hfiber (t : Finset ℕ) :
      (∑ x ∈ s, w t (δ x)) ≤ B * ∑ d ∈ s.image δ, w t d := by
    simpa only [δ, ψ, B, M, T] using
      actual_conductor_fiber_sum_le hc hs neg v m hm ξ s hpos hdiv hgauss
        (w t) (fun _ => sq_nonneg _)
  change (∑ x ∈ s, ‖∑ n ∈ r, a n * θ x (n : ZMod (c * x.1 ^ 2))‖ ^ 2) ≤
    L * B * ∑ t ∈ T.powerset, ∑ d ∈ s.image δ, w t d
  calc
    _ ≤ ∑ x ∈ s, L * ∑ t ∈ T.powerset, w t (δ x) :=
      Finset.sum_le_sum hpoint
    _ = L * ∑ t ∈ T.powerset, ∑ x ∈ s, w t (δ x) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ L * ∑ t ∈ T.powerset, B * ∑ d ∈ s.image δ, w t d :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hfiber t) hL
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

#print axioms actual_joint_common_coefficients_norm_sq_le
#print axioms masked_coefficient_energy_le

end EllipticFirstMoment
