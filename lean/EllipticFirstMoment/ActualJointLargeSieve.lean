import EllipticFirstMoment.ActualJointMoment
import EllipticFirstMoment.ClassicalLargeSieveConsequences

/-! # Integrating the actual joint moment and applying Gallagher

The only external estimate is the explicitly declared classical Gallagher
input. The conductor range, actual fiber multiplicity, common masks and
their complete small-power cost are supplied by project proofs.
-/

namespace EllipticFirstMoment

open DirichletCharacter MeasureTheory
open scoped BigOperators Classical

theorem LSeries_term_mul_divisibilityMask (a : ℕ → ℂ) (mask : Finset ℕ)
    (z : ℂ) (n : ℕ) :
    LSeries.term (fun n => a n * divisibilityMask mask n) z n =
      LSeries.term a z n * divisibilityMask mask n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn]
    ring

set_option maxHeartbeats 800000 in
theorem actual_joint_dirichletPolynomial_norm_sq_le
    {c c₁ g : ℕ} [NeZero c] [NeZero g]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (neg : Bool) (v m : ℕ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c)
    (s : Finset (Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)))
    (hpos : ∀ x ∈ s, 0 < x.1) (hdiv : ∀ x ∈ s, g ∣ c * x.1 ^ 2)
    (hgauss : ∀ x ∈ s, ∀ [NeZero (c * x.1 ^ 2 / g)],
      gaussSum x.2 ZMod.stdAddChar ≠ 0)
    (r : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) :
    let ψ := denominatorReciprocityTwists c neg v m hm ξ
    let θ := denominatorTwistedCharacterTotal c g ψ
    let δ := denominatorPrimitiveDataTotal c g ψ
    (∑ x ∈ s, ‖dirichletPolynomial (θ x) a r z‖ ^ 2) ≤
      ((c * g).primeFactors.powerset.card : ℝ) *
        ((2 ^ 8 * 3 ^ 8 * ∏ p ∈ (c * g).primeFactors, p).divisors.card : ℝ) ^ 2 *
          ∑ mask ∈ (c * g).primeFactors.powerset, ∑ d ∈ s.image δ,
            ‖dirichletPolynomial d.2 (fun n => a n * divisibilityMask mask n) r z‖ ^ 2 := by
  simpa only [dirichletPolynomial_eq_sum, LSeries_term_mul_divisibilityMask] using
    actual_joint_common_coefficients_norm_sq_le hc hs neg v m hm ξ s hpos hdiv hgauss
      r (LSeries.term a z)

set_option maxHeartbeats 800000 in
theorem actual_joint_dirichletPolynomial_integral_le
    {c c₁ g : ℕ} [NeZero c] [NeZero g]
    (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
    (neg : Bool) (v m : ℕ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c)
    (s : Finset (Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)))
    (hpos : ∀ x ∈ s, 0 < x.1) (hdiv : ∀ x ∈ s, g ∣ c * x.1 ^ 2)
    (hgauss : ∀ x ∈ s, ∀ [NeZero (c * x.1 ^ 2 / g)],
      gaussSum x.2 ZMod.stdAddChar ≠ 0)
    (r : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) (u v₀ : ℝ) :
    let ψ := denominatorReciprocityTwists c neg v m hm ξ
    let θ := denominatorTwistedCharacterTotal c g ψ
    let δ := denominatorPrimitiveDataTotal c g ψ
    (∑ x ∈ s, ∫ t : ℝ in Set.Icc u v₀,
      ‖dirichletPolynomial (θ x) a r (z + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      ((c * g).primeFactors.powerset.card : ℝ) *
        ((2 ^ 8 * 3 ^ 8 * ∏ p ∈ (c * g).primeFactors, p).divisors.card : ℝ) ^ 2 *
          ∑ mask ∈ (c * g).primeFactors.powerset, ∑ d ∈ s.image δ,
            ∫ t : ℝ in Set.Icc u v₀,
              ‖dirichletPolynomial d.2 (fun n => a n * divisibilityMask mask n) r
                (z + (t : ℂ) * Complex.I)‖ ^ 2 := by
  dsimp only
  let ψ := denominatorReciprocityTwists c neg v m hm ξ
  let θ := denominatorTwistedCharacterTotal c g ψ
  let δ := denominatorPrimitiveDataTotal c g ψ
  let T := (c * g).primeFactors.powerset
  let B : ℝ := (T.card : ℝ) *
    ((2 ^ 8 * 3 ^ 8 * ∏ p ∈ (c * g).primeFactors, p).divisors.card : ℝ) ^ 2
  let f (x : Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)) (t : ℝ) : ℝ :=
    ‖dirichletPolynomial (θ x) a r (z + (t : ℂ) * Complex.I)‖ ^ 2
  let h (mask : Finset ℕ) (d : Σ q : ℕ, DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
    ‖dirichletPolynomial d.2 (fun n => a n * divisibilityMask mask n) r
      (z + (t : ℂ) * Complex.I)‖ ^ 2
  have hf (x) : IntegrableOn (f x) (Set.Icc u v₀) :=
    dirichletPolynomial_vertical_sq_integrableOn (θ x) a r z u v₀
  have hh (mask d) : IntegrableOn (h mask d) (Set.Icc u v₀) :=
    dirichletPolynomial_vertical_sq_integrableOn d.2
      (fun n => a n * divisibilityMask mask n) r z u v₀
  have hpoint (t : ℝ) : (∑ x ∈ s, f x t) ≤
      B * ∑ mask ∈ T, ∑ d ∈ s.image δ, h mask d t := by
    exact actual_joint_dirichletPolynomial_norm_sq_le hc hs neg v m hm ξ
      s hpos hdiv hgauss r a (z + (t : ℂ) * Complex.I)
  change (∑ x ∈ s, ∫ t : ℝ in Set.Icc u v₀, f x t) ≤
    B * ∑ mask ∈ T, ∑ d ∈ s.image δ, ∫ t : ℝ in Set.Icc u v₀, h mask d t
  calc
    _ = ∫ t : ℝ in Set.Icc u v₀, ∑ x ∈ s, f x t :=
      (integral_finsetSum s (fun x _ => hf x)).symm
    _ ≤ ∫ t : ℝ in Set.Icc u v₀,
        B * ∑ mask ∈ T, ∑ d ∈ s.image δ, h mask d t := by
      apply integral_mono
        (integrable_finsetSum s (fun x _ => hf x))
        ((integrable_finsetSum T (fun mask _ =>
          integrable_finsetSum (s.image δ) (fun d _ => hh mask d))).const_mul B)
      exact hpoint
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum T (fun mask _ =>
        integrable_finsetSum (s.image δ) (fun d _ => hh mask d))]
      congr 1
      apply Finset.sum_congr rfl
      intro mask _
      exact integral_finsetSum (s.image δ) (fun d _ => hh mask d)

section Uniform

attribute [local irreducible] Nat.primeFactors Nat.divisors

set_option maxHeartbeats 800000 in
/-- The actual joint hybrid moment, conditional only on the classical
Gallagher input. Its constant precedes every arithmetic parameter,
character family, common coefficient sequence and vertical translate. -/
theorem actual_joint_hybrid_large_sieve
    (hLS : GallagherHybridLargeSieveInput) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c c₁ g : ℕ) [NeZero c] [NeZero g]
        (hc : c = (2 ^ 7 * 3 ^ 7) * c₁) (hs : Squarefree c₁)
        (neg : Bool) (v m : ℕ → ℕ) [∀ k, NeZero (m k)]
        (hm : ∀ k, 8 * m k ∣ c * k ^ 2) (ξ : DirichletCharacter ℂ c)
        (s : Finset (Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)))
        (hpos : ∀ x ∈ s, 0 < x.1) (hdiv : ∀ x ∈ s, g ∣ c * x.1 ^ 2)
        (hgauss : ∀ x ∈ s, ∀ [NeZero (c * x.1 ^ 2 / g)],
          gaussSum x.2 ZMod.stdAddChar ≠ 0)
        (K P : ℕ) (hK : 0 < K) (hP : 0 < P) (hk : ∀ x ∈ s, x.1 ≤ 2 * K)
        (H : ℝ) (hH : 1 < H) (r : Finset ℕ) (hr : r ⊆ Finset.Ioc P (2 * P))
        (a : ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ n ∈ r, ‖a n‖ ≤ A)
        (z : ℂ) (hz : z.re = 1 / 2),
        let θ := denominatorTwistedCharacterTotal c g
          (denominatorReciprocityTwists c neg v m hm ξ)
        (∑ x ∈ s, ∫ t : ℝ in Set.Icc (-H) H,
          ‖dirichletPolynomial (θ x) a r (z + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * ((c * g : ℕ) : ℝ) ^ η *
            (((4 * c * K ^ 2 : ℕ) : ℝ) ^ 2 * H + 2 * P) * A ^ 2 := by
  obtain ⟨C, hC, hlarge⟩ := gallagher_hybrid_criticalLine hLS
  obtain ⟨D, hD, hcount⟩ := conductor_ratio_masks_square_subpolynomial
    (2 ^ 8 * 3 ^ 8) (by decide) hη
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro c c₁ g hc0 hg0 hc hs neg v m hm0 hm ξ s hpos hdiv hgauss
    K P hK hP hk H hH r hr a A hA ha z hz
  dsimp only
  let ψ := denominatorReciprocityTwists c neg v m hm ξ
  let δ := denominatorPrimitiveDataTotal c g ψ
  let T := (c * g).primeFactors.powerset
  let L : ℝ := T.card
  let M := 2 ^ 8 * 3 ^ 8 * ∏ p ∈ (c * g).primeFactors, p
  let V : ℝ := ((4 * c * K ^ 2 : ℕ) : ℝ) ^ 2 * H + 2 * P
  have hHpos : 0 < H := lt_trans zero_lt_one hH
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hQ : 0 < 4 * c * K ^ 2 := by
    exact Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.pos_of_ne_zero (NeZero.ne c))) (pow_pos hK _)
  have hrange : IsPrimitiveCharacterRange (4 * c * K ^ 2) (s.image δ) :=
    denominatorPrimitiveDataTotal_image_range ψ s hpos hdiv K hk
  have hmask (mask : Finset ℕ) :
      (∑ d ∈ s.image δ, ∫ t : ℝ in Set.Icc (-H) H,
        ‖dirichletPolynomial d.2 (fun n => a n * divisibilityMask mask n) r
          (z + (t : ℂ) * Complex.I)‖ ^ 2) ≤ C * V * A ^ 2 := by
    apply hlarge (4 * c * K ^ 2) P hQ hP H hH (s.image δ) hrange
      r hr (fun n => a n * divisibilityMask mask n) A hA
    · intro n hn
      calc
        _ ≤ ‖a n‖ := by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (divisibilityMask_norm_le_one mask n)
        _ ≤ A := ha n hn
    · exact hz
  have hcost : (M.divisors.card : ℝ) ^ 2 * L ^ 2 ≤
      D * ((c * g : ℕ) : ℝ) ^ η := by
    have h := hcount (c * g) (Nat.mul_pos
      (Nat.pos_of_ne_zero (NeZero.ne c)) (Nat.pos_of_ne_zero (NeZero.ne g)))
    simpa only [Nat.cast_mul, Nat.cast_pow] using h
  calc
    _ ≤ L * (M.divisors.card : ℝ) ^ 2 *
        ∑ mask ∈ T, ∑ d ∈ s.image δ, ∫ t : ℝ in Set.Icc (-H) H,
          ‖dirichletPolynomial d.2 (fun n => a n * divisibilityMask mask n) r
            (z + (t : ℂ) * Complex.I)‖ ^ 2 :=
      actual_joint_dirichletPolynomial_integral_le hc hs neg v m hm ξ
        s hpos hdiv hgauss r a z (-H) H
    _ ≤ L * (M.divisors.card : ℝ) ^ 2 * (L * (C * V * A ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [L]; positivity)
      exact (Finset.sum_le_sum (fun mask _ => hmask mask)).trans_eq (by simp [L])
    _ = (C * ((M.divisors.card : ℝ) ^ 2 * L ^ 2)) * (V * A ^ 2) := by ring
    _ ≤ (C * (D * ((c * g : ℕ) : ℝ) ^ η)) * (V * A ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hC.le)
        (mul_nonneg hV (sq_nonneg A))
    _ = _ := by dsimp only [V]; ring

end Uniform

#print axioms actual_joint_dirichletPolynomial_integral_le
#print axioms actual_joint_hybrid_large_sieve

end EllipticFirstMoment
