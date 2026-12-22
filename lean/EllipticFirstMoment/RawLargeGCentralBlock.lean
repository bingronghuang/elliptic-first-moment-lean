import EllipticFirstMoment.RawLargeGDivisorTotal
import EllipticFirstMoment.RawDyadicEpsilonAbsorption

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# The original large-g central block over all signed frequencies

The original dyadic profile cuts the finite signed support to
K<|k|<4K. The exact divisor cutoff remains inside each frequency.
The four central monomials inherit the same J^(-1/2) factor.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open Set
open scoped BigOperators Classical SchwartzMap

noncomputable def rawLargeGCentralPointwiseBlock
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εK H P K J : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (ε : ℤ)
    (T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ k ∈ T, (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
    rawLargeGCentralSignedFrequency w X Y (|(k : ℝ)| / K) εK H P J G k ε R b

theorem rawLargeGCentralPointwiseBlock_bound
    (hMS : DirichletMeanSquareInput) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (divisorPower B : ℕ) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hδ₁ : 2 * δ ≤ 1) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y εK : ℝ, 0 ≤ X → 0 ≤ Y → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K J : ℝ, 0 < H → 1 ≤ P → 0 < K → 0 < J →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ → c₀.Coprime c₁ → Squarefree c₁ →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ T : Finset ℤ, ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ‖rawLargeGCentralPointwiseBlock w X Y εK H P K J G ε T R b‖ ≤
        (((1 / (2 * Real.pi)) ^ 2 : ℝ) *
          (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
            (1 + X + Y) ^ B) * (Real.sqrt H / P) *
          (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * δ) * P ^ δ *
          K * (c : ℝ) ^ (2 * η) * (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
          Real.sqrt (16 * (c : ℝ) * K ^ 2 + P)) / Real.sqrt J := by
  obtain ⟨S, C_V, hC_V, hfreq⟩ := rawLargeGCentralSignedFrequency_bound
    hMS c₀ hc₀ divisorPower B hδ hδ₁
  obtain ⟨C_D, hC_D, hweight⟩ := rawLargeGDivisorTotal_frequency_sum hη
  refine ⟨S, C_V * C_D, mul_pos hC_V hC_D, ?_⟩
  intro X Y εK hX hY hεK w H P K J hH hP hK hJ c c₁ _ hc hc₁ hcop hsf
    ε hε T R hR C_b hC_b b hb G hG
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  let T₀ := T.filter (fun k : ℤ => RawDyadic.positiveProfile (|(k : ℝ)| / K) ≠ 0)
  have hband (k : ℤ) (hk : k ∈ T₀) :
      K < (k.natAbs : ℝ) ∧ (k.natAbs : ℝ) < 4 * K := by
    have hs := RawDyadic.positiveProfile_support (Finset.mem_filter.mp hk).2
    constructor
    · simpa only [one_mul, Nat.cast_natAbs, Int.cast_abs] using (lt_div_iff₀ hK).mp hs.1
    · simpa only [Nat.cast_natAbs, Int.cast_abs] using (div_lt_iff₀ hK).mp hs.2
  have hzero (k : ℤ) (hk : k ∈ T₀) : k ≠ 0 := by
    intro h
    subst k
    have hz := (hband 0 hk).1
    norm_num at hz
    linarith
  have hbox (k : ℤ) (hk : k ∈ T₀) : |(k : ℝ)| ≤ 4 * K := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (hband k hk).2.le
  let F (k : ℤ) := (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
    rawLargeGCentralSignedFrequency w X Y (|(k : ℝ)| / K) εK H P J G k ε R b
  let A₀ := P ^ (-(3 / 2 : ℝ)) * ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
    (C_V * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
      (1 + X + Y) ^ B) * Real.sqrt (H * P) * P ^ δ
  let A := A₀ * (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * δ)
  have hA₀ : 0 ≤ A₀ := by
    have hw := apply_nonneg (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
    dsimp only [A₀]
    positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hF (k : ℤ) (hk : k ∈ T₀) :
      ‖F k‖ ≤ A * (Real.sqrt (c.gcd k.natAbs) * rawLargeGDivisorTotal c k.natAbs P δ J) := by
    have hs := RawDyadic.positiveProfile_support (Finset.mem_filter.mp hk).2
    have hκ : |(k : ℝ)| / K ∈ Icc (1 : ℝ) 4 := ⟨hs.1.le, hs.2.le⟩
    have hphase :
        (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ) ≤
          (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * δ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_left (pow_nonneg hH.le 3) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hK.le (hband k hk).1.le 2) (mul_nonneg hcR.le hPpos.le)
    have hB := hfreq X Y (|(k : ℝ)| / K) εK hX hY hκ hεK w H P J hH hP
      c c₁ hc hc₁ hcop hsf k (hzero k hk) ε hε R hR C_b hC_b b hb G hG
    calc
      _ ≤ ‖rawLargeGCentralSignedFrequency w X Y (|(k : ℝ)| / K) εK H P J G k ε R b‖ := by
        dsimp only [F]
        rw [norm_mul, Complex.norm_of_nonneg (RawDyadic.positiveProfile_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (RawDyadic.positiveProfile_le_one _)
      _ ≤ _ := hB.trans (by
        calc
          _ = (A₀ * (1 + H ^ 3 / ((c : ℝ) * P * (k.natAbs : ℝ) ^ 2)) ^ (1 / 2 + 2 * δ)) *
              (Real.sqrt (c.gcd k.natAbs) * rawLargeGDivisorTotal c k.natAbs P δ J) := by
            dsimp only [A₀]
            ring
          _ ≤ A * (Real.sqrt (c.gcd k.natAbs) * rawLargeGDivisorTotal c k.natAbs P δ J) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphase hA₀)
              (mul_nonneg (Real.sqrt_nonneg _) (rawLargeGDivisorTotal_nonneg c k.natAbs P δ J)))
  have hfilter : (∑ k ∈ T, F k) = ∑ k ∈ T₀, F k := by
    dsimp only [T₀]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : RawDyadic.positiveProfile (|(k : ℝ)| / K) = 0
    · rw [if_neg (not_not_intro h)]
      simp only [F, h, Complex.ofReal_zero, zero_mul]
    · rw [if_pos h]
  change ‖∑ k ∈ T, F k‖ ≤ _
  rw [hfilter]
  calc
    _ ≤ ∑ k ∈ T₀, A * (Real.sqrt (c.gcd k.natAbs) * rawLargeGDivisorTotal c k.natAbs P δ J) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hF)
    _ = A * ∑ k ∈ T₀, Real.sqrt (c.gcd k.natAbs) * rawLargeGDivisorTotal c k.natAbs P δ J := by
      rw [Finset.mul_sum]
    _ ≤ A * ((C_D * K * (c : ℝ) ^ (2 * η) *
        (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
          Real.sqrt (16 * (c : ℝ) * K ^ 2 + P)) / Real.sqrt J) :=
      mul_le_mul_of_nonneg_left
        (hweight c (NeZero.pos c) K P δ J hK hδ.le hJ T₀ hzero hbox) hA
    _ = _ := by
      dsimp only [A, A₀]
      calc
        _ = (((1 / (2 * Real.pi)) ^ 2 : ℝ) *
            ((C_V * C_D) * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
              (1 + X + Y) ^ B) * (P ^ (-(3 / 2 : ℝ)) * Real.sqrt (H * P)) *
            (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * δ) * P ^ δ *
            K * (c : ℝ) ^ (2 * η) * (16 * (c : ℝ) * K ^ 2) ^ (η + 2 * δ) *
            Real.sqrt (16 * (c : ℝ) * K ^ 2 + P)) / Real.sqrt J := by ring
        _ = _ := by rw [rawNonprincipal_original_normalization hH.le hPpos]

/-- Epsilon absorption preserves the cutoff factor exactly. The
constant depends only on the fixed period, divisor exponent and t. -/
theorem rawLargeGCentralPointwiseBlock_monomial_bound
    (hMS : DirichletMeanSquareInput) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (divisorPower B : ℕ) {t : ℝ} (ht : 0 < t) (htmax : t ≤ 1 / 4) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y εK : ℝ, 0 ≤ X → 0 ≤ Y → (εK = 1 ∨ εK = -1) →
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ H P K J : ℝ, 1 / 2 ≤ H → 1 ≤ P → 1 / 2 ≤ K → 0 < J →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ → c₀.Coprime c₁ → Squarefree c₁ →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ T : Finset ℤ, ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ‖rawLargeGCentralPointwiseBlock w X Y εK H P K J G ε T R b‖ ≤
        (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
          (1 + X + Y) ^ B) * ((c : ℝ) ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t)) *
          (Real.sqrt (c : ℝ) * Real.sqrt H * K ^ 2 / P + Real.sqrt H * K / Real.sqrt P +
            H ^ 2 * K / P ^ (3 / 2 : ℝ) + H ^ 2 / (Real.sqrt (c : ℝ) * P)) / Real.sqrt J := by
  obtain ⟨S, C₀, hC₀, hblock⟩ := rawLargeGCentralPointwiseBlock_bound hMS c₀ hc₀ divisorPower B
    ht ht (show 2 * t ≤ 1 by linarith)
  refine ⟨S, 768 * ((1 / (2 * Real.pi)) ^ 2) * C₀, by positivity, ?_⟩
  intro X Y εK hX hY hεK w H P K J hH hP hK hJ c c₁ _ hc hc₁ hcop hsf
    ε hε T R hR C_b hC_b b hb G hG
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := by linarith
  have hshape := raw_dyadic_nonprincipal_factor_le
    (Nat.cast_le.mpr (NeZero.pos c)) hP hH hK ht.le htmax
  have hsem := apply_nonneg (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hshape
      (show 0 ≤ ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
        (C₀ * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) by positivity))
    (Real.sqrt_nonneg J)
  refine (hblock X Y εK hX hY hεK w H P K J hH0 hP hK0 hJ c c₁ hc hc₁ hcop hsf
    ε hε T R hR C_b hC_b b hb G hG).trans ?_
  convert hm using 1 <;> ring

#print axioms rawLargeGCentralPointwiseBlock
#print axioms rawLargeGCentralPointwiseBlock_bound
#print axioms rawLargeGCentralPointwiseBlock_monomial_bound

end EllipticFirstMoment
