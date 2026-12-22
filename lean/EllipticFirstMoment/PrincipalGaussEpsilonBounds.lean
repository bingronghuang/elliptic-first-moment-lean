import EllipticFirstMoment.PrincipalGaussWeightedFiber

/-! # Epsilon bounds for the actual principal Gauss weights

The exponents are specialized with `δ = min(ε/4,1/4)`. A nonempty
dyadic family gives `1 ≤ 2K`; this handles `K < 1` without imposing an
extra cutoff assumption. Empty families are treated separately.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

theorem dyadic_small_powers_le_with_offset
    {c : ℕ} (hc : 0 < c) {K a b ε u : ℝ}
    (hK : 0 < K) (hhalf : 1 ≤ 2 * K) (hb : 0 ≤ b)
    (haε : a ≤ ε) (hbε : b ≤ ε) :
    (c : ℝ) ^ a * K ^ (u + b) ≤
      (2 : ℝ) ^ ε * ((c : ℝ) * K) ^ ε * K ^ u := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcpow := Real.rpow_le_rpow_of_exponent_le hc1 haε
  have hKpow : K ^ b ≤ (2 : ℝ) ^ ε * K ^ ε := by
    calc
      _ ≤ (2 * K) ^ b :=
        Real.rpow_le_rpow hK.le (by linarith) hb
      _ ≤ (2 * K) ^ ε := Real.rpow_le_rpow_of_exponent_le hhalf hbε
      _ = _ := Real.mul_rpow (by norm_num) hK.le
  have hprod := mul_le_mul hcpow hKpow (Real.rpow_nonneg hK.le _)
    (Real.rpow_nonneg hcR.le _)
  calc
    _ = ((c : ℝ) ^ a * K ^ b) * K ^ u := by
      rw [Real.rpow_add hK]
      ring
    _ ≤ ((c : ℝ) ^ ε * ((2 : ℝ) ^ ε * K ^ ε)) * K ^ u :=
      mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hK.le _)
    _ = _ := by
      rw [Real.mul_rpow hcR.le hK.le]
      ring

/-- The total principal Gauss weight with a constant depending only on
the requested epsilon. The original finite family and full dyadic
interval are retained. -/
theorem principalGaussFamilyWeight_epsilon_dyadic_sum
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℕ) [NeZero c] (hd : d ∣ c)
      (ξ : DirichletCharacter ℂ d) (K : ℝ), 0 < K →
      ∀ S : Finset (PrincipalGaussFamilyDatum c),
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1) →
      (∀ x ∈ S, K < ((x.1 : ℕ) : ℝ) ∧ ((x.1 : ℕ) : ℝ) ≤ 2 * K) →
      (∑ x ∈ S, principalGaussFamilyWeight x) ≤ C * ((c : ℝ) * K) ^ ε := by
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδbound : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨D, hD, hbound⟩ := principalGaussFamilyWeight_uniform_dyadic_sum hδ
  refine ⟨D * (2 : ℝ) ^ ε, mul_pos hD (Real.rpow_pos_of_pos (by norm_num) ε), ?_⟩
  intro c d _ hd ξ K hK S hprincipal hinterval
  by_cases hS : S = ∅
  · subst S
    simp only [Finset.sum_empty]
    positivity
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hk1 : (1 : ℝ) ≤ (x.1 : ℕ) := by exact_mod_cast x.1.pos
    have hhalf : 1 ≤ 2 * K := hk1.trans (hinterval x hx).2
    have hsmall : (c : ℝ) ^ δ * K ^ (3 * δ) ≤
        (2 : ℝ) ^ ε * ((c : ℝ) * K) ^ ε := by
      simpa only [zero_add, Real.rpow_zero, mul_one] using
        (dyadic_small_powers_le_with_offset (Nat.pos_of_ne_zero (NeZero.ne c))
          (a := δ) (b := 3 * δ) (ε := ε) (u := 0) hK hhalf
          (by positivity) (by linarith) (by linarith))
    exact (hbound c d hd ξ K hK S hprincipal hinterval).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsmall hD.le)

/-- The actual maximal weighted primitive-output fiber in the epsilon
form used by the manuscript. Only the full primitive output is fixed;
no parity or class-count condition is assumed. -/
theorem principalGaussFamilyWeight_epsilon_primitive_fiber
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℕ) [NeZero c], 2 ∣ c → d ∣ c →
      ∀ (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
        (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
        (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2) (K : ℝ), 0 < K →
      ∀ S : Finset (PrincipalGaussFamilyDatum c),
      (∀ x ∈ S, K < ((x.1 : ℕ) : ℝ) ∧ ((x.1 : ℕ) : ℝ) ≤ 2 * K) →
      (∀ x ∈ S, 2 ^ v x.1 * m x.1 = c * (x.1 : ℕ)) →
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1) →
      ∀ ω : Σ f : ℕ, DirichletCharacter ℂ f,
      (∀ x ∈ S, principalGaussFamilyPrimitiveData neg v m hm ψ x = ω) →
      (∑ x ∈ S, principalGaussFamilyWeight x) ≤
        C * ((c : ℝ) * K) ^ ε * K ^ (-1 / 4 : ℝ) := by
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδbound : δ ≤ ε / 4 := min_le_left _ _
  have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨D, hD, hbound⟩ := principalGaussFamilyWeight_uniform_primitive_fiber hδ hδhalf
  refine ⟨D * (2 : ℝ) ^ ε, mul_pos hD (Real.rpow_pos_of_pos (by norm_num) ε), ?_⟩
  intro c d _ hc2 hd ξ ψ neg v m _ hm K hK S hinterval hmk hprincipal ω hω
  by_cases hS : S = ∅
  · subst S
    simp only [Finset.sum_empty]
    positivity
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hk1 : (1 : ℝ) ≤ (x.1 : ℕ) := by exact_mod_cast x.1.pos
    have hhalf : 1 ≤ 2 * K := hk1.trans (hinterval x hx).2
    have hsmall : (c : ℝ) ^ (2 * δ) * K ^ (-1 / 4 + 5 * δ / 2) ≤
        (2 : ℝ) ^ ε * ((c : ℝ) * K) ^ ε * K ^ (-1 / 4 : ℝ) :=
      dyadic_small_powers_le_with_offset (Nat.pos_of_ne_zero (NeZero.ne c))
        hK hhalf (by positivity) (by linarith) (by linarith)
    exact (hbound c d hc2 hd ξ ψ neg v m hm K hK S hinterval hmk hprincipal ω hω).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsmall hD.le)

#print axioms dyadic_small_powers_le_with_offset
#print axioms principalGaussFamilyWeight_epsilon_dyadic_sum
#print axioms principalGaussFamilyWeight_epsilon_primitive_fiber

end EllipticFirstMoment
