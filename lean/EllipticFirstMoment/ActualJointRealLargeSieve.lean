import EllipticFirstMoment.ActualJointLargeSieve
import EllipticFirstMoment.RealDyadicLargeSieve

/-! # The actual joint large sieve at real dyadic lengths

Both `K` and `P` may be arbitrary positive reals. An empty denominator
family is treated directly; otherwise an actual positive integer `k ≤ 2K`
controls the ceiling used for the primitive-conductor cutoff.
-/

namespace EllipticFirstMoment

open DirichletCharacter MeasureTheory
open scoped BigOperators Classical

theorem denominatorPrimitiveDataTotal_image_range_real
    {c g : ℕ} [NeZero c]
    (ψ : ∀ k : ℕ, DirichletCharacter ℂ (c * k ^ 2))
    (s : Finset (Σ k : ℕ, DirichletCharacter ℂ (c * k ^ 2 / g)))
    (hpos : ∀ x ∈ s, 0 < x.1) (hdiv : ∀ x ∈ s, g ∣ c * x.1 ^ 2)
    (K : ℝ) (hK : 0 < K) (hk : ∀ x ∈ s, (x.1 : ℝ) ≤ 2 * K) :
    IsPrimitiveCharacterRange ⌈4 * (c : ℝ) * K ^ 2⌉₊
      (s.image (denominatorPrimitiveDataTotal c g ψ)) := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  rw [denominatorPrimitiveDataTotal_eq c g ψ x (hdiv x hx)]
  let χ := changeLevel (Nat.div_dvd_of_dvd (hdiv x hx)) x.2 * ψ x.1
  haveI : NeZero x.1 := ⟨(hpos x hx).ne'⟩
  change 0 < χ.conductor ∧ χ.conductor ≤ ⌈4 * (c : ℝ) * K ^ 2⌉₊ ∧
    χ.primitiveCharacter.IsPrimitive
  refine ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, ?_, χ.primitiveCharacter_isPrimitive⟩
  apply (Nat.cast_le (α := ℝ)).mp
  have hcond := (Nat.cast_le (α := ℝ)).mpr
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (c * x.1 ^ 2))) χ.conductor_dvd_level)
  have hcond' : (χ.conductor : ℝ) ≤ (c : ℝ) * (x.1 : ℝ) ^ 2 := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hcond
  calc
    _ ≤ (c : ℝ) * (x.1 : ℝ) ^ 2 := hcond'
    _ ≤ (c : ℝ) * (2 * K) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hk x hx) 2) (Nat.cast_nonneg c)
    _ = 4 * (c : ℝ) * K ^ 2 := by ring
    _ ≤ _ := Nat.le_ceil _

section Uniform

attribute [local irreducible] Nat.primeFactors Nat.divisors

set_option maxHeartbeats 1000000 in
/-- A uniform actual joint hybrid moment for every real `K,P > 0` and
`T ≥ 1`, including arbitrary common vertical translation. The sole
external input is the explicitly recorded classical Gallagher theorem. -/
theorem actual_joint_hybrid_real_dyadic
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
        (K P : ℝ) (hK : 0 < K) (hP : 0 < P) (hk : ∀ x ∈ s, (x.1 : ℝ) ≤ 2 * K)
        (T : ℝ) (hT : 1 ≤ T) (r : Finset ℕ)
        (hr : ∀ n ∈ r, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P)
        (a : ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ n ∈ r, ‖a n‖ ≤ A)
        (z : ℂ) (hz : z.re = 1 / 2),
        let θ := denominatorTwistedCharacterTotal c g
          (denominatorReciprocityTwists c neg v m hm ξ)
        (∑ x ∈ s, ∫ t : ℝ in Set.Icc (-T) T,
          ‖dirichletPolynomial (θ x) a r (z + (t : ℂ) * Complex.I)‖ ^ 2) ≤
          C * ((c * g : ℕ) : ℝ) ^ η * ((c : ℝ) ^ 2 * K ^ 4 * T + P) * A ^ 2 := by
  obtain ⟨C, hC, hlarge⟩ := gallagher_hybrid_real_dyadic hLS
  obtain ⟨D, hD, hcount⟩ := conductor_ratio_masks_square_subpolynomial
    (2 ^ 8 * 3 ^ 8) (by decide) hη
  refine ⟨64 * C * D, by positivity, ?_⟩
  intro c c₁ g hc0 hg0 hc hs neg v m hm0 hm ξ s hpos hdiv hgauss
    K P hK hP hk T hT r hr a A hA ha z hz
  dsimp only
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hcgpos : (0 : ℝ) < (c * g : ℕ) := by
    exact_mod_cast (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne c))
      (Nat.pos_of_ne_zero (NeZero.ne g)))
  by_cases hempty : s = ∅
  · simp only [hempty, Finset.sum_empty]
    positivity
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hkone : (1 : ℝ) ≤ x₀.1 := by exact_mod_cast hpos x₀ hx₀
  have hcOne : (1 : ℝ) ≤ c := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hKsq : (1 : ℝ) ≤ 4 * K ^ 2 := by
    have := hk x₀ hx₀
    nlinarith [sq_nonneg (K - 1 / 2)]
  have hcutoff : (1 : ℝ) ≤ 4 * (c : ℝ) * K ^ 2 := by
    calc
      1 ≤ 4 * K ^ 2 := hKsq
      _ = 1 * (4 * K ^ 2) := by ring
      _ ≤ (c : ℝ) * (4 * K ^ 2) :=
        mul_le_mul_of_nonneg_right hcOne (by positivity)
      _ = _ := by ring
  let Q := ⌈4 * (c : ℝ) * K ^ 2⌉₊
  have hQ : 0 < Q := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hcutoff)
  have hQupper : (Q : ℝ) ≤ 8 * (c : ℝ) * K ^ 2 := by
    have h := (Nat.ceil_lt_add_one (lt_of_lt_of_le zero_lt_one hcutoff).le).le
    dsimp [Q]
    linarith
  have hQsq : (Q : ℝ) ^ 2 ≤ 64 * (c : ℝ) ^ 2 * K ^ 4 := by
    calc
      _ ≤ (8 * (c : ℝ) * K ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg Q) hQupper 2
      _ = _ := by ring
  let ψ := denominatorReciprocityTwists c neg v m hm ξ
  let δ := denominatorPrimitiveDataTotal c g ψ
  let masks := (c * g).primeFactors.powerset
  let L : ℝ := masks.card
  let M := 2 ^ 8 * 3 ^ 8 * ∏ p ∈ (c * g).primeFactors, p
  let V : ℝ := (Q : ℝ) ^ 2 * T + P
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hVbound : V ≤ 64 * ((c : ℝ) ^ 2 * K ^ 4 * T + P) := by
    calc
      _ ≤ (64 * (c : ℝ) ^ 2 * K ^ 4) * T + 64 * P :=
        add_le_add (mul_le_mul_of_nonneg_right hQsq hTpos.le) (by linarith)
      _ = _ := by ring
  have hrange : IsPrimitiveCharacterRange Q (s.image δ) :=
    denominatorPrimitiveDataTotal_image_range_real ψ s hpos hdiv K hK hk
  have hmask (mask : Finset ℕ) :
      (∑ d ∈ s.image δ, ∫ t : ℝ in Set.Icc (-T) T,
        ‖dirichletPolynomial d.2 (fun n => a n * divisibilityMask mask n) r
          (z + (t : ℂ) * Complex.I)‖ ^ 2) ≤ C * V * A ^ 2 := by
    apply hlarge Q hQ P T hP hT (s.image δ) hrange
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
        ∑ mask ∈ masks, ∑ d ∈ s.image δ, ∫ t : ℝ in Set.Icc (-T) T,
          ‖dirichletPolynomial d.2 (fun n => a n * divisibilityMask mask n) r
            (z + (t : ℂ) * Complex.I)‖ ^ 2 :=
      actual_joint_dirichletPolynomial_integral_le hc hs neg v m hm ξ
        s hpos hdiv hgauss r a z (-T) T
    _ ≤ L * (M.divisors.card : ℝ) ^ 2 * (L * (C * V * A ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [L]; positivity)
      exact (Finset.sum_le_sum (fun mask _ => hmask mask)).trans_eq (by simp [L])
    _ = (C * ((M.divisors.card : ℝ) ^ 2 * L ^ 2)) * (V * A ^ 2) := by ring
    _ ≤ (C * (D * ((c * g : ℕ) : ℝ) ^ η)) * (V * A ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hC.le)
        (mul_nonneg hV (sq_nonneg A))
    _ = (C * D) * ((c * g : ℕ) : ℝ) ^ η * V * A ^ 2 := by ring
    _ ≤ (C * D) * ((c * g : ℕ) : ℝ) ^ η *
        (64 * ((c : ℝ) ^ 2 * K ^ 4 * T + P)) * A ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hVbound (by positivity)) (sq_nonneg A)
    _ = _ := by ring

end Uniform

#print axioms denominatorPrimitiveDataTotal_image_range_real
#print axioms actual_joint_hybrid_real_dyadic

end EllipticFirstMoment
