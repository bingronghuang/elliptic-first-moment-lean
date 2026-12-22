import EllipticFirstMoment.RawOriginalCharacterExpansion
import EllipticFirstMoment.RawPrincipalGaussTotal

set_option autoImplicit false

/-! # Actual periodic Fourier coefficients in the principal branch

The coefficient is the one in the original signed-frequency expansion.
For each divisor g of c |k|², d₀ is its divisibility cube root, and the
periodic branch e divides c/gcd(c,d₀). Every ξ and ψ is retained. The
principal χ fiber is estimated separately for each ξ, before using the
proved L1 bound for the actual inverse-index Fourier coefficients.

The resulting weight includes 1/(d₀e), and the estimates retain the
original sqrt(gcd(c,|k|)) through the Rankin sum. No coefficient L1
estimate, character-fiber estimate, or divisor-weight sum is an input.
The h,r sums and their oscillatory amplitudes are separate from this
arithmetic coefficient theorem.

Development source outside batch 009; compilation and axiom audit pending.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

/-- Cancel the strictly positive original gcd multiplier only inside
one principal character fiber. It is restored by the actual Fourier L1
estimate, rather than supplied as a hypothesis on arbitrary coefficients. -/
theorem rawPrincipal_unweighted_divisor_fiber_sum_le
    {c n m : ℕ} [NeZero c] [NeZero n] [NeZero m]
    (ξ : DirichletCharacter ℂ m) (g : (c * n ^ 2).divisors) :
    (∑ χ ∈ principalMellinCharacters (c * n ^ 2 / g.val) m ξ,
      divisorGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * n ^ 2))) ≤
      ((c * n ^ 2).divisors.card : ℝ) ^ 3 /
        Real.sqrt (rawPrincipalDenominator c n : ℝ) := by
  have hs : 0 < Real.sqrt (c.gcd n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.gcd_pos_of_pos_left n (NeZero.pos c))
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    _ = ∑ χ ∈ principalMellinCharacters (c * n ^ 2 / g.val) m ξ,
        rawPrincipalGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * n ^ 2)) := by
      simp only [rawPrincipalGaussWeight, Finset.mul_sum]
    _ ≤ ((c * n ^ 2).divisors.card : ℝ) ^ 3 *
        rawPrincipalDenominatorWeight c n :=
      rawPrincipalGaussWeight_divisor_fiber_sum_le (NeZero.pos m) ξ g
    _ = _ := by unfold rawPrincipalDenominatorWeight; ring

/-- The actual principal coefficient weight at one g,e branch.
The order ξ,ψ,χ allows the χ fiber to depend on each ξ. -/
noncomputable def rawPrincipalFourierBranchWeight
    {c n m : ℕ} [NeZero c] [NeZero n] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ)
    (g : (c * n ^ 2).divisors) (e : ℕ) : ℝ := by
  letI : NeZero (c * n ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  exact ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
    ∑ χ ∈ principalMellinCharacters (c * n ^ 2 / g.val) m ξ,
      ‖rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e
        (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ‖ /
          ((cubeDivisorRoot g.val : ℝ) * (e : ℝ))

theorem rawPrincipalFourierBranchWeight_nonneg
    {c n m : ℕ} [NeZero c] [NeZero n] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ)
    (g : (c * n ^ 2).divisors) (e : ℕ) :
    0 ≤ rawPrincipalFourierBranchWeight (m := m) G k g e := by
  unfold rawPrincipalFourierBranchWeight
  apply Finset.sum_nonneg
  intro ξ _
  apply Finset.sum_nonneg
  intro ψ _
  apply Finset.sum_nonneg
  intro χ _
  exact div_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- This is exactly the principal part of the χ,ξ,ψ ordered expansion.
The principal condition is the actual equation at lcm(q,m). -/
theorem rawPrincipalFourierBranchWeight_eq_filtered
    {c n m : ℕ} [NeZero c] [NeZero n] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ)
    (g : (c * n ^ 2).divisors) (e : ℕ) :
    letI : NeZero (c * n ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
    (∑ χ : DirichletCharacter ℂ (c * n ^ 2 / g.val),
      ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        if (changeLevel (Nat.dvd_lcm_left (c * n ^ 2 / g.val) m) χ)⁻¹ ^ 3 *
            changeLevel (Nat.dvd_lcm_right (c * n ^ 2 / g.val) m) ξ = 1 then
          ‖rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e
            (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ‖ /
              ((cubeDivisorRoot g.val : ℝ) * (e : ℝ))
        else 0) = rawPrincipalFourierBranchWeight (m := m) G k g e := by
  letI : NeZero (c * n ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  rw [Finset.sum_comm]
  unfold rawPrincipalFourierBranchWeight
  apply Finset.sum_congr rfl
  intro ξ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  simp only [principalMellinCharacters, Finset.sum_filter]

/-- The pointwise coefficient bound keeps precisely the divisor Gauss
weight and the reciprocal periodic branch parameter. No unit condition
on e or d₀³/g is assumed. -/
theorem rawOriginalCharacterCoeff_divisor_weight_le
    {c n m : ℕ} [NeZero c] [NeZero n] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ)
    (g : (c * n ^ 2).divisors) (e : ℕ)
    (χ : DirichletCharacter ℂ (c * n ^ 2 / g.val))
    (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) :
    letI : NeZero (c * n ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
    ‖rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e
        (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ‖ /
      ((cubeDivisorRoot g.val : ℝ) * (e : ℝ)) ≤
    ‖unitFourierCoeff
      (signedSampledPeriodicFourier (m := m) G (cubeDivisorRoot g.val * e) k)
        (ξ⁻¹, ψ⁻¹)‖ *
      divisorGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * n ^ 2)) / (e : ℝ) := by
  letI : NeZero (c * n ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  rw [rawOriginalCharacterCoeff, norm_mul]
  calc
    _ ≤ (‖gaussSum χ ZMod.stdAddChar‖ / ((c * n ^ 2 / g.val).totient : ℝ) *
        ‖unitFourierCoeff
          (signedSampledPeriodicFourier (m := m) G (cubeDivisorRoot g.val * e) k)
            (ξ⁻¹, ψ⁻¹)‖) / ((cubeDivisorRoot g.val : ℝ) * (e : ℝ)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (raw_original_character_factor_norm_le χ (cubeDivisorRoot g.val ^ 3 / g.val) e)
          (norm_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by
      unfold divisorGaussWeight
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The principal χ fibers and actual periodic Fourier coefficients
are summed together. In particular, multiple ξ at the same g,e are
charged through their actual coefficients, not counted as one ξ. -/
theorem rawPrincipalFourierBranchWeight_le
    {c n m : ℕ} [NeZero c] [NeZero n] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (k : ℤ) (hk : k.natAbs = n) (g : (c * n ^ 2).divisors) (e : ℕ)
    (he : e ∣ c / c.gcd (cubeDivisorRoot g.val))
    (hm : m = (c / c.gcd (cubeDivisorRoot g.val)) / e) :
    rawPrincipalFourierBranchWeight (m := m) G k g e ≤
      ((c * n ^ 2).divisors.card : ℝ) ^ 3 * rawPrincipalDenominatorWeight c n /
        (e : ℝ) := by
  letI : NeZero (c * n ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  let A (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) : ℝ :=
    ‖unitFourierCoeff
      (signedSampledPeriodicFourier (m := m) G (cubeDivisorRoot g.val * e) k)
        (ξ⁻¹, ψ⁻¹)‖
  let B : ℝ := ((c * n ^ 2).divisors.card : ℝ) ^ 3 /
    Real.sqrt (rawPrincipalDenominator c n : ℝ)
  have hB : 0 ≤ B / (e : ℝ) := by
    exact div_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have hA : (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
      A ξ ψ) ≤ Real.sqrt (c.gcd n : ℝ) := by
    have hb := signed_periodic_character_coeff_l1_le (q := c) (m := m)
      G hG (cubeDivisorRoot g.val) e k he hm
    have hi := (unitFourierCoeff_inverse_l1
      (signedSampledPeriodicFourier (m := m) G (cubeDivisorRoot g.val * e) k)).trans_le hb
    simpa only [A, Fintype.sum_prod_type, Prod.inv_mk, hk] using hi
  have hfiber (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) :
      (∑ χ ∈ principalMellinCharacters (c * n ^ 2 / g.val) m ξ,
        ‖rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e
          (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ‖ /
            ((cubeDivisorRoot g.val : ℝ) * (e : ℝ))) ≤ A ξ ψ * (B / (e : ℝ)) := by
    calc
      _ ≤ ∑ χ ∈ principalMellinCharacters (c * n ^ 2 / g.val) m ξ,
          A ξ ψ * divisorGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * n ^ 2)) /
            (e : ℝ) :=
        Finset.sum_le_sum (fun χ _ => rawOriginalCharacterCoeff_divisor_weight_le G k g e χ ξ ψ)
      _ = (A ξ ψ / (e : ℝ)) *
          ∑ χ ∈ principalMellinCharacters (c * n ^ 2 / g.val) m ξ,
            divisorGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * n ^ 2)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ ≤ (A ξ ψ / (e : ℝ)) * B :=
        mul_le_mul_of_nonneg_left (rawPrincipal_unweighted_divisor_fiber_sum_le ξ g)
          (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        A ξ ψ * (B / (e : ℝ)) :=
      Finset.sum_le_sum (fun ξ _ => Finset.sum_le_sum (fun ψ _ => hfiber ξ ψ))
    _ = (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c, A ξ ψ) *
        (B / (e : ℝ)) := by simp only [Finset.sum_mul]
    _ ≤ Real.sqrt (c.gcd n : ℝ) * (B / (e : ℝ)) :=
      mul_le_mul_of_nonneg_right hA hB
    _ = _ := by unfold B rawPrincipalDenominatorWeight; ring

/-- Sum every actual periodic divisor e at its own modulus c'/e. -/
noncomputable def rawPrincipalFourierGcdWeight
    {c n : ℕ} [NeZero c] [NeZero n]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : (c * n ^ 2).divisors) : ℝ := by
  let p := c / c.gcd (cubeDivisorRoot g.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  exact ∑ e : p.divisors, by
    letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
    exact rawPrincipalFourierBranchWeight (m := p / e.val) G k g e.val

theorem rawPrincipalFourierGcdWeight_nonneg
    {c n : ℕ} [NeZero c] [NeZero n]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : (c * n ^ 2).divisors) :
    0 ≤ rawPrincipalFourierGcdWeight G k g := by
  let p := c / c.gcd (cubeDivisorRoot g.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  unfold rawPrincipalFourierGcdWeight
  apply Finset.sum_nonneg
  intro e _
  letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
  exact rawPrincipalFourierBranchWeight_nonneg G k g e.val

theorem rawPrincipalFourierGcdWeight_le
    {c n : ℕ} [NeZero c] [NeZero n]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (k : ℤ) (hk : k.natAbs = n) (g : (c * n ^ 2).divisors) :
    rawPrincipalFourierGcdWeight G k g ≤
      ((c * n ^ 2).divisors.card : ℝ) ^ 4 * rawPrincipalDenominatorWeight c n := by
  let p := c / c.gcd (cubeDivisorRoot g.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  have hpQ : p ∣ c * n ^ 2 :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left c (cubeDivisorRoot g.val))).trans
      (Nat.dvd_mul_right c (n ^ 2))
  have hcard : (p.divisors.card : ℝ) ≤ ((c * n ^ 2).divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (Nat.divisors_subset_of_dvd (NeZero.ne (c * n ^ 2)) hpQ)
  have hepoint (e : p.divisors) :
      letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
      rawPrincipalFourierBranchWeight (m := p / e.val) G k g e.val ≤
        ((c * n ^ 2).divisors.card : ℝ) ^ 3 * rawPrincipalDenominatorWeight c n := by
    letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
    have hbound := rawPrincipalFourierBranchWeight_le (m := p / e.val) G hG k hk g e.val
      (Nat.mem_divisors.mp e.property).1 rfl
    have heone : (1 : ℝ) ≤ e.val := by
      exact_mod_cast Nat.pos_of_mem_divisors e.property
    exact hbound.trans (div_le_self
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (rawPrincipalDenominatorWeight_nonneg _ _))
      heone)
  calc
    _ ≤ ∑ _e : p.divisors,
        ((c * n ^ 2).divisors.card : ℝ) ^ 3 * rawPrincipalDenominatorWeight c n :=
      Finset.sum_le_sum (fun e _ => hepoint e)
    _ = (p.divisors.card : ℝ) *
        (((c * n ^ 2).divisors.card : ℝ) ^ 3 * rawPrincipalDenominatorWeight c n) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ ((c * n ^ 2).divisors.card : ℝ) *
        (((c * n ^ 2).divisors.card : ℝ) ^ 3 * rawPrincipalDenominatorWeight c n) :=
      mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (rawPrincipalDenominatorWeight_nonneg _ _))
    _ = _ := by ring

/-- The complete actual principal arithmetic coefficient at a signed
nonzero frequency. Zero is defined as zero and is excluded from the
raw nonzero-frequency application below. -/
noncomputable def rawPrincipalFourierWeight {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) : ℝ :=
  if hk : k = 0 then 0 else by
    letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    exact ∑ g : (c * k.natAbs ^ 2).divisors, rawPrincipalFourierGcdWeight G k g

theorem rawPrincipalFourierWeight_nonneg {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) : 0 ≤ rawPrincipalFourierWeight G k := by
  unfold rawPrincipalFourierWeight
  split_ifs with hk
  · exact le_rfl
  · letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    apply Finset.sum_nonneg
    intro g _
    exact rawPrincipalFourierGcdWeight_nonneg G k g

/-- The e and g sums each cost at most one divisor factor. -/
theorem rawPrincipalFourierWeight_le {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ x y, ‖G x y‖ ≤ 1)
    (k : ℤ) (hk : k ≠ 0) :
    rawPrincipalFourierWeight G k ≤
      ((c * k.natAbs ^ 2).divisors.card : ℝ) ^ 5 *
        rawPrincipalDenominatorWeight c k.natAbs := by
  letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
  rw [rawPrincipalFourierWeight, dif_neg hk]
  calc
    _ ≤ ∑ _g : (c * k.natAbs ^ 2).divisors,
        ((c * k.natAbs ^ 2).divisors.card : ℝ) ^ 4 *
          rawPrincipalDenominatorWeight c k.natAbs :=
      Finset.sum_le_sum (fun g _ => rawPrincipalFourierGcdWeight_le G hG k rfl g)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring

/-- Any fixed divisor power is absorbed uniformly up to the actual endpoint 4K. -/
theorem rawPrincipal_divisorPower_uniform_upper_sum (j : ℕ) {η : ℝ} (hη : 0 < η)
    (c0 : ℕ) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ c1 : ℕ, Squarefree c1 → ∀ K : ℝ, 0 < K →
      ∀ T : Finset ℕ, (∀ k ∈ T, 0 < k ∧ (k : ℝ) ≤ 4 * K) →
      (∑ k ∈ T, (((c0 * c1) * k ^ 2).divisors.card : ℝ) ^ j *
        rawPrincipalDenominatorWeight (c0 * c1) k) ≤
        C * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (((c0 * c1 : ℕ) : ℝ) * K) ^ η := by
  let δ : ℝ := η / 4
  let s : ℝ := η / 2
  let e : ℝ := 3 * η / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  obtain ⟨D, hD, hdiv⟩ := card_divisors_pow_subpolynomial j hδ
  obtain ⟨B, hB, hRankin⟩ := rawPrincipalRankin_fixedFactor_uniform_upper_sum hs c0 hc0
  obtain ⟨E, hE, hdiv1⟩ := card_divisors_pow_subpolynomial 3 he
  refine ⟨D * B * E * (4 : ℝ) ^ η, by positivity, ?_⟩
  intro c1 hc1 K hK T hT
  have hc1pos := Nat.pos_of_ne_zero hc1.ne_zero
  have hcpos : 0 < c0 * c1 := Nat.mul_pos hc0 hc1pos
  have hcR : (0 : ℝ) < (c0 * c1 : ℕ) := by exact_mod_cast hcpos
  have h4K : 0 < 4 * K := by positivity
  have hfactor : 0 ≤ D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (4 * K) ^ (2 * δ) := by positivity
  have hpoint (k : ℕ) (hk : k ∈ T) :
      (((c0 * c1) * k ^ 2).divisors.card : ℝ) ^ j *
          rawPrincipalDenominatorWeight (c0 * c1) k ≤
        (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (4 * K) ^ (2 * δ)) *
          rawPrincipalDenominatorWeight (c0 * c1) k := by
    have hkpos := (hT k hk).1
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    calc
      _ ≤ (D * (((c0 * c1) * k ^ 2 : ℕ) : ℝ) ^ δ) *
          rawPrincipalDenominatorWeight (c0 * c1) k :=
        mul_le_mul_of_nonneg_right (hdiv _ (Nat.mul_pos hcpos (pow_pos hkpos 2)))
          (rawPrincipalDenominatorWeight_nonneg _ _)
      _ = (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (k : ℝ) ^ (2 * δ)) *
          rawPrincipalDenominatorWeight (c0 * c1) k := by
        rw [rawPrincipal_period_index_rpow hcpos hkpos δ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hkR.le (hT k hk).2 (by positivity : 0 ≤ 2 * δ))
          (mul_nonneg hD.le (Real.rpow_nonneg hcR.le δ)))
        (rawPrincipalDenominatorWeight_nonneg _ _)
  have hc1c : c1 ≤ c0 * c1 := by
    calc
      c1 = 1 * c1 := (one_mul c1).symm
      _ ≤ c0 * c1 := Nat.mul_le_mul_right c1 hc0
  have hc1cR : (c1 : ℝ) ≤ (c0 * c1 : ℕ) := by exact_mod_cast hc1c
  have hloss : (c1.divisors.card : ℝ) ^ 3 ≤ E * ((c0 * c1 : ℕ) : ℝ) ^ e :=
    (hdiv1 c1 hc1pos).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg c1) hc1cR he.le) hE.le)
  have hperiodPow : ((c0 * c1 : ℕ) : ℝ) ^ δ * ((c0 * c1 : ℕ) : ℝ) ^ e =
      ((c0 * c1 : ℕ) : ℝ) ^ η := by
    rw [← Real.rpow_add hcR]
    congr 1
    dsimp only [δ, e]
    ring
  have hindexPow : (4 * K) ^ (2 * δ) * (4 * K) ^ s = (4 * K) ^ η := by
    rw [← Real.rpow_add h4K]
    congr 1
    dsimp only [δ, s]
    ring
  calc
    _ ≤ ∑ k ∈ T, (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (4 * K) ^ (2 * δ)) *
        rawPrincipalDenominatorWeight (c0 * c1) k := Finset.sum_le_sum hpoint
    _ = (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (4 * K) ^ (2 * δ)) *
        ∑ k ∈ T, rawPrincipalDenominatorWeight (c0 * c1) k := by rw [Finset.mul_sum]
    _ ≤ (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (4 * K) ^ (2 * δ)) *
        (B * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (c1.divisors.card : ℝ) ^ 3 * (4 * K) ^ s) :=
      mul_le_mul_of_nonneg_left (hRankin c1 hc1 (4 * K) h4K T hT) hfactor
    _ ≤ (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (4 * K) ^ (2 * δ)) *
        (B * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (E * ((c0 * c1 : ℕ) : ℝ) ^ e) * (4 * K) ^ s) := by
      apply mul_le_mul_of_nonneg_left _ hfactor
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h4K.le s)
      exact mul_le_mul_of_nonneg_left hloss
        (mul_nonneg hB.le (Real.rpow_nonneg hcR.le _))
    _ = D * B * E * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((c0 * c1 : ℕ) : ℝ) ^ δ * ((c0 * c1 : ℕ) : ℝ) ^ e) *
        ((4 * K) ^ (2 * δ) * (4 * K) ^ s) := by ring
    _ = D * B * E * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((c0 * c1 : ℕ) : ℝ) ^ η * (4 * K) ^ η := by rw [hperiodPow, hindexPow]
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hK.le,
        Real.mul_rpow hcR.le hK.le]
      ring

/-- Each absolute frequency has at most the two signed representatives.
This also holds at n=0, so it does not conceal a zero-frequency exception. -/
theorem rawPrincipal_natAbs_fiber_card_le_two (S : Finset ℤ) (n : ℕ) :
    (S.filter (fun k => k.natAbs = n)).card ≤ 2 := by
  have hsub : S.filter (fun k => k.natAbs = n) ⊆
      ({(n : ℤ), -(n : ℤ)} : Finset ℤ) := by
    intro k hk
    have ha : k.natAbs = (n : ℤ).natAbs := by
      simpa only [Int.natAbs_natCast] using (Finset.mem_filter.mp hk).2
    rcases Int.natAbs_eq_natAbs_iff.mp ha with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Exact fiber regrouping, followed by the proved multiplicity at most
two. The signed frequency has not been treated as an injective natAbs map. -/
theorem rawPrincipal_natAbs_sum_le_twice (S : Finset ℤ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    (∑ k ∈ S, f k.natAbs) ≤ 2 * ∑ n ∈ S.image Int.natAbs, f n := by
  calc
    _ = ∑ n ∈ S.image Int.natAbs,
        ∑ k ∈ S.filter (fun k => k.natAbs = n), f k.natAbs :=
      (Finset.sum_fiberwise_of_maps_to
        (s := S) (t := S.image Int.natAbs) (g := Int.natAbs)
        (fun k hk => Finset.mem_image_of_mem Int.natAbs hk)
        (fun k => f k.natAbs)).symm
    _ = ∑ n ∈ S.image Int.natAbs,
        ((S.filter (fun k => k.natAbs = n)).card : ℝ) * f n := by
      apply Finset.sum_congr rfl
      intro n _
      calc
        _ = ∑ _k ∈ S.filter (fun k => k.natAbs = n), f n :=
          Finset.sum_congr rfl (fun k hk => congrArg f (Finset.mem_filter.mp hk).2)
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S.image Int.natAbs, 2 * f n := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast rawPrincipal_natAbs_fiber_card_le_two S n) (hf n)
    _ = _ := by rw [Finset.mul_sum]

/-- The complete principal coefficient weight over arbitrary actual
signed nonzero frequencies |k|≤4K. The constant is chosen before the
period, bounded periodic function, finite index set, and endpoint. -/
theorem rawPrincipalFourierWeight_epsilon_upper_sum {η : ℝ} (hη : 0 < η)
    (c0 : ℕ) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c c1 : ℕ) [NeZero c], c = c0 * c1 → Squarefree c1 →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ∀ K : ℝ, 0 < K → ∀ S : Finset ℤ,
      (∀ k ∈ S, k ≠ 0 ∧ (k.natAbs : ℝ) ≤ 4 * K) →
      (∑ k ∈ S, rawPrincipalFourierWeight G k) ≤
        C * (c : ℝ) ^ (-(1 / 2 : ℝ)) * ((c : ℝ) * K) ^ η := by
  obtain ⟨B, hB, hbound⟩ := rawPrincipal_divisorPower_uniform_upper_sum 5 hη c0 hc0
  refine ⟨2 * B, by positivity, ?_⟩
  intro c c1 _ hc hc1 G hG K hK S hS
  let T := S.image Int.natAbs
  have hT : ∀ n ∈ T, 0 < n ∧ (n : ℝ) ≤ 4 * K := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨Int.natAbs_pos.mpr (hS k hk).1, (hS k hk).2⟩
  have hnat : (∑ n ∈ T, ((c * n ^ 2).divisors.card : ℝ) ^ 5 *
      rawPrincipalDenominatorWeight c n) ≤
      B * (c : ℝ) ^ (-(1 / 2 : ℝ)) * ((c : ℝ) * K) ^ η := by
    simpa only [← hc] using hbound c1 hc1 K hK T hT
  calc
    _ ≤ ∑ k ∈ S, ((c * k.natAbs ^ 2).divisors.card : ℝ) ^ 5 *
        rawPrincipalDenominatorWeight c k.natAbs :=
      Finset.sum_le_sum (fun k hk => rawPrincipalFourierWeight_le G hG k (hS k hk).1)
    _ ≤ 2 * ∑ n ∈ T, ((c * n ^ 2).divisors.card : ℝ) ^ 5 *
        rawPrincipalDenominatorWeight c n :=
      rawPrincipal_natAbs_sum_le_twice S
        (fun n => ((c * n ^ 2).divisors.card : ℝ) ^ 5 * rawPrincipalDenominatorWeight c n)
        (fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (rawPrincipalDenominatorWeight_nonneg c n))
    _ ≤ 2 * (B * (c : ℝ) ^ (-(1 / 2 : ℝ)) * ((c : ℝ) * K) ^ η) :=
      mul_le_mul_of_nonneg_left hnat (by norm_num)
    _ = _ := by ring

#print axioms rawPrincipal_unweighted_divisor_fiber_sum_le
#print axioms rawPrincipalFourierBranchWeight
#print axioms rawPrincipalFourierBranchWeight_nonneg
#print axioms rawPrincipalFourierBranchWeight_eq_filtered
#print axioms rawOriginalCharacterCoeff_divisor_weight_le
#print axioms rawPrincipalFourierBranchWeight_le
#print axioms rawPrincipalFourierGcdWeight
#print axioms rawPrincipalFourierGcdWeight_nonneg
#print axioms rawPrincipalFourierGcdWeight_le
#print axioms rawPrincipalFourierWeight
#print axioms rawPrincipalFourierWeight_nonneg
#print axioms rawPrincipalFourierWeight_le
#print axioms rawPrincipal_divisorPower_uniform_upper_sum
#print axioms rawPrincipal_natAbs_fiber_card_le_two
#print axioms rawPrincipal_natAbs_sum_le_twice
#print axioms rawPrincipalFourierWeight_epsilon_upper_sum

end EllipticFirstMoment
