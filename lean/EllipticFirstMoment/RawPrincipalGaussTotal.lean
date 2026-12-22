import EllipticFirstMoment.PrincipalGaussFamilySum
import EllipticFirstMoment.RawPrincipalRankinSeries
import EllipticFirstMoment.DivisorGrowth

/-! # Total actual principal Gauss weights with the original period saving

The Fourier modulus and its character may vary with both the positive
index k and the actual divisor g of ck². Each principal character fiber
is counted at its own modulus before summing the genuine sigma family.
The weight retains sqrt(gcd(c,k)). The final estimate uses the proved
Rankin series and divisor small-power bounds, with constants selected
before every variable period, character family, and dyadic endpoint.

Development source outside batch 009; compilation and axiom audit pending.
The periodic Fourier coefficient combination and the h,r sums remain separate.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

noncomputable def rawPrincipalGaussWeight {c k : ℕ} [NeZero c] [NeZero k]
    (x : PrincipalGaussDatum (c * k ^ 2)) : ℝ :=
  Real.sqrt (c.gcd k : ℝ) * divisorGaussWeight x

theorem rawPrincipalGaussWeight_nonneg {c k : ℕ} [NeZero c] [NeZero k]
    (x : PrincipalGaussDatum (c * k ^ 2)) : 0 ≤ rawPrincipalGaussWeight x :=
  mul_nonneg (Real.sqrt_nonneg _) (divisorGaussWeight_nonneg x)

theorem rawPrincipalGaussWeight_le {c k : ℕ} [NeZero c] [NeZero k]
    (g : (c * k ^ 2).divisors) (χ : DirichletCharacter ℂ (c * k ^ 2 / g.val)) :
    rawPrincipalGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * k ^ 2)) ≤
      ((c * k ^ 2 / g.val).divisors.card : ℝ) * rawPrincipalDenominatorWeight c k := by
  letI : NeZero (c * k ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  change Real.sqrt (c.gcd k : ℝ) *
    (‖gaussSum χ ZMod.stdAddChar‖ /
      (((c * k ^ 2 / g.val).totient : ℝ) * (cubeDivisorRoot g.val : ℝ))) ≤ _
  exact raw_gauss_weight_le_denominator (NeZero.pos c)
    (Nat.pos_of_mem_divisors g.property) (NeZero.pos k)
    (Nat.mul_div_cancel' (Nat.mem_divisors.mp g.property).1) χ

/-- The bound is uniform in the positive Fourier modulus and its character. -/
theorem rawPrincipalGaussWeight_divisor_fiber_sum_le
    {c k m : ℕ} [NeZero c] [NeZero k] (hm : 0 < m)
    (ξ : DirichletCharacter ℂ m) (g : (c * k ^ 2).divisors) :
    (∑ χ ∈ principalMellinCharacters (c * k ^ 2 / g.val) m ξ,
      rawPrincipalGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * k ^ 2))) ≤
      ((c * k ^ 2).divisors.card : ℝ) ^ 3 * rawPrincipalDenominatorWeight c k := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero (c * k ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  have hcard : ((principalMellinCharacters (c * k ^ 2 / g.val) m ξ).card : ℝ) ≤
      ((c * k ^ 2 / g.val).divisors.card : ℝ) ^ 2 := by
    exact_mod_cast principalMellinCharacters_card_le (q := c * k ^ 2 / g.val) ξ
  have hdiv : (c * k ^ 2 / g.val).divisors.card ≤ (c * k ^ 2).divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne (c * k ^ 2))
      (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp g.property).1))
  calc
    _ ≤ ∑ _χ ∈ principalMellinCharacters (c * k ^ 2 / g.val) m ξ,
        ((c * k ^ 2 / g.val).divisors.card : ℝ) * rawPrincipalDenominatorWeight c k :=
      Finset.sum_le_sum (fun χ _ => rawPrincipalGaussWeight_le g χ)
    _ = ((principalMellinCharacters (c * k ^ 2 / g.val) m ξ).card : ℝ) *
        (((c * k ^ 2 / g.val).divisors.card : ℝ) * rawPrincipalDenominatorWeight c k) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((c * k ^ 2 / g.val).divisors.card : ℝ) ^ 2 *
        (((c * k ^ 2 / g.val).divisors.card : ℝ) * rawPrincipalDenominatorWeight c k) :=
      mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (Nat.cast_nonneg _) (rawPrincipalDenominatorWeight_nonneg c k))
    _ = ((c * k ^ 2 / g.val).divisors.card : ℝ) ^ 3 *
        rawPrincipalDenominatorWeight c k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdiv) 3)
      (rawPrincipalDenominatorWeight_nonneg c k)

/-- Each genuine divisor may carry its own Fourier modulus and character. -/
theorem rawPrincipalGaussWeight_sum_le {c k : ℕ} [NeZero c] [NeZero k]
    (m : (c * k ^ 2).divisors → ℕ) (hm : ∀ g, 0 < m g)
    (ξ : ∀ g, DirichletCharacter ℂ (m g))
    (S : Finset (PrincipalGaussDatum (c * k ^ 2)))
    (hprincipal : ∀ x ∈ S,
      (changeLevel (Nat.dvd_lcm_left (c * k ^ 2 / x.1.val) (m x.1)) x.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * k ^ 2 / x.1.val) (m x.1)) (ξ x.1) = 1) :
    (∑ x ∈ S, rawPrincipalGaussWeight x) ≤
      ((c * k ^ 2).divisors.card : ℝ) ^ 4 * rawPrincipalDenominatorWeight c k := by
  let T : Finset (PrincipalGaussDatum (c * k ^ 2)) :=
    Finset.univ.sigma (fun g : (c * k ^ 2).divisors =>
      principalMellinCharacters (c * k ^ 2 / g.val) (m g) (ξ g))
  have hsub : S ⊆ T := by
    intro x hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ x.1,
      (mem_principalMellinCharacters (ξ x.1) x.2).mpr (hprincipal x hx)⟩
  calc
    _ ≤ ∑ x ∈ T, rawPrincipalGaussWeight x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => rawPrincipalGaussWeight_nonneg x)
    _ = ∑ g : (c * k ^ 2).divisors,
        ∑ χ ∈ principalMellinCharacters (c * k ^ 2 / g.val) (m g) (ξ g),
          rawPrincipalGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * k ^ 2)) := by
      dsimp only [T]
      rw [Finset.sum_sigma]
    _ ≤ ∑ _g : (c * k ^ 2).divisors,
        ((c * k ^ 2).divisors.card : ℝ) ^ 3 * rawPrincipalDenominatorWeight c k :=
      Finset.sum_le_sum (fun g _ => rawPrincipalGaussWeight_divisor_fiber_sum_le (hm g) (ξ g) g)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring

noncomputable def rawPrincipalGaussFamilyWeight {c : ℕ} [NeZero c]
    (x : PrincipalGaussFamilyDatum c) : ℝ := rawPrincipalGaussWeight x.2

theorem rawPrincipalGaussFamilyWeight_nonneg {c : ℕ} [NeZero c]
    (x : PrincipalGaussFamilyDatum c) : 0 ≤ rawPrincipalGaussFamilyWeight x :=
  rawPrincipalGaussWeight_nonneg x.2

theorem rawPrincipalGaussFamilyWeight_sum_eq {c : ℕ} [NeZero c]
    (S : Finset (PrincipalGaussFamilyDatum c)) :
    (∑ x ∈ S, rawPrincipalGaussFamilyWeight x) =
      ∑ k ∈ S.image Sigma.fst, ∑ y ∈ principalGaussFamilyFiber S k,
        rawPrincipalGaussWeight y := by
  calc
    _ = ∑ x ∈ (S.image Sigma.fst).sigma (principalGaussFamilyFiber S),
        rawPrincipalGaussFamilyWeight x := by rw [principalGaussFamily_sigma_fiber_eq S]
    _ = _ := by
      simpa only [rawPrincipalGaussFamilyWeight] using
        (Finset.sum_sigma (S.image Sigma.fst) (principalGaussFamilyFiber S)
          (fun x : PrincipalGaussFamilyDatum c => rawPrincipalGaussFamilyWeight x))

theorem rawPrincipalGaussFamilyWeight_sum_le {c : ℕ} [NeZero c]
    (m : ∀ k : ℕ+, (c * (k : ℕ) ^ 2).divisors → ℕ)
    (hm : ∀ k g, 0 < m k g)
    (ξ : ∀ k g, DirichletCharacter ℂ (m k g))
    (S : Finset (PrincipalGaussFamilyDatum c))
    (hprincipal : ∀ x ∈ S,
      (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) (m x.1 x.2.1))
        x.2.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) (m x.1 x.2.1))
          (ξ x.1 x.2.1) = 1) :
    (∑ x ∈ S, rawPrincipalGaussFamilyWeight x) ≤
      ∑ k ∈ S.image Sigma.fst,
        ((c * (k : ℕ) ^ 2).divisors.card : ℝ) ^ 4 *
          rawPrincipalDenominatorWeight c (k : ℕ) := by
  rw [rawPrincipalGaussFamilyWeight_sum_eq]
  apply Finset.sum_le_sum
  intro k _
  apply rawPrincipalGaussWeight_sum_le (m k) (hm k) (ξ k) (principalGaussFamilyFiber S k)
  intro y hy
  exact hprincipal ⟨k, y⟩ ((mem_principalGaussFamilyFiber S k y).mp hy)

/-- The exact rpow identity used before bounding the actual index by 2K. -/
theorem rawPrincipal_period_index_rpow {c k : ℕ} (hc : 0 < c) (hk : 0 < k) (δ : ℝ) :
    ((c * k ^ 2 : ℕ) : ℝ) ^ δ = (c : ℝ) ^ δ * (k : ℝ) ^ (2 * δ) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow hcR.le (sq_nonneg _),
    ← Real.rpow_natCast_mul hkR.le]
  norm_num only [Nat.cast_ofNat]

/-- The original-period Rankin series absorbs all four divisor losses.
No comparison of different powers of K is made, so 0<K<1 is included. -/
theorem rawPrincipal_divisorWeighted_uniform_upper_sum {η : ℝ} (hη : 0 < η)
    (c0 : ℕ) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ c1 : ℕ, Squarefree c1 → ∀ K : ℝ, 0 < K →
      ∀ T : Finset ℕ, (∀ k ∈ T, 0 < k ∧ (k : ℝ) ≤ 2 * K) →
      (∑ k ∈ T, (((c0 * c1) * k ^ 2).divisors.card : ℝ) ^ 4 *
        rawPrincipalDenominatorWeight (c0 * c1) k) ≤
        C * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (((c0 * c1 : ℕ) : ℝ) * K) ^ η := by
  let δ : ℝ := η / 4
  let s : ℝ := η / 2
  let e : ℝ := 3 * η / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  obtain ⟨D, hD, hdiv⟩ := card_divisors_pow_subpolynomial 4 hδ
  obtain ⟨B, hB, hRankin⟩ := rawPrincipalRankin_fixedFactor_uniform_upper_sum hs c0 hc0
  obtain ⟨E, hE, hdiv1⟩ := card_divisors_pow_subpolynomial 3 he
  refine ⟨D * B * E * (2 : ℝ) ^ η, by positivity, ?_⟩
  intro c1 hc1 K hK T hT
  have hc1pos := Nat.pos_of_ne_zero hc1.ne_zero
  have hcpos : 0 < c0 * c1 := Nat.mul_pos hc0 hc1pos
  have hcR : (0 : ℝ) < (c0 * c1 : ℕ) := by exact_mod_cast hcpos
  have h2K : 0 < 2 * K := by positivity
  have hfactor : 0 ≤ D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (2 * K) ^ (2 * δ) := by positivity
  have hpoint (k : ℕ) (hk : k ∈ T) :
      (((c0 * c1) * k ^ 2).divisors.card : ℝ) ^ 4 *
          rawPrincipalDenominatorWeight (c0 * c1) k ≤
        (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (2 * K) ^ (2 * δ)) *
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
  have hindexPow : (2 * K) ^ (2 * δ) * (2 * K) ^ s = (2 * K) ^ η := by
    rw [← Real.rpow_add h2K]
    congr 1
    dsimp only [δ, s]
    ring
  calc
    _ ≤ ∑ k ∈ T, (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (2 * K) ^ (2 * δ)) *
        rawPrincipalDenominatorWeight (c0 * c1) k := Finset.sum_le_sum hpoint
    _ = (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (2 * K) ^ (2 * δ)) *
        ∑ k ∈ T, rawPrincipalDenominatorWeight (c0 * c1) k := by rw [Finset.mul_sum]
    _ ≤ (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (2 * K) ^ (2 * δ)) *
        (B * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (c1.divisors.card : ℝ) ^ 3 * (2 * K) ^ s) :=
      mul_le_mul_of_nonneg_left (hRankin c1 hc1 (2 * K) h2K T hT) hfactor
    _ ≤ (D * ((c0 * c1 : ℕ) : ℝ) ^ δ * (2 * K) ^ (2 * δ)) *
        (B * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (E * ((c0 * c1 : ℕ) : ℝ) ^ e) * (2 * K) ^ s) := by
      apply mul_le_mul_of_nonneg_left _ hfactor
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h2K.le s)
      exact mul_le_mul_of_nonneg_left hloss
        (mul_nonneg hB.le (Real.rpow_nonneg hcR.le _))
    _ = D * B * E * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((c0 * c1 : ℕ) : ℝ) ^ δ * ((c0 * c1 : ℕ) : ℝ) ^ e) *
        ((2 * K) ^ (2 * δ) * (2 * K) ^ s) := by ring
    _ = D * B * E * ((c0 * c1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((c0 * c1 : ℕ) : ℝ) ^ η * (2 * K) ^ η := by rw [hperiodPow, hindexPow]
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hK.le,
        Real.mul_rpow hcR.le hK.le]
      ring

/-- The total bound for an actual finite family, with varying branch
moduli and characters and the original gcd multiplier in every term. -/
theorem rawPrincipalGaussFamilyWeight_epsilon_upper_sum {η : ℝ} (hη : 0 < η)
    (c0 : ℕ) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c c1 : ℕ) [NeZero c], c = c0 * c1 → Squarefree c1 →
      ∀ (m : ∀ k : ℕ+, (c * (k : ℕ) ^ 2).divisors → ℕ),
      (∀ k g, 0 < m k g) →
      ∀ (ξ : ∀ k g, DirichletCharacter ℂ (m k g)) (K : ℝ), 0 < K →
      ∀ S : Finset (PrincipalGaussFamilyDatum c),
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) (m x.1 x.2.1))
          x.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) (m x.1 x.2.1))
            (ξ x.1 x.2.1) = 1) →
      (∀ x ∈ S, ((x.1 : ℕ) : ℝ) ≤ 2 * K) →
      (∑ x ∈ S, rawPrincipalGaussFamilyWeight x) ≤
        C * (c : ℝ) ^ (-(1 / 2 : ℝ)) * ((c : ℝ) * K) ^ η := by
  obtain ⟨C, hC, hbound⟩ := rawPrincipal_divisorWeighted_uniform_upper_sum hη c0 hc0
  refine ⟨C, hC, ?_⟩
  intro c c1 _ hc hc1 m hm ξ K hK S hprincipal hupper
  let T : Finset ℕ := (S.image Sigma.fst).image PNat.val
  have hT : ∀ k ∈ T, 0 < k ∧ (k : ℝ) ≤ 2 * K := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨x.1.pos, hupper x hx⟩
  have hsum : (∑ k ∈ S.image Sigma.fst,
      ((c * (k : ℕ) ^ 2).divisors.card : ℝ) ^ 4 * rawPrincipalDenominatorWeight c (k : ℕ)) =
      ∑ k ∈ T, ((c * k ^ 2).divisors.card : ℝ) ^ 4 * rawPrincipalDenominatorWeight c k := by
    symm
    apply Finset.sum_image
    intro a _ b _ hab
    exact PNat.coe_injective hab
  calc
    _ ≤ ∑ k ∈ S.image Sigma.fst,
        ((c * (k : ℕ) ^ 2).divisors.card : ℝ) ^ 4 *
          rawPrincipalDenominatorWeight c (k : ℕ) :=
      rawPrincipalGaussFamilyWeight_sum_le m hm ξ S hprincipal
    _ = ∑ k ∈ T, ((c * k ^ 2).divisors.card : ℝ) ^ 4 *
        rawPrincipalDenominatorWeight c k := hsum
    _ ≤ _ := by simpa only [← hc] using hbound c1 hc1 K hK T hT

#print axioms rawPrincipalGaussWeight
#print axioms rawPrincipalGaussWeight_nonneg
#print axioms rawPrincipalGaussWeight_le
#print axioms rawPrincipalGaussWeight_divisor_fiber_sum_le
#print axioms rawPrincipalGaussWeight_sum_le
#print axioms rawPrincipalGaussFamilyWeight
#print axioms rawPrincipalGaussFamilyWeight_nonneg
#print axioms rawPrincipalGaussFamilyWeight_sum_eq
#print axioms rawPrincipalGaussFamilyWeight_sum_le
#print axioms rawPrincipal_period_index_rpow
#print axioms rawPrincipal_divisorWeighted_uniform_upper_sum
#print axioms rawPrincipalGaussFamilyWeight_epsilon_upper_sum

end EllipticFirstMoment
