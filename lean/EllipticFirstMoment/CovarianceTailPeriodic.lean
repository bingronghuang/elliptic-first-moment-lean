import EllipticFirstMoment.CovarianceTailAllocation
import EllipticFirstMoment.RawPeriodicBound

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Applying the proved raw periodic estimate to the actual covariance tail

The residue weight is the original model pair factor on its proved small
period, normalized by the actual head divisor bound. Its periodicity,
norm bound, coprimality with the squarefree variable and reconstruction
are all proved. The raw six-term estimate is then applied to the actual
allocation coefficients and the actual lattice sum.

This file handles a fixed head allocation and one squarefree dyadic
range. The later complete reindexing and sums over these ranges and heads
are not part of this endpoint. Source awaiting root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

theorem covarianceHeadPeriod_high_squarefree {ell : ℕ} (hell : Squarefree ell) (s : ℕ) :
    Squarefree (ell.lcm (∏ p ∈ s.primeFactors, p)) := by
  have hs := Nat.squarefree_prod_primeFactors s
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hell.ne_zero hs.ne_zero)
  intro p
  rw [Nat.factorization_lcm hell.ne_zero hs.ne_zero]
  change max (ell.factorization p) ((∏ q ∈ s.primeFactors, q).factorization p) ≤ 1
  exact max_le (hell.natFactorization_le_one p) (hs.natFactorization_le_one p)

theorem covarianceHeadPeriod_high_coprime_six {ell h : ℕ}
    (hell6 : ell.Coprime 6) (hh : 0 < h) :
    (ell.lcm (∏ p ∈ (powerfulPart h).primeFactors, p)).Coprime 6 := by
  have hs6 := (powerfulPart_coprime_six hh).of_dvd_left (Nat.prod_primeFactors_dvd (powerfulPart h))
  exact (hell6.mul_left hs6).of_dvd_left (Nat.lcm_dvd_mul _ _)

theorem covarianceHeadPeriod_coprime {ell h r : ℕ}
    (hellr : ell.Coprime r) (hhr : h.Coprime r) (hr6 : r.Coprime 6) :
    (covarianceHeadPeriod ell (powerfulPart h)).Coprime r := by
  have h2 : Nat.Coprime 2 r := (hr6.of_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 : Nat.Coprime 3 r := (hr6.of_dvd_right (by decide : 3 ∣ 6)).symm
  have hs : (∏ p ∈ (powerfulPart h).primeFactors, p) ∣ h :=
    (Nat.prod_primeFactors_dvd (powerfulPart h)).trans (primeFactorPart_dvd _ h)
  exact ((h2.pow_left 7).mul_left (h3.pow_left 7)).mul_left
    ((hellr.mul_left (hhr.of_dvd_left hs)).of_dvd_left (Nat.lcm_dvd_mul _ _))

noncomputable def covarianceTailResidueWeight (ell h q g : ℕ) (z : ℕ × ℕ) :
    ZMod (covarianceHeadPeriod ell (powerfulPart h)) →
      ZMod (covarianceHeadPeriod ell (powerfulPart h)) → ℂ :=
  fun a b => covarianceHeadResidue ell (powerfulPart h) z.1 z.2 q g a b /
    (((h.divisors.card : ℝ) ^ 2) : ℂ)

theorem covarianceTailResidueWeight_norm_le_one (hH : PrimeCubicHasseInput)
    (ell q g : ℕ) {h : ℕ} {z : ℕ × ℕ} (hz : z ∈ h.divisorsAntidiagonal)
    (a b : ZMod (covarianceHeadPeriod ell (powerfulPart h))) :
    ‖covarianceTailResidueWeight ell h q g z a b‖ ≤ 1 := by
  have hh := (Nat.mem_divisorsAntidiagonal.mp hz).2
  have hτ : 0 < h.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hh⟩
  have hτR : (0 : ℝ) < (h.divisors.card : ℝ) := Nat.cast_pos.mpr hτ
  have hz₁ : (z.1.divisors.card : ℝ) ≤ h.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hh
      (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)))
  have hz₂ : (z.2.divisors.card : ℝ) ≤ h.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hh
      (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)))
  have hpair : |covarianceModelPairFactor a.val b.val z.1 z.2 q g| ≤ (h.divisors.card : ℝ) ^ 2 :=
    (covarianceModelPairFactor_abs_le hH _ _ _ _ _ _).trans
      (by simpa only [pow_two] using mul_le_mul hz₁ hz₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simp only [covarianceTailResidueWeight, covarianceHeadResidue, norm_div, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτR.le]
  exact (div_le_one (sq_pos_of_pos hτR)).mpr hpair

theorem covarianceTailResidueWeight_reconstruct {ell h q g : ℕ} {z : ℕ × ℕ}
    (hell : 0 < ell) (hz : z ∈ h.divisorsAntidiagonal)
    (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell) (hhead : squarefreePart h ∣ ell) (a b : ℤ) :
    (((h.divisors.card : ℝ) ^ 2) : ℂ) *
      covarianceTailResidueWeight ell h q g z
        (a : ZMod (covarianceHeadPeriod ell (powerfulPart h)))
        (b : ZMod (covarianceHeadPeriod ell (powerfulPart h))) =
      (covarianceModelPairFactor a b z.1 z.2 q g : ℂ) := by
  have hh := (Nat.mem_divisorsAntidiagonal.mp hz).2
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hz).1
  have hzpos : z.1 ≠ 0 ∧ z.2 ≠ 0 := mul_ne_zero_iff.mp (hprod.symm ▸ hh)
  have hτ : 0 < h.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hh⟩
  have hτC : ((h.divisors.card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hres : covarianceHeadResidue ell (powerfulPart h) z.1 z.2 q g
      (a : ZMod (covarianceHeadPeriod ell (powerfulPart h)))
      (b : ZMod (covarianceHeadPeriod ell (powerfulPart h))) =
        (covarianceModelPairFactor a b z.1 z.2 q g : ℂ) := by
    subst h
    exact covarianceHeadResidue_intCast hell hzpos.1 hzpos.2 hq hg hq3 hg3
      hqell hgell hhead a b
  rw [covarianceTailResidueWeight, hres]
  field_simp [hτC]

theorem covarianceAllocatedTailBlock_eq_periodic (a b : ℤ) (N d₁ d₂ : ℕ)
    (β bcoef : ℕ → ℂ) {ell h q g : ℕ} {z : ℕ × ℕ}
    (hell : 0 < ell) (hz : z ∈ h.divisorsAntidiagonal)
    (hq : Squarefree q) (hg : Squarefree g)
    (hq3 : ∀ p ∈ q.primeFactors, 3 < p) (hg3 : ∀ p ∈ g.primeFactors, 3 < p)
    (hqell : q ∣ ell) (hgell : g ∣ ell) (hhead : squarefreePart h ∣ ell)
    (R : Finset ℕ) (hR : ∀ r ∈ R, Squarefree r ∧ h.Coprime r) :
    covarianceAllocatedTailBlock a b N d₁ d₂ q g β bcoef z R =
      ((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)) *
        covarianceTailResidueWeight ell h q g z
          (a : ZMod (covarianceHeadPeriod ell (powerfulPart h)))
          (b : ZMod (covarianceHeadPeriod ell (powerfulPart h))) *
        (∑ r ∈ R, covarianceAllocatedTailCoefficient N d₁ d₂ β bcoef z r *
          (formalCoefficientModel a b r : ℂ) / (Real.sqrt r : ℂ)) := by
  rw [covarianceAllocatedTailBlock_eq a b N d₁ d₂ q g β bcoef hz R hR,
    ← covarianceTailResidueWeight_reconstruct hell hz hq hg hq3 hg3 hqell hgell hhead a b]
  ring

noncomputable def covarianceAllocatedTailAverage (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (N d₁ d₂ q g : ℕ) (β bcoef : ℕ → ℂ) (z : ℕ × ℕ) (R : Finset ℕ) : ℂ :=
  (∑' v : ℤ × ℤ, w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
    covarianceAllocatedTailBlock v.1 v.2 N d₁ d₂ q g β bcoef z R) / ((A * B : ℝ) : ℂ)

/-- The original covariance allocation on a nontrivial squarefree range
now satisfies the six raw terms. No covariance estimate is a premise. -/
theorem covarianceAllocatedTailAverage_dyadic_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B P : ℝ, 1 ≤ A → 1 ≤ B → 0 < P →
      ∀ ell h q g N d₁ d₂ : ℕ, Squarefree ell → ell.Coprime 6 →
      Squarefree q → Squarefree g → (∀ p ∈ q.primeFactors, 3 < p) →
      (∀ p ∈ g.primeFactors, 3 < p) → q ∣ ell → g ∣ ell → squarefreePart h ∣ ell →
      ∀ z : ℕ × ℕ, z ∈ h.divisorsAntidiagonal → ∀ β bcoef : ℕ → ℂ,
      ‖bcoef d₁‖ ≤ 1 → ‖bcoef d₂‖ ≤ 1 → (∀ n, ‖β n‖ ≤ 1) →
      ∀ R : Finset ℕ,
      (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r ∧ ell.Coprime r) →
      (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P) →
      let c := covarianceHeadPeriod ell (powerfulPart h)
      ‖covarianceAllocatedTailAverage w A B N d₁ d₂ q g β bcoef z R‖ ≤
        C * ((h.divisors.card : ℝ) ^ 2 / Real.sqrt h) *
          (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w * ((c : ℝ) * P * A * B) ^ ε *
          ((c : ℝ) ^ (3 / 2 : ℝ) * (P / (Real.sqrt A * B) + P / A ^ 2) +
            Real.sqrt (c : ℝ) * Real.sqrt P / A + (c : ℝ) * Real.sqrt P / B +
            (c : ℝ) ^ 3 * P ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))) := by
  obtain ⟨S, C, hC, hraw⟩ := raw_formal_periodic_bound_fixed_period poisson hMS 1 hε
  refine ⟨S, C, hC, ?_⟩
  intro w A B P hA hB hP ell h q g N d₁ d₂ hellsf hell6 hq hg hq3 hg3 hqell hgell hhead
    z hz β bcoef hb₁ hb₂ hβ R hR hRP
  dsimp only
  have hell : 0 < ell := Nat.pos_of_ne_zero hellsf.ne_zero
  have hh : 0 < h := Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hz).2
  let c := covarianceHeadPeriod ell (powerfulPart h)
  let c₁ := ell.lcm (∏ p ∈ (powerfulPart h).primeFactors, p)
  letI : NeZero c := ⟨(covarianceHeadPeriod_pos hell _).ne'⟩
  let G := covarianceTailResidueWeight ell h q g z
  let coeff := covarianceAllocatedTailCoefficient N d₁ d₂ β bcoef z
  let F : ℤ × ℤ → ℂ := fun v => G (v.1 : ZMod c) (v.2 : ZMod c) *
    w ((v.1 : ℝ) / A, (v.2 : ℝ) / B) *
      ∑ r ∈ R, coeff r * (formalCoefficientModel v.1 v.2 r : ℂ) / (Real.sqrt r : ℂ)
  have hR' : ∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime c := by
    intro r hr
    exact ⟨(hR r hr).1, (hR r hr).2.1,
      (covarianceHeadPeriod_coprime (hR r hr).2.2.2.2 (hR r hr).2.2.2.1 (hR r hr).2.2.1).symm⟩
  have hb : ∀ r ∈ R, ‖coeff r‖ ≤ (1 : ℝ) * (r.divisors.card : ℝ) ^ (1 : ℕ) := by
    intro r _
    simpa only [one_mul, pow_one] using covarianceAllocatedTailCoefficient_norm_le
      N d₁ d₂ β bcoef hb₁ hb₂ hβ z r
  have hbound := hraw w A B P hA hB hP c c₁ rfl
    (covarianceHeadPeriod_high_squarefree hellsf (powerfulPart h))
    (covarianceHeadPeriod_high_coprime_six hell6 hh) G
    (covarianceTailResidueWeight_norm_le_one hH ell q g hz) R hR' hRP 1 (by norm_num) coeff hb
  have heq : covarianceAllocatedTailAverage w A B N d₁ d₂ q g β bcoef z R =
      ((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ)) *
        ((∑' v : ℤ × ℤ, F v) / ((A * B : ℝ) : ℂ)) := by
    unfold covarianceAllocatedTailAverage
    rw [← mul_div_assoc, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro v
    rw [covarianceAllocatedTailBlock_eq_periodic v.1 v.2 N d₁ d₂ β bcoef hell hz hq hg hq3 hg3
      hqell hgell hhead R (fun r hr => ⟨(hR r hr).2.1, (hR r hr).2.2.2.1⟩)]
    dsimp only [F, G, coeff]
    ring
  rw [heq, norm_mul]
  have hnorm : ‖((((h.divisors.card : ℝ) ^ 2) : ℂ) / (Real.sqrt h : ℂ))‖ =
      (h.divisors.card : ℝ) ^ 2 / Real.sqrt h := by
    have hτ0 : (0 : ℝ) ≤ (h.divisors.card : ℝ) := Nat.cast_nonneg _
    simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hτ0, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hnorm]
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)

#print axioms covarianceHeadPeriod_high_squarefree
#print axioms covarianceHeadPeriod_high_coprime_six
#print axioms covarianceHeadPeriod_coprime
#print axioms covarianceTailResidueWeight
#print axioms covarianceTailResidueWeight_norm_le_one
#print axioms covarianceTailResidueWeight_reconstruct
#print axioms covarianceAllocatedTailBlock_eq_periodic
#print axioms covarianceAllocatedTailAverage
#print axioms covarianceAllocatedTailAverage_dyadic_bound

end EllipticFirstMoment
