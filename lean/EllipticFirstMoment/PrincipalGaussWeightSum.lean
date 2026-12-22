import EllipticFirstMoment.PoleDenominatorWeight
import EllipticFirstMoment.CubeCharacterFibers
import EllipticFirstMoment.PeriodicFourierLabels
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The actual sum of principal Gauss weights at a fixed index

The finite set consists of genuine divisors `g | Q` and characters modulo
`Q/g`. The principal condition is imposed after change of level to
`lcm(Q/g,d)`. Reindexing by the divisor subtype and summing the actual
character fibers gives `τ(Q)^4 F(k)` for `Q = c k²`.

The last lemma specializes the already proved uniqueness of the branch
parameter `e` to the actual `cubeDivisorRoot g`. Thus fixing the first
Fourier modulus `d` creates no additional `e` multiplicity. The full
Mellin-expression reindexing is not asserted here.

Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

theorem cube_primeFactors_card_le_divisors_sq {q : ℕ} [NeZero q] :
    3 ^ q.primeFactors.card ≤ q.divisors.card ^ 2 := by
  calc
    _ ≤ 4 ^ q.primeFactors.card := Nat.pow_le_pow_left (by decide : 3 ≤ 4) _
    _ = (2 ^ q.primeFactors.card) ^ 2 := by
      rw [← pow_mul, mul_comm q.primeFactors.card 2, pow_mul]
      rfl
    _ ≤ _ := Nat.pow_le_pow_left (by
      simpa only [Finset.card_powerset] using
        primeFactors_powerset_card_le_divisors (NeZero.ne q)) 2

noncomputable def principalMellinCharacters (q d : ℕ) (ξ : DirichletCharacter ℂ d) :
    Finset (DirichletCharacter ℂ q) :=
  Finset.univ.filter (fun χ =>
    (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
      changeLevel (Nat.dvd_lcm_right q d) ξ = 1)

theorem mem_principalMellinCharacters {q d : ℕ} (ξ : DirichletCharacter ℂ d)
    (χ : DirichletCharacter ℂ q) :
    χ ∈ principalMellinCharacters q d ξ ↔
      (changeLevel (Nat.dvd_lcm_left q d) χ)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right q d) ξ = 1 := by
  simp only [principalMellinCharacters, Finset.mem_filter, Finset.mem_univ, true_and]

theorem principalMellinCharacters_card_le {q d : ℕ} [NeZero q] [NeZero d]
    (ξ : DirichletCharacter ℂ d) :
    (principalMellinCharacters q d ξ).card ≤ q.divisors.card ^ 2 := by
  haveI : NeZero (q.lcm d) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne d)⟩
  exact (lifted_inverse_cube_twist_fiber_card_le (Nat.dvd_lcm_left q d)
    Finset.univ (changeLevel (Nat.dvd_lcm_right q d) ξ) 1).trans
    cube_primeFactors_card_le_divisors_sq

abbrev PrincipalGaussDatum (Q : ℕ) :=
  Σ g : Q.divisors, DirichletCharacter ℂ (Q / g.val)

theorem divisorQuotient_pos {Q : ℕ} [NeZero Q] (g : Q.divisors) : 0 < Q / g.val :=
  Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) (Nat.mem_divisors.mp g.property).1)
    (Nat.pos_of_mem_divisors g.property)

noncomputable def divisorGaussWeight {Q : ℕ} [NeZero Q] (x : PrincipalGaussDatum Q) : ℝ := by
  letI : NeZero (Q / x.1.val) := ⟨(divisorQuotient_pos x.1).ne'⟩
  exact ‖gaussSum x.2 ZMod.stdAddChar‖ /
    (((Q / x.1.val).totient : ℝ) * (cubeDivisorRoot x.1.val : ℝ))

theorem divisorGaussWeight_nonneg {Q : ℕ} [NeZero Q] (x : PrincipalGaussDatum Q) :
    0 ≤ divisorGaussWeight x := by
  unfold divisorGaussWeight
  exact div_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem divisorGaussWeight_le {c k : ℕ} [NeZero c] [NeZero k]
    (g : (c * k ^ 2).divisors) (χ : DirichletCharacter ℂ (c * k ^ 2 / g.val)) :
    divisorGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * k ^ 2)) ≤
      ((c * k ^ 2 / g.val).divisors.card : ℝ) * poleDenominatorWeight k := by
  haveI : NeZero (c * k ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  change ‖gaussSum χ ZMod.stdAddChar‖ /
    (((c * k ^ 2 / g.val).totient : ℝ) * (cubeDivisorRoot g.val : ℝ)) ≤ _
  exact principal_gauss_weight_le_divisors_mul_poleWeight
    (Nat.pos_of_ne_zero (NeZero.ne c)) (Nat.pos_of_mem_divisors g.property)
    (Nat.pos_of_ne_zero (NeZero.ne k))
    (Nat.mul_div_cancel' (Nat.mem_divisors.mp g.property).1) χ

theorem principalGaussWeight_divisor_fiber_sum_le
    {c k d : ℕ} [NeZero c] [NeZero k] [NeZero d]
    (ξ : DirichletCharacter ℂ d) (g : (c * k ^ 2).divisors) :
    (∑ χ ∈ principalMellinCharacters (c * k ^ 2 / g.val) d ξ,
      divisorGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * k ^ 2))) ≤
      ((c * k ^ 2).divisors.card : ℝ) ^ 3 * poleDenominatorWeight k := by
  haveI : NeZero (c * k ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  have hcard : ((principalMellinCharacters (c * k ^ 2 / g.val) d ξ).card : ℝ) ≤
      ((c * k ^ 2 / g.val).divisors.card : ℝ) ^ 2 := by
    exact_mod_cast principalMellinCharacters_card_le (q := c * k ^ 2 / g.val) ξ
  have hdiv : (c * k ^ 2 / g.val).divisors.card ≤ (c * k ^ 2).divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne (c * k ^ 2))
      (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp g.property).1))
  calc
    _ ≤ ∑ _χ ∈ principalMellinCharacters (c * k ^ 2 / g.val) d ξ,
        ((c * k ^ 2 / g.val).divisors.card : ℝ) * poleDenominatorWeight k :=
      Finset.sum_le_sum (fun χ _ => divisorGaussWeight_le g χ)
    _ = ((principalMellinCharacters (c * k ^ 2 / g.val) d ξ).card : ℝ) *
        (((c * k ^ 2 / g.val).divisors.card : ℝ) * poleDenominatorWeight k) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((c * k ^ 2 / g.val).divisors.card : ℝ) ^ 2 *
        (((c * k ^ 2 / g.val).divisors.card : ℝ) * poleDenominatorWeight k) :=
      mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (Nat.cast_nonneg _) (poleDenominatorWeight_pos k).le)
    _ = ((c * k ^ 2 / g.val).divisors.card : ℝ) ^ 3 * poleDenominatorWeight k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdiv) 3)
      (poleDenominatorWeight_pos k).le

/-- The fixed-index principal weight estimate for a genuine finite
family of divisors and characters. No weighted-fiber estimate is input. -/
theorem principalGaussWeight_sum_le {c k d : ℕ} [NeZero c] [NeZero k]
    (hd : d ∣ c) (ξ : DirichletCharacter ℂ d)
    (s : Finset (PrincipalGaussDatum (c * k ^ 2)))
    (hprincipal : ∀ x ∈ s,
      (changeLevel (Nat.dvd_lcm_left (c * k ^ 2 / x.1.val) d) x.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * k ^ 2 / x.1.val) d) ξ = 1) :
    (∑ x ∈ s, divisorGaussWeight x) ≤
      ((c * k ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight k := by
  haveI : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne c) hd⟩
  let T : Finset (PrincipalGaussDatum (c * k ^ 2)) :=
    Finset.univ.sigma (fun g : (c * k ^ 2).divisors =>
      principalMellinCharacters (c * k ^ 2 / g.val) d ξ)
  have hsub : s ⊆ T := by
    intro x hx
    apply Finset.mem_sigma.mpr
    exact ⟨Finset.mem_univ x.1, (mem_principalMellinCharacters ξ x.2).mpr (hprincipal x hx)⟩
  calc
    _ ≤ ∑ x ∈ T, divisorGaussWeight x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => divisorGaussWeight_nonneg x)
    _ = ∑ g : (c * k ^ 2).divisors,
        ∑ χ ∈ principalMellinCharacters (c * k ^ 2 / g.val) d ξ,
          divisorGaussWeight (⟨g, χ⟩ : PrincipalGaussDatum (c * k ^ 2)) := by
      dsimp only [T]
      rw [Finset.sum_sigma]
    _ ≤ ∑ _g : (c * k ^ 2).divisors,
        ((c * k ^ 2).divisors.card : ℝ) ^ 3 * poleDenominatorWeight k :=
      Finset.sum_le_sum (fun g _ => principalGaussWeight_divisor_fiber_sum_le ξ g)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring

/-- Once the actual `g` and Fourier modulus `d` are fixed, the divisor
branch `e` is unique. This is an established arithmetic connection, not
an additional divisor loss in `principalGaussWeight_sum_le`. -/
theorem principal_fixed_modulus_branch_unique {c : ℕ} [NeZero c]
    (g d e₁ e₂ : ℕ)
    (h₁ : e₁ ∣ c / c.gcd (cubeDivisorRoot g))
    (h₂ : e₂ ∣ c / c.gcd (cubeDivisorRoot g))
    (hd₁ : c / c.gcd (cubeDivisorRoot g) / e₁ = d)
    (hd₂ : c / c.gcd (cubeDivisorRoot g) / e₂ = d) : e₁ = e₂ :=
  periodicFourier_branch_unique (cubeDivisorRoot g) e₁ e₂ h₁ h₂ (hd₁.trans hd₂.symm)

#print axioms principalMellinCharacters_card_le
#print axioms divisorGaussWeight_le
#print axioms principalGaussWeight_divisor_fiber_sum_le
#print axioms principalGaussWeight_sum_le
#print axioms principal_fixed_modulus_branch_unique

end EllipticFirstMoment
