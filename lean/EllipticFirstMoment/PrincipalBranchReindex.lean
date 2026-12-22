import EllipticFirstMoment.PrincipalCoprimeLargeSieve

set_option autoImplicit false

/-! # Exact fixed-Fourier-branch reindexing and complex Gauss coefficients

For a fixed first Fourier modulus `d`, an original branch records its
actual Gauss datum and the divisor `e` with `d=(c/gcd(c,g₀))/e`.
The parameter is reconstructed by a natural quotient, so its projection
onto the actual Gauss family is injective and preserves arbitrary finite
complex sums, including summands that depend on `e`.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

noncomputable def divisorGaussCoefficient {Q : ℕ} [NeZero Q]
    (x : PrincipalGaussDatum Q) : ℂ := by
  letI : NeZero (Q / x.1.val) := ⟨(divisorQuotient_pos x.1).ne'⟩
  exact gaussSum x.2 ZMod.stdAddChar /
    (((Q / x.1.val).totient : ℂ) * (cubeDivisorRoot x.1.val : ℂ))

theorem divisorGaussCoefficient_norm {Q : ℕ} [NeZero Q]
    (x : PrincipalGaussDatum Q) : ‖divisorGaussCoefficient x‖ = divisorGaussWeight x := by
  haveI : NeZero (Q / x.1.val) := ⟨(divisorQuotient_pos x.1).ne'⟩
  simp only [divisorGaussCoefficient, divisorGaussWeight, norm_div, norm_mul,
    Complex.norm_natCast]

noncomputable def principalGaussFamilyCoefficient {c : ℕ} [NeZero c]
    (x : PrincipalGaussFamilyDatum c) : ℂ := divisorGaussCoefficient x.2

theorem principalGaussFamilyCoefficient_norm {c : ℕ} [NeZero c]
    (x : PrincipalGaussFamilyDatum c) :
    ‖principalGaussFamilyCoefficient x‖ = principalGaussFamilyWeight x :=
  divisorGaussCoefficient_norm x.2

/-- Original `e` branches after fixing the first Fourier modulus. The
remaining original indices `k,g,χ` are all retained inside the first factor. -/
abbrev PrincipalGaussBranchDatum (c d : ℕ) :=
  {xe : PrincipalGaussFamilyDatum c × ℕ //
    xe.2 ∣ c / c.gcd (cubeDivisorRoot xe.1.2.1.val) ∧
    c / c.gcd (cubeDivisorRoot xe.1.2.1.val) / xe.2 = d}

def principalGaussBranchParameter (c d : ℕ) (x : PrincipalGaussFamilyDatum c) : ℕ :=
  c / c.gcd (cubeDivisorRoot x.2.1.val) / d

theorem principalGaussBranchParameter_eq {c d : ℕ} [NeZero c]
    (x : PrincipalGaussBranchDatum c d) :
    principalGaussBranchParameter c d x.val.1 = x.val.2 := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hperiod : 0 < c / c.gcd (cubeDivisorRoot x.val.1.2.1.val) :=
    Nat.div_pos (Nat.gcd_le_left _ hc) (Nat.gcd_pos_of_pos_left _ hc)
  dsimp only [principalGaussBranchParameter]
  have heq := congrArg (fun u : ℕ =>
    c / c.gcd (cubeDivisorRoot x.val.1.2.1.val) / u) x.property.2
  exact heq.symm.trans (Nat.div_div_self x.property.1 hperiod.ne')

theorem principalGaussBranchParameter_pos {c d : ℕ} [NeZero c]
    (x : PrincipalGaussBranchDatum c d) : 0 < x.val.2 := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hperiod : 0 < c / c.gcd (cubeDivisorRoot x.val.1.2.1.val) :=
    Nat.div_pos (Nat.gcd_le_left _ hc) (Nat.gcd_pos_of_pos_left _ hc)
  exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hperiod.ne' x.property.1)

theorem principalGaussBranch_projection_injective {c d : ℕ} [NeZero c] :
    Function.Injective (fun x : PrincipalGaussBranchDatum c d => x.val.1) := by
  intro x y hxy
  apply Subtype.ext
  apply Prod.ext hxy
  calc
    x.val.2 = principalGaussBranchParameter c d x.val.1 :=
      (principalGaussBranchParameter_eq x).symm
    _ = principalGaussBranchParameter c d y.val.1 := congrArg _ hxy
    _ = y.val.2 := principalGaussBranchParameter_eq y

/-- Exact reindexing of arbitrary original branch-dependent summands. -/
theorem principalGaussBranch_sum_eq_image {c d : ℕ} [NeZero c]
    (S : Finset (PrincipalGaussBranchDatum c d))
    (F : PrincipalGaussFamilyDatum c → ℕ → ℂ) :
    (∑ x ∈ S, F x.val.1 x.val.2) =
      ∑ y ∈ S.image (fun x => x.val.1), F y (principalGaussBranchParameter c d y) := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x _
    rw [principalGaussBranchParameter_eq]
  · exact fun _ _ _ _ h => principalGaussBranch_projection_injective h

/-- The branch scale `1/e` and any bounded factor can be absorbed without
changing the actual Gauss weight used by the weighted-fiber estimate. -/
theorem principalGaussBranch_coefficient_norm_le {c d : ℕ} [NeZero c]
    (x : PrincipalGaussBranchDatum c d) (b : ℂ) (hb : ‖b‖ ≤ 1) :
    ‖principalGaussFamilyCoefficient x.val.1 * b / (x.val.2 : ℂ)‖ ≤
      principalGaussFamilyWeight x.val.1 := by
  rw [norm_div, norm_mul, principalGaussFamilyCoefficient_norm, Complex.norm_natCast]
  have he1 : (1 : ℝ) ≤ x.val.2 := by exact_mod_cast principalGaussBranchParameter_pos x
  calc
    _ ≤ principalGaussFamilyWeight x.val.1 / (x.val.2 : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (principalGaussFamilyWeight_nonneg _) hb) (Nat.cast_nonneg _)
    _ ≤ _ := div_le_self (principalGaussFamilyWeight_nonneg _) he1

/-- The pole-polynomial estimate in the original fixed-Fourier branch
indices, with the complex Gauss sum and the actual `1/e` scale. -/
theorem principalGaussBranch_pole_polynomial_bound
    (hLS : GallagherOrdinaryLargeSieveInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℕ) [NeZero c],
      16 ∣ c → 3 ∣ c → d ∣ c →
      ∀ (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
        (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
        (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2)
        (K P : ℝ), 0 < K → 0 < P →
      ∀ S : Finset (PrincipalGaussBranchDatum c d),
      (∀ x ∈ S, K < ((x.val.1.1 : ℕ) : ℝ) ∧ ((x.val.1.1 : ℕ) : ℝ) ≤ 2 * K) →
      (∀ x ∈ S, 2 ^ v x.val.1.1 * m x.val.1.1 = c * (x.val.1.1 : ℕ)) →
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left
          (c * (x.val.1.1 : ℕ) ^ 2 / x.val.1.2.1.val) d) x.val.1.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right
            (c * (x.val.1.1 : ℕ) ^ 2 / x.val.1.2.1.val) d) ξ = 1) →
      ∀ s : Finset ℕ, (∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      ∀ u : ℂ, u.re = 1 / 2 →
      ∀ b : PrincipalGaussFamilyDatum c → ℕ → ℂ,
      (∀ x ∈ S, ‖b x.val.1 x.val.2‖ ≤ 1) →
      ‖∑ x ∈ S,
        (principalGaussFamilyCoefficient x.val.1 * b x.val.1 x.val.2 / (x.val.2 : ℂ)) *
          dirichletPolynomial (principalGaussFamilyCharacter neg v m hm ψ x.val.1) a s u‖ ≤
        C * ((c : ℝ) * K) ^ ε * K ^ (-1 / 8 : ℝ) *
          Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A := by
  obtain ⟨C, hC, hbound⟩ := principalGaussFamily_coprime_first_moment hLS hε
  refine ⟨C, hC, ?_⟩
  intro c d _ hc16 hc3 hd ξ ψ neg v m _ hm K P hK hP S hinterval hmk hprincipal
    s hs a A hA ha u hu b hb
  let S' := S.image (fun x => x.val.1)
  have hinterval' : ∀ x ∈ S',
      K < ((x.1 : ℕ) : ℝ) ∧ ((x.1 : ℕ) : ℝ) ≤ 2 * K := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hinterval y hy
  have hmk' : ∀ x ∈ S', 2 ^ v x.1 * m x.1 = c * (x.1 : ℕ) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hmk y hy
  have hprincipal' : ∀ x ∈ S',
      (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hprincipal y hy
  have hb' : ∀ x ∈ S',
      ‖principalGaussFamilyCoefficient x * b x (principalGaussBranchParameter c d x) /
        (principalGaussBranchParameter c d x : ℂ)‖ ≤ principalGaussFamilyWeight x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [principalGaussBranchParameter_eq]
    exact principalGaussBranch_coefficient_norm_le y _ (hb y hy)
  have hsum := principalGaussBranch_sum_eq_image S
    (fun x e => (principalGaussFamilyCoefficient x * b x e / (e : ℂ)) *
      dirichletPolynomial (principalGaussFamilyCharacter neg v m hm ψ x) a s u)
  rw [hsum]
  exact hbound c d hc16 hc3 hd ξ ψ neg v m hm K P hK hP S' hinterval' hmk' hprincipal'
    s hs a A hA ha u hu
    (fun x => principalGaussFamilyCoefficient x * b x (principalGaussBranchParameter c d x) /
      (principalGaussBranchParameter c d x : ℂ)) hb'

#print axioms divisorGaussCoefficient_norm
#print axioms principalGaussFamilyCoefficient_norm
#print axioms principalGaussBranchParameter_eq
#print axioms principalGaussBranchParameter_pos
#print axioms principalGaussBranch_projection_injective
#print axioms principalGaussBranch_sum_eq_image
#print axioms principalGaussBranch_coefficient_norm_le
#print axioms principalGaussBranch_pole_polynomial_bound

end EllipticFirstMoment
