import EllipticFirstMoment.PrincipalGaussLargeSieve
import EllipticFirstMoment.CriticalDivisorPolynomial
import EllipticFirstMoment.DivisorRangeBounds

set_option autoImplicit false

/-! # The actual coprime principal-residue polynomial moment

The displayed character includes all its original coprimality zeros.
The full radical-divisor expansion is enlarged to one common finite
divisor interval. Every resulting primitive polynomial is then controlled
by the proved weighted-fiber large sieve, with the external `1/r` retained.
Only Gallagher's named ordinary large sieve is an external input.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

noncomputable def principalGaussFamilyCharacter {c : ℕ} [NeZero c]
    (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2) (ψ : DirichletCharacter ℂ c)
    (x : PrincipalGaussFamilyDatum c) : DirichletCharacter ℂ (c * (x.1 : ℕ) ^ 2) :=
  denominatorTwistedCharacter
    (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp x.2.1.property).1)
    x.2.2 neg (v x.1) (m x.1) (hm x.1) ψ

theorem principalGaussFamilyCharacter_primitiveData {c : ℕ} [NeZero c]
    (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2) (ψ : DirichletCharacter ℂ c)
    (x : PrincipalGaussFamilyDatum c) :
    (⟨(principalGaussFamilyCharacter neg v m hm ψ x).conductor,
      (principalGaussFamilyCharacter neg v m hm ψ x).primitiveCharacter⟩ :
        PrimitiveCharacterLabel) = principalGaussFamilyPrimitiveData neg v m hm ψ x := rfl

/-- The common divisor interval is formed from the actual displayed
moduli. The temporary divisor-count bound is discharged in the uniform theorem. -/
theorem principalGaussFamily_coprime_second_moment_reduction
    {c : ℕ} [NeZero c] (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2) (ψ : DirichletCharacter ℂ c)
    (S : Finset (PrincipalGaussFamilyDatum c)) (R M : ℝ) (hM : 0 ≤ M)
    (hR : ∀ x ∈ S, ((c * (x.1 : ℕ) : ℕ) : ℝ) ≤ R)
    (hcard : ∀ x ∈ S,
      ((∏ p ∈ (c * (x.1 : ℕ)).primeFactors, p).divisors.card : ℝ) ≤ M)
    (s : Finset ℕ) (a : ℕ → ℂ) {u : ℂ} (hu : u.re = 1 / 2) :
    (∑ x ∈ S, principalGaussFamilyWeight x *
      ‖dirichletPolynomial (principalGaussFamilyCharacter neg v m hm ψ x) a s u‖ ^ 2) ≤
      M * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊,
        (∑ x ∈ S, principalGaussFamilyWeight x *
          ‖dirichletPolynomial (principalGaussFamilyPrimitiveData neg v m hm ψ x).2
            (fun l => a (r * l)) (divisibleQuotientIndices s r) u‖ ^ 2) / (r : ℝ) := by
  let B := fun (x : PrincipalGaussFamilyDatum c) (r : ℕ) =>
    ‖dirichletPolynomial (principalGaussFamilyPrimitiveData neg v m hm ψ x).2
      (fun l => a (r * l)) (divisibleQuotientIndices s r) u‖ ^ 2 / (r : ℝ)
  have hB : ∀ x r, 0 ≤ B x r := fun _ _ => by dsimp only [B]; positivity
  have hpoint (x : PrincipalGaussFamilyDatum c) (hx : x ∈ S) :
      ‖dirichletPolynomial (principalGaussFamilyCharacter neg v m hm ψ x) a s u‖ ^ 2 ≤
        M * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, B x r := by
    have hck : 0 < c * (x.1 : ℕ) :=
      Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne c)) x.1.pos
    have hsubset := radical_divisors_subset_real_range hck (hR x hx)
    have hnorm := denominatorTwistedCharacter_critical_norm_sq_le
      (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp x.2.1.property).1)
      x.2.2 neg (v x.1) (m x.1) (hm x.1) ψ s a hu
    calc
      _ ≤ ((∏ p ∈ (c * (x.1 : ℕ)).primeFactors, p).divisors.card : ℝ) *
          ∑ r ∈ (∏ p ∈ (c * (x.1 : ℕ)).primeFactors, p).divisors, B x r := hnorm
      _ ≤ M * ∑ r ∈ (∏ p ∈ (c * (x.1 : ℕ)).primeFactors, p).divisors, B x r :=
        mul_le_mul_of_nonneg_right (hcard x hx) (Finset.sum_nonneg fun r _ => hB x r)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun r _ _ => hB x r)) hM
  calc
    _ ≤ ∑ x ∈ S, principalGaussFamilyWeight x *
        (M * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, B x r) :=
      Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hpoint x hx) (principalGaussFamilyWeight_nonneg x)
    _ = M * ∑ x ∈ S, ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, principalGaussFamilyWeight x * B x r := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = M * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, ∑ x ∈ S, principalGaussFamilyWeight x * B x r := by
      rw [Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [B]
      ring

/-- The full displayed-character second moment, including its varying
coprimality zeros. Constants precede all arithmetic data and both lengths. -/
theorem principalGaussFamily_coprime_second_moment
    (hLS : GallagherOrdinaryLargeSieveInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℕ) [NeZero c],
      16 ∣ c → 3 ∣ c → d ∣ c →
      ∀ (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
        (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
        (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2)
        (K P : ℝ), 0 < K → 0 < P →
      ∀ S : Finset (PrincipalGaussFamilyDatum c),
      (∀ x ∈ S, K < ((x.1 : ℕ) : ℝ) ∧ ((x.1 : ℕ) : ℝ) ≤ 2 * K) →
      (∀ x ∈ S, 2 ^ v x.1 * m x.1 = c * (x.1 : ℕ)) →
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1) →
      ∀ s : Finset ℕ, (∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      ∀ u : ℂ, u.re = 1 / 2 →
      (∑ x ∈ S, principalGaussFamilyWeight x *
        ‖dirichletPolynomial (principalGaussFamilyCharacter neg v m hm ψ x) a s u‖ ^ 2) ≤
        C * ((c : ℝ) * K) ^ ε * K ^ (-1 / 4 : ℝ) *
          ((2 * (c : ℝ) * K) ^ 2 + P) * A ^ 2 := by
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨D, hD, hdiv⟩ := radical_divisor_card_le_real_power hδ
  obtain ⟨L, hL, hprimitive⟩ := principalGaussFamily_primitive_second_moment hLS hδ
  refine ⟨D * L * (1 + δ⁻¹) * (2 : ℝ) ^ (2 * δ), by positivity, ?_⟩
  intro c d _ hc16 hc3 hd ξ ψ neg v m _ hm K P hK hP S hinterval hmk hprincipal
    s hs a A hA ha u hu
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  by_cases hempty : S = ∅
  · subst S
    simp only [Finset.sum_empty]
    positivity
  let R : ℝ := 2 * (c : ℝ) * K
  have hRpos : 0 < R := by dsimp only [R]; positivity
  have hck (x : PrincipalGaussFamilyDatum c) (hx : x ∈ S) :
      ((c * (x.1 : ℕ) : ℕ) : ℝ) ≤ R := by
    rw [Nat.cast_mul]
    have hh := mul_le_mul_of_nonneg_left (hinterval x hx).2 hcR.le
    dsimp only [R]
    nlinarith
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hRone : 1 ≤ R := by
    have hh : (1 : ℝ) ≤ (c * (x₀.1 : ℕ) : ℕ) := by
      exact_mod_cast Nat.mul_pos hc x₀.1.pos
    exact hh.trans (hck x₀ hx₀)
  have hred := principalGaussFamily_coprime_second_moment_reduction
    neg v m hm ψ S R (D * R ^ δ) (by positivity) hck
    (fun x hx => hdiv (c * (x.1 : ℕ)) (Nat.mul_pos hc x.1.pos) R (hck x hx)) s a hu
  have hpoly (r : ℕ) (hr : r ∈ Finset.Icc 1 ⌊R⌋₊) :
      (∑ x ∈ S, principalGaussFamilyWeight x *
        ‖dirichletPolynomial (principalGaussFamilyPrimitiveData neg v m hm ψ x).2
          (fun l => a (r * l)) (divisibleQuotientIndices s r) u‖ ^ 2) ≤
        L * ((c : ℝ) * K) ^ δ * K ^ (-1 / 4 : ℝ) *
          (R ^ 2 + P / (r : ℝ)) * A ^ 2 := by
    have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
    exact hprimitive c d hc16 hc3 hd ξ ψ neg v m hm K (P / (r : ℝ))
      hK (div_pos hP (Nat.cast_pos.mpr hrpos)) S hinterval hmk hprincipal
      (divisibleQuotientIndices s r) (divisibleQuotientIndices_dyadic hP s hs hrpos)
      (fun l => a (r * l)) A hA
      (fun l hl => ha (r * l) (divisibleQuotientIndices_reconstruct hl)) u hu
  have hRpow : R ^ δ = (2 : ℝ) ^ δ * ((c : ℝ) * K) ^ δ := by
    dsimp only [R]
    rw [mul_assoc, Real.mul_rpow (by norm_num) (mul_pos hcR hK).le]
  have hpowers : R ^ δ * ((c : ℝ) * K) ^ δ * R ^ δ =
      (2 : ℝ) ^ (2 * δ) * ((c : ℝ) * K) ^ ε := by
    simp only [hRpow]
    have htwo : (2 : ℝ) ^ δ * (2 : ℝ) ^ δ = (2 : ℝ) ^ (2 * δ) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hthree : ((c : ℝ) * K) ^ δ * ((c : ℝ) * K) ^ δ *
        ((c : ℝ) * K) ^ δ = ((c : ℝ) * K) ^ ε := by
      rw [← Real.rpow_add (mul_pos hcR hK), ← Real.rpow_add (mul_pos hcR hK)]
      congr 1
      dsimp only [δ]
      ring
    calc
      _ = ((2 : ℝ) ^ δ * (2 : ℝ) ^ δ) *
          (((c : ℝ) * K) ^ δ * ((c : ℝ) * K) ^ δ * ((c : ℝ) * K) ^ δ) := by ring
      _ = _ := by rw [htwo, hthree]
  calc
    _ ≤ (D * R ^ δ) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊,
        (∑ x ∈ S, principalGaussFamilyWeight x *
          ‖dirichletPolynomial (principalGaussFamilyPrimitiveData neg v m hm ψ x).2
            (fun l => a (r * l)) (divisibleQuotientIndices s r) u‖ ^ 2) / (r : ℝ) := hred
    _ ≤ (D * R ^ δ) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊,
        (L * ((c : ℝ) * K) ^ δ * K ^ (-1 / 4 : ℝ) *
          (R ^ 2 + P / (r : ℝ)) * A ^ 2) / (r : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun r hr =>
        div_le_div_of_nonneg_right (hpoly r hr) (Nat.cast_nonneg r)
    _ = (D * R ^ δ) * (L * ((c : ℝ) * K) ^ δ * K ^ (-1 / 4 : ℝ) * A ^ 2) *
        ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (R ^ 2 + P / (r : ℝ)) / (r : ℝ) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ ≤ (D * R ^ δ) * (L * ((c : ℝ) * K) ^ δ * K ^ (-1 / 4 : ℝ) * A ^ 2) *
        ((1 + δ⁻¹) * R ^ δ * (R ^ 2 + P)) :=
      mul_le_mul_of_nonneg_left (ordinary_divisor_sum_le_small_power hδ hRone hP.le)
        (by positivity)
    _ = (D * L * (1 + δ⁻¹)) * (R ^ δ * ((c : ℝ) * K) ^ δ * R ^ δ) *
        K ^ (-1 / 4 : ℝ) * (R ^ 2 + P) * A ^ 2 := by ring
    _ = _ := by rw [hpowers]; dsimp only [R]; ring

/-- The principal pole-polynomial estimate with all original coprimality
zeros and arbitrary additional bounded complex factors retained. -/
theorem principalGaussFamily_coprime_first_moment
    (hLS : GallagherOrdinaryLargeSieveInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℕ) [NeZero c],
      16 ∣ c → 3 ∣ c → d ∣ c →
      ∀ (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
        (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
        (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2)
        (K P : ℝ), 0 < K → 0 < P →
      ∀ S : Finset (PrincipalGaussFamilyDatum c),
      (∀ x ∈ S, K < ((x.1 : ℕ) : ℝ) ∧ ((x.1 : ℕ) : ℝ) ≤ 2 * K) →
      (∀ x ∈ S, 2 ^ v x.1 * m x.1 = c * (x.1 : ℕ)) →
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1) →
      ∀ s : Finset ℕ, (∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      ∀ u : ℂ, u.re = 1 / 2 →
      ∀ b : PrincipalGaussFamilyDatum c → ℂ,
      (∀ x ∈ S, ‖b x‖ ≤ principalGaussFamilyWeight x) →
      ‖∑ x ∈ S, b x *
        dirichletPolynomial (principalGaussFamilyCharacter neg v m hm ψ x) a s u‖ ≤
        C * ((c : ℝ) * K) ^ ε * K ^ (-1 / 8 : ℝ) *
          Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A := by
  obtain ⟨D, hD, htotal⟩ := principalGaussFamilyWeight_epsilon_dyadic_sum hε
  obtain ⟨L, hL, hsecond⟩ := principalGaussFamily_coprime_second_moment hLS hε
  refine ⟨Real.sqrt (D * L), Real.sqrt_pos.mpr (mul_pos hD hL), ?_⟩
  intro c d _ hc16 hc3 hd ξ ψ neg v m _ hm K P hK hP S hinterval hmk hprincipal
    s hs a A hA ha u hu b hb
  let F := fun x => dirichletPolynomial (principalGaussFamilyCharacter neg v m hm ψ x) a s u
  have hcs := norm_sum_sq_le_weight_sum_mul_sq_sum S principalGaussFamilyWeight b F
    (fun x _ => principalGaussFamilyWeight_nonneg x) hb
  have htotal' := htotal c d hd ξ K hK S hprincipal hinterval
  have hsecond' := hsecond c d hc16 hc3 hd ξ ψ neg v m hm K P hK hP
    S hinterval hmk hprincipal s hs a A hA ha u hu
  have hcR : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have htarget : 0 ≤ Real.sqrt (D * L) * ((c : ℝ) * K) ^ ε * K ^ (-1 / 8 : ℝ) *
      Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) htarget).mp
  calc
    _ ≤ (∑ x ∈ S, principalGaussFamilyWeight x) *
        ∑ x ∈ S, principalGaussFamilyWeight x * ‖F x‖ ^ 2 := hcs
    _ ≤ (D * ((c : ℝ) * K) ^ ε) *
        (L * ((c : ℝ) * K) ^ ε * K ^ (-1 / 4 : ℝ) *
          ((2 * (c : ℝ) * K) ^ 2 + P) * A ^ 2) :=
      mul_le_mul htotal' hsecond'
        (Finset.sum_nonneg fun x _ =>
          mul_nonneg (principalGaussFamilyWeight_nonneg x) (sq_nonneg _)) (by positivity)
    _ = _ := by
      have hKpow : (K ^ (-1 / 8 : ℝ)) ^ 2 = K ^ (-1 / 4 : ℝ) := by
        rw [← Real.rpow_mul_natCast hK.le]
        norm_num
      calc
        _ = (Real.sqrt (D * L)) ^ 2 * (((c : ℝ) * K) ^ ε) ^ 2 *
            (K ^ (-1 / 8 : ℝ)) ^ 2 *
              (Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P)) ^ 2 * A ^ 2 := by
          rw [Real.sq_sqrt (mul_pos hD hL).le, hKpow,
            Real.sq_sqrt (show 0 ≤ (2 * (c : ℝ) * K) ^ 2 + P by positivity)]
          ring
        _ = _ := by ring

#print axioms principalGaussFamilyCharacter_primitiveData
#print axioms principalGaussFamily_coprime_second_moment_reduction
#print axioms principalGaussFamily_coprime_second_moment
#print axioms principalGaussFamily_coprime_first_moment

end EllipticFirstMoment
