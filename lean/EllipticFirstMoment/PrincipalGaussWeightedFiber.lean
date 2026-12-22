import EllipticFirstMoment.PrincipalGaussDyadicTotal
import EllipticFirstMoment.SquareclassDyadicPoleWeight

/-! # The actual maximal weighted primitive-output fiber

The divisor factors are combined with the proved dyadic squareclass sum.
For the actual dependent Gauss data, the parity condition is then derived
from the principal Mellin equation and the entire primitive output datum.
The final constant precedes all periods, Fourier characters, reciprocity
data, cutoffs, finite families, and output data. Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

/-- The arithmetic finite sum before inserting the actual character
fiber. Its parity hypothesis is discharged in the final theorem. -/
theorem divisor_poleWeight_dyadic_sum_le_of_parity
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, 0 < c → ∀ K : ℝ, 0 < K → ∀ S : Finset ℕ,
      (∀ k ∈ S, K < (k : ℝ) ∧ (k : ℝ) ≤ 2 * K) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ p : ℕ, p.Prime → ¬ p ∣ c →
        a.factorization p % 2 = b.factorization p % 2) →
      (∑ k ∈ S, ((c * k ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight k) ≤
        C * (c : ℝ) ^ (2 * δ) * K ^ (-1 / 4 + 5 * δ / 2) := by
  obtain ⟨D, hD, hdiv4⟩ := card_divisors_pow_subpolynomial 4 hδ
  obtain ⟨H, hH, hdiv1⟩ := card_divisors_pow_subpolynomial 1 hδ
  obtain ⟨E, hE, hsum⟩ := poleWeight_dyadic_sum_le_divisors_of_parity hδ hδhalf
  refine ⟨D * E * H * (2 : ℝ) ^ (2 * δ),
    mul_pos (mul_pos (mul_pos hD hE) hH) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro c hc K hK S hS hparity
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcPow : 0 ≤ (c : ℝ) ^ δ := Real.rpow_nonneg hcR.le _
  have hscale : 0 ≤ D * (c : ℝ) ^ δ * (2 * K) ^ (2 * δ) :=
    mul_nonneg (mul_nonneg hD.le hcPow) (Real.rpow_nonneg (by positivity) _)
  have hterm (k : ℕ) (hk : k ∈ S) :
      ((c * k ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight k ≤
        (D * (c : ℝ) ^ δ * (2 * K) ^ (2 * δ)) * poleDenominatorWeight k := by
    have hkR : (0 : ℝ) < k := hK.trans (hS k hk).1
    have hkpos : 0 < k := by exact_mod_cast hkR
    have hmon := Real.rpow_le_rpow hkR.le (hS k hk).2
      (by positivity : (0 : ℝ) ≤ 2 * δ)
    have hfour : ((c * k ^ 2).divisors.card : ℝ) ^ 4 ≤
        D * (c : ℝ) ^ δ * (k : ℝ) ^ (2 * δ) := by
      calc
        _ ≤ D * ((c * k ^ 2 : ℕ) : ℝ) ^ δ :=
          hdiv4 (c * k ^ 2) (Nat.mul_pos hc (pow_pos hkpos _))
        _ = _ := by
          rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow hcR.le (sq_nonneg _),
            ← Real.rpow_natCast_mul hkR.le]
          ring
    exact mul_le_mul_of_nonneg_right
      (hfour.trans (mul_le_mul_of_nonneg_left hmon (mul_nonneg hD.le hcPow)))
      (poleDenominatorWeight_pos k).le
  have hdivc : (c.divisors.card : ℝ) ≤ H * (c : ℝ) ^ δ := by
    simpa only [pow_one] using hdiv1 c hc
  have hcpow : (c : ℝ) ^ δ * (c : ℝ) ^ δ = (c : ℝ) ^ (2 * δ) := by
    rw [← Real.rpow_add hcR, show δ + δ = 2 * δ by ring]
  have hKpow : K ^ (2 * δ) * K ^ (-1 / 4 + δ / 2) =
      K ^ (-1 / 4 + 5 * δ / 2) := by
    rw [← Real.rpow_add hK,
      show 2 * δ + (-1 / 4 + δ / 2) = (-1 / 4 : ℝ) + 5 * δ / 2 by ring]
  calc
    _ ≤ ∑ k ∈ S, (D * (c : ℝ) ^ δ * (2 * K) ^ (2 * δ)) *
        poleDenominatorWeight k := Finset.sum_le_sum hterm
    _ = (D * (c : ℝ) ^ δ * (2 * K) ^ (2 * δ)) *
        ∑ k ∈ S, poleDenominatorWeight k := by rw [Finset.mul_sum]
    _ ≤ (D * (c : ℝ) ^ δ * (2 * K) ^ (2 * δ)) *
        (E * (c.divisors.card : ℝ) * K ^ (-1 / 4 + δ / 2)) :=
      mul_le_mul_of_nonneg_left (hsum c hc K hK S hS hparity) hscale
    _ ≤ (D * (c : ℝ) ^ δ * (2 * K) ^ (2 * δ)) *
        (E * (H * (c : ℝ) ^ δ) * K ^ (-1 / 4 + δ / 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdivc hE.le)
          (Real.rpow_nonneg hK.le _)) hscale
    _ = (D * E * H * (2 : ℝ) ^ (2 * δ)) *
        ((c : ℝ) ^ δ * (c : ℝ) ^ δ) *
        (K ^ (2 * δ) * K ^ (-1 / 4 + δ / 2)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hK.le]
      ring
    _ = _ := by rw [hcpow, hKpow]

/-- The full primitive output of a genuine divisor/character datum,
with the fixed-period and signed reciprocity characters used in the
manuscript. Both the conductor and the primitive character are retained. -/
noncomputable def principalGaussFamilyPrimitiveData {c : ℕ} [NeZero c]
    (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2) (ψ : DirichletCharacter ℂ c)
    (x : PrincipalGaussFamilyDatum c) : Σ f : ℕ, DirichletCharacter ℂ f :=
  primitiveTwistData
    (fixedReciprocityTwist (Nat.dvd_mul_right c ((x.1 : ℕ) ^ 2))
      neg (v x.1) (m x.1) (hm x.1) ψ)
    (changeLevel (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp x.2.1.property).1) x.2.2)

theorem principalGaussFamilyPrimitiveData_cube_profile
    {c d : ℕ} [NeZero c] (hc2 : 2 ∣ c) (hd : d ∣ c)
    (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
    (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
    (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2)
    (x : PrincipalGaussFamilyDatum c)
    (hmk : 2 ^ v x.1 * m x.1 = c * (x.1 : ℕ))
    (hprincipal :
      (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1)
    (ω : Σ f : ℕ, DirichletCharacter ℂ f)
    (hω : principalGaussFamilyPrimitiveData neg v m hm ψ x = ω)
    (p : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ c) :
    (x.1 : ℕ).factorization p % 2 = (ω.2 ^ 3).conductor.factorization p :=
  principal_twisted_primitive_data_cube_profile hc2
    (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp x.2.1.property).1) hd x.2.2 ξ ψ
    neg (v x.1) (m x.1) (hm x.1) hmk hprincipal ω hω p hp hpc

/-- The maximal weighted fiber for actual principal Gauss data.
No parity, squarefree-class count, or weighted-fiber bound is assumed.
The conclusion applies to any finite family with a fixed full primitive
output, so it also applies to each output filter of a larger family. -/
theorem principalGaussFamilyWeight_uniform_primitive_fiber
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2) :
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
        C * (c : ℝ) ^ (2 * δ) * K ^ (-1 / 4 + 5 * δ / 2) := by
  obtain ⟨C, hC, hbound⟩ := divisor_poleWeight_dyadic_sum_le_of_parity hδ hδhalf
  refine ⟨C, hC, ?_⟩
  intro c d _ hc2 hd ξ ψ neg v m _ hm K hK S hS hmk hprincipal ω hω
  let T : Finset ℕ := (S.image Sigma.fst).image PNat.val
  have hT (k : ℕ) (hk : k ∈ T) : K < (k : ℝ) ∧ (k : ℝ) ≤ 2 * K := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact hS x hx
  have hparity : ∀ a ∈ T, ∀ b ∈ T, ∀ p : ℕ, p.Prime → ¬ p ∣ c →
      a.factorization p % 2 = b.factorization p % 2 := by
    intro a ha b hb p hp hpc
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    have hxprofile := principalGaussFamilyPrimitiveData_cube_profile hc2 hd ξ ψ
      neg v m hm x (hmk x hx) (hprincipal x hx) ω (hω x hx) p hp hpc
    have hyprofile := principalGaussFamilyPrimitiveData_cube_profile hc2 hd ξ ψ
      neg v m hm y (hmk y hy) (hprincipal y hy) ω (hω y hy) p hp hpc
    exact hxprofile.trans hyprofile.symm
  have hindex :
      (∑ k ∈ S.image Sigma.fst,
        ((c * (k : ℕ) ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight (k : ℕ)) =
      ∑ k ∈ T, ((c * k ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight k := by
    dsimp only [T]
    symm
    apply Finset.sum_image
    intro a _ b _ hab
    exact PNat.coe_injective hab
  calc
    _ ≤ ∑ k ∈ S.image Sigma.fst,
        ((c * (k : ℕ) ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight (k : ℕ) :=
      principalGaussFamilyWeight_sum_le hd ξ S hprincipal
    _ = ∑ k ∈ T, ((c * k ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight k := hindex
    _ ≤ _ := hbound c (Nat.pos_of_ne_zero (NeZero.ne c)) K hK T hT hparity

#print axioms divisor_poleWeight_dyadic_sum_le_of_parity
#print axioms principalGaussFamilyPrimitiveData_cube_profile
#print axioms principalGaussFamilyWeight_uniform_primitive_fiber

end EllipticFirstMoment
