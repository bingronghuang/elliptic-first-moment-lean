import EllipticFirstMoment.PrincipalGaussFamilySum
import EllipticFirstMoment.PoleWeightSeries
import EllipticFirstMoment.DivisorGrowth

/-! # Uniform total principal Gauss weight on a dyadic interval

The actual family sum is bounded using the proved divisor estimate and
the proved series for `F(k) k^(-δ)`. The map from positive natural indices
to natural indices is injective, so no multiplicity enters that series.
Only the upper endpoint is needed for the total weight; the final theorem
also retains the manuscript's full dyadic interval. Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

theorem poleWeight_pnat_sum_eq_nat_image (δ : ℝ) (s : Finset ℕ+) :
    (∑ k ∈ s, poleDenominatorWeight (k : ℕ) * ((k : ℕ) : ℝ) ^ (-δ)) =
      ∑ n ∈ s.image PNat.val, poleDenominatorWeight n * (n : ℝ) ^ (-δ) := by
  symm
  apply Finset.sum_image
  intro a _ b _ hab
  exact PNat.coe_injective hab

theorem poleWeight_rpow_index_identity {c k : ℕ} (hc : 0 < c) (hk : 0 < k) (δ : ℝ) :
    ((c * k ^ 2 : ℕ) : ℝ) ^ δ * poleDenominatorWeight k =
      (c : ℝ) ^ δ * (k : ℝ) ^ (3 * δ) *
        (poleDenominatorWeight k * (k : ℝ) ^ (-δ)) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have he : (k : ℝ) ^ (2 * δ) = (k : ℝ) ^ (3 * δ) * (k : ℝ) ^ (-δ) := by
    rw [← Real.rpow_add hkR, show 3 * δ + -δ = 2 * δ by ring]
  rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow hcR.le (sq_nonneg _),
    ← Real.rpow_natCast_mul hkR.le]
  norm_num only [Nat.cast_ofNat]
  rw [he]
  ring

/-- The constant depends only on `δ`; all periods, Fourier data,
cutoffs, and actual finite character families are quantified afterward.
This stronger form requires only `k ≤ 2K`. -/
theorem principalGaussFamilyWeight_uniform_upper_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℕ) [NeZero c] (hd : d ∣ c)
      (ξ : DirichletCharacter ℂ d) (K : ℝ), 0 < K →
      ∀ S : Finset (PrincipalGaussFamilyDatum c),
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1) →
      (∀ x ∈ S, ((x.1 : ℕ) : ℝ) ≤ 2 * K) →
      (∑ x ∈ S, principalGaussFamilyWeight x) ≤ C * (c : ℝ) ^ δ * K ^ (3 * δ) := by
  obtain ⟨D, hD, hdiv⟩ := card_divisors_pow_subpolynomial 4 hδ
  obtain ⟨B, hB, hseries⟩ := poleWeight_uniform_sum hδ
  refine ⟨D * B * (2 : ℝ) ^ (3 * δ),
    mul_pos (mul_pos hD hB) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro c d _ hd ξ K hK S hprincipal hupper
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcPow : 0 ≤ (c : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg c) δ
  have hpnat :
      (∑ k ∈ S.image Sigma.fst,
        poleDenominatorWeight (k : ℕ) * ((k : ℕ) : ℝ) ^ (-δ)) ≤ B := by
    rw [poleWeight_pnat_sum_eq_nat_image]
    exact hseries ((S.image Sigma.fst).image PNat.val)
  have hterm (k : ℕ+) (hk : k ∈ S.image Sigma.fst) :
      ((c * (k : ℕ) ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight (k : ℕ) ≤
        D * (c : ℝ) ^ δ * (2 * K) ^ (3 * δ) *
          (poleDenominatorWeight (k : ℕ) * ((k : ℕ) : ℝ) ^ (-δ)) := by
    have hkR : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.pos
    have hkUpper : ((k : ℕ) : ℝ) ≤ 2 * K := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact hupper x hx
    have hmon := Real.rpow_le_rpow hkR.le hkUpper
      (by positivity : (0 : ℝ) ≤ 3 * δ)
    have hweight : 0 ≤ poleDenominatorWeight (k : ℕ) * ((k : ℕ) : ℝ) ^ (-δ) :=
      mul_nonneg (poleDenominatorWeight_pos _).le (Real.rpow_nonneg hkR.le _)
    calc
      _ ≤ (D * ((c * (k : ℕ) ^ 2 : ℕ) : ℝ) ^ δ) * poleDenominatorWeight (k : ℕ) :=
        mul_le_mul_of_nonneg_right
          (hdiv (c * (k : ℕ) ^ 2) (Nat.mul_pos hc (pow_pos k.pos _)))
          (poleDenominatorWeight_pos _).le
      _ = D * (c : ℝ) ^ δ * ((k : ℕ) : ℝ) ^ (3 * δ) *
          (poleDenominatorWeight (k : ℕ) * ((k : ℕ) : ℝ) ^ (-δ)) := by
        rw [mul_assoc, poleWeight_rpow_index_identity hc k.pos δ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmon (mul_nonneg hD.le hcPow)) hweight
  have hfactor : 0 ≤ D * (c : ℝ) ^ δ * (2 * K) ^ (3 * δ) :=
    mul_nonneg (mul_nonneg hD.le hcPow) (Real.rpow_nonneg (by positivity) _)
  calc
    _ ≤ ∑ k ∈ S.image Sigma.fst,
        ((c * (k : ℕ) ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight (k : ℕ) :=
      principalGaussFamilyWeight_sum_le hd ξ S hprincipal
    _ ≤ ∑ k ∈ S.image Sigma.fst,
        D * (c : ℝ) ^ δ * (2 * K) ^ (3 * δ) *
          (poleDenominatorWeight (k : ℕ) * ((k : ℕ) : ℝ) ^ (-δ)) :=
      Finset.sum_le_sum hterm
    _ = (D * (c : ℝ) ^ δ * (2 * K) ^ (3 * δ)) *
        ∑ k ∈ S.image Sigma.fst,
          poleDenominatorWeight (k : ℕ) * ((k : ℕ) : ℝ) ^ (-δ) := by
      rw [Finset.mul_sum]
    _ ≤ (D * (c : ℝ) ^ δ * (2 * K) ^ (3 * δ)) * B :=
      mul_le_mul_of_nonneg_left hpnat hfactor
    _ = (D * B * (2 : ℝ) ^ (3 * δ)) * (c : ℝ) ^ δ * K ^ (3 * δ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hK.le]
      ring

theorem principalGaussFamilyWeight_uniform_dyadic_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℕ) [NeZero c] (hd : d ∣ c)
      (ξ : DirichletCharacter ℂ d) (K : ℝ), 0 < K →
      ∀ S : Finset (PrincipalGaussFamilyDatum c),
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1) →
      (∀ x ∈ S, K < ((x.1 : ℕ) : ℝ) ∧ ((x.1 : ℕ) : ℝ) ≤ 2 * K) →
      (∑ x ∈ S, principalGaussFamilyWeight x) ≤ C * (c : ℝ) ^ δ * K ^ (3 * δ) := by
  obtain ⟨C, hC, hbound⟩ := principalGaussFamilyWeight_uniform_upper_sum hδ
  refine ⟨C, hC, ?_⟩
  intro c d _ hd ξ K hK S hprincipal hinterval
  exact hbound c d hd ξ K hK S hprincipal (fun x hx => (hinterval x hx).2)

#print axioms poleWeight_pnat_sum_eq_nat_image
#print axioms poleWeight_rpow_index_identity
#print axioms principalGaussFamilyWeight_uniform_upper_sum
#print axioms principalGaussFamilyWeight_uniform_dyadic_sum

end EllipticFirstMoment
