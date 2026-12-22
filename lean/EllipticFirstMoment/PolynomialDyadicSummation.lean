import EllipticFirstMoment.PolynomialLatticeReindex
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

/-!
# Summing all squarefree-tail lengths for the actual polynomial blocks

The sharp partition assigns r > 1 to j = log₂(r-1), so that
2^j < r ≤ 2^(j+1), including the right endpoints. Only scales actually
met by the original finite support are used. The exact block identities
are moved through the lattice tsum using proved absolute summability.

Finite geometric sums of the three positive powers P^(1/2), P and
P^(3/2) sum the proved periodic estimate without a logarithmic loss.
Both original polynomial cutoffs and all coefficient/conjugate phases
remain in the actual blocks. Constants and finite seminorm families are
chosen before the head, allocation, length, cutoff and coefficient data.
The estimates retain the three previously identified classical inputs:
Hasse, two-dimensional Poisson summation and Dirichlet mean square.

This module sums the r-scales at a fixed head. The subsequent sum over
all heads is not asserted here. Development source awaiting compilation.
-/

namespace EllipticFirstMoment

open Complex
open scoped BigOperators Classical SchwartzMap ComplexConjugate

namespace PolynomialDyadic

def index (r : ℕ) : ℕ := Nat.log 2 (r - 1)

def scales (R : Finset ℕ) : Finset ℕ := R.image index

def support (R : Finset ℕ) (j : ℕ) : Finset ℕ := R.filter (fun r => index r = j)

theorem index_bounds {r : ℕ} (hr : 1 < r) :
    (2 : ℝ) ^ index r < r ∧ (r : ℝ) ≤ 2 * (2 : ℝ) ^ index r := by
  have hn : r - 1 ≠ 0 := by omega
  have hlo := Nat.pow_log_le_self 2 hn
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) (r - 1)
  have hleft : (2 : ℕ) ^ index r < r := by dsimp [index]; omega
  have hright : r ≤ 2 * (2 : ℕ) ^ index r := by
    dsimp [index]
    rw [Nat.pow_succ] at hhi
    omega
  exact ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩

theorem support_bounds (R : Finset ℕ) (hR : ∀ r ∈ R, 1 < r)
    (j : ℕ) {r : ℕ} (hr : r ∈ support R j) :
    (2 : ℝ) ^ j < r ∧ (r : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
  obtain ⟨hrR, he⟩ := Finset.mem_filter.mp hr
  simpa only [he] using index_bounds (hR r hrR)

theorem scale_le_of_mem (R : Finset ℕ) (hR : ∀ r ∈ R, 1 < r)
    {L : ℝ} (hRL : ∀ r ∈ R, (r : ℝ) ≤ L) {j : ℕ} (hj : j ∈ scales R) :
    (2 : ℝ) ^ j ≤ L := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
  exact (index_bounds (hR r hr)).1.le.trans (hRL r hr)

theorem sum_eq_sum_scales {E : Type*} [AddCommMonoid E]
    (R : Finset ℕ) (F : ℕ → E) :
    (∑ r ∈ R, F r) = ∑ j ∈ scales R, ∑ r ∈ support R j, F r := by
  exact (Finset.sum_fiberwise_of_maps_to
    (fun r hr => Finset.mem_image.mpr ⟨r, hr, rfl⟩) F).symm

/-- Uniform finite geometric summation over any subset of the scales.
The upper length may be below one; then the permitted scale set is empty. -/
theorem power_sum_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Finset ℕ, ∀ L : ℝ, 0 < L →
      (∀ j ∈ J, (2 : ℝ) ^ j ≤ L) →
      (∑ j ∈ J, ((2 : ℝ) ^ j) ^ δ) ≤ C * L ^ δ := by
  let q : ℝ := (2 : ℝ) ^ δ
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hδ
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hden : 0 < q - 1 := sub_pos.mpr hq
  refine ⟨q / (q - 1), div_pos hq0 hden, ?_⟩
  intro J L hL hJ
  rcases J.eq_empty_or_nonempty with hJ0 | hJne
  · subst J
    simp only [Finset.sum_empty]
    positivity
  · let m : ℕ := J.max' hJne
    have hm : m ∈ J := Finset.max'_mem J hJne
    have hsub : J ⊆ Finset.range (m + 1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J j hj))
    have hgeom : (∑ j ∈ Finset.range (m + 1), q ^ j) ≤
        (q / (q - 1)) * q ^ m := by
      calc
        _ = (q ^ (m + 1) - 1) / (q - 1) := geom_sum_eq hq.ne' _
        _ ≤ q ^ (m + 1) / (q - 1) :=
          div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hden.le
        _ = _ := by rw [pow_succ]; ring
    calc
      _ = ∑ j ∈ J, q ^ j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) δ j).symm
      _ ≤ ∑ j ∈ Finset.range (m + 1), q ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hq0.le j)
      _ ≤ (q / (q - 1)) * q ^ m := hgeom
      _ = (q / (q - 1)) * ((2 : ℝ) ^ m) ^ δ := by
        rw [Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) δ m]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hJ m hm) hδ.le) (div_pos hq0 hden).le

theorem three_monomial_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Finset ℕ, ∀ L : ℝ, 0 < L →
      (∀ j ∈ J, (2 : ℝ) ^ j ≤ L) → ∀ a b d : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ d →
      (∑ j ∈ J, (a * (2 : ℝ) ^ j + b * Real.sqrt ((2 : ℝ) ^ j) +
        d * ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ))) ≤
          C * (a * L + b * Real.sqrt L + d * L ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := power_sum_bound (δ := 1) (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := power_sum_bound (δ := 1 / 2) (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := power_sum_bound (δ := 3 / 2) (by norm_num)
  let C : ℝ := C₁ + C₂ + C₃
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro J L hL hJ a b d ha hb hd
  have hC₁C : C₁ ≤ C := by dsimp [C]; linarith
  have hC₂C : C₂ ≤ C := by dsimp [C]; linarith
  have hC₃C : C₃ ≤ C := by dsimp [C]; linarith
  have hs₁ : (∑ j ∈ J, (2 : ℝ) ^ j) ≤ C * L := by
    have h := h₁ J L hL hJ
    simp only [Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC₁C hL.le)
  have hs₂ : (∑ j ∈ J, Real.sqrt ((2 : ℝ) ^ j)) ≤ C * Real.sqrt L := by
    have h := h₂ J L hL hJ
    simp only [← Real.sqrt_eq_rpow] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC₂C (Real.sqrt_nonneg L))
  have hs₃ : (∑ j ∈ J, ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ)) ≤ C * L ^ (3 / 2 : ℝ) :=
    (h₃ J L hL hJ).trans (mul_le_mul_of_nonneg_right hC₃C (Real.rpow_nonneg hL.le _))
  calc
    _ = a * (∑ j ∈ J, (2 : ℝ) ^ j) +
        b * (∑ j ∈ J, Real.sqrt ((2 : ℝ) ^ j)) +
        d * (∑ j ∈ J, ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * (C * L) + b * (C * Real.sqrt L) + d * (C * L ^ (3 / 2 : ℝ)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs₁ ha)
        (mul_le_mul_of_nonneg_left hs₂ hb)) (mul_le_mul_of_nonneg_left hs₃ hd)
    _ = _ := by ring

/-- The exact six-term expression of the proved periodic estimate. -/
noncomputable def sixTerms (c A B P : ℝ) : ℝ :=
  c ^ (3 / 2 : ℝ) * (P / (Real.sqrt A * B) + P / A ^ 2) +
    Real.sqrt c * Real.sqrt P / A + c * Real.sqrt P / B +
    c ^ 3 * P ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))

theorem sixTerms_nonneg {c A B P : ℝ}
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) :
    0 ≤ sixTerms c A B P := by unfold sixTerms; positivity

theorem weighted_sixTerms_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ c A B L : ℝ,
      0 < c → 0 < A → 0 < B → 0 < L → ∀ J : Finset ℕ,
      (∀ j ∈ J, (2 : ℝ) ^ j ≤ L) →
      (∑ j ∈ J, (c * (2 : ℝ) ^ j * A * B) ^ ε * sixTerms c A B ((2 : ℝ) ^ j)) ≤
        C * (c * L * A * B) ^ ε * sixTerms c A B L := by
  obtain ⟨C, hC, hsum⟩ := three_monomial_sum_bound
  refine ⟨C, hC, ?_⟩
  intro ε hε c A B L hc hA hB hL J hJ
  let a : ℝ := c ^ (3 / 2 : ℝ) * (1 / (Real.sqrt A * B) + 1 / A ^ 2)
  let b : ℝ := Real.sqrt c / A + c / B
  let d : ℝ := c ^ 3 * (1 / (Real.sqrt A * B ^ 2) + 1 / (A ^ 2 * B))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he (P : ℝ) : sixTerms c A B P =
      a * P + b * Real.sqrt P + d * P ^ (3 / 2 : ℝ) := by
    dsimp [sixTerms, a, b, d]
    ring
  have hpower (j : ℕ) (hj : j ∈ J) :
      (c * (2 : ℝ) ^ j * A * B) ^ ε ≤ (c * L * A * B) ^ ε := by
    apply Real.rpow_le_rpow (by positivity) _ hε
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hJ j hj) hc.le) hA.le) hB.le
  calc
    _ ≤ ∑ j ∈ J, (c * L * A * B) ^ ε * sixTerms c A B ((2 : ℝ) ^ j) :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hpower j hj)
        (sixTerms_nonneg hc.le hA.le hB.le (by positivity)))
    _ = (c * L * A * B) ^ ε *
        ∑ j ∈ J, (a * (2 : ℝ) ^ j + b * Real.sqrt ((2 : ℝ) ^ j) +
          d * ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ)) := by
      rw [← Finset.mul_sum]
      simp_rw [he]
    _ ≤ (c * L * A * B) ^ ε *
        (C * (a * L + b * Real.sqrt L + d * L ^ (3 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (hsum J L hL hJ a b d ha hb hd) (by positivity)
    _ = _ := by rw [he]; ring

end PolynomialDyadic

theorem formalHeadPolynomialAverage_eq_dyadic
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ)
    (h : ℕ) (R : Finset ℕ) :
    formalHeadPolynomialAverage w A B N α h R =
      ∑ j ∈ PolynomialDyadic.scales R,
        formalHeadPolynomialAverage w A B N α h (PolynomialDyadic.support R j) := by
  have he (n : ℤ × ℤ) : formalHeadPolynomialBlock n.1 n.2 N α h R =
      ∑ j ∈ PolynomialDyadic.scales R,
        formalHeadPolynomialBlock n.1 n.2 N α h (PolynomialDyadic.support R j) :=
    PolynomialDyadic.sum_eq_sum_scales R _
  have hw (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalHeadPolynomialBlock n.1 n.2 N α h R =
        ∑ j ∈ PolynomialDyadic.scales R,
          w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
            formalHeadPolynomialBlock n.1 n.2 N α h (PolynomialDyadic.support R j) := by
    rw [he, Finset.mul_sum]
  unfold formalHeadPolynomialAverage
  simp_rw [hw]
  rw [Summable.tsum_finsetSum (fun j _ => formalHeadPolynomialBlock_lattice_summable
    hH w A B hA hB N α h (PolynomialDyadic.support R j)), Finset.sum_div] <;> rfl

theorem formalAllocationPolynomialAverage_eq_dyadic
    (hH : PrimeCubicHasseInput) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) (α : ℕ → ℂ)
    (h : ℕ) (z : ℕ × ℕ) (R : Finset ℕ) :
    formalAllocationPolynomialAverage w A B N α h z R =
      ∑ j ∈ PolynomialDyadic.scales R,
        formalAllocationPolynomialAverage w A B N α h z (PolynomialDyadic.support R j) := by
  have he (n : ℤ × ℤ) : formalAllocationPolynomialBlock n.1 n.2 N α h z R =
      ∑ j ∈ PolynomialDyadic.scales R,
        formalAllocationPolynomialBlock n.1 n.2 N α h z (PolynomialDyadic.support R j) :=
    PolynomialDyadic.sum_eq_sum_scales R _
  have hw (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) * formalAllocationPolynomialBlock n.1 n.2 N α h z R =
        ∑ j ∈ PolynomialDyadic.scales R,
          w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
            formalAllocationPolynomialBlock n.1 n.2 N α h z (PolynomialDyadic.support R j) := by
    rw [he, Finset.mul_sum]
  unfold formalAllocationPolynomialAverage
  simp_rw [hw]
  rw [Summable.tsum_finsetSum (fun j _ => formalAllocationPolynomialBlock_lattice_summable
    hH w A B hA hB N α h z (PolynomialDyadic.support R j)), Finset.sum_div] <;> rfl

theorem formalHeadPolynomialAverage_all_lengths_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B L : ℝ, 1 ≤ A → 1 ≤ B → 0 < L →
      ∀ h : ℕ, 0 < h → ∀ N : ℕ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r) →
        (∀ r ∈ R, (r : ℝ) ≤ L) →
      let c := formalCoefficientPeriodNat h
      ‖formalHeadPolynomialAverage w A B N α h R‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * L * A * B) ^ ε * PolynomialDyadic.sixTerms c A B L := by
  obtain ⟨S, C₀, hC₀, hblock⟩ := formalHeadPolynomialAverage_bound poisson hMS hH hε
  obtain ⟨D, hD, hsum⟩ := PolynomialDyadic.weighted_sixTerms_sum_bound
  refine ⟨S, C₀ * D, mul_pos hC₀ hD, ?_⟩
  intro w A B L hA hB hL h hh N α hα R hR hRL
  dsimp only
  let c : ℕ := formalCoefficientPeriodNat h
  let K : ℝ := C₀ * ((h.divisors.card : ℝ) / Real.sqrt h) *
    (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (formalCoefficientPeriodNat_pos h)
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hsem : 0 ≤ (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := apply_nonneg _ _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJ (j : ℕ) (hj : j ∈ PolynomialDyadic.scales R) : (2 : ℝ) ^ j ≤ L :=
    PolynomialDyadic.scale_le_of_mem R (fun r hr => (hR r hr).1) hRL hj
  have hpoint (j : ℕ) :
      ‖formalHeadPolynomialAverage w A B N α h (PolynomialDyadic.support R j)‖ ≤
        K * ((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j) :=
    hblock w A B ((2 : ℝ) ^ j) hA hB (by positivity) h hh N α hα
      (PolynomialDyadic.support R j)
      (fun r hr => hR r (Finset.mem_filter.mp hr).1)
      (fun r hr => PolynomialDyadic.support_bounds R (fun r hr => (hR r hr).1) j hr)
  rw [formalHeadPolynomialAverage_eq_dyadic hH w A B hApos hBpos N α h R]
  calc
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        ‖formalHeadPolynomialAverage w A B N α h (PolynomialDyadic.support R j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        K * ((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j) :=
      Finset.sum_le_sum (fun j _ => hpoint j)
    _ = K * ∑ j ∈ PolynomialDyadic.scales R,
        (((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ K * (D * ((c : ℝ) * L * A * B) ^ ε * PolynomialDyadic.sixTerms c A B L) :=
      mul_le_mul_of_nonneg_left
        (hsum ε hε.le c A B L hc hApos hBpos hL (PolynomialDyadic.scales R) hJ) hK
    _ = _ := by dsimp [K, c]; ring

theorem formalAllocationPolynomialAverage_all_lengths_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B L : ℝ, 1 ≤ A → 1 ≤ B → 0 < L →
      ∀ h : ℕ, ∀ z : ℕ × ℕ, z ∈ h.divisorsAntidiagonal →
      ∀ N : ℕ, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, 1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r) →
        (∀ r ∈ R, (r : ℝ) ≤ L) →
      let c := formalCoefficientPeriodNat h
      ‖formalAllocationPolynomialAverage w A B N α h z R‖ ≤
        C * ((h.divisors.card : ℝ) ^ 2 / Real.sqrt h) *
          (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * L * A * B) ^ ε * PolynomialDyadic.sixTerms c A B L := by
  obtain ⟨S, C₀, hC₀, hblock⟩ := formalAllocationPolynomialAverage_bound poisson hMS hH hε
  obtain ⟨D, hD, hsum⟩ := PolynomialDyadic.weighted_sixTerms_sum_bound
  refine ⟨S, C₀ * D, mul_pos hC₀ hD, ?_⟩
  intro w A B L hA hB hL h z hz N α hα R hR hRL
  dsimp only
  let c : ℕ := formalCoefficientPeriodNat h
  let K : ℝ := C₀ * ((h.divisors.card : ℝ) ^ 2 / Real.sqrt h) *
    (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (formalCoefficientPeriodNat_pos h)
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hsem : 0 ≤ (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := apply_nonneg _ _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJ (j : ℕ) (hj : j ∈ PolynomialDyadic.scales R) : (2 : ℝ) ^ j ≤ L :=
    PolynomialDyadic.scale_le_of_mem R (fun r hr => (hR r hr).1) hRL hj
  have hpoint (j : ℕ) :
      ‖formalAllocationPolynomialAverage w A B N α h z (PolynomialDyadic.support R j)‖ ≤
        K * ((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j) :=
    hblock w A B ((2 : ℝ) ^ j) hA hB (by positivity) h z hz N α hα
      (PolynomialDyadic.support R j)
      (fun r hr => hR r (Finset.mem_filter.mp hr).1)
      (fun r hr => PolynomialDyadic.support_bounds R (fun r hr => (hR r hr).1) j hr)
  rw [formalAllocationPolynomialAverage_eq_dyadic hH w A B hApos hBpos N α h z R]
  calc
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        ‖formalAllocationPolynomialAverage w A B N α h z (PolynomialDyadic.support R j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ PolynomialDyadic.scales R,
        K * ((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j) :=
      Finset.sum_le_sum (fun j _ => hpoint j)
    _ = K * ∑ j ∈ PolynomialDyadic.scales R,
        (((c : ℝ) * (2 : ℝ) ^ j * A * B) ^ ε *
          PolynomialDyadic.sixTerms c A B ((2 : ℝ) ^ j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ K * (D * ((c : ℝ) * L * A * B) ^ ε * PolynomialDyadic.sixTerms c A B L) :=
      mul_le_mul_of_nonneg_left
        (hsum ε hε.le c A B L hc hApos hBpos hL (PolynomialDyadic.scales R) hJ) hK
    _ = _ := by dsimp [K, c]; ring

/-- The complete nontrivial squarefree-tail support at the original
product cutoff. For the square, the two separate cutoffs remain inside
formalAllocationPolynomialBlock as well. -/
noncomputable def polynomialNontrivialTails (N h : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun r => Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r ∧ h * r ≤ N)

theorem polynomialNontrivialTails_conditions (N h : ℕ) {r : ℕ}
    (hr : r ∈ polynomialNontrivialTails N h) :
    1 < r ∧ Squarefree r ∧ r.Coprime 6 ∧ h.Coprime r := by
  obtain ⟨hrI, hsf, h6, hc, hcut⟩ := Finset.mem_filter.mp hr
  exact ⟨by have := (Finset.mem_Icc.mp hrI).1; omega, hsf, h6, hc⟩

theorem polynomialNontrivialTails_length (N : ℕ) {h : ℕ} (hh : 0 < h)
    {r : ℕ} (hr : r ∈ polynomialNontrivialTails N h) :
    (r : ℝ) ≤ (N : ℝ) / (h : ℝ) := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hh)).mpr
  have hcut := (Finset.mem_filter.mp hr).2.2.2.2
  have hcR : (h : ℝ) * (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcut
  simpa only [mul_comm] using hcR

theorem formalHeadPolynomialAverage_full_tail_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ h N : ℕ, 0 < h → 0 < N → ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      let c := formalCoefficientPeriodNat h
      let L : ℝ := (N : ℝ) / (h : ℝ)
      ‖formalHeadPolynomialAverage w A B N α h (polynomialNontrivialTails N h)‖ ≤
        C * ((h.divisors.card : ℝ) / Real.sqrt h) *
          (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * L * A * B) ^ ε * PolynomialDyadic.sixTerms c A B L := by
  obtain ⟨S, C, hC, hbound⟩ := formalHeadPolynomialAverage_all_lengths_bound poisson hMS hH hε
  refine ⟨S, C, hC, ?_⟩
  intro w A B hA hB h N hh hN α hα
  exact hbound w A B ((N : ℝ) / (h : ℝ)) hA hB (by positivity) h hh N α hα
    (polynomialNontrivialTails N h) (fun r hr => polynomialNontrivialTails_conditions N h hr)
    (fun r hr => polynomialNontrivialTails_length N hh hr)

theorem formalAllocationPolynomialAverage_full_tail_bound
    (poisson : StandardPoissonTwo) (hMS : DirichletMeanSquareInput)
    (hH : PrimeCubicHasseInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ h : ℕ, ∀ z : ℕ × ℕ, z ∈ h.divisorsAntidiagonal →
      ∀ N : ℕ, 0 < N → ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      let c := formalCoefficientPeriodNat h
      let L : ℝ := ((N ^ 2 : ℕ) : ℝ) / (h : ℝ)
      ‖formalAllocationPolynomialAverage w A B N α h z (polynomialNontrivialTails (N ^ 2) h)‖ ≤
        C * ((h.divisors.card : ℝ) ^ 2 / Real.sqrt h) *
          (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w *
          ((c : ℝ) * L * A * B) ^ ε * PolynomialDyadic.sixTerms c A B L := by
  obtain ⟨S, C, hC, hbound⟩ := formalAllocationPolynomialAverage_all_lengths_bound poisson hMS hH hε
  refine ⟨S, C, hC, ?_⟩
  intro w A B hA hB h z hz N hN α hα
  have hh : 0 < h := Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hz).2
  exact hbound w A B (((N ^ 2 : ℕ) : ℝ) / (h : ℝ)) hA hB (by positivity) h z hz N α hα
    (polynomialNontrivialTails (N ^ 2) h)
    (fun r hr => polynomialNontrivialTails_conditions (N ^ 2) h hr)
    (fun r hr => polynomialNontrivialTails_length (N ^ 2) hh hr)

#print axioms PolynomialDyadic.index
#print axioms PolynomialDyadic.scales
#print axioms PolynomialDyadic.support
#print axioms PolynomialDyadic.index_bounds
#print axioms PolynomialDyadic.support_bounds
#print axioms PolynomialDyadic.scale_le_of_mem
#print axioms PolynomialDyadic.sum_eq_sum_scales
#print axioms PolynomialDyadic.power_sum_bound
#print axioms PolynomialDyadic.three_monomial_sum_bound
#print axioms PolynomialDyadic.sixTerms
#print axioms PolynomialDyadic.sixTerms_nonneg
#print axioms PolynomialDyadic.weighted_sixTerms_sum_bound
#print axioms formalHeadPolynomialAverage_eq_dyadic
#print axioms formalAllocationPolynomialAverage_eq_dyadic
#print axioms formalHeadPolynomialAverage_all_lengths_bound
#print axioms formalAllocationPolynomialAverage_all_lengths_bound
#print axioms polynomialNontrivialTails
#print axioms polynomialNontrivialTails_conditions
#print axioms polynomialNontrivialTails_length
#print axioms formalHeadPolynomialAverage_full_tail_bound
#print axioms formalAllocationPolynomialAverage_full_tail_bound

end EllipticFirstMoment
