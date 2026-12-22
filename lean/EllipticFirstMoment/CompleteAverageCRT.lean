import EllipticFirstMoment.CRTFourier
import Mathlib.Data.ZMod.QuotientRing

set_option autoImplicit false

/-! Exact normalized complete averages for any finite family of pairwise
coprime residue moduli. The projections are the actual reductions of
integer representatives, and the normalizing factor is the full square
of the product modulus. Development draft awaiting compilation. -/

namespace EllipticFirstMoment

open scoped BigOperators

theorem prodEquivPi_eq_val_cast {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (hc : Pairwise (fun i j => (n i).Coprime (n j)))
    [NeZero (∏ i, n i)] (a : ZMod (∏ i, n i)) (i : ι) :
    ZMod.prodEquivPi n hc a i = (a.val : ZMod (n i)) := by
  rw [ZMod.prodEquivPi_apply]
  have ha : a = (a.val : ZMod (∏ i, n i)) := (ZMod.natCast_zmod_val a).symm
  conv_lhs => rw [ha, map_natCast]

theorem complete_residue_product_sum {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (hc : Pairwise (fun i j => (n i).Coprime (n j)))
    [∀ i, NeZero (n i)] [NeZero (∏ i, n i)]
    (f : ∀ i, ZMod (n i) → ZMod (n i) → ℝ) :
    (∑ a : ZMod (∏ i, n i), ∑ b : ZMod (∏ i, n i),
      ∏ i, f i (a.val : ZMod (n i)) (b.val : ZMod (n i))) =
        ∏ i, ∑ a : ZMod (n i), ∑ b : ZMod (n i), f i a b := by
  classical
  let e := ZMod.prodEquivPi n hc
  have hsplit (g : ZMod (∏ i, n i) → ℝ) :
      (∑ a : ZMod (∏ i, n i), g a) =
        ∑ v : ∀ i, ZMod (n i), g (e.symm v) :=
    (Equiv.sum_comp e.symm.toEquiv g).symm
  have hproject (v : ∀ i, ZMod (n i)) (i : ι) :
      ((e.symm v).val : ZMod (n i)) = v i := by
    rw [← prodEquivPi_eq_val_cast n hc]
    exact congrFun (e.apply_symm_apply v) i
  simp_rw [hsplit, hproject]
  symm
  simp_rw [Fintype.prod_sum]

/-- Exact CRT factorization of the two-variable complete average. -/
theorem complete_residue_product_average {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (hc : Pairwise (fun i j => (n i).Coprime (n j)))
    [∀ i, NeZero (n i)] [NeZero (∏ i, n i)]
    (f : ∀ i, ZMod (n i) → ZMod (n i) → ℝ) :
    (∑ a : ZMod (∏ i, n i), ∑ b : ZMod (∏ i, n i),
      ∏ i, f i (a.val : ZMod (n i)) (b.val : ZMod (n i))) /
        ((∏ i, n i : ℕ) : ℝ) ^ 2 =
      ∏ i, ((∑ a : ZMod (n i), ∑ b : ZMod (n i), f i a b) / (n i : ℝ) ^ 2) := by
  rw [complete_residue_product_sum n hc f, Finset.prod_div_distrib,
    Finset.prod_pow]
  norm_cast

/-- Absolute values commute with the finite product after the exact
average identity, without replacing a signed average by a positivity premise. -/
theorem abs_complete_residue_product_average {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (hc : Pairwise (fun i j => (n i).Coprime (n j)))
    [∀ i, NeZero (n i)] [NeZero (∏ i, n i)]
    (f : ∀ i, ZMod (n i) → ZMod (n i) → ℝ) :
    |(∑ a : ZMod (∏ i, n i), ∑ b : ZMod (∏ i, n i),
      ∏ i, f i (a.val : ZMod (n i)) (b.val : ZMod (n i))) /
        ((∏ i, n i : ℕ) : ℝ) ^ 2| =
      ∏ i, |(∑ a : ZMod (n i), ∑ b : ZMod (n i), f i a b) / (n i : ℝ) ^ 2| := by
  rw [complete_residue_product_average n hc f, Finset.abs_prod]

/-- Enlarge only the exponent-allocation set, after factoring each
actual signed complete average. Both local exponent coordinates are
retained, and each local cutoff may be chosen independently. -/
theorem complete_average_allocation_mass_le {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (hc : Pairwise (fun i j => (n i).Coprime (n j)))
    [∀ i, NeZero (n i)] [NeZero (∏ i, n i)]
    (f : ∀ i, (ℕ × ℕ) → ZMod (n i) → ZMod (n i) → ℝ)
    (g : ι → (ℕ × ℕ) → ℝ) (hg : ∀ i e, 0 ≤ g i e)
    (S : ι → Finset (ℕ × ℕ)) (T : Finset (ι → (ℕ × ℕ)))
    (hT : ∀ e ∈ T, ∀ i, e i ∈ S i) :
    (∑ e ∈ T,
      |(∑ a : ZMod (∏ i, n i), ∑ b : ZMod (∏ i, n i),
        ∏ i, f i (e i) (a.val : ZMod (n i)) (b.val : ZMod (n i))) /
          ((∏ i, n i : ℕ) : ℝ) ^ 2| * ∏ i, g i (e i)) ≤
      ∏ i, ∑ e ∈ S i,
        |(∑ a : ZMod (n i), ∑ b : ZMod (n i), f i e a b) / (n i : ℝ) ^ 2| *
          g i e := by
  classical
  simp_rw [abs_complete_residue_product_average n hc, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact Fintype.mem_piFinset.mpr (hT e he)
  · intro e he hnot
    exact Finset.prod_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hg i (e i)))

#print axioms prodEquivPi_eq_val_cast
#print axioms complete_residue_product_sum
#print axioms complete_residue_product_average
#print axioms abs_complete_residue_product_average
#print axioms complete_average_allocation_mass_le

end EllipticFirstMoment
