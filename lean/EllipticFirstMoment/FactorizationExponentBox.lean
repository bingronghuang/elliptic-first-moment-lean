import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic

set_option autoImplicit false

/-! # Actual integer indices and their finite exponent boxes

A positive integer is determined by its factorization on any finite set
containing its prime support. Consequently an actual finite set of integers
(or pairs of integers) embeds in the product of its own local exponent
images. Enlarging to that product box bounds every nonnegative factored sum
by the product of the actual local sums. No independent box membership or
injectivity premise is imposed on the arithmetic applications.
Draft pending coordinated build.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def factorizationOn (P : Finset ℕ) (n : ℕ) : ↥P → ℕ :=
  fun p => n.factorization p.val

noncomputable def factorizationPairOn (P : Finset ℕ) (mn : ℕ × ℕ) : ↥P → ℕ × ℕ :=
  fun p => (mn.1.factorization p.val, mn.2.factorization p.val)

theorem factorizationOn_eq_implies_eq {P : Finset ℕ} {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hmP : m.primeFactors ⊆ P) (hnP : n.primeFactors ⊆ P)
    (he : factorizationOn P m = factorizationOn P n) : m = n := by
  apply Nat.eq_of_factorization_eq hm hn
  intro p
  by_cases hp : p ∈ P
  · exact congrFun he ⟨p, hp⟩
  · have hm0 : m.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using
        (show p ∉ m.primeFactors from fun h => hp (hmP h))
    have hn0 : n.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using
        (show p ∉ n.primeFactors from fun h => hp (hnP h))
    rw [hm0, hn0]

theorem factorizationOn_injOn (S P : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0) (hP : ∀ n ∈ S, n.primeFactors ⊆ P) :
    Set.InjOn (factorizationOn P) (S : Set ℕ) := by
  intro m hm n hn he
  exact factorizationOn_eq_implies_eq (hS m hm) (hS n hn) (hP m hm) (hP n hn) he

theorem factorizationOn_injOn_prime_support (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0) :
    Set.InjOn (factorizationOn (S.biUnion Nat.primeFactors)) (S : Set ℕ) := by
  apply factorizationOn_injOn S _ hS
  intro n hn p hp
  exact Finset.mem_biUnion.mpr ⟨n, hn, hp⟩

theorem factorizationPairOn_injOn (S : Finset (ℕ × ℕ)) (P : Finset ℕ)
    (hS : ∀ mn ∈ S, mn.1 ≠ 0 ∧ mn.2 ≠ 0)
    (hP : ∀ mn ∈ S, mn.1.primeFactors ⊆ P ∧ mn.2.primeFactors ⊆ P) :
    Set.InjOn (factorizationPairOn P) (S : Set (ℕ × ℕ)) := by
  intro mn hmn uv huv he
  have hfirst : factorizationOn P mn.1 = factorizationOn P uv.1 := by
    funext p
    exact congrArg Prod.fst (congrFun he p)
  have hsecond : factorizationOn P mn.2 = factorizationOn P uv.2 := by
    funext p
    exact congrArg Prod.snd (congrFun he p)
  exact Prod.ext
    (factorizationOn_eq_implies_eq (hS mn hmn).1 (hS uv huv).1
      (hP mn hmn).1 (hP uv huv).1 hfirst)
    (factorizationOn_eq_implies_eq (hS mn hmn).2 (hS uv huv).2
      (hP mn hmn).2 (hP uv huv).2 hsecond)

/-- The local boxes are the images of the original finite family itself.
The arithmetic corollaries below prove injectivity from prime support. -/
theorem finite_injective_allocation_sum_le {ι α : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, DecidableEq (β i)]
    (S : Finset α) (e : α → (i : ι) → β i) (he : Set.InjOn e (S : Set α))
    (f : (i : ι) → β i → ℝ) (hf : ∀ i b, 0 ≤ f i b) :
    (∑ a ∈ S, ∏ i, f i (e a i)) ≤ ∏ i, ∑ b ∈ S.image (fun a => e a i), f i b := by
  have hsub : S.image e ⊆ Fintype.piFinset (fun i => S.image (fun a => e a i)) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  calc
    _ = ∑ v ∈ S.image e, ∏ i, f i (v i) := by
      symm
      apply Finset.sum_image
      exact he
    _ ≤ ∑ v ∈ Fintype.piFinset (fun i => S.image (fun a => e a i)), ∏ i, f i (v i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun v _ _ => Finset.prod_nonneg (fun i _ => hf i (v i)))
    _ = _ := (Finset.prod_univ_sum _ _).symm

theorem factorization_exponent_box_sum_le (S P : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0) (hP : ∀ n ∈ S, n.primeFactors ⊆ P)
    (f : ↥P → ℕ → ℝ) (hf : ∀ p e, 0 ≤ f p e) :
    (∑ n ∈ S, ∏ p : ↥P, f p (n.factorization p.val)) ≤
      ∏ p : ↥P, ∑ e ∈ S.image (fun n => n.factorization p.val), f p e :=
  finite_injective_allocation_sum_le S (factorizationOn P)
    (factorizationOn_injOn S P hS hP) f hf

theorem factorization_pair_exponent_box_sum_le (S : Finset (ℕ × ℕ)) (P : Finset ℕ)
    (hS : ∀ mn ∈ S, mn.1 ≠ 0 ∧ mn.2 ≠ 0)
    (hP : ∀ mn ∈ S, mn.1.primeFactors ⊆ P ∧ mn.2.primeFactors ⊆ P)
    (f : ↥P → (ℕ × ℕ) → ℝ) (hf : ∀ p e, 0 ≤ f p e) :
    (∑ mn ∈ S, ∏ p : ↥P, f p (mn.1.factorization p.val, mn.2.factorization p.val)) ≤
      ∏ p : ↥P, ∑ e ∈ S.image
        (fun mn => (mn.1.factorization p.val, mn.2.factorization p.val)), f p e :=
  finite_injective_allocation_sum_le S (factorizationPairOn P)
    (factorizationPairOn_injOn S P hS hP) f hf

#print axioms factorizationOn_eq_implies_eq
#print axioms factorizationOn_injOn
#print axioms factorizationOn_injOn_prime_support
#print axioms factorizationPairOn_injOn
#print axioms finite_injective_allocation_sum_le
#print axioms factorization_exponent_box_sum_le
#print axioms factorization_pair_exponent_box_sum_le

end EllipticFirstMoment
