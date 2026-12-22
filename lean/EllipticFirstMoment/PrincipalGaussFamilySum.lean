import EllipticFirstMoment.PrincipalGaussWeightSum
import Mathlib.Data.PNat.Basic

/-! # Summing genuine principal Gauss data over positive indices

The dependent index records `k > 0` and the actual divisor and character
data at `c k²`. Each finite fiber is constructed by filtering the finite
type at its own modulus. Their sigma union is proved equal to the given
family before the fixed-index Gauss weight theorem is applied.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

abbrev PrincipalGaussFamilyDatum (c : ℕ) :=
  Σ k : ℕ+, PrincipalGaussDatum (c * (k : ℕ) ^ 2)

noncomputable def principalGaussFamilyWeight {c : ℕ} [NeZero c]
    (x : PrincipalGaussFamilyDatum c) : ℝ :=
  divisorGaussWeight x.2

theorem principalGaussFamilyWeight_nonneg {c : ℕ} [NeZero c]
    (x : PrincipalGaussFamilyDatum c) : 0 ≤ principalGaussFamilyWeight x :=
  divisorGaussWeight_nonneg x.2

noncomputable def principalGaussFamilyFiber {c : ℕ}
    (S : Finset (PrincipalGaussFamilyDatum c)) (k : ℕ+) :
    Finset (PrincipalGaussDatum (c * (k : ℕ) ^ 2)) :=
  Finset.univ.filter (fun y => (⟨k, y⟩ : PrincipalGaussFamilyDatum c) ∈ S)

theorem mem_principalGaussFamilyFiber {c : ℕ}
    (S : Finset (PrincipalGaussFamilyDatum c)) (k : ℕ+)
    (y : PrincipalGaussDatum (c * (k : ℕ) ^ 2)) :
    y ∈ principalGaussFamilyFiber S k ↔ (⟨k, y⟩ : PrincipalGaussFamilyDatum c) ∈ S := by
  simp only [principalGaussFamilyFiber, Finset.mem_filter, Finset.mem_univ, true_and]

theorem principalGaussFamily_sigma_fiber_eq {c : ℕ}
    (S : Finset (PrincipalGaussFamilyDatum c)) :
    (S.image Sigma.fst).sigma (principalGaussFamilyFiber S) = S := by
  ext x
  rcases x with ⟨k, y⟩
  constructor
  · intro hx
    exact (mem_principalGaussFamilyFiber S k y).mp (Finset.mem_sigma.mp hx).2
  · intro hx
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_image.mpr ⟨⟨k, y⟩, hx, rfl⟩,
        (mem_principalGaussFamilyFiber S k y).mpr hx⟩

/-- Exact reordering of the actual Gauss weights, with the dependent
modulus preserved in every inner sum. -/
theorem principalGaussFamilyWeight_sum_eq {c : ℕ} [NeZero c]
    (S : Finset (PrincipalGaussFamilyDatum c)) :
    (∑ x ∈ S, principalGaussFamilyWeight x) =
      ∑ k ∈ S.image Sigma.fst, ∑ y ∈ principalGaussFamilyFiber S k,
        divisorGaussWeight y := by
  calc
    _ = ∑ x ∈ (S.image Sigma.fst).sigma (principalGaussFamilyFiber S),
        principalGaussFamilyWeight x := by
      rw [principalGaussFamily_sigma_fiber_eq S]
    _ = _ := by
      simpa only [principalGaussFamilyWeight] using
        (Finset.sum_sigma (S.image Sigma.fst) (principalGaussFamilyFiber S)
          (fun x : PrincipalGaussFamilyDatum c => principalGaussFamilyWeight x))

/-- Summing the proved fixed-index bound over a genuine finite family.
The principal condition is the actual character equation at the lcm of
the divisor quotient and the Fourier modulus. -/
theorem principalGaussFamilyWeight_sum_le {c d : ℕ} [NeZero c]
    (hd : d ∣ c) (ξ : DirichletCharacter ℂ d)
    (S : Finset (PrincipalGaussFamilyDatum c))
    (hprincipal : ∀ x ∈ S,
      (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1) :
    (∑ x ∈ S, principalGaussFamilyWeight x) ≤
      ∑ k ∈ S.image Sigma.fst,
        ((c * (k : ℕ) ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight (k : ℕ) := by
  rw [principalGaussFamilyWeight_sum_eq]
  apply Finset.sum_le_sum
  intro k _
  apply principalGaussWeight_sum_le hd ξ (principalGaussFamilyFiber S k)
  intro y hy
  exact hprincipal ⟨k, y⟩ ((mem_principalGaussFamilyFiber S k y).mp hy)

theorem principalGaussFamilyWeight_sum_le_of_membership {c d : ℕ} [NeZero c]
    (hd : d ∣ c) (ξ : DirichletCharacter ℂ d)
    (S : Finset (PrincipalGaussFamilyDatum c))
    (hprincipal : ∀ x ∈ S,
      x.2.2 ∈ principalMellinCharacters (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d ξ) :
    (∑ x ∈ S, principalGaussFamilyWeight x) ≤
      ∑ k ∈ S.image Sigma.fst,
        ((c * (k : ℕ) ^ 2).divisors.card : ℝ) ^ 4 * poleDenominatorWeight (k : ℕ) := by
  apply principalGaussFamilyWeight_sum_le hd ξ S
  intro x hx
  exact (mem_principalMellinCharacters ξ x.2.2).mp (hprincipal x hx)

#print axioms principalGaussFamilyWeight_nonneg
#print axioms principalGaussFamily_sigma_fiber_eq
#print axioms principalGaussFamilyWeight_sum_eq
#print axioms principalGaussFamilyWeight_sum_le
#print axioms principalGaussFamilyWeight_sum_le_of_membership

end EllipticFirstMoment
