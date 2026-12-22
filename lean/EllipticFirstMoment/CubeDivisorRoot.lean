import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Data.Int.GCD
import Lean.Elab.Tactic.Omega

/-! # The actual divisor root in the cubic Fourier frequency

The natural number `g₀` is defined by the manuscript's prime product.
It is identified with mathlib's ceiling root for the divisibility order,
not with an approximation to a real cube root. The final equivalence
also covers negative integer Fourier frequencies.
-/

namespace EllipticFirstMoment

open scoped BigOperators

def cubeDivisorRoot (g : ℕ) : ℕ :=
  ∏ p ∈ g.primeFactors, p ^ ((g.factorization p + 2) / 3)

theorem cubeDivisorRoot_pos (g : ℕ) : 0 < cubeDivisorRoot g := by
  unfold cubeDivisorRoot
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem cubeDivisorRoot_eq_ceilRoot {g : ℕ} (hg : 0 < g) :
    cubeDivisorRoot g = Nat.ceilRoot 3 g := by
  have hn : ¬ ((3 : ℕ) = 0 ∨ g = 0) := by omega
  rw [Nat.ceilRoot, if_neg hn, Nat.prod_factorization_eq_prod_primeFactors]
  unfold cubeDivisorRoot
  apply Finset.prod_congr rfl
  intro p hp
  congr 1

theorem cubeDivisorRoot_factorization {g : ℕ} (hg : 0 < g) (p : ℕ) :
    (cubeDivisorRoot g).factorization p = (g.factorization p + 2) / 3 := by
  rw [cubeDivisorRoot_eq_ceilRoot hg, Nat.factorization_ceilRoot,
    Finsupp.ceilDiv_apply, Nat.ceilDiv_eq_add_pred_div]
  omega

theorem prime_dvd_cubeDivisorRoot_iff {g p : ℕ} (hg : 0 < g) (hp : p.Prime) :
    p ∣ cubeDivisorRoot g ↔ p ∣ g := by
  rw [hp.dvd_iff_one_le_factorization (cubeDivisorRoot_pos g).ne',
    hp.dvd_iff_one_le_factorization hg.ne', cubeDivisorRoot_factorization hg]
  omega

/-- The exact natural-number divisibility condition in `g = gcd(h³,ck²)`. -/
theorem dvd_cube_iff_cubeDivisorRoot_dvd {g : ℕ} (hg : 0 < g) (h : ℕ) :
    g ∣ h ^ 3 ↔ cubeDivisorRoot g ∣ h := by
  rw [cubeDivisorRoot_eq_ceilRoot hg]
  exact Nat.dvd_pow_iff_ceilRoot_dvd (by decide : (3 : ℕ) ≠ 0)

/-- The same condition for the signed integer Fourier frequency. -/
theorem int_dvd_cube_iff_cubeDivisorRoot_dvd {g : ℕ} (hg : 0 < g) (h : ℤ) :
    (g : ℤ) ∣ h ^ 3 ↔ (cubeDivisorRoot g : ℤ) ∣ h := by
  simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_pow] using
    (dvd_cube_iff_cubeDivisorRoot_dvd hg h.natAbs)

#print axioms cubeDivisorRoot_factorization
#print axioms prime_dvd_cubeDivisorRoot_iff
#print axioms dvd_cube_iff_cubeDivisorRoot_dvd
#print axioms int_dvd_cube_iff_cubeDivisorRoot_dvd

end EllipticFirstMoment
