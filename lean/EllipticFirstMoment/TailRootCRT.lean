import EllipticFirstMoment.SquareRootFibers
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace EllipticFirstMoment

/-- The actual number of roots of the cubic discriminant polynomial in the second coefficient. -/
noncomputable def tailResidueRootCount (m : ℕ) (a : ℤ) : ℕ :=
  Nat.card {b : ZMod m // 4 * (a : ZMod m) ^ 3 + 27 * b ^ 2 = 0}

/-- The Chinese remainder theorem is applied to the actual polynomial root sets. -/
theorem tailResidueRootCount_mul {m n : ℕ} (h : m.Coprime n) (a : ℤ) :
    tailResidueRootCount (m * n) a = tailResidueRootCount m a * tailResidueRootCount n a := by
  let e := ZMod.chineseRemainder h
  let es : {b : ZMod (m * n) // 4 * (a : ZMod (m * n)) ^ 3 + 27 * b ^ 2 = 0} ≃
      {xy : ZMod m × ZMod n //
        (4 * (a : ZMod m) ^ 3 + 27 * xy.1 ^ 2 = 0) ∧
        (4 * (a : ZMod n) ^ 3 + 27 * xy.2 ^ 2 = 0)} :=
    Equiv.subtypeEquiv e.toEquiv (by
      intro b
      constructor
      · intro hb
        have hm := congrArg ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom) hb
        have hn := congrArg ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom) hb
        exact ⟨by simpa [map_ofNat] using hm, by simpa [map_ofNat] using hn⟩
      · intro hb
        apply e.injective
        apply Prod.ext
        · simpa [map_ofNat] using hb.1
        · simpa [map_ofNat] using hb.2)
  let ep : {xy : ZMod m × ZMod n //
      (4 * (a : ZMod m) ^ 3 + 27 * xy.1 ^ 2 = 0) ∧
      (4 * (a : ZMod n) ^ 3 + 27 * xy.2 ^ 2 = 0)} ≃
      {b : ZMod m // 4 * (a : ZMod m) ^ 3 + 27 * b ^ 2 = 0} ×
      {b : ZMod n // 4 * (a : ZMod n) ^ 3 + 27 * b ^ 2 = 0} :=
    Equiv.subtypeProdEquivProd
      (p := fun b : ZMod m => 4 * (a : ZMod m) ^ 3 + 27 * b ^ 2 = 0)
      (q := fun b : ZMod n => 4 * (a : ZMod n) ^ 3 + 27 * b ^ 2 = 0)
  exact (Nat.card_congr (es.trans ep)).trans (Nat.card_prod _ _)

theorem tailResidueRootCount_one (a : ℤ) : tailResidueRootCount 1 a = 1 := by
  unfold tailResidueRootCount
  let : Unique {b : ZMod 1 // 4 * (a : ZMod 1) ^ 3 + 27 * b ^ 2 = 0} :=
    { default := ⟨0, Subsingleton.elim _ _⟩
      uniq := fun _ => Subsingleton.elim _ _ }
  exact Nat.card_unique

theorem tailResidueRootCount_primeSquare_le (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (a : ℤ) :
    tailResidueRootCount (p ^ 2) a ≤ 2 * a.natAbs.gcd p := by
  by_cases ha : (p : ℤ) ∣ a
  · have hc := natCard_primeSquare_roots_int_le_prime p hp hp3 a ha
    have hpa : p ∣ a.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ha
    have hg : a.natAbs.gcd p = p := Nat.gcd_eq_right hpa
    unfold tailResidueRootCount
    rw [hg]
    omega
  · have hpa : ¬ p ∣ a.natAbs := by
      intro h
      apply ha
      apply Int.natAbs_dvd_natAbs.mp
      simpa only [Int.natAbs_natCast] using h
    have hg : a.natAbs.gcd p = 1 := (hp.coprime_iff_not_dvd.mpr hpa).symm.gcd_eq_one
    rw [hg, mul_one]
    exact natCard_primeSquare_roots_int_le_two p hp hp3 a ha

/-- Uniform CRT root count for every squarefree modulus coprime to six. -/
theorem tailResidueRootCount_squarefree_le (r : ℕ) (a : ℤ) (hs : Squarefree r)
    (h6 : r.Coprime 6) : tailResidueRootCount (r ^ 2) a ≤ r.divisors.card * a.natAbs.gcd r := by
  revert hs h6
  refine induction_on_primes
    (motive := fun r => Squarefree r → r.Coprime 6 →
      tailResidueRootCount (r ^ 2) a ≤ r.divisors.card * a.natAbs.gcd r) ?_ ?_ ?_ r
  · intro hs _
    exact False.elim (hs.ne_zero rfl)
  · intro _ _
    simp [tailResidueRootCount_one]
  · intro p n hp ih hsf hcop6
    have hsn : Squarefree n := hsf.of_mul_right
    have hpn : p.Coprime n := Nat.coprime_of_squarefree_mul hsf
    have hn6 : n.Coprime 6 := hcop6.of_dvd_left (dvd_mul_left n p)
    have hp6 : p.Coprime 6 := hcop6.of_dvd_left (dvd_mul_right p n)
    have hp3 : 3 < p := by
      have hp2 := hp.two_le
      by_contra h
      have hcases : p = 2 ∨ p = 3 := by omega
      rcases hcases with rfl | rfl <;> norm_num at hp6
    have hgdiv : a.natAbs.gcd p * a.natAbs.gcd n ∣ a.natAbs.gcd (p * n) := by
      apply Nat.dvd_gcd
      · exact (hpn.gcd_both a.natAbs a.natAbs).mul_dvd_of_dvd_of_dvd
          (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hg : a.natAbs.gcd p * a.natAbs.gcd n ≤ a.natAbs.gcd (p * n) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _
        (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hsn.ne_zero))) hgdiv
    have hcardp : p.divisors.card = 2 := by simp [hp.divisors, hp.ne_one.symm]
    rw [hpn.card_divisors_mul, hcardp, mul_pow,
      tailResidueRootCount_mul ((hpn.pow_left 2).pow_right 2)]
    calc
      tailResidueRootCount (p ^ 2) a * tailResidueRootCount (n ^ 2) a ≤
          (2 * a.natAbs.gcd p) * (n.divisors.card * a.natAbs.gcd n) :=
        Nat.mul_le_mul (tailResidueRootCount_primeSquare_le p hp hp3 a) (ih hsn hn6)
      _ = (2 * n.divisors.card) * (a.natAbs.gcd p * a.natAbs.gcd n) := by ring
      _ ≤ (2 * n.divisors.card) * a.natAbs.gcd (p * n) := Nat.mul_le_mul_left _ hg

end EllipticFirstMoment
