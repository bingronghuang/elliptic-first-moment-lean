import EllipticFirstMoment.ImprimitiveGauss

/-! # The actual Jacobi character has squarefree conductor -/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators

variable (r : ℕ) [NeZero r]

/-- The Jacobi character factors through the product of distinct prime
divisors. This is proved on the kernel of the genuine unit reduction map. -/
theorem jacobiChar_factorsThrough_radical :
    FactorsThrough (jacobiChar r) (∏ p ∈ r.primeFactors, p) := by
  let d := ∏ p ∈ r.primeFactors, p
  have hd : d ∣ r := Nat.prod_primeFactors_dvd r
  apply (factorsThrough_iff_ker_unitsMap hd).mpr
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  apply Units.ext
  change jacobiChar r (u : ZMod r) = 1
  have huval : ZMod.castHom hd (ZMod d) (u : ZMod r) = 1 := by
    have he := congrArg (fun z : (ZMod d)ˣ => (z : ZMod d)) hu
    simpa only [ZMod.unitsMap_def, Units.coe_map, Units.val_one,
      MonoidHom.coe_ofClass] using he
  have hj : jacobiSym (((u : ZMod r).val : ℕ) : ℤ) r = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨p, hpm, rfl⟩ := List.mem_pmap.mp hz
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hpm
    haveI : Fact p.Prime := ⟨hp⟩
    have hpr : p ∣ r := Nat.dvd_of_mem_primeFactorsList hpm
    have hpf : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpr, NeZero.ne r⟩
    have hpd : p ∣ d := Finset.dvd_prod_of_mem id hpf
    have he := congrArg (ZMod.castHom hpd (ZMod p)) huval
    have hx : (u : ZMod r) = ((u : ZMod r).val : ZMod r) := by simp
    rw [hx, map_natCast, map_natCast, map_one] at he
    change quadraticChar (ZMod p) ((((u : ZMod r).val : ℕ) : ℤ) : ZMod p) = 1
    simpa only [Int.cast_natCast, he, map_one]
  simp only [jacobiChar_apply, jacobiResidue, hj, Int.cast_one]

theorem jacobiChar_conductor_dvd_radical :
    conductor (jacobiChar r) ∣ ∏ p ∈ r.primeFactors, p :=
  conductor_dvd_of_mem_conductorSet _ (jacobiChar_factorsThrough_radical r)

theorem jacobiChar_conductor_squarefree : Squarefree (conductor (jacobiChar r)) :=
  (Nat.squarefree_prod_primeFactors r).squarefree_of_dvd (jacobiChar_conductor_dvd_radical r)

/-- Every local conductor exponent of this actual quadratic character is
at most one, including when its displayed modulus is not squarefree. -/
theorem jacobiChar_conductor_factorization_le_one (p : ℕ) :
    (conductor (jacobiChar r)).factorization p ≤ 1 :=
  (jacobiChar_conductor_squarefree r).natFactorization_le_one p

#print axioms jacobiChar_factorsThrough_radical
#print axioms jacobiChar_conductor_squarefree

end EllipticFirstMoment
