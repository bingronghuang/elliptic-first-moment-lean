import EllipticFirstMoment.JacobiConductor
import EllipticFirstMoment.CRTDirichlet

/-!
# Exact odd-prime conductor exponents of the Jacobi character

At an odd prime the Legendre character is nonprincipal. A Jacobi character
at a prime-power modulus is the level change of the corresponding power of
that Legendre character. The actual CRT character decomposition then gives
the exponent formula at every positive modulus.
-/

namespace EllipticFirstMoment

open DirichletCharacter

/-- The actual Jacobi character at an odd prime is nonprincipal. -/
theorem jacobiChar_prime_ne_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    jacobiChar p ≠ 1 := by
  rw [jacobiChar_prime]
  apply complexQuadraticChar_ne_one
  simpa only [ZMod.ringChar_zmod_n] using hp2

/-- A nonprincipal character at a prime modulus has that prime as conductor. -/
theorem jacobiChar_conductor_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    conductor (jacobiChar p) = p := by
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp
      (conductor_dvd_level (jacobiChar p)) with h | h
  · exact False.elim (jacobiChar_prime_ne_one p hp2
      ((eq_one_iff_conductor_eq_one (χ := jacobiChar p)).mpr h))
  · exact h

/-- Prime-power Jacobi symbols agree with powers of the prime character on
units; `changeLevel` supplies the correct zero values on nonunits. -/
theorem jacobiChar_prime_pow_eq_changeLevel (p k : ℕ) [Fact p.Prime]
    (hk : k ≠ 0) :
    jacobiChar (p ^ k) = changeLevel (dvd_pow_self p hk) ((jacobiChar p) ^ k) := by
  apply MulChar.ext
  intro u
  rw [changeLevel_eq_cast_of_dvd]
  have hu : (u : ZMod (p ^ k)) =
      ((((u : ZMod (p ^ k)).val : ℕ) : ℤ) : ZMod (p ^ k)) := by simp
  rw [hu, jacobiChar_intCast, ZMod.cast_intCast (dvd_pow_self p hk),
    MulChar.pow_apply' (jacobiChar p) hk, jacobiChar_intCast,
    jacobiSym.pow_right, Int.cast_pow]

/-- The conductor at an odd prime-power modulus is the prime to the parity
of the exponent. This includes the exponent-zero case. -/
theorem jacobiChar_conductor_prime_pow (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    conductor (jacobiChar (p ^ k)) = p ^ (k % 2) := by
  by_cases hk : k = 0
  · subst k
    calc
      conductor (jacobiChar (p ^ 0)) = 1 := Nat.dvd_one.mp
        (dvd_trans (conductor_dvd_level (jacobiChar (p ^ 0))) (by norm_num))
      _ = p ^ (0 % 2) := by norm_num
  rw [jacobiChar_prime_pow_eq_changeLevel p k hk, conductor_changeLevel,
    pow_eq_pow_mod k (jacobiChar_isQuadratic p).sq_eq_one]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with hmod | hmod
  · simp only [hmod, pow_zero, conductor_one]
  · simp only [hmod, pow_one, jacobiChar_conductor_prime p hp2]

section CRT

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The left CRT factor is the Jacobi character at the left modulus. -/
theorem crtLeftChar_jacobiChar (hc : m.Coprime n) :
    crtLeftChar hc (jacobiChar (m * n)) = jacobiChar m := by
  apply MulChar.ext'
  intro x
  change jacobiChar (m * n) ((ZMod.chineseRemainder hc).symm (x, 1)) =
    jacobiChar m x
  rw [jacobiChar_crt, reduceLeft_chineseRemainder_symm,
    reduceRight_chineseRemainder_symm, map_one, mul_one]

/-- The right CRT factor is the Jacobi character at the right modulus. -/
theorem crtRightChar_jacobiChar (hc : m.Coprime n) :
    crtRightChar hc (jacobiChar (m * n)) = jacobiChar n := by
  apply MulChar.ext'
  intro x
  change jacobiChar (m * n) ((ZMod.chineseRemainder hc).symm (1, x)) =
    jacobiChar n x
  rw [jacobiChar_crt, reduceLeft_chineseRemainder_symm,
    reduceRight_chineseRemainder_symm, map_one, one_mul]

/-- The Jacobi conductor is multiplicative in coprime displayed moduli. -/
theorem jacobiChar_conductor_mul (hc : m.Coprime n) :
    conductor (jacobiChar (m * n)) =
      conductor (jacobiChar m) * conductor (jacobiChar n) := by
  rw [dirichlet_conductor_crt hc, crtLeftChar_jacobiChar, crtRightChar_jacobiChar]

end CRT

/-- At every odd prime, the true conductor retains exactly the parity of
the modulus exponent. In particular this gives the required formula when
the modulus itself is odd. -/
theorem jacobiChar_conductor_factorization_eq_mod_two (m p : ℕ) [NeZero m]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (conductor (jacobiChar m)).factorization p = m.factorization p % 2 := by
  let a := m.factorization p
  let n := m / p ^ a
  have hn : n ≠ 0 := (Nat.ordCompl_pos p (NeZero.ne m)).ne'
  haveI : NeZero n := ⟨hn⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hm : p ^ a * n = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hc : (p ^ a).Coprime n :=
    (Nat.coprime_ordCompl hp (NeZero.ne m)).pow_left a
  have hcond : conductor (jacobiChar m) =
      conductor (jacobiChar (p ^ a)) * conductor (jacobiChar n) := by
    have hlevel (u v : ℕ) [NeZero u] [NeZero v] (huv : u = v) :
        conductor (jacobiChar u) = conductor (jacobiChar v) := by
      subst v
      rfl
    exact (hlevel m (p ^ a * n) hm.symm).trans (jacobiChar_conductor_mul hc)
  have hpn : ¬ p ∣ n := Nat.not_dvd_ordCompl hp (NeZero.ne m)
  have hpc : ¬ p ∣ conductor (jacobiChar n) :=
    fun h ↦ hpn (h.trans (conductor_dvd_level (jacobiChar n)))
  rw [hcond, Nat.factorization_mul (conductor_ne_zero (jacobiChar (p ^ a)))
      (conductor_ne_zero (jacobiChar n)), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpc, add_zero,
    jacobiChar_conductor_prime_pow p a hp2, Nat.factorization_pow_self hp]

#print axioms jacobiChar_prime_ne_one
#print axioms jacobiChar_conductor_prime
#print axioms jacobiChar_prime_pow_eq_changeLevel
#print axioms jacobiChar_conductor_prime_pow
#print axioms crtLeftChar_jacobiChar
#print axioms crtRightChar_jacobiChar
#print axioms jacobiChar_conductor_mul
#print axioms jacobiChar_conductor_factorization_eq_mod_two

end EllipticFirstMoment
