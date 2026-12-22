import EllipticFirstMoment.FirstMeanEulerIdentity
import EllipticFirstMoment.TwistedFirstMeanCompleteAverage
import EllipticFirstMoment.SmallPrimeTwistCharacter
import EllipticFirstMoment.LocalMeanEulerUniform

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
# The actual twisted coefficient Dirichlet series at a fixed small residue

The function is the original residue coefficient multiplied by the
actual Jacobi symbol. Its local factors are unchanged off d and equal
one at d. The Euler product identification uses absolute summability,
the proved odd-exponent cancellation, and the proved character values
at 2 and 3 for d=1 modulo 24.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

theorem jacobi_nat_prime_eq_quadraticChar (d n : ℕ) [Fact d.Prime] :
    (jacobiSym (n : ℤ) d : ℝ) = (quadraticChar (ZMod d) (n : ZMod d) : ℝ) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simp only [legendreSym, Int.cast_natCast]

noncomputable def twistedFirstMeanResidueTerm (d : ℕ) (a b : ℤ) (n : ℕ) : ℝ :=
  (jacobiSym (n : ℤ) d : ℝ) * firstMeanResidueTerm a b n

theorem twistedFirstMeanResidueTerm_zero (d : ℕ) (a b : ℤ) :
    twistedFirstMeanResidueTerm d a b 0 = 0 := by
  simp only [twistedFirstMeanResidueTerm, firstMeanResidueTerm_zero, mul_zero]

theorem twistedFirstMeanResidueTerm_one (d : ℕ) (a b : ℤ) :
    twistedFirstMeanResidueTerm d a b 1 = 1 := by
  simp only [twistedFirstMeanResidueTerm, Nat.cast_one, jacobiSym.one_left,
    Int.cast_one, firstMeanResidueTerm_one, mul_one]

theorem twistedFirstMeanResidueTerm_mul (d : ℕ) (a b : ℤ) {m n : ℕ} (hmn : m.Coprime n) :
    twistedFirstMeanResidueTerm d a b (m * n) =
      twistedFirstMeanResidueTerm d a b m * twistedFirstMeanResidueTerm d a b n := by
  simp only [twistedFirstMeanResidueTerm, Nat.cast_mul, jacobiSym.mul_left,
    Int.cast_mul, firstMeanResidueTerm_mul a b hmn]
  ring

theorem twistedFirstMeanResidueTerm_norm_summable (hH : PrimeCubicHasseInput)
    (d : ℕ) (a b : ℤ) : Summable (fun n : ℕ => ‖twistedFirstMeanResidueTerm d a b n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    (firstMeanResidueTerm_norm_summable hH a b)
  intro n
  rw [twistedFirstMeanResidueTerm, norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_jacobi_nat_real_le_one n d)

theorem twistedFirstMeanResidueTerm_summable (hH : PrimeCubicHasseInput)
    (d : ℕ) (a b : ℤ) : Summable (twistedFirstMeanResidueTerm d a b) :=
  (twistedFirstMeanResidueTerm_norm_summable hH d a b).of_norm

theorem twistedFirstMeanResidueTerm_prime_pow_of_ne {d : ℕ} [Fact d.Prime]
    (hd24 : d % 24 = 1) (a b : ℤ) (p : Nat.Primes) (hpd : p.val ≠ d) (j : ℕ) :
    twistedFirstMeanResidueTerm d a b (p.val ^ j) = firstMeanResidueTerm a b (p.val ^ j) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have he : (jacobiSym (p.val : ℤ) d : ℝ) ^ j * firstMeanResidueLocal a b p.val j =
      firstMeanResidueLocal a b p.val j := by
    by_cases hsmall : p.val = 2 ∨ p.val = 3
    · rw [jacobi_nat_prime_eq_quadraticChar, prime_twist_quadraticChar_small hd24 hsmall,
        Int.cast_one, one_pow, one_mul]
    · have h2 : p.val ≠ 2 := fun h => hsmall (Or.inl h)
      have h3 : p.val ≠ 3 := fun h => hsmall (Or.inr h)
      have hp3 : 3 < p.val := by have := p.property.two_le; omega
      have hsign : (jacobiSym (p.val : ℤ) d : ℝ) = 1 ∨
          (jacobiSym (p.val : ℤ) d : ℝ) = -1 := by
        rw [jacobi_nat_prime_eq_quadraticChar]
        exact prime_quadraticChar_sign hpd
      simp only [firstMeanResidueLocal, if_neg h2, if_neg h3, firstMeanPrimeFactor_eq]
      simpa only [mul_comm] using primeLocalMean_sign_invariant hp3 hsign j
  simp only [twistedFirstMeanResidueTerm, Nat.cast_pow, jacobiSym.pow_left,
    Int.cast_pow, firstMeanResidueTerm_prime_pow]
  calc
    _ = ((jacobiSym (p.val : ℤ) d : ℝ) ^ j * firstMeanResidueLocal a b p.val j) *
        ((p.val : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by ring
    _ = _ := by rw [he]

theorem twistedFirstMeanResidueTerm_local_tsum (hH : PrimeCubicHasseInput)
    {d : ℕ} [Fact d.Prime] (hd24 : d % 24 = 1) (a b : ℤ) (p : Nat.Primes) :
    (∑' j : ℕ, twistedFirstMeanResidueTerm d a b (p.val ^ j)) =
      if p.val = d then 1 else
      if p.val = 2 then SmallPrime.extendedLocalEulerValue 2 a b else
      if p.val = 3 then SmallPrime.extendedLocalEulerValue 3 a b else largePrimeEulerFactor p.val := by
  by_cases hpd : p.val = d
  · rw [if_pos hpd]
    have hχ : (jacobiSym (d : ℤ) d : ℝ) = 0 := by
      rw [jacobi_nat_prime_eq_quadraticChar]
      simp
    rw [tsum_eq_single 0]
    · simp only [pow_zero, twistedFirstMeanResidueTerm_one]
    · intro j hj
      simp only [twistedFirstMeanResidueTerm, hpd, Nat.cast_pow, jacobiSym.pow_left,
        Int.cast_pow, hχ, zero_pow hj, zero_mul]
  · rw [if_neg hpd]
    simp_rw [twistedFirstMeanResidueTerm_prime_pow_of_ne hd24 a b p hpd]
    exact firstMeanResidueTerm_local_tsum hH a b p

theorem twistedFirstMeanResidueTerm_tsum (hH : PrimeCubicHasseInput)
    {d : ℕ} [Fact d.Prime] (hd3 : 3 < d) (hd24 : d % 24 = 1) (a b : ℤ) :
    (∑' n : ℕ, twistedFirstMeanResidueTerm d a b n) =
      SmallPrime.extendedLocalEulerValue 2 a b * SmallPrime.extendedLocalEulerValue 3 a b *
        (largePrimeFirstMomentProduct / primeLocalEulerMean d) := by
  let F : ℕ → ℝ := Set.mulIndicator {p : ℕ | p.Prime}
    (fun p => ∑' j : ℕ, twistedFirstMeanResidueTerm d a b (p ^ j))
  let G := Function.update largePrimeEulerFactor d 1
  have hF : HasProd F (∑' n : ℕ, twistedFirstMeanResidueTerm d a b n) :=
    _root_.EulerProduct.eulerProduct_hasProd_mulIndicator
      (twistedFirstMeanResidueTerm_one d a b) (twistedFirstMeanResidueTerm_mul d a b)
      (twistedFirstMeanResidueTerm_norm_summable hH d a b) (twistedFirstMeanResidueTerm_zero d a b)
  have hG : Multipliable G := positive_euler_update_multipliable
    (largePrimeEulerFactor_pos hH) (largePrimeEulerFactor_log_summable hH) d (by norm_num)
  have hGval : (∏' n : ℕ, G n) = largePrimeFirstMomentProduct / primeLocalEulerMean d := by
    have he := positive_euler_tprod_update_ratio (largePrimeEulerFactor_pos hH)
      (largePrimeEulerFactor_log_summable hH) d (by norm_num : (0 : ℝ) < 1)
    simpa only [G, largePrimeEulerFactor_eq hd3, largePrimeFirstMomentProduct,
      one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using he
  have he (p : ℕ) : F p = G p *
      (if p = 2 then SmallPrime.extendedLocalEulerValue 2 a b else 1) *
      (if p = 3 then SmallPrime.extendedLocalEulerValue 3 a b else 1) := by
    by_cases hp : p.Prime
    · have hloc := twistedFirstMeanResidueTerm_local_tsum hH hd24 a b ⟨p, hp⟩
      change (∑' j : ℕ, twistedFirstMeanResidueTerm d a b (p ^ j)) = _ at hloc
      dsimp only [F]
      rw [Set.mulIndicator_of_mem hp, hloc]
      by_cases hpd : p = d
      · subst p
        simp only [if_pos rfl, G, Function.update_self,
          if_neg (show d ≠ 2 by omega), if_neg (show d ≠ 3 by omega), mul_one, ite_true]
      · rw [if_neg hpd]
        dsimp only [G]
        rw [Function.update_of_ne hpd]
        by_cases h2 : p = 2
        · subst p; norm_num [largePrimeEulerFactor]
        by_cases h3 : p = 3
        · subst p; norm_num [largePrimeEulerFactor]
        · simp only [if_neg h2, if_neg h3, mul_one]
    · have hpd : p ≠ d := by intro h; subst p; exact hp (Fact.out : d.Prime)
      have h2 : p ≠ 2 := by intro h; subst p; exact hp Nat.prime_two
      have h3 : p ≠ 3 := by intro h; subst p; exact hp Nat.prime_three
      have hpnot : p ∉ {q : ℕ | q.Prime} := hp
      have hp3not : ¬ (p.Prime ∧ 3 < p) := fun h => hp h.1
      dsimp only [F, G]
      rw [Set.mulIndicator_of_notMem hpnot, Function.update_of_ne hpd]
      simp only [if_neg h2, if_neg h3, largePrimeEulerFactor, dif_neg hp3not, mul_one]
  have hprod := (hG.hasProd.mul
    (hasProd_ite_eq (2 : ℕ) (SmallPrime.extendedLocalEulerValue 2 a b))).mul
      (hasProd_ite_eq (3 : ℕ) (SmallPrime.extendedLocalEulerValue 3 a b))
  have hprod' : HasProd F (((∏' n : ℕ, G n) * SmallPrime.extendedLocalEulerValue 2 a b) *
      SmallPrime.extendedLocalEulerValue 3 a b) := by
    convert hprod using 1
    funext p
    exact he p
  rw [hF.unique hprod', hGval]
  ring

#print axioms jacobi_nat_prime_eq_quadraticChar
#print axioms twistedFirstMeanResidueTerm
#print axioms twistedFirstMeanResidueTerm_zero
#print axioms twistedFirstMeanResidueTerm_one
#print axioms twistedFirstMeanResidueTerm_mul
#print axioms twistedFirstMeanResidueTerm_norm_summable
#print axioms twistedFirstMeanResidueTerm_summable
#print axioms twistedFirstMeanResidueTerm_prime_pow_of_ne
#print axioms twistedFirstMeanResidueTerm_local_tsum
#print axioms twistedFirstMeanResidueTerm_tsum

end EllipticFirstMoment
