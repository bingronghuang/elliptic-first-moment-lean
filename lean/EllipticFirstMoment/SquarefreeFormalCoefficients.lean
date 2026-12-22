import EllipticFirstMoment.FormalCoefficientBound
import EllipticFirstMoment.SquarefreeTransform
import EllipticFirstMoment.RawPeriodicPoisson

set_option autoImplicit false

/-! The complete formal Euler coefficients, restricted to squarefree
indices prime to six, are exactly the Jacobi coefficients used by the
finite Fourier and Poisson theorems. Both sides are constructed objects;
their equality is a conclusion. Development draft awaiting build. -/

namespace EllipticFirstMoment

open scoped BigOperators SchwartzMap

theorem formalCoefficientModel_prime_high {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (a b : ℤ) :
    formalCoefficientModel a b p = primeCubicCoeff p a b 1 := by
  have hs : ¬ (p = 2 ∨ p = 3) := by omega
  calc
    formalCoefficientModel a b p =
        (formalLocalSeries ⟨p, Fact.out⟩ a b).coeff 1 := by
      simpa only [pow_one] using
        formalCoefficientModel_apply_prime_pow ⟨p, Fact.out⟩ a b 1
    _ = _ := by
      simpa only [if_neg hs] using!
        (formalLocalSeries_coeff (⟨p, Fact.out⟩ : Nat.Primes) a b 1)

theorem formalCoefficientModel_prime_eq_jacobi {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (a b : ℤ) :
    (formalCoefficientModel a b p : ℂ) = jacobiIntegerCoefficient a b p := by
  rw [formalCoefficientModel_prime_high hp, jacobiIntegerCoefficient_prime,
    primeCubicCoeff_one]
  simp only [normalizedCubicTrace, ZMod.card, Complex.ofReal_div, Complex.ofReal_intCast]

/-- No primitivity of the integer pair is needed at squarefree indices
prime to six: both sides use the same formal finite-field trace. -/
theorem formalCoefficientModel_squarefree_eq_jacobi (a b : ℤ) {r : ℕ}
    (hr : Squarefree r) (h6 : r.Coprime 6) :
    (formalCoefficientModel a b r : ℂ) = jacobiIntegerCoefficient a b r := by
  rw [← (formalCoefficientModel_isMultiplicative a b).prod_primeFactors hr,
    jacobiIntegerCoefficient_prod_primes a b hr, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  letI : Fact p.Prime := ⟨hp'⟩
  exact formalCoefficientModel_prime_eq_jacobi
    (prime_gt_three_of_dvd_coprime_six hp' (Nat.dvd_of_mem_primeFactors hp) h6) a b

theorem formalCoefficientModel_squarefree_eq_jacobiCubic (a b : ℤ)
    (r : ℕ) [NeZero r] (hr : Squarefree r) (h6 : r.Coprime 6) :
    (formalCoefficientModel a b r : ℂ) =
      jacobiCubicCoefficient r (a : ZMod r) (b : ZMod r) := by
  rw [formalCoefficientModel_squarefree_eq_jacobi a b hr h6,
    jacobiIntegerCoefficient_apply]

/-- The manuscript's full formal coefficient now occurs on the left
side of the already proved exact raw Poisson normalization. -/
theorem raw_formal_periodic_poisson (poisson : StandardPoissonTwo)
    {c r : ℕ} [NeZero c] [NeZero r]
    (hc : c.Coprime r) (hr : Squarefree r) (h6 : r.Coprime 6)
    (G : ZMod c → ZMod c → ℂ) (w : 𝓢(ℝ × ℝ, ℂ))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∑' n : ℤ × ℤ, G (n.1 : ZMod c) (n.2 : ZMod c) *
      (formalCoefficientModel n.1 n.2 r : ℂ) *
        w ((n.1 : ℝ) / A, (n.2 : ℝ) / B)) / ((A * B : ℝ) : ℂ) /
          (Real.sqrt r : ℂ) =
      ((ArithmeticFunction.moebius r : ℂ) * gaussSum (jacobiChar r) ZMod.stdAddChar /
        (r : ℂ) ^ 2) * ∑' h : ℤ × ℤ,
          periodicCubicDual (r := r) G h.1 h.2 *
            fourierTwo w (A * h.1 / (c * r)) (B * h.2 / (c * r)) := by
  simp_rw [formalCoefficientModel_squarefree_eq_jacobiCubic _ _ r hr h6]
  exact raw_periodic_poisson poisson hc hr h6 G w A B hA hB

#print axioms formalCoefficientModel_prime_high
#print axioms formalCoefficientModel_prime_eq_jacobi
#print axioms formalCoefficientModel_squarefree_eq_jacobi
#print axioms formalCoefficientModel_squarefree_eq_jacobiCubic
#print axioms raw_formal_periodic_poisson

end EllipticFirstMoment
