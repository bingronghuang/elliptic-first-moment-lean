import EllipticFirstMoment.ActualQuadraticTwist
import EllipticFirstMoment.ActualDeletedDualBound
import EllipticFirstMoment.FullFormalModelDeletion

set_option autoImplicit false

/-!
# Euler deletion commutes with the actual prime quadratic twist

The deletion coefficient identity is proved from the concrete local
reciprocal factors and their finite product. The only twisting input is
the classical actual Euler-coefficient identity. Multiplicativity of the
Jacobi symbol then gives the full deleted coefficient identity on scaled
models, including every integer index.

This source awaits root-controlled compilation and printed-axiom review.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

namespace QuadraticTwistDeletion

theorem localCoeff_twist (a t : ℝ) (g : Bool) (ht : t ^ 2 = 1) (j : Fin 3) :
    EulerDeletion.localCoeff (a * t) g j = EulerDeletion.localCoeff a g j * t ^ j.val := by
  fin_cases j <;> cases g <;> simp [EulerDeletion.localCoeff, ht] <;> ring

theorem deletionCoeff_twist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (a : ι → ℝ) (g : ι → Bool) (χ : ℕ →* ℝ)
    (hχ : ∀ i, χ (p i) ^ 2 = 1) (k : ℕ) :
    EulerDeletion.deletionCoeff p (fun i => a i * χ (p i)) g k =
      EulerDeletion.deletionCoeff p a g k * χ k := by
  have hchoice (ν : ι → Fin 3) :
      EulerDeletion.choiceCoeff (fun i => a i * χ (p i)) g ν =
        EulerDeletion.choiceCoeff a g ν * χ (EulerDeletion.choiceIndex p ν) := by
    calc
      _ = ∏ i, EulerDeletion.localCoeff (a i) (g i) (ν i) * χ (p i) ^ (ν i).val := by
        apply Finset.prod_congr rfl
        intro i _hi
        exact localCoeff_twist (a i) (χ (p i)) (g i) (hχ i) (ν i)
      _ = _ := by simp only [Finset.prod_mul_distrib, EulerDeletion.choiceCoeff,
        EulerDeletion.choiceIndex, map_prod, map_pow]
  unfold EulerDeletion.deletionCoeff EulerDeletion.aggregate
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ν hν
  rw [hchoice, (Finset.mem_filter.mp hν).2]

/-- The high-prime coefficient is identified with the actual normalized
coefficient, using the complete primitive coefficient theorem. -/
theorem primeCubicCoeff_one_eq_actual (E : ShortModel)
    (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    primeCubicCoeff p E.a E.b 1 = normalizedActualCoefficient E.curve p := by
  let q : Nat.Primes := ⟨p, Fact.out⟩
  have h := formalCoefficientModel_apply_prime_pow q E.a E.b 1
  have hlocal := formalLocalSeries_coeff q E.a E.b 1
  have hnot : ¬ (q.val = 2 ∨ q.val = 3) := by dsimp only [q]; omega
  rw [if_neg hnot] at hlocal
  simpa only [q, pow_one, formalCoefficientModel_eq_actual E hE hΔ] using (h.trans hlocal).symm

theorem primeCubicGood_twist (E : ShortModel) {p d : ℕ} [Fact p.Prime]
    (hpd : p.Coprime d) :
    primeCubicGood p (E.twist d).a (E.twist d).b = primeCubicGood p E.a E.b := by
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro hh
    have hdiv : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hh
    have hp1 := (hpd.of_dvd_right hdiv).gcd_eq_one
    rw [Nat.gcd_self] at hp1
    exact (Fact.out : p.Prime).ne_one hp1
  have he : 4 * ((d : ZMod p) ^ 2 * (E.a : ZMod p)) ^ 3 +
      27 * ((d : ZMod p) ^ 3 * (E.b : ZMod p)) ^ 2 =
      (d : ZMod p) ^ 6 * (4 * (E.a : ZMod p) ^ 3 + 27 * (E.b : ZMod p) ^ 2) := by ring
  have hd6 : (d : ZMod p) ^ 6 ≠ 0 := pow_ne_zero 6 hd0
  simp only [primeCubicGood, ShortModel.twist, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, he]
  apply Bool.decide_congr
  exact ⟨fun h => (mul_ne_zero_iff.mp h).2, fun h => mul_ne_zero hd6 h⟩

end QuadraticTwistDeletion

/-- The coefficient rho of the actual finite Euler-deletion polynomial
twists by chi_d(k), with no assumed deletion identity. -/
theorem modelDeletionCoeff_prime_twist
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d v : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1)
    (hgood : ¬ (d : ℤ) ∣ E.discriminant) (hv6 : v.Coprime 6) (hvd : v.Coprime d)
    (k : ℕ) :
    ActualDeletedDualBound.modelDeletionCoeff (E.twist d) v k =
      ActualDeletedDualBound.modelDeletionCoeff E v k * (jacobiSym (k : ℤ) d : ℝ) := by
  let χ : ℕ →* ℝ :=
    { toFun := fun n => (jacobiSym (n : ℤ) d : ℝ)
      map_one' := by simp
      map_mul' := by intro m n; simp only [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul] }
  have hEt := E.primitive_twist_prime hE d hd hgood
  have hΔt := E.discriminant_twist_ne_zero hΔ d (by exact_mod_cast hd.ne_zero)
  have hchar (p : EulerDeletion.DeletionPrime v) : χ p.val ^ 2 = 1 := by
    have hcop : p.val.Coprime d := hvd.of_dvd_left (EulerDeletion.primeLabel_dvd v p)
    have hgcd : (p.val : ℤ).gcd d = 1 := by
      simpa only [Int.gcd_natCast_natCast] using hcop.gcd_eq_one
    have hh := jacobiSym.sq_one hgcd
    change (jacobiSym (p.val : ℤ) d : ℝ) ^ 2 = 1
    exact_mod_cast hh
  have hcoeff (p : EulerDeletion.DeletionPrime v) :
      primeCubicCoeff p.val (E.twist d).a (E.twist d).b 1 =
        primeCubicCoeff p.val E.a E.b 1 * χ p.val := by
    letI : Fact p.val.Prime := ⟨EulerDeletion.primeLabel_prime v p⟩
    have hp3 : 3 < p.val := lt_trans (by decide : 3 < 4)
      (EulerDeletion.primeLabel_four_lt hv6 p)
    rw [QuadraticTwistDeletion.primeCubicCoeff_one_eq_actual (E.twist d) hEt hΔt hp3,
      QuadraticTwistDeletion.primeCubicCoeff_one_eq_actual E hE hΔ hp3]
    exact normalizedActualCoefficient_prime_twist hTw E hE hΔ hd hd24 hgood p.val
  have hgood' (p : EulerDeletion.DeletionPrime v) :
      primeCubicGood p.val (E.twist d).a (E.twist d).b = primeCubicGood p.val E.a E.b := by
    letI : Fact p.val.Prime := ⟨EulerDeletion.primeLabel_prime v p⟩
    exact QuadraticTwistDeletion.primeCubicGood_twist E
      (hvd.of_dvd_left (EulerDeletion.primeLabel_dvd v p))
  unfold ActualDeletedDualBound.modelDeletionCoeff
  simp_rw [hcoeff, hgood']
  exact QuadraticTwistDeletion.deletionCoeff_twist (EulerDeletion.primeLabel v)
    (fun p => primeCubicCoeff p.val E.a E.b 1)
    (fun p => primeCubicGood p.val E.a E.b) χ hchar k

/-- Multiplicativity of the actual Jacobi weight passes through the finite
Dirichlet convolution at the original integer index n. -/
theorem deletedDirichletCoeff_prime_twist
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d v : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1)
    (hgood : ¬ (d : ℤ) ∣ E.discriminant) (hv6 : v.Coprime 6) (hvd : v.Coprime d)
    (n : ℕ) :
    EulerDeletion.deletedDirichletCoeff (EulerDeletion.primeLabel v)
        (fun p => primeCubicCoeff p.val (E.twist d).a (E.twist d).b 1)
        (fun p => primeCubicGood p.val (E.twist d).a (E.twist d).b)
        (normalizedActualCoefficient (E.twist d).curve) n =
      EulerDeletion.deletedDirichletCoeff (EulerDeletion.primeLabel v)
        (fun p => primeCubicCoeff p.val E.a E.b 1)
        (fun p => primeCubicGood p.val E.a E.b)
        (normalizedActualCoefficient E.curve) n * (jacobiSym (n : ℤ) d : ℝ) := by
  unfold EulerDeletion.deletedDirichletCoeff
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _hk
  unfold EulerDeletion.monomialCoefficient
  by_cases hkn : k ∣ n
  · rw [if_pos hkn, if_pos hkn]
    have hcoeff := modelDeletionCoeff_prime_twist hTw E hE hΔ hd hd24 hgood hv6 hvd k
    dsimp only [ActualDeletedDualBound.modelDeletionCoeff] at hcoeff
    rw [hcoeff, normalizedActualCoefficient_prime_twist hTw E hE hΔ hd hd24 hgood]
    have hn : (n : ℤ) = (k : ℤ) * ((n / k : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hkn).symm
    have hχ : (jacobiSym (n : ℤ) d : ℝ) =
        (jacobiSym (k : ℤ) d : ℝ) * (jacobiSym ((n / k : ℕ) : ℤ) d : ℝ) := by
      rw [hn, jacobiSym.mul_left, Int.cast_mul]
    rw [hχ]
    ring
  · simp only [if_neg hkn, zero_mul]

/-- Full formal coefficients of the scaled model twist by chi_d(n).
The proof uses the two actual primitive curves and the proved deletion
identity, so it does not impose global primitivity on the scaled model. -/
theorem formalCoefficient0_scaled_prime_twist
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d v : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1)
    (hgood : ¬ (d : ℤ) ∣ E.discriminant) (hv6 : v.Coprime 6) (hvd : v.Coprime d)
    (n : ℕ) :
    formalCoefficient0 ((v : ℤ) ^ 4 * (E.twist d).a) ((v : ℤ) ^ 6 * (E.twist d).b) n =
      formalCoefficient0 ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b) n *
        (jacobiSym (n : ℤ) d : ℝ) := by
  have hEt := E.primitive_twist_prime hE d hd hgood
  have hΔt := E.discriminant_twist_ne_zero hΔ d (by exact_mod_cast hd.ne_zero)
  rw [formalCoefficient0_scale_eq_deleted_actual (E.twist d) hEt hΔt hv6,
    formalCoefficient0_scale_eq_deleted_actual E hE hΔ hv6]
  exact deletedDirichletCoeff_prime_twist hTw E hE hΔ hd hd24 hgood hv6 hvd n

theorem formalSmoothedPolynomial_scaled_prime_twist
    (hTw : EllipticPrimeQuadraticTwistInput)
    (E : ShortModel) (hE : E.Primitive) (hΔ : E.discriminant ≠ 0)
    {d v : ℕ} (hd : d.Prime) (hd24 : d % 24 = 1)
    (hgood : ¬ (d : ℤ) ∣ E.discriminant) (hv6 : v.Coprime 6) (hvd : v.Coprime d)
    (U : ℝ) :
    formalSmoothedPolynomial ((v : ℤ) ^ 4 * (E.twist d).a) ((v : ℤ) ^ 6 * (E.twist d).b)
        (fun _ => 1) U =
      formalSmoothedPolynomial ((v : ℤ) ^ 4 * E.a) ((v : ℤ) ^ 6 * E.b)
        (fun n => (jacobiSym (n : ℤ) d : ℂ)) U := by
  unfold formalSmoothedPolynomial
  apply tsum_congr
  intro n
  simp only [formalTwistedCentralCoefficient,
    formalCoefficient0_scaled_prime_twist hTw E hE hΔ hd hd24 hgood hv6 hvd n,
    Complex.ofReal_mul, Complex.ofReal_intCast, mul_one]
  ring

#print axioms QuadraticTwistDeletion.localCoeff_twist
#print axioms QuadraticTwistDeletion.deletionCoeff_twist
#print axioms QuadraticTwistDeletion.primeCubicCoeff_one_eq_actual
#print axioms QuadraticTwistDeletion.primeCubicGood_twist
#print axioms modelDeletionCoeff_prime_twist
#print axioms deletedDirichletCoeff_prime_twist
#print axioms formalCoefficient0_scaled_prime_twist
#print axioms formalSmoothedPolynomial_scaled_prime_twist

end EllipticFirstMoment
