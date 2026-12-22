import EllipticFirstMoment.JacobiFourier

/-!
# Cubic coefficients at squarefree moduli

The coefficients here are constructed from the actual Jacobi symbol. Their
prime values and multiplicativity are proved, connecting them to the formal
squarefree coefficients rather than postulating that connection.
-/

namespace EllipticFirstMoment

open scoped BigOperators

variable (r : ℕ) [NeZero r]

def jacobiCubicSum (a b : ZMod r) : ℂ :=
  ∑ x : ZMod r, jacobiChar r (x ^ 3 + a * x + b)

noncomputable def jacobiCubicCoefficient (a b : ZMod r) : ℂ :=
  (ArithmeticFunction.moebius r : ℂ) * jacobiCubicSum r a b / (Real.sqrt r : ℂ)

theorem jacobiCubicSum_fourier_unit (h : ZMod r) (k : (ZMod r)ˣ) :
    (∑ a : ZMod r, ∑ b : ZMod r,
      jacobiCubicSum r a b * ZMod.stdAddChar (h * a + (k : ZMod r) * b)) =
      (r : ℂ) * gaussSum (jacobiChar r) ZMod.stdAddChar * jacobiChar r k *
        ZMod.stdAddChar (-(h ^ 3) * ((k⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2) := by
  let ψ : AddChar (ZMod r) ℂ := ZMod.stdAddChar
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar r
  have htranslate (c : ZMod r) :
      (∑ b : ZMod r, jacobiChar r (c + b) * ψ ((k : ZMod r) * b)) =
        ψ (-(k : ZMod r) * c) * gaussSum (jacobiChar r) (ψ.mulShift k) := by
    calc
      _ = ∑ t : ZMod r, jacobiChar r (c + (t + -c)) *
          ψ ((k : ZMod r) * (t + -c)) :=
        (Equiv.sum_comp (Equiv.addRight (-c))
          (fun b : ZMod r => jacobiChar r (c + b) * ψ ((k : ZMod r) * b))).symm
      _ = ∑ t : ZMod r, jacobiChar r t *
          ψ (-(k : ZMod r) * c + (k : ZMod r) * t) := by
        apply Finset.sum_congr rfl
        intro t _
        congr 2 <;> ring
      _ = _ := by
        simp only [AddChar.map_add_eq_mul, gaussSum, AddChar.mulShift_apply,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
  have hlinear (x : ZMod r) :
      (∑ a : ZMod r, ψ (h * a) * ψ (-(k : ZMod r) * (x ^ 3 + a * x))) =
        ψ (-(k : ZMod r) * x ^ 3) *
          if h - (k : ZMod r) * x = 0 then (r : ℂ) else 0 := by
    have hp (a : ZMod r) : h * a + -(k : ZMod r) * (x ^ 3 + a * x) =
        -(k : ZMod r) * x ^ 3 + a * (h - (k : ZMod r) * x) := by ring
    simp_rw [← AddChar.map_add_eq_mul, hp, AddChar.map_add_eq_mul]
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ, ZMod.card]
    split_ifs <;> rfl
  have hinner (x a : ZMod r) :
      (∑ b : ZMod r, jacobiChar r (x ^ 3 + a * x + b) *
        ψ (h * a + (k : ZMod r) * b)) =
      gaussSum (jacobiChar r) (ψ.mulShift k) *
        (ψ (h * a) * ψ (-(k : ZMod r) * (x ^ 3 + a * x))) := by
    calc
      _ = ψ (h * a) * ∑ b : ZMod r,
          jacobiChar r (x ^ 3 + a * x + b) * ψ ((k : ZMod r) * b) := by
        simp only [AddChar.map_add_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by rw [htranslate]; ring
  have hcond (x : ZMod r) : h - (k : ZMod r) * x = 0 ↔
      x = ((k⁻¹ : (ZMod r)ˣ) : ZMod r) * h := by
    rw [sub_eq_zero]
    constructor
    · intro hx
      rw [hx, ← mul_assoc, k.inv_mul, one_mul]
    · intro hx
      rw [hx, ← mul_assoc, k.mul_inv, one_mul]
  have hphase : -(k : ZMod r) *
      (((k⁻¹ : (ZMod r)ˣ) : ZMod r) * h) ^ 3 =
        -(h ^ 3) * ((k⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2 := by
    calc
      _ = -((k : ZMod r) * ((k⁻¹ : (ZMod r)ˣ) : ZMod r)) * h ^ 3 *
          ((k⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2 := by ring
      _ = _ := by rw [k.mul_inv]; ring
  change (∑ a : ZMod r, ∑ b : ZMod r, jacobiCubicSum r a b *
      ψ (h * a + (k : ZMod r) * b)) = _
  calc
    _ = ∑ a : ZMod r, ∑ b : ZMod r, ∑ x : ZMod r,
        jacobiChar r (x ^ 3 + a * x + b) * ψ (h * a + (k : ZMod r) * b) := by
      simp only [jacobiCubicSum, Finset.sum_mul]
    _ = ∑ x : ZMod r, ∑ a : ZMod r, ∑ b : ZMod r,
        jacobiChar r (x ^ 3 + a * x + b) * ψ (h * a + (k : ZMod r) * b) := by
      calc
        _ = ∑ a : ZMod r, ∑ x : ZMod r, ∑ b : ZMod r,
            jacobiChar r (x ^ 3 + a * x + b) * ψ (h * a + (k : ZMod r) * b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = gaussSum (jacobiChar r) (ψ.mulShift k) *
        ∑ x : ZMod r, ψ (-(k : ZMod r) * x ^ 3) *
          if h - (k : ZMod r) * x = 0 then (r : ℂ) else 0 := by
      simp_rw [hinner, ← Finset.mul_sum, hlinear]
    _ = gaussSum (jacobiChar r) (ψ.mulShift k) *
        (ψ (-(h ^ 3) * ((k⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2) * (r : ℂ)) := by
      simp only [hcond, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, hphase]
    _ = _ := by
      rw [gaussSum_mulShift_eq, (jacobiChar_isQuadratic r).inv]
      ring

theorem jacobiCubicCoefficient_fourier_unit (h : ZMod r) (k : (ZMod r)ˣ) :
    (∑ a : ZMod r, ∑ b : ZMod r,
      jacobiCubicCoefficient r a b * ZMod.stdAddChar (h * a + (k : ZMod r) * b)) =
      (ArithmeticFunction.moebius r : ℂ) * (Real.sqrt r : ℂ) *
        gaussSum (jacobiChar r) ZMod.stdAddChar * jacobiChar r k *
          ZMod.stdAddChar (-(h ^ 3) * ((k⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2) := by
  have hs : (r : ℂ) / (Real.sqrt r : ℂ) = (Real.sqrt r : ℂ) := by
    exact_mod_cast (Real.div_sqrt (x := (r : ℝ)))
  calc
    _ = ((ArithmeticFunction.moebius r : ℂ) / (Real.sqrt r : ℂ)) *
        ∑ a : ZMod r, ∑ b : ZMod r,
          jacobiCubicSum r a b * ZMod.stdAddChar (h * a + (k : ZMod r) * b) := by
      simp only [jacobiCubicCoefficient, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      rw [jacobiCubicSum_fourier_unit]
      calc
        _ = (ArithmeticFunction.moebius r : ℂ) * ((r : ℂ) / (Real.sqrt r : ℂ)) *
            gaussSum (jacobiChar r) ZMod.stdAddChar * jacobiChar r k *
              ZMod.stdAddChar (-(h ^ 3) * ((k⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2) := by ring
        _ = _ := by rw [hs]

theorem jacobiCubicCoefficient_prime (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    jacobiCubicCoefficient p a b = normalizedCubicTrace a b := by
  simp only [jacobiCubicCoefficient, jacobiCubicSum,
    ArithmeticFunction.moebius_apply_prime (Fact.out : p.Prime), Int.cast_neg,
    Int.cast_one, neg_one_mul, jacobiChar_prime, complexQuadraticChar_apply,
    normalizedCubicTrace, cubicTrace, Int.cast_neg, Int.cast_sum, ZMod.card]

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem jacobiCubicSum_crt (hc : m.Coprime n) (a b : ZMod (m * n)) :
    jacobiCubicSum (m * n) a b =
      jacobiCubicSum m (reduceLeft a) (reduceLeft b) *
        jacobiCubicSum n (reduceRight a) (reduceRight b) := by
  unfold jacobiCubicSum
  rw [sum_chineseRemainder hc]
  simp only [jacobiChar_crt, map_add, map_mul, map_pow,
    reduceLeft_chineseRemainder_symm, reduceRight_chineseRemainder_symm]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

theorem jacobiCubicCoefficient_crt (hc : m.Coprime n) (a b : ZMod (m * n)) :
    jacobiCubicCoefficient (m * n) a b =
      jacobiCubicCoefficient m (reduceLeft a) (reduceLeft b) *
        jacobiCubicCoefficient n (reduceRight a) (reduceRight b) := by
  have hμ : (ArithmeticFunction.moebius (m * n) : ℂ) =
      (ArithmeticFunction.moebius m : ℂ) * (ArithmeticFunction.moebius n : ℂ) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul]
  have hs : (Real.sqrt (m * n : ℕ) : ℂ) =
      (Real.sqrt m : ℂ) * (Real.sqrt n : ℂ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul]
  simp only [jacobiCubicCoefficient, jacobiCubicSum_crt hc, hμ, hs,
    div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms jacobiCubicSum_fourier_unit
#print axioms jacobiCubicCoefficient_fourier_unit
#print axioms jacobiCubicCoefficient_prime
#print axioms jacobiCubicCoefficient_crt

end EllipticFirstMoment
