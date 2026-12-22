import EllipticFirstMoment.PolynomialPeriodicBlocks

set_option autoImplicit false

/-!
# The actual good-reduction filter as a periodic head weight

The period is the product of the twist integer and the literal head
period. Ring homomorphisms reduce the two coordinates to each factor.
The discriminant test is exactly the original integer divisibility test;
the head coefficient and its cutoff are unchanged. The identities do
not require the twist integer to be prime or coprime to the head.
Source awaiting independent review and root-controlled compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

def twistGoodHeadPeriod (d h : ℕ) : ℕ := d * formalCoefficientPeriodNat h

theorem twistGoodHeadPeriod_pos {d : ℕ} (hd : 0 < d) (h : ℕ) :
    0 < twistGoodHeadPeriod d h :=
  Nat.mul_pos hd (formalCoefficientPeriodNat_pos h)

instance twistGoodHeadPeriod_neZero (d h : ℕ) [NeZero d] :
    NeZero (twistGoodHeadPeriod d h) :=
  ⟨(twistGoodHeadPeriod_pos (NeZero.pos d) h).ne'⟩

noncomputable def twistGoodHeadResidueWeight (d h : ℕ)
    (a b : ZMod (twistGoodHeadPeriod d h)) : ℂ :=
  let toHead : ZMod (twistGoodHeadPeriod d h) →+* ZMod (formalCoefficientPeriodNat h) :=
    ZMod.castHom (Nat.dvd_mul_left (formalCoefficientPeriodNat h) d)
      (ZMod (formalCoefficientPeriodNat h))
  let toTwist : ZMod (twistGoodHeadPeriod d h) →+* ZMod d :=
    ZMod.castHom (Nat.dvd_mul_right d (formalCoefficientPeriodNat h)) (ZMod d)
  if (-16 : ZMod d) * (4 * (toTwist a) ^ 3 + 27 * (toTwist b) ^ 2) ≠ 0 then
    formalHeadResidueWeight h (toHead a) (toHead b)
  else 0

theorem twistGoodHeadResidueWeight_norm_le_one (hH : PrimeCubicHasseInput)
    (d : ℕ) {h : ℕ} (hh : 0 < h)
    (a b : ZMod (twistGoodHeadPeriod d h)) :
    ‖twistGoodHeadResidueWeight d h a b‖ ≤ 1 := by
  dsimp only [twistGoodHeadResidueWeight, twistGoodHeadPeriod]
  split_ifs
  · exact formalHeadResidueWeight_norm_le_one hH hh _ _
  · norm_num

theorem twistGoodHeadResidueWeight_intCast (d h : ℕ) (a b : ℤ) :
    twistGoodHeadResidueWeight d h (a : ZMod (twistGoodHeadPeriod d h))
      (b : ZMod (twistGoodHeadPeriod d h)) =
      if ¬ (d : ℤ) ∣ -16 * (4 * a ^ 3 + 27 * b ^ 2) then
        formalHeadResidueWeight h (a : ZMod (formalCoefficientPeriodNat h))
          (b : ZMod (formalCoefficientPeriodNat h))
      else 0 := by
  have hdisc : (((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : ZMod d)) =
      (-16 : ZMod d) * (4 * (a : ZMod d) ^ 3 + 27 * (b : ZMod d) ^ 2) := by
    push_cast <;> rfl
  let toHead : ZMod (twistGoodHeadPeriod d h) →+*
      ZMod (formalCoefficientPeriodNat h) :=
    ZMod.castHom (Nat.dvd_mul_left (formalCoefficientPeriodNat h) d)
      (ZMod (formalCoefficientPeriodNat h))
  let toTwist : ZMod (twistGoodHeadPeriod d h) →+* ZMod d :=
    ZMod.castHom (Nat.dvd_mul_right d (formalCoefficientPeriodNat h)) (ZMod d)
  have hhead (x : ℤ) : toHead (x : ZMod (twistGoodHeadPeriod d h)) =
      (x : ZMod (formalCoefficientPeriodNat h)) := map_intCast toHead x
  have htwist (x : ℤ) : toTwist (x : ZMod (twistGoodHeadPeriod d h)) =
      (x : ZMod d) := map_intCast toTwist x
  change (if (-16 : ZMod d) *
      (4 * (toTwist (a : ZMod (twistGoodHeadPeriod d h))) ^ 3 +
        27 * (toTwist (b : ZMod (twistGoodHeadPeriod d h))) ^ 2) ≠ 0 then
      formalHeadResidueWeight h (toHead (a : ZMod (twistGoodHeadPeriod d h)))
        (toHead (b : ZMod (twistGoodHeadPeriod d h))) else 0) = _
  simp only [htwist, hhead, ← hdisc]
  exact if_congr (not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd
    (-16 * (4 * a ^ 3 + 27 * b ^ 2)) d)) rfl rfl

theorem twistGoodHeadResidueWeight_intCast_coefficient (d h : ℕ) (a b : ℤ) :
    twistGoodHeadResidueWeight d h (a : ZMod (twistGoodHeadPeriod d h))
      (b : ZMod (twistGoodHeadPeriod d h)) =
      if ¬ (d : ℤ) ∣ -16 * (4 * a ^ 3 + 27 * b ^ 2) then
        (formalCoefficient0 a b h : ℂ) / ((h.divisors.card : ℝ) : ℂ)
      else 0 := by
  rw [twistGoodHeadResidueWeight_intCast, formalHeadResidueWeight_intCast]

theorem twistGoodHeadPolynomialBlock_eq_periodic (a b : ℤ) (d N : ℕ)
    (α : ℕ → ℂ) {h : ℕ} (hh : 0 < h) (R : Finset ℕ)
    (hR : ∀ r ∈ R, h.Coprime r) :
    (if ¬ (d : ℤ) ∣ -16 * (4 * a ^ 3 + 27 * b ^ 2) then
      formalHeadPolynomialBlock a b N α h R else 0) =
      (((h.divisors.card : ℝ) : ℂ) / (Real.sqrt h : ℂ)) *
        twistGoodHeadResidueWeight d h (a : ZMod (twistGoodHeadPeriod d h))
          (b : ZMod (twistGoodHeadPeriod d h)) *
            ∑ r ∈ R, firstSquarefreeCoefficient N α h r *
              (formalCoefficientModel a b r : ℂ) / (Real.sqrt r : ℂ) := by
  rw [twistGoodHeadResidueWeight_intCast]
  by_cases hg : ¬ (d : ℤ) ∣ -16 * (4 * a ^ 3 + 27 * b ^ 2)
  · rw [if_pos hg, if_pos hg]
    exact formalHeadPolynomialBlock_eq_periodic a b N α hh R hR
  · simp only [if_neg hg, mul_zero, zero_mul]

noncomputable def twistGoodHeadAverage (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ)
    (d N : ℕ) (α : ℕ → ℂ) (h : ℕ) (R : Finset ℕ) : ℂ :=
  (∑' n : ℤ × ℤ, w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
    (if ¬ (d : ℤ) ∣ -16 * (4 * n.1 ^ 3 + 27 * n.2 ^ 2) then
      formalHeadPolynomialBlock n.1 n.2 N α h R else 0)) / ((A * B : ℝ) : ℂ)

theorem twistGoodHeadAverage_eq_periodic (w : 𝓢(ℝ × ℝ, ℂ)) (A B : ℝ)
    (d N : ℕ) (α : ℕ → ℂ) {h : ℕ} (hh : 0 < h) (R : Finset ℕ)
    (hR : ∀ r ∈ R, h.Coprime r) :
    twistGoodHeadAverage w A B d N α h R =
      (((h.divisors.card : ℝ) : ℂ) / (Real.sqrt h : ℂ)) *
        ((∑' n : ℤ × ℤ,
          twistGoodHeadResidueWeight d h (n.1 : ZMod (twistGoodHeadPeriod d h))
            (n.2 : ZMod (twistGoodHeadPeriod d h)) *
              w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
                ∑ r ∈ R, firstSquarefreeCoefficient N α h r *
                  (formalCoefficientModel n.1 n.2 r : ℂ) / (Real.sqrt r : ℂ)) /
                    ((A * B : ℝ) : ℂ)) := by
  have he (n : ℤ × ℤ) :
      w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
          (if ¬ (d : ℤ) ∣ -16 * (4 * n.1 ^ 3 + 27 * n.2 ^ 2) then
            formalHeadPolynomialBlock n.1 n.2 N α h R else 0) =
        (((h.divisors.card : ℝ) : ℂ) / (Real.sqrt h : ℂ)) *
          (twistGoodHeadResidueWeight d h (n.1 : ZMod (twistGoodHeadPeriod d h))
            (n.2 : ZMod (twistGoodHeadPeriod d h)) *
              w ((n.1 : ℝ) / A, (n.2 : ℝ) / B) *
                ∑ r ∈ R, firstSquarefreeCoefficient N α h r *
                  (formalCoefficientModel n.1 n.2 r : ℂ) / (Real.sqrt r : ℂ)) := by
    rw [twistGoodHeadPolynomialBlock_eq_periodic n.1 n.2 d N α hh R hR]
    ring
  unfold twistGoodHeadAverage
  simp_rw [he]
  rw [tsum_mul_left]
  ring

#print axioms twistGoodHeadPeriod
#print axioms twistGoodHeadPeriod_pos
#print axioms twistGoodHeadPeriod_neZero
#print axioms twistGoodHeadResidueWeight
#print axioms twistGoodHeadResidueWeight_norm_le_one
#print axioms twistGoodHeadResidueWeight_intCast
#print axioms twistGoodHeadResidueWeight_intCast_coefficient
#print axioms twistGoodHeadPolynomialBlock_eq_periodic
#print axioms twistGoodHeadAverage
#print axioms twistGoodHeadAverage_eq_periodic

end EllipticFirstMoment
