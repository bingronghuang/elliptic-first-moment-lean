import EllipticFirstMoment.SmallPrimeCongruence

/-!
# Primitive short equations allow at most one small-prime division

For an integral target of a coordinate change with scaling p^e, the
classical formulas c4' = c4/p^(4e), c6' = c6/p^(6e) give the explicit
divisibility conditions below. We prove the manuscript's e ≤ 1 conclusion
from these conditions. Existence of a local minimal model is not assumed
to include this exponent bound.
-/

namespace EllipticFirstMoment.SmallPrime

def PrimitiveAt (p : ℕ) (a b : ℤ) : Prop :=
  ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)

def IntegralScaledInvariants (p : ℕ) (a b : ℤ) (e : ℕ) : Prop :=
  (p : ℤ) ^ (4 * e) ∣ 48 * a ∧ (p : ℤ) ^ (6 * e) ∣ 864 * b

theorem two_invariant_divisibility {a b : ℤ}
    (ha : (2 : ℤ) ^ 8 ∣ 48 * a) (hb : (2 : ℤ) ^ 12 ∣ 864 * b) :
    (2 : ℤ) ^ 4 ∣ a ∧ (2 : ℤ) ^ 7 ∣ b := by
  norm_num at ha hb ⊢
  omega

theorem three_invariant_divisibility {a b : ℤ}
    (ha : (3 : ℤ) ^ 8 ∣ 48 * a) (hb : (3 : ℤ) ^ 12 ∣ 864 * b) :
    (3 : ℤ) ^ 7 ∣ a ∧ (3 : ℤ) ^ 9 ∣ b := by
  norm_num at ha hb ⊢
  omega

theorem scalingExponent_le_one {p e : ℕ} (hp : p = 2 ∨ p = 3) {a b : ℤ}
    (hprim : PrimitiveAt p a b) (hint : IntegralScaledInvariants p a b e) : e ≤ 1 := by
  by_contra he
  have he2 : 2 ≤ e := by omega
  have ha : (p : ℤ) ^ 8 ∣ 48 * a :=
    (pow_dvd_pow (p : ℤ) (show 8 ≤ 4 * e by omega)).trans hint.1
  have hb : (p : ℤ) ^ 12 ∣ 864 * b :=
    (pow_dvd_pow (p : ℤ) (show 12 ≤ 6 * e by omega)).trans hint.2
  apply hprim
  rcases hp with rfl | rfl
  · have h := two_invariant_divisibility ha hb
    exact ⟨h.1, (pow_dvd_pow (2 : ℤ) (by decide : 6 ≤ 7)).trans h.2⟩
  · have h := three_invariant_divisibility ha hb
    exact ⟨(pow_dvd_pow (3 : ℤ) (by decide : 4 ≤ 7)).trans h.1,
      (pow_dvd_pow (3 : ℤ) (by decide : 6 ≤ 9)).trans h.2⟩

/-- After one successful division no further positive integral scaling
exponent is possible; minimality follows once the classical existence and
composition of local coordinate changes have been instantiated. -/
theorem no_further_scaling_after_division {p e : ℕ} (hp : p = 2 ∨ p = 3) {a b : ℤ}
    (hprim : PrimitiveAt p a b) (hint : IntegralScaledInvariants p a b (1 + e)) : e = 0 := by
  have h := scalingExponent_le_one hp hprim hint
  omega

theorem primitiveAt_congr {p : ℕ} {a b a' b' : ℤ}
    (ha : a ≡ a' [ZMOD (p : ℤ) ^ 7]) (hb : b ≡ b' [ZMOD (p : ℤ) ^ 7]) :
    PrimitiveAt p a b ↔ PrimitiveAt p a' b' := by
  have hdiv {k : ℕ} (hk : k ≤ 7) {x y : ℤ} (hxy : x ≡ y [ZMOD (p : ℤ) ^ 7]) :
      (p : ℤ) ^ k ∣ x ↔ (p : ℤ) ^ k ∣ y := by
    have h := hxy.of_dvd (pow_dvd_pow (p : ℤ) hk)
    constructor
    · intro hx
      exact Int.modEq_zero_iff_dvd.mp (h.symm.trans hx.modEq_zero_int)
    · intro hy
      exact Int.modEq_zero_iff_dvd.mp (h.trans hy.modEq_zero_int)
  simp only [PrimitiveAt, hdiv (by decide : 4 ≤ 7) ha, hdiv (by decide : 6 ≤ 7) hb]

/-- Every residue class modulo a nonzero m has a nonsingular short-equation
lift. Only the three lifts b, b+m, b+2m are needed for this existence proof. -/
theorem nonsingular_lift {m : ℤ} (hm : m ≠ 0) (a b : ℤ) :
    ∃ b' : ℤ, b' ≡ b [ZMOD m] ∧ 4 * a ^ 3 + 27 * b' ^ 2 ≠ 0 := by
  by_cases h0 : 4 * a ^ 3 + 27 * b ^ 2 = 0
  · by_cases h1 : 4 * a ^ 3 + 27 * (b + m) ^ 2 = 0
    · refine ⟨b + 2 * m, ?_, ?_⟩
      · apply Int.modEq_of_dvd
        use -2
        ring
      · intro h2
        have hs : 0 < m ^ 2 := sq_pos_of_ne_zero hm
        nlinarith
    · refine ⟨b + m, ?_, h1⟩
      apply Int.modEq_of_dvd
      use -1
      ring
  · exact ⟨b, Int.ModEq.refl b, h0⟩

#print axioms two_invariant_divisibility
#print axioms three_invariant_divisibility
#print axioms scalingExponent_le_one
#print axioms no_further_scaling_after_division
#print axioms primitiveAt_congr
#print axioms nonsingular_lift

end EllipticFirstMoment.SmallPrime
