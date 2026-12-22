import EllipticFirstMoment.RawGcdBranches
import EllipticFirstMoment.SignedPeriodicCoefficient
import EllipticFirstMoment.MultiplicativeFourierInversion
import Mathlib.Data.ZMod.Units

set_option autoImplicit false

/-!
# The actual periodic two-character branch

For c'=c/gcd(c,d₀), the divisor e=gcd(u,c') and the signed quotient
z=u/e give a unit modulo m=c'/e. The scaled period d₀em is divisible
by c, so replacing z by its residue representative does not change the
original periodic Fourier sample. This identifies the original sample
with the finite unit transform before applying Fourier inversion.

The coefficients use inverse character indices, so the reconstruction
has positive characters ξ(z)ψ(r). Their L1 cost is bounded by the genuine
sqrt(gcd(c,|k|)), for signed u,k,r and including m=1.

Development source outside batch 008; awaiting successful compilation.
-/

namespace EllipticFirstMoment

open scoped BigOperators

theorem raw_periodic_reduced_period_pos (c d0 : ℕ) [NeZero c] :
    0 < c / c.gcd d0 :=
  Nat.div_pos (Nat.gcd_le_left d0 (NeZero.pos c))
    (Nat.gcd_pos_of_pos_left d0 (NeZero.pos c))

/-- Positivity, exact reconstruction, and the unit condition all follow
from the actual gcd with the positive period. -/
theorem raw_periodic_gcd_parameters (p : ℕ) (hp : 0 < p) (u : ℤ) :
    let e := Int.gcd u (p : ℤ)
    0 < e ∧ e ∣ p ∧ 0 < p / e ∧
      (e : ℤ) * (u / (e : ℤ)) = u ∧
      (u / (e : ℤ)).natAbs.Coprime (p / e) := by
  dsimp only
  let e := Int.gcd u (p : ℤ)
  have hepos : 0 < e := by
    simpa only [e, Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_pos_of_pos_right u.natAbs hp
  have he : e ∣ p := by
    simpa only [e, Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_dvd_right u.natAbs p
  have hmpos : 0 < p / e := Nat.div_pos (Nat.le_of_dvd hp he) hepos
  have hrecon : (e : ℤ) * (u / (e : ℤ)) = u := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left u (p : ℤ))
  have hcop : (u / (e : ℤ)).natAbs.Coprime (p / e) := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hg := Int.gcd_ediv_gcd_ediv_gcd (i := u) (j := (p : ℤ)) hepos
    simpa only [e, ← Int.natCast_ediv, Int.gcd_def, Int.natAbs_natCast] using hg
  exact ⟨hepos, he, hmpos, hrecon, hcop⟩

/-- The exact scaled period needed to lift residues modulo c'/e back
to the original modulus c. -/
theorem raw_periodic_scaled_period_dvd (c d0 e : ℕ)
    (he : e ∣ c / c.gcd d0) :
    c ∣ (d0 * e) * ((c / c.gcd d0) / e) := by
  refine ⟨d0 / c.gcd d0, ?_⟩
  calc
    _ = d0 * (e * ((c / c.gcd d0) / e)) := Nat.mul_assoc _ _ _
    _ = d0 * (c / c.gcd d0) := by rw [Nat.mul_div_cancel' he]
    _ = (c.gcd d0 * (d0 / c.gcd d0)) * (c / c.gcd d0) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right c d0)]
    _ = (c.gcd d0 * (c / c.gcd d0)) * (d0 / c.gcd d0) := by ac_rfl
    _ = c * (d0 / c.gcd d0) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left c d0)]

/-- A signed integer and the canonical representative of its residue
give the same scaled point modulo c when c divides the scaled period. -/
theorem raw_scaled_int_residue {c m L : ℕ} [NeZero m]
    (hperiod : c ∣ L * m) (z : ℤ) :
    (L : ZMod c) * ((z : ZMod m).val : ZMod c) =
      (L : ZMod c) * (z : ZMod c) := by
  have hmod : (m : ℤ) ∣ z - ((z : ZMod m).val : ℤ) :=
    Int.dvd_self_sub_of_emod_eq (ZMod.val_intCast z).symm
  have hc : (c : ℤ) ∣ (L : ℤ) * (m : ℤ) := by
    exact_mod_cast hperiod
  have hscaled := hc.trans (mul_dvd_mul_left (L : ℤ) hmod)
  have heq := (ZMod.intCast_eq_intCast_iff_dvd_sub
    ((L : ℤ) * ((z : ZMod m).val : ℤ)) ((L : ℤ) * z) c).mpr
      (by simpa only [mul_sub] using hscaled)
  simpa only [Int.cast_mul, Int.cast_natCast] using heq

/-- Identification with the existing sampled transform uses the scaled
residue lemma; a canonical representative is not assumed equal to z. -/
theorem raw_signed_sampled_periodic_fourier_eq {c m : ℕ} [NeZero c] [NeZero m]
    (G : ZMod c → ZMod c → ℂ) (L : ℕ) (k z r : ℤ)
    (hperiod : c ∣ L * m) (hz : IsCoprime z (m : ℤ))
    (hr : IsCoprime r (c : ℤ)) :
    signedSampledPeriodicFourier (m := m) G L k
        (ZMod.unitOfIsCoprime z hz, ZMod.unitOfIsCoprime r hr) =
      normalizedPeriodicFourier G
        (((L : ZMod c) * (z : ZMod c)) * (r : ZMod c)⁻¹)
        ((k : ZMod c) * (r : ZMod c)⁻¹) := by
  simp only [signedSampledPeriodicFourier, ← ZMod.inv_coe_unit,
    ZMod.coe_unitOfIsCoprime]
  rw [raw_scaled_int_residue hperiod z]

/-- The positive two-character expansion of the original signed sample.
The period, gcd branch, quotient, and both unit conditions are derived. -/
theorem raw_periodic_character_expansion {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (d0 : ℕ) (u k r : ℤ)
    (hr : r.natAbs.Coprime c) :
    let p := c / c.gcd d0
    let e := Int.gcd u (p : ℤ)
    let m := p / e
    let z := u / (e : ℤ)
    letI : NeZero m :=
      ⟨(raw_periodic_gcd_parameters p (raw_periodic_reduced_period_pos c d0) u).2.2.1.ne'⟩
    normalizedPeriodicFourier G
        (((d0 : ZMod c) * (u : ZMod c)) * (r : ZMod c)⁻¹)
        ((k : ZMod c) * (r : ZMod c)⁻¹) =
      ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (d0 * e) k)
          (ξ⁻¹, ψ⁻¹) * ξ (z : ZMod m) * ψ (r : ZMod c) := by
  dsimp only
  let p := c / c.gcd d0
  let e := Int.gcd u (p : ℤ)
  let m := p / e
  let z := u / (e : ℤ)
  obtain ⟨hepos, he, hmpos, hrecon, hz⟩ :=
    raw_periodic_gcd_parameters p (raw_periodic_reduced_period_pos c d0) u
  letI : NeZero m := ⟨hmpos.ne'⟩
  have hzC : IsCoprime z (m : ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa only [z, m, e, Int.gcd_def, Int.natAbs_natCast] using hz.gcd_eq_one
  have hrC : IsCoprime r (c : ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa only [Int.gcd_def, Int.natAbs_natCast] using hr.gcd_eq_one
  have hperiod : c ∣ (d0 * e) * m := raw_periodic_scaled_period_dvd c d0 e he
  have heval := raw_signed_sampled_periodic_fourier_eq
    G (d0 * e) k z r hperiod hzC hrC
  have hzprod : (e : ZMod c) * (z : ZMod c) = (u : ZMod c) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (fun t : ℤ => (t : ZMod c)) hrecon
  have hscaled : ((d0 * e : ℕ) : ZMod c) * (z : ZMod c) =
      (d0 : ZMod c) * (u : ZMod c) := by
    rw [Nat.cast_mul, mul_assoc, hzprod]
  rw [hscaled] at heval
  have hexp := unitFourierCoeff_positive_expansion
    (signedSampledPeriodicFourier (m := m) G (d0 * e) k)
    (ZMod.unitOfIsCoprime z hzC) (ZMod.unitOfIsCoprime r hrC)
  rw [heval] at hexp
  simpa only [ZMod.coe_unitOfIsCoprime] using hexp

/-- Inverting both coefficient indices preserves the original L1 bound,
including the actual signed-frequency gcd. -/
theorem raw_periodic_character_coeff_l1 {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (d0 : ℕ) (u k : ℤ) :
    let p := c / c.gcd d0
    let e := Int.gcd u (p : ℤ)
    let m := p / e
    letI : NeZero m :=
      ⟨(raw_periodic_gcd_parameters p (raw_periodic_reduced_period_pos c d0) u).2.2.1.ne'⟩
    (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
      ‖unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (d0 * e) k)
        (ξ⁻¹, ψ⁻¹)‖) ≤ Real.sqrt (c.gcd k.natAbs) := by
  dsimp only
  let p := c / c.gcd d0
  let e := Int.gcd u (p : ℤ)
  let m := p / e
  obtain ⟨hepos, he, hmpos, hrecon, hz⟩ :=
    raw_periodic_gcd_parameters p (raw_periodic_reduced_period_pos c d0) u
  letI : NeZero m := ⟨hmpos.ne'⟩
  have hb := signed_periodic_character_coeff_l1_le (q := c) (m := m)
    G hG d0 e k he rfl
  have hi := (unitFourierCoeff_inverse_l1
    (signedSampledPeriodicFourier (m := m) G (d0 * e) k)).trans_le hb
  simpa only [Fintype.sum_prod_type, Prod.inv_mk] using hi

/-- The actual d₀ from the cubic gcd branch, with the expansion and its
matching coefficient bound in the same positive-character convention. -/
theorem raw_cubic_periodic_character_branch {c : ℕ} [NeZero c]
    (G : ZMod c → ZMod c → ℂ) (hG : ∀ a b, ‖G a b‖ ≤ 1)
    (d : ℕ) (u k r : ℤ) (hr : r.natAbs.Coprime c) :
    let d0 := cubeDivisorRoot d
    let p := c / c.gcd d0
    let e := Int.gcd u (p : ℤ)
    let m := p / e
    let z := u / (e : ℤ)
    letI : NeZero m :=
      ⟨(raw_periodic_gcd_parameters p (raw_periodic_reduced_period_pos c d0) u).2.2.1.ne'⟩
    normalizedPeriodicFourier G
        (((d0 : ZMod c) * (u : ZMod c)) * (r : ZMod c)⁻¹)
        ((k : ZMod c) * (r : ZMod c)⁻¹) =
      (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (d0 * e) k)
          (ξ⁻¹, ψ⁻¹) * ξ (z : ZMod m) * ψ (r : ZMod c)) ∧
    (∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
      ‖unitFourierCoeff (signedSampledPeriodicFourier (m := m) G (d0 * e) k)
        (ξ⁻¹, ψ⁻¹)‖) ≤ Real.sqrt (c.gcd k.natAbs) := by
  constructor
  · exact raw_periodic_character_expansion G (cubeDivisorRoot d) u k r hr
  · exact raw_periodic_character_coeff_l1 G hG (cubeDivisorRoot d) u k

#print axioms raw_periodic_reduced_period_pos
#print axioms raw_periodic_gcd_parameters
#print axioms raw_periodic_scaled_period_dvd
#print axioms raw_scaled_int_residue
#print axioms raw_signed_sampled_periodic_fourier_eq
#print axioms raw_periodic_character_expansion
#print axioms raw_periodic_character_coeff_l1
#print axioms raw_cubic_periodic_character_branch

end EllipticFirstMoment
