import EllipticFirstMoment.ResidueFibers
import Mathlib.RingTheory.ZMod.UnitsCyclic

namespace EllipticFirstMoment

theorem natCard_pow_fiber_le {G : Type*} [CommGroup G] [IsCyclic G] [Finite G]
    (d : ℕ) (hd : 0 < d) (z : G) : Nat.card {x : G // x ^ d = z} ≤ d := by
  let f : G →* G := powMonoidHom d
  by_cases hex : ∃ a : G, a ^ d = z
  · obtain ⟨a, ha⟩ := hex
    have heq : {x : G | x ^ d = z} = f ⁻¹' {f a} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        f, powMonoidHom_apply, ha]
    calc
      Nat.card {x : G // x ^ d = z} = Nat.card (f ⁻¹' {f a}) := by rw [← heq]; rfl
      _ = Nat.card f.ker := Nat.card_congr (f.fiberEquivKer a)
      _ = (Nat.card G).gcd d := IsCyclic.card_powMonoidHom_ker G d
      _ ≤ d := Nat.gcd_le_right _ hd
  · let : IsEmpty {x : G // x ^ d = z} := ⟨fun x => hex ⟨x.val, x.property⟩⟩
    simp

/-- A unit has at most two square roots when the actual unit group is cyclic. -/
theorem natCard_sq_eq_unit_le {R : Type*} [CommRing R] [Finite R] [IsCyclic Rˣ]
    (c : R) (hc : IsUnit c) : Nat.card {x : R // x ^ 2 = c} ≤ 2 := by
  let hx (x : {x : R // x ^ 2 = c}) : IsUnit x.val :=
    (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (by rw [x.property]; exact hc)
  let f : {x : R // x ^ 2 = c} → {u : Rˣ // u ^ 2 = hc.unit} := fun x =>
    ⟨(hx x).unit, by
      apply Units.ext
      simpa only [pow_two, Units.val_mul, IsUnit.unit_spec] using x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hu := congrArg (fun v : Rˣ => (v : R)) (congrArg Subtype.val h)
    simpa only [f, IsUnit.unit_spec] using hu
  exact (Nat.card_le_card_of_injective f hf).trans
    (natCard_pow_fiber_le 2 (by decide) hc.unit)

/-- The nondegenerate local root count at the actual modulus `p^2`. -/
theorem natCard_primeSquare_roots_le_two (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (a : ZMod (p ^ 2)) (ha : IsUnit a) :
    Nat.card {b : ZMod (p ^ 2) // 4 * a ^ 3 + 27 * b ^ 2 = 0} ≤ 2 := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : IsCyclic (ZMod (p ^ 2))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp (by omega) 2
  have h2 : IsUnit (2 : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp (by decide : 0 < 2)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2 : ℕ)) (by omega : 2 < p))
  have h3 : IsUnit (3 : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 3) hp (by decide : 0 < 2)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (3 : ℕ)) hp3)
  have h4 : IsUnit (4 : ZMod (p ^ 2)) := by
    convert h2.pow 2 using 1; norm_num
  have h27 : IsUnit (27 : ZMod (p ^ 2)) := by
    convert h3.pow 3 using 1; norm_num
  let c : ZMod (p ^ 2) := -(4 * a ^ 3) * ((h27.unit⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))
  have hc : IsUnit c := ((h4.mul (ha.pow 3)).neg).mul (h27.unit⁻¹).isUnit
  have hroot (b : ZMod (p ^ 2)) (hb : 4 * a ^ 3 + 27 * b ^ 2 = 0) : b ^ 2 = c := by
    have heq : 27 * b ^ 2 = -(4 * a ^ 3) :=
      eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using hb)
    have hinv : (27 : ZMod (p ^ 2)) *
        ((h27.unit⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = 1 :=
      Units.mul_inv_of_eq h27.unit_spec
    calc
      b ^ 2 = b ^ 2 * ((27 : ZMod (p ^ 2)) *
          ((h27.unit⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))) := by rw [hinv, mul_one]
      _ = (27 * b ^ 2) * ((h27.unit⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) := by ring
      _ = c := by rw [heq]
  let f : {b : ZMod (p ^ 2) // 4 * a ^ 3 + 27 * b ^ 2 = 0} →
      {b : ZMod (p ^ 2) // b ^ 2 = c} := fun b => ⟨b.val, hroot b.val b.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    simpa only [f] using congrArg Subtype.val h
  exact (Nat.card_le_card_of_injective f hf).trans
    (natCard_sq_eq_unit_le c hc)

theorem natCard_primeSquare_roots_int_le_two (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    Nat.card {b : ZMod (p ^ 2) // 4 * (a : ZMod (p ^ 2)) ^ 3 + 27 * b ^ 2 = 0} ≤ 2 := by
  apply natCard_primeSquare_roots_le_two p hp hp3
  apply (ZMod.isUnit_intCast_iff_isCoprime a (p ^ 2)).mpr
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hpa : ¬ p ∣ a.natAbs := by
    intro h
    apply ha
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using h
  have hcop : (p ^ 2).Coprime a.natAbs := (hp.coprime_iff_not_dvd.mpr hpa).pow_left 2
  simpa only [Int.gcd_def, Int.natAbs_natCast] using hcop.gcd_eq_one

/-- If `p` divides `a`, every root is a multiple of `p`, and there are at most `p` roots. -/
theorem natCard_primeSquare_roots_int_le_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (a : ℤ) (ha : (p : ℤ) ∣ a) :
    Nat.card {b : ZMod (p ^ 2) // 4 * (a : ZMod (p ^ 2)) ^ 3 + 27 * b ^ 2 = 0} ≤ p := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpzero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have haCube : (a : ZMod (p ^ 2)) ^ 3 = 0 := by
    obtain ⟨k, hk⟩ := ha
    rw [hk, Int.cast_mul, Int.cast_natCast, mul_pow]
    have hpCube : (p : ZMod (p ^ 2)) ^ 3 = 0 := by
      calc
        _ = (p : ZMod (p ^ 2)) ^ 2 * (p : ZMod (p ^ 2)) := by ring
        _ = 0 := by rw [hpzero, zero_mul]
    rw [hpCube, zero_mul]
  have h3 : IsUnit (3 : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 3) hp (by decide : 0 < 2)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (3 : ℕ)) hp3)
  have h27 : IsUnit (27 : ZMod (p ^ 2)) := by
    convert h3.pow 3 using 1; norm_num
  have hroot (b : ZMod (p ^ 2))
      (hb : 4 * (a : ZMod (p ^ 2)) ^ 3 + 27 * b ^ 2 = 0) : (p : ZMod (p ^ 2)) * b = 0 := by
    have hbzero : b ^ 2 = 0 := by
      apply h27.mul_left_cancel
      simpa only [haCube, mul_zero, zero_add] using hb
    have hdiv : p ^ 2 ∣ b.val ^ 2 :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using hbzero)
    have hpdiv : p ∣ b.val := hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv)
    have hmul : p ^ 2 ∣ p * b.val := by
      obtain ⟨k, hk⟩ := hpdiv
      rw [hk]
      exact ⟨k, by ring⟩
    have hz := (ZMod.natCast_eq_zero_iff (p * b.val) (p ^ 2)).mpr hmul
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hz
  let f : {b : ZMod (p ^ 2) // 4 * (a : ZMod (p ^ 2)) ^ 3 + 27 * b ^ 2 = 0} →
      {b : ZMod (p ^ 2) // (p : ZMod (p ^ 2)) * b = 0} :=
    fun b => ⟨b.val, hroot b.val b.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    simpa only [f] using congrArg Subtype.val h
  have hc := (Nat.card_le_card_of_injective f hf).trans (natCard_mul_fiber_le (p ^ 2) p 0)
  have hg : (p ^ 2).gcd p = p := by
    calc
      (p ^ 2).gcd p = (p * p).gcd (p * 1) := by rw [pow_two, mul_one]
      _ = p * p.gcd 1 := Nat.gcd_mul_left p p 1
      _ = p := by simp
  rwa [hg] at hc

end EllipticFirstMoment
