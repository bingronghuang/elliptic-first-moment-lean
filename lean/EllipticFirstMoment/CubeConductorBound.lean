import EllipticFirstMoment.CubeCharacterFibers
import EllipticFirstMoment.CRTDirichlet
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Conductor loss under cubing a Dirichlet character

The reduction kernel from units modulo `p^a` to units modulo `p^b`
has order `p^(a-b)` when `1 ≤ b ≤ a`. Cubing is bijective on this
kernel for `p ≠ 3`. For `p = 3`, cyclicity and subgroup cardinalities
identify the next reduction kernel with the cube image of the preceding
one. Thus the exceptional floor at exponent two is proved explicitly.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped Classical

theorem primePower_unitsMap_ker_card {p a b : ℕ} (hp : p.Prime)
    (hb : 0 < b) (hba : b ≤ a) :
    Nat.card (ZMod.unitsMap (pow_dvd_pow p hba)).ker = p ^ (a - b) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcard (k : ℕ) (hk : 0 < k) :
      Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hk]
  have hc := Subgroup.card_ker_mul_card_of_surjective
    (ZMod.unitsMap_surjective (pow_dvd_pow p hba))
  rw [hcard b hb, hcard a (hb.trans_le hba)] at hc
  have hpos : 0 < p ^ (b - 1) * (p - 1) :=
    Nat.mul_pos (pow_pos hp.pos (b - 1)) (Nat.sub_pos_of_lt hp.one_lt)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    _ = p ^ (a - 1) * (p - 1) := hc
    _ = p ^ (a - b) * (p ^ (b - 1) * (p - 1)) := by
      rw [← mul_assoc, ← pow_add, show a - b + (b - 1) = a - 1 by omega]

theorem subgroup_cubeRoot_of_coprime_card {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (hcop : (Nat.card H).Coprime 3) (x : G) (hx : x ∈ H) :
    ∃ y : G, y ∈ H ∧ y ^ 3 = x := by
  obtain ⟨y, hy⟩ := hcop.pow_left_bijective.surjective (⟨x, hx⟩ : H)
  exact ⟨y.val, y.property, congrArg Subtype.val hy⟩

/-- In a finite cyclic group, the cubic image of a subgroup of order
three times the order of `K` is exactly `K`. -/
theorem cyclic_subgroup_cubeRoot_of_card {G : Type*} [CommGroup G] [Finite G]
    [IsCyclic G] (H K : Subgroup G) (hcard : Nat.card H = 3 * Nat.card K)
    (x : G) (hx : x ∈ K) : ∃ y : G, y ∈ H ∧ y ^ 3 = x := by
  let L : Subgroup G := ((powMonoidHom 3 : H →* H).range).map H.subtype
  have hL : Nat.card L = Nat.card K := by
    dsimp only [L]
    rw [Subgroup.card_subtype, IsCyclic.card_powMonoidHom_range, hcard,
      Nat.gcd_eq_right (dvd_mul_right 3 (Nat.card K))]
    omega
  have he : L = K := IsCyclic.subgroup_eq_iff_card_eq.mpr hL
  have hxL : x ∈ L := he.symm ▸ hx
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hxL
  obtain ⟨z, hz⟩ := hy
  refine ⟨z.val, z.property, ?_⟩
  exact (congrArg (fun u : H => u.val) hz).trans hyx

theorem primePower_kernel_cubeRoot {p a b : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hb : 0 < b) (hba : b ≤ a) (x : (ZMod (p ^ a))ˣ)
    (hx : x ∈ (ZMod.unitsMap (pow_dvd_pow p hba)).ker) :
    ∃ y : (ZMod (p ^ a))ˣ,
      y ∈ (ZMod.unitsMap (pow_dvd_pow p hba)).ker ∧ y ^ 3 = x := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcop : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr
    (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
  apply subgroup_cubeRoot_of_coprime_card _ _ x hx
  rw [primePower_unitsMap_ker_card hp hb hba]
  exact hcop.pow_left (a - b)

theorem twoPower_kernel_cubeRoot {a b : ℕ} (hba : b ≤ a)
    (x : (ZMod (2 ^ a))ˣ) (hx : x ∈ (ZMod.unitsMap (pow_dvd_pow 2 hba)).ker) :
    ∃ y : (ZMod (2 ^ a))ˣ,
      y ∈ (ZMod.unitsMap (pow_dvd_pow 2 hba)).ker ∧ y ^ 3 = x := by
  have hcop : (Nat.card (ZMod (2 ^ a))ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    cases a with
    | zero => norm_num
    | succ a =>
        rw [Nat.totient_prime_pow_succ Nat.prime_two]
        simpa using (show Nat.Coprime 2 3 by decide).pow_left a
  exact subgroup_cubeRoot_of_coprime_card _
    (hcop.of_dvd_left (Subgroup.card_subgroup_dvd_card _)) x hx

/-- This is the genuine exceptional-prime step. The hypothesis `b > 0`
is essential: the cube map can kill characters of conductor nine. -/
theorem threePower_kernel_cubeRoot {a b : ℕ} (hb : 0 < b) (hba : b + 1 ≤ a)
    (x : (ZMod (3 ^ a))ˣ)
    (hx : x ∈ (ZMod.unitsMap (pow_dvd_pow 3 hba)).ker) :
    ∃ y : (ZMod (3 ^ a))ˣ,
      y ∈ (ZMod.unitsMap (pow_dvd_pow 3 (by omega : b ≤ a))).ker ∧ y ^ 3 = x := by
  haveI := ZMod.isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) a
  apply cyclic_subgroup_cubeRoot_of_card
    (ZMod.unitsMap (pow_dvd_pow 3 (by omega : b ≤ a))).ker
    (ZMod.unitsMap (pow_dvd_pow 3 hba)).ker _ x hx
  rw [primePower_unitsMap_ker_card Nat.prime_three hb (by omega : b ≤ a),
    primePower_unitsMap_ker_card Nat.prime_three (by omega : 0 < b + 1) hba]
  rw [show a - b = (a - (b + 1)) + 1 by omega, pow_succ]
  exact mul_comm _ _

/-- The character-theoretic transfer from actual kernel cube roots.
The preceding lemmas supply the roots for every local case below. -/
theorem factorsThrough_of_kernel_cubeRoots {q d e : ℕ} [NeZero q]
    (hd : d ∣ q) (he : e ∣ q) (χ : DirichletCharacter ℂ q)
    (hroot : ∀ x : (ZMod q)ˣ, x ∈ (ZMod.unitsMap he).ker →
      ∃ y : (ZMod q)ˣ, y ∈ (ZMod.unitsMap hd).ker ∧ y ^ 3 = x)
    (hχ : (χ ^ 3).FactorsThrough d) : χ.FactorsThrough e := by
  apply (factorsThrough_iff_ker_unitsMap he).mpr
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hroot x hx
  have hyχ := (factorsThrough_iff_ker_unitsMap hd).mp hχ hy
  rw [MonoidHom.mem_ker] at hyχ ⊢
  have hv : χ (y : ZMod q) ^ 3 = 1 := by
    simpa only [MulChar.coe_toUnitHom, Units.val_one, MulChar.pow_apply_coe] using
      congrArg (fun u : ℂˣ => (u : ℂ)) hyχ
  apply Units.ext
  simp only [MulChar.coe_toUnitHom, Units.val_one]
  rw [← hyx, Units.val_pow_eq_pow_val, map_pow]
  exact hv

theorem primePower_factorsThrough_of_cube {p a b : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hb : 0 < b) (hba : b ≤ a) (χ : DirichletCharacter ℂ (p ^ a))
    (hχ : (χ ^ 3).FactorsThrough (p ^ b)) : χ.FactorsThrough (p ^ b) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  exact factorsThrough_of_kernel_cubeRoots (pow_dvd_pow p hba) (pow_dvd_pow p hba) χ
    (primePower_kernel_cubeRoot hp hp3 hb hba) hχ

theorem twoPower_factorsThrough_of_cube {a b : ℕ} (hba : b ≤ a)
    (χ : DirichletCharacter ℂ (2 ^ a)) (hχ : (χ ^ 3).FactorsThrough (2 ^ b)) :
    χ.FactorsThrough (2 ^ b) :=
  factorsThrough_of_kernel_cubeRoots (pow_dvd_pow 2 hba) (pow_dvd_pow 2 hba) χ
    (twoPower_kernel_cubeRoot hba) hχ

theorem threePower_factorsThrough_of_cube {a b : ℕ} (hb : 0 < b) (hba : b + 1 ≤ a)
    (χ : DirichletCharacter ℂ (3 ^ a)) (hχ : (χ ^ 3).FactorsThrough (3 ^ b)) :
    χ.FactorsThrough (3 ^ (b + 1)) :=
  factorsThrough_of_kernel_cubeRoots (pow_dvd_pow 3 (by omega : b ≤ a))
    (pow_dvd_pow 3 hba) χ (threePower_kernel_cubeRoot hb hba) hχ

theorem primePower_conductor_eq_pow_factorization {p a : ℕ} (hp : p.Prime)
    (χ : DirichletCharacter ℂ (p ^ a)) :
    χ.conductor = p ^ χ.conductor.factorization p := by
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
  rw [hb, hp.factorization_pow, Finsupp.single_eq_same]

theorem primePower_conductor_factorization_le {p a : ℕ} (hp : p.Prime)
    (χ : DirichletCharacter ℂ (p ^ a)) : χ.conductor.factorization p ≤ a := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have h := (Nat.factorization_le_iff_dvd χ.conductor_ne_zero
    (pow_ne_zero a hp.ne_zero)).mpr χ.conductor_dvd_level p
  simpa only [hp.factorization_pow, Finsupp.single_eq_same] using h

theorem twoPower_conductor_cube_eq {a : ℕ} (χ : DirichletCharacter ℂ (2 ^ a)) :
    (χ ^ 3).conductor = χ.conductor := by
  apply Nat.dvd_antisymm (χ.conductor_pow_dvd 3)
  obtain ⟨b, hb, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (χ ^ 3).conductor_dvd_level
  have hcube : (χ ^ 3).FactorsThrough (2 ^ b) := by
    rw [← he]
    exact (χ ^ 3).factorsThrough_conductor
  rw [he]
  exact conductor_dvd_of_mem_conductorSet χ (twoPower_factorsThrough_of_cube hb χ hcube)

theorem primePower_conductor_factorization_le_cube {p a : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (χ : DirichletCharacter ℂ (p ^ a)) :
    χ.conductor.factorization p ≤ max 1 ((χ ^ 3).conductor.factorization p) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let b := (χ ^ 3).conductor.factorization p
  by_cases ha : a ≤ max 1 b
  · exact (primePower_conductor_factorization_le hp χ).trans ha
  have hba : max 1 b ≤ a := by omega
  have hc : (χ ^ 3).FactorsThrough (p ^ max 1 b) :=
    (χ ^ 3).factorsThrough_conductor.mono (χ ^ 3)
      (by rw [primePower_conductor_eq_pow_factorization hp]; exact pow_dvd_pow p (le_max_right 1 b))
      (pow_dvd_pow p hba)
  have hχ := primePower_factorsThrough_of_cube hp hp3 (by omega : 0 < max 1 b) hba χ hc
  have hd := conductor_dvd_of_mem_conductorSet χ hχ
  have hfac := (Nat.factorization_le_iff_dvd χ.conductor_ne_zero
    (pow_ne_zero (max 1 b) hp.ne_zero)).mpr hd p
  simpa only [hp.factorization_pow, Finsupp.single_eq_same] using hfac

theorem threePower_conductor_factorization_le_cube {a : ℕ}
    (χ : DirichletCharacter ℂ (3 ^ a)) :
    χ.conductor.factorization 3 ≤ max 2 ((χ ^ 3).conductor.factorization 3 + 1) := by
  let b := (χ ^ 3).conductor.factorization 3
  by_cases ha : a ≤ max 2 (b + 1)
  · exact (primePower_conductor_factorization_le Nat.prime_three χ).trans ha
  have hba : max 1 b + 1 ≤ a := by omega
  have hc : (χ ^ 3).FactorsThrough (3 ^ max 1 b) :=
    (χ ^ 3).factorsThrough_conductor.mono (χ ^ 3)
      (by rw [primePower_conductor_eq_pow_factorization Nat.prime_three]
          exact pow_dvd_pow 3 (le_max_right 1 b))
      (pow_dvd_pow 3 (by omega : max 1 b ≤ a))
  have hχ := threePower_factorsThrough_of_cube (by omega : 0 < max 1 b) hba χ hc
  have hd := conductor_dvd_of_mem_conductorSet χ hχ
  have hfac := (Nat.factorization_le_iff_dvd χ.conductor_ne_zero
    (pow_ne_zero (max 1 b + 1) (by decide : (3 : ℕ) ≠ 0))).mpr hd 3
  simp only [Nat.prime_three.factorization_pow, Finsupp.single_eq_same] at hfac
  omega

theorem crtLeftChar_cube {m n : ℕ} [NeZero m] [NeZero n]
    (hc : m.Coprime n) (χ : DirichletCharacter ℂ (m * n)) :
    crtLeftChar hc (χ ^ 3) = (crtLeftChar hc χ) ^ 3 := by
  apply MulChar.ext
  intro x
  change (χ ^ 3) ((ZMod.chineseRemainder hc).symm ((x : ZMod m), 1)) =
    ((crtLeftChar hc χ) ^ 3) (x : ZMod m)
  rw [MulChar.pow_apply' χ (by decide : (3 : ℕ) ≠ 0), MulChar.pow_apply_coe]
  rfl

theorem conductor_factorization_crtLeft {m n : ℕ} [NeZero m] [NeZero n]
    (hc : m.Coprime n) (χ : DirichletCharacter ℂ (m * n)) {p : ℕ} (hpn : ¬ p ∣ n) :
    χ.conductor.factorization p = (crtLeftChar hc χ).conductor.factorization p := by
  have hright : ¬ p ∣ (crtRightChar hc χ).conductor :=
    fun h => hpn (h.trans (crtRightChar hc χ).conductor_dvd_level)
  rw [dirichlet_conductor_crt hc χ,
    Nat.factorization_mul (crtLeftChar hc χ).conductor_ne_zero
      (crtRightChar hc χ).conductor_ne_zero,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hright, add_zero]

/-- The actual CRT local character simultaneously retains the `p`-parts
of the conductor of the character and of its cube. -/
theorem exists_primePower_character_conductor_exponents {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (p : ℕ) (hp : p.Prime) :
    ∃ ψ : DirichletCharacter ℂ (p ^ q.factorization p),
      ψ.conductor.factorization p = χ.conductor.factorization p ∧
      (ψ ^ 3).conductor.factorization p = (χ ^ 3).conductor.factorization p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let a := q.factorization p
  let n := q / p ^ a
  have hn : n ≠ 0 := (Nat.ordCompl_pos p (NeZero.ne q)).ne'
  haveI : NeZero n := ⟨hn⟩
  have hq : p ^ a * n = q := Nat.ordProj_mul_ordCompl_eq_self q p
  have hc : (p ^ a).Coprime n := (Nat.coprime_ordCompl hp (NeZero.ne q)).pow_left a
  have hpn : ¬ p ∣ n := hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp (NeZero.ne q))
  let χ' : DirichletCharacter ℂ (p ^ a * n) := changeLevel (dvd_of_eq hq.symm) χ
  have hcon : χ'.conductor = χ.conductor := by
    dsimp only [χ']
    rw [conductor_changeLevel]
  have hcube : (χ' ^ 3).conductor = (χ ^ 3).conductor := by
    dsimp only [χ']
    rw [← map_pow, conductor_changeLevel]
  refine ⟨crtLeftChar hc χ', ?_, ?_⟩
  · exact (conductor_factorization_crtLeft hc χ' hpn).symm.trans
      (congrArg (fun v : ℕ => v.factorization p) hcon)
  · rw [← crtLeftChar_cube hc χ']
    exact (conductor_factorization_crtLeft hc (χ' ^ 3) hpn).symm.trans
      (congrArg (fun v : ℕ => v.factorization p) hcube)

theorem conductor_factorization_two_cube_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    χ.conductor.factorization 2 = (χ ^ 3).conductor.factorization 2 := by
  obtain ⟨ψ, hψ, hψ3⟩ := exists_primePower_character_conductor_exponents χ 2 Nat.prime_two
  calc
    _ = ψ.conductor.factorization 2 := hψ.symm
    _ = (ψ ^ 3).conductor.factorization 2 := by rw [twoPower_conductor_cube_eq]
    _ = _ := hψ3

theorem conductor_factorization_le_cube_of_ne_three {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    χ.conductor.factorization p ≤ max 1 ((χ ^ 3).conductor.factorization p) := by
  obtain ⟨ψ, hψ, hψ3⟩ := exists_primePower_character_conductor_exponents χ p hp
  have h := primePower_conductor_factorization_le_cube hp hp3 ψ
  simpa only [hψ, hψ3] using h

theorem conductor_factorization_three_le_cube {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    χ.conductor.factorization 3 ≤ max 2 ((χ ^ 3).conductor.factorization 3 + 1) := by
  obtain ⟨ψ, hψ, hψ3⟩ := exists_primePower_character_conductor_exponents χ 3 Nat.prime_three
  have h := threePower_conductor_factorization_le_cube ψ
  simpa only [hψ, hψ3] using h

#print axioms primePower_unitsMap_ker_card
#print axioms threePower_kernel_cubeRoot
#print axioms twoPower_conductor_cube_eq
#print axioms primePower_conductor_factorization_le_cube
#print axioms threePower_conductor_factorization_le_cube
#print axioms exists_primePower_character_conductor_exponents
#print axioms conductor_factorization_two_cube_eq
#print axioms conductor_factorization_le_cube_of_ne_three
#print axioms conductor_factorization_three_le_cube

end EllipticFirstMoment
