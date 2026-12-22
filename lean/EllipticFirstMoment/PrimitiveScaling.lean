import EllipticFirstMoment.PrimitiveTwist

/-!
Unique positive integral scaling to a primitive short model.  This is the
arithmetic decomposition used in `eq:scaling` and `bridge:raw-scale`.
No analytic or literature input is needed for this decomposition.
-/

namespace EllipticFirstMoment.ShortModel

theorem height_pos_of_discriminant_ne_zero (E : ShortModel)
    (hE : E.discriminant ≠ 0) : 0 < E.height := by
  by_contra h
  have hh : E.height = 0 := le_antisymm (le_of_not_gt h) E.height_nonneg
  have ha : E.a = 0 := abs_eq_zero.mp (le_antisymm (hh ▸ E.abs_a_le_height) (abs_nonneg _))
  have hb : E.b = 0 := abs_eq_zero.mp (le_antisymm (hh ▸ E.abs_b_le_height) (abs_nonneg _))
  exact hE (by simp [discriminant, ha, hb])

@[simp] theorem scale_one (E : ShortModel) : E.scale 1 = E := by
  ext <;> simp [scale]

theorem scale_scale (E : ShortModel) (u v : ℤ) :
    (E.scale u).scale v = E.scale (v * u) := by
  ext <;> simp only [scale] <;> ring

theorem scale_injective (v : ℤ) (hv : v ≠ 0) :
    Function.Injective (scale v) := by
  intro E F h
  ext
  · exact mul_left_cancel₀ (pow_ne_zero 4 hv) (congrArg ShortModel.a h)
  · exact mul_left_cancel₀ (pow_ne_zero 6 hv) (congrArg ShortModel.b h)

theorem exists_primitiveScaling (E : ShortModel) (hE : E.discriminant ≠ 0) :
    ∃ v : ℕ, 0 < v ∧ ∃ E₀ : ShortModel,
      E₀.Primitive ∧ E₀.discriminant ≠ 0 ∧ E = E₀.scale v := by
  classical
  suffices h : ∀ n : ℕ, ∀ E : ShortModel, E.height.toNat = n →
      E.discriminant ≠ 0 → ∃ v : ℕ, 0 < v ∧ ∃ E₀ : ShortModel,
        E₀.Primitive ∧ E₀.discriminant ≠ 0 ∧ E = E₀.scale v from
    h E.height.toNat E rfl hE
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hn hE
    by_cases hprim : E.Primitive
    · exact ⟨1, by omega, E, hprim, hE, by simp⟩
    · obtain ⟨p, hp, ha, hb⟩ : ∃ p : ℕ, p.Prime ∧
          (p : ℤ) ^ 4 ∣ E.a ∧ (p : ℤ) ^ 6 ∣ E.b := by
        have hh : ∃ p : ℕ, ∃ _ : p.Prime,
            (p : ℤ) ^ 4 ∣ E.a ∧ (p : ℤ) ^ 6 ∣ E.b := by
          simpa only [Primitive, not_forall, not_imp, not_not] using hprim
        obtain ⟨p, hp, ha, hb⟩ := hh
        exact ⟨p, hp, ha, hb⟩
      obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      let F : ShortModel := ⟨a, b⟩
      have hscale : E = F.scale p := ShortModel.ext ha hb
      have hF : F.discriminant ≠ 0 := by
        intro hz
        apply hE
        rw [hscale, discriminant_scale, hz, mul_zero]
      have hpos := F.height_pos_of_discriminant_ne_zero hF
      have hlt : F.height < E.height := by
        rw [hscale, height_scale]
        have hp' : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
        have hpow : (1 : ℤ) < (p : ℤ) ^ 12 := one_lt_pow₀ hp' (by decide)
        nlinarith
      have hsmall : F.height.toNat < n := by
        rw [← hn]
        exact (Int.toNat_lt_toNat (E.height_pos_of_discriminant_ne_zero hE)).mpr hlt
      obtain ⟨v, hv, E₀, hprim₀, hE₀, hscale₀⟩ := ih _ hsmall F rfl hF
      refine ⟨p * v, Nat.mul_pos hp.pos hv, E₀, hprim₀, hE₀, ?_⟩
      rw [hscale, hscale₀, scale_scale, Nat.cast_mul]

/-- If two positive coprime scalings of primitive models agree, both
scaling parameters are one. -/
theorem coprime_scaling_eq_one (E F : ShortModel)
    (hE : E.Primitive) (hF : F.Primitive) (v w : ℕ)
    (hvw : v.Coprime w) (h : E.scale v = F.scale w) : v = 1 ∧ w = 1 := by
  have one_side (A B : ShortModel) (hB : B.Primitive) (u t : ℕ)
      (hut : u.Coprime t) (heq : A.scale u = B.scale t) : u = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hpu
    have hpt : ¬ p ∣ t := by
      intro hpt
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hut hpu hpt)
    have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpu' : (p : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
    have hpt' : ¬ (p : ℤ) ∣ (t : ℤ) := fun h => hpt (Int.natCast_dvd_natCast.mp h)
    have ha : (p : ℤ) ^ 4 ∣ (t : ℤ) ^ 4 * B.a := by
      have heqa := congrArg ShortModel.a heq
      change (u : ℤ) ^ 4 * A.a = (t : ℤ) ^ 4 * B.a at heqa
      rw [← heqa]
      exact (pow_dvd_pow_of_dvd hpu' 4).mul_right _
    have hb : (p : ℤ) ^ 6 ∣ (t : ℤ) ^ 6 * B.b := by
      have heqb := congrArg ShortModel.b heq
      change (u : ℤ) ^ 6 * A.b = (t : ℤ) ^ 6 * B.b at heqb
      rw [← heqb]
      exact (pow_dvd_pow_of_dvd hpu' 6).mul_right _
    exact hB p hp
      ⟨hpz.pow_dvd_of_dvd_mul_left 4 (fun h => hpt' (hpz.dvd_of_dvd_pow h)) ha,
       hpz.pow_dvd_of_dvd_mul_left 6 (fun h => hpt' (hpz.dvd_of_dvd_pow h)) hb⟩
  exact ⟨one_side E F hF v w hvw h, one_side F E hE w v hvw.symm h.symm⟩

theorem primitiveScaling_unique (E F : ShortModel)
    (hE : E.Primitive) (hF : F.Primitive) (v w : ℕ)
    (hv : 0 < v) (_hw : 0 < w) (h : E.scale v = F.scale w) :
    v = w ∧ E = F := by
  let g := v.gcd w
  have hg : 0 < g := Nat.gcd_pos_of_pos_left w hv
  have hvd : g * (v / g) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v w)
  have hwd : g * (w / g) = w := Nat.mul_div_cancel' (Nat.gcd_dvd_right v w)
  have hsmall : E.scale ((v / g : ℕ) : ℤ) = F.scale ((w / g : ℕ) : ℤ) := by
    apply scale_injective g (by exact_mod_cast hg.ne')
    rw [scale_scale, scale_scale, ← Nat.cast_mul, ← Nat.cast_mul, hvd, hwd]
    exact h
  have hcop : (v / g).Coprime (w / g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨hv1, hw1⟩ := coprime_scaling_eq_one E F hE hF _ _ hcop hsmall
  have hvw : v = w := by
    have hv' : v = g := by simpa [hv1] using hvd.symm
    have hw' : w = g := by simpa [hw1] using hwd.symm
    exact hv'.trans hw'.symm
  refine ⟨hvw, ?_⟩
  apply scale_injective v (by exact_mod_cast hv.ne')
  simpa [hvw] using h

/-- The local primitivity condition used in the indicator kappa. -/
def PrimitiveAt (E : ShortModel) (p : ℕ) : Prop :=
  ¬ ((p : ℤ) ^ 4 ∣ E.a ∧ (p : ℤ) ^ 6 ∣ E.b)

def PrimitiveAtTwoThree (E : ShortModel) : Prop :=
  E.PrimitiveAt 2 ∧ E.PrimitiveAt 3

theorem not_dvd_scaling_of_primitiveAt (E : ShortModel) (p v : ℕ)
    (h : (E.scale v).PrimitiveAt p) : ¬ p ∣ v := by
  intro hpv
  have hpv' : (p : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr hpv
  exact h ⟨(pow_dvd_pow_of_dvd hpv' 4).mul_right E.a,
    (pow_dvd_pow_of_dvd hpv' 6).mul_right E.b⟩

theorem coprime_six_of_primitiveAtTwoThree (E : ShortModel) (v : ℕ)
    (h : (E.scale v).PrimitiveAtTwoThree) : v.Coprime 6 := by
  have h2 : v.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (E.not_dvd_scaling_of_primitiveAt 2 v h.1)).symm
  have h3 : v.Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr
      (E.not_dvd_scaling_of_primitiveAt 3 v h.2)).symm
  exact h2.mul_right h3

/-- The full arithmetic content of `bridge:raw-scale`, including coprimality
with six and uniqueness. Analytic coefficients are not involved. -/
theorem existsUnique_primitiveScaling_coprime_six (E : ShortModel)
    (hE : E.discriminant ≠ 0) (h23 : E.PrimitiveAtTwoThree) :
    ∃! z : ℕ × ShortModel, 0 < z.1 ∧ z.1.Coprime 6 ∧
      z.2.Primitive ∧ z.2.discriminant ≠ 0 ∧ E = z.2.scale z.1 := by
  obtain ⟨v, hv, E₀, hprim, hdisc, heq⟩ := E.exists_primitiveScaling hE
  refine ⟨(v, E₀), ⟨hv, ?_, hprim, hdisc, heq⟩, ?_⟩
  · exact E₀.coprime_six_of_primitiveAtTwoThree v (heq ▸ h23)
  · rintro ⟨w, F⟩ ⟨hw, _, hF, _, hFscale⟩
    obtain ⟨hvw, hEF⟩ := primitiveScaling_unique F E₀ hF hprim w v hw hv
      (hFscale.symm.trans heq)
    exact Prod.ext hvw hEF

/-- The chosen normalization is a concrete function on nonsingular integer
models. The choice is unique by `primitiveScaling_unique`. -/
noncomputable def primitiveScale (E : {E : ShortModel // E.discriminant ≠ 0}) : ℕ :=
  Classical.choose (E.val.exists_primitiveScaling E.property)

theorem primitiveScale_pos (E : {E : ShortModel // E.discriminant ≠ 0}) :
    0 < primitiveScale E :=
  (Classical.choose_spec (E.val.exists_primitiveScaling E.property)).1

noncomputable def primitiveModel (E : {E : ShortModel // E.discriminant ≠ 0}) :
    ShortModel :=
  Classical.choose (Classical.choose_spec
    (E.val.exists_primitiveScaling E.property)).2

theorem primitiveModel_spec (E : {E : ShortModel // E.discriminant ≠ 0}) :
    (primitiveModel E).Primitive ∧ (primitiveModel E).discriminant ≠ 0 ∧
      E.val = (primitiveModel E).scale (primitiveScale E) :=
  Classical.choose_spec (Classical.choose_spec
    (E.val.exists_primitiveScaling E.property)).2

theorem primitiveScale_coprime_six (E : {E : ShortModel // E.discriminant ≠ 0})
    (h23 : E.val.PrimitiveAtTwoThree) : (primitiveScale E).Coprime 6 :=
  (primitiveModel E).coprime_six_of_primitiveAtTwoThree _
    ((primitiveModel_spec E).2.2 ▸ h23)

end EllipticFirstMoment.ShortModel
