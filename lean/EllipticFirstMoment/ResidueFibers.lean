import EllipticFirstMoment.CharacterMoment

/-! The gcd fiber bound for `r ↦ k/r mod c` in `raw:fourier-l1`.
All maps in this file act on the actual residue ring and its unit group. -/

namespace EllipticFirstMoment

variable (q : ℕ) [NeZero q] (k : ℕ)

theorem natCard_mul_fiber_le (z : ZMod q) :
    Nat.card {x : ZMod q // (k : ZMod q) * x = z} ≤ q.gcd k := by
  let f : ZMod q →+ ZMod q := nsmulAddMonoidHom k
  by_cases hex : ∃ x : ZMod q, (k : ZMod q) * x = z
  · obtain ⟨a, ha⟩ := hex
    have heq : {x : ZMod q | (k : ZMod q) * x = z} =
        f ⁻¹' {f a} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        f, nsmulAddMonoidHom_apply, nsmul_eq_mul, ha]
    calc
      _ = Nat.card (f ⁻¹' {f a}) := by rw [← heq]; rfl
      _ = Nat.card f.ker := Nat.card_congr (f.fiberEquivKer a)
      _ = q.gcd k := by
        rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]
      _ ≤ _ := le_rfl
  · have hempty : IsEmpty {x : ZMod q // (k : ZMod q) * x = z} :=
      ⟨fun x => hex ⟨x.val, x.property⟩⟩
    let := hempty
    simp

/-- The paper only ranges over units r. Inversion and inclusion into all
residues cannot increase the full linear-congruence fiber. -/
theorem natCard_unitInverse_mul_fiber_le (z : ZMod q) :
    Nat.card {r : (ZMod q)ˣ // (k : ZMod q) * (r⁻¹ : (ZMod q)ˣ) = z} ≤
      q.gcd k := by
  let f : {r : (ZMod q)ˣ // (k : ZMod q) * (r⁻¹ : (ZMod q)ˣ) = z} →
      {x : ZMod q // (k : ZMod q) * x = z} :=
    fun r => ⟨((r.val⁻¹ : (ZMod q)ˣ) : ZMod q), r.property⟩
  apply (Nat.card_le_card_of_injective f ?_).trans (natCard_mul_fiber_le q k z)
  intro r s h
  apply Subtype.ext
  apply inv_injective
  apply Units.val_injective
  exact congrArg Subtype.val h

/-- An injective first coordinate for each fixed r leaves at most gcd(q,k)
preimages in the two-coordinate sampling map. The first-coordinate map is
arbitrary here so that its separate modular injectivity proof remains visible. -/
theorem natCard_sample_fiber_le {α : Type*} [Finite α]
    (f : α → (ZMod q)ˣ → ZMod q)
    (hf : ∀ r, Function.Injective (fun a => f a r)) (z : ZMod q × ZMod q) :
    Nat.card {x : α × (ZMod q)ˣ //
      (f x.1 x.2, (k : ZMod q) * (x.2⁻¹ : (ZMod q)ˣ)) = z} ≤ q.gcd k := by
  let F : {x : α × (ZMod q)ˣ //
      (f x.1 x.2, (k : ZMod q) * (x.2⁻¹ : (ZMod q)ˣ)) = z} →
      {r : (ZMod q)ˣ // (k : ZMod q) * (r⁻¹ : (ZMod q)ˣ) = z.2} :=
    fun x => ⟨x.val.2, congrArg Prod.snd x.property⟩
  apply (Nat.card_le_card_of_injective F ?_).trans
    (natCard_unitInverse_mul_fiber_le q k z.2)
  intro x y h
  have hr : x.val.2 = y.val.2 := congrArg Subtype.val h
  apply Subtype.ext
  apply Prod.ext _ hr
  apply hf x.val.2
  have hx := congrArg Prod.fst x.property
  have hy := congrArg Prod.fst y.property
  dsimp only at hx hy
  rw [← hr] at hy
  exact hx.trans hy.symm

/-- Multiplication by L embeds residues modulo q/gcd(q,L) into residues
modulo q, using canonical integer representatives. -/
theorem scaledResidue_injective (L m : ℕ) [NeZero m]
    (hm : m = q / q.gcd L) :
    Function.Injective (fun x : ZMod m => (L : ZMod q) * (x.val : ZMod q)) := by
  intro x y h
  have hh : L * x.val ≡ L * y.val [MOD q] :=
    (ZMod.natCast_eq_natCast_iff _ _ q).mp (by simpa only [Nat.cast_mul] using h)
  have hmod : x.val ≡ y.val [MOD m] := by
    simpa only [← hm] using hh.cancel_left_div_gcd (NeZero.pos q)
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_natCast_iff x.val y.val m).mpr hmod

theorem scaledUnitResidue_injective (L m : ℕ) [NeZero m]
    (hm : m = q / q.gcd L) (r : (ZMod q)ˣ) :
    Function.Injective (fun x : (ZMod m)ˣ =>
      ((L : ZMod q) * ((x : ZMod m).val : ZMod q)) * (r⁻¹ : (ZMod q)ˣ)) := by
  intro x y h
  apply Units.val_injective
  apply scaledResidue_injective q L m hm
  have hc := congrArg (fun t : ZMod q => t * (r : ZMod q)) h
  simpa only [mul_assoc, Units.inv_mul, mul_one] using hc

/-- The joint residue map occurring in the periodic Fourier sampling has
the claimed gcd fiber bound, with its first-coordinate injectivity proved. -/
theorem natCard_scaled_sample_fiber_le (L m : ℕ) [NeZero m]
    (hm : m = q / q.gcd L) (z : ZMod q × ZMod q) :
    Nat.card {x : (ZMod m)ˣ × (ZMod q)ˣ //
      (((L : ZMod q) * ((x.1 : ZMod m).val : ZMod q)) * (x.2⁻¹ : (ZMod q)ˣ),
        (k : ZMod q) * (x.2⁻¹ : (ZMod q)ˣ)) = z} ≤ q.gcd k :=
  natCard_sample_fiber_le q k _ (scaledUnitResidue_injective q L m hm) z

theorem gcd_mul_of_dvd_reduced_modulus (L e : ℕ) (he : e ∣ q / q.gcd L) :
    q.gcd (L * e) = q.gcd L * e := by
  let g := q.gcd L
  have hg : 0 < g := Nat.gcd_pos_of_pos_left L (NeZero.pos q)
  have hq : g * (q / g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q L)
  have hL : g * (L / g) = L := Nat.mul_div_cancel' (Nat.gcd_dvd_right q L)
  have hcop : (L / g).Coprime (q / g) := (Nat.coprime_div_gcd_div_gcd hg).symm
  calc
    _ = (g * (q / g)).gcd (g * ((L / g) * e)) := by
      rw [hq, ← mul_assoc, hL]
    _ = g * ((q / g).gcd ((L / g) * e)) := Nat.gcd_mul_left _ _ _
    _ = _ := by
      rw [Nat.gcd_comm (q / g), Nat.gcd_mul_of_coprime_of_dvd hcop he]

/-- The precise modulus c'/e in the paper equals the injective
multiplication modulus for L=d0*e. -/
theorem sampling_modulus (d0 e : ℕ) (he : e ∣ q / q.gcd d0) :
    q / q.gcd (d0 * e) = (q / q.gcd d0) / e := by
  rw [gcd_mul_of_dvd_reduced_modulus q d0 e he, Nat.div_div_eq_div_mul]

theorem natCard_paper_sample_fiber_le (d0 e m : ℕ) [NeZero m]
    (he : e ∣ q / q.gcd d0) (hm : m = (q / q.gcd d0) / e)
    (z : ZMod q × ZMod q) :
    Nat.card {x : (ZMod m)ˣ × (ZMod q)ˣ //
      ((((d0 * e : ℕ) : ZMod q) * ((x.1 : ZMod m).val : ZMod q)) *
          (x.2⁻¹ : (ZMod q)ˣ), (k : ZMod q) * (x.2⁻¹ : (ZMod q)ˣ)) = z} ≤
      q.gcd k :=
  natCard_scaled_sample_fiber_le q k (d0 * e) m
    (hm.trans (sampling_modulus q d0 e he).symm) z

end EllipticFirstMoment
