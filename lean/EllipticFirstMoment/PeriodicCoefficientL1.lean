import EllipticFirstMoment.ResidueFibers
import EllipticFirstMoment.MultiplicativeParseval
import EllipticFirstMoment.Transfer

/-! The exact normalized Fourier L1 bound `raw:fourier-l1`, including
the injectivity and gcd fiber counting of the actual residue maps. -/

namespace EllipticFirstMoment

open scoped BigOperators

variable {q m : ℕ} [NeZero q] [NeZero m]

def periodicSampleMap (L k : ℕ) (x : (ZMod m)ˣ × (ZMod q)ˣ) : ZMod q × ZMod q :=
  (((L : ZMod q) * ((x.1 : ZMod m).val : ZMod q)) * (x.2⁻¹ : (ZMod q)ˣ),
    (k : ZMod q) * (x.2⁻¹ : (ZMod q)ˣ))

noncomputable def sampledPeriodicFourier (G : ZMod q → ZMod q → ℂ) (L k : ℕ)
    (x : (ZMod m)ˣ × (ZMod q)ˣ) : ℂ :=
  normalizedPeriodicFourier G (periodicSampleMap L k x).1 (periodicSampleMap L k x).2

theorem sampledPeriodicFourier_mass_le (G : ZMod q → ZMod q → ℂ)
    (hG : ∀ a b, ‖G a b‖ ≤ 1) (d0 e k : ℕ)
    (he : e ∣ q / q.gcd d0) (hm : m = (q / q.gcd d0) / e) :
    (∑ x : (ZMod m)ˣ × (ZMod q)ˣ, ‖sampledPeriodicFourier G (d0 * e) k x‖ ^ 2) ≤
      (q.gcd k : ℝ) := by
  classical
  let f := periodicSampleMap (m := m) (q := q) (d0 * e) k
  let value : ZMod q × ZMod q → ℝ := fun z => ‖normalizedPeriodicFourier G z.1 z.2‖ ^ 2
  have hfiber (z : ZMod q × ZMod q) :
      (((Finset.univ : Finset ((ZMod m)ˣ × (ZMod q)ˣ)).filter
        (fun x => f x = z)).card : ℝ) ≤ (q.gcd k : ℝ) := by
    have hnat := natCard_paper_sample_fiber_le q k d0 e m he hm z
    have heq : ((Finset.univ : Finset ((ZMod m)ˣ × (ZMod q)ˣ)).filter
        (fun x => f x = z)).card = Nat.card {x : (ZMod m)ˣ × (ZMod q)ˣ // f x = z} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [heq]
    have hnat' : Nat.card {x : (ZMod m)ˣ × (ZMod q)ˣ // f x = z} ≤ q.gcd k := hnat
    exact_mod_cast hnat'
  have hsum := sum_comp_le_of_fiber_card_le Finset.univ Finset.univ f value
    (q.gcd k : ℝ) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => sq_nonneg _) (fun z _ => hfiber z)
  have hmass : (∑ z : ZMod q × ZMod q, value z) ≤ 1 := by
    simpa only [Fintype.sum_prod_type, value] using normalizedPeriodicFourier_mass_le_one G hG
  exact hsum.trans ((mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)).trans_eq (mul_one _))

/-- Full `raw:fourier-l1`: the character coefficient L1 cost of the
sampled c-periodic Fourier transform is at most sqrt(gcd(k,c)). -/
theorem periodic_character_coeff_l1_le (G : ZMod q → ZMod q → ℂ)
    (hG : ∀ a b, ‖G a b‖ ≤ 1) (d0 e k : ℕ)
    (he : e ∣ q / q.gcd d0) (hm : m = (q / q.gcd d0) / e) :
    (∑ χ : DirichletCharacter ℂ m × DirichletCharacter ℂ q,
      ‖unitFourierCoeff (sampledPeriodicFourier G (d0 * e) k) χ‖) ≤
      Real.sqrt (q.gcd k) :=
  unitFourierCoeff_l1_le_sqrt _ _ (sampledPeriodicFourier_mass_le G hG d0 e k he hm)

end EllipticFirstMoment
