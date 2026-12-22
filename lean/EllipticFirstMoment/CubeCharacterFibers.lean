import EllipticFirstMoment.ConductorFiberGrowth
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.Factorization.Induction

/-! # The multiplicity of the actual cubic character map

Odd prime-power unit groups are cyclic. At powers of two the cube map is
bijective. CRT therefore gives at most `3^ω(q)` solutions in each fiber.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical

noncomputable def powerRootsEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (d : ℕ) : {x : G // x ^ d = 1} ≃ {y : H // y ^ d = 1} where
  toFun x := ⟨e x, by rw [← map_pow, x.2, map_one]⟩
  invFun y := ⟨e.symm y, by rw [← map_pow, y.2, map_one]⟩
  left_inv x := by apply Subtype.ext; exact e.symm_apply_apply x
  right_inv y := by apply Subtype.ext; exact e.apply_symm_apply y

noncomputable def powerRootsProdEquiv {G H : Type*} [Group G] [Group H] (d : ℕ) :
    {x : G × H // x ^ d = 1} ≃ ({x : G // x ^ d = 1} × {y : H // y ^ d = 1}) where
  toFun x := (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), Prod.ext x.1.2 x.2.2⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by ext <;> rfl

theorem power_roots_card_mul {m n : ℕ} (hc : m.Coprime n) (d : ℕ) :
    Nat.card {x : (ZMod (m * n))ˣ // x ^ d = 1} =
      Nat.card {x : (ZMod m)ˣ // x ^ d = 1} * Nat.card {x : (ZMod n)ˣ // x ^ d = 1} := by
  let e := (Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans .prodUnits
  rw [Nat.card_congr (powerRootsEquiv e d), Nat.card_congr (powerRootsProdEquiv d), Nat.card_prod]

theorem cube_roots_two_pow_card (a : ℕ) :
    Nat.card {x : (ZMod (2 ^ a))ˣ // x ^ 3 = 1} = 1 := by
  have hcop : (Nat.card (ZMod (2 ^ a))ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    cases a with
    | zero => norm_num
    | succ a =>
        rw [Nat.totient_prime_pow_succ Nat.prime_two]
        simpa using (show Nat.Coprime 2 3 by decide).pow_left a
  have hi := hcop.pow_left_bijective.injective
  letI : Unique {x : (ZMod (2 ^ a))ˣ // x ^ 3 = 1} := {
    default := ⟨1, by simp⟩
    uniq := fun x => Subtype.ext (hi (x.2.trans (one_pow 3).symm)) }
  simp

theorem cube_roots_odd_prime_pow_card_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ℕ) :
    Nat.card {x : (ZMod (p ^ a))ˣ // x ^ 3 = 1} ≤ 3 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
    (IsCyclic.card_pow_eq_one_le (α := (ZMod (p ^ a))ˣ) (by decide : 0 < 3))

theorem units_cube_roots_card_le (q : ℕ) (hq : q ≠ 0) :
    Nat.card {x : (ZMod q)ˣ // x ^ 3 = 1} ≤ 3 ^ q.primeFactors.card := by
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun n => n ≠ 0 →
      Nat.card {x : (ZMod n)ˣ // x ^ 3 = 1} ≤ 3 ^ n.primeFactors.card) ?_ ?_ ?_ ?_ q hq
  · intro p a hp ha hn
    by_cases hp2 : p = 2
    · subst p
      rw [cube_roots_two_pow_card]
      exact one_le_pow₀ (by decide : (1 : ℕ) ≤ 3)
    · calc
        _ ≤ 3 := cube_roots_odd_prime_pow_card_le hp hp2 a
        _ = _ := by rw [Nat.primeFactors_prime_pow ha.ne' hp]; simp
  · intro hz
    exact (hz rfl).elim
  · intro h1
    simpa using (cube_roots_two_pow_card 0).le
  · intro a b ha hb hc ihA ihB hab
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      apply Finset.disjoint_left.mpr
      intro p hpa hpb
      have hd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
      rw [hc.gcd_eq_one] at hd
      exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one hd
    rw [power_roots_card_mul hc,
      Nat.primeFactors_mul ha0 hb0, Finset.card_union_of_disjoint hdisj, pow_add]
    exact Nat.mul_le_mul (ihA ha0) (ihB hb0)

theorem dirichlet_cube_roots_card_le {q : ℕ} [NeZero q] :
    Nat.card {χ : DirichletCharacter ℂ q // χ ^ 3 = 1} ≤ 3 ^ q.primeFactors.card := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  let e := (DirichletCharacter.mulEquiv_units ℂ q).some
  rw [Nat.card_congr (powerRootsEquiv e 3)]
  exact units_cube_roots_card_le q (NeZero.ne q)

/-- Every nonempty fiber of a power map injects into its kernel by
translation by one chosen element of that fiber. -/
theorem power_fiber_card_le_roots {G : Type*} [CommGroup G] [Finite G]
    (s : Finset G) (d : ℕ) (y : G) :
    (s.filter (fun x => x ^ d = y)).card ≤ Nat.card {x : G // x ^ d = 1} := by
  classical
  letI := Fintype.ofFinite G
  let S := s.filter (fun x => x ^ d = y)
  rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · change S.card ≤ _
    rw [hS, Finset.card_empty]
    exact Nat.zero_le _
  have h₀ : x₀ ^ d = y := (Finset.mem_filter.mp hx₀).2
  let F : S → {x : G // x ^ d = 1} := fun x =>
    ⟨x.1 * x₀⁻¹, by
      rw [mul_pow, inv_pow, (Finset.mem_filter.mp x.2).2, h₀, mul_inv_cancel]⟩
  have hi : Function.Injective F := by
    intro x z he
    apply Subtype.ext
    have hval : x.1 * x₀⁻¹ = z.1 * x₀⁻¹ := congrArg Subtype.val he
    exact mul_right_cancel hval
  have hcard := Fintype.card_le_of_injective F hi
  simpa only [Fintype.card_coe, Nat.card_eq_fintype_card] using hcard

theorem inverse_cube_twist_fiber_card_le {q : ℕ} [NeZero q]
    (s : Finset (DirichletCharacter ℂ q)) (ξ ρ : DirichletCharacter ℂ q) :
    (s.filter (fun χ => χ⁻¹ ^ 3 * ξ = ρ)).card ≤ 3 ^ q.primeFactors.card := by
  have he (χ : DirichletCharacter ℂ q) :
      χ⁻¹ ^ 3 * ξ = ρ ↔ χ ^ 3 = (ρ * ξ⁻¹)⁻¹ := by
    rw [inv_pow, ← eq_mul_inv_iff_mul_eq, inv_eq_iff_eq_inv]
  simp_rw [he]
  exact (power_fiber_card_le_roots s 3 _).trans dirichlet_cube_roots_card_le

/-- The same multiplicity holds after the actual change of level to the
least common multiple used by the Mellin character. -/
theorem lifted_inverse_cube_twist_fiber_card_le {q ℓ : ℕ} [NeZero q] [NeZero ℓ]
    (hq : q ∣ ℓ) (s : Finset (DirichletCharacter ℂ q))
    (ξ ρ : DirichletCharacter ℂ ℓ) :
    (s.filter (fun χ => (DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ = ρ)).card ≤
      3 ^ q.primeFactors.card := by
  let S := s.filter (fun χ => (DirichletCharacter.changeLevel hq χ)⁻¹ ^ 3 * ξ = ρ)
  rcases S.eq_empty_or_nonempty with hS | ⟨χ₀, hχ₀⟩
  · change S.card ≤ _
    rw [hS, Finset.card_empty]
    exact Nat.zero_le _
  have hsub : S ⊆ s.filter (fun χ => χ⁻¹ ^ 3 * 1 = χ₀⁻¹ ^ 3) := by
    intro χ hχ
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hχ).1, ?_⟩
    rw [mul_one]
    apply DirichletCharacter.changeLevel_injective hq
    simp only [map_pow, map_inv]
    exact mul_right_cancel
      ((Finset.mem_filter.mp hχ).2.trans (Finset.mem_filter.mp hχ₀).2.symm)
  exact (Finset.card_le_card hsub).trans (inverse_cube_twist_fiber_card_le s 1 (χ₀⁻¹ ^ 3))

theorem inverse_cube_twist_fiber_subpolynomial {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (s : Finset (DirichletCharacter ℂ q)) (ξ ρ : DirichletCharacter ℂ q),
      ((s.filter (fun χ => χ⁻¹ ^ 3 * ξ = ρ)).card : ℝ) ≤ C * (q : ℝ) ^ η := by
  obtain ⟨C, hC, hb⟩ := card_divisors_pow_subpolynomial 2 hη
  refine ⟨C, hC, ?_⟩
  intro q hq s ξ ρ
  have hp : 3 ^ q.primeFactors.card ≤ q.divisors.card ^ 2 := by
    calc
      _ ≤ 4 ^ q.primeFactors.card := Nat.pow_le_pow_left (by decide : 3 ≤ 4) _
      _ = (2 ^ q.primeFactors.card) ^ 2 := by
        rw [← pow_mul, mul_comm q.primeFactors.card 2, pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_left (by
        simpa only [Finset.card_powerset] using
          primeFactors_powerset_card_le_divisors (NeZero.ne q)) 2
  have hf := (inverse_cube_twist_fiber_card_le s ξ ρ).trans hp
  calc
    _ ≤ (q.divisors.card : ℝ) ^ 2 := by exact_mod_cast hf
    _ ≤ _ := hb q (Nat.pos_of_ne_zero (NeZero.ne q))

#print axioms dirichlet_cube_roots_card_le
#print axioms lifted_inverse_cube_twist_fiber_card_le
#print axioms inverse_cube_twist_fiber_subpolynomial

end EllipticFirstMoment
