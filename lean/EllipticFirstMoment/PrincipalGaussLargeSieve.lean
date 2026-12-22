import EllipticFirstMoment.PrincipalGaussEpsilonBounds
import EllipticFirstMoment.PrincipalPrimitiveRange
import EllipticFirstMoment.RealDyadicLargeSieve
import EllipticFirstMoment.WeightedFiberCauchy

set_option autoImplicit false

/-! # The ordinary large sieve for actual principal Gauss outputs

The nonzero Gauss support supplies the conductor range. The actual
weighted primitive fibers are then applied before the large sieve.
Gallagher's classical ordinary large sieve remains the explicitly named
literature input. The final theorem allows arbitrary complex coefficients
dominated by the actual Gauss weight and proves the `K^(-1/8)` gain.
The polynomials in this file already have common primitive coefficients;
the displayed-modulus coprimality expansion is handled separately.
Draft pending compilation.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical

/-- The natural conductor cutoff is the floor of its actual real bound.
If the character set is nonempty, its positive conductor proves that the
floor is positive. Thus no extra lower bound on the real cutoff is needed. -/
theorem gallagher_ordinary_real_conductor_dyadic
    (hLS : GallagherOrdinaryLargeSieveInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ R P : ℝ, 0 < R → 0 < P →
      ∀ χs : Finset PrimitiveCharacterLabel,
      (∀ Δ ∈ χs, 0 < Δ.1 ∧ (Δ.1 : ℝ) ≤ R ∧ Δ.2.IsPrimitive) →
      ∀ s : Finset ℕ, (∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      ∀ z : ℂ, z.re = 1 / 2 →
      (∑ Δ ∈ χs, ‖dirichletPolynomial Δ.2 a s z‖ ^ 2) ≤
        C * (R ^ 2 + P) * A ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := gallagher_ordinary_real_dyadic hLS
  refine ⟨C, hC, ?_⟩
  intro R P hR hP χs hχs s hs a A hA ha z hz
  by_cases hempty : χs = ∅
  · subst χs
    simp only [Finset.sum_empty]
    positivity
  obtain ⟨Δ, hΔ⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hrange : IsPrimitiveCharacterRange ⌊R⌋₊ χs := by
    intro ω hω
    obtain ⟨hpos, hle, hprim⟩ := hχs ω hω
    exact ⟨hpos, (Nat.le_floor_iff hR.le).mpr hle, hprim⟩
  have hQ : 0 < ⌊R⌋₊ := (hrange Δ hΔ).1.trans_le (hrange Δ hΔ).2.1
  have hQR : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR.le
  have hsq : (⌊R⌋₊ : ℝ) ^ 2 ≤ R ^ 2 :=
    (sq_le_sq₀ (Nat.cast_nonneg _) hR.le).mpr hQR
  exact (hbound ⌊R⌋₊ hQ P hP χs hrange s hs a A hA ha z hz).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hsq le_rfl) hC.le) (sq_nonneg A))

/-- The weighted second moment for the actual primitive outputs. Neither
the conductor range nor a weighted-fiber bound is an assumed input. -/
theorem principalGaussFamily_primitive_second_moment
    (hLS : GallagherOrdinaryLargeSieveInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℕ) [NeZero c],
      16 ∣ c → 3 ∣ c → d ∣ c →
      ∀ (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
        (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
        (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2)
        (K P : ℝ), 0 < K → 0 < P →
      ∀ S : Finset (PrincipalGaussFamilyDatum c),
      (∀ x ∈ S, K < ((x.1 : ℕ) : ℝ) ∧ ((x.1 : ℕ) : ℝ) ≤ 2 * K) →
      (∀ x ∈ S, 2 ^ v x.1 * m x.1 = c * (x.1 : ℕ)) →
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1) →
      ∀ s : Finset ℕ, (∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      ∀ z : ℂ, z.re = 1 / 2 →
      (∑ x ∈ S, principalGaussFamilyWeight x *
        ‖dirichletPolynomial (principalGaussFamilyPrimitiveData neg v m hm ψ x).2 a s z‖ ^ 2) ≤
        C * ((c : ℝ) * K) ^ ε * K ^ (-1 / 4 : ℝ) *
          ((2 * (c : ℝ) * K) ^ 2 + P) * A ^ 2 := by
  obtain ⟨D, hD, hfiber⟩ := principalGaussFamilyWeight_epsilon_primitive_fiber hε
  obtain ⟨L, hL, hlarge⟩ := gallagher_ordinary_real_conductor_dyadic hLS
  refine ⟨D * L, mul_pos hD hL, ?_⟩
  intro c d _ hc16 hc3 hd ξ ψ neg v m _ hm K P hK hP S hinterval hmk hprincipal
    s hs a A hA ha z hz
  letI : DecidableEq PrimitiveCharacterLabel := Classical.decEq _
  let S₀ := S.filter (fun x => principalGaussFamilyWeight x ≠ 0)
  let output := principalGaussFamilyPrimitiveData neg v m hm ψ
  let B : ℝ := D * ((c : ℝ) * K) ^ ε * K ^ (-1 / 4 : ℝ)
  have hc2 : 2 ∣ c := dvd_trans (by norm_num : 2 ∣ 16) hc16
  have hcR : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hS₀ : S₀ ⊆ S := Finset.filter_subset _ _
  have hboundfiber (ω : PrimitiveCharacterLabel) (_hω : ω ∈ S₀.image output) :
      (∑ x ∈ S₀.filter (fun x => output x = ω), principalGaussFamilyWeight x) ≤ B := by
    refine hfiber c d hc2 hd ξ ψ neg v m hm K hK
      (S₀.filter (fun x => output x = ω)) ?_ ?_ ?_ ω ?_
    · intro x hx
      exact hinterval x (hS₀ (Finset.mem_filter.mp hx).1)
    · intro x hx
      exact hmk x (hS₀ (Finset.mem_filter.mp hx).1)
    · intro x hx
      exact hprincipal x (hS₀ (Finset.mem_filter.mp hx).1)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  have hgroup := weighted_sum_comp_le_fiber_bound S₀ output principalGaussFamilyWeight
    (fun ω => ‖dirichletPolynomial ω.2 a s z‖ ^ 2) B
    (fun _ _ => sq_nonneg _) hboundfiber
  have hrange : ∀ ω ∈ S₀.image output,
      0 < ω.1 ∧ (ω.1 : ℝ) ≤ 2 * (c : ℝ) * K ∧ ω.2.IsPrimitive := by
    intro ω hω
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hω
    obtain ⟨hxS, hxw⟩ := Finset.mem_filter.mp hx
    exact principalGaussFamilyPrimitiveData_range hc16 hc3 hd ξ ψ neg v m hm x
      (hmk x hxS) (hprincipal x hxS) hxw K (hinterval x hxS).2
  have hlarge' := hlarge (2 * (c : ℝ) * K) P (by positivity) hP
    (S₀.image output) hrange s hs a A hA ha z hz
  calc
    _ = ∑ x ∈ S₀, principalGaussFamilyWeight x *
        ‖dirichletPolynomial (output x).2 a s z‖ ^ 2 :=
      (principalGaussFamily_nonzero_filter_sum S
        (fun x => ‖dirichletPolynomial (output x).2 a s z‖ ^ 2)).symm
    _ ≤ B * ∑ ω ∈ S₀.image output, ‖dirichletPolynomial ω.2 a s z‖ ^ 2 := hgroup
    _ ≤ B * (L * ((2 * (c : ℝ) * K) ^ 2 + P) * A ^ 2) :=
      mul_le_mul_of_nonneg_left hlarge' hB
    _ = _ := by dsimp only [B]; ring

/-- A common primitive polynomial with its actual Gauss coefficients.
The bound is uniform in additional bounded complex factors. -/
theorem principalGaussFamily_primitive_first_moment
    (hLS : GallagherOrdinaryLargeSieveInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℕ) [NeZero c],
      16 ∣ c → 3 ∣ c → d ∣ c →
      ∀ (ξ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ c)
        (neg : Bool) (v m : ℕ+ → ℕ) [∀ k, NeZero (m k)]
        (hm : ∀ k, 8 * m k ∣ c * (k : ℕ) ^ 2)
        (K P : ℝ), 0 < K → 0 < P →
      ∀ S : Finset (PrincipalGaussFamilyDatum c),
      (∀ x ∈ S, K < ((x.1 : ℕ) : ℝ) ∧ ((x.1 : ℕ) : ℝ) ≤ 2 * K) →
      (∀ x ∈ S, 2 ^ v x.1 * m x.1 = c * (x.1 : ℕ)) →
      (∀ x ∈ S,
        (changeLevel (Nat.dvd_lcm_left (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) x.2.2)⁻¹ ^ 3 *
          changeLevel (Nat.dvd_lcm_right (c * (x.1 : ℕ) ^ 2 / x.2.1.val) d) ξ = 1) →
      ∀ s : Finset ℕ, (∀ n ∈ s, P < (n : ℝ) ∧ (n : ℝ) ≤ 2 * P) →
      ∀ a : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      ∀ z : ℂ, z.re = 1 / 2 →
      ∀ b : PrincipalGaussFamilyDatum c → ℂ,
      (∀ x ∈ S, ‖b x‖ ≤ principalGaussFamilyWeight x) →
      ‖∑ x ∈ S, b x *
        dirichletPolynomial (principalGaussFamilyPrimitiveData neg v m hm ψ x).2 a s z‖ ≤
        C * ((c : ℝ) * K) ^ ε * K ^ (-1 / 8 : ℝ) *
          Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A := by
  obtain ⟨D, hD, htotal⟩ := principalGaussFamilyWeight_epsilon_dyadic_sum hε
  obtain ⟨L, hL, hsecond⟩ := principalGaussFamily_primitive_second_moment hLS hε
  refine ⟨Real.sqrt (D * L), Real.sqrt_pos.mpr (mul_pos hD hL), ?_⟩
  intro c d _ hc16 hc3 hd ξ ψ neg v m _ hm K P hK hP S hinterval hmk hprincipal
    s hs a A hA ha z hz b hb
  let F := fun x => dirichletPolynomial
    (principalGaussFamilyPrimitiveData neg v m hm ψ x).2 a s z
  have hcs := norm_sum_sq_le_weight_sum_mul_sq_sum S principalGaussFamilyWeight b F
    (fun x _ => principalGaussFamilyWeight_nonneg x) hb
  have htotal' := htotal c d hd ξ K hK S hprincipal hinterval
  have hsecond' := hsecond c d hc16 hc3 hd ξ ψ neg v m hm K P hK hP
    S hinterval hmk hprincipal s hs a A hA ha z hz
  have hcR : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have htarget : 0 ≤ Real.sqrt (D * L) * ((c : ℝ) * K) ^ ε * K ^ (-1 / 8 : ℝ) *
      Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P) * A := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) htarget).mp
  calc
    _ ≤ (∑ x ∈ S, principalGaussFamilyWeight x) *
        ∑ x ∈ S, principalGaussFamilyWeight x * ‖F x‖ ^ 2 := hcs
    _ ≤ (D * ((c : ℝ) * K) ^ ε) *
        (L * ((c : ℝ) * K) ^ ε * K ^ (-1 / 4 : ℝ) *
          ((2 * (c : ℝ) * K) ^ 2 + P) * A ^ 2) :=
      mul_le_mul htotal' hsecond'
        (Finset.sum_nonneg fun x _ =>
          mul_nonneg (principalGaussFamilyWeight_nonneg x) (sq_nonneg _)) (by positivity)
    _ = _ := by
      have hKpow : (K ^ (-1 / 8 : ℝ)) ^ 2 = K ^ (-1 / 4 : ℝ) := by
        rw [← Real.rpow_mul_natCast hK.le]
        norm_num
      calc
        _ = (Real.sqrt (D * L)) ^ 2 * (((c : ℝ) * K) ^ ε) ^ 2 *
            (K ^ (-1 / 8 : ℝ)) ^ 2 *
              (Real.sqrt ((2 * (c : ℝ) * K) ^ 2 + P)) ^ 2 * A ^ 2 := by
          rw [Real.sq_sqrt (mul_pos hD hL).le, hKpow,
            Real.sq_sqrt (show 0 ≤ (2 * (c : ℝ) * K) ^ 2 + P by positivity)]
          ring
        _ = _ := by ring

#print axioms gallagher_ordinary_real_conductor_dyadic
#print axioms principalGaussFamily_primitive_second_moment
#print axioms principalGaussFamily_primitive_first_moment

end EllipticFirstMoment
