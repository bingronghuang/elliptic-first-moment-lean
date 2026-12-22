import EllipticFirstMoment.RawJointGcdReindex

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# The actual small-g central sum before Schwartz summation

The root fiber estimate is applied to the original finite divisor
union. The factor g^{3 delta} is bounded by J^{9 delta}, using the
proved divisibility g|g0^3. Thus the complete small-g central block
has J^{1/2+10 delta}. This is the explicit epsilon budget before
the original H,K sums and height substitutions.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open scoped BigOperators Classical SchwartzMap

theorem smallGCentralBlock_bound
    (hMS : DirichletMeanSquareInput) (hLS : GallagherHybridLargeSieveInput)
    {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 2) (B : ℕ) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → ∀ w : 𝓢(ℝ × ℝ, ℂ),
      ∀ H P K J : ℝ, 1 / 2 ≤ H → 1 ≤ P → 1 / 2 ≤ K → 1 ≤ J →
      ∀ (c c₁ : ℕ) [NeZero c],
        c = (2 ^ 7 * 3 ^ 7) * c₁ → 0 < c₁ → (2 ^ 7 * 3 ^ 7).Coprime c₁ →
        Squarefree c₁ → 8 ∣ c →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (neg : Bool) (ε : ℤ), (ε = 1 ∨ ε = -1) →
      ∀ N : Finset ℕ+, ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ r ∈ R, ‖b r‖ ≤ A) →
      ‖smallGCentralBlock G w X Y H P K J neg ε b R N‖ ≤
        (C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
          (c : ℝ) ^ 2 * ((c : ℝ) * P * H * K) ^ (3 * δ) * J ^ (1 / 2 + 10 * δ) *
          (Real.sqrt (H * K) / P) *
          Real.sqrt ((c : ℝ) ^ 2 * K ^ 4 * (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) + P) * A := by
  obtain ⟨U, C₀, hC₀, hbound⟩ := fixedGCentralBlock_bound hMS hLS hδ hδmax B
  obtain ⟨C_g, hC_g, hgsum⟩ := cubeDivisorRoot_sqrt_sum hδ
  refine ⟨U, C₀ * C_g, by positivity, ?_⟩
  intro X Y hX hY w H P K J hH hP hK hJ c c₁ _ hc hc₁ hcop hsf hc8
    G hG neg ε hε N R hR b A hA hb
  let S := (gcdSupport c N).filter (fun g => (cubeDivisorRoot g : ℝ) ≤ J)
  have hSpos (g : ℕ) (hg : g ∈ S) : 0 < g := gcdSupport_pos (Finset.mem_filter.mp hg).1
  have hSroot (g : ℕ) (hg : g ∈ S) : (cubeDivisorRoot g : ℝ) ≤ J :=
    (Finset.mem_filter.mp hg).2
  have hH0 : 0 < H := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hK0 : 0 < K := by linarith
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  let M := (C₀ * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
    (c : ℝ) ^ 2 * ((c : ℝ) * P * H * K) ^ (3 * δ) * J ^ (9 * δ) *
    (Real.sqrt (H * K) / P) *
    Real.sqrt ((c : ℝ) ^ 2 * K ^ 4 * (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) + P) * A
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hpoint (g : ℕ) (hg : g ∈ S) :
      ‖fixedGCentralBlock G w X Y H P K neg ε b R (frequencySupport c g N)‖ ≤
        M * (1 / Real.sqrt (cubeDivisorRoot g)) := by
    letI : NeZero g := ⟨(hSpos g hg).ne'⟩
    have hgpow : (g : ℝ) ^ (3 * δ) ≤ J ^ (9 * δ) := by
      have hgroot : (g : ℝ) ≤ (cubeDivisorRoot g : ℝ) ^ 3 := by
        exact_mod_cast Nat.le_of_dvd (pow_pos (cubeDivisorRoot_pos g) 3)
          (dvd_cubeDivisorRoot_cube (hSpos g hg))
      have hgj : (g : ℝ) ≤ J ^ 3 := hgroot.trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hSroot g hg) 3)
      have hh := Real.rpow_le_rpow (Nat.cast_nonneg g) hgj (show 0 ≤ 3 * δ by positivity)
      rw [← Real.rpow_natCast_mul hJ0.le] at hh
      norm_num only [Nat.cast_ofNat] at hh
      convert hh using 1 <;> congr 1 <;> ring
    have hloss : ((c : ℝ) * (g : ℝ) * P * H * K) ^ (3 * δ) ≤
        ((c : ℝ) * P * H * K) ^ (3 * δ) * J ^ (9 * δ) := by
      rw [show (c : ℝ) * (g : ℝ) * P * H * K = ((c : ℝ) * P * H * K) * (g : ℝ) by ring,
        Real.mul_rpow (by positivity : 0 ≤ (c : ℝ) * P * H * K) (Nat.cast_nonneg g)]
      exact mul_le_mul_of_nonneg_left hgpow (by positivity)
    have hh := hbound X Y hX hY w H P K hH hP hK c c₁ g hc hc₁ hcop hsf hc8
      G hG neg ε hε (frequencySupport c g N)
      (fun x hx => (frequencySupport_spec hx).1) (fun x hx => (frequencySupport_spec hx).2)
      R hR b A hA hb
    apply hh.trans
    have hmul := mul_le_mul_of_nonneg_left hloss
      (show 0 ≤ (c : ℝ) ^ 2 *
        (C₀ * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
        (Real.sqrt (H * K) / (P * Real.sqrt (cubeDivisorRoot g))) *
        Real.sqrt ((c : ℝ) ^ 2 * K ^ 4 * (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) + P) * A by positivity)
    convert hmul using 1 <;> (try dsimp only [M]) <;>
      (try simp only [div_eq_mul_inv, mul_inv_rev]) <;> ring
  have htotal := hgsum J hJ S hSpos hSroot
  calc
    _ ≤ ∑ g ∈ S, ‖fixedGCentralBlock G w X Y H P K neg ε b R (frequencySupport c g N)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ g ∈ S, M * (1 / Real.sqrt (cubeDivisorRoot g)) := Finset.sum_le_sum hpoint
    _ = M * ∑ g ∈ S, (1 : ℝ) / Real.sqrt (cubeDivisorRoot g) := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (C_g * J ^ (1 / 2 + δ)) := mul_le_mul_of_nonneg_left htotal hM
    _ = _ := by
      have hp : J ^ (1 / 2 + 10 * δ) = J ^ (9 * δ) * J ^ (1 / 2 + δ) := by
        rw [← Real.rpow_add hJ0]
        congr 1
        ring
      rw [hp]
      dsimp only [M]
      ring

#print axioms smallGCentralBlock_bound

end EllipticFirstMoment.RawJoint
