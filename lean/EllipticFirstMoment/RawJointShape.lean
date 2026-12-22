import EllipticFirstMoment.RawJointCentralIdentity
import EllipticFirstMoment.RawDyadicEpsilonAbsorption

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The precise cancellation in the joint central estimate

The Gauss gain cancels the original modulus from the first moment.
The longitudinal scale cancels the square-root kernel gain. This is
done before summing Fourier labels or gcd branches. The bounds keep
the first dyadic scales H,K>=1/2, rather than silently requiring one.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment.RawJoint

open scoped SchwartzMap BigOperators

private theorem sqrt_rpow {x a : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x ^ a) = x ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

private theorem sqrt_rpow_add_one {x a : ℝ} (hx : 0 < x) :
    Real.sqrt (x ^ (1 + a)) = Real.sqrt x * x ^ (a / 2) := by
  rw [Real.rpow_add hx, Real.rpow_one, Real.sqrt_mul hx.le, sqrt_rpow hx.le]

/-- Exact Gauss/modulus and longitudinal-scale cancellation. -/
theorem central_shape_eq {H P K D Q R L V W δ : ℝ}
    (hH : 0 < H) (hP : 0 < P) (hK : 0 < K) (hD : 0 < D)
    (hQ : 0 < Q) (hR : 0 < R) (hL : 0 < L) (hW : 0 < W) :
    P ^ (-(3 / 2 : ℝ)) * Real.sqrt ((H / D) * P) / Real.sqrt R * Q ^ (-1 / 2 + δ) *
        Real.sqrt (K * ((16 * Q * (L * R)) ^ (1 + δ))) * Real.sqrt (W ^ δ * V) =
      (4 * Real.sqrt L) * (Real.sqrt (H * K) / (P * Real.sqrt D)) * Real.sqrt V *
        (Q ^ δ * (16 * Q * (L * R)) ^ (δ / 2) * W ^ (δ / 2)) := by
  have hneg : P ^ (-(3 / 2 : ℝ)) = (P * Real.sqrt P)⁻¹ := by
    rw [show (-(3 / 2 : ℝ)) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hP.le,
      Real.rpow_add hP, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hQpow : Q ^ (-1 / 2 + δ) = Q ^ δ / Real.sqrt Q := by
    rw [show -1 / 2 + δ = δ - 1 / 2 by ring, Real.rpow_sub hQ, ← Real.sqrt_eq_rpow]
  have hscale : Real.sqrt (16 * Q * (L * R)) =
      4 * Real.sqrt Q * (Real.sqrt L * Real.sqrt R) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 16 * Q),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), Real.sqrt_mul hL.le]
    norm_num
  rw [hneg, hQpow, Real.sqrt_mul (div_nonneg hH.le hD.le), Real.sqrt_div hH.le,
    Real.sqrt_mul hK.le, sqrt_rpow_add_one (by positivity), hscale,
    Real.sqrt_mul (Real.rpow_nonneg hW.le δ), sqrt_rpow hW.le,
    Real.sqrt_mul hH.le]
  field_simp [(Real.sqrt_pos.mpr hP).ne', (Real.sqrt_pos.mpr hD).ne',
    (Real.sqrt_pos.mpr hQ).ne', (Real.sqrt_pos.mpr hR).ne', hP.ne']
  <;> ring

/-- Replacing T0=L*R by R costs only the fixed constant sqrt L. -/
theorem central_scale_sqrt_le {V P R L : ℝ}
    (hV : 0 ≤ V) (hP : 0 ≤ P) (hR : 0 ≤ R) (hL : 1 ≤ L) :
    Real.sqrt (V * (L * R) + P) ≤ Real.sqrt L * Real.sqrt (V * R + P) := by
  calc
    _ ≤ Real.sqrt (L * (V * R + P)) := by
      apply Real.sqrt_le_sqrt
      have hh := mul_le_mul_of_nonneg_right hL hP
      nlinarith
    _ = _ := Real.sqrt_mul (zero_le_one.trans hL) _

/-- The true product g0*e is bounded below by g0, since e>=1. -/
theorem central_denominator_sqrt_le {H K D d : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hd : 0 < d) (hdD : d ≤ D) :
    Real.sqrt (H * K) / Real.sqrt D ≤ Real.sqrt (H * K) / Real.sqrt d :=
  div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hd)
    (Real.sqrt_le_sqrt hdD)

/-- The small power loss at H,K>=1/2 has no large hidden exponent.
The bound is uniform in every arithmetic and dyadic parameter. -/
theorem central_small_power_le {c g P H K L δ : ℝ}
    (hc : 1 ≤ c) (hg : 1 ≤ g) (hP : 1 ≤ P)
    (hH : 1 / 2 ≤ H) (hK : 1 / 2 ≤ K) (hL : 1 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 2) :
    (c * K ^ 2 / g) ^ δ *
        (16 * (c * K ^ 2 / g) * (L * (1 + H ^ 3 / (c * P * K ^ 2)))) ^ (δ / 2) *
        (c * g) ^ (δ / 2) ≤
      (2 * (192 * L) ^ (δ / 2)) * (c * g * P * H * K) ^ (3 * δ) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hg0 : 0 < g := zero_lt_one.trans_le hg
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hQ : c * K ^ 2 / g ≤ c * K ^ 2 :=
    div_le_self (by positivity) hg
  have hR := raw_dyadic_phase_ratio_le hc hP hH hK
  have hfirst := Real.rpow_le_rpow (by positivity) hQ hδ
  have hsecond : (16 * (c * K ^ 2 / g) * (L * (1 + H ^ 3 / (c * P * K ^ 2)))) ^ (δ / 2) ≤
      (192 * L * c * K ^ 2 * H ^ 3) ^ (δ / 2) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    calc
      _ ≤ (16 * (c * K ^ 2)) * (L * (12 * H ^ 3)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQ (by norm_num))
          (mul_le_mul_of_nonneg_left hR hL0.le) (by positivity) (by positivity)
      _ = _ := by ring
  have hmajor : (c * K ^ 2) ^ δ * (192 * L * c * K ^ 2 * H ^ 3) ^ (δ / 2) *
        (c * g) ^ (δ / 2) =
      (192 * L) ^ (δ / 2) * c ^ (2 * δ) * g ^ (δ / 2) * H ^ (3 * δ / 2) * K ^ (3 * δ) := by
    rw [Real.mul_rpow hc0.le (sq_nonneg K),
      Real.mul_rpow (by positivity : 0 ≤ 192 * L * c * K ^ 2) (pow_nonneg hH0.le 3),
      Real.mul_rpow (by positivity : 0 ≤ 192 * L * c) (sq_nonneg K),
      Real.mul_rpow (by positivity : 0 ≤ 192 * L) hc0.le,
      Real.mul_rpow hc0.le hg0.le,
      ← Real.rpow_natCast_mul hK0.le 2 δ,
      ← Real.rpow_natCast_mul hK0.le 2 (δ / 2),
      ← Real.rpow_natCast_mul hH0.le 3 (δ / 2)]
    norm_num only [Nat.cast_ofNat]
    rw [show (3 : ℝ) * (δ / 2) = 3 * δ / 2 by ring]
    have hcE : c ^ (2 * δ) = c ^ δ * c ^ (δ / 2) * c ^ (δ / 2) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]
      congr 1
      ring
    have hkE : K ^ (3 * δ) = K ^ (2 * δ) * K ^ (2 * (δ / 2)) := by
      rw [← Real.rpow_add hK0]
      congr 1
      ring
    rw [hcE, hkE]
    ring
  have hcE : c ^ (2 * δ) ≤ c ^ (3 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hc (by linarith)
  have hgE : g ^ (δ / 2) ≤ g ^ (3 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hg (by linarith)
  have hPE : 1 ≤ P ^ (3 * δ) := Real.one_le_rpow hP (by positivity)
  have hHE : H ^ (3 * δ / 2) ≤ 2 * H ^ (3 * δ) := by
    have hbase : 1 ≤ 2 * H := by linarith
    have hx := Real.one_le_rpow hbase (show 0 ≤ 3 * δ / 2 by positivity)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hH0.le] at hx
    have htwo : (2 : ℝ) ^ (3 * δ / 2) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show 3 * δ / 2 ≤ 1 by linarith)
    calc
      _ = 1 * H ^ (3 * δ / 2) := by ring
      _ ≤ ((2 : ℝ) ^ (3 * δ / 2) * H ^ (3 * δ / 2)) * H ^ (3 * δ / 2) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (2 : ℝ) ^ (3 * δ / 2) * H ^ (3 * δ) := by
        rw [mul_assoc, ← Real.rpow_add hH0]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htwo (by positivity)
  have hmain : c ^ (2 * δ) * g ^ (δ / 2) * H ^ (3 * δ / 2) * K ^ (3 * δ) ≤
      2 * (c * g * P * H * K) ^ (3 * δ) := by
    calc
      _ ≤ c ^ (3 * δ) * g ^ (3 * δ) * (2 * H ^ (3 * δ)) * K ^ (3 * δ) := by
        gcongr
      _ ≤ (c ^ (3 * δ) * g ^ (3 * δ) * (2 * H ^ (3 * δ)) * K ^ (3 * δ)) * P ^ (3 * δ) :=
        le_mul_of_one_le_right (by positivity) hPE
      _ = _ := by
        simp only [Real.mul_rpow (by positivity : 0 ≤ c * g * P * H) hK0.le,
          Real.mul_rpow (by positivity : 0 ≤ c * g * P) hH0.le,
          Real.mul_rpow (by positivity : 0 ≤ c * g) hP0.le, Real.mul_rpow hc0.le hg0.le]
        ring
  calc
    _ ≤ (c * K ^ 2) ^ δ * (192 * L * c * K ^ 2 * H ^ 3) ^ (δ / 2) * (c * g) ^ (δ / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hfirst hsecond (by positivity) (by positivity)) (by positivity)
    _ = _ := hmajor
    _ ≤ (192 * L) ^ (δ / 2) * (2 * (c * g * P * H * K) ^ (3 * δ)) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmain
        (show 0 ≤ (192 * L) ^ (δ / 2) by positivity)
    _ = _ := by ring

/-- The full analytic shape in the manuscript, at a prescribed small
power 3*delta. No arithmetic parameters occur in its constant. -/
theorem central_shape_le {c g P H K L d D δ : ℝ}
    (hc : 1 ≤ c) (hg : 1 ≤ g) (hP : 1 ≤ P)
    (hH : 1 / 2 ≤ H) (hK : 1 / 2 ≤ K) (hL : 1 ≤ L)
    (hd : 0 < d) (hdD : d ≤ D) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 2) :
    let R := 1 + H ^ 3 / (c * P * K ^ 2)
    P ^ (-(3 / 2 : ℝ)) * Real.sqrt ((H / D) * P) / Real.sqrt R *
        (c * K ^ 2 / g) ^ (-1 / 2 + δ) *
        Real.sqrt (K * ((16 * c * K ^ 2 / g * (L * R)) ^ (1 + δ))) *
        Real.sqrt ((c * g) ^ δ * (c ^ 2 * K ^ 4 * (L * R) + P)) ≤
      (8 * L * (192 * L) ^ (δ / 2)) * (c * g * P * H * K) ^ (3 * δ) *
        (Real.sqrt (H * K) / (P * Real.sqrt d)) *
        Real.sqrt (c ^ 2 * K ^ 4 * R + P) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hg0 : 0 < g := zero_lt_one.trans_le hg
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hD0 : 0 < D := hd.trans_le hdD
  dsimp only
  let R := 1 + H ^ 3 / (c * P * K ^ 2)
  have hR0 : 0 < R := by dsimp only [R]; positivity
  have heq := central_shape_eq (δ := δ) (V := c ^ 2 * K ^ 4 * (L * R) + P)
    hH0 hP0 hK0 hD0 (show 0 < c * K ^ 2 / g by positivity) hR0 hL0 (mul_pos hc0 hg0)
  have hden : Real.sqrt (H * K) / (P * Real.sqrt D) ≤
      Real.sqrt (H * K) / (P * Real.sqrt d) := by
    have hh := div_le_div_of_nonneg_right
      (central_denominator_sqrt_le hH0.le hK0.le hd hdD) hP0.le
    convert hh using 1 <;> ring
  have hroot := central_scale_sqrt_le (by positivity : 0 ≤ c ^ 2 * K ^ 4) hP0.le hR0.le hL
  have hloss := central_small_power_le hc hg hP hH hK hL hδ hδmax
  have hrewrite : 16 * (c * K ^ 2 / g) = 16 * c * K ^ 2 / g := by ring
  rw [hrewrite] at heq hloss
  rw [heq]
  have hh := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hden
      (show 0 ≤ 4 * Real.sqrt L by positivity)) hroot (by positivity) (by positivity))
    hloss (by positivity) (by positivity)
  apply hh.trans_eq
  dsimp only [R]
  calc
    _ = (Real.sqrt L) ^ 2 *
        (8 * (192 * L) ^ (δ / 2) * (c * g * P * H * K) ^ (3 * δ) *
          (Real.sqrt (H * K) / (P * Real.sqrt d)) *
          Real.sqrt (c ^ 2 * K ^ 4 * (1 + H ^ 3 / (c * P * K ^ 2)) + P)) := by ring
    _ = _ := by rw [Real.sq_sqrt hL0.le]; ring

/-- The literal original central components satisfy the displayed
fixed-Fourier joint block shape. The Fourier count c^2 is added in
the subsequent reassembly, and is not hidden in this constant. -/
theorem original_joint_bound
    (hMS : DirichletMeanSquareInput) (hLS : GallagherHybridLargeSieveInput)
    {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 2) (B : ℕ) :
    ∃ U : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → ∀ w : 𝓢(ℝ × ℝ, ℂ),
      ∀ H P K : ℝ, 1 / 2 ≤ H → 1 ≤ P → 1 / 2 ≤ K →
      ∀ (c c₁ g e m : ℕ) [NeZero c] [NeZero g] [NeZero m],
        c = (2 ^ 7 * 3 ^ 7) * c₁ → 0 < c₁ → (2 ^ 7 * 3 ^ 7).Coprime c₁ →
        Squarefree c₁ → 8 ∣ c → e ∣ c / c.gcd (cubeDivisorRoot g) →
        m = c / c.gcd (cubeDivisorRoot g) / e →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ a b, ‖G a b‖ ≤ 1) →
      ∀ (ξ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ c) (neg : Bool) (ε : ℤ),
        (ε = 1 ∨ ε = -1) →
      ∀ S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)),
        (∀ x ∈ S, 0 < x.1) → (∀ x ∈ S, g ∣ c * x.1 ^ 2) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ r ∈ R, ‖b r‖ ≤ A) →
      ‖∑ x ∈ S, originalCentralComponent G ξ ψ e w X Y H P K neg ε b R x‖ ≤
        (C * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / (1 + X + Y) ^ B) *
          ((c : ℝ) * (g : ℝ) * P * H * K) ^ (3 * δ) *
          (Real.sqrt (H * K) / (P * Real.sqrt (cubeDivisorRoot g))) *
          Real.sqrt ((c : ℝ) ^ 2 * K ^ 4 * (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) + P) * A := by
  obtain ⟨U, C₀, hC₀, hbound⟩ := original_central_bound hMS hLS hδ hδmax B
  let L := longitudinalConstant
  have hL : 1 ≤ L := longitudinalConstant_one_le
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨U, C₀ * (8 * L * (192 * L) ^ (δ / 2)), by positivity, ?_⟩
  intro X Y hX hY w H P K hH hP hK c c₁ g e m _ _ _ hc hc₁ hcop hsf hc8 he hm
    G hG ξ ψ neg ε hε S hpos hdiv R hR b A hA hb
  have hH0 : 0 < H := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hK0 : 0 < K := by linarith
  have hcR : (1 : ℝ) ≤ c := Nat.cast_le.mpr (NeZero.pos c)
  have hgR : (1 : ℝ) ≤ g := Nat.cast_le.mpr (NeZero.pos g)
  have hepos : 0 < e := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero
    (raw_periodic_reduced_period_pos c (cubeDivisorRoot g)).ne' he)
  have hd : (0 : ℝ) < cubeDivisorRoot g := Nat.cast_pos.mpr (cubeDivisorRoot_pos g)
  have hdD : (cubeDivisorRoot g : ℝ) ≤ ((cubeDivisorRoot g * e : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_right hd.le (Nat.cast_le.mpr hepos)
  have hshape := central_shape_le hcR hgR hP hH hK hL hd hdD hδ.le hδmax
  have hh := hbound X Y hX hY w H P K hH0 hP0 hK0 c c₁ g e m hc hc₁ hcop hsf hc8 he hm
    G hG ξ ψ neg ε hε S hpos hdiv R hR b A hA hb
  have hsem := apply_nonneg (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w
  apply hh.trans
  have hmul := mul_le_mul_of_nonneg_left hshape
    (show 0 ≤ (C₀ * (U.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
      (1 + X + Y) ^ B) * A by positivity)
  convert hmul using 1 <;> (try simp only [Nat.cast_mul]) <;> (try dsimp only [L]) <;> ring

#print axioms central_shape_eq
#print axioms central_scale_sqrt_le
#print axioms central_denominator_sqrt_le
#print axioms central_small_power_le
#print axioms central_shape_le
#print axioms original_joint_bound

end EllipticFirstMoment.RawJoint
