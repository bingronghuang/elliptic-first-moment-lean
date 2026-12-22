import EllipticFirstMoment.RawOriginalDyadicBound

set_option autoImplicit false

/-!
# Small-power absorption for the actual original dyadic block

The internal exponent is t=min(epsilon/20,1/4). The estimates allow
H,K >= 1/2, as required by the actual dyadic lengths, and c,P >= 1.
The explicit factors 16 and the enlarged support cost are absorbed
with numerical constants before the actual block estimate is applied.
The five remaining terms are the principal monomial and the four
nonprincipal monomials. The inverse-Mellin factor enters the chosen
constant without changing the original block or its coefficients.

This module does not sum the dyadic scales. Its source awaits
root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open scoped BigOperators Classical SchwartzMap

/-- The internal choice leaves room both for the Mellin strip and
for the later J=7 envelope sum with maximal total degree three. -/
theorem raw_dyadic_epsilon_budget {ε : ℝ} (hε : 0 < ε) :
    let t := min (ε / 20) (1 / 4)
    0 < t ∧ t ≤ 1 / 4 ∧ 2 * t ≤ 1 ∧ 19 * t ≤ ε ∧ 15 * t ≤ ε ∧
      3 + 14 * t ≤ 7 := by
  dsimp only
  have ht : 0 < min (ε / 20) (1 / 4) :=
    lt_min (div_pos hε (by norm_num)) (by norm_num)
  have h20 := min_le_left (ε / 20) (1 / 4)
  have h4 := min_le_right (ε / 20) (1 / 4)
  exact ⟨ht, h4, by linarith, by linarith, by linarith, by linarith⟩

/-- The constant twelve uses only H,K >= 1/2; replacing these lower
bounds by one would not cover the first actual dyadic scale. -/
theorem raw_dyadic_phase_ratio_le {c P H K : ℝ}
    (hc : 1 ≤ c) (hP : 1 ≤ P) (hH : 1 / 2 ≤ H) (hK : 1 / 2 ≤ K) :
    1 + H ^ 3 / (c * P * K ^ 2) ≤ 12 * H ^ 3 := by
  have hc0 : 0 < c := by linarith
  have hP0 : 0 < P := by linarith
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := by linarith
  have hHcube : 1 ≤ 8 * H ^ 3 := by
    have hm : 0 ≤ (H - 1 / 2) * (H ^ 2 + H / 2 + 1 / 4) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hKsq : (1 / 4 : ℝ) ≤ K ^ 2 := by nlinarith [sq_nonneg (K - 1 / 2)]
  have hcP : 1 ≤ c * P := by
    calc
      _ = (1 : ℝ) * 1 := by norm_num
      _ ≤ c * P := mul_le_mul hc hP (by norm_num) hc0.le
  have hden : (1 / 4 : ℝ) ≤ c * P * K ^ 2 := by
    calc
      _ ≤ K ^ 2 := hKsq
      _ = 1 * K ^ 2 := by ring
      _ ≤ c * P * K ^ 2 := mul_le_mul_of_nonneg_right hcP (sq_nonneg K)
  have hquot : H ^ 3 / (c * P * K ^ 2) ≤ 4 * H ^ 3 := by
    apply (div_le_iff₀ (by positivity : 0 < c * P * K ^ 2)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hden (pow_nonneg hH0.le 3)]
  linarith

/-- The complete nonprincipal small-power cost has the exponents
c^(5t) P^t H^(6t) K^(6t), with an absolute numerical constant. -/
theorem raw_dyadic_nonprincipal_small_power_le {c P H K t : ℝ}
    (hc : 1 ≤ c) (hP : 1 ≤ P) (hH : 1 / 2 ≤ H) (hK : 1 / 2 ≤ K)
    (ht : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    (1 + H ^ 3 / (c * P * K ^ 2)) ^ (2 * t) * P ^ t * c ^ (2 * t) *
        (16 * c * K ^ 2) ^ (3 * t) ≤
      192 * (c ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t)) := by
  have hc0 : 0 < c := by linarith
  have hP0 : 0 < P := by linarith
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := by linarith
  have h12 : (12 : ℝ) ^ (2 * t) ≤ 12 := by
    calc
      _ ≤ (12 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_one 12
  have h16 : (16 : ℝ) ^ (3 * t) ≤ 16 := by
    calc
      _ ≤ (16 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_one 16
  have hphase : (1 + H ^ 3 / (c * P * K ^ 2)) ^ (2 * t) ≤ 12 * H ^ (6 * t) := by
    calc
      _ ≤ (12 * H ^ 3) ^ (2 * t) :=
        Real.rpow_le_rpow (by positivity) (raw_dyadic_phase_ratio_le hc hP hH hK)
          (by linarith)
      _ = (12 : ℝ) ^ (2 * t) * H ^ (6 * t) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) (pow_nonneg hH0.le 3),
          ← Real.rpow_natCast_mul hH0.le 3 (2 * t)]
        have he : (3 : ℝ) * (2 * t) = 6 * t := by ring
        norm_num only [Nat.cast_ofNat]
        rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hH0.le _)
  have hmodulus : (16 * c * K ^ 2) ^ (3 * t) ≤ 16 * c ^ (3 * t) * K ^ (6 * t) := by
    calc
      _ = (16 : ℝ) ^ (3 * t) * c ^ (3 * t) * K ^ (6 * t) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 16 * c) (sq_nonneg K),
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) hc0.le,
          ← Real.rpow_natCast_mul hK0.le 2 (3 * t)]
        have he : (2 : ℝ) * (3 * t) = 6 * t := by ring
        norm_num only [Nat.cast_ofNat]
        rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg hc0.le _))
        (Real.rpow_nonneg hK0.le _)
  calc
    _ ≤ (12 * H ^ (6 * t)) * P ^ t * c ^ (2 * t) *
        (16 * c ^ (3 * t) * K ^ (6 * t)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hphase (Real.rpow_nonneg hP0.le _))
          (Real.rpow_nonneg hc0.le _))
        hmodulus (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = 192 * ((c ^ (2 * t) * c ^ (3 * t)) * P ^ t * H ^ (6 * t) * K ^ (6 * t)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hc0]
      have he : 2 * t + 3 * t = 5 * t := by ring
      rw [he]

/-- The lower dyadic scales supply the two powers of two needed to
put the principal small powers under the same common factor. -/
theorem raw_dyadic_principal_small_power_le {c P H K t : ℝ}
    (hc : 1 ≤ c) (hP : 1 ≤ P) (hH : 1 / 2 ≤ H) (hK : 1 / 2 ≤ K)
    (ht : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    c ^ t * P ^ t * K ^ t ≤
      8 * (c ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t)) := by
  have hc0 : 0 < c := by linarith
  have hP0 : 0 < P := by linarith
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := by linarith
  have hh : 1 ≤ (2 : ℝ) ^ (6 * t) * H ^ (6 * t) := by
    simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hH0.le] using
      Real.one_le_rpow (show 1 ≤ 2 * H by linarith) (show 0 ≤ 6 * t by linarith)
  have hk : 1 ≤ (2 : ℝ) ^ (5 * t) * K ^ (5 * t) := by
    simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hK0.le] using
      Real.one_le_rpow (show 1 ≤ 2 * K by linarith) (show 0 ≤ 5 * t by linarith)
  have hhk : 1 ≤ ((2 : ℝ) ^ (6 * t) * H ^ (6 * t)) *
      ((2 : ℝ) ^ (5 * t) * K ^ (5 * t)) := by
    simpa only [one_mul] using mul_le_mul hh hk (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  have h2 : (2 : ℝ) ^ (11 * t) ≤ 8 := by
    calc
      _ ≤ (2 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num
  have hKbound : K ^ t ≤ 8 * H ^ (6 * t) * K ^ (6 * t) := by
    calc
      _ = 1 * K ^ t := by ring
      _ ≤ (((2 : ℝ) ^ (6 * t) * H ^ (6 * t)) *
          ((2 : ℝ) ^ (5 * t) * K ^ (5 * t))) * K ^ t :=
        mul_le_mul_of_nonneg_right hhk (Real.rpow_nonneg hK0.le _)
      _ = ((2 : ℝ) ^ (6 * t) * (2 : ℝ) ^ (5 * t)) *
          H ^ (6 * t) * (K ^ (5 * t) * K ^ t) := by ring
      _ = (2 : ℝ) ^ (11 * t) * H ^ (6 * t) * K ^ (6 * t) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add hK0]
        have he : 6 * t + 5 * t = 11 * t := by ring
        have hkexp : 5 * t + t = 6 * t := by ring
        rw [he, hkexp]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hH0.le _))
        (Real.rpow_nonneg hK0.le _)
  calc
    _ ≤ c ^ (5 * t) * P ^ t * (8 * H ^ (6 * t) * K ^ (6 * t)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hc (by linarith)) (Real.rpow_nonneg hP0.le _))
        hKbound (Real.rpow_nonneg hK0.le _) (by positivity)
    _ = _ := by ring

/-- The two nonnegative square roots may be separated by squaring. -/
theorem raw_dyadic_sqrt_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv,
    mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]

/-- The square-root portion of the nonprincipal bound is controlled
by precisely the four monomials used in the raw periodic estimate. -/
theorem raw_dyadic_nonprincipal_sqrt_le {c P H K : ℝ}
    (hc : 0 < c) (hP : 0 < P) (hH : 0 < H) (hK : 0 < K) :
    (Real.sqrt H / P) * K * Real.sqrt (1 + H ^ 3 / (c * P * K ^ 2)) *
        Real.sqrt (16 * c * K ^ 2 + P) ≤
      4 * (Real.sqrt c * Real.sqrt H * K ^ 2 / P + Real.sqrt H * K / Real.sqrt P +
        H ^ 2 * K / P ^ (3 / 2 : ℝ) + H ^ 2 / (Real.sqrt c * P)) := by
  have hcube : Real.sqrt (H ^ 3) = H * Real.sqrt H := by
    rw [show H ^ 3 = H ^ 2 * H by ring, Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH.le]
  have hden : Real.sqrt (c * P * K ^ 2) = Real.sqrt c * Real.sqrt P * K := by
    rw [Real.sqrt_mul (mul_nonneg hc.le hP.le), Real.sqrt_mul hc.le, Real.sqrt_sq hK.le]
  have hquot : Real.sqrt (H ^ 3 / (c * P * K ^ 2)) =
      H * Real.sqrt H / (Real.sqrt c * Real.sqrt P * K) := by
    rw [Real.sqrt_div (pow_nonneg hH.le 3), hcube, hden]
  have hphase : Real.sqrt (1 + H ^ 3 / (c * P * K ^ 2)) ≤
      1 + H * Real.sqrt H / (Real.sqrt c * Real.sqrt P * K) := by
    calc
      _ ≤ Real.sqrt 1 + Real.sqrt (H ^ 3 / (c * P * K ^ 2)) :=
        raw_dyadic_sqrt_add_le (by norm_num) (by positivity)
      _ = _ := by rw [Real.sqrt_one, hquot]
  have hmodulus : Real.sqrt (16 * c * K ^ 2 + P) ≤ 4 * Real.sqrt c * K + Real.sqrt P := by
    have he : Real.sqrt (16 * c * K ^ 2) = 4 * Real.sqrt c * K := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 16 * c),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), Real.sqrt_sq hK.le]
      norm_num
    calc
      _ ≤ Real.sqrt (16 * c * K ^ 2) + Real.sqrt P :=
        raw_dyadic_sqrt_add_le (by positivity) hP.le
      _ = _ := by rw [he]
  have hPthree : P ^ (3 / 2 : ℝ) = P * Real.sqrt P := by
    calc
      _ = P ^ (1 + 1 / 2 : ℝ) := by congr 1 <;> norm_num
      _ = P ^ (1 : ℝ) * P ^ (1 / 2 : ℝ) := Real.rpow_add hP _ _
      _ = _ := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow P]
  have hexpand :
      (Real.sqrt H / P) * K *
          (1 + H * Real.sqrt H / (Real.sqrt c * Real.sqrt P * K)) *
          (4 * Real.sqrt c * K + Real.sqrt P) =
        4 * (Real.sqrt c * Real.sqrt H * K ^ 2 / P) +
          Real.sqrt H * K / Real.sqrt P + 4 * (H ^ 2 * K / P ^ (3 / 2 : ℝ)) +
          H ^ 2 / (Real.sqrt c * P) := by
    rw [hPthree]
    generalize hu : Real.sqrt H = u
    generalize hv : Real.sqrt c = v
    generalize hz : Real.sqrt P = z
    have hu2 : u ^ 2 = H := by simpa only [hu] using Real.sq_sqrt hH.le
    have hz2 : z ^ 2 = P := by simpa only [hz] using Real.sq_sqrt hP.le
    have hv0 : v ≠ 0 := by simpa only [hv] using (Real.sqrt_pos.mpr hc).ne'
    have hz0 : z ≠ 0 := by simpa only [hz] using (Real.sqrt_pos.mpr hP).ne'
    rw [← hu2, ← hz2]
    field_simp [hv0, hz0, hK.ne']
    <;> ring
  calc
    _ ≤ (Real.sqrt H / P) * K *
        (1 + H * Real.sqrt H / (Real.sqrt c * Real.sqrt P * K)) *
        (4 * Real.sqrt c * K + Real.sqrt P) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hphase (by positivity)) hmodulus
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := hexpand
    _ ≤ _ := by
      have hsecond : 0 ≤ Real.sqrt H * K / Real.sqrt P := by positivity
      have hfourth : 0 ≤ H ^ 2 / (Real.sqrt c * P) := by positivity
      nlinarith

/-- The complete displayed principal factor is absorbed into the
common small power times the principal monomial. -/
theorem raw_dyadic_principal_factor_le {c P H K t : ℝ}
    (hc : 1 ≤ c) (hP : 1 ≤ P) (hH : 1 / 2 ≤ H) (hK : 1 / 2 ≤ K)
    (ht : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    c ^ (-(1 / 2 : ℝ)) * H * P ^ (-(1 / 2 : ℝ) + t) * (c * K) ^ t ≤
      8 * (c ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t)) *
        (H / (Real.sqrt c * Real.sqrt P)) := by
  have hc0 : 0 < c := by linarith
  have hP0 : 0 < P := by linarith
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := by linarith
  calc
    _ = (H / (Real.sqrt c * Real.sqrt P)) * (c ^ t * P ^ t * K ^ t) := by
      rw [Real.rpow_add hP0 (-(1 / 2 : ℝ)) t, Real.mul_rpow hc0.le hK0.le,
        Real.rpow_neg hc0.le, Real.rpow_neg hP0.le,
        ← Real.sqrt_eq_rpow c, ← Real.sqrt_eq_rpow P]
      simp only [div_eq_mul_inv, mul_inv_rev] <;> ring
    _ ≤ (H / (Real.sqrt c * Real.sqrt P)) *
        (8 * (c ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t))) :=
      mul_le_mul_of_nonneg_left (raw_dyadic_principal_small_power_le hc hP hH hK ht ht4)
        (by positivity)
    _ = _ := by ring

/-- The complete displayed nonprincipal factor is absorbed into the
same small power times the four original monomials. -/
theorem raw_dyadic_nonprincipal_factor_le {c P H K t : ℝ}
    (hc : 1 ≤ c) (hP : 1 ≤ P) (hH : 1 / 2 ≤ H) (hK : 1 / 2 ≤ K)
    (ht : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    (Real.sqrt H / P) * (1 + H ^ 3 / (c * P * K ^ 2)) ^ (1 / 2 + 2 * t) * P ^ t *
        K * c ^ (2 * t) * (16 * c * K ^ 2) ^ (t + 2 * t) *
        Real.sqrt (16 * c * K ^ 2 + P) ≤
      768 * (c ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t)) *
        (Real.sqrt c * Real.sqrt H * K ^ 2 / P + Real.sqrt H * K / Real.sqrt P +
          H ^ 2 * K / P ^ (3 / 2 : ℝ) + H ^ 2 / (Real.sqrt c * P)) := by
  have hc0 : 0 < c := by linarith
  have hP0 : 0 < P := by linarith
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := by linarith
  have hphase0 : 0 < 1 + H ^ 3 / (c * P * K ^ 2) := by positivity
  calc
    _ = ((Real.sqrt H / P) * K * Real.sqrt (1 + H ^ 3 / (c * P * K ^ 2)) *
        Real.sqrt (16 * c * K ^ 2 + P)) *
        ((1 + H ^ 3 / (c * P * K ^ 2)) ^ (2 * t) * P ^ t * c ^ (2 * t) *
          (16 * c * K ^ 2) ^ (3 * t)) := by
      have he : t + 2 * t = 3 * t := by ring
      rw [he, Real.rpow_add hphase0 (1 / 2) (2 * t),
        ← Real.sqrt_eq_rpow (1 + H ^ 3 / (c * P * K ^ 2))]
      ring
    _ ≤ (4 * (Real.sqrt c * Real.sqrt H * K ^ 2 / P + Real.sqrt H * K / Real.sqrt P +
        H ^ 2 * K / P ^ (3 / 2 : ℝ) + H ^ 2 / (Real.sqrt c * P))) *
        (192 * (c ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t))) :=
      mul_le_mul (raw_dyadic_nonprincipal_sqrt_le hc0 hP0 hH0 hK0)
        (raw_dyadic_nonprincipal_small_power_le hc hP hH hK ht ht4)
        (by positivity) (by positivity)
    _ = _ := by ring

/-- The actual complete signed original block, with J=7 and one
finite seminorm family. Constants precede all varying data, and the
coefficient multiplier remains linear for every C_b >= 0. -/
theorem rawPeriodicOriginalDyadicBlock_epsilon_absorbed_bound
    (hMS : DirichletMeanSquareInput) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (divisorPower : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let t := min (ε / 20) (1 / 4)
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ w : 𝓢(ℝ × ℝ, ℂ), ∀ A B H P K : ℝ,
        0 < A → 0 < B → 1 / 2 ≤ H → 1 ≤ P → 1 / 2 ≤ K →
      ∀ (c c₁ : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ →
      ∀ σH σK : ℤ, (σH = 1 ∨ σH = -1) → (σK = 1 ∨ σK = -1) →
      ∀ G : ZMod c → ZMod c → ℂ, (∀ x y, ‖G x y‖ ≤ 1) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
        (∀ r ∈ R, r.Coprime c) →
      ∀ C_b : ℝ, 0 ≤ C_b → ∀ b : ℕ → ℂ,
        (∀ r ∈ R, ‖b r‖ ≤ C_b * (r.divisors.card : ℝ) ^ divisorPower) →
      ‖rawPeriodicOriginalDyadicBlock w A B H K G
          (rawSignedCompleteSupport H σH) (rawSignedCompleteSupport K σK) R b‖ ≤
        (C * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w /
          (1 + A * H / ((c : ℝ) * P) + B * K / ((c : ℝ) * P)) ^ 7) *
          ((c : ℝ) ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t)) *
          (H / (Real.sqrt (c : ℝ) * Real.sqrt P) +
            (Real.sqrt (c : ℝ) * Real.sqrt H * K ^ 2 / P + Real.sqrt H * K / Real.sqrt P +
              H ^ 2 * K / P ^ (3 / 2 : ℝ) + H ^ 2 / (Real.sqrt (c : ℝ) * P))) := by
  let t : ℝ := min (ε / 20) (1 / 4)
  have ht : 0 < t := (raw_dyadic_epsilon_budget hε).1
  have ht4 : t ≤ 1 / 4 := (raw_dyadic_epsilon_budget hε).2.1
  have htstrip : 2 * t ≤ 1 := (raw_dyadic_epsilon_budget hε).2.2.1
  obtain ⟨S_pr, S_np, C_pr, C_np, hC_pr, hC_np, hraw⟩ :=
    rawPeriodicOriginalDyadicBlock_complete_bound hMS c₀ hc₀ divisorPower 7
      (η := t) (δ := t) ht ht htstrip
  let S : Finset (ℕ × ℕ) := S_pr ∪ S_np
  let C : ℝ := 8 * C_pr + 768 * ((1 / (2 * Real.pi)) ^ 2) * C_np
  refine ⟨S, C, by dsimp only [C]; positivity, ?_⟩
  intro w A B H P K hA hB hH hP hK c c₁ _ hc hc₁ hcop hsf
    σH σK hσH hσK G hG R hR hRc C_b hC_b b hb
  have hcR : 1 ≤ (c : ℝ) := Nat.cast_le.mpr (show 1 ≤ c from NeZero.pos c)
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hPpos : 0 < P := by linarith
  have hHpos : 0 < H := by linarith
  have hKpos : 0 < K := by linarith
  let Dn : ℝ := (1 + A * H / ((c : ℝ) * P) + B * K / ((c : ℝ) * P)) ^ 7
  let E : ℝ := (c : ℝ) ^ (5 * t) * P ^ t * H ^ (6 * t) * K ^ (6 * t)
  let M : ℝ := H / (Real.sqrt (c : ℝ) * Real.sqrt P)
  let N : ℝ := Real.sqrt (c : ℝ) * Real.sqrt H * K ^ 2 / P +
    Real.sqrt H * K / Real.sqrt P + H ^ 2 * K / P ^ (3 / 2 : ℝ) +
      H ^ 2 / (Real.sqrt (c : ℝ) * P)
  let B₀ : ℝ := C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / Dn
  have hDn : 0 < Dn := by dsimp only [Dn]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hS : 0 ≤ (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w := apply_nonneg _ _
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hS_pr : (S_pr.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤
      (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w :=
    Seminorm.le_def.mp (Finset.sup_mono
      (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show S_pr ⊆ S from Finset.subset_union_left)) w
  have hS_np : (S_np.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w ≤
      (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w :=
    Seminorm.le_def.mp (Finset.sup_mono
      (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
      (show S_np ⊆ S from Finset.subset_union_right)) w
  have hpre_pr : C_pr * C_b * (S_pr.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / Dn ≤
      C_pr * B₀ := by
    calc
      _ ≤ C_pr * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / Dn :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_pr (by positivity)) hDn.le
      _ = _ := by dsimp only [B₀]; ring
  have hpre_np : C_np * C_b * (S_np.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / Dn ≤
      C_np * B₀ := by
    calc
      _ ≤ C_np * C_b * (S.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / Dn :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_np (by positivity)) hDn.le
      _ = _ := by dsimp only [B₀]; ring
  have hprincipal : (c : ℝ) ^ (-(1 / 2 : ℝ)) * H * P ^ (-(1 / 2 : ℝ) + t) *
      ((c : ℝ) * K) ^ t ≤ 8 * E * M :=
    raw_dyadic_principal_factor_le hcR hP hH hK ht.le ht4
  have hnonprincipal : (Real.sqrt H / P) *
      (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * t) * P ^ t *
      K * (c : ℝ) ^ (2 * t) * (16 * (c : ℝ) * K ^ 2) ^ (t + 2 * t) *
      Real.sqrt (16 * (c : ℝ) * K ^ 2 + P) ≤ 768 * E * N :=
    raw_dyadic_nonprincipal_factor_le hcR hP hH hK ht.le ht4
  refine (hraw w A B H P K hA hB hHpos hP hKpos c c₁ hc hc₁ hcop hsf
    σH σK hσH hσK G hG R hR hRc C_b hC_b b hb).trans ?_
  calc
    _ = (C_pr * C_b * (S_pr.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / Dn) *
        ((c : ℝ) ^ (-(1 / 2 : ℝ)) * H * P ^ (-(1 / 2 : ℝ) + t) * ((c : ℝ) * K) ^ t) +
      ((1 / (2 * Real.pi)) ^ 2 : ℝ) *
        (C_np * C_b * (S_np.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)) w / Dn) *
        ((Real.sqrt H / P) * (1 + H ^ 3 / ((c : ℝ) * P * K ^ 2)) ^ (1 / 2 + 2 * t) *
          P ^ t * K * (c : ℝ) ^ (2 * t) * (16 * (c : ℝ) * K ^ 2) ^ (t + 2 * t) *
          Real.sqrt (16 * (c : ℝ) * K ^ 2 + P)) := by dsimp only [Dn]; ring
    _ ≤ (C_pr * B₀) * (8 * E * M) +
        ((1 / (2 * Real.pi)) ^ 2 : ℝ) * (C_np * B₀) * (768 * E * N) := by
      apply add_le_add
      · exact mul_le_mul hpre_pr hprincipal (by positivity) (by positivity)
      · exact mul_le_mul
          (mul_le_mul_of_nonneg_left hpre_np (sq_nonneg (1 / (2 * Real.pi))))
          hnonprincipal (by positivity) (by positivity)
    _ ≤ C * B₀ * E * (M + N) := by
      have hcross : 0 ≤ 8 * C_pr * B₀ * E * N +
          768 * ((1 / (2 * Real.pi)) ^ 2) * C_np * B₀ * E * M := by positivity
      calc
        _ ≤ (C_pr * B₀) * (8 * E * M) +
            ((1 / (2 * Real.pi)) ^ 2 : ℝ) * (C_np * B₀) * (768 * E * N) +
            (8 * C_pr * B₀ * E * N +
              768 * ((1 / (2 * Real.pi)) ^ 2) * C_np * B₀ * E * M) :=
          le_add_of_nonneg_right hcross
        _ = _ := by dsimp only [C]; ring
    _ = _ := by dsimp only [B₀, Dn, E, M, N, t]; ring

#print axioms raw_dyadic_epsilon_budget
#print axioms raw_dyadic_phase_ratio_le
#print axioms raw_dyadic_nonprincipal_small_power_le
#print axioms raw_dyadic_principal_small_power_le
#print axioms raw_dyadic_sqrt_add_le
#print axioms raw_dyadic_nonprincipal_sqrt_le
#print axioms raw_dyadic_principal_factor_le
#print axioms raw_dyadic_nonprincipal_factor_le
#print axioms rawPeriodicOriginalDyadicBlock_epsilon_absorbed_bound

end EllipticFirstMoment
