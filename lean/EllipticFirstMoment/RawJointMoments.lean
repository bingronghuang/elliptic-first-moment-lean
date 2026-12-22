import EllipticFirstMoment.ActualJointRealLargeSieve
import EllipticFirstMoment.DirichletCubicMoment
import EllipticFirstMoment.RawPrincipalCommonPolynomial
import EllipticFirstMoment.TrueLModulus

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# Both actual moments in the long central block

The first moment is the original inverse cubic character at its actual
least common multiple, summed jointly over the positive k frequencies
and their characters. The second is the literal filtered r polynomial
with its signed Jacobi coefficient. Its fixed common coefficient is
proved to be the original normalized squarefree Gauss coefficient.

The support has width four, exactly as the smooth raw profile. The
classical inputs are the recorded Dirichlet mean square and Gallagher
hybrid large sieve. No joint block estimate is supplied as a premise.
The central integral and final long mean are subsequent conclusions.
Source awaiting root-controlled compilation and dependency review.
-/

namespace EllipticFirstMoment

open DirichletCharacter MeasureTheory
open scoped BigOperators Classical

namespace RawJoint

/-- The actual h-side L function, extended by zero at invalid moduli.
Every use below proves positivity of both moduli on its actual support. -/
noncomputable def criticalL {c g m : ℕ} (ξ : DirichletCharacter ℂ m)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) (t : ℝ) : ℂ := by
  exact if h : 0 < c * x.1 ^ 2 / g ∧ 0 < m then by
    letI : NeZero (c * x.1 ^ 2 / g) := ⟨h.1.ne'⟩
    letI : NeZero m := ⟨h.2.ne'⟩
    letI : NeZero ((c * x.1 ^ 2 / g).lcm m) :=
      ⟨Nat.lcm_ne_zero h.1.ne' h.2.ne'⟩
    exact dirichletCriticalL
      ((changeLevel (Nat.dvd_lcm_left (c * x.1 ^ 2 / g) m) x.2)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right (c * x.1 ^ 2 / g) m) ξ) t
  else 0

/-- The actual h moment has one frequency-count factor K, rather than
being estimated separately after Cauchy at each k. All characters,
including principal characters on the central line, are allowed. -/
theorem criticalL_joint_moment
    (hMS : DirichletMeanSquareInput) (c₀ : ℕ) (hc₀ : 0 < c₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c c₁ g e : ℕ) [NeZero c], c = c₀ * c₁ → 0 < c₁ →
        c₀.Coprime c₁ → Squarefree c₁ → 0 < g →
        e ∣ c / c.gcd (cubeDivisorRoot g) →
      ∀ ξ : DirichletCharacter ℂ (c / c.gcd (cubeDivisorRoot g) / e),
      ∀ S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)),
        (∀ x ∈ S, 0 < x.1) → (∀ x ∈ S, g ∣ c * x.1 ^ 2) →
      ∀ K T : ℝ, 0 < K → 1 ≤ T → (∀ x ∈ S, (x.1 : ℝ) ≤ 4 * K) →
      (∑ x ∈ S, ∫ t : ℝ in Set.Icc (-T) T, ‖criticalL ξ x t‖ ^ 2) ≤
        C * K * ((16 * (c : ℝ) * K ^ 2 / (g : ℝ)) * T) ^ (1 + η) := by
  obtain ⟨C₀, hC₀, hmean⟩ := lifted_cube_L_mean_square hMS c₀ hc₀ hη
  refine ⟨4 * C₀, by positivity, ?_⟩
  intro c c₁ g e _ hc hc₁ hcop hsf hg he ξ S hpos hdiv K T hK hT hsize
  let N := S.image Sigma.fst
  let m := c / c.gcd (cubeDivisorRoot g) / e
  have hp : 0 < c / c.gcd (cubeDivisorRoot g) :=
    raw_periodic_reduced_period_pos c (cubeDivisorRoot g)
  have he0 : 0 < e := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hp.ne' he)
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hp he) he0
  letI : NeZero m := ⟨hm.ne'⟩
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hN (n : ℕ) (hn : n ∈ N) :
      0 < n ∧ g ∣ c * n ^ 2 ∧ (n : ℝ) ≤ 4 * K := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨hpos x hx, hdiv x hx, hsize x hx⟩
  have hcardNat : N.card ≤ ⌊4 * K⌋₊ := by
    have hsub : N ⊆ Finset.Icc 1 ⌊4 * K⌋₊ := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨(hN n hn).1, Nat.le_floor (hN n hn).2.2⟩
    simpa using Finset.card_le_card hsub
  have hcard : (N.card : ℝ) ≤ 4 * K :=
    (Nat.cast_le.mpr hcardNat).trans (Nat.floor_le (by positivity))
  let M := C₀ * ((16 * (c : ℝ) * K ^ 2 / (g : ℝ)) * T) ^ (1 + η)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hsingle (n : ℕ) (hn : n ∈ N) :
      (∑ χ : DirichletCharacter ℂ (c * n ^ 2 / g),
        ∫ t : ℝ in Set.Icc (-T) T,
          ‖criticalL ξ (⟨n, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) t‖ ^ 2) ≤ M := by
    have hQ : 0 < c * n ^ 2 := Nat.mul_pos (NeZero.pos c) (pow_pos (hN n hn).1 2)
    have hq : 0 < c * n ^ 2 / g := Nat.div_pos (Nat.le_of_dvd hQ (hN n hn).2.1) hg
    letI : NeZero (c * n ^ 2 / g) := ⟨hq.ne'⟩
    letI : NeZero ((c * n ^ 2 / g).lcm m) := ⟨Nat.lcm_ne_zero hq.ne' hm.ne'⟩
    have hℓ := true_mellin_modulus_le hc hc₀ hc₁ hcop hsf (hN n hn).1 (hN n hn).2.1 he
    have hh := hmean (c * n ^ 2 / g) ((c * n ^ 2 / g).lcm m)
      (Nat.dvd_lcm_left _ _) hℓ Finset.univ
      (changeLevel (Nat.dvd_lcm_right _ _) ξ) T hT
    have hquot : ((c * n ^ 2 / g : ℕ) : ℝ) * (g : ℝ) = (c : ℝ) * (n : ℝ) ^ 2 := by
      exact_mod_cast Nat.div_mul_cancel (hN n hn).2.1
    have hqbound : ((c * n ^ 2 / g : ℕ) : ℝ) ≤ 16 * (c : ℝ) * K ^ 2 / (g : ℝ) := by
      apply (le_div_iff₀ hgR).mpr
      rw [hquot]
      calc
        _ ≤ (c : ℝ) * (4 * K) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg n) (hN n hn).2.2 2) (Nat.cast_nonneg c)
        _ = _ := by ring
    have hactual :
        (∑ χ : DirichletCharacter ℂ (c * n ^ 2 / g),
          ∫ t : ℝ in Set.Icc (-T) T,
            ‖criticalL ξ (⟨n, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) t‖ ^ 2) ≤
          C₀ * (((c * n ^ 2 / g : ℕ) : ℝ) * T) ^ (1 + η) := by
      have hvalid : 0 < c * n ^ 2 / g ∧
          0 < c / c.gcd (cubeDivisorRoot g) / e := ⟨hq, hm⟩
      simpa only [criticalL, m, dif_pos hvalid] using hh
    exact hactual.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right hqbound hT0.le) (by positivity)) hC₀.le)
  have hsub : S ⊆ N.sigma (fun n => (Finset.univ : Finset (DirichletCharacter ℂ (c * n ^ 2 / g)))) := by
    intro x hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_univ _⟩
  calc
    _ ≤ ∑ x ∈ N.sigma (fun n => (Finset.univ : Finset (DirichletCharacter ℂ (c * n ^ 2 / g)))),
        ∫ t : ℝ in Set.Icc (-T) T, ‖criticalL ξ x t‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => integral_nonneg (fun _ => sq_nonneg _))
    _ = ∑ n ∈ N, ∑ χ : DirichletCharacter ℂ (c * n ^ 2 / g),
        ∫ t : ℝ in Set.Icc (-T) T,
          ‖criticalL ξ (⟨n, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) t‖ ^ 2 :=
      Finset.sum_sigma _ _ _
    _ ≤ ∑ _n ∈ N, M := Finset.sum_le_sum hsingle
    _ = (N.card : ℝ) * M := by simp
    _ ≤ (4 * K) * M := mul_le_mul_of_nonneg_right hcard hM
    _ = _ := by dsimp only [M]; ring

/-- The literal r polynomial from the raw signed Mellin row. -/
noncomputable def originalPolynomial {c g : ℕ} [NeZero c]
    (neg : Bool) (ψ : DirichletCharacter ℂ c) (b : ℕ → ℂ) (R : Finset ℕ)
    (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) (z : ℂ) : ℂ :=
  dirichletPolynomial x.2
    (RawMellin.commonCoefficient b (if neg then -(x.1 : ℤ) else (x.1 : ℤ)) ψ)
    (R.filter (fun r => r.Coprime (c * x.1 ^ 2))) z

/-- The manuscript's common-coefficient hybrid moment, now for the
original signed Jacobi polynomial and the actual width-four k support. -/
theorem originalPolynomial_joint_moment
    (hLS : GallagherHybridLargeSieveInput) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c c₁ g : ℕ) [NeZero c] [NeZero g],
        c = (2 ^ 7 * 3 ^ 7) * c₁ → Squarefree c₁ → 8 ∣ c →
      ∀ (neg : Bool) (ψ : DirichletCharacter ℂ c),
      ∀ S : Finset (Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)),
        (∀ x ∈ S, 0 < x.1) → (∀ x ∈ S, g ∣ c * x.1 ^ 2) →
        (∀ x ∈ S, ∀ [NeZero (c * x.1 ^ 2 / g)], gaussSum x.2 ZMod.stdAddChar ≠ 0) →
      ∀ K P T : ℝ, 0 < K → 0 < P → 1 ≤ T → (∀ x ∈ S, (x.1 : ℝ) ≤ 4 * K) →
      ∀ R : Finset ℕ,
        (∀ r ∈ R, P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P ∧ Squarefree r ∧ r.Coprime 6) →
      ∀ b : ℕ → ℂ, ∀ A : ℝ, 0 ≤ A → (∀ r ∈ R, ‖b r‖ ≤ A) →
      ∀ z : ℂ, z.re = 1 / 2 →
      (∑ x ∈ S, ∫ t : ℝ in Set.Icc (-T) T,
        ‖originalPolynomial neg ψ b R x (z + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C * ((c * g : ℕ) : ℝ) ^ η * ((c : ℝ) ^ 2 * K ^ 4 * T + P) * A ^ 2 := by
  obtain ⟨C₀, hC₀, hlarge⟩ := actual_joint_hybrid_real_dyadic hLS hη
  refine ⟨16 * C₀, by positivity, ?_⟩
  intro c c₁ g _ _ hc hsf hc8 neg ψ S hpos hdiv hgauss K P T hK hP hT hsize R hR b A hA hb z hz
  let v : ℕ → ℕ := fun n => if hn : 0 < n then rawPrincipalTwoAdicOrder c ⟨n, hn⟩ else 0
  let m : ℕ → ℕ := fun n => if hn : 0 < n then rawPrincipalOddPart c ⟨n, hn⟩ else 1
  have hm0 (n : ℕ) : m n ≠ 0 := by
    dsimp only [m]
    split_ifs with hn
    · exact (rawPrincipalOddPart_spec c ⟨n, hn⟩).2.1
    · exact one_ne_zero
  letI : ∀ n, NeZero (m n) := fun n => ⟨hm0 n⟩
  have hm (n : ℕ) : 8 * m n ∣ c * n ^ 2 := by
    by_cases hn : 0 < n
    · simpa only [m, dif_pos hn, PNat.mk_coe] using
        rawPrincipalOddPart_modulus_dvd c hc8 ⟨n, hn⟩
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      simp only [hn0, pow_succ, pow_zero, mul_zero, dvd_zero]
  let θ := denominatorTwistedCharacterTotal c g (denominatorReciprocityTwists c neg v m hm ψ)
  have heq (x : Σ n : ℕ, DirichletCharacter ℂ (c * n ^ 2 / g)) (hx : x ∈ S) (s : ℂ) :
      originalPolynomial neg ψ b R x s =
        dirichletPolynomial (θ x) (rawPrincipalNormalizedCoefficient b) R s := by
    have hQ : 0 < c * x.1 ^ 2 := Nat.mul_pos (NeZero.pos c) (pow_pos (hpos x hx) 2)
    let y : PrincipalGaussFamilyDatum c :=
      ⟨⟨x.1, hpos x hx⟩, ⟨⟨g, Nat.mem_divisors.mpr ⟨hdiv x hx, hQ.ne'⟩⟩, x.2⟩⟩
    have hh := rawPrincipal_signed_common_polynomial_eq c hc8 neg y ψ b R
      (fun r hr => ⟨Nat.cast_pos.mp (hP.trans (hR r hr).1), (hR r hr).2.2⟩) s
    have hθ : θ x = principalGaussFamilyCharacter neg
        (rawPrincipalTwoAdicOrder c) (rawPrincipalOddPart c)
        (rawPrincipalOddPart_modulus_dvd c hc8) ψ y := by
      simp only [θ, denominatorTwistedCharacterTotal, dif_pos (hdiv x hx),
        denominatorReciprocityTwists, principalGaussFamilyCharacter,
        denominatorTwistedCharacter, v, m, dif_pos (hpos x hx), y, PNat.mk_coe] <;> rfl
    rw [hθ]
    exact hh
  have hcoeff (r : ℕ) (hr : r ∈ R) : ‖rawPrincipalNormalizedCoefficient b r‖ ≤ A := by
    rw [rawPrincipalNormalizedCoefficient_norm b (Nat.cast_pos.mp (hP.trans (hR r hr).1))
      (hR r hr).2.2.1 (hR r hr).2.2.2]
    exact hb r hr
  have hlargeActual := hlarge c c₁ g hc hsf neg v m hm ψ S hpos hdiv hgauss
    (2 * K) P (by positivity) hP (fun x hx => by linarith [hsize x hx]) T hT R
    (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1⟩)
    (rawPrincipalNormalizedCoefficient b) A hA hcoeff z hz
  have hidentity :
      (∑ x ∈ S, ∫ t : ℝ in Set.Icc (-T) T,
        ‖originalPolynomial neg ψ b R x (z + (t : ℂ) * Complex.I)‖ ^ 2) =
      ∑ x ∈ S, ∫ t : ℝ in Set.Icc (-T) T,
        ‖dirichletPolynomial (θ x) (rawPrincipalNormalizedCoefficient b) R
          (z + (t : ℂ) * Complex.I)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t =>
      congrArg (fun w : ℂ => ‖w‖ ^ 2) (heq x hx (z + (t : ℂ) * Complex.I))
  rw [hidentity]
  apply hlargeActual.trans
  have hshape : (c : ℝ) ^ 2 * (2 * K) ^ 4 * T + P ≤
      16 * ((c : ℝ) ^ 2 * K ^ 4 * T + P) := by
    nlinarith
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hshape
      (show 0 ≤ C₀ * ((c * g : ℕ) : ℝ) ^ η by positivity)) (sq_nonneg A)
  convert hh using 1 <;> ring

#print axioms criticalL
#print axioms criticalL_joint_moment
#print axioms originalPolynomial
#print axioms originalPolynomial_joint_moment

end RawJoint
end EllipticFirstMoment
