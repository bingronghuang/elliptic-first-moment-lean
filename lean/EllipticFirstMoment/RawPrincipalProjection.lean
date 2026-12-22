import EllipticFirstMoment.RawPrincipalDyadicBlock

set_option autoImplicit false

/-!
# Exact finite principal projection at the original gcd values

The pointwise projection computes both gcd values from the actual signed h.
The principal predicate is the equation at the actual least common multiple,
in the original χ,ξ,ψ order. Its finite sums are then reorganized into the
expanded block, retaining the r coprimality filter, Jacobi factor, Gauss
normalization, rational phase and outside positive k profile.

All statements here are exact finite identities. No reindexing identity or
analytic estimate is a caller hypothesis. The Fourier-scale substitution
and identification with the original unnormalized Poisson sum are separate.
This source awaits root-controlled compilation and axiom audit.
-/

namespace EllipticFirstMoment

open DirichletCharacter
open scoped BigOperators Classical SchwartzMap

/-- The first divisor is computed from the original signed frequency. -/
def rawPrincipalGcdIndex (Q : ℕ) [NeZero Q] (h : ℤ) : Q.divisors :=
  ⟨Int.gcd (h ^ 3) (Q : ℤ), Nat.mem_divisors.mpr ⟨by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using
      Nat.gcd_dvd_right (h ^ 3).natAbs Q, NeZero.ne Q⟩⟩

/-- The second divisor uses the actual quotient h/d₀. -/
def rawPrincipalPeriodicIndex (c d : ℕ) [NeZero c] (h : ℤ) :
    (c / c.gcd (cubeDivisorRoot d)).divisors :=
  ⟨Int.gcd (h / (cubeDivisorRoot d : ℤ))
      ((c / c.gcd (cubeDivisorRoot d) : ℕ) : ℤ),
    Nat.mem_divisors.mpr ⟨by
      simpa only [Int.gcd_def, Int.natAbs_natCast] using
        Nat.gcd_dvd_right (h / (cubeDivisorRoot d : ℤ)).natAbs
          (c / c.gcd (cubeDivisorRoot d)),
      (raw_periodic_reduced_period_pos c (cubeDivisorRoot d)).ne'⟩⟩

/-- The two actual gcd masks select exactly one dependent pair of
divisor indices, including at h=0. -/
theorem rawPrincipal_sum_gcd_masks {c Q : ℕ} [NeZero c] [NeZero Q]
    (h : ℤ)
    (F : (g : Q.divisors) → (c / c.gcd (cubeDivisorRoot g.val)).divisors → ℂ) :
    (∑ g : Q.divisors, ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
      if Int.gcd (h ^ 3) (Q : ℤ) = g.val ∧
        Int.gcd (h / (cubeDivisorRoot g.val : ℤ))
          ((c / c.gcd (cubeDivisorRoot g.val) : ℕ) : ℤ) = e.val then F g e else 0) =
      F (rawPrincipalGcdIndex Q h)
        (rawPrincipalPeriodicIndex c (rawPrincipalGcdIndex Q h).val h) := by
  let g0 := rawPrincipalGcdIndex Q h
  let e0 := rawPrincipalPeriodicIndex c g0.val h
  calc
    _ = ∑ e : (c / c.gcd (cubeDivisorRoot g0.val)).divisors,
        if Int.gcd (h ^ 3) (Q : ℤ) = g0.val ∧
          Int.gcd (h / (cubeDivisorRoot g0.val : ℤ))
            ((c / c.gcd (cubeDivisorRoot g0.val) : ℕ) : ℤ) = e.val
          then F g0 e else 0 := by
      apply Finset.sum_eq_single g0
      · intro g _ hne
        have hval : Int.gcd (h ^ 3) (Q : ℤ) ≠ g.val := by
          intro heq
          apply hne
          apply Subtype.ext
          exact heq.symm
        apply Finset.sum_eq_zero
        intro e _
        exact if_neg (fun hm => hval hm.1)
      · intro hnot
        exact (hnot (Finset.mem_univ g0)).elim
    _ = (if Int.gcd (h ^ 3) (Q : ℤ) = g0.val ∧
        Int.gcd (h / (cubeDivisorRoot g0.val : ℤ))
          ((c / c.gcd (cubeDivisorRoot g0.val) : ℕ) : ℤ) = e0.val
        then F g0 e0 else 0) := by
      apply Finset.sum_eq_single e0
      · intro e _ hne
        have hval : Int.gcd (h / (cubeDivisorRoot g0.val : ℤ))
            ((c / c.gcd (cubeDivisorRoot g0.val) : ℕ) : ℤ) ≠ e.val := by
          intro heq
          apply hne
          apply Subtype.ext
          exact heq.symm
        exact if_neg (fun hm => hval hm.2)
      · intro hnot
        exact (hnot (Finset.mem_univ e0)).elim
    _ = _ := if_pos ⟨rfl, rfl⟩

/-- Move an independent finite variable through a dependent pair of
finite fibers; the inner index type may depend on the outer index. -/
theorem rawPrincipal_sum_two_fibers_comm {α δ : Type*} {β : α → Type*}
    (A : Finset α) (B : (a : α) → Finset (β a)) (S : Finset δ)
    (F : (a : α) → β a → δ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B a, ∑ x ∈ S, F a b x) =
      ∑ x ∈ S, ∑ a ∈ A, ∑ b ∈ B a, F a b x := by
  calc
    _ = ∑ a ∈ A, ∑ x ∈ S, ∑ b ∈ B a, F a b x :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- Move an independent finite variable past the ξ,ψ,χ fibers. The
principal χ fiber may depend on ξ. -/
theorem rawPrincipal_sum_three_fibers_comm {α β γ δ : Type*}
    (A : Finset α) (B : Finset β) (C : α → Finset γ) (S : Finset δ)
    (F : α → β → γ → δ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ z ∈ C a, ∑ x ∈ S, F a b z x) =
      ∑ x ∈ S, ∑ a ∈ A, ∑ b ∈ B, ∑ z ∈ C a, F a b z x := by
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ x ∈ S, ∑ z ∈ C a, F a b z x :=
      Finset.sum_congr rfl (fun a _ =>
        Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
    _ = ∑ a ∈ A, ∑ x ∈ S, ∑ b ∈ B, ∑ z ∈ C a, F a b z x :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- The oscillator's signed quotient is exactly the original u/e
with u=h/d₀; no replacement by an absolute value is made. -/
theorem rawPrincipal_signed_quotient (d0 e : ℕ) (h : ℤ) :
    h / ((d0 * e : ℕ) : ℤ) = (h / (d0 : ℤ)) / (e : ℤ) := by
  rw [Nat.cast_mul, Int.ediv_ediv_of_nonneg (Nat.cast_nonneg d0)]

theorem rawPrincipalOscillation_original_quotient {c q m : ℕ}
    [NeZero c] [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (ξ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ c) (d e : ℕ) (h k : ℤ) (r : ℕ) :
    rawPrincipalOscillation χ ξ ψ d e h k r =
      rawPrincipalCubicPhase c h k r *
        ((star (χ (((h / (cubeDivisorRoot d : ℤ)) / (e : ℤ) : ℤ) : ZMod q))) ^ 3 *
          ξ (((h / (cubeDivisorRoot d : ℤ)) / (e : ℤ) : ℤ) : ZMod m)) *
        (χ (r : ZMod q) * ψ (r : ZMod c)) * rawPrincipalJacobiFactor c k r := by
  unfold rawPrincipalOscillation
  rw [rawPrincipal_signed_quotient]

/-- Principal projection in the original χ,ξ,ψ order at one possible
g,e pair. The actual pointwise indices are substituted below. -/
noncomputable def rawPrincipalProjectedBranchTerm
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c Q : ℕ} [NeZero c] [NeZero Q]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : Q.divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (h : ℤ) (r : ℕ) (b : ℕ → ℂ) : ℂ := by
  let q := Q / g.val
  let p := c / c.gcd (cubeDivisorRoot g.val)
  let m := p / e.val
  letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
  exact ∑ χ : DirichletCharacter ℂ q, ∑ ξ : DirichletCharacter ℂ m,
    ∑ ψ : DirichletCharacter ℂ c,
      if (changeLevel (Nat.dvd_lcm_left q m) χ)⁻¹ ^ 3 *
        changeLevel (Nat.dvd_lcm_right q m) ξ = 1 then
        rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e.val
          (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ *
          (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            (rawPrincipalNormalizedCoefficient b r *
              (RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
                rawPrincipalOscillation χ ξ ψ g.val e.val h k r)))
      else 0

/-- The literal principal predicate is exactly the previously defined
principal χ fiber, after commuting the finite character sums. -/
theorem rawPrincipalProjectedBranchTerm_eq_fiber
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c Q : ℕ} [NeZero c] [NeZero Q]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : Q.divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (h : ℤ) (r : ℕ) (b : ℕ → ℂ) :
    let q := Q / g.val
    let p := c / c.gcd (cubeDivisorRoot g.val)
    let m := p / e.val
    letI : NeZero q := ⟨(divisorQuotient_pos g).ne'⟩
    letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
    letI : NeZero m := ⟨(divisorQuotient_pos e).ne'⟩
    rawPrincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b =
      ∑ ξ : DirichletCharacter ℂ m, ∑ ψ : DirichletCharacter ℂ c,
        ∑ χ ∈ principalMellinCharacters q m ξ,
          rawOriginalCharacterCoeff G (cubeDivisorRoot g.val) e.val
            (cubeDivisorRoot g.val ^ 3 / g.val) k χ ξ ψ *
            (((P ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              (rawPrincipalNormalizedCoefficient b r *
                (RawDyadic.amplitude w X Y κ εH εK (|(h : ℝ)| / H, (r : ℝ) / P) *
                  rawPrincipalOscillation χ ξ ψ g.val e.val h k r))) := by
  unfold rawPrincipalProjectedBranchTerm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  simp only [principalMellinCharacters, Finset.sum_filter]

/-- The pointwise projection computes g and e from h rather than taking
them as hypotheses. The r mask and signed Jacobi factor are retained. -/
noncomputable def rawPrincipalPointwiseTerm
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (h k : ℤ) (r : ℕ) (b : ℕ → ℂ) : ℂ :=
  if hk : k = 0 then 0 else by
    letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    let g := rawPrincipalGcdIndex (c * k.natAbs ^ 2) h
    let e := rawPrincipalPeriodicIndex c g.val h
    exact if r.Coprime (c * k.natAbs ^ 2) then
      rawPrincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b else 0

/-- The original finite h,r order at each k, with the outside k profile. -/
noncomputable def rawPrincipalPointwiseBlock
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εH εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (S T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  ∑ k ∈ T, (RawDyadic.positiveProfile (|(k : ℝ)| / K) : ℂ) *
    ∑ h ∈ S, ∑ r ∈ R,
      rawPrincipalPointwiseTerm w X Y (|(k : ℝ)| / K) εH εK H P G h k r b

/-- The existing expanded branch is the finite h,r sum of the literal
principal projection, with the original two h masks and the r filter. -/
theorem rawPrincipalExpandedBranch_eq_projected_sum
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c n : ℕ} [NeZero c] [NeZero n]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : (c * n ^ 2).divisors)
    (e : (c / c.gcd (cubeDivisorRoot g.val)).divisors)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    let p := c / c.gcd (cubeDivisorRoot g.val)
    letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
    letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
    rawPrincipalExpandedBranch (m := p / e.val) w X Y κ εH εK H P G k g e.val S R b =
      ∑ h ∈ rawPrincipalHBranch S (c * n ^ 2) c g.val e.val,
        ∑ r ∈ R.filter (fun r => r.Coprime (c * n ^ 2)),
          rawPrincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b := by
  let p := c / c.gcd (cubeDivisorRoot g.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
  letI : NeZero (c * n ^ 2 / g.val) := ⟨(divisorQuotient_pos g).ne'⟩
  unfold rawPrincipalExpandedBranch
  simp only [rawPrincipalCharacterSum, Finset.mul_sum]
  simp_rw [rawPrincipalProjectedBranchTerm_eq_fiber]
  rw [rawPrincipal_sum_three_fibers_comm]
  apply Finset.sum_congr rfl
  intro h _
  exact rawPrincipal_sum_three_fibers_comm _ _ _ _ _

/-- Write the two actual h filters as masks before exchanging the
dependent divisor sums with the original h,r sums. -/
theorem rawPrincipalExpandedGcd_eq_projected_masks
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c n : ℕ} [NeZero c] [NeZero n]
    (G : ZMod c → ZMod c → ℂ) (k : ℤ) (g : (c * n ^ 2).divisors)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalExpandedGcd w X Y κ εH εK H P G k g S R b =
      ∑ e : (c / c.gcd (cubeDivisorRoot g.val)).divisors,
        ∑ h ∈ S, ∑ r ∈ R,
          if Int.gcd (h ^ 3) ((c * n ^ 2 : ℕ) : ℤ) = g.val ∧
            Int.gcd (h / (cubeDivisorRoot g.val : ℤ))
              ((c / c.gcd (cubeDivisorRoot g.val) : ℕ) : ℤ) = e.val then
            if r.Coprime (c * n ^ 2) then
              rawPrincipalProjectedBranchTerm w X Y κ εH εK H P G k g e h r b
            else 0
          else 0 := by
  let p := c / c.gcd (cubeDivisorRoot g.val)
  letI : NeZero p := ⟨(raw_periodic_reduced_period_pos c (cubeDivisorRoot g.val)).ne'⟩
  unfold rawPrincipalExpandedGcd
  apply Finset.sum_congr rfl
  intro e _
  letI : NeZero (p / e.val) := ⟨(divisorQuotient_pos e).ne'⟩
  rw [rawPrincipalExpandedBranch_eq_projected_sum]
  simp only [rawPrincipalHBranch, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : Int.gcd (h ^ 3) ((c * n ^ 2 : ℕ) : ℤ) = g.val ∧
      Int.gcd (h / (cubeDivisorRoot g.val : ℤ))
        ((c / c.gcd (cubeDivisorRoot g.val) : ℕ) : ℤ) = e.val
  · simp only [hh, true_and, ite_true]
  · simp only [hh, ite_false, Finset.sum_const_zero]

/-- Exact finite reassembly at one signed k. Its pointwise projection
computes both gcds from h, and no equality is supplied by the caller. -/
theorem rawPrincipalExpandedFrequency_eq_pointwise_sum
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y κ εH εK H P : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ) (k : ℤ)
    (S : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalExpandedFrequency w X Y κ εH εK H P G k S R b =
      ∑ h ∈ S, ∑ r ∈ R, rawPrincipalPointwiseTerm w X Y κ εH εK H P G h k r b := by
  by_cases hk : k = 0
  · subst k
    simp [rawPrincipalExpandedFrequency, rawPrincipalPointwiseTerm]
  · letI : NeZero k.natAbs := ⟨(Int.natAbs_pos.mpr hk).ne'⟩
    rw [rawPrincipalExpandedFrequency, dif_neg hk]
    simp_rw [rawPrincipalExpandedGcd_eq_projected_masks]
    rw [rawPrincipal_sum_two_fibers_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [rawPrincipal_sum_two_fibers_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [rawPrincipal_sum_gcd_masks]
    simp only [rawPrincipalPointwiseTerm, dif_neg hk]

/-- The pointwise principal projection and the expanded finite block
are equal, including the original outside positive k profile. -/
theorem rawPrincipalPointwiseBlock_eq_expanded
    (w : 𝓢(ℝ × ℝ, ℂ)) (X Y εH εK H P K : ℝ)
    {c : ℕ} [NeZero c] (G : ZMod c → ZMod c → ℂ)
    (S T : Finset ℤ) (R : Finset ℕ) (b : ℕ → ℂ) :
    rawPrincipalPointwiseBlock w X Y εH εK H P K G S T R b =
      rawPrincipalDyadicBlock w X Y εH εK H P K G S T R b := by
  unfold rawPrincipalPointwiseBlock rawPrincipalDyadicBlock
  apply Finset.sum_congr rfl
  intro k _
  rw [rawPrincipalExpandedFrequency_eq_pointwise_sum]

#print axioms rawPrincipalGcdIndex
#print axioms rawPrincipalPeriodicIndex
#print axioms rawPrincipal_sum_gcd_masks
#print axioms rawPrincipal_sum_two_fibers_comm
#print axioms rawPrincipal_sum_three_fibers_comm
#print axioms rawPrincipal_signed_quotient
#print axioms rawPrincipalOscillation_original_quotient
#print axioms rawPrincipalProjectedBranchTerm
#print axioms rawPrincipalProjectedBranchTerm_eq_fiber
#print axioms rawPrincipalPointwiseTerm
#print axioms rawPrincipalPointwiseBlock
#print axioms rawPrincipalExpandedBranch_eq_projected_sum
#print axioms rawPrincipalExpandedGcd_eq_projected_masks
#print axioms rawPrincipalExpandedFrequency_eq_pointwise_sum
#print axioms rawPrincipalPointwiseBlock_eq_expanded

end EllipticFirstMoment
