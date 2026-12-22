import EllipticFirstMoment.DeletionPrimes

set_option autoImplicit false

/-! Register the already proved primality of a deletion-prime label.
This supplies the finite-field coefficient's existing Fact parameter.
No new mathematical input is introduced. -/

namespace EllipticFirstMoment.EulerDeletion

instance deletionPrimeFact (v : ℕ) (p : DeletionPrime v) : Fact p.val.Prime :=
  ⟨primeLabel_prime v p⟩

#print axioms deletionPrimeFact

end EllipticFirstMoment.EulerDeletion
