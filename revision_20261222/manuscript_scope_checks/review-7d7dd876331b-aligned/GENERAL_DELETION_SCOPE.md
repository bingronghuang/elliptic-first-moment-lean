# Actual Euler factors for arbitrary deletion integers

[Chinese companion](GENERAL_DELETION_SCOPE_ZH.md)

Reviewed manuscript SHA256: `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`.

This note concerns `eq:deletion` and `lem:deletion-bounds`. The manuscript and the sources certified by `revision-main-017` were not changed.

The new module is `EllipticFirstMoment.RevisionGeneralDeletion`. Its local polynomials are taken directly from mathlib's `WeierstrassCurve.localPolynomial`, using mathlib's chosen minimal Weierstrass equation over the finite completion associated with each rational prime. This includes 2 and 3; the short equation is not incorrectly treated as a minimal equation at those primes.

The actual deletion coefficients are defined by expanding a finite product. The new proofs identify the actual prime Dirichlet coefficient with the negative linear coefficient of the local polynomial, then normalize it by the square root of the prime. They prove the finite Dirichlet polynomial expansion at a complex variable, vanishing of coefficients unless $d\mid\operatorname{rad}(v)^2$, a pointwise majorant independent of the curve, and the bound by $F(v)$ for the weighted sum of absolute coefficients. No coprimality condition between $v$ and 6 is imposed. The final bound uses the paper's primitive, nonsingular integral short Weierstrass representatives; this module does not newly prove the full equivalence between arbitrary rational Weierstrass equations and those representatives.

The separately listed classical input `EllipticGoodReductionConductorInput` is used only to express the good reduction indicator as $p\nmid N_E$. It states that the actual minimal equation has good reduction exactly when the prime does not divide the conductor in the actual functional equation. It contains no estimate for deletion coefficients, is not used for their bounds, and does not add to the original 16 parameters of the upper and lower bound main theorem.

The source examined is J. H. Silverman, *The Arithmetic of Elliptic Curves*, second edition, Springer, 2009, Appendix C, §16. Page 449 defines the actual local Euler polynomials for the reduction types. Page 450 defines conductor exponents as $0$, $1$, and $2+\delta_v$ for good, multiplicative, and additive reduction, respectively, and gives the Ogg–Saito formula C.16.2. On page 451, C.16.3 states the actual functional equation using this arithmetic conductor. Together with the project's existing uniqueness theorem for the functional equation modulus, this supplies the conductor support identification used here. The wild ramification term at small primes does not alter the equivalence between good reduction and conductor exponent zero.

The Hasse input remains the existing `PrimeCubicHasseInput`. Through the existing divisor bound for actual coefficients, it gives $|\lambda_E(p)|\le2$. The deletion coefficient majorant and its product summation are supplied by new finite algebraic proofs. The mean and tail bounds for $F(v)$ use the already certified `LogDeletionAverage`; they are not introduced here as new curve-dependent estimate assumptions.

This supplement aligns existing mathematics with the scope of the revised text. It makes no claim of a new mathematical theorem or novelty.

The main declarations are listed below. Their namespace is `EllipticFirstMoment.RevisionGeneralDeletion`.

| Manuscript content | Lean declaration |
|---|---|
| Actual local polynomial and normalization | `actualLocalPolynomial_shape`, `actual_prime_coefficient`, `actualNormalizedLocalFactor_eq` |
| Complex Dirichlet expansion in `eq:deletion` | `actualDeletionProduct_eq_coeff_sum` |
| The $p^{-2s}$ factor expressed using the actual conductor | `actualDeletionProduct_eq_manuscript_product` |
| Vanishing unless $d\mid\operatorname{rad}(v)^2$ | `actualDeletionCoeff_zero_unless_dvd` |
| Pointwise majorant independent of the curve | `actualDeletionCoeff_abs_le` |
| `eq:rho-bound` for every $v$ | `actualDeletionCoeff_weighted_abs_sum_le` |

Final source SHA256: `a453bd0015e3a1a4cbcad65cf99a99336d9cb9819a0f5f44fa286fc00bcb699a`.

On 2026-12-22, the independent Lean source check exited with code 0; its log is `logs/revision-new-general-deletion-check-004.log`. The actual `lake build +EllipticFirstMoment.RevisionGeneralDeletion` also exited with code 0; the complete log is `logs/revision-new-general-deletion-lake-005.log` and ends with `Build completed successfully (8855 jobs).` For all 11 exported results in the module, `#print axioms` lists only `propext`, `Classical.choice`, and `Quot.sound`.

These are the new module's local build records. The final integrated scope is governed by the unified source snapshot and audit certificate; see the [supplementary result](../../latest_revision/RESULT.md). Failed development runs 002 and 003 are not certification evidence. The [latest manuscript scope](../../../docs/LATEST_MANUSCRIPT.md) records the remaining arbitrary-weight, remark, and BSD object boundaries.

