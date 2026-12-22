# Proof coverage

This page describes the current certification scope. The original logarithmic proof is recorded in `revision-main-017`; the supplement is recorded in `latest-main-001`. The manuscript correspondence uses the TeX snapshot with SHA256 `7d7dd876331bc9d555a314e7d04054410cf75b7a604cc5e17bd4fec896e26192`.

## Main theorem and proof chain

The final declaration is `EllipticFirstMoment.actual_first_moment_logarithmic_statement`. It gives the unconditional upper and lower bounds on the sum of actual central values over primitive, nonsingular integral short models, with complete constant and threshold quantifiers. Its only external mathematical assumptions are the [16 named classical inputs](docs/UPSTREAM.md).

| Part of the argument | Formalized content |
|---|---|
| Models and coefficients | The finite short-model family, primitive scaling, actual local coefficients, and their agreement with the coefficient model used in the proof. |
| Polynomial and long means | The polynomial moments, the actual twisted and untwisted long means, and the passage to the smoothing used in the main theorem. |
| Upper bound | The logarithmic second moment, Euler deletion, the treatment of varying dual lengths, and the complete upper bound. |
| Covariance and conductor tails | The actual local averages and covariance estimates, conductor tail counting, and logarithmic estimates. |
| Lower bound | Signed dual estimates over all required scaling ranges, twist multiplicity, transfer to primitive models, the central tail, and the final choice of height and logarithmic parameters. |
| Euler deletion supplement | Actual finite Euler deletion for every positive integer, including primes 2 and 3: coefficient expansion, support, pointwise bounds, and weighted absolute coefficient sums. |
| BSD/PPVW application | The conditional connection from the first moment theorem, with the external Sha and BSD identification boundaries stated below. |

The first moment, long means, covariance, conductor tails, signed dual estimates, transfer, and parameter optimization are project conclusions, not additional premises of the final theorem. The classical results and their general adaptations are explicit inputs rather than project proofs.

For individual declarations and manuscript labels, use the [logarithmic proof map](revision_20261222/REVISED_PROOF_MAP.md), [latest manuscript comparison](docs/LATEST_MANUSCRIPT.md), and [lower-bound correspondence](revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/LOWER_MAPPING.md).

## Exact boundaries

- All manuscript remarks are outside certification, including `rem:rh-upper`, `rem:recent-bsd`, and `rem:derivative-moment`. No claim is made that any remark has been verified.
- The arbitrary smooth three-variable weight in the new standalone `lem:raw-fourier-block` has not been formalized in its full generality. The actual Poisson/Fourier weights needed for the main theorem are covered. See [General weights](revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/GENERAL_WEIGHT_SCOPE.md).
- The Euler deletion supplement uses a separately printed classical input to identify good reduction with nondivisibility by the arithmetic conductor. Its coefficient bounds do not require this additional identification, and the original main theorem still has 16 classical inputs. See [Euler deletion](revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/GENERAL_DELETION_SCOPE.md).
- The BSD application uses supplied external abelian groups and an external BSD proposition. Their identification with fully constructed actual Sha groups and the full BSD statement remains outside the formalization. The application also retains the stated family-counting and PPVW inputs.
- The theorem sums over the precise family of short models defined in Lean. The classical identification of arbitrary geometric elliptic-curve isomorphisms with rational Weierstrass changes is an external object boundary.

## Evidence and versions

The [original certificate](revision_20261222/verification_runs/revision-main-017/certificate.json) and [supplement certificate](revision_20261222/latest_revision/verification_runs/latest-main-001/certificate.json) record successful builds, independent declaration and axiom checks, and unchanged certified sources before and after the checks. The [reproduction guide](docs/REPRODUCING.md) explains how to verify the archive or generate a fresh audit.

The former accumulated coverage index is retained as a [supplementary historical record](PAPER_COVERAGE.zh-CN.md), with a Chinese introduction and mixed-language development notes. Its intermediate statuses concern older snapshots and are not a substitute for the current scope above. Additional historical records are listed in the [archive guide](docs/ARCHIVE.md).
