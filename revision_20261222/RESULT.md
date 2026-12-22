# Historical result: logarithmic upper and lower bounds

This note records `revision-main-017`, the original audit of the improved logarithmic bounds. The later manuscript with TeX hash `7d7dd876331b…` retains the main statement but reorganizes the exposition and adds standalone lemmas. Its scope is described separately in the [current coverage statement](../PAPER_COVERAGE.md), [latest manuscript note](../docs/LATEST_MANUSCRIPT.md), and [supplementary audit result](latest_revision/RESULT.md). The 017 certificate does not cover files added afterward. The [Chinese historical note](RESULT_ZH.md) is retained.

Within the declared scope, the project's theorems supply the paper's key estimates and deductions. Classical upstream results remain explicit inputs with documented sources. For the height family of actual primitive, nonsingular integral short Weierstrass models, the verified bounds are

$$
\frac{X^{5/6}}{(\log X)^{101/18+\varepsilon}}
\ll_\varepsilon \sum_{E\in\mathcal E(X)} L(1/2,E)
\ll X^{5/6}\sqrt{\log X}\log\log X.
$$

For each `ε > 0`, the lower-bound constant and threshold are positive and explicitly quantified; the upper bound likewise has a positive constant and threshold. The conclusion holds for every sufficiently large real `X`. The certified TeX snapshot has SHA256 `ecf949d30c51925347ea938d716bca12219f2966903be9ffb73713c17d9e362f`. This verification did not modify the original manuscript.

An earlier comparison, `current-001`, concerned only TeX SHA256 `6da996317c5ce2178efa7ce87474edf5ec95e3ba173dfabe2c48aa8421877950`. After excluding the unverified GRH material and a pagination instruction and normalizing line endings, that snapshot agreed with the certified text. This historical finding does not describe the later `7d7dd876331b…` manuscript. The hashes, diff, and earlier snapshot are recorded in the [Chinese comparison note](CURRENT_MANUSCRIPT_SCOPE_ZH.md).

## Final statement and evidence

The combined endpoint is `EllipticFirstMoment.actual_first_moment_logarithmic_statement`. Its full type has only the 16 named classical inputs. It has no additional assumptions for the paper's first moment, long means, covariance, conductor tails, signed dual term, transfer, or parameter choices. See the [upstream input list](../docs/UPSTREAM.md) for sources and adaptations, and the [proof map](REVISED_PROOF_MAP.md) for the individual steps.

The successful record is `verification_runs/revision-main-017/`:

- [Certificate](verification_runs/revision-main-017/certificate.json): machine-check record and full certified source hashes.
- [Run result](verification_runs/revision-main-017/result.json): build and independent endpoint-audit exit codes, both 0.
- [Build log](verification_runs/revision-main-017/build.log): the actual Lake build.
- [Endpoint log](verification_runs/revision-main-017/endpoints.log): full types, classical input definitions, and axiom output.
- [Post-build checks](verification_runs/revision-main-017/after.json): unchanged sources and import graph.

The import closure contains 619 project modules. The source scan found no `sorry`, `admit`, unproved `axiom` declarations, `unsafe`, or `native_decide`. All 8 audited endpoints use only `propext`, `Classical.choice`, and `Quot.sound`. This axiom list does not discharge the explicit classical parameters; it must be read together with the full theorem types.

The pinned compiler is Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and the mathlib commit is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The audit checked all pinned dependency commits and their tracked-file state before and after the build.

## Reproduction and archive

From `lean/`, build the historical target explicitly:

```bash
lake build +EllipticFirstMoment.LogRevision
```

To repeat the full source, environment, type, and axiom audit after restoring dependencies, run the portable wrapper from the repository root with an unused tag:

```bash
bash scripts/reproduce.sh rerun-001
```

Each run uses a new directory and does not overwrite old records. The [reproduction guide](../docs/REPRODUCING.md) covers setup and the separate latest audit.

The [verified source archive](revision-main-017-verified-sources.zip) contains the mathematical sources and audit evidence. The 629 certified files were checked again against their SHA256 hashes inside the archive. Dependency packages are restored from their pinned versions rather than included in the ZIP. The ZIP SHA256 is `b40ed886759dd04c534a1c6c0dc68b07488498f3ebadc6443c99e70007cc8d7a`.

## Scope boundaries

The main proof chain includes the paper's precise coefficients, short moments, long means, covariance, conductor tails, all actual dual terms, twisting multiplicities, transfer to primitive curves, and final parameter choices. It therefore covers the analytic deductions in the stated theorem, beyond the arithmetic of the final exponents.

All remarks are outside the requested verification scope. The formal implication for the PPVW/BSD application also passed, but it retains the stated external Sha-group identification and BSD/PPVW inputs. It does not construct and identify the actual elliptic-curve Sha group in Lean. The earlier `phase2_007` certificate and sources remain unchanged. For additions in the later manuscript, use the [latest result](latest_revision/RESULT.md).
