# Lean verification of the elliptic curve first moment

[Chinese version](README.zh-CN.md)

This repository contains Lean proofs of the unconditional upper and lower bounds in *Elliptic curve first moment*, together with explicit classical inputs, references, and reproducible audit records. The main theorem is proved relative to 16 named classical inputs. The current manuscript supplement also verifies finite Euler deletion for every positive integer, including factors at 2 and 3.

## Verified statement

Let $\mathcal E(X)$ be the family of primitive, nonsingular integral short models
$E_{a,b}:y^2=x^3+ax+b$ with height
$h(E)=\max(4\lvert a\rvert^3,27b^2)\le X$.
Here primitive means that no prime $p$ satisfies both $p^4\mid a$ and $p^6\mid b$.
With the analytic normalization having central point $1/2$, the verified conclusion is

$$
\frac{X^{5/6}}{(\log X)^{101/18+\varepsilon}}
\ll_\varepsilon
\sum_{E\in\mathcal E(X)}L(1/2,E)
\ll X^{5/6}\sqrt{\log X}\log\log X.
$$

The lower bound holds for every $\varepsilon>0$. The formal statement includes positive constants and thresholds, and applies to every sufficiently large real $X$:

```lean
EllipticFirstMoment.actual_first_moment_logarithmic_statement
```

The proof connects the actual central values, local coefficients, long means, covariance, conductor tails, signed dual sums, twist multiplicities, and transfer to primitive models. These estimates are proved in the project; they are not additional assumptions of the final theorem. The 16 classical inputs and their stated adaptations are listed in [Classical inputs and references](docs/UPSTREAM.md).

## Scope

**All manuscript remarks are outside the certification scope. This repository does not claim to verify any remark.** This includes the remarks on the GRH upper bound without logarithmic factors, recent BSD results, and central derivatives.

The standalone dyadic block lemma in the latest manuscript allows an arbitrary smooth weight $W(h,k,r)$. That full generality has not been formalized. The actual Poisson/Fourier weights used in the main theorem are covered by the verified proof; see [General weights](revision_20261222/manuscript_scope_checks/review-7d7dd876331b-aligned/GENERAL_WEIGHT_SCOPE.md).

The conditional BSD/PPVW application has been checked with explicit external objects and assumptions. The supplied external Sha groups and BSD proposition have not been identified in Lean with fully constructed Tate–Shafarevich groups and the complete BSD statement. This boundary is described in [Classical inputs and references](docs/UPSTREAM.md).

The correspondence between manuscript statements and Lean declarations is documented separately. Lean checks the formal declarations and their proofs; it does not parse or certify the TeX manuscript.

## Reading guide

| Document | Contents |
|---|---|
| [Proof coverage](PAPER_COVERAGE.md) | Main proof chain, formal endpoints, and scope boundaries. |
| [Latest manuscript](docs/LATEST_MANUSCRIPT.md) | Version comparison and the verified Euler deletion supplement. |
| [Classical inputs and references](docs/UPSTREAM.md) | The 16 explicit inputs, precise sources, standard adaptations, and application assumptions. |
| [Reproducing the checks](docs/REPRODUCING.md) | Dependency restoration, builds, declaration checks, and new audit runs. |
| [Proof map](revision_20261222/REVISED_PROOF_MAP.md) | The logarithmic proof and its Lean declarations, with the original version identified. |
| [Archive guide](docs/ARCHIVE.md) | Frozen evidence and supplementary historical records. |

English is the primary documentation language. Chinese translations and historical notes are supplementary. Certified source files, manuscript snapshots, and audit logs retain their original bytes.

## Audit evidence

| Record | Coverage | Result |
|---|---|---|
| [revision-main-017](revision_20261222/verification_runs/revision-main-017/certificate.json) | 619 project modules, 629 certified files, 8 endpoints, 24 printed definitions | Lake build and independent Lean checks both exited 0. |
| [latest-main-001](revision_20261222/latest_revision/verification_runs/latest-main-001/certificate.json) | 621 project modules, 636 certified files, 15 endpoints, 28 printed definitions | Lake build and independent Lean checks both exited 0; the original certified files and certificate were unchanged. |

The audited source closure contains no `sorry`, `admit`, unproved mathematical `axiom`, `unsafe`, or `native_decide`. The endpoint axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The classical inputs remain explicit theorem parameters; the axiom reports must be read together with the full declaration types.

The supplement's [build log](revision_20261222/latest_revision/verification_runs/latest-main-001/build.log), [full declarations and axiom output](revision_20261222/latest_revision/verification_runs/latest-main-001/endpoints.log), and [result summary](revision_20261222/latest_revision/RESULT.md) are included. The earlier `revision-main-017` tag remains available; `manuscript-7d7dd876` identifies the manuscript supplement.

## Versions and quick start

| Component | Pinned version |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` |
| Lean commit | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| mathlib commit | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

In Linux or WSL with elan installed, run from the repository root:

```bash
cd lean
lake exe cache get
lake build +EllipticFirstMoment.RevisionManuscriptAudit
cd ..
python3 scripts/check_archive.py --certificate revision_20261222/latest_revision/verification_runs/latest-main-001/certificate.json
```

To generate a fresh full audit, choose an unused run name:

```bash
bash scripts/reproduce_latest.sh latest-rerun-001
```

To reproduce only the original main theorem record, use `lake build +EllipticFirstMoment.LogRevision` and `bash scripts/reproduce.sh rerun-001`. See [Reproducing the checks](docs/REPRODUCING.md) for the complete procedure. `.gitattributes` disables automatic line ending conversion so that Git preserves the certified bytes.
