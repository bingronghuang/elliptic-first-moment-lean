# Reproducing the verification

The latest audit target is `EllipticFirstMoment.RevisionManuscriptAudit`. It imports the original logarithmic bounds and their conditional applications, together with the supplementary Euler-deletion results for general natural-number scaling parameters. The successful record is [`latest-main-001`](../revision_20261222/latest_revision/verification_runs/latest-main-001/certificate.json).

The original target, `EllipticFirstMoment.LogRevision`, and its [`revision-main-017`](../revision_20261222/verification_runs/revision-main-017/certificate.json) record remain unchanged. See [the latest manuscript scope](LATEST_MANUSCRIPT.md) for the distinction between the two audits. A [Chinese reproduction guide](REPRODUCING.zh-CN.md) is also retained.

## Environment and dependencies

Use Linux or WSL with Git, Python 3, Bash, and elan. The toolchain and all package dependencies are pinned by `lean/lean-toolchain`, `lean/lakefile.toml`, and `lean/lake-manifest.json`.

| Component | Pinned version |
|---|---|
| Toolchain | `leanprover/lean4:v4.36.0` |
| Lean commit | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| mathlib commit | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

After cloning, run the following from the repository root:

```bash
cd lean
lake exe cache get
```

Lake restores the pinned packages, and mathlib's cache command downloads precompiled dependencies. This requires network access. Dependencies without an available cache may need to be compiled locally. Downloaded packages and build products are stored under `lean/.lake/` and are not tracked in this repository.

## Build and inspect the latest declarations

From `lean/`, run:

```bash
lake build +EllipticFirstMoment.RevisionManuscriptAudit
lake env lean ../revision_20261222/latest_revision/verification_runs/latest-main-001/AuditEndpoints.lean
```

The first command builds the target and its imports. The second starts a fresh Lean process and prints 28 definitions, the full types of 15 endpoints, and their `#print axioms` results. Always name the target explicitly: the historical default target in `lakefile.toml` is still `EllipticFirstMoment`.

Classical upstream results appear as explicit parameters in the theorem types. An axiom list containing only `propext`, `Classical.choice`, and `Quot.sound` does not mean that those parameters were proved in Lean. Read the complete types together with the [upstream input list](UPSTREAM.md).

## Check the archived evidence without compiling

From the repository root, run:

```bash
python3 scripts/check_archive.py --certificate revision_20261222/latest_revision/verification_runs/latest-main-001/certificate.json
```

This checks the certified file hashes, source scan, and evidence logs without compiling. The latest certificate covers 636 files and a closure of 621 project modules. Its hash checks also include all 629 files covered by the original 017 certificate and the original certificate itself.

To compare the certified bytes with the files stored in a Git commit, add `--git-ref HEAD`. Git attributes disable text conversion for this repository so that checkout does not invalidate the recorded SHA256 hashes.

## Generate a new complete audit

After restoring dependencies, run the following from the repository root, choosing an unused tag:

```bash
bash scripts/reproduce_latest.sh latest-rerun-001
```

The wrapper first checks the original 017 archive. It then uses elan, from `lean/`, to locate the pinned compiler and supplies that location to `scripts/verify_latest_revision.py`. This overrides the historical machine-specific compiler paths; those paths need not exist on the new machine.

The audit checks the frozen TeX hash, compiler version and commit, pinned dependency revisions and tracked-file state, project import closure, and prohibited source constructs. It then runs the actual build and the independent declaration audit, and checks the environment and sources again. The new script, audit configuration, frozen TeX, original certificate, and original certified files are all included in the before-and-after hash checks.

Only a successful run publishes `certificate.json`. A failed run retains its error logs without producing a successful certificate. The example above writes to:

```text
revision_20261222/latest_revision/verification_runs/latest-rerun-001/
```

Use a new tag for each run; existing records are not overwritten. Compiler executable paths and hashes can differ across operating systems. Each run still requires the specified Lean commit and checks that its environment remains unchanged throughout the audit.

## Reproduce the historical 017 audit

To build and independently inspect the original target, run these commands from `lean/`:

```bash
lake build +EllipticFirstMoment.LogRevision
lake env lean ../revision_20261222/verification_runs/revision-main-017/AuditEndpoints.lean
```

This audit prints 24 definitions and 8 endpoints. To check its archived evidence without compiling, run `python3 scripts/check_archive.py` from the repository root. To generate a new complete record of the original audit, run:

```bash
bash scripts/reproduce.sh rerun-001
```

The original audit script is preserved unchanged. The portable wrapper supplies the compiler location, and the new record is stored under `revision_20261222/verification_runs/rerun-001/`.

## Scope

These commands check the listed Lean declarations under their explicit classical inputs. They do not automatically certify every sentence of the TeX manuscript. Start with the [current coverage statement](../PAPER_COVERAGE.md) and [latest manuscript scope](LATEST_MANUSCRIPT.md). The [historical proof map](../revision_20261222/REVISED_PROOF_MAP.md) records the labels of the 017 snapshot.

The extra generality of the revised dyadic lemma for an arbitrary three-variable weight is outside the verified scope; the Poisson/Fourier weights used in the main theorem are covered. All remarks are excluded, including the GRH bound, recent BSD commentary, and the central-derivative remark. The BSD/PPVW application retains the stated boundaries concerning the external Sha group and the identification of the external BSD proposition. The manuscript PDFs are reading copies; these scripts do not compile them.
