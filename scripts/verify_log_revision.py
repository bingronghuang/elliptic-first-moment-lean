#!/usr/bin/env python3
"""Build and audit the revised unconditional endpoint in a fresh evidence directory.

Run under Linux/WSL with the existing lake.sh toolchain settings.  This script
never changes the old root, old audit files, or old final logs/certificate.
It does not certify GRH or identify the external Sha groups with actual Sha.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PureWindowsPath
import re
import shutil
import subprocess
import sys
import time

from lean_source import strip_comments


ROOT = Path(__file__).resolve().parent.parent
PROJECT = ROOT / "lean"
REVISION = ROOT / "revision_20261222"
TARGET = "EllipticFirstMoment.LogRevision"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ENDPOINTS = [
    "actual_rawTwist_dual_logarithmic_negligible",
    "actual_first_moment_logarithmic_lower",
    "actual_first_moment_logarithmic_upper",
    "actual_first_moment_logarithmic_statement",
    "actual_logarithmic_first_moment_external_sha_application",
    "untwistedNonsingularFormalMean_long_smoothed_main",
    "formalPolynomialNonsingularAverage_long_sharp_main",
    "untwistedLongFirstMeanConstant_re_pos",
]
PRINTED_DEFINITIONS = [
    "LogFirstMomentUpperStatement", "LogFirstMomentLowerStatement",
    "LogFirstMomentStatement", "StandardPoissonTwo", "DirichletMeanSquareInput",
    "GallagherHybridLargeSieveInput", "GallagherOrdinaryLargeSieveInput",
    "PrimeCubicHasseInput", "ClassicalMertensProductInput",
    "ClassicalGammaVerticalLogInput", "LogDivisorMeanInput",
    "EllipticArithmeticConductorInput", "EllipticAsymmetricAFEInput",
    "EllipticFunctionalEquationInput", "EllipticPrimeQuadraticTwistInput",
    "EllipticCentralNonnegativityInput", "FixedModTwentyFourPNTInput",
    "ClassicalPrimeProductMeanInput", "ClassicalPositiveAbelTailInput",
    "ExternalShaFamily", "HeightFamilyCountInput", "ExternalBSDFinitenessInput",
    "PPVWTheorem642cExternalInput", "ExternalShaAverageEpsilonStatement",
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def now():
    return datetime.now(timezone.utc).isoformat()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def output(argv, cwd=None):
    return subprocess.check_output(argv, cwd=cwd, text=True, encoding="utf-8").strip()


class Progress:
    """Flush each phase boundary before potentially slow external commands."""
    def __init__(self, path):
        self.path = path

    def note(self, message):
        line = now() + " " + message
        print(line, flush=True)
        with self.path.open("a", encoding="utf-8") as stream:
            stream.write(line + "\n")
            stream.flush()

    def timed(self, label, action):
        self.note("START " + label)
        started = time.monotonic()
        try:
            value = action()
        except BaseException:
            self.note(f"FAILED {label} ({time.monotonic() - started:.3f}s)")
            raise
        self.note(f"DONE {label} ({time.monotonic() - started:.3f}s)")
        return value


def git_executable(native):
    if native:
        candidate = os.environ.get("ELLIPTIC_NATIVE_GIT_EXE") or shutil.which("git.exe")
        require(candidate, "Native mode needs git.exe in PATH or ELLIPTIC_NATIVE_GIT_EXE")
        if re.match(r"^[A-Za-z]:", candidate):
            candidate = output(["wslpath", "-u", candidate])
    else:
        candidate = shutil.which("git")
        require(candidate, "Git is not available in PATH")
    require(Path(candidate).is_file(), f"Missing Git executable: {candidate}")
    return str(Path(candidate).resolve())


def git_arguments(executable, native, directory, arguments):
    # A Windows Git process must receive a Windows -C path.  It must not
    # traverse NTFS through Linux Git's /mnt/c stat/read operations.
    directory_arg = output(["wslpath", "-w", str(directory)]) if native else str(directory)
    return [executable, "-C", directory_arg, *arguments]


def relative(path):
    return path.relative_to(ROOT).as_posix()


def project_closure():
    """Record the project import graph; Lean itself checks every imported module."""
    pending, found = [TARGET], {}
    while pending:
        name = pending.pop()
        if name in found:
            continue
        path = PROJECT / (name.replace(".", "/") + ".lean")
        require(path.is_file(), f"Missing imported project source: {name}")
        source = strip_comments(path.read_text(encoding="utf-8-sig"))
        imports = []
        for line in re.findall(r"^\s*import\s+([^\n]+)$", source, re.M):
            imports.extend(n for n in line.split()
                           if n == "EllipticFirstMoment" or n.startswith("EllipticFirstMoment."))
        require(not any("GRH" in n for n in [name] + imports),
                f"GRH module found in the excluded branch: {name}")
        found[name] = {"file": relative(path), "imports": imports}
        pending.extend(imports)
    return dict(sorted(found.items()))


def scan_sources(graph):
    violations = []
    pattern = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe)\b|debug\.skipKernelTC")
    for entry in graph.values():
        source = strip_comments((ROOT / entry["file"]).read_text(encoding="utf-8-sig"))
        for number, line in enumerate(source.splitlines(), 1):
            if pattern.search(line):
                violations.append({"file": entry["file"], "line": number, "text": line})
    require(not violations, f"Forbidden source constructs: {violations}")
    return {"files_scanned": len(graph), "violations": []}


def check_snapshot():
    manifest_path = REVISION / "SOURCE_MANIFEST.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8-sig"))
    checked = []
    for entry in manifest["files"]:
        # The historical manifest has Windows absolute provenance paths.
        # Verify the corresponding frozen local files, also after relocation.
        basename = PureWindowsPath(entry["snapshot"]).name
        path = REVISION / "source_snapshot" / basename
        require(path.is_file(), f"Missing frozen snapshot: {path}")
        require(sha(path) == entry["sha256"], f"Frozen snapshot hash mismatch: {path}")
        checked.append({"file": relative(path), "sha256": sha(path)})
    require({Path(x["file"]).suffix for x in checked} == {".tex", ".pdf"},
            "Expected the revised frozen TeX and PDF")
    return {"manifest_sha256": sha(manifest_path), "files": checked,
            "historical_manifest_target": manifest.get("target"),
            "current_scope": "Unconditional logarithmic bounds; GRH excluded by user instruction"}


def check_environment(progress, phase):
    toolchain = (PROJECT / "lean-toolchain").read_text().strip()
    require(toolchain == TOOLCHAIN, f"Unexpected toolchain: {toolchain}")
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text(encoding="utf-8-sig"))
    mathlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    require(len(mathlib) == 1 and mathlib[0]["rev"] == MATHLIB_REV,
            "The mathlib lock differs from the pinned revision")
    require(MATHLIB_REV in (PROJECT / "lakefile.toml").read_text(),
            "The Lake configuration does not contain the pinned mathlib revision")
    native = os.environ.get("ELLIPTIC_USE_NATIVE", "0") == "1"
    tools_root = "/mnt/c/Users/Bingrong/Documents/ChatGPT/AQC/research/lean_section4_20261212/tools"
    if native:
        lean = Path(os.environ.get("ELLIPTIC_NATIVE_LEAN_EXE", tools_root + "/lean-4.36.0-windows/bin/lean.exe"))
        lake = Path(os.environ.get("ELLIPTIC_NATIVE_LAKE_EXE", tools_root + "/lean-4.36.0-windows/bin/lake.exe"))
    else:
        compiler = Path(os.environ.get("ELLIPTIC_LEAN_BIN", tools_root + "/lean-4.36.0-linux/bin"))
        lean, lake = compiler / "lean", compiler / "lake"
    lean_version = progress.timed(phase + " lean version", lambda: output([str(lean), "--version"]))
    lake_version = progress.timed(phase + " lake version", lambda: output([str(lake), "--version"]))
    actual_lean = progress.timed(phase + " lake env compiler version", lambda:
        output(["bash", str(ROOT / "scripts/lake.sh"), "env", "lean", "--version"]))
    require("version 4.36.0" in lean_version and LEAN_COMMIT in lean_version,
            f"Unexpected Lean version: {lean_version}")
    require("Lake version 5.0.0-src+611c117" in lake_version,
            f"Unexpected Lake version: {lake_version}")
    require(actual_lean == lean_version, "lake env lean uses a different compiler")
    git = progress.timed(phase + " locate Git", lambda: git_executable(native))
    git_version = progress.timed(phase + " Git version", lambda: output([git, "--version"]))
    dependencies = []
    for entry in manifest["packages"]:
        directory = PROJECT / ".lake/packages" / entry["name"]
        prefix = git_arguments(git, native, directory, [])
        revision = progress.timed(phase + " " + entry["name"] + " HEAD", lambda:
            output([*prefix, "rev-parse", "HEAD"]))
        # Keep the original full tracked working-tree-versus-HEAD check.
        # A matching HEAD, index hash or cached diff alone is insufficient.
        changes = progress.timed(phase + " " + entry["name"] + " tracked diff", lambda:
            output([*prefix, "diff", "--name-only", "HEAD"])).splitlines()
        require(revision == entry["rev"] and not changes,
                f"Dependency differs from lock: {entry['name']}: {revision}, {changes}")
        dependencies.append({"name": entry["name"], "revision": revision,
                             "tracked_changes": changes})
    compiler_hashes = progress.timed(phase + " compiler executable hashes", lambda:
        {"lean_sha256": sha(lean), "lake_sha256": sha(lake)})
    return {"toolchain": toolchain, "lean": lean_version, "lake": lake_version,
            "native_windows_mode": native, "lean_path": str(lean), "lake_path": str(lake),
            **compiler_hashes, "git_path": git, "git_version": git_version,
            "dependencies": dependencies}


def make_endpoint_audit(path):
    lines = [f"import {TARGET}", "",
             "-- Audit display depth only; imported proof sources are unchanged.",
             "set_option maxRecDepth 8192", "set_option pp.fullNames true",
             "set_option format.width 120", ""]
    lines += ["#print EllipticFirstMoment." + name for name in PRINTED_DEFINITIONS]
    for name in ENDPOINTS:
        # A bare declaration identifier prints every binder directly.
        # The @ form instead elaborates a term and can unfold a closed
        # finite Euler-product proof while printing its expression head.
        lines += ["#check EllipticFirstMoment." + name,
                  "#print axioms EllipticFirstMoment." + name]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def logged_lake(log_path, args):
    command = ["bash", str(ROOT / "scripts/lake.sh"), *args]
    print("Running lake " + " ".join(args), flush=True)
    with log_path.open("w", encoding="utf-8") as log:
        log.write("UTC " + now() + "\nCOMMAND " + json.dumps(command) + "\n")
        log.flush()
        process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   text=True, encoding="utf-8", errors="replace")
        try:
            for line in process.stdout:
                log.write(line)
                log.flush()
                sys.stdout.write(line)
            code = process.wait()
        except BaseException:
            process.terminate()
            process.wait()
            raise
        log.write(f"\nEXIT_CODE={code}\n")
    require(code == 0, f"lake command failed with exit code {code}: {log_path}")
    content = log_path.read_text(encoding="utf-8")
    require(not re.search(r"(?m)^error:", content), f"Lean error in {log_path}")
    return code


def check_endpoint_output(path):
    text = path.read_text(encoding="utf-8")
    require("failed to pretty print" not in text.lower(), "An endpoint type was not printed completely")
    found = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        axioms = [s.strip() for s in (match[2] or "").split(",") if s.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS, f"Unexpected axioms: {match[1]}: {axioms}")
        found[match[1]] = axioms
    for name in ENDPOINTS:
        full = "EllipticFirstMoment." + name
        require(full in found, f"Missing endpoint axiom output: {full}")
        # The colon distinguishes a printed type from its quoted axiom line.
        pattern = re.escape(full) + r"(?:\.\{[^}\n]*\})?\s*(?:\(|:)"
        require(re.search(pattern, text), f"Missing complete endpoint signature: {full}")
    for name in PRINTED_DEFINITIONS:
        require(re.search(re.escape("EllipticFirstMoment." + name) + r"(?:\.\{[^}\n]*\})?(?![\w.])", text),
                f"Missing printed definition/input: {name}")
    return {"endpoints": {"EllipticFirstMoment." + n: found["EllipticFirstMoment." + n]
                          for n in ENDPOINTS}, "printed_definitions": PRINTED_DEFINITIONS,
            "allowed_axioms": sorted(ALLOWED_AXIOMS),
            "limitation": "Printed types retain explicit inputs; manuscript equivalence needs mathematical review."}


def capture_after(before, original_graph):
    """Record failures and missing files too; never lose the post-run evidence."""
    graph, graph_error = {}, None
    try:
        graph = project_closure()
    except Exception as error:
        graph_error = str(error)
    files = set(before) | {entry["file"] for entry in graph.values()}
    hashes, read_errors = {}, {}
    for filename in sorted(files):
        try:
            hashes[filename] = sha(ROOT / filename)
        except Exception as error:
            hashes[filename] = None
            read_errors[filename] = str(error)
    scan, scan_error = None, None
    if not graph_error:
        try:
            scan = scan_sources(graph)
        except Exception as error:
            scan_error = str(error)
    return {"sources": hashes,
            "changed_sources": [f for f in sorted(files) if hashes[f] != before.get(f)],
            "read_errors": read_errors, "import_graph": graph,
            "import_graph_changed": graph != original_graph,
            "import_graph_error": graph_error, "source_scan": scan, "source_scan_error": scan_error}


def run(tag):
    directory = REVISION / "verification_runs" / tag
    directory.mkdir(parents=True, exist_ok=False)
    progress = Progress(directory / "progress.log")
    record = {"tag": tag, "started_utc": now(), "target": TARGET, "status": "started"}
    before, graph = None, None

    def fail(error):
        message = str(error) or type(error).__name__
        record["status"] = "failed"
        record.setdefault("errors", []).append(message)
        record["error"] = "; ".join(record["errors"])
        progress.note("Verification failed: " + message)

    try:
        snapshot = progress.timed("before frozen manuscript hashes", check_snapshot)
        environment = progress.timed("before environment", lambda: check_environment(progress, "before"))
        graph = progress.timed("before project import closure", project_closure)
        scan = progress.timed("before forbidden source scan", lambda: scan_sources(graph))
        audit = directory / "AuditEndpoints.lean"
        make_endpoint_audit(audit)
        files = {entry["file"] for entry in graph.values()}
        files.update({"lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
                      "scripts/verify_log_revision.py", "scripts/lake.sh", "scripts/lean_source.py",
                      "revision_20261222/SOURCE_MANIFEST.json", relative(audit)})
        files.update(entry["file"] for entry in snapshot["files"])
        before = progress.timed("before complete source hashes", lambda:
            {f: sha(ROOT / f) for f in sorted(files)})
        write_json(directory / "before.json", {"record": record, "sources": before,
                   "import_graph": graph, "snapshot": snapshot, "environment": environment,
                   "source_scan": scan})
        codes = {"build": progress.timed("Lean build", lambda:
            logged_lake(directory / "build.log", ["build", "+" + TARGET]))}
        audit_arg = output(["wslpath", "-w", str(audit)]) if environment["native_windows_mode"] else str(audit)
        codes["endpoints"] = progress.timed("fresh endpoint audit", lambda:
            logged_lake(directory / "endpoints.log", ["env", "lean", audit_arg]))
        summary = progress.timed("endpoint output validation", lambda:
            check_endpoint_output(directory / "endpoints.log"))
        final_environment = progress.timed("after environment", lambda: check_environment(progress, "after"))
        require(final_environment == environment, "Compiler or dependencies changed during verification")
        record.update({"status": "checks_passed", "exit_codes": codes})
    except (Exception, KeyboardInterrupt) as error:
        fail(error)
    finally:
        if before is not None:
            try:
                after = progress.timed("after complete source evidence", lambda: capture_after(before, graph))
                write_json(directory / "after.json", after)
                require(not after["read_errors"], "Could not hash every final source")
                require(not after["changed_sources"], "Certified source/snapshot/script changed during verification")
                require(not after["import_graph_error"] and not after["import_graph_changed"],
                        "Project import graph changed or could not be read after verification")
                require(not after["source_scan_error"], "Final forbidden-source scan failed")
            except (Exception, KeyboardInterrupt) as error:
                fail(error)
        record["completed_utc"] = now()
        if record["status"] == "checks_passed":
            try:
                write_json(directory / "endpoint-summary.json", summary)
                record["status"] = "success"
                # Finish fallible reporting before publishing the certificate.
                print("Publishing certificate: " + str(directory / "certificate.json"), flush=True)
                certificate = dict(record, sources=before, snapshot=snapshot, environment=environment,
                    import_graph=graph, source_scan=scan, endpoint_summary=summary,
                    logs={name: sha(directory / name) for name in ["build.log", "endpoints.log", "progress.log"]},
                    scope="Revised unconditional logarithmic first moment bounds and the listed project endpoints, "
                          "relative to the explicitly printed classical inputs. The BSD/PPVW application retains "
                          "external Sha groups and explicit BSD/PPVW inputs. GRH and actual-Sha identification are excluded. "
                          "This is separate from phase2_007; mathematical statement equivalence is not automated.")
                pending_certificate = directory / "certificate.pending.json"
                write_json(pending_certificate, certificate)
                write_json(directory / "result.json", record)
                pending_certificate.rename(directory / "certificate.json")
            except (Exception, KeyboardInterrupt) as error:
                fail(error)
        if record["status"] != "success":
            write_json(directory / "result.json", record)
    return 0 if record["status"] == "success" else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True,
                        help="Unique run name (letters, digits, underscore, hyphen); existing runs are never overwritten")
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9_-]+", args.tag):
        parser.error("tag must contain only letters, digits, underscore, hyphen")
    return run(args.tag)


if __name__ == "__main__":
    sys.exit(main())
