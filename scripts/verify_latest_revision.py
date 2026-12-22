#!/usr/bin/env python3
"""Audit the current manuscript supplement while retaining the original certificate."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

import verify_log_revision as base

ROOT = Path(__file__).resolve().parent.parent
REVISION = ROOT / "revision_20261222/latest_revision"
CONFIG_PATH = REVISION / "AUDIT_CONFIG.json"
ORIGINAL_CERTIFICATE = ROOT / "revision_20261222/verification_runs/revision-main-017/certificate.json"


def configure():
    config_bytes = CONFIG_PATH.read_bytes()
    config = json.loads(config_bytes.decode("utf-8-sig"))
    base.require(config["target"].startswith("EllipticFirstMoment."), "Unexpected target namespace")
    base.TARGET = config["target"]
    base.ENDPOINTS = list(dict.fromkeys(base.ENDPOINTS + config["additional_endpoints"]))
    base.PRINTED_DEFINITIONS = list(dict.fromkeys(base.PRINTED_DEFINITIONS + config["additional_definitions"]))
    return config, hashlib.sha256(config_bytes).hexdigest()


def check_original_certificate():
    original_bytes = ORIGINAL_CERTIFICATE.read_bytes()
    original = json.loads(original_bytes)
    base.require(original["status"] == "success", "Original certificate is not successful")
    for name, expected in original["sources"].items():
        base.require(base.sha(ROOT / name) == expected, "Original certified source changed: " + name)
    return original, hashlib.sha256(original_bytes).hexdigest()


def snapshot_check(config):
    files = []
    for entry in config["manuscript_files"]:
        path = ROOT / entry["file"]
        base.require(path.is_file() and base.sha(path) == entry["sha256"],
                     "Current manuscript snapshot differs: " + entry["file"])
        files.append({"file": entry["file"], "sha256": entry["sha256"]})
    return {"files": files, "scope": config["scope"],
            "limitation": "Manuscript/proof correspondence is documented mathematical review, not automated TeX verification."}


def run(tag):
    config, config_sha = configure()
    directory = REVISION / "verification_runs" / tag
    directory.mkdir(parents=True, exist_ok=False)
    progress = base.Progress(directory / "progress.log")
    record = {"tag": tag, "started_utc": base.now(), "target": base.TARGET, "status": "started"}
    before = graph = None
    summary = snapshot = environment = scan = None

    def fail(error):
        message = str(error) or type(error).__name__
        record["status"] = "failed"
        record.setdefault("errors", []).append(message)
        progress.note("FAILED " + message)

    try:
        snapshot = progress.timed("before current manuscript hashes", lambda: snapshot_check(config))
        original, original_sha = progress.timed("original certified sources unchanged", check_original_certificate)
        environment = progress.timed("before environment", lambda: base.check_environment(progress, "before"))
        graph = progress.timed("before source import closure", base.project_closure)
        scan = progress.timed("before forbidden source scan", lambda: base.scan_sources(graph))
        audit = directory / "AuditEndpoints.lean"
        base.make_endpoint_audit(audit)
        files = {entry["file"] for entry in graph.values()}
        files.update({"lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
                      "scripts/verify_latest_revision.py", "scripts/verify_log_revision.py",
                      "scripts/lake.sh", "scripts/lean_source.py", base.relative(CONFIG_PATH), base.relative(audit),
                      base.relative(ORIGINAL_CERTIFICATE)})
        files.update(original["sources"])
        files.update(entry["file"] for entry in snapshot["files"])
        before = progress.timed("before complete source hashes", lambda:
            {name: base.sha(ROOT / name) for name in sorted(files)})
        base.require(before[base.relative(CONFIG_PATH)] == config_sha, "Configuration changed after parsing")
        base.require(before[base.relative(ORIGINAL_CERTIFICATE)] == original_sha, "Original certificate changed")
        for name, expected in original["sources"].items():
            base.require(before[name] == expected, "Original certified source changed during precheck: " + name)
        base.write_json(directory / "before.json", {"record": record, "sources": before,
            "import_graph": graph, "snapshot": snapshot, "environment": environment, "source_scan": scan})
        codes = {"build": progress.timed("Lean build", lambda:
            base.logged_lake(directory / "build.log", ["build", "+" + base.TARGET]))}
        audit_arg = base.output(["wslpath", "-w", str(audit)]) if environment["native_windows_mode"] else str(audit)
        codes["endpoints"] = progress.timed("fresh Lean declarations and axioms", lambda:
            base.logged_lake(directory / "endpoints.log", ["env", "lean", audit_arg]))
        summary = progress.timed("endpoint output validation", lambda:
            base.check_endpoint_output(directory / "endpoints.log"))
        final_environment = progress.timed("after environment", lambda: base.check_environment(progress, "after"))
        base.require(final_environment == environment, "Compiler or dependency environment changed")
        base.require(snapshot_check(config) == snapshot, "Manuscript snapshot changed")
        record.update({"status": "checks_passed", "exit_codes": codes})
    except (Exception, KeyboardInterrupt) as error:
        fail(error)
    finally:
        if before is not None:
            try:
                after = progress.timed("after complete source evidence", lambda: base.capture_after(before, graph))
                base.write_json(directory / "after.json", after)
                base.require(not after["changed_sources"] and not after["read_errors"], "Source files changed or became unreadable")
                base.require(not after["import_graph_changed"] and not after["import_graph_error"], "Import graph changed")
                base.require(not after["source_scan_error"], "Final source scan failed")
            except (Exception, KeyboardInterrupt) as error:
                fail(error)
        record["completed_utc"] = base.now()
        if record["status"] == "checks_passed":
            try:
                base.write_json(directory / "endpoint-summary.json", summary)
                record["status"] = "success"
                certificate = dict(record, sources=before, snapshot=snapshot, environment=environment,
                    import_graph=graph, source_scan=scan, endpoint_summary=summary,
                    logs={name: base.sha(directory / name) for name in ["build.log", "endpoints.log", "progress.log"]},
                    scope=config["scope"],
                    exclusions=config["exclusions"],
                    original_certificate="revision_20261222/verification_runs/revision-main-017/certificate.json")
                pending = directory / "certificate.pending.json"
                print("Publishing supplemental certificate: " + str(directory / "certificate.json"), flush=True)
                base.write_json(pending, certificate)
                base.write_json(directory / "result.json", record)
                pending.rename(directory / "certificate.json")
            except (Exception, KeyboardInterrupt) as error:
                fail(error)
        if record["status"] != "success":
            base.write_json(directory / "result.json", record)
    return 0 if record["status"] == "success" else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9_-]+", args.tag):
        parser.error("Use letters, digits, hyphens and underscores for a new tag")
    return run(args.tag)


if __name__ == "__main__":
    sys.exit(main())
