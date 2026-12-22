#!/usr/bin/env python3
"""Validate the original certificate, hashes and recorded audit without compiling."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

import verify_log_revision as audit

ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = ROOT / "revision_20261222/verification_runs/revision-main-017"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", default="revision_20261222/verification_runs/revision-main-017/certificate.json",
                        help="Repository-relative certificate path; defaults to the original 017 record")
    parser.add_argument("--git-ref", help="Also compare every certified file with its committed Git blob")
    args = parser.parse_args()
    certificate_path = ROOT / args.certificate
    evidence = certificate_path.parent
    certificate = json.loads(certificate_path.read_bytes())
    require(certificate["status"] == "success", "Certificate is not successful")
    require(certificate["exit_codes"] == {"build": 0, "endpoints": 0}, "Commands did not both succeed")
    audit.TARGET = certificate["target"]
    audit.ENDPOINTS = [name.removeprefix("EllipticFirstMoment.") for name in certificate["endpoint_summary"]["endpoints"]]
    audit.PRINTED_DEFINITIONS = certificate["endpoint_summary"]["printed_definitions"]
    for relative, expected in certificate["sources"].items():
        path = ROOT / relative
        require(path.is_file() and audit.sha(path) == expected, "Certified file mismatch: " + relative)
    for name, expected in certificate["logs"].items():
        require(audit.sha(evidence / name) == expected, "Certified log mismatch: " + name)
    graph = audit.project_closure()
    require(graph == certificate["import_graph"], "Project import graph differs from certificate")
    scan = audit.scan_sources(graph)
    audit.check_snapshot()
    audit.check_endpoint_output(evidence / "endpoints.log")
    after = json.loads((evidence / "after.json").read_bytes())
    require(not after["changed_sources"] and not after["read_errors"] and not after["import_graph_changed"],
            "Original after-build record is not stable")
    archive_info = json.loads((ROOT / "revision_20261222/revision-main-017-verified-sources.json").read_bytes())
    require(audit.sha(ROOT / "revision_20261222" / archive_info["archive"]) == archive_info["sha256"],
            "Original source archive hash differs")
    git_files = 0
    if args.git_ref:
        commit = subprocess.check_output(["git", "rev-parse", "--verify", args.git_ref + "^{commit}"], cwd=ROOT, text=True).strip()
        files = sorted(certificate["sources"])
        queries = "".join(commit + ":" + relative + "\n" for relative in files).encode()
        blobs = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT, input=queries, capture_output=True, check=True).stdout
        offset = 0
        for relative in files:
            end = blobs.index(b"\n", offset)
            header = blobs[offset:end].split()
            require(len(header) == 3 and header[1] == b"blob", "Missing Git blob: " + relative)
            size = int(header[2])
            data = blobs[end + 1:end + 1 + size]
            require(hashlib.sha256(data).hexdigest() == certificate["sources"][relative],
                    "Git changed certified bytes: " + relative)
            offset = end + 1 + size + 1
            git_files += 1
        require(offset == len(blobs), "Unexpected trailing Git blob data")
    print(json.dumps({"status": "success", "certificate": certificate["tag"],
        "certified_files": len(certificate["sources"]), "project_modules": scan["files_scanned"],
        "source_violations": scan["violations"], "git_blobs_checked": git_files,
        "lean_recompiled": False, "scope": "Hash integrity and recorded audit; explicit classical inputs remain."}, indent=2))


if __name__ == "__main__":
    main()
