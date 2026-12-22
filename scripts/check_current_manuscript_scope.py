"""Record manuscript changes outside the certified unconditional theorem scope.

This is a byte/text comparison, not a new Lean certificate or a PDF build.
It never modifies the manuscript, Lean sources, or existing audit records.
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
REVISION = ROOT / "revision_20261222"
REPOSITORY = ROOT.parents[2]
SNAPSHOT_HASH = "ecf949d30c51925347ea938d716bca12219f2966903be9ffb73713c17d9e362f"


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def remove_between(text: str, start: str, end: str, *, keep_end: bool) -> tuple[str, int]:
    count = text.count(start)
    if count == 0:
        return text, 0
    if count != 1:
        raise ValueError(f"Expected at most one marker: {start!r}, found {count}")
    left = text.index(start)
    right = text.index(end, left)
    if not keep_end:
        right += len(end)
    return text[:left] + text[right:], count


def in_scope_text(text: str) -> tuple[str, dict[str, int]]:
    text, remark = remove_between(
        text, r"\begin{remark}\label{rem:rh-upper}", "\\end{remark}\n", keep_end=False
    )
    text, proof = remove_between(
        text,
        r"\subsection{A conditional comparison}\label{sec:grh-comparison}",
        r"\section{The lower bound}\label{sec:lower-bound}",
        keep_end=True,
    )
    layout = "% Keep the final references with the author addresses.\n\\pagebreak\n"
    count = text.count(layout)
    if count > 1:
        raise ValueError("Unexpected repeated bibliography pagebreak")
    return text.replace(layout, ""), {
        "excluded_grh_remark": remark,
        "excluded_grh_proof": proof,
        "bibliography_pagebreak": count,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True, help="New directory name under manuscript_scope_checks")
    args = parser.parse_args()
    if not args.tag or any(c not in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_" for c in args.tag):
        parser.error("Use letters, digits, hyphens and underscores for the tag")
    output = REVISION / "manuscript_scope_checks" / args.tag
    if output.exists():
        parser.error(f"Refusing to overwrite {output}")

    frozen = REVISION / "source_snapshot/elliptic_curve_first_moment.tex"
    current = REPOSITORY / "output/pdf/elliptic_curve_first_moment.tex"
    current_pdf = current.with_suffix(".pdf")
    certificate_path = REVISION / "verification_runs/revision-main-017/certificate.json"
    old_bytes = frozen.read_bytes()
    new_bytes = current.read_bytes()
    pdf_bytes = current_pdf.read_bytes()
    cert_bytes = certificate_path.read_bytes()
    certificate = json.loads(cert_bytes)
    if sha256(old_bytes) != SNAPSHOT_HASH:
        raise RuntimeError("Certified manuscript snapshot hash differs")
    if certificate["status"] != "success" or certificate["exit_codes"] != {"build": 0, "endpoints": 0}:
        raise RuntimeError("Expected successful existing Lean certificate")

    mismatches = []
    for relative, expected in certificate["sources"].items():
        candidate = ROOT / relative
        actual = sha256(candidate.read_bytes()) if candidate.is_file() else None
        if actual != expected:
            mismatches.append({"path": relative, "expected": expected, "actual": actual})
    old_text = old_bytes.decode("utf-8").replace("\r\n", "\n")
    new_text = new_bytes.decode("utf-8").replace("\r\n", "\n")
    if "\r" in old_text or "\r" in new_text:
        raise RuntimeError("Unexpected standalone carriage return")
    old_scope, old_counts = in_scope_text(old_text)
    new_scope, new_counts = in_scope_text(new_text)
    if old_counts != {"excluded_grh_remark": 1, "excluded_grh_proof": 1, "bibliography_pagebreak": 0}:
        raise RuntimeError(f"Unexpected snapshot exclusions: {old_counts}")
    if new_counts != {"excluded_grh_remark": 1, "excluded_grh_proof": 0, "bibliography_pagebreak": 1}:
        raise RuntimeError(f"Unexpected current exclusions: {new_counts}")
    equal = old_scope == new_scope
    stable = current.read_bytes() == new_bytes and current_pdf.read_bytes() == pdf_bytes
    success = equal and stable and not mismatches

    output.mkdir(parents=True, exist_ok=False)
    (output / "elliptic_curve_first_moment.tex").write_bytes(new_bytes)
    (output / "elliptic_curve_first_moment.pdf").write_bytes(pdf_bytes)
    (output / "manuscript.diff").write_text("".join(difflib.unified_diff(
        old_text.splitlines(keepends=True), new_text.splitlines(keepends=True),
        fromfile="certified-source-snapshot.tex", tofile="current-manuscript.tex"
    )), encoding="utf-8", newline="\n")
    result = {
        "checked_utc": datetime.now(timezone.utc).isoformat(),
        "status": "success" if success else "failure",
        "kind": "textual scope comparison; no Lean compilation performed",
        "existing_lean_certificate": "revision-main-017",
        "certificate_sha256": sha256(cert_bytes),
        "certified_sources_checked": len(certificate["sources"]),
        "certified_source_mismatches": mismatches,
        "certified_tex_sha256": sha256(old_bytes),
        "current_tex_sha256": sha256(new_bytes),
        "current_pdf_sha256": sha256(pdf_bytes),
        "snapshot_exclusions": old_counts,
        "current_exclusions": new_counts,
        "remaining_text_exactly_equal_after_lf_normalization": equal,
        "line_ending_normalization": "CRLF to LF only; no whitespace stripping",
        "remaining_text_sha256": sha256(old_scope.encode("utf-8")) if equal else None,
        "current_files_stable_during_check": stable,
        "scope": "Unconditional theorem statements and proofs unchanged. GRH remark/proof excluded; one bibliography pagebreak ignored.",
        "limitations": "PDF copied for reference only; PDF/TeX correspondence and mathematical equivalence are not certified by this text comparison.",
        "script_sha256": sha256(Path(__file__).read_bytes()),
    }
    (output / "result.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, ensure_ascii=False, indent=2))
    if not success:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
