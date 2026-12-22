#!/usr/bin/env bash
set -euo pipefail
repo_dir="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# != 1 ]]; then
  printf 'Usage: bash scripts/reproduce_latest.sh NEW-UNIQUE-TAG\n' >&2
  exit 2
fi
python3 "$repo_dir/scripts/check_archive.py"
cd "$repo_dir/lean"
if [[ "${ELLIPTIC_USE_NATIVE:-0}" != 1 ]]; then
  if [[ -z "${ELLIPTIC_LEAN_BIN:-}" ]]; then
    export ELLIPTIC_LEAN_BIN="$(dirname "$(elan which lean)")"
  fi
  export PATH="$ELLIPTIC_LEAN_BIN:$PATH"
fi
exec python3 "$repo_dir/scripts/verify_latest_revision.py" --tag "$1"
