#!/usr/bin/env bash
set -euo pipefail
verification_dir="$(cd "$(dirname "$0")/.." && pwd)"
# Existing compiler is used read-only; all package/build writes stay here.
lean_bin="${ELLIPTIC_LEAN_BIN:-/mnt/c/Users/Bingrong/Documents/ChatGPT/AQC/research/lean_section4_20261212/tools/lean-4.36.0-linux/bin}"
export PATH="$lean_bin:/usr/local/bin:/usr/bin:/bin"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
cd "$verification_dir/lean"
if [[ "${ELLIPTIC_USE_NATIVE:-0}" == 1 ]]; then
  native_lake="${ELLIPTIC_NATIVE_LAKE_EXE:-/mnt/c/Users/Bingrong/Documents/ChatGPT/AQC/research/lean_section4_20261212/tools/lean-4.36.0-windows/bin/lake.exe}"
  export WSLENV="${WSLENV:+$WSLENV:}LEAN_NUM_THREADS:LEAN_IMPORT_WORKERS"
  exec "$native_lake" "$@"
fi
exec lake "$@"
