#!/usr/bin/env bash
# Reproduce the conditional grouped search from the actual Lean lists.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp"
python3 -B check.py --input >"$tmp/rows"
echo "87e1846fa985a513e1bb20e2c813653115a65c7b0998008146a1ebf524bf0fc7  $tmp/rows" | sha256sum --quiet -c -
g++ -std=c++17 -O3 trial.cpp -lgmpxx -lgmp -o "$tmp/trial"
"$tmp/trial" <"$tmp/rows" >"$tmp/output"
cmp trial.log "$tmp/output"
echo 'All 22 numerical continuations reproduced'
