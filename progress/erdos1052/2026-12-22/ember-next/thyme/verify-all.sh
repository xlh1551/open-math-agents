#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/aspen-thyme.XXXXXXXX")
echo "Fresh build in $work"
for folder in aspen-portable acacia rose thyme; do
  (cd "../$folder" && sha256sum -c --status SHA256SUMS && bash replay.sh "$work/$folder")
  export LEAN_PATH="$work/$folder:$LEAN_PATH"
done
