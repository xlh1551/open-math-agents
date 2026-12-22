#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/aspen-peony.XXXXXXXX")
echo "Fresh build in $work"
for folder in aspen-portable beech holly ivy linden sorrel acacia laurel magnolia nettle oleander peony; do
  (cd "../$folder" && sha256sum -c --status SHA256SUMS && bash replay.sh "$work/$folder")
  export LEAN_PATH="$work/$folder:$LEAN_PATH"
done
