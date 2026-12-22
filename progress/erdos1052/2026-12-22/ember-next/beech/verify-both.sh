#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/aspen-beech.XXXXXXXX")
echo "Fresh build in $work"
(cd ../aspen-portable && sha256sum -c --status SHA256SUMS && bash replay.sh "$work/aspen")
sha256sum -c --status SHA256SUMS
export LEAN_PATH="$work/aspen:$LEAN_PATH"
bash replay.sh "$work/beech"
