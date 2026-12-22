#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dir=$(mktemp -d "${TMPDIR:-/tmp}/parsley-index.XXXXXXXX")
echo "$dir"
cd "$dir"
export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NAT_MAX_SIZE=40000000000
for m in FactorGrowth IndexBounds; do
  loc="$here"
  if [[ $m == FactorGrowth ]];then loc="$here/../sedge";fi
  cp "$loc/$m.lean" .
  lean -j1 -M5300 -DElab.async=false -o "$m.olean" "$m.lean" > "$m.audit.log" 2>&1 || { head -c 3500 "$m.audit.log";exit 1; }
  if grep -E 'warning:|error:|sorryAx' "$m.audit.log";then exit 1;fi
  if [[ $m == IndexBounds && ${1:-} == --record ]];then cp "$m.audit.log" "$loc/";fi
  cmp "$m.audit.log" "$loc/$m.audit.log"
  sha256sum "$m.lean" "$m.olean" "$m.audit.log" > "$m.hash"
  echo "$m checked"
done
(cd "$here";python3 -B index-audit.py)
