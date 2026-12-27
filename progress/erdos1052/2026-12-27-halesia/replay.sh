#!/usr/bin/env bash
# Run from the standalone folder with Mathlib on LEAN_PATH and lean in PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dir=${1:?absolute scratch directory}
mkdir -p "$dir"
cd "$dir"
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_NAT_MAX_SIZE=40000000000
lean --version | grep 'version 4.33.1'
id=$(printf '%s' "$LEAN_PATH"|sha256sum)
while read -r m; do
  id=$( { echo "$id";sha256sum "$here/$m.lean"; }|sha256sum)
  if [[ -s "$m.done" && "$(cat "$m.done")" = "$id" ]] && sha256sum -c --status "$m.hash" && cmp -s "$m.lean" "$here/$m.lean" && cmp -s "$m.audit.log" "$here/$m.audit.log"; then
    echo "$m verified"
    continue
  fi
  cp "$here/$m.lean" .
  echo "$(date -u +%T) $m"
  if [[ $m == HalesiaRowsD ]]; then
    # Use one worker for the largest table to limit peak memory with full imports.
    flags=(-j1 -DElab.async=false -M6850)
  elif [[ $m == HalesiaRows* ]]; then
    flags=(-j2 -DElab.async=true -M6350)
  else
    flags=(-j1 -DElab.async=false -M6350)
  fi
  lean "${flags[@]}" -o "$m.olean" "$m.lean" > "$m.audit.log" 2>&1 || { grep -A4 -E 'error:|warning:|failed|panicked' "$m.audit.log" | head -c 3000 || true; tail -c 380 "$m.audit.log"; exit 1; }
  if grep -E 'warning:|error:|sorryAx' "$m.audit.log"; then exit 1; fi
  if [[ ${2:-} == --record ]]; then
    cp "$m.audit.log" "$here/"
  else
    cmp "$m.audit.log" "$here/$m.audit.log"
  fi
  sha256sum "$m.lean" "$m.olean" "$m.audit.log" > "$m.hash"
  echo "$id" > "$m.done"
done < "$here/modules.txt"
(cd "$here" && python3 -B audit.py)
echo "All reports checked"
