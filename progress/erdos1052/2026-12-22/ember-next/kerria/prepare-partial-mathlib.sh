#!/usr/bin/env bash
# Optional recovery helper for the partially built project cache.
# Run with the matching Lean in PATH and the ordinary Mathlib dependencies on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=${1:?supply the mathlib checkout}
out=${2:?supply an absolute path for a new output directory}
[[ "$out" == /* ]]
cd "$root"
sha256sum -c --status "$here/mathlib-inputs.txt"
mkdir "$out"
cp -as "$PWD/.lake/build/lib/lean/Mathlib" "$out/Mathlib"
export LEAN_PATH="$out:$LEAN_PATH"
while read -r digest src; do
  base="$out/${src%.lean}"
  mkdir -p "$(dirname "$base")"
  # Remove only overlay links for the requested module. Keep source caches intact.
  for suffix in .olean .olean.private .olean.server .ir .ilean; do
    if [[ -L "$base$suffix" ]]; then unlink "$base$suffix"; fi
  done
  lean -j1 -M3800 -DElab.async=false -o "$base.olean" "$src"
done < "$here/mathlib-inputs.txt"
printf 'Prepend %s to LEAN_PATH for replay.\n' "$out"
