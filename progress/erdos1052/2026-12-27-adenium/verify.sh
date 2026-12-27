#!/usr/bin/env bash
# Run with Lean 4.33.1 in PATH and Mathlib and its packages on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py | cmp - independent.log
scratch=$(mktemp -d)
scratch=$(cd "$scratch" && pwd)
trap 'rm -rf -- "$scratch"' EXIT
if [[ ${PREBUILT:-0} != 1 ]];then
  mkdir "$scratch/base"
  tar -xJf ../2026-12-26/portable-base.tar.xz -C "$scratch/base"
  export LEAN_PATH="$scratch/base:$LEAN_PATH"
  (
    cd "$scratch/base"
    sha256sum --quiet -c SOURCES
    for m in UnitaryCheckedBase UnitaryBridgeParent FiveNoFiveBinary;do
      lean -j1 -M5300 -DElab.async=false -o "$m.olean" "$m.lean"
    done
  )
fi
bash "$here/replay.sh" "$scratch/proofs"
export LEAN_PATH="$scratch/proofs:$LEAN_PATH"
mapfile -t modules <modules.txt
lean -j1 -M6600 --run KernelReplay.lean "${modules[@]}" | tee "$scratch/kernel.log"
cmp kernel.log "$scratch/kernel.log"
