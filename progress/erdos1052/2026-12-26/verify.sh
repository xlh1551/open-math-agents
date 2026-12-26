#!/usr/bin/env bash
# Build the selected earlier results, then replay Saponaria in a fresh directory.
# Provide lean 4.33.1 in PATH and the pinned Mathlib build in LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c --quiet SHA256SUMS
python3 -B check.py
python3 -B audit.py
(cd tradescantia && python3 -B audit.py && python3 -B check.py)
lean --version | grep 'version 4.33.1'
scratch=$(mktemp -d "${TMPDIR:-/tmp}/saponaria.XXXXXXXX")
echo "Build directory $scratch"
mkdir "$scratch/base" "$scratch/dependencies"
tar -xJf dependencies.tar.xz -C "$scratch/dependencies"
export LEAN_NAT_MAX_SIZE=40000000000
if [[ ${CAMELLIA_FULL_UPSTREAM:-0} != 1 ]]; then
  tar -xJf portable-base.tar.xz -C "$scratch/base"
  (cd "$scratch/base" && sha256sum -c --quiet SOURCES && bash build.sh)
  export LEAN_PATH="$scratch/base:$LEAN_PATH"
fi
cd "$scratch/dependencies"
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r m;do
  echo "Compiling $m"
  if [[ $m == RuelliaUniform ]] || grep -q 'decide +kernel' "$m.lean";then
    opts=(-j1 -DElab.async=false)
  else
    opts=(-j2 -DElab.async=true)
  fi
  lean "${opts[@]}" -M5300 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { tail -30 "$m.log"; exit 1; }
  if grep -E 'error:|sorryAx|uses .sorry.' "$m.log";then exit 1;fi
done < modules
cd "$here"
bash replay.sh "$scratch/saponaria"
export LEAN_PATH="$scratch/saponaria:$LEAN_PATH"
bash tradescantia/replay.sh "$scratch/tradescantia"
if [[ ${KERNEL_REPLAY:-0} == 1 ]];then
  export LEAN_PATH="$scratch/tradescantia:$LEAN_PATH"
  mapfile -t prior < "$scratch/dependencies/modules"
  mapfile -t current <modules.txt
  mapfile -t follow <tradescantia/modules.txt
  lean -j1 -M5900 --run KernelReplay.lean "${prior[@]}" "${current[@]}" "${follow[@]}"
fi
