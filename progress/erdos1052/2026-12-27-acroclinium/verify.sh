#!/usr/bin/env bash
# Fresh builds on the December 26–27 sources, or replay with existing imports.
set -euo pipefail
export LEAN_NAT_MAX_SIZE=40000000000
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
build=$(mktemp -d "${TMPDIR:-/tmp}/acroclinium.XXXXXXXX")
echo "Build directory $build"
if [[ ${PREBUILT:-0} != 1 ]];then
  base="$here/../2026-12-26"
  test -f "$base/verify.sh"
  TMPDIR="$build" bash "$base/verify.sh"
  bases=("$build"/saponaria.????????)
  [[ ${#bases[@]} == 1 && -d "${bases[0]}" ]]
  pkg=${bases[0]}
  if [[ ${CAMELLIA_FULL_UPSTREAM:-0} != 1 ]];then
    export LEAN_PATH="$pkg/base:$LEAN_PATH"
  fi
  export LEAN_PATH="$pkg/tradescantia:$pkg/saponaria:$pkg/dependencies:$LEAN_PATH"
  (cd "$here/../2026-12-26-umbellularia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/umbellularia")
  export LEAN_PATH="$build/umbellularia:$LEAN_PATH"
  (cd "$here/../2026-12-26-viscaria" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/viscaria")
  export LEAN_PATH="$build/viscaria:$LEAN_PATH"
  (cd "$here/../2026-12-26-wisteriopsis" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/wisteriopsis")
  export LEAN_PATH="$build/wisteriopsis:$LEAN_PATH"
  (cd "$here/../2026-12-26-xanthoceras" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/xanthoceras")
  export LEAN_PATH="$build/xanthoceras:$LEAN_PATH"
  (cd "$here/../2026-12-26-yulania" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/yulania")
  export LEAN_PATH="$build/yulania:$LEAN_PATH"
  (cd "$here/../2026-12-26-zenobia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/zenobia")
  export LEAN_PATH="$build/zenobia:$LEAN_PATH"
  (cd "$here/../2026-12-26-arbutus" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/arbutus")
  export LEAN_PATH="$build/arbutus:$LEAN_PATH"
  (cd "$here/../2026-12-26-betula" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/betula")
  export LEAN_PATH="$build/betula:$LEAN_PATH"
  (cd "$here/../2026-12-26-cornus" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/cornus")
  export LEAN_PATH="$build/cornus:$LEAN_PATH"
  (cd "$here/../2026-12-26-daphne" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/daphne")
  export LEAN_PATH="$build/daphne:$LEAN_PATH"
  (cd "$here/../2026-12-26-erica" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/erica")
  export LEAN_PATH="$build/erica:$LEAN_PATH"
  (cd "$here/../2026-12-26-forsythia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/forsythia")
  export LEAN_PATH="$build/forsythia:$LEAN_PATH"
  (cd "$here/../2026-12-26-gleditsia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/gleditsia")
  export LEAN_PATH="$build/gleditsia:$LEAN_PATH"
  (cd "$here/../2026-12-27-halesia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/halesia")
  export LEAN_PATH="$build/halesia:$LEAN_PATH"
  (cd "$here/../2026-12-27-isatis" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/isatis")
  export LEAN_PATH="$build/isatis:$LEAN_PATH"
  (cd "$here/../2026-12-27-jatropha" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/jatropha")
  export LEAN_PATH="$build/jatropha:$LEAN_PATH"
  (cd "$here/../2026-12-27-kigelia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/kigelia")
  export LEAN_PATH="$build/kigelia:$LEAN_PATH"
  (cd "$here/../2026-12-27-limonium" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/limonium")
  export LEAN_PATH="$build/limonium:$LEAN_PATH"
  (cd "$here/../2026-12-27-mahonia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/mahonia")
  export LEAN_PATH="$build/mahonia:$LEAN_PATH"
  (cd "$here/../2026-12-27-nandina" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/nandina")
  export LEAN_PATH="$build/nandina:$LEAN_PATH"
  (cd "$here/../2026-12-27-oncidium" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/oncidium")
  export LEAN_PATH="$build/oncidium:$LEAN_PATH"
  (cd "$here/../2026-12-27-protea" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/protea")
  export LEAN_PATH="$build/protea:$LEAN_PATH"
  (cd "$here/../2026-12-27-quesnelia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/quesnelia")
  export LEAN_PATH="$build/quesnelia:$LEAN_PATH"
  (cd "$here/../2026-12-27-rudbeckia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/rudbeckia")
  export LEAN_PATH="$build/rudbeckia:$LEAN_PATH"
  (cd "$here/../2026-12-27-solidago" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/solidago")
  export LEAN_PATH="$build/solidago:$LEAN_PATH"
  (cd "$here/../2026-12-27-tagetes" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/tagetes")
  export LEAN_PATH="$build/tagetes:$LEAN_PATH"
  (cd "$here/../2026-12-27-tithonia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/tithonia")
  export LEAN_PATH="$build/tithonia:$LEAN_PATH"
  (cd "$here/../2026-12-27-trachelium" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/trachelium")
  export LEAN_PATH="$build/trachelium:$LEAN_PATH"
  (cd "$here/../2026-12-27-urospermum" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/urospermum")
  export LEAN_PATH="$build/urospermum:$LEAN_PATH"
  (cd "$here/../2026-12-27-vallisneria" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/vallisneria")
  export LEAN_PATH="$build/vallisneria:$LEAN_PATH"
  (cd "$here/../2026-12-27-wahlenbergia" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/wahlenbergia")
  export LEAN_PATH="$build/wahlenbergia:$LEAN_PATH"
  (cd "$here/../2026-12-27-xanthorhiza" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/xanthorhiza")
  export LEAN_PATH="$build/xanthorhiza:$LEAN_PATH"
  (cd "$here/../2026-12-27-yellowbells" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/yellowbells")
  export LEAN_PATH="$build/yellowbells:$LEAN_PATH"
  (cd "$here/../2026-12-27-zygadenus" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/zygadenus")
  export LEAN_PATH="$build/zygadenus:$LEAN_PATH"
  (cd "$here/../2026-12-27-zygophyllum" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/zygophyllum")
  export LEAN_PATH="$build/zygophyllum:$LEAN_PATH"
  (cd "$here/../2026-12-27-abutilon" && sha256sum --quiet -c SHA256SUMS && bash replay.sh "$build/abutilon")
  export LEAN_PATH="$build/abutilon:$LEAN_PATH"
fi
bash replay.sh "$build/current"
export LEAN_PATH="$build/current:$LEAN_PATH"
mapfile -t modules < modules.txt
lean -j1 -M6600 --run KernelReplay.lean "${modules[@]}"
