#!/bin/sh
set -eu
pkg=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(CDPATH= cd -- "$1" && pwd)
prefix=$(cd "$project" && lake env lean --print-prefix)
libs=$(cd "$project" && lake env printenv LEAN_PATH)
cd "$pkg"
export LEAN_PATH="$pkg:$libs"
check() {
    "$prefix/bin/lean" -j1 -o "$1.olean" "$1.lean"
}
check CoverEnumeration
check CoverSearch
check CoveringGrowth
check CoverInterpolation
check Research/ProjectImports
while IFS= read -r module; do
    file=$(echo "$module" | tr . /)
    check "$file"
done < modules.txt
check SizeCountBridge
check CoverExponentialLower
check CoverDenseFrames
check CoverCountScale
