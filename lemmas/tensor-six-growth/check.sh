#!/bin/sh
set -eu
pkg=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(CDPATH= cd -- "$1" && pwd)
prefix=$(cd "$project" && lake env lean --print-prefix)
libs=$(cd "$project" && lake env printenv LEAN_PATH)
seeds=$(CDPATH= cd -- "$2" && pwd)
cd "$pkg"
export LEAN_PATH="$pkg:$seeds:$libs"
while IFS= read -r module; do
    "$prefix/bin/lean" -j1 -o "$module.olean" "$module.lean"
done < modules.txt
