#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
export TMPDIR="$d"
python3 -B cost12-coefficients.py | cmp - cost12-coefficients.log
python3 -B cost12-independent.py | cmp - cost12-independent.log
python3 -B cost12-input.py cost12-primary14.json.gz > "$d/minimal"
python3 -B cost12-input.py cost12-primary14.json.gz 0 > "$d/every"
test "$(wc -l < "$d/minimal")" -eq 122
test "$(wc -l < "$d/every")" -eq 309
echo "Verified the coefficients and both primary record sets"
g++ -Wall -Wextra -O3 -std=c++17 cost12-adaptive.cpp -lgmpxx -lgmp -o "$d/search"
verify() {
  local log="$1" input="$2"
  shift 2
  "$d/search" "$@" < "$d/$input" > "$d/result"
  cmp "$log" "$d/result"
  awk 'NF!=11 || $1!=NR || $10 || $11 {exit 1} {a+=$6;b+=$7;c+=$8;e+=$9}
       END {print NR,"rows,",a,"nodes,",b,"leaves,",c,"interval calls,",e,"product steps"}' "$d/result"
}
verify cost12-adaptive-group.log minimal 58000 30000000 group
verify cost12-adaptive.log minimal 58000 30000000
verify cost12-adaptive-review.log every 65536 30000000
verify cost12-weak127.log minimal 58000 30000000 group 127
echo "All four conditional searches reproduced with no unresolved cases or work-limit stops"
