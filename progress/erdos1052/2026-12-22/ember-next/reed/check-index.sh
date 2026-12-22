#!/usr/bin/env bash
# The index classification is available on the original upstream route only.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
d=$(mktemp -d "${TMPDIR:-/tmp}/reed-index.XXXXXXXX")
echo "$d"
cp "$here/SevenIndex.lean" "$d/"
cd "$d"
export LEAN_NAT_MAX_SIZE=40000000000
lean -j1 -M5300 -DElab.async=false -o SevenIndex.olean SevenIndex.lean >SevenIndex.audit.log 2>&1 || { head -c 1800 SevenIndex.audit.log; exit 1; }
if grep -E 'warning:|error:|sorryAx' SevenIndex.audit.log; then exit 1; fi
if [[ ${1:-} == --record ]];then cp SevenIndex.audit.log "$here/";fi
cmp "$here/SevenIndex.audit.log" SevenIndex.audit.log
sha256sum SevenIndex.{lean,olean,audit.log} >SevenIndex.hash
cat SevenIndex.audit.log
