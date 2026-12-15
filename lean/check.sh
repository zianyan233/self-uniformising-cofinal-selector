#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lock=/tmp/math-sprint-lean-build.lock
while ! mkdir "$lock" 2>/dev/null; do sleep 3; done
trap 'rmdir "$lock"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
if [[ ${1-} == --update ]]; then
  printf '$ lake update\n'
  lake update
fi
printf '$ lake build\n'
lake build
printf '$ lake env lean -j1 -DwarningAsError=true CofinalSelector.lean\n'
lake env lean -j1 -DwarningAsError=true CofinalSelector.lean
