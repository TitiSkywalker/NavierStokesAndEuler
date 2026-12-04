#!/bin/bash
# axioms per module: axioms_pm.sh <tree> <out> <module,...> <name,...>
set -uo pipefail
T=$(realpath "$1"); O=$(realpath -m "$2"); : > "$O"
for m in ${3//,/ }; do
  F=$(mktemp "${TMPDIR:-/tmp}/ax-XXXXXX.lean")
  { echo "import $m"; for t in ${4//,/ }; do echo "#print axioms $t"; done; } > "$F"
  ( cd "$T" && lake env lean "$F" ) >> "$O" 2>&1; echo "rc=$? module=$m" >> "$O"; rm -f "$F"
done
cat "$O"
