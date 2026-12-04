#!/bin/bash
# Final verification: round trip of every step patch on a fresh f9e8bc5, from-scratch build,
# statement guard, axioms, sorry placement. Leaves the tree in final/tree.
set -uo pipefail
export TMPDIR=/data/liguchan/tmp XDG_CACHE_HOME=/data/liguchan/.cache PIP_CACHE_DIR=/data/liguchan/.cache/pip
E=/data/liguchan/Lean/Treant/local/ns-e2e2; S=/data/liguchan/Lean/Treant/scripts/e2e
RT=/data/liguchan/tmp/ns-e2e2-roundtrip
rm -rf "$RT"; mkdir -p "$RT"
git clone -q "$E/branches" "$RT/tree"; git -C "$RT/tree" checkout -q f9e8bc5b38b6e212696e8a30e3e91517af887bbd
for p in "$E"/work/.lake/treant/pipeline/[0-9][0-9]-*/changes.patch; do
  [ -s "$p" ] || { echo "empty: $p"; continue; }
  git -C "$RT/tree" apply --whitespace=nowarn "$p" && echo "applied: $p"
done
diff -r -q -x .lake -x .git "$RT/tree" "$E/work" && echo "ROUNDTRIP IDENTICAL"
rm -rf "$E/final"; mkdir -p "$E/final"; cp -a "$RT/tree" "$E/final/tree"
mkdir -p "$E/final/tree/.lake"
cp -a /data/liguchan/Lean/projects/NavierStokesAndEuler-fork/.lake/packages "$E/final/tree/.lake/packages"
(cd "$E/final/tree" && lake exe cache get > "$E/final_cache_get.log" 2>&1)
LEAN_NUM_THREADS=${W:-256} "$S/build.sh" "$E/final/tree" "$E/final_build" NavierStokes Euler ComparatorChallenges
M="NavierStokes.ComparatorSolution,Euler.Solution,ComparatorChallenges.NavierStokes,ComparatorChallenges.Euler"
K="NavierStokes.Comparator.navier_stokes_breakdown_R3,NavierStokes.Comparator.navier_stokes_breakdown_periodic,Euler.euler_breakdown_R3,Euler.exists_compact_smooth_euler_singularity"
"$S/guard_check.sh" "$E/final/tree" "$E/final_guard.txt" "$M" "$K" > /dev/null 2>&1
diff "$E/base_guard.txt" "$E/final_guard.txt" && echo "GUARD IDENTICAL"
"$E/axioms_pm.sh" "$E/final/tree" "$E/final_axioms.txt" "$M" "$K" > /dev/null 2>&1
diff "$E/base_axioms.txt" "$E/final_axioms.txt" && echo "AXIOMS IDENTICAL"
grep 'declaration uses .sorry.' "$E/final_build.log"
"$S/count.sh" "$E/final/tree" | tee "$E/final_count.txt"
