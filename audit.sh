#!/usr/bin/env bash
# Cold build of this package (dependency caches are kept) followed by an axiom audit.
set -uo pipefail
cd "$(dirname "$0")"
fail=0
echo '$ lake env lean --version'; lake env lean --version || fail=1
echo "mathlib rev: $(git -C .lake/packages/mathlib rev-parse HEAD)"
if grep -nEw 'sorry|admit|native_decide|axiom|unsafe|InternalOracle|implemented_by|extern' UnitaryPerfect.lean UnitaryPerfect/*.lean; then
  echo 'source scan: FAIL'; fail=1
else echo 'source scan: clean'; fi
echo '$ rm -rf .lake/build && lake build'
rm -rf .lake/build
lake build 2>&1 | tail -n 200; st=${PIPESTATUS[0]}
echo "lake build exit status: $st"; [ "$st" -eq 0 ] || fail=1
echo '$ lake env lean -M 3072 Audit.lean'
out=$(lake env lean -M 3072 Audit.lean 2>&1); st=$?
printf '%s\n' "$out"
echo "axiom audit exit status: $st"; [ "$st" -eq 0 ] || fail=1
want=$(grep -c '^#print axioms' Audit.lean)
# Lean wraps long axiom lists, so join continuation lines (leading space) first.
flat=$(printf '%s\n' "$out" | awk '/^ /{printf "%s", $0; next} {if (NR>1) print ""; printf "%s", $0} END{print ""}')
good=$(printf '%s\n' "$flat" | grep -cE "(does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$")
echo "declarations using only standard axioms: $good / $want"; [ "$good" -eq "$want" ] || fail=1
[ "$fail" -eq 0 ] && echo 'AUDIT PASS' || echo 'AUDIT FAIL'
exit $fail
