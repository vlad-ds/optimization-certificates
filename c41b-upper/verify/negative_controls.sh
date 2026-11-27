#!/usr/bin/env bash
# Negative controls: every corrupted certificate must be REJECTED by BOTH verifiers.
# usage: negative_controls.sh PYTHON JOBS
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(dirname "$HERE")"
PY="${1:-python3}"; JOBS="${2:-4}"
CERT="$ROOT/results/cert.json"
TMP="$HERE/_neg_tmp"; rm -rf "$TMP"; mkdir -p "$TMP"
"$PY" "$HERE/mutate.py" "$CERT" "$TMP" || exit 2
fail=0
run() { # name, args...
  local name="$1"; shift
  "$PY" "$HERE/verifier1.py" "$@" --jobs "$JOBS" --quiet > "$TMP/$name.v1.log" 2>&1; local r1=$?
  "$HERE/verifier2" "$@" --jobs "$JOBS" > "$TMP/$name.v2.log" 2>&1; local r2=$?
  local m1 m2
  m1=$(grep -h "REJECT" "$TMP/$name.v1.log" | head -1); m2=$(grep -h "REJECT" "$TMP/$name.v2.log" | head -1)
  if [ $r1 -ne 0 ] && [ $r2 -ne 0 ]; then
    echo "ok   $name: v1 -> ${m1:-exit $r1} | v2 -> ${m2:-exit $r2}"
  else
    echo "FAIL $name: v1 exit $r1, v2 exit $r2 (a corrupted certificate was accepted)"; fail=1
  fi
}
run claim_below_relaxation_sup "$CERT" --T 1731/1000
run claim_tighter_by_0.0001    "$CERT" --T 17319/10000
run claim_below_5_3            "$CERT" --T 166/100
for c in truncated collapsed_subtree changed_split flipped_turn flipped_turn_domain nonunit_angle badhash; do
  run "$c" "$TMP/$c/cert.json"
done
rm -rf "$TMP"
if [ $fail -eq 0 ]; then echo "NEGATIVE CONTROLS: all rejected by both verifiers"; exit 0; fi
echo "NEGATIVE CONTROLS: FAILURE"; exit 1
