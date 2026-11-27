#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
raw=$(mktemp -d "$root/design.XXXXXX")
candidate=
cleanup() {
    rm -r -- "$raw"
    if [ -n "$candidate" ]; then rm -r -- "$candidate"; fi
}
trap cleanup EXIT
mkdir -p "$raw/certificate" "$raw/search/output" "$raw/work"
cp certificate/bounds certificate/reserves certificate/bands "$raw/certificate/"
cp search/checkpoint/proportions search/checkpoint/duals "$raw/search/output/"
cc -O3 -shared -fPIC search/pricing.c -o "$raw/work/pricing.so"
target=$(cat search/checkpoint/target)
if ! search/finish.sh "${raw##*/}" "$target" "$target" > "$raw/report"; then cat "$raw/report"; exit 1; fi
candidate=$(awk '$1=="Rounded" && $2=="certificate" && $3=="directory" { print $4 }' "$raw/report")
case "$candidate" in candidate.*) ;; *) exit 1;; esac
case "$candidate" in */*) exit 1;; esac
for file in bounds proportions duals bands closure reserves tiny-weights global-anchors; do
    cmp "certificate/$file" "$candidate/certificate/$file"
done
cmp results/fixed-table-lp "$candidate/search/output/fixed-table-lp"
cmp results/new.scenarios "$candidate/search/output/scenarios"
tail -2 "$raw/report"
echo "Checkpoint reconstruction matches the published table, LP and scenario trace."
