#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    printf 'Usage: %s /path/to/pinned-formal-conjectures-checkout\n' "$0" >&2
    exit 2
fi

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
checkout=$(CDPATH= cd -- "$1" && pwd)
revision=9097e2f90e66d2f6244209cb1c07f7120d17ec53
lean_commit=819816b2e0a3bf405af45ae5c7af2491d8f5bee6

if [ "$(git -C "$checkout" rev-parse HEAD)" != "$revision" ]; then
    printf 'Formal Conjectures must be at commit %s.\n' "$revision" >&2
    exit 1
fi
git -C "$checkout" diff --quiet HEAD
cd "$checkout"
version=$(lake env lean --version)
case "$version" in
    *"$lean_commit"*) printf '%s\n' "$version" ;;
    *) printf 'Expected Lean commit %s; got %s.\n' "$lean_commit" "$version" >&2; exit 1 ;;
esac
lake build '+FormalConjectures.OptimizationConstants.«1a»:olean'
base_path=$(lake env printenv LEAN_PATH)

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp -R "$here/C1aUpper" "$scratch/"
LEAN_PATH="$base_path:$scratch"
export LEAN_PATH
for module in Kron Data262144 Analytic Main262144 Axioms262144; do
    printf 'Checking %s\n' "$module"
    lake env sh -c '
        cd "$1"
        export LEAN_PATH="$2"
        lean -o "C1aUpper/$3.olean" "C1aUpper/$3.lean"
    ' sh "$scratch" "$LEAN_PATH" "$module"
done
