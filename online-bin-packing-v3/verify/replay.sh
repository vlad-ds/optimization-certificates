#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export HOMEBREW_NO_AUTO_UPDATE=1 PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
unset PYTHONOPTIMIZE VERIFY_FIRST VERIFY_LOWER VERIFY_TRACE VERIFY_NATURAL_LOWER
work=$(mktemp -d .replay.XXXXXX)
trap 'rm -r -- "$work"' EXIT
export TMPDIR="$PWD/$work"
if command -v pkg-config >/dev/null && pkg-config --exists gmp; then
    cc -std=c11 -O2 -Wall -Wextra verify/check.c $(pkg-config --cflags --libs gmp) -o "$work/check"
elif command -v brew >/dev/null; then
    gmp=$(brew --prefix gmp)
    cc -std=c11 -O2 -Wall -Wextra verify/check.c -I"$gmp/include" -L"$gmp/lib" -lgmp -o "$work/check"
else
    cc -std=c11 -O2 -Wall -Wextra verify/check.c -lgmp -o "$work/check"
fi
"${PYTHON:-python3}" verify/run_tables.py "$work" "$work/check"
"${PYTHON:-python3}" verify/anchor.py inputs/v2/bounds inputs/v2/proportions inputs/v2/duals inputs/v2/bands results/anchor-case > "$work/anchor-python"
"$work/check" inputs/v2/bounds inputs/v2/proportions inputs/v2/duals 2 inputs/v2/bands --anchor results/anchor-case > "$work/anchor-c"
cmp "$work/anchor-python" "$work/anchor-c"
cat "$work/anchor-c"
# The final record is the construction being tested.
read -r tag boundaries proportions duals target bands <<EOF
$(tail -1 results/certificates)
EOF
"${PYTHON:-python3}" - "$proportions" "$work/unbalanced" "$target" "$work/tighter" "$boundaries" "$duals" "$work/bad-dual" <<'PY'
import sys
from fractions import Fraction as F
from pathlib import Path
r=Path(sys.argv[1]).read_text().splitlines()
j,i,q=r[-1].split()
r[-1]=f'{j} {i} {F(q)/2}'
Path(sys.argv[2]).write_text('\n'.join(r)+'\n')
Path(sys.argv[4]).write_text(str(F(sys.argv[3])-F(1,10**9)))
bounds=[F(line.split()[1]) for line in open(sys.argv[5])]
shares={(int(j),int(i)):F(q) for j,i,q in (s.split() for s in open(sys.argv[1]))}
rows=[s.split() for s in open(sys.argv[6])]
for row in rows:
    x=F(row[0])
    if not F(1,3)<=x<F(1,2):
        continue
    k=next(j for j,t in enumerate(bounds) if t<=x)
    d=shares[k,2]
    if d<1:
        row[2:]=['1/2',str(1-d/2),'1']
        break
else: raise AssertionError('large-class matched-pair control')
Path(sys.argv[7]).write_text(''.join(' '.join(row)+'\n' for row in rows))
PY
"${PYTHON:-python3}" - "$boundaries" "$proportions" "$duals" "$work/overfull" "$work/missing-cut" <<'PYCONTROLS'
from fractions import Fraction as F
from pathlib import Path
import sys
bounds, shares, duals, bad_share, bad_dual = map(Path, sys.argv[1:])
p = [line.split() for line in shares.read_text().splitlines()]
edges = [F(line.split()[1]) for line in bounds.read_text().splitlines()]
j = edges.index(F(1, 3)) + 1
# Keep all shares and their sum while assigning an infeasible cardinality.
next(row for row in p if int(row[0]) == j)[1] = '250'
bad_share.write_text(''.join(' '.join(row)+'\n' for row in p))
d = [line.split() for line in duals.read_text().splitlines()]
i = next(i for i, row in enumerate(d) if F(row[0]) == F(1, 4))
d[i-1][1] = d[i][1]
del d[i]
bad_dual.write_text(''.join(' '.join(row)+'\n' for row in d))
PYCONTROLS
reject() {
    name=$1
    shift
    if "$@" >"$work/failure" 2>&1; then
        echo "FAIL accepted $name" >&2
        exit 1
    fi
    case "$name" in
        */anchor-range) expected="actual-size case parameters";;
        */missing-cut) expected="scenario coverage";;
        C/overfull) expected="container or share";;
        Python/overfull) expected="reservation exceeds capacity";;
        */unbalanced) expected="reserve balance";;
        */matched-pair) expected="matched pair";;
        Python/LP-mass) expected="LP conic combination";;
        C/LP-mass) expected="fixed-table LP objective mismatch";;
        Python/*) expected="target exceeded";;
        C/*) expected="knapsack exceeds target";;
    esac
    grep -F "$expected" "$work/failure" >/dev/null || { cat "$work/failure" >&2; exit 1; }
    echo "rejected $name ($expected)"
}
awk '{$4=2; print}' results/anchor-case > "$work/anchor-bad"
reject "Python/anchor-range" "${PYTHON:-python3}" verify/anchor.py inputs/v2/bounds inputs/v2/proportions inputs/v2/duals inputs/v2/bands "$work/anchor-bad"
reject "C/anchor-range" "$work/check" inputs/v2/bounds inputs/v2/proportions inputs/v2/duals 2 inputs/v2/bands --anchor "$work/anchor-bad"
mkdir "$work/unstratified"
cp certificate/closure "$work/unstratified/closure"
: > "$work/unstratified/bands"
for engine in Python C; do
    for control in tighter altered unbalanced matched-pair overfull missing-cut unstratified; do
        a=$proportions
        d=$duals
        r=$target
        extra=
        trialbands=$bands
        case "$control" in
            unstratified) trialbands="$work/unstratified/bands";;
            overfull) a="$work/overfull";;
            missing-cut) d="$work/missing-cut";;
            tighter) r=$(cat "$work/tighter");;
            altered) extra=--alter-weight;;
            unbalanced) a="$work/unbalanced";;
            matched-pair) d="$work/bad-dual";;
        esac
        case "$control" in
            tighter|unstratified) export VERIFY_FIRST=results/fixed-table-lp;;
            *) unset VERIFY_FIRST;;
        esac
        if [ "$engine" = Python ]; then
            reject "$engine/$control" "${PYTHON:-python3}" verify/exact.py "$boundaries" "$a" "$d" "$r" --bands "$trialbands" $extra
        else
            reject "$engine/$control" "$work/check" "$boundaries" "$a" "$d" "$r" "$trialbands" $extra
        fi
    done
done
unset VERIFY_FIRST
"${PYTHON:-python3}" search/witness.py > "$work/proxies"
cmp results/binding.txt "$work/proxies"
"${PYTHON:-python3}" verify/feasible_bin.py > "$work/bin"
cmp results/feasible-bin.txt "$work/bin"
VERIFY_NATURAL_LOWER=1 "${PYTHON:-python3}" verify/lp.py
"${PYTHON:-python3}" - "$work/lower" <<'PYMASS'
from fractions import Fraction as F
from pathlib import Path
import sys
lines=Path('results/fixed-table-lp').read_text().splitlines()
for i in range(1,len(lines)):
    mass,rest=lines[i].split(' ',1)
    lines[i]=f'{F(mass)/2} {rest}'
Path(sys.argv[1]).write_text('\n'.join(lines)+'\n')
PYMASS
reject "Python/LP-mass" "${PYTHON:-python3}" verify/lp.py "$work/lower"
reject "C/LP-mass" env VERIFY_LOWER="$work/lower" "$work/check" "$boundaries" "$proportions" "$duals" "$target" "$bands"
"${PYTHON:-python3}" verify/simulate.py "$boundaries" "$proportions" "$duals" "$bands" > "$work/streams"
cmp results/streams.txt "$work/streams"
cat "$work/streams"
shasum -a 256 -c results/SHA256SUMS
