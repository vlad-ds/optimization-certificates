"""Put item fractions on a common grid before exact LP polishing."""

from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import sys


def read(path):
    return [line.split() for line in path.read_text().splitlines()]


def emit(path, rows):
    path.write_text("".join(" ".join(map(str, row)) + "\n" for row in rows))


def rounded_table(model, source, output, denominator):
    bounds = [F(q) for _, q in read(model / "bounds")]
    end = len(bounds)
    last_large = bounds.index(F(1, 3))
    reserves = {int(i): F(q) for i, q in read(model / "reserves")}
    shares = defaultdict(dict)
    for j, i, q in read(source / "proportions"):
        shares[int(j)][int(i)] = F(q)
    rounded = {}
    for j, row in shares.items():
        fill = {i: reserves[i] - bounds[-1] if j == end else F(i) for i in row}
        total = sum(a * fill[i] for i, a in row.items())
        desired = {i: denominator * a * fill[i] / total for i, a in row.items()}
        counts = {i: q // 1 for i, q in desired.items()}
        remaining = denominator - sum(counts.values())
        order = sorted(counts, key=lambda i: (counts[i] - desired[i], i))
        for i in order[:remaining]:
            counts[i] += 1
        rates = {i: n / fill[i] for i, n in counts.items() if n}
        normalizer = sum(rates.values())
        rounded[j] = {i: rate / normalizer for i, rate in rates.items()}
    emit(
        output / "proportions",
        ((j, i, q) for j, row in rounded.items() for i, q in row.items()),
    )
    duals = []
    for row in read(source / "duals"):
        x, y, u, v, w = map(F, row)
        k = next((j for j in range(2, end) if bounds[j] <= x), end)
        if k <= last_large:
            d = rounded[k][2]
            a = 1 - d
            u = max(u, (1 - a * w) / (1 + d), (1 - a - (1 - w) * d) / (2 * d))
            v = max(u, v, 1 - d * u)
            if a:
                v = max(v, (1 - (2 * u + 1 - w) * d) / a)
            assert 0 <= u <= v <= 1
        duals.append((x, y, u, v, w))
    emit(output / "duals", duals)


if __name__ == "__main__":
    model, source, output = map(Path, sys.argv[1:4])
    output.mkdir(exist_ok=True)
    rounded_table(model, source, output, int(sys.argv[4]))
