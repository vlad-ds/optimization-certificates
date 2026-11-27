"""Choose the coarsest subsequence preserving the dense grid's common fill bound."""
from fractions import Fraction as F
from pathlib import Path
import sys


def make(directory):
    bounds = [F(line.split()[1]) for line in (directory / "bounds").read_text().splitlines()]
    reserves = {int(i): F(q) for i, q in (s.split() for s in (directory / "reserves").read_text().splitlines())}
    tiny = {reserves[int(i)]: F(a) for j, i, a in (s.split() for s in
            (directory / "proportions").read_text().splitlines()) if int(j) == len(bounds)}
    top = bounds[-1]
    low = top / 2
    edges = {low, top} | {top * (200+i)/400 for i in range(1, 200)}
    for cap in tiny:
        edges.update(cap/i for i in range(1+cap//top, 1+cap//low))

    def fill(lo, hi):
        return sum(a * max(cap-hi, lo*(cap//hi)) for cap, a in tiny.items())

    ordered = [F(0), *sorted(edges)]
    required = min(fill(lo, hi) for lo, hi in zip(ordered, ordered[1:]))
    selected = [ordered[0]]
    i = 0
    while i < len(ordered)-1:
        j = i+1
        while j+1 < len(ordered) and fill(ordered[i], ordered[j+1]) >= required:
            j += 1
        selected.append(ordered[j])
        i = j
    assert min(fill(lo, hi) for lo, hi in zip(selected, selected[1:])) == required
    (directory / "bands").write_text("".join(f"{x}\n" for x in selected[1:-1]))
    (directory / "closure").write_text("hybrid-uniform\n")


if __name__ == "__main__":
    make(Path(sys.argv[1]))
