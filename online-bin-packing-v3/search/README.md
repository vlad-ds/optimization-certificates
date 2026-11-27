# Building and checking the table

The proof uses the rational tables in `certificate/`. The offline command `verify/replay.sh` needs Python 3.9 or newer, GMP, a C compiler and `shasum`. It runs two independent exact verifiers and compares every scenario result. None of the design packages or numerical solvers is required for verification.

## Numerical design

The initial taxonomy is the v2 table. The design extends it through 1/160, inserts midpoints in five windows around 1/3, 1/5, 1/8, 1/4 and 3/7, and considers 26 rational tiny reservations. The regular count menus contain both endpoint-fitting counts and counts targeting candidate reservations. The optimizer works with container counts per arriving item and tiny-container counts per unit of guaranteed closed load. Scenario charges and the special-class duals are optimized jointly by successive linearization with HiGHS. An auxiliary density bound and trial knapsack patterns stabilize the numerical search. In selected discovery problems the highest small-class densities also represent divisible volume. A 128-bit search using rounded sizes generates candidate patterns. Bounds used at this stage do not enter the exact verification.

`search/design.sh` runs the saved numerical continuation in a fresh directory. It requires NumPy, SciPy and highspy. The array `seed/start.npy` stores the initial floating-point state in the column order defined in `design.py`. The saved fractional rates and duals used for the theorem are `seed/proportions` and `seed/duals`. Numerical solver versions can change the choice of LP solution.

## Exact conversion

`round_table.py` converts item fractions to integer multiples of one hundred-millionth and normalizes the resulting exact container frequencies. `regular_slack.py` transfers a small fraction of selected small-class items from the lowest to the highest supported count while preserving the total item fraction. This leaves room below the approximate common density in those classes. The transfer uses rational arithmetic.

`bands.py` constructs tiny-band boundaries from changes in guaranteed cardinality and a supplementary rational mesh. It computes the worst mean fill across the fine partition, then greedily combines neighboring bands whenever the same guarantee survives. Every delivered band is checked directly by each verifier.

`tiny_weights.py` selects row-wise factors of at least one for the tiny-item weight. Such an increase preserves the online lower coverage. Rows dominated by size densities can then be priced exactly without resolving many nearly equal tiny bonuses. The factors are part of the published analysis. Their effects on all bin prices are included in both verifier traces.

`polish.py` performs exact cutting-plane optimization on the remaining largest scenario bounds and recovers the conic lower certificate. `search/repolish.sh` reproduces the final duals and the lower certificate from the exact proportions and the saved pre-polishing duals, using only Python. `search/rebuild.sh` additionally rebuilds the proportions, bands and weight profile from the saved numerical checkpoint. The latter requires NumPy and a C compiler for the candidate-pricing step.

Historical input tables and the exact simplex come from Martin's tagged release at commit 9f3bdaf840a33f5c373c44426aa11e3868b93a20. The data are distributed under CC BY 4.0 and the simplex under Apache 2.0. [Release](https://github.com/ksnmartin/online-bin-packing-bounds/tree/9f3bdaf840a33f5c373c44426aa11e3868b93a20) · [Notice](UPSTREAM-NOTICE) · [Code license](../inputs/UPSTREAM-LICENSE) · [Data license](../inputs/UPSTREAM-DATA-LICENSE.md)

## Other geometries tested

A separate search expanded the tiny menu to 185 existing threshold cuts and complements. Its saved numerical checkpoints used additional targets including 27/82, 799/2400 and 49/100. A second search allowed the fullest small container fitting below one half to take the positive reservation 50001/100000. The saved checkpoint of that search assigned the padded type zero share. These were design experiments. The distributed theorem is determined by the tables under `certificate/` and the exact checks.
