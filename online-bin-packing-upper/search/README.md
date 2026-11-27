# Reproducing the design search

Run `search/reproduce.sh` from the proof directory with NumPy and SciPy installed in the chosen Python environment. Set `PYTHON` to its interpreter path if needed. The search starts at the saved proportions and scenario duals for the final structural refinement. It produces new candidate files in `search/output/`. Floating-point solver versions can choose different vertices of the same LP face. The certified conclusion is reproducible exactly with `verify/replay.sh`.

The design search uses one thread. Its pricing routine keeps sizes on a strict 128-bit integer grid and uses binary floating-point surplus only for choosing candidate patterns. The proof verifiers use their own arbitrary-precision rational pricing implementations. The published duals also include a final exact simplex and knapsack pass on the controlling scenarios.

The exact polishing simplex is redistributed from the Martin v1.0 release under Apache 2.0. See the included upstream notice and `inputs/UPSTREAM-LICENSE`.

The fine-grid discovery routine may prune a search branch when its fractional bound is below 1.56. This speeds the search for globally binding patterns near the incumbent. Both exact upper-bound verifiers price the full certificate, including scenarios below 1.56.
