Numerical exploration (not part of the proof).

* `area.py`: hull area of disc + Reuleaux polygons by support-function sampling (inner polygon).
* `core.h`, `lib.c`, `cwrap.py`: fast C lower approximation of the hull area (grid hull), loaded via ctypes.
  Build with `cc -O3 -shared -fPIC -o libcore.so lib.c -lm`.
* `opt2.py BODIES NRESTARTS KG`: multistart Nelder–Mead minimisation of the hull area
  (e.g. `python opt2.py 3,5,7 112 128`).
* `refine.py`: refines the best D+B3+B5+B7 placements (KG = 512) and evaluates them with 2^20 directions.

Numerical minima found (hull area): D+B3+B5 0.834781, D+B3+B5+B9 0.835501, D+B3+B5+B7 0.836491,
D+B3+B5+B7+B9 0.837296.
