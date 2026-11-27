"""Empirical sanity check (not part of the proof).  On random instances, per point (torus of area n,
or n uniform points in [0,sqrt n]^2):
  dual   = 2 sum u - sum_e (u_a+u_b-|ab|)^+ with u = lam r2 computed on the instance (a valid lower bound
           for THAT instance's tour, Lemma 1),
  frac2m = fractional 2-matching LP (degree 2, 0<=x<=1) on the 12-NN graph,
  2fac   = integer 2-factor (same graph, HiGHS MIP),
  subLP  = 2-matching LP plus subtour cuts for connected components, iterated until the support is connected,
  2opt   = a 2-opt tour (heuristic upper bound).
Usage: python empirical.py OUT.json"""
import json, subprocess, sys, os, time
import numpy as np, scipy.sparse as sp
from scipy.spatial import cKDTree
from scipy.sparse.csgraph import connected_components
import highspy

LAM = 0.5565
K = 12
here = os.path.dirname(os.path.abspath(__file__))


def instance(n, torus, seed):
    rng = np.random.default_rng(seed)
    side = np.sqrt(n)
    P = rng.random((n, 2)) * side
    T = cKDTree(P, boxsize=side if torus else None)
    d, i = T.query(P, K + 1)
    return P, side, d[:, 1:], i[:, 1:]


def edges(d, i):
    n = len(d)
    a = np.repeat(np.arange(n), K); b = i.ravel(); w = d.ravel()
    lo, hi = np.minimum(a, b), np.maximum(a, b)
    _, idx = np.unique(lo.astype(np.int64) * n + hi, return_index=True)
    return lo[idx], hi[idx], w[idx]


def solve(n, a, b, w, integer=False, cuts=()):
    m = len(w)
    rows = [sp.csr_matrix((np.ones(2 * m), (np.r_[a, b], np.r_[np.arange(m), np.arange(m)])), shape=(n, m))]
    rlo = [2.0 * np.ones(n)]; rhi = [2.0 * np.ones(n)]
    for S in cuts:
        inS = np.zeros(n, bool); inS[S] = True
        cross = (inS[a] != inS[b]).astype(float)
        rows.append(sp.csr_matrix(cross[None, :])); rlo.append(np.array([2.0])); rhi.append(np.array([np.inf]))
    A = sp.vstack(rows).tocsc()
    h = highspy.Highs(); h.setOptionValue("output_flag", False); h.setOptionValue("threads", 4)
    if integer:
        h.setOptionValue("mip_rel_gap", 1e-6); h.setOptionValue("time_limit", 600.0)
    lp = highspy.HighsLp(); lp.num_col_ = m; lp.num_row_ = A.shape[0]
    lp.col_cost_ = w; lp.col_lower_ = np.zeros(m); lp.col_upper_ = np.ones(m)
    lp.row_lower_ = np.concatenate(rlo); lp.row_upper_ = np.concatenate(rhi)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr; lp.a_matrix_.index_ = A.indices; lp.a_matrix_.value_ = A.data
    if integer:
        lp.integrality_ = [highspy.HighsVarType.kInteger] * m
    h.passModel(lp); h.run()
    info = h.getInfo()
    val = info.objective_function_value
    bound = info.mip_dual_bound if integer else val
    return val, bound, np.array(h.getSolution().col_value)


def subtour_lp(n, a, b, w, rounds=60):
    cuts = []
    for r in range(rounds):
        val, _, x = solve(n, a, b, w, cuts=cuts)
        sup = x > 1e-7
        G = sp.csr_matrix((np.ones(sup.sum()), (a[sup], b[sup])), shape=(n, n))
        nc, lab = connected_components(G, directed=False)
        if nc == 1:
            return val, r, len(cuts)
        for c in range(nc):
            cuts.append(np.where(lab == c)[0])
    return val, rounds, len(cuts)


def two_opt(P, side, torus, nb):
    inp = f"{len(P)} {int(torus)} {float(side)!r}\n" + "\n".join(f"{float(x)!r} {float(y)!r}" for x, y in P) + "\n" + \
          "\n".join(" ".join(map(str, row)) for row in nb) + "\n"
    exe = os.path.join(here, "two_opt")
    r = subprocess.run([exe, str(K)], input=inp, capture_output=True, text=True, check=True)
    return float(r.stdout)


def main(out):
    res = []
    for (n, torus, seed, do_int) in [(5000, True, 1, True), (20000, True, 2, False),
                                     (10000, False, 3, True), (40000, False, 4, False)]:
        t0 = time.time()
        P, side, d, i = instance(n, torus, seed)
        a, b, w = edges(d, i)
        u = LAM * d[:, 1]
        dual = 2 * u.sum() - np.maximum(u[a] + u[b] - w, 0).sum()
        f2m, _, _ = solve(n, a, b, w)
        rec = {"n": n, "torus": torus, "seed": seed, "dual_lam_r2": dual / n, "frac2match": f2m / n}
        if do_int:
            v, bd, _ = solve(n, a, b, w, integer=True)
            rec["two_factor"] = v / n; rec["two_factor_dual_bound"] = bd / n
        sv, rounds, ncuts = subtour_lp(n, a, b, w)
        rec["subtour_component_LP"] = sv / n; rec["subtour_rounds"] = rounds; rec["subtour_cuts"] = ncuts
        rec["two_opt_tour"] = two_opt(P, side, torus, i) / n
        rec["seconds"] = round(time.time() - t0, 1)
        print(json.dumps(rec), flush=True)
        res.append(rec)
    json.dump({"lambda": LAM, "knn": K, "note": "per point; torus side sqrt(n) or square [0,sqrt n]^2; "
               "LP/2-factor restricted to the 12-NN graph", "instances": res}, open(out, "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1])
