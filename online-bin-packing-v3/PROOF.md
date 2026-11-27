# A deterministic online bin-packing bound

**Theorem.** For deterministic classic one-dimensional online bin packing, the algorithm below satisfies \(A(I)\le R\,\mathrm{OPT}(I)+109086\) on every finite input. Its asymptotic competitive ratio is at most **1.571839305182**. The exact value of the upper bound is

\[
R=\frac{9068528068176107775255162186501979509}{5769373522015766266514729318500000000}.
\]

The improvement over the exact v2 ceiling is approximately 0.0010872178. Both verifiers exhaust all 2,481 scenarios. The table has 902 nonhuge regular classes, a cutoff of 1/160, and 9 independently balanced tiny pools. A maximizing bin and its unit-load realization are included. [Binding pattern](results/binding.txt) · [Feasible bin](results/feasible-bin.txt)

| Calibration | Scenarios | Verified ceiling, rounded upward |
|---|---:|---:|
| Balogh et al. | 402 | 1.5782895556 |
| Martin | 402 | 1.5782147437 |
| v1 | 947 | 1.5761380989 |
| v2 | 1,717 | 1.572926523027 |

For each finite sequence of real sizes in \((0,1]\), the algorithm places each item before seeing the next, uses unit bins and never relocates an item. Write \(A\) for its bin count and \(O\) for the minimum possible offline count. We prove \(A\le RO+C\). Consequently the limsup of the worst ratio over inputs with \(O\to\infty\) is at most \(R\).

## Algorithm

[Boundaries](certificate/bounds) give \(1=b_0>b_1=1/2>\cdots>b_M=H\), including \(1/3\). Class \(j\) is \((b_j,b_{j-1}]\). Items above one half are huge. Among classes below the huge class, those with lower endpoint at least one third are large and the remaining indexed classes are small. Items in \((0,b_M]\) are tiny. The [proportions](certificate/proportions) prescribe fractions of containers. A missing row entry has share zero. Each container stays in one bin for its lifetime. A reservation above one half is positive and every other reservation is negative. A bin may contain one of either sign or one of each. Two opposite-sign reservations fit when their sum is at most one.

A huge item reserves its exact size. A large-class singleton also reserves its exact size. A pair formed on a large arrival of size \(s\) reserves \(s+b_{j-1}\). A pair formed by a negative-container arrival reserves the former singleton size plus \(b_{j-1}\). The reservation then stays fixed, including after completion. A small container of type \(i\) reserves \(i b_{j-1}\) and accepts exactly \(i\) items unless input ends earlier. A tiny type \(i\) reserves the volume \(T_i\) in the [reserve table](certificate/reserves). A huge item of size up to \(1-T_i\) fits a lone negative tiny reservation \(T_i\). The [band file](certificate/bands) partitions \((0,H]\) into intervals \((l,h]\). Each interval has its own independent tiny pool and uses the same reserve shares. For reservation \(T_i\) put \(k_i=\lfloor T_i/h\rfloor\). If \(lk_i>T_i-h\), close after exactly \(k_i\) items. Otherwise close as soon as load exceeds \(T_i-h\). In both cases a closed reservation holds more than \(F_i(l,h)=\max(T_i-h,lk_i)\) volume.

Keep at most one open container for each small class and at most one for each tiny band. On arrival fill the open container of the appropriate pool, if present. To create one, let \(n_i\) be the number of type-\(i\) containers created in that pool and \(n=\sum_i n_i\). Choose the least type of positive share with \(n_i\le\alpha_i n\). The shares sum to one, so such a type exists. Match the new container immediately as described below, then insert the item. Closing a container to further items leaves its reservation available to a partner whenever its bin is lone.

A large singleton is *temporary* while alone and *regular* once matched. A pair is *declared* while awaiting its second item and *regular* when full. In its class let \(P\) count all pairs, \(n\) count all containers and \(d=\alpha_2>0\). Compute quotas before each transition. A lone bin contains exactly one container. In the rules below, “first” means earliest bin creation, “largest” refers to reservation and ties go to the earliest bin. Use the following order.

1. A huge item joins the largest fitting lone negative or opens a bin. Matching a temporary singleton makes it regular.
2. A new negative from a small or tiny pool joins the first fitting lone positive. If none exists, find the largest temporary large singleton for which its class has \(P<\lfloor dn\rfloor\) and the conservative size \(2b_{j-1}\) fits this negative. This eligibility test is the same for all temporary singletons of a given class. Promote that singleton to a declared pair and combine the two. If there is no candidate, open a bin.
3. A new positive from such a pool joins the first fitting lone negative other than a temporary singleton. Failing that, it joins the largest fitting temporary singleton, making it regular. Otherwise open a bin.
4. A large arrival first completes the most recently declared pair of its own class, if any. Otherwise, if \(P=\lfloor dn\rfloor\), form a singleton. Join the largest fitting lone positive and become regular, or open a bin and become temporary. If \(P<\lfloor dn\rfloor\), calculate \(V=s+b_{j-1}\) once and first try to create a declared pair sharing the first lone negative that fits \(V\). If none fits, join the largest temporary singleton of the same class to make a regular pair in its bin. If neither is possible, open a bin for a declared pair.

A promotion replaces one singleton by one pair. The negative-triggered promotion test uses the conservative class endpoint. All large-triggered pair placements use the calculated reservation, including an in-place promotion of an earlier temporary singleton. All decisions above use only the current state and the arriving item. Small counts bound actual load by the reservation. For count-based tiny closure, \(k_i h\le T_i\). For volume-based closure an open container has load at most \(T_i-h\) and the next item has size at most \(h\). The pair holds one known item plus another of size at most the class upper endpoint. For an in-place completed pair the arriving item is known and the previous singleton is at most the upper endpoint. These observations prove physical feasibility, including partially filled containers.

## A separating threshold

At termination, every lone positive and lone negative have total reservation strictly greater than one. Indeed, consider the later instant at which one acquired its current sign. The earlier container already existed alone with its present reservation, since a matched container never becomes lone. The ordinary, huge and singleton placement rules all inspect compatible opposite signs before opening a bin. A new lone large pair, including one formed by promotion, is possible only after looking for a negative bin fitting the reservation used for that bin. Two large containers of opposite sign cannot fit, as their volumes exceed two thirds and one third. This covers every way the later container can remain alone.

Choose \(t\) strictly between the maximum of zero and all lone-positive gaps \(1-V\), and the minimum of one half and all lone-negative reservations. The preceding separation and positive item sizes make this interval nonempty, also when one sign is absent. Avoid the finitely many endpoints in [the scenario table](certificate/duals). Write \((x,y)\) for its unique row containing \(t\). Both verifiers check coverage of \([0,1/2]\) and subdivision at every class boundary and every fixed reservation or its complement in this range. Therefore every fixed-reservation test below is constant throughout the row.

Read \(u,v,w\) from this row. A positive container has charge 1 for \(V\ge1-t\) and \(w\) otherwise. A negative has charge \(1-w\) for \(V\le t\) and 1 otherwise. A lone container has charge 1. In a paired bin, if one charge equals one the other is nonnegative; otherwise the charges are \(w\) and \(1-w\), also summing to one. A huge item receives the charge of its container. For a large class lying entirely on one side of \(t\), its singleton charge can be computed using the class upper endpoint. A large pair is always positive and its charge is nondecreasing in its reservation. Therefore the computed charge at \(2b_{j-1}\) upper-bounds the actual charge at the possibly smaller physical reservation. The only fixed charge breakpoints needed here are those of the computed upper charge.

## Quotas and basic classes

For each ordinary pool with \(m\) supported types, writing \(n_i=\alpha_i n+e_i\) gives \(e_i\le1\) by induction on creation. The deviations sum to zero. Hence the sum of positive deviations and the sum of absolute negative deviations coincide and are at most \(m-1\). For fixed type charges \(r_i\in[0,1]\) this bounds total charge above by \(n\sum\alpha_i r_i+m\).

A small-class item pays \(z=(\sum\alpha_i r_i)/(\sum i\alpha_i)\le1\). If \(J\) is its largest supported cardinality, its item count is at least \(\sum i n_i-(J-1)\ge n\sum i\alpha_i-Jm\). Thus charge exceeds item weight by at most \((1+J)m\). For the tiny bands put
\[
B=\min_{(l,h]}\sum_i\alpha_i F_i(l,h)>0,\qquad
D=\frac{\sum_i\alpha_i r_i}{B}.
\]
In the basic estimate a tiny item of size \(s\) pays \(Ds\). The [tiny-weight coefficients](certificate/tiny-weights) multiply this by an exact row-specific factor \(f\ge1\), with missing rows using \(f=1\). This raises the item credits, preserving the deficit proved below. It allows diffuse small-item patterns to be priced by a simple volume bound in rows where their densities are close. The factor is part of the specified weighting function; it changes neither reservations nor online decisions. Fix any one band. Among its \(n\) containers at most one is incomplete, and each planned closed load guarantee is at most one. Its total load is therefore at least \(\sum_i n_i F_i-1\ge nB-(m-1)-1=nB-m\). The charge is at most \(n\sum_i\alpha_i r_i+m\). The verified inequality \(D\le2\) bounds this band's deficit by \(3m\), uniformly over the relative populations of all bands.

In a large class let \(S=n-P\), \(a=1-d\), \(N\) be item count and \(q\) the number of declared pairs. At every instant \(0\le dn-P\le2\). For the lower inequality a pair is created only under a strict integer quota shortfall. For the upper inequality creating a singleton starts at \(P=\lfloor dn\rfloor\) so the new shortfall is less than \(1+d\le2\). Creating a new pair changes the shortfall by \(d-1\), and promotion changes it by \(-1\). Other transitions preserve it. Consequently \(an\le S\le an+2\).

Also \(n\le N/(1+d)+2\). Only creation of a new container can increase \(n\), always on an arrival of its class with no outstanding declared pair. Immediately beforehand \(N=n+P\ge(1+d)n-2\). After increasing both \(N,n\) by one this gives the claimed inequality, which persists under all other transitions. The identity \(N=n+P-q\) now gives \(q\le (1+d)n-N\le2(1+d)\le4\). For a basic large class use the same cardinality weight as for small classes with types 1 and 2. Charge is at most \(n(a r_1+d r_2)+2\) and the \(N\) item weights total at least \(n(a r_1+d r_2)-4\). Its deficit is at most six.

## The large class containing the threshold

If \(t\) is in a large class \(k\), give each of its items weight \(u\) at size at most \(t\), otherwise \(v\). The verified inequalities are
\[
0\le u\le v\le1,\quad 0\le w\le1,\quad
(1+d)u+aw\ge1,\quad du+v\ge1,\quad
av+2du+d(1-w)\ge1.
\]
A bin holds at most one container of this class, since a pair and a singleton of large items would contain reservations totaling more than one. Define \(\Phi\) as the weight of its items plus the ordinary charges of the other containers sharing these bins. We prove \(\Phi\ge n-14\) directly, including \(a=0\).

In class \(k\) call a temporary singleton big when its item exceeds \(t\). Every final temporary singleton is big by separation. Let \(\tau\) be the last time (after an arrival, including time zero) with no big temporary singleton. Write \(n_0,P_0,S_0\) for the counts then and \(z=n-n_0\ge0\). If the suffix is nonempty its first arrival creates a big temporary singleton. From then until termination one always exists. A singleton already temporary at \(\tau\) is small and cannot be promoted during the suffix, since promotion selects the largest eligible singleton of its class and eligibility for promotion depends only on that class. It must end regular. The singletons already regular at \(\tau\) stay regular. Hence the final number \(m\) of temporary singletons satisfies
\[
m\le S-S_0\le az+2.
\]
Every pair created in the suffix is either matched or contains a big item. A newly declared pair must be matched, because the presence of a temporary singleton precludes opening a lone declared pair. Promotion by a negative matches immediately. Promotion by a large arrival takes the largest temporary singleton. Thus the count \(K\) of final pairs with either property satisfies \(K\ge P-P_0\ge dz-2\). Both bounds also hold for an empty suffix.

Put \(p=\min(v-u,1-w)\ge0\). A completed pair earns at least \(2u\), and one counted by \(K\) earns at least \(2u+p\), including a matched negative partner's charge when needed. Giving each declared pair a fictitious second item of weight \(u\) permits the same estimate and adds at most \(4u\). A regular singleton earns at least \(u+w\) including its partner and a temporary singleton earns \(v\). Hence
\[
\Phi\ge 2uP+(u+w)S+(v-u-w)m+pK-4u.
\]
Put \(A_0=2ud+(u+w)a\ge1\). The first two terms are at least \(nA_0-4u\). If \(v-u-w\ge0\) this proves the bound. Otherwise substitute the preceding bounds for \(m,K\) to obtain
\[
\Phi\ge (n-z)A_0+z\,[av+d(2u+p)]-8u+2(v-u-w)-2p.
\]
Both alternatives for the bracket are at least 1, by \(du+v\ge1\) and the last verified inequality. The trailing terms total at least \(-14\). This completes the threshold proof.

All other bins are covered by their container charges. Summing those charges and \(\Phi\) counts each ordinary container exactly once. Summing the basic-class deficits proves \(A\le W+C\), where \(W\) is total item weight. A valid table-wide constant is 14 plus six times the number of large classes, plus \(\sum_j (1+J_j)m_j\) over small classes and \(3m\) per tiny band. Including six even for the special large class only increases the allowance.

## What the actual pair reservation can certify

Consider a row \((x,y)\) with \(y\le1/3\). For a large class \((b,h]\) suppose
\[
1-2h\le x,\qquad b<g=1-y-h<h.
\]
The endpoint estimate charges every pair and every singleton of this class one. In the actual-size algorithm each pair has a distinct *anchor item*: the large arrival on which it was created, or the previous singleton when a negative arrival promoted it. Its physical reservation equals the size of this item plus \(h\). Every anchor of size at most \(g\) gives reservation at most \(1-y<1-t\), so the pair costs only \(w\).

Let \(N_H\) count all class items strictly above \(g\). At most \(\min(P,N_H)\) pairs can cost one. For any \(0\le\beta\le1-w\) the actual class charge satisfies
\[
 S+wP+(1-w)\min(P,N_H)
 \ \le\ n-\beta P+\beta N_H
 \ \le\ (1-d\beta)n+2\beta+\beta N_H.
\]
Since \(n\le N/(1+d)+2\), weights \(z_L=(1-d\beta)/(1+d)\) on all class items and an extra \(\beta\) on each item above \(g\) cover the actual charge up to four. This fits the existing per-class allowance of six. The two whole-bin proxies are \((b,z_L)\) and \((g,z_L+\beta)\). A huge bin with offset one has residual capacity below this class.

The [local case](results/anchor-case) applies this calculation to the v2 geometry on \((17/60,19/67)\), using \((b,h]=(257/720,43/120]\) and \(\beta=(1-w)/100\). With the same proportions and scenario duals, the exact maximum drops from approximately 1.5729264351 to 1.5684416667. Both checkers reconstruct both maxima. The local comparison runs the actual-size algorithm on the v2 tables. The global v3 certificate uses the simpler endpoint estimate for every large pair. When \(t>1/3\), every physical large pair exceeds \(2/3>1-t\) and incurs full positive charge. The anchor discount therefore does not apply to the original v2 two-medium witness.

## Exact offline pricing

For a bin with a huge item of size at least \(1-t\), charge one for that item. Its remaining capacity is at most \(t<y\). All other items are from the class of \(t\) or smaller and any threshold-class large item has weight \(u\). Use pricing capacity \(c=y\) and offset one. For all other bins use capacity one and offset zero. A possible huge item then has proxy size one half and weight \(w\). A basic regular item has proxy size its class lower endpoint and weight as above. For the exceptional large class the low proxy is \((b_k,u)\) and the high proxy is \((x,v)\). Retain the dominant weight if the proxy sizes coincide. In the offset-one case include only the low proxy. Every discrete proxy used for an actual item is strictly smaller than the item, including at its class's upper endpoint.

Write \(D_t=fD\) for the charged tiny density of this row. For proxies \((s_j,h_j)\), a bin's weight is at most
\[
\mathrm{offset}+cD_t+
\max_{m_j\in\mathbb Z_{\ge0},\,\sum_jm_js_j<c}
      \sum_jm_j(h_j-D_ts_j).
\]
The sum of discrete infima is strictly below capacity whenever any discrete item occurs, and zero otherwise. Filling the remaining space with fractional tiny volume upper bounds actual tiny weight. No input discretization enters this implication. Summing the scenario maximum over optimal bins gives \(W\le RO\).

Both verifiers discard nonpositive surpluses and items replaceable by a smaller or equal size with at least the same surplus. They process retained items in decreasing surplus per unit size. At a node, free space times the best eligible surplus density bounds every possible increase. The Fraction code branches over multiplicities strictly fitting the residual space. The GMP code instead appends one item and permits copies at the same or a later index. Every eligible multiset has a sorted representation. These are exhaustive exact upper computations with independent parsers, model construction and pricing. [Fraction verifier](verify/exact.py) · [C/GMP verifier](verify/check.c)

On difficult searches the Fraction verifier scales the remaining rational sizes and gains to separate integer units. Subtracting one size unit implements strict capacity. For a prefix of the highest-density remaining types, it computes an unbounded-knapsack table on their exact greatest-common-divisor grid. Give all later space the next lower density and price the prefix only for its excess above that density. This upper-bounds every completion. If the prefix contains every remaining type, the integer table is exact. The GMP implementation uses a different optional bound. It rounds sizes down to multiples of 1/12000 and positive surplus up to multiples of one billionth, then computes unbounded-knapsack upper bounds for all suffixes. Both rounding directions give an upper bound. A strictly feasible projected integer load is at most the ceiling of the scaled capacity minus one. For these verified tables the grid has 12,000 cells and positive proxy weights at most one, so the unsigned 64-bit auxiliary gain table is ample. The C search always checks actual strict rational feasibility before accepting an item. Reuse of a whole-bin optimum in adjacent rows requires identical pricing data. All shortcuts preserve the reported exact maxima.

## Fixed-table optimality, calibration and replay

For fixed proportions and scenario thresholds the weight of every proxy and tiny density are affine in the three dual variables. Minimizing a ceiling subject to every pricing inequality and the displayed covering inequalities is a linear program. The certified tables are feasible in every scenario. In one scenario the [lower certificate](results/fixed-table-lp) gives nonnegative multipliers on specific inequalities. The weighted right side is exactly \(R\) and the weighted left coefficients are componentwise at most those of the objective, with all variables nonnegative. Thus the fixed table's global pricing LP has optimum exactly \(R\). Both verifiers reconstruct the listed patterns and their strict feasibility. Python combines affine rows explicitly and C computes their coefficients by evaluating at the origin and unit vectors. The lower certificate uses a row with tiny-weight factor one. Thus removing all optional tiny-weight increases also leaves the global fixed-table optimum equal to this same rational: it can only reduce other row bounds, while this row still forces the stated ceiling. This optimality concerns the weight analysis for the given proportions.

Offline replay recompiles the C checker, compares exact scenario traces and additive constants from both implementations, tests corrupted inputs, checks online streams, and verifies SHA-256. Run `verify/replay.sh` with Python 3.9 or later, a C11 compiler, GMP, and `shasum`. The 2018, 2026 and v1 calibrations have the reserve targets \(17/60,1\). The published tables close their single tiny pool at load above \(T_i-1/43\). The v1 calibration has separate bands \((l,h]\) and uses the lower closed load \(T_i-h\) through \(1/100\), then \(l\lfloor T_i/h\rfloor\) for count-based closure. Its pricing enumerates the group containing the largest tiny item, uses the highest density of that or earlier groups, and requires residual space strictly greater than the group's lower endpoint. The [index](results/certificates) specifies all five runs. The v2 calibration has one tiny pool with ceiling \(1/100\), the same threshold deficit of 14 and its original reserve proportions. The online simulations check every changed bin's actual and reserved loads and the terminal weight inequality.

The class quotas and ordering of large-item transitions originate in Advanced Harmonic. The actual-size reservation permits additional matches on large arrivals. For example, the last transition in the actual-size stream in [the simulation output](results/streams.txt) creates a declared pair sharing an existing negative bin when twice the class endpoint would exceed capacity. The exhibited continuation completes the declared pair and uses fewer bins than the endpoint rule. The ratio proof uses the conservative upper charge on large pairs. The exact bound thus also applies to the twice-endpoint variant with these same tables. The threshold bookkeeping above is included to establish the result directly for the specified algorithm. The original tables and Martin's recalibration provide the historical comparisons. [Balogh et al., Sections 2–5](https://arxiv.org/abs/1707.01728) · [Martin, Theorem 3.2 and Open Problem 5](https://arxiv.org/abs/2610.32367)

The replay requires both checkers to reject an excessive anchor discount, a ceiling lowered by one billionth, a corrupted huge weight, an unbalanced share row, a violated matched-pair covering inequality, an overfull regular reservation, a missing mandatory cut, a collapsed tiny-band partition, and a lower certificate with all multipliers halved. The simulator checks the binding bin at rational sizes, all endpoints and their immediate neighborhoods, uniform and tiny streams, the v1 and v2 binding patterns, and the first three fixed inputs in Table 6 of Heydrich and van Stee with finite sand. Their unit-load pattern gives the offline optimum exactly in each of these three tests. A further stream uses their binary opener construction with a complement count chosen from this algorithm's observed decisions. [Heydrich and van Stee, Section 8](https://arxiv.org/abs/1511.00876)
