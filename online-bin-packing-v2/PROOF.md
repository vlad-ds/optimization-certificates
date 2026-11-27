# A deterministic online bin-packing bound

<!-- start exact result -->
**Theorem.** This algorithm has asymptotic competitive ratio at most **1.572926523027**. The exact rational ceiling and a uniform additive constant are

$$R=\frac{5881429956658507534289626479795798571}{3739163826508942013400707850900000000},\qquad C=44352.$$

Both exact verifiers check 1,717 final scenarios. The absolute improvement over v1 is approximately 0.0032115759. The tiny cutoff is 1/100. The positive-share tiny reservations are 1/5, 17/60, 2/7, 1/3, 1. The controlling proxy pattern and a corresponding feasible unit-load bin are recorded separately. [Binding pattern](results/binding.txt) · [Feasible bin](results/feasible-bin.txt)

| Calibration | Scenarios | Verified ceiling rounded upward |
|---|---:|---:|
| Balogh et al. | 402 | 1.5782895556 |
| Martin | 402 | 1.5782147437 |
| v1 | 947 | 1.5761380989 |
<!-- end exact result -->

For each finite sequence of real sizes in \((0,1]\), the algorithm places each item before seeing the next, uses unit bins and never relocates an item. Write \(A\) for its bin count and \(O\) for the minimum possible offline count. We prove \(A\le RO+C\). Consequently the limsup of the worst ratio over inputs with \(O\to\infty\) is at most \(R\).

## Algorithm

[Boundaries](certificate/bounds) give \(1=b_0>b_1=1/2>\cdots>b_M=1/100\), including \(1/3\). Class \(j\) is \((b_j,b_{j-1}]\). Items above one half are huge. Among classes below the huge class, those with lower endpoint at least one third are large and the remaining indexed classes are small. Items in \((0,b_M]\) are tiny. The [proportions](certificate/proportions) prescribe fractions of containers. A missing row entry has share zero. Each container stays in one bin for its lifetime. A reservation above one half is positive and every other reservation is negative. A bin may contain one of either sign or one of each. Two opposite-sign reservations fit when their sum is at most one.

A huge item reserves its exact size. A large-class singleton also reserves its exact size. A pair in large class \(j\) reserves \(2b_{j-1}\) from the moment it is declared a pair. A small container of type \(i\) reserves \(i b_{j-1}\) and accepts exactly \(i\) items unless input ends earlier. A tiny type \(i\) reserves the volume \(T_i\) in the [reserve table](certificate/reserves). A huge item of size up to \(1-T_i\) fits a lone negative tiny reservation \(T_i\). The band file enumerates internal cuts and is empty for this one-pool construction. Close the container as soon as its load exceeds \(T_i-b_M\).

Keep at most one open container for each small class and at most one for the tiny pool. On arrival fill the open container of the appropriate pool, if present. To create one, let \(n_i\) be the number of type-\(i\) containers created in that pool and \(n=\sum_i n_i\). Choose the least type of positive share with \(n_i\le\alpha_i n\). The shares sum to one, so such a type exists. Match the new container immediately as described below, then insert the item. Closing a container to further items leaves its reservation available to a partner whenever its bin is lone.

A large singleton is *temporary* while alone and *regular* once matched. A pair is *declared* while awaiting its second item and *regular* when full. In its class let \(P\) count all pairs, \(n\) count all containers and \(d=\alpha_2>0\). Compute quotas before each transition. A lone bin contains exactly one container. In the rules below, “first” means earliest bin creation, “largest” refers to reservation and ties go to the earliest bin. Use the following order.

1. A huge item joins the largest fitting lone negative or opens a bin. Matching a temporary singleton makes it regular.
2. A new negative from a small or tiny pool joins the first fitting lone positive. If none exists, find the largest temporary large singleton for which its class has \(P<\lfloor dn\rfloor\) and the full pair reservation fits this negative. Promote that singleton to a declared pair and combine the two. If there is no candidate, open a bin.
3. A new positive from such a pool joins the first fitting lone negative other than a temporary singleton. Failing that, it joins the largest fitting temporary singleton, making it regular. Otherwise open a bin.
4. A large arrival first completes the most recently declared pair of its own class, if any. Otherwise, if \(P=\lfloor dn\rfloor\), form a singleton. Join the largest fitting lone positive and become regular, or open a bin and become temporary. If \(P<\lfloor dn\rfloor\), first try to create a declared pair sharing the first fitting lone negative. If none fits, join the largest temporary singleton of the same class to make a regular pair in its bin. If neither is possible, open a bin for a declared pair.

A promotion replaces one singleton by one pair. Tests involving a pair use the full reservation. All decisions above use only the current state and the arriving item. Small counts bound actual load by the reservation. An open tiny container has load at most \(T_i-b_M\) and the next item has size at most \(b_M\). Both large items are at most the class upper endpoint. These observations prove physical feasibility, including partially filled containers.

## A separating threshold

At termination, every lone positive and lone negative have total reservation strictly greater than one. Indeed, consider the later instant at which one acquired its current sign. The earlier container already existed alone with its present reservation, since a matched container never becomes lone. The ordinary, huge and singleton placement rules all inspect compatible opposite signs before opening a bin. A new lone large pair, including one formed by promotion, is possible only after looking for a negative bin fitting its full reservation. Two large containers of opposite sign cannot fit, as their volumes exceed two thirds and one third. This covers every way the later container can remain alone.

Choose \(t\) strictly between the maximum of zero and all lone-positive gaps \(1-V\), and the minimum of one half and all lone-negative reservations. The preceding separation and positive item sizes make this interval nonempty, also when one sign is absent. Avoid the finitely many endpoints in [the scenario table](certificate/duals). Write \((x,y)\) for its unique row containing \(t\). Both verifiers check coverage of \([0,1/2]\) and subdivision at every class boundary and every fixed reservation or its complement in this range. Therefore every fixed-reservation test below is constant throughout the row.

Read \(u,v,w\) from this row. A positive container has charge 1 for \(V\ge1-t\) and \(w\) otherwise. A negative has charge \(1-w\) for \(V\le t\) and 1 otherwise. A lone container has charge 1. A paired bin has total charge at least one. A huge item receives the charge of its container. For a large class lying entirely on one side of \(t\), its singleton charge can be computed using the class upper endpoint.

## Quotas and basic classes

For each ordinary pool with \(m\) supported types, writing \(n_i=\alpha_i n+e_i\) gives \(e_i\le1\) by induction on creation. The deviations sum to zero. Hence the sum of positive deviations and the sum of absolute negative deviations coincide and are at most \(m-1\). For fixed type charges \(r_i\in[0,1]\) this bounds total charge above by \(n\sum\alpha_i r_i+m\).

A small-class item pays \(z=(\sum\alpha_i r_i)/(\sum i\alpha_i)\le1\). If \(J\) is its largest supported cardinality, its item count is at least \(\sum i n_i-(J-1)\ge n\sum i\alpha_i-Jm\). Thus charge exceeds item weight by at most \((1+J)m\). For the tiny pool put \(B=\sum\alpha_i(T_i-b_M)>0\) and \(D=(\sum\alpha_i r_i)/B\). A tiny item of size \(s\) pays \(Ds\). At most one container is incomplete, and every planned closed load lies in \((0,1]\). Total load is at least \(nB-(m-1)-1\). The verifiers check \(D\le2\), giving deficit at most \(3m\).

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

Call a temporary singleton big when its item exceeds \(t\). Every final temporary singleton is big by separation. Let \(\tau\) be the last time (after an arrival, including time zero) with no big temporary singleton. Write \(n_0,P_0,S_0\) for the counts then and \(z=n-n_0\ge0\). If the suffix is nonempty its first arrival creates a big temporary singleton. From then until termination one always exists. A singleton already temporary at \(\tau\) is small and cannot be promoted during the suffix, since promotion selects the largest eligible singleton of its class and eligibility for promotion depends only on that class. It must end regular. The singletons already regular at \(\tau\) stay regular. Hence the final number \(m\) of temporary singletons satisfies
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

All other bins are covered by their container charges. Summing those charges and \(\Phi\) counts each ordinary container exactly once. Summing the basic-class deficits proves \(A\le W+C\), where \(W\) is total item weight. A valid table-wide constant is 14 plus six times the number of large classes, plus \(\sum_j (1+J_j)m_j\) over small classes and \(3m\) for the tiny pool. Including six even for the special large class only increases the allowance.

## Exact offline pricing

For a bin with a huge item of size at least \(1-t\), charge one for that item. Its remaining capacity is at most \(t<y\). All other items are from the class of \(t\) or smaller and any threshold-class large item has weight \(u\). Use pricing capacity \(c=y\) and offset one. For all other bins use capacity one and offset zero. A possible huge item then has proxy size one half and weight \(w\). A basic regular item has proxy size its class lower endpoint and weight as above. For the exceptional large class the low proxy is \((b_k,u)\) and the high proxy is \((x,v)\). Retain the dominant weight if the proxy sizes coincide. In the offset-one case include only the low proxy. Every discrete proxy used for an actual item is strictly smaller than the item, including at its class's upper endpoint.

For proxies \((s_j,h_j)\), a bin's weight is at most
\[
\mathrm{offset}+cD+
\max_{m_j\in\mathbb Z_{\ge0},\,\sum_jm_js_j<c}
      \sum_jm_j(h_j-Ds_j).
\]
The sum of discrete infima is strictly below capacity whenever any discrete item occurs, and zero otherwise. Filling the remaining space with fractional tiny volume upper bounds actual tiny weight. No input discretization enters this implication. Summing the scenario maximum over optimal bins gives \(W\le RO\).

Both verifiers discard nonpositive surpluses and items replaceable by a smaller or equal size with at least the same surplus. They process retained items in decreasing surplus per unit size. At a node, free space times the best eligible surplus density bounds every possible increase. The Fraction code branches over multiplicities strictly fitting the residual space. The GMP code instead appends one item and permits copies at the same or a later index. Every eligible multiset has a sorted representation. These are exhaustive exact upper computations with independent parsers, model construction and pricing. [Fraction verifier](verify/exact.py) · [C/GMP verifier](verify/check.c)

On difficult searches the Fraction verifier scales the remaining rational sizes and gains to separate integer units. Subtracting one size unit implements strict capacity. For a prefix of the highest-density remaining types, it computes an unbounded-knapsack table on their exact greatest-common-divisor grid. Give all later space the next lower density and price the prefix only for its excess above that density. This upper-bounds every completion. If the prefix contains every remaining type, the integer table is exact. The GMP implementation uses a different optional bound. It rounds sizes down to multiples of 1/12000 and positive surplus up to multiples of one billionth, then computes unbounded-knapsack upper bounds for all suffixes. Both rounding directions enlarge the attainable integer objective. The C search always checks actual strict rational feasibility before accepting an item. Reuse of a whole-bin optimum in adjacent rows requires identical pricing data. All shortcuts preserve the reported exact maxima.

## Fixed-table optimality, calibration and replay

For fixed proportions and scenario thresholds the weight of every proxy and tiny density are affine in the three dual variables. Minimizing a ceiling subject to every pricing inequality and the displayed covering inequalities is a linear program. The certified tables are feasible in every scenario. In one scenario the [lower certificate](results/fixed-table-lp) gives nonnegative multipliers on specific inequalities. The weighted right side is exactly \(R\) and the weighted left coefficients are componentwise at most those of the objective, with all variables nonnegative. Thus the fixed table's global pricing LP has optimum exactly \(R\). Both verifiers reconstruct the listed patterns and their strict feasibility. Python combines affine rows explicitly and C computes their coefficients by evaluating at the origin and unit vectors. This lower certificate pertains only to the weight analysis for these tables.

Offline replay recompiles the C checker, compares exact scenario traces and additive constants from both implementations, tests corrupted inputs, checks online streams, and verifies SHA-256. Run `verify/replay.sh` with Python 3.9 or later, a C11 compiler, GMP, and `shasum`. The three calibrations have the reserve targets \(17/60,1\). The published tables close their single tiny pool at load above \(T_i-1/43\). The v1 calibration has separate bands \((l,h]\) and uses the lower closed load \(T_i-h\) through \(1/100\), then \(l\lfloor T_i/h\rfloor\) for count-based closure. Its pricing enumerates the group containing the largest tiny item, uses the highest density of that or earlier groups, and requires residual space strictly greater than the group's lower endpoint. The [index](results/certificates) specifies all four runs. The online simulations check every changed bin's actual and reserved loads and the terminal weight inequality.

The large-item placement rules originate in Advanced Harmonic. The threshold bookkeeping above is included to establish the result directly for the specified algorithm. The original tables and Martin's recalibration provide the historical comparisons. [Balogh et al., Sections 2–5](https://arxiv.org/abs/1707.01728) · [Martin, Theorem 3.2 and Open Problem 5](https://arxiv.org/abs/2610.32367)

The replay requires both checkers to reject a ceiling lowered by one billionth, a corrupted huge weight, an unbalanced share row, a violated matched-pair covering inequality, an overfull regular reservation, a missing mandatory cut, and a lower certificate with all multipliers halved. The simulator checks the binding bin at rational sizes, all endpoints and their immediate neighborhoods, uniform and tiny streams, the original v1 pattern, and the first three fixed inputs in Table 6 of Heydrich and van Stee with finite sand. Their unit-load pattern gives the offline optimum exactly in each of these three tests. A further stream uses their binary opener construction with a complement count chosen from this algorithm's observed decisions. [Heydrich and van Stee, Section 8](https://arxiv.org/abs/1511.00876)
