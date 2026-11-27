# A finite-input bound for deterministic online bin packing

For every finite sequence of items in \( (0,1] \), the deterministic online algorithm below uses at most \(R\,\mathrm{OPT}(I)+7015\) unit bins, where

\[
R=\frac{201431855117992903200674131547545287965417}{128261399737095411415305145034022600000000} < 1.570479158429.
\]

The asymptotic competitive ratio is therefore at most this exact rational. The bound clears 1.5705 by 0.0000208416. The decrease from v3 is \(0.0013601468\). There are 341 large classes, 561 small classes and 26 tiny bands. Both exact checkers enumerate 2,322 threshold intervals. The actual-size anchor rule is active on 482 intervals.

| Calibration | Threshold intervals | Upper bound rounded upward |
|---|---:|---:|
| 2018 | 402 | 1.578289555546 |
| 2026 | 402 | 1.578214743694 |
| v1 | 947 | 1.576138098894 |
| v2 | 1,717 | 1.572926523027 |
| v3 | 2,481 | 1.571839305182 |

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

Read \(u,v,w\) from this row. A positive container has charge 1 for \(V\ge1-t\) and \(w\) otherwise. A negative has charge \(1-w\) for \(V\le t\) and 1 otherwise. A lone container has charge 1. In a paired bin, if one charge equals one the other is nonnegative. Otherwise the charges are \(w\) and \(1-w\), also summing to one. A huge item receives the charge of its container. For a large class lying entirely on one side of \(t\), its singleton charge can be computed using the class upper endpoint. A large pair is always positive and its charge is nondecreasing in its reservation. Therefore the computed charge at \(2b_{j-1}\) upper-bounds the actual charge at the possibly smaller physical reservation. The only fixed charge breakpoints needed here are those of the computed upper charge.

## Quotas and basic classes

For each ordinary pool with \(m\) supported types, writing \(n_i=\alpha_i n+e_i\) gives \(e_i\le1\) by induction on creation. The deviations sum to zero. Hence the sum of positive deviations and the sum of absolute negative deviations coincide and are at most \(m-1\). For fixed type charges \(r_i\in[0,1]\) this bounds total charge above by \(n\sum\alpha_i r_i+m\).

A small-class item pays \(z=(\sum\alpha_i r_i)/(\sum i\alpha_i)\le1\). Let \(T_j\) be the set of supported cardinalities, \(J=\max T_j\), \(m=|T_j|\) and \(\mu=\sum_{i\in T_j}i\alpha_i\). Write \(Q=\sum_i n_i r_i\) for cumulative charge. There is at most one unfinished container, so the item count satisfies \(N\ge\sum_i i n_i-(J-1)\). Set \(c_i=r_i-iz\) and choose \(k\) minimizing \(c_i\). Since \(\sum_i\alpha_i c_i=0\) and \(\sum_i e_i=0\),
\[
 Q-zN\le z(J-1)+\sum_i e_i(c_i-c_k)
 \le z(J-1)+\sum_{i\ne k}(1+z(J-i)).
\]
The second inequality uses \(e_i\le1\), \(r_i-r_k\le1\), and \(k\le J\). Since \(z\le1/\mu\), the class deficit is at most
\[
 L_j=m-1+\frac{J-1+\sum_{i\in T_j}(J-i)}{\mu}.
\]

For the tiny bands put
\[
B=\min_{(l,h]}\sum_i\alpha_i F_i(l,h)>0,\qquad
D=\frac{\sum_i\alpha_i r_i}{B}.
\]
In the basic estimate a tiny item of size \(s\) pays \(Ds\). The [tiny-weight coefficients](certificate/tiny-weights) multiply this by an exact row-specific factor \(f\ge1\), with missing rows using \(f=1\). This raises the item credits, preserving the deficit proved below. It allows diffuse small-item patterns to be priced by a simple volume bound in rows where their densities are close. The algorithm uses the same reservations for every weighting row. Fix any one band. Among its \(n\) containers at most one is incomplete, and each planned closed load guarantee is at most one. Its total load is therefore at least \(\sum_i n_i F_i-1\ge nB-(m-1)-1=nB-m\). The charge is at most \(n\sum_i\alpha_i r_i+m\). The verified inequality \(D\le2\) bounds this band's deficit by \(3m\), uniformly over the relative populations of all bands.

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

All other bins are covered by their container charges. Summing those charges and \(\Phi\) counts each ordinary container exactly once. Summing the basic-class deficits proves \(A\le W+C\), where \(W\) is total item weight. A valid table-wide constant is 14 plus six times the number of large classes, plus \(\lceil\sum_j L_j\rceil\) over small classes and \(3m\) per tiny band. The four contributions for this table are 14, 2,046, 4,253 and 702, totaling 7,015. The large-class contribution includes six for the threshold class as well.

## What the actual pair reservation can certify

Consider a row \((x,y)\) with \(y\le1/3\). For a large class \((b,h]\) suppose
\[
1-2h\le x,\qquad b<g=1-y-h<h.
\]
The endpoint estimate charges every pair and every singleton of this class one. In the actual-size algorithm each pair has a distinct *anchor item*, namely the large arrival on which it was created, or the previous singleton when a negative arrival promoted it. Its physical reservation equals the size of this item plus \(h\). Every anchor of size at most \(g\) gives reservation at most \(1-y<1-t\), so the pair costs only \(w\).

Let \(N_H\) count all class items strictly above \(g\). At most \(\min(P,N_H)\) pairs can cost one. For any \(0\le\beta\le1-w\) the actual class charge satisfies
\[
 S+wP+(1-w)\min(P,N_H)
 \ \le\ n-\beta P+\beta N_H
 \ \le\ (1-d\beta)n+2\beta+\beta N_H.
\]
Since \(n\le N/(1+d)+2\), weights \(z_L=(1-d\beta)/(1+d)\) on all class items and an extra \(\beta\) on each item above \(g\) cover the actual charge up to four. This fits the existing per-class allowance of six. The two whole-bin proxies are \((b,z_L)\) and \((g,z_L+\beta)\). A huge bin with offset one has residual capacity below this class.

For every threshold row in the certificate, apply this rule to each eligible large class with \(\beta=(1-w)(g-b)\). The interval tests imply \(0<g-b<1\), so the required range holds for every feasible dual. There can be at most one such class on a row because its interior contains \((1-y)/2\). With no eligible class, use the endpoint weights. The discounts hold simultaneously for all its pairs, regardless of the order of anchors. Above one third all large pairs have charge one. In this range the algorithm uses the threshold-class quota analysis above and the optimized proportions and boundaries in the certificate. The extra anchor proxy is never available in the offset-one family because its size exceeds one third and \(y\le1/3\).

For a concrete bin, take two items of size \(84841/171360\) and divide the remaining volume equally among enough tiny items to fill the bin. On the row \((1/120,1/119)\) both large items lie strictly between \(89/180\) and \(g=14159/28560\). The endpoint estimate gives each item weight \(1/(1+d)\). Applying the anchor formula decreases this bin's combined weight by exactly \(949962578353/856800000000000\), about 0.0011087. The tiny items have the same weight in both calculations.

## Exact offline pricing

For a bin with a huge item of size at least \(1-t\), charge one for that item. Its remaining capacity is at most \(t<y\). All other items are from the class of \(t\) or smaller and any threshold-class large item has weight \(u\). Use pricing capacity \(c=y\) and offset one. For all other bins use capacity one and offset zero. A possible huge item then has proxy size one half and weight \(w\). A basic regular item has proxy size its class lower endpoint and weight as above. For the exceptional large class the low proxy is \((b_k,u)\) and the high proxy is \((x,v)\). Retain the dominant weight if the proxy sizes coincide. In the offset-one case include only the low proxy. Every discrete proxy used for an actual item is strictly smaller than the item, including at its class's upper endpoint.

Write \(D_t=fD\) for the charged tiny density of this row. For proxies \((s_j,h_j)\), a bin's weight is at most
\[
\mathrm{offset}+cD_t+
\max_{m_j\in\mathbb Z_{\ge0},\,\sum_jm_js_j<c}
      \sum_jm_j(h_j-D_ts_j).
\]
The sum of discrete infima is strictly below capacity whenever any discrete item occurs, and zero otherwise. Filling the remaining space with fractional tiny volume upper bounds actual tiny weight. No input discretization enters this implication. Summing the scenario maximum over optimal bins gives \(W\le RO\).

The two exact searches discard nonpositive surpluses. A larger item with at most the same surplus as a smaller available item can be replaced by the latter in this upper computation. Each search processes surviving types in decreasing surplus density. At a node, the residual capacity times the best available density bounds any further gain. Multiplicities satisfy the strict rational capacity inequality. Every feasible multiset has a representation in the chosen type order. An incumbent from another family is used only in taking the maximum over the same row.

The Fraction implementation scales rational sizes and surpluses separately to integers. For difficult nodes it collects a prefix of types on their greatest-common-divisor size grid, prices the prefix's excess above the next density by unbounded knapsack, and gives all remaining volume the next density. This overestimates every completion. The C implementation uses GMP rationals at each branch. Its optional suffix bound instead rounds each size down on a 6,000-unit grid and each positive gain up on a ten-billion-unit grid. For strictly feasible remaining space \(c\) the projected integer load is at most \(\lceil 6000c\rceil-1\). The integer unbounded-knapsack recurrence allows the prior suffix or one more copy of the current type. Both rounding operations enlarge the optimum. The C checker checks the arithmetic range before using its fixed-width auxiliary array. Exact feasible incumbents and all ceiling comparisons use GMP. The C source independently implements the input parser, reservation charges, additive calculation, LP witness evaluation and knapsack search. Both verifiers reconstruct the bin weights from the parameter files. [Fraction checker](verify/exact.py) · [C/GMP checker](verify/v4.c)

## Fixed-table lower certificate

For fixed proportions and an interval, all required charges are affine functions of \(u,v,w\). The optional tiny-density factor is fixed within its interval. The width-scaled anchor discount is also affine in \(w\). Minimize \(R\) over the dual ranges, the threshold-class inequalities and one bound for every strictly feasible discrete multiset with fractional tiny fill, for each family. Upper feasibility follows from the two exhaustive searches. The lower certificate lists a row and positive rational multipliers. Each `pattern` record gives a family, class identifiers and multiplicities. Both checkers reconstruct the pattern sizes, require strict feasibility and form the corresponding affine inequality. For inequalities written \(a_i\cdot (R,u,v,w)\ge b_i\), they check \(\sum_i \lambda_i b_i=R_*\) and \(\sum_i\lambda_i a_i\le(1,0,0,0)\) componentwise. Nonnegativity of the variables implies \(R\ge R_*\). Equality with the verified global upper bound closes the fixed-table pricing LP gap. The lower row has tiny factor one, so the same lower certificate holds with all optional tiny-density increases removed. This calculation certifies optimality of the specified fixed-table weighting LP. It gives no lower bound on the algorithm's competitive ratio. [LP certificate](results/fixed-table-lp) · [Fraction LP checker](verify/lp.py) · [Active bin](results/binding.txt)

On the binding row \((501/2000,251/1000)\), a whole-bin pattern uses seven class-612 items of infimum \(1/8\) and sixteen class-869 items of infimum \(1/134\). Its remaining tiny volume is \(3/536\). Substitution into the weighting formula gives the inequality \(R_{\rm LP}\ge R\) with coefficients zero on all three prices \(u,v,w\). The actual-size anchor on this row applies to large class 96. Both discrete classes in the witness are small. Consequently this same pattern also limits every choice of admissible large-item anchor discounts for these fixed proportions. [Exact pattern and weights](results/binding.txt) · [Rational unit-load realization](results/feasible-bin.txt)

## Reproduction and finite inputs

Run `./replay.sh` from this directory with Python 3.9 or later, a C11 compiler, GMP and `shasum`. Replay builds one standalone C checker from source. Both implementations price every historical and current table. The Fraction checker independently reconstructs every historical and current scenario. Replay compares complete canonical rational traces and the declared additive constants and checks the index maximum against every trace. Historical input tables, provenance and licenses are included. Balogh et al. and Martin use the two tiny targets 17/60 and 1, closing at load above the target minus 1/43. The v1 calibration uses its original bandwise mixture of volume and count closure and prices according to the largest tiny-item band present. The v2 calibration has its original single tiny pool and targets. The v3 calibration uses its original endpoint weights and hybrid tiny bands. [Benchmark index](results/certificates) · [Balogh et al.](https://arxiv.org/abs/1707.01728) · [Martin](https://arxiv.org/abs/2610.32367)

The negative controls mutate complete copies of the certificate. Both v4 verifiers must reject each of the thirteen mutations for the expected reason. They cover a corrupted share sum, excess reservation, omitted cut, violated matched-pair inequality, altered huge weight, understated ceiling, halved LP multipliers, invalid tiny closure, repeated band boundary, invalid global anchor rule, excessive numerical anchor discount, inconsistent additive constant and understated tiny weight. The code also recreates a rational unit-load bin whose weight is within one billionth of the fixed-table optimum. [Controls](verify/controls.py) · [Unit-load bin](results/feasible-bin.txt)

To pack another sequence, pipe whitespace-separated rational sizes to `python3 verify/simulate.py --stdin` from this directory. The simulator places every item in stream order. It checks each changed bin's actual and reserved loads, inventory, quota bounds, special-class coverage, and global weight coverage at the end and at selected prefixes. After every individual v4 arrival it also compares the observed count against \(R\lceil\sum s\rceil+C\) since total volume lower-bounds the optimum. Known-optimum tests repeat feasible unit-load patterns, or match a packing construction to a huge-item count. Additional tests cover endpoint neighborhoods, finite sand, the three previous binding families, a separated-value adaptive stream, a two-item input on which the additive term is needed, an explicit two-phase complement stream with more occupied bins than the global additive constant, and a large-pair declaration that benefits from an actual-size reservation. [Stream results](results/streams.txt) · [Simulator](verify/simulate.py) · [Heydrich and van Stee](https://arxiv.org/abs/1511.00876)
