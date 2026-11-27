# A smaller upper bound for classic online bin packing

**Theorem.** The deterministic, irrevocable, single-packing algorithm specified below satisfies
\[
 A(I)\le R\,\mathrm{OPT}(I)+C
\]
for every finite input of real item sizes in \((0,1]\). The rational \(R\) is given in the new-construction row of [the certificates](results/certificates). The constant \(C\) depends only on the published tables. Taking the asymptotic competitive ratio removes \(C\).

<!-- numerical result -->
The exact ceiling is

$$R=\frac{551086858357980183220575410641104137553606156343}{349643764556444183262297745281231679650741733938} < 1.5761380989.$$

One uniform additive constant is **12054 bins**. The new table adds 452 regular class boundaries and uses 76 independently balanced tiny pools. One maximizing threshold interval is \((89/360,119/480)\). The maximizing proxy pattern, its residual volume and its item weights are given in [the binding witness](results/binding.txt).

| Algorithm and certificate | Scenarios checked by each verifier | Upper bound, rounded upwards |
|---|---:|---:|
| Balogh et al., published duals | 402 | 1.5782895556 |
| Martin, Theorem 3.2 | 402 | 1.5782147437 |
| Refined classes and tiny bands | 947 | **1.5761380989** |

<!-- end numerical result -->

## Certificate data and provenance

The certificate index supplies the boundary, proportion, dual and band files for each run. All numbers in these files are integers or ratios of integers. A boundary row gives \(j,t_j\), beginning with \(t_0=1\). Class \(j\) is \((t_j,t_{j-1}]\). The last boundary is \(t_M=1/43\). The tiny class has index \(M+1\). A proportion row gives class, type and fraction of **containers**. Omitted types have share zero. Each dual row contains \(x,y,u,v,w\). The band file lists internal positive boundaries in ascending order. Its implicit last endpoint is \(1/43\).

The 2018 calibration uses the original proportions and published duals, including the common dual on the block below \(1/3\). Its computed maximum is exactly \(10060574276093395247/6374352691333693440\). The 2026 calibration uses the proportions in the release's alpha-record state and the tag-e duals. It reproduces the full fraction of Theorem 3.2. The decimal \(1.5782147437\) is slightly above that fraction. Both calibrations use the original one-pool tiny rule. Each has 402 scenarios. The sources are [Balogh et al., full version, Sections 2–5 and Appendices A–C](https://arxiv.org/abs/1707.01728), [Martin, Theorem 3.2](https://arxiv.org/abs/2610.32367), and [the pinned release](https://github.com/ksnmartin/online-bin-packing-bounds/tree/9f3bdaf840a33f5c373c44426aa11e3868b93a20).

## The online algorithm

A bin holds at most one positive and one negative container. A container is positive when its reserved volume exceeds \(1/2\). Its contents always remain in the bin where it was created. A huge item \(s>1/2\) reserves exactly \(s\). An unpaired large singleton \(1/3<s\le1/2\) also reserves its exact size. A planned type-2 container for large class \(j\) reserves \(2t_{j-1}\), including when its second item has yet to arrive. All regular small classes reserve \(i t_{j-1}\) for type \(i\) and close after \(i\) items. A tiny container reserves either \(T_1=17/60\) or \(T_2=1\).

Small items use one pool per class. Tiny items use **one independent pool for each band** \((l,h]\). Every tiny pool uses the tiny proportion row and the same two reservations. For \(h\le1/100\), close a tiny container the first time its contents exceed \(T_i-h\). For \(h>1/100\), close it after \(\lfloor T_i/h\rfloor\) items. In each small or tiny pool, fill the open container first. If there is none, choose the least supported type \(i\) with \(n_i\le\alpha_i n\), where \(n\) counts all containers created in that pool so far. Some type qualifies since the shares sum to one. Open its container immediately. The 2018 and 2026 calibrations instead close their single tiny pool's containers when load first exceeds \(T_i-1/43\).

The following matching and large-class rules are those of AH. A compatible partner has opposite sign and fits by reserved volume. A lone container is the only container of its bin. Best fit chooses the largest compatible reservation. Break remaining ties by creation order. Where AH permits an arbitrary class and requires the largest eligible temporary singleton within that class, choosing the largest eligible temporary singleton globally also meets the rule.

1. Place a huge item with the best fitting lone negative, or open a bin. Matching a temporary large singleton as a negative makes it a regular singleton.
2. For a new ordinary negative container, first use any compatible lone positive. Otherwise seek a lone temporary large singleton of a class \(j\) such that its **pair reservation** fits with this negative and \(n_{2j}<\lfloor\alpha_{2j}n_j\rfloor\). Promote that singleton to a declared pair and match. Open a bin if neither step succeeds.
3. For a new ordinary positive container, first try a fitting lone negative other than a temporary singleton, then a compatible temporary singleton by the preceding selection rule. Open a bin if neither fits.
4. A large item of class \(j\) first completes any declared pair of that class. Otherwise, if \(n_{2j}=\lfloor\alpha_{2j}n_j\rfloor\), create a singleton. Match it by best fit with a lone positive, making it regular, or open a bin and leave it temporary. When \(n_{2j}<\lfloor\alpha_{2j}n_j\rfloor\), first try to create a declared pair with a fitting lone negative. Failing that, join the largest temporary singleton of this class to make a regular pair. If both steps fail, open a bin for a declared pair.

The quota counts declared and regular pairs alike. A promotion tests the full pair reservation before sharing a bin. The tiny volume-closing rule can accept the next item because its size is at most \(h\). The cardinality rule uses at most \(h\lfloor T_i/h\rfloor\le T_i\). These facts give physical feasibility on every arrival. The declared-pair choice among ties in the reference implementation uses the most recently declared pair, also an allowed AH tie break. For exact replication use [the simulator](verify/simulate.py).

## From an online packing to a scenario

Consider the final lone positives and lone negatives. For every such pair their volumes sum to more than one. For ordinary or huge containers, creation attempts to match a fitting opposite container. For a large container that becomes positive while remaining alone, the algorithm has already tested whether the full pair reservation fits an existing negative. A large singleton that remains alone was temporary throughout its lifetime. These are precisely the creation and promotion cases of AH Lemma 3. The extra tiny pools emit the same fixed-volume ordinary containers, so each case applies irrespective of the pool that issued them.

Put \(g=\max(\{1-V: V\text{ is a lone positive volume}\}\cup\{0\})\) and \(h=\min(\{V:V\text{ is a lone negative volume}\}\cup\{1/2\})\). Then \(g<h\), also when one or both sets are empty. Choose \(t\) strictly between them avoiding every tabulated scenario endpoint. All lone negatives exceed \(t\), and all lone positives exceed \(1-t\). The open choice resolves the case in which a lone positive volume is exactly a fixed reserve. AH's threshold-class argument uses precisely the resulting matching properties. In particular no small-enough temporary singleton of the threshold class survives at termination.

Each data interval \((x,y)\) contains no active fixed reservation or complement in \((0,1/2]\) and no regular class boundary. The checkers require complete coverage from zero to \(1/2\) and permit extra subdivisions. Pick the unique interval containing \(t\). The duals are analysis parameters chosen after the stream.

Assign positive containers charge one for volume at least \(1-t\) and \(w\) otherwise. Assign negative containers charge \(1-w\) for volume at most \(t\), and one otherwise. A matched pair of ordinary charges covers one bin. A lone container has charge one. For large singletons outside the threshold class, all possible sizes in their class are on the same side of \(t\), so their charges may be computed using the class upper endpoint. Huge items retain their exact size test.

## Amortizing the charges

For a regular basic class, let \(r_i\) denote the preceding type charge. The per-item weight is
\[
 \omega_j=\frac{\sum_i\alpha_{ij}r_i}{\sum_i i\alpha_{ij}}.
\]
The small-pool quota rule gives \(n_i-\alpha_i n\le1\) for each supported type, and the deviations sum to zero. There is at most one incomplete container in the pool. These facts give a charge deficit at most \((1+\max i)\,|\operatorname{supp}\alpha_j|\). For a basic large class, AH Lemmas 5–9 give \(0\le\alpha_{2j}n_j-n_{2j}\le2\) and at most four declared pairs, hence the ordinary bound of six in Corollary 23. Huge items pay exactly their container charge.

For a tiny band define the guaranteed closed load of type \(i\) to be \(L_i=T_i-h\) for volume closure and \(L_i=l\lfloor T_i/h\rfloor\) for cardinality closure. Write \(B=\sum_i\alpha_i L_i\) and \(N=\sum_i\alpha_i r_i\). The density \(N/B\) pays the charges up to a pool constant. Indeed, writing \(n_i=n\alpha_i+e_i\), the total negative deviation is at most the number of types minus one. The at-most-one incomplete container costs at most one in load. Thus total load is at least \(nB-2\) for two types, while total charge is at most \(nN+2\). Every certified density is at most two, giving deficit at most six for each tiny band.

For pricing, put each of the four volume-closing bands in its own group and combine all cardinality bands into the last group. If \(B_d\) is the **minimum** planned load among all bands in groups up to and including group \(d\), charging each tiny item of that group density \(D_d=N/B_d\) preserves the bound and gives nondecreasing densities. The one-pool calibration uses its own single density.

If \(t\) lies in large class \(k\), an item of that class weighs \(u\) for size at most \(t\) and \(v\) otherwise. Write \(a=\alpha_{1k}\) and \(d=\alpha_{2k}>0\). In addition to the unit-interval bounds the required constraints are
\[
 u\le v,\qquad (1+d)u+aw\ge1,\qquad du+v\ge1,\qquad
 av+2du+d(1-w)\ge1.
\]
Both checkers enforce the last inequality with right side **one**. AH Lemmas 11–16 bound the combined cost of bins containing class \(k\) by its item weights plus the charges of their partners, up to a constant. In detail, any temporary singleton left at termination exceeds \(t\). After the last time there are no such larger temporary singletons, a newly created pair is either matched or has an item larger than \(t\), by the best-fit promotion rule. The two extreme pair costs are \(2u+1-w\) and \(u+v\). The quota bound apportions pairs to unmatched singletons at asymptotic ratio \(d/a\). These cases give the last two inequalities. A regular matched singleton and its associated pairs yield the first covering inequality. When \(a=0\), \(2u\ge1\) and Lemma 15 bounds the deficit by three. For \(a>0\), Lemma 16 bounds it by \(2\lambda+8+\lambda/a\), where \(\lambda=5a/d+5\). The proof uses the unchanged large-item transitions and the minimum partner charges \(w\) and \(1-w\); the band filling rule never enters it. [Full large-class bookkeeping, Sections 5.1 and 5.2.1](https://arxiv.org/abs/1707.01728).

Sum the basic-class deficits and use the threshold-class bound on its bins, counting each partner charge once. This gives \(A(I)\le W(I)+C\). A universal \(C\) can be obtained by summing the stated per-pool constants and adding the maximum of the threshold deficits over the finite large-class list.

## From an offline bin to the two knapsacks

A bin containing a huge item of size at least \(1-t\) gets offset one. Its remaining capacity is at most \(t<y\). Other items have size at most \(t\). Their infimum sizes are those of the threshold and smaller classes. A large threshold-class item in this family has weight \(u\). The pricing capacity is \(c=y\).

For every other bin, take \(c=1\) and offset zero. A possible huge item has infimum size \(1/2\) and weight \(w\). An ordinary class item uses size \(t_j\) and weight \(\omega_j\). For a large threshold class allow \((t_k,u)\) and \((x,v)\). If \(t_k=x\), retaining only the larger weight \(v\) suffices. Every such proxy for a non-tiny item has size strictly below the actual size. This strictness matters for patterns whose infima sum to exactly one.

Condition on the group of the largest tiny item, using the first group also for a bin with no tiny items. Let \(l\) be the group's lower endpoint. If \(l>0\), the bin must have **more than** \(l\) of available capacity for tiny items. If \(l=0\), a nonempty set of discrete proxies has total size strictly below capacity. The all-tiny case is also covered. For proxy sizes \(s_j\), weights \(z_j\), integral multiplicities \(m_j\), and \(D=D_d\), the charge of the bin is bounded above by
\[
 \text{offset}+cD+
 \max_{\sum_jm_js_j<c-l}\ \sum_j m_j(z_j-Ds_j).
\]
A group with \(l\ge c\) is impossible. The formula allows fractional tiny volume to fill the residual and is an upper relaxation. All real item sizes are covered, including exact class and tiny-band upper endpoints.

The [Python verifier](verify/exact.py) uses Fraction arithmetic and branches on multiplicities. The [C verifier](verify/check.c) uses GMP rationals and appends one item at a time in density order. Each builds charges, quotas, scenario boundaries and pricing inputs from the raw tables. They share no executable code. A nonpositive-surplus item can be dropped. A smaller item with at least the same surplus can substitute for a dominated item. The best remaining surplus density times remaining space is a valid fractional upper bound on every descendant. These rules prove the searches exhaustive for the maximum. Both compare each scenario's exact maximum with the target. Replay also compares their scenario traces byte for byte.

Consequently \(W(I)\le R\,\mathrm{OPT}(I)\). Combining the inequalities proves the theorem.

## Reproduction

Run `verify/replay.sh` from a checkout with Python 3, a C11 compiler, GMP headers and library, and `shasum`. The script requires no network or LP solver. It runs both calibrations, all final scenarios, five negative controls under each verifier, the online simulation, and SHA-256 checks. The optional [search replay](search/README.md) regenerates candidate parameters from the saved starting point. A [fresh search run](results/design-reproduction.txt) reproduced the proportions, polished duals, all 947 scenario maxima and the LP lower certificate byte for byte. The design search used container frequencies per arriving item, \(\lambda_{ij}=\alpha_{ij}/\sum_h h\alpha_{hj}\), with \(\sum_i i\lambda_{ij}=1\). At fixed scenario duals the ordinary item weight is linear in these variables, and at fixed proportions all pattern inequalities are affine in the duals. Sequential HiGHS linear programs varied both sets of parameters, with knapsack pricing to add violated patterns. After fixing the table, exact cutting planes polished the controlling scenario duals. Fractions reconstructed from the search enter the proof only through exact replay. The fixed-table LP has zero certified gap. For the binding scenario, [the lower certificate](results/fixed-table-lp) lists nonnegative multipliers on specific pattern inequalities or large-class constraints. Their weighted sum implies the same rational lower bound on the scenario LP objective as the feasible upper certificate. [The Python optimality checker](verify/lp.py) reconstructs every cited constraint and checks the conic combination exactly. The C verifier independently checks the same multipliers by evaluating each affine slack at zero and at the four unit vectors. This establishes optimality for the displayed table and pricing relaxation. Optimizing over other algorithm designs remains open.

The negative controls decrease the exact ceiling by one billionth, change the whole-bin huge-item weight to two, break a tiny reserve row sum, and break the threshold matched-pair inequality while preserving the other threshold inequalities. A fifth control halves the LP lower-certificate multipliers. Each verifier must fail for the expected reason. An [explicit bin of real rational item sizes](results/feasible-bin.txt) has load exactly one and weight above the tighter target. For example, a lone item of size three quarters fits a bin and receives the corrupted weight in the first scenario.

The [simulation output](results/streams.txt) lists item and bin counts and checks the final amortization inequality. Each arrival also checks physical load and reservation compatibility in its changed bin. The adversarial stream sends blocks just above \(1/43,1/7,1/3,1/2\) in that order. One of each fits in a unit bin, and each item above one half requires its own bin, giving a known optimum. The other streams stress exact endpoints, temporary/declaration transitions, tiny packing and random arrival orders. The proof of the bound is the amortization argument and the exhaustive per-bin certificate.
