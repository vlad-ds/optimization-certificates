# A certified lower bound $C_{13b} > 0.83645$ for Lebesgue's universal covering problem

**Theorem.** Every convex set $\Omega\subset\mathbb R^2$ that contains a congruent copy of every planar
set of diameter $1$ has
$$\operatorname{area}(\Omega) \;>\; \tau := 0.83645 = \tfrac{16729}{20000}.$$

The previous best published lower bounds are $0.832$ (Brass–Sharifi 2005; disc, equilateral triangle,
regular pentagon) and $0.8344$ (Mishra, arXiv:2608.30538, 2026; disc, Reuleaux triangle, Reuleaux
pentagon).

The test family is the disc and the regular Reuleaux triangle, pentagon and heptagon, all of
diameter 1. Section 1 does the geometry. Sections 2–5 give an analytic reduction that bounds the hull
area from below on a whole box of placements, using star polygons, convex combinations and a
second-order Taylor bound. Section 6 describes one finite computation: a certificate tree of 444,667
boxes. Two independent verifiers check every inequality in it with rigorous outward-rounded
arithmetic. Sections 7–8 assemble the proof.

Notation. $D$ is the closed disc of radius $\tfrac12$ centred at the origin $O$. For vectors,
$u\times v=u_xv_y-u_yv_x$ and $u\cdot v$ is the dot product. $R_\varphi$ is the rotation by $\varphi$ and $J=R_{\pi/2}$.

---

## 1. The test bodies

For odd $n\ge3$ let
$$\rho_n=\frac1{2\cos(\pi/2n)},\qquad V_k=\rho_n(\cos\tfrac{2\pi k}{n},\sin\tfrac{2\pi k}{n})\ (k\in\mathbb Z_n),\qquad
B_n=\bigcap_{k}\bar D(V_k,1),$$
where $\bar D(V,1)$ is the closed unit disc about $V$. $B_n$ is the regular Reuleaux $n$-gon of width 1. We use
$n=3,5,7$.

**Lemma 1.1.** $|V_k-V_l|\le1$ for all $k,l$. Equality holds iff $k-l\equiv\pm m \pmod n$, where $m=(n-1)/2$. Hence
$V_k\in B_n$ for all $k$.

*Proof.* $|V_k-V_l|=2\rho_n\sin(\pi d/n)$ with $d\equiv k-l$, $0\le d<n$. On $\{0,\dots,n-1\}$ the sine is
maximal at $d=m$ and $d=m+1$, where it equals $\sin(\tfrac\pi2-\tfrac\pi{2n})=\cos\tfrac\pi{2n}$. This gives
$2\rho_n\cos\frac\pi{2n}=1$. $\square$

**Lemma 1.2.** $\operatorname{diam}B_n=1$.

*Proof.* Fix $k$ and put $A=V_{k+m}$, $C=V_{k-m}$. By Lemma 1.1, $|V_k-A|=|V_k-C|=1$. For $x\in B_n$ we have
$|x-A|\le1$, and therefore
$$1\ge|x-A|^2=|x-V_k|^2+2(x-V_k)\cdot(V_k-A)+1 ,$$
so $(x-V_k)\cdot(V_k-A)\le0$. The same holds with $C$ in place of $A$, so $(x-V_k)\cdot u\le 0$ for every $u$ in the
cone $N_k$ spanned by the unit vectors $V_k-A$ and $V_k-C$. These two vectors are symmetric about the ray
$OV_k$. The angle between them is the inscribed angle over the side $AC$ of the regular $n$-gon, namely
$\pi/n$. So $N_k$ is the set of directions within $\pi/(2n)$ of the direction of $V_k$, and for unit
$u\in N_k$ the support function satisfies $h_{B_n}(u)\le V_k\cdot u$. Also $B_n\subseteq\bar D(V_k,1)$
gives $h_{B_n}(-u)\le -V_k\cdot u+1$. Hence the width $w(u)=h(u)+h(-u)$ is at most $1$ for $u\in N_k$, and
by symmetry for $u\in -N_k$. The cones $\pm N_k$ have half-angle $\pi/(2n)$ and centres at the even multiples
($N_k$) and the odd multiples ($-N_k$, since $n$ is odd) of $\pi/n$, so they cover the circle. Thus
$w\le1$ everywhere. For $x\ne y$ in $B_n$ and $u=(x-y)/|x-y|$ we get $|x-y|=(x-y)\cdot u\le w(u)\le1$.
Finally $|V_0-V_m|=1$. $\square$

So $D$, $B_3$, $B_5$, $B_7$ all have diameter exactly $1$.

**Grid points.** Fix an integer $K\ge 1$ ($K=64$ in the certificate; $K=1$ gives the plain regular polygon,
used for calibration). The body-frame points of $B_n$ carry an index $0\le i<nK$:

* $i<n$: the corner $V_i$, which lies in $B_n$ by Lemma 1.1;
* $i\ge n$: put $j=\lfloor (i-n)/(K-1)\rfloor$ and $g=(i-n)\bmod (K-1)+1$. The point is
  $q=V_j+(\cos\beta,\sin\beta)$ with $\beta=\tfrac{2\pi j}{n}+\pi-\tfrac{\pi}{2n}+\tfrac{g\pi}{nK}$.
  Then $|q-V_j|=1$ exactly. **Both verifiers check rigorously that $|q-V_k|^2<1$ for every $k\neq j$**, so
  $q\in B_n$. These points lie on the arc of $\partial B_n$ centred at $V_j$.

The disc grid has $M=65536$ points $P_a=\tfrac12(\cos\tfrac{2\pi a}{M},\sin\tfrac{2\pi a}{M})\in D$.

## 2. Reduction to a compact parameter box

Let $\Omega$ be a convex universal cover. It contains isometric images of $D,B_3,B_5,B_7$. Each $B_n$ is
symmetric in the $x$-axis ($V_k\mapsto V_{-k}$), so an isometric image of $B_n$ has the form
$t+R_\psi B_n$, even when the isometry reverses orientation. Apply to $\Omega$ the rigid motion that takes
the copy of $D$ to $D$ and rotates the copy of $B_3$ to orientation $0$; this is possible because $D$ is
rotation invariant. Write $B_n(t,\varphi)=t+R_\varphi B_n$ and
$$p=(x_3,y_3;\;x_5,y_5,\varphi_5;\;x_7,y_7,\varphi_7),\qquad
K(p)=\operatorname{conv}\big(D\cup B_3(t_3,0)\cup B_5(t_5,\varphi_5)\cup B_7(t_7,\varphi_7)\big).$$
Since $\Omega$ is convex, $\Omega\supseteq K(p)$, so $\operatorname{area}\Omega\ge A(p):=\operatorname{area}K(p)$ for
some $p$. It therefore suffices to prove $A(p)>\tau$ for **every** $p\in\mathbb R^8$.

* *Periodicity.* $R_{2\pi/n}B_n=B_n$, so we may take $\varphi_n\in[0,2\pi/n]$.
* *Reflection.* Reflection $\sigma$ in the $x$-axis fixes $D$ and maps $B_3(t,0)\mapsto B_3(\sigma t,0)$ and
  $B_n(t,\varphi)\mapsto B_n(\sigma t,-\varphi)$. It preserves area, so we may take $y_3\ge0$.

**Lemma 2.1 (disc plus one point).** For $|z|=d\ge\frac12$,
$\operatorname{area}\operatorname{conv}(D\cup\{z\})=f(d):=\tfrac14(\pi-\arccos\tfrac1{2d})+\tfrac12\sqrt{d^2-\tfrac14}$, and $f$
is increasing.

*Proof.* The hull is the union of two congruent right triangles with legs $\frac12$ and $\sqrt{d^2-\frac14}$
and the sector of $D$ of angle $2\pi-2\arccos(1/2d)$. One computes
$f'(d)=\sqrt{d^2-\frac14}/(2d)>0$. $\square$

**Lemma 2.2 (translation cut-off).** Let $T=\tfrac14$. If $|t_n|\ge T$ for one of the bodies, then
$A(p)\ge f(d_n(T))$ with $d_n(T)^2=T^2+\rho_n^2+2\rho_nT\cos(\pi/n)$. Both verifiers check rigorously that
$f(d_n(T))>\tau$ for $n=3,5,7$ (values $0.849081$, $0.851917$, $0.853162$).

*Proof.* Some corner direction $u_k$ is within angle $\pi/n$ of $t$, so that corner $t+\rho_nu_k'$ satisfies
$|t+\rho_n u'_k|^2\ge|t|^2+\rho_n^2+2\rho_n|t|\cos(\pi/n)$, which increases in $|t|$. That corner lies in $K(p)$.
Now apply Lemma 2.1 and monotonicity. $\square$

Hence it suffices to prove $A(p)>\tau$ on the box
$$P=[-T,T]\times[0,T]\times[-T,T]^2\times[0,\Phi_5]\times[-T,T]^2\times[0,\Phi_7],
\qquad \Phi_5=\tfrac{161}{128}\ge\tfrac{2\pi}5,\ \Phi_7=\tfrac{921}{1024}\ge\tfrac{2\pi}7 .$$
Both verifiers check rigorously that $\Phi_n\ge 2\pi/n$. A point outside $P$ either reduces to $P$ by
periodicity and reflection, or has $|t_n|>T$ and falls under Lemma 2.2.

## 3. Star polygons

**Lemma 3.1.** Let $K$ be convex with $O\in K$, and let $Z_0,\dots,Z_{N-1}\in K$ (indices mod $N$) satisfy
$Z_i\times Z_{i+1}>0$ for all $i$. Let $\theta_i\in(0,\pi)$ be the angle from $Z_i$ to $Z_{i+1}$. If
$\sum_i\theta_i=2\pi$, then $\tfrac12\sum_i Z_i\times Z_{i+1}\le\operatorname{area}K$.

*Proof.* The triangle $\Delta_i=\operatorname{conv}\{O,Z_i,Z_{i+1}\}$ lies in $K$ and has area
$\frac12Z_i\times Z_{i+1}$. It lies in the closed angular sector from $\alpha_i$ to $\alpha_i+\theta_i$, where
$\alpha_{i+1}=\alpha_i+\theta_i$. Because the total is $2\pi$, the sectors have pairwise disjoint
interiors, so the areas add to at most $\operatorname{area}K$. $\square$

**Witnesses.** A *witness* $W$ is a cyclic list of items. Each item is either a body grid point $(b,i)$,
or a *disc run* $(a,m)$ with $0\le a,m<M$, which stands for the consecutive disc points
$P_a,P_{a+1},\dots,P_{a+m}$ (indices mod $M$). For a placement $p$ this gives a closed vertex sequence. Each
body point becomes $X(p)=t_b+R_{\varphi_b}q$, and each run becomes its $m+1$ disc points. Edges inside a run
are *run edges*. Every other edge is a *straight edge*. The shoelace value is
$$F_W(p)=\sum_{\text{straight edges }(X,Y)}\tfrac12X(p)\times Y(p)\;+\;\Big(\sum_{\text{runs}}m\Big)\frac{\sin(2\pi/M)}8 ,$$
because each run edge contributes $\frac12 P_i\times P_{i+1}=\frac18\sin(2\pi/M)$ with angle $2\pi/M$.
Every vertex lies in $K(p)$, by Section 1.

**Lemma 3.2 (validity on a box).** Let $B$ be a box with centre $c$. Suppose that every straight edge
satisfies $X(p)\times Y(p)>0$ for all $p\in B$, and that the total angle at $p=c$ is $2\pi$. Then
$F_W(p)\le A(p)$ for every $p\in B$.

*Proof.* Every increment lies in $(0,\pi)$: straight edges by hypothesis, run edges because
$2\pi/M<\pi$. The total angle of a closed polygon around $O$ is $2\pi$ times its winding number. The
increments $\theta(p)=\operatorname{atan2}(\times,\cdot)$ are continuous on $B$, since the cross product
stays positive. So the total is a continuous function on the connected set $B$ with values in
$2\pi\mathbb Z$, hence constant. Lemma 3.1 then gives the claim. $\square$

**Lemma 3.3 (angle test at the centre).** Suppose every straight edge has $X(c)\times Y(c)>0$. Let $S$ be
the sum of $\sin\theta_e=\frac{X\times Y}{|X||Y|}$ over the straight edges with $X(c)\cdot Y(c)>0$, and $n_{\rm
obt}$ the number of the remaining straight edges. If $S/4+n_{\rm obt}/2+\sum m/M<2$, then the total angle at $c$
is $2\pi$.

*Proof.* On $(0,\pi/2]$ concavity gives $\theta\le\frac\pi2\sin\theta$; otherwise $\theta<\pi$. So the total is
less than $\frac\pi2S+\pi n_{\rm obt}+2\pi\sum m/M<4\pi$. A positive multiple of $2\pi$ below $4\pi$ equals
$2\pi$. $\square$

**Lemma 3.4 (convex combinations).** If $F_{W_j}\le A$ on $B$ for $j=1,\dots,J$, and $\lambda_j\ge0$ with
$\sum\lambda_j\le1$, then $F_\lambda:=\sum\lambda_jF_{W_j}\le A$ on $B$, because $A>0$.

The combination matters near the minimiser. There $A$ is a maximum of several smooth pieces, so it has a
kink: a corner of one body lies on a supporting segment of the others. Any single witness then has a nonzero
gradient. A convex combination whose gradients cancel recovers a bound of second order in the box size.
The weights come from a small linear programme. They are stored as binary64 numbers, which are exact
dyadic rationals, and the verifiers check $\lambda_j\ge0$ and $\sum\lambda_j\le1$ in exact rational
arithmetic.

## 4. Taylor bound on a box

$F_\lambda$ is a trigonometric polynomial in $p$. Let $B=\prod_k[c_k-h_k,c_k+h_k]$ and $\Delta=p-c$. By Taylor's
theorem with Lagrange remainder along the segment $[c,p]\subseteq B$,
$F(p)=F(c)+g\cdot\Delta+\frac12\Delta^{\mathsf T}H(\xi)\Delta$ with $g=\nabla F(c)$ and $\xi\in B$.

**Lemma 4.1.** Suppose $|H_{kl}(\xi)-\bar H_{kl}|\le r_{kl}$ for all $\xi\in B$, where $\bar H_{kl}$ and $r_{kl}$ are
numbers. Put $a_k=\frac12(\bar H_{kk}-r_{kk})$ and $G_k=|g_k|$. Then for all $p\in B$
$$F(p)\ \ge\ F(c)+\sum_k\mu_k-\tfrac12\sum_{k\ne l}(|\bar H_{kl}|+r_{kl})h_kh_l,\qquad
\mu_k=\begin{cases}-G_k^2/(4a_k)& a_k>0,\ G_k<2a_kh_k,\\ -G_kh_k+a_kh_k^2&a_k>0,\ G_k\ge2a_kh_k,\\
-G_kh_k+\min(a_k,0)h_k^2&\text{always valid.}\end{cases}$$

*Proof.* Bound the diagonal part from below by $\sum_ka_k\Delta_k^2$ and the off-diagonal part by its absolute
value. What remains is separable, and $\mu_k=\min_{|\delta|\le h_k}(g_k\delta+a_k\delta^2)$ in the first two
cases (in the third it is a lower bound). $\square$

**Enclosures.** Put $h_{xy}=\sqrt{h_x^2+h_y^2}$ for the translation half-widths of a body and $h_\varphi$ for its
rotation half-width ($0$ for $B_3$). For $p\in B$ we have $|t-t_c|\le h_{xy}$ and
$|R_\varphi q-R_{\varphi_c}q|=2|q||\sin\frac{\varphi-\varphi_c}2|\le|q|h_\varphi$. A *vector ball* $(u;r)$ stands for
all vectors within distance $r$ of $u$. If $|u'-u|\le r$ and $|v'-v|\le s$, then
$$|u'\times v'-u\times v|\le|u|s+|v|r+rs. \tag{4.2}$$

For a body point $X=t+R_\varphi q$ the derivatives are $X_x=e_1$, $X_y=e_2$, $X_\varphi=JR_\varphi q$ and
$X_{\varphi\varphi}=-R_\varphi q$; all other second derivatives vanish. Over $B$ these lie in the vector balls
$(X(c);h_{xy}+|q|h_\varphi)$, $(JR_{\varphi_c}q;|q|h_\varphi)$ and $(-R_{\varphi_c}q;|q|h_\varphi)$. Disc points are constant.

*Straight edge between different bodies, or between a body and the disc.* For $E=\frac12X\times Y$:
$\partial_kE=\frac12(X_k\times Y+X\times Y_k)$. The nonzero Hessian entries are
$\partial_{\varphi_X}^2E\ni\frac12X_{\varphi\varphi}\times Y$, $\partial_{\varphi_Y}^2E\ni\frac12X\times Y_{\varphi\varphi}$ and
$\partial_k\partial_lE=\frac12X_k\times Y_l$ for $k$ a parameter of $X$'s body and $l$ one of $Y$'s. Each is enclosed
by (4.2). Positivity of $X\times Y$ over $B$ is checked through (4.2): centre cross product minus radius $>0$.

*Straight edge inside one body.* With $X=t+R_\varphi a$, $Y=t+R_\varphi b$ and $w=b-a$, one has exactly
$X\times Y=a\times b+t\times R_\varphi w$. Hence $\partial_xE=\frac12(R_\varphi w)_y$,
$\partial_yE=-\frac12(R_\varphi w)_x$, $\partial_\varphi E=\frac12t\times JR_\varphi w$,
$\partial_x\partial_\varphi E=\frac12(R_\varphi w)_x$, $\partial_y\partial_\varphi E=\frac12(R_\varphi w)_y$ and
$\partial_\varphi^2E=-\frac12t\times R_\varphi w$. These are enclosed with $(R_{\varphi_c}w;|w|h_\varphi)$ and
$(t_c;h_{xy})$. Positivity uses $a\times b+(t\times R_\varphi w)$ with (4.2). This exact rewriting matters
because neighbouring points of one body are very close together.

Summing over edges and witnesses, with weights $\lambda_j$, gives valid $\bar H_{kl}$ and $r_{kl}$ for
$F_\lambda$. Lemma 4.1 then gives a number $L(B)$ with $F_\lambda\ge L(B)$ on $B$.

## 5. Exclusion leaves

A leaf of type "excluded" is a box in which some body has $\min_{p\in B}|t_b|\ge T$. Both verifiers check this
in exact rational arithmetic. Lemma 2.2 then gives $A>\tau$ on the box. (The final certificate has no
such leaves; the calibration certificates do, and the code path is exercised there.)

## 6. The certificate

`results/cert_c357_083645.bin.gz` (gzip-compressed; header `results/cert_c357_083645.hdr.json`) is a binary tree in preorder, after the 8-byte magic `C13BCERT`. The root is $P$. A node byte
$k<8$ splits coordinate $k$ at its midpoint, low half first. Byte 254 is an excluded leaf. Byte 255 is a
Taylor leaf, followed by $J$ witnesses, each with $\lambda_j$ (binary64), an item count and its items. All box
endpoints are dyadic rationals, and the verifiers reconstruct them exactly. The parameters are $K=64$,
$M=65536$, $T=\frac14$, $\tau=\frac{16729}{20000}$.

| quantity | value |
|---|---|
| tree nodes | 889,333 (from the verifier walk) |
| leaves | 444,667, all Taylor leaves |
| leaves using a convex combination of $\ge2$ witnesses | 256,512 |
| smallest certified leaf bound $L(B)$ | $0.8364502000\ldots$ (both verifiers) |
| margin over $\tau$ | $2.0\times10^{-7}$ (the search targets $\tau+2\cdot10^{-7}$) |

For every Taylor leaf, each verifier checks independently: (i) every item index is in range;
(ii) for every witness, the conditions of Lemmas 3.2 and 3.3 hold rigorously (straight-edge cross products
positive over the whole box; centre angle test); (iii) $\lambda_j\ge0$ and $\sum\lambda_j\le1$ in exact rational arithmetic;
(iv) the enclosures of Section 4 and Lemma 4.1 give $L(B)>\tau$. Every inequality is decided with
outward-rounded arithmetic, so it holds for the exact real numbers. Verifier A uses Arb ball arithmetic
at 128 bits (python-flint). Verifier B uses MPFR endpoint intervals at 160 bits with directed rounding,
written in C. The two share no code. Each also checks the grid-point membership (Section 1), the domain
($\Phi_n\ge2\pi/n$, exact translation ranges) and Lemma 2.2. Each walks the whole tree and rejects any
trailing or missing bytes, so the leaves partition $P$ exactly.

## 7. Proof of the theorem

Let $\Omega$ be a convex universal cover. By Section 2, $\operatorname{area}\Omega\ge A(p)$ for some $p$. If
$p\notin P$ after the reductions, Lemma 2.2 gives $A(p)\ge\min_nf(d_n(T))>0.849>\tau$. Otherwise $p$ lies in
some leaf box $B$. If $B$ is an excluded leaf, Lemma 2.2 again gives $A(p)>\tau$. If it is a Taylor leaf,
Lemmas 3.2–3.4 and 4.1 give $A(p)\ge F_\lambda(p)\ge L(B)>\tau$. $\blacksquare$

## 8. Sharpness of this family and calibration

Numerical optimisation over the eight parameters finds the placement
$p^\star=(-1.648\cdot10^{-5},-0.0030281;\,-0.0154482,0.0202719,0.8109957;\,-0.0124312,-0.0038757,0.4949664)$,
whose hull has area $0.8364909$ (inner-polygon quadrature with $2^{20}$ directions). So no bound from these
four bodies by any method can exceed about $0.83649$; the certified $0.83645$ is within $4.1\times10^{-5}$ of it.

The same code certifies the classical families. Every certificate below passes both verifiers
(`results/calibration/`):

| family | certified here | literature |
|---|---|---|
| $D$ + equilateral triangle ($K=1$) | $>0.8257$ | $0.8257$ (Pál/Elekes, $\pi/8+\sqrt3/4=0.825712$) |
| $D$ + triangle + pentagon ($K=1$) | $>0.832$, $>0.8335$ | $0.832$ (Brass–Sharifi 2005); $0.833$ (2026 preprint); Mishra 2026 shows this family cannot exceed $0.8336$ |
| $D+B_3+B_5$ | $>0.8344$, $>0.8347$ | $0.8344$ (Mishra 2026; numerical optimum $0.834781$) |
| $D+B_3+B_5+B_7$ | **$>0.83645$** | none (numerical optimum $0.836491$; Mishra reports $0.836495$ but does not certify) |

The second-order bound with convex-combined witnesses needs far fewer boxes than zero-order erosion.
For $D+B_3+B_5$ at $0.8344$ it uses 3,374 leaves; Mishra's certificate has 245,496,952.

**Upper-bound direction (not pursued).** The best upper bound remains $0.8440935944$ (Gibbs 2018).
Improving it needs a covering proof for every set of constant width 1. That proof is computer-assisted
in a much less structured way, so we chose the lower-bound direction, where the whole argument reduces
to the finite certificate above.
