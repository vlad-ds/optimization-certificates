# A Rigorous Upper Bound for the Beardwood–Halton–Hammersley Euclidean TSP Constant $C_{12} = \beta_2$

## 1. Main Theorem

Let $X_1, X_2, \dots \stackrel{\text{i.i.d.}}{\sim} \mathrm{Uniform}([0, 1]^2)$, and let $L_n$ denote the Euclidean length of the shortest Hamiltonian cycle (traveling salesman tour) through $\{X_1, \dots, X_n\}$. By the theorem of Beardwood, Halton, and Hammersley (1959), there exists a deterministic constant $\beta_2 = C_{12} \in (0, \infty)$ such that
$$\lim_{n \to \infty} \frac{L_n}{\sqrt{n}} = \beta_2 \quad \text{almost surely and in } L^1.$$

**Theorem 1.** *Let $L = 6$, $G = 4$, $H = 8$, $U_{\max} = 4$, strip width $W = \frac{11}{5} = 2.2$, dimensionless exponential gap cutpoints $u_0 = 0, u_1 = \frac{3}{8}, u_2 = \frac{7}{8}, u_3 = \frac{13}{8}$, Edmundson–Madansky mesh $M_{\mathrm{step}} = 32$, tail cutoff $\Delta_T = 20 / W$, vertical mesh $N_y = 32$, and integer scaling factors $S_{\mathrm{scale}} = 2^{27}$ and $P_{\mathrm{scale}} = 2^{25}$. Then*
$$\beta_2 \le \frac{30{,}461{,}943{,}335{,}205{,}903}{36{,}028{,}797{,}018{,}963{,}968} = \frac{30{,}461{,}943{,}335{,}205{,}903}{2^{55}} < 0.845488771640.$$

This improves upon the previous upper bounds $0.92117$ [BHH1959], $0.90304$ [YC2023], $0.8810$ [DC2026], and $0.861715646305$ [O2026] by more than $0.016226$.

The proof eliminates fixed-block anchor pinching—which constrained earlier strip-block constructions to force a tour through fixed boundary points every $k$ arrivals—by introducing a **continuous sliding-window Poisson Markov Decision Process (`WINDOW-L`)** along a horizontal strip of width $W$. Average tour length per point is rigorously upper-bounded via a **Bellman potential (Poisson-equation telescoping) certificate** $h: \mathcal{S} \to \mathbb{R}_{\ge 0}$, combined with exact convex-order **Edmundson–Madansky** discretization and a pointwise triangle-inequality tail bound.

---

## 2. Reduction from $[0, 1]^2$ to a Unit-Intensity Poisson Strip

### Lemma 2.1 (Poissonization and Rescaling)
Let $\Pi$ be a homogeneous Poisson point process of intensity $1$ on $\mathbb{R}^2$, and let $\mathrm{TSP}(\Pi \cap [0, M]^2)$ denote the length of the shortest tour through all points of $\Pi \cap [0, M]^2$ (with $\mathrm{TSP}(\emptyset) = \mathrm{TSP}(\{x\}) = 0$). Then
$$\beta_2 = \lim_{M \to \infty} \frac{\mathbb{E}[\mathrm{TSP}(\Pi \cap [0, M]^2)]}{M^2}.$$

*Proof.* Let $N \sim \mathrm{Poisson}(n)$ be independent of $X_1, X_2, \dots \stackrel{\text{i.i.d.}}{\sim} \mathrm{Uniform}([0,1]^2)$, and set $L_N = \mathrm{TSP}(X_1, \dots, X_N)$. We couple $L_n$ and $L_N$ on the same sequence $\{X_i\}$:
1. If $N \ge n$, deleting $\{X_{n+1}, \dots, X_N\}$ from an optimal tour of $\{X_1, \dots, X_N\}$ and shortcutting directly between remaining neighbors yields a valid tour of $\{X_1, \dots, X_n\}$ of length at most $L_N$ by the triangle inequality. Hence $L_n \le L_N$.
2. If $N < n$, let $m = n - N \ge 1$ and $B = \{X_{N+1}, \dots, X_n\} \subset [0, 1]^2$. Slicing $[0, 1]^2$ into $s = \lceil \sqrt{m / 2} \rceil$ horizontal strips of height $1 / s$ and traversing points in alternating left-to-right / right-to-left order yields a valid tour of $B$ of length at most $s + m / s + 2 \le 2\sqrt{2m} + 4$. Splicing this tour into an optimal tour of $\{X_1, \dots, X_N\}$ costs at most $2\sqrt{2}$ (or $0$ if $N = 0$), giving
   $$L_n \le L_N + 2\sqrt{2(n - N)_+} + 4 + 2\sqrt{2}.$$

Taking expectations and applying Jensen's inequality and Cauchy–Schwarz,
$$\mathbb{E}\!\left[\sqrt{(n - N)_+}\right] \le \big(\mathbb{E}[|n - N|]\big)^{1/2} \le \big(\mathrm{Var}(N)\big)^{1/4} = n^{1/4}.$$
Dividing by $\sqrt{n}$ yields
$$\frac{\mathbb{E}[L_n]}{\sqrt{n}} \le \frac{\mathbb{E}[L_N]}{\sqrt{n}} + \frac{2\sqrt{2}\, n^{1/4} + 4 + 2\sqrt{2}}{\sqrt{n}}.$$
Since $L_n / \sqrt{n} \le 2\sqrt{2} + 4$ deterministically and $L_n / \sqrt{n} \to \beta_2$ almost surely, dominated convergence gives $\beta_2 = \lim_{n \to \infty} \mathbb{E}[L_n] / \sqrt{n}$. Finally, rescaling $[0, 1]^2$ by $M = \sqrt{n}$ maps $\{X_1, \dots, X_N\}$ to $\Pi \cap [0, M]^2$ with $\mathrm{TSP}(\Pi \cap [0, M]^2) = M L_N = \sqrt{n} L_N$, so $\mathbb{E}[L_N] / \sqrt{n} = \mathbb{E}[\mathrm{TSP}(\Pi \cap [0, M]^2)] / M^2$. Passing to any subsequence $M \to \infty$ proves the lemma. $\square$

### Lemma 2.2 (Horizontal Strip Slicing and Deterministic-Count Coupling)
Fix a strip width $W > 0$. Let $\{(x_i, y_i)\}_{i=1}^\infty$ be the points of a unit-intensity Poisson process on $[0, \infty) \times [0, W]$ ordered by $0 < x_1 < x_2 < \dots$, so that the horizontal inter-arrival gaps $g_i = x_i - x_{i-1}$ (with $x_0 = 0$) are i.i.d. $\mathrm{Exp}(W)$ and the vertical coordinates $y_i$ are i.i.d. $\mathrm{Uniform}(0, W)$, mutually independent. Suppose that for every deterministic integer $n \ge L$, an algorithm constructs a Hamiltonian path $\mathcal{P}_n$ visiting $\{P_1, \dots, P_n\}$ with
$$\mathbb{E}[\mathrm{len}(\mathcal{P}_n)] \le U \cdot n + C_0$$
for constants $U, C_0$ independent of $n$. Then $\beta_2 \le U$.

*Proof.* For integer $K \ge 1$, set $M = K W$ and slice $[0, M]^2$ into $K$ horizontal strips $R_j = [0, M] \times [(j-1)W, jW]$ ($j = 1, \dots, K$). In each strip $R_j$, $\Pi \cap R_j$ is an independent copy of $\{P_1, \dots, P_{N_M}\}$ where $N_M = \max\{i \ge 0 : x_i \le M\} \sim \mathrm{Poisson}(MW)$. Set the deterministic integer $n_M = \lfloor M W \rfloor$, and build the Hamiltonian path $\mathcal{P}_{n_M}$ on $\{P_1, \dots, P_{n_M}\}$ (running right-to-left in even strips by horizontal symmetry). We convert $\mathcal{P}_{n_M}$ into a Hamiltonian path $\widetilde{\mathcal{P}}_j$ on $\Pi \cap R_j = \{P_1, \dots, P_{N_M}\}$:
- If $N_M \le n_M$, delete $\{P_{N_M+1}, \dots, P_{n_M}\}$ from $\mathcal{P}_{n_M}$ and shortcut by triangle inequality; then $\mathrm{len}(\widetilde{\mathcal{P}}_j) \le \mathrm{len}(\mathcal{P}_{n_M})$.
- If $N_M > n_M$, append the remaining $N_M - n_M$ points $\{P_{n_M+1}, \dots, P_{N_M}\}$ in increasing $x$-order to the end of $\mathcal{P}_{n_M}$. Using $\|P_a - P_b\|_2 \le |x_a - x_b| + W$ and noting that the endpoint of $\mathcal{P}_{n_M}$ lies at some $x \in [0, x_{n_M}]$ (specifically among the last $L$ points of $\{P_1, \dots, P_{n_M}\}$, so $x_{n_M} - x \le \sum_{i=n_M-L+2}^{n_M} g_i$), the appended edges have length at most
  $$(x_{n_M} - x) + (M - x_{n_M})_+ + W \cdot (N_M - n_M + 1).$$
  Since $\mathbb{E}[x_{n_M} - x] \le (L - 1) / W$, $\mathbb{E}[(N_M - n_M)_+] \le \sqrt{\mathrm{Var}(N_M)} = \sqrt{MW}$, and $\mathbb{E}[(M - x_{n_M})_+] \le \sqrt{\mathrm{Var}(x_{n_M})} + 1/W = \sqrt{n_M}/W + 1/W$, the expected splicing overhead per strip is $O(W\sqrt{MW}) = O(M^{1/2})$.

Finally, concatenate the $K$ non-empty strip paths $\widetilde{\mathcal{P}}_1, \dots, \widetilde{\mathcal{P}}_K$ into a single closed Hamiltonian cycle of $\Pi \cap [0, M]^2$ by connecting consecutive strip endpoints in serpentine order (and closing the last strip back to the first). Each of the $K$ connecting edges has length at most $M + W$ (in fact $O(W)$ in expectation, and trivially at most $\sqrt{2} M$ deterministically for the closing edge; more tightly, connecting the first and last point of each strip to the left/right vertical walls $x=0$ and $x=M$ costs at most $\mathbb{E}[x_1 + (M - x_{N_M})_+ + (x_{N_M} - x_{\mathrm{end}})_+ + W] = O(L/W + W)$ per strip, plus $2M$ along the left and right walls). Hence
$$\mathbb{E}[\mathrm{TSP}(\Pi \cap [0, M]^2)] \le K \cdot \big(U \cdot MW + C_0 + O(M^{1/2})\big) + O(K + M) = U \cdot M^2 + O(M^{3/2}).$$
Dividing by $M^2$ and letting $K \to \infty$ gives $\beta_2 \le U$ via Lemma 2.1. Note that using the deterministic count $n_M = \lfloor M W \rfloor$ avoids any Optional Stopping Theorem subtleties with the random count $N_M$. $\square$

---

## 3. The 1-Strand Sliding-Window Poisson MDP (`WINDOW-L`)

### 3.1 Coordinate Discretization
Fix $W > 0$, integer height-bin count $H$ (even), and integer gap-bin count $G$ with dimensionless cutpoints $0 = u_0 < u_1 < \dots < u_{G-1} < u_G = \infty$. Define the physical gap intervals $I_r = [\gamma_r, \gamma_{r+1})$ with $\gamma_r = u_r / W$, and equal height intervals $J_j = [j h, (j+1) h)$ with $h = W / H$.

Each Poisson point $P_i = (x_i, y_i)$ receives discrete labels:
- $I(g_i) \in \{0, \dots, G - 1\}$ with exact probabilities $p_r = \mathbb{P}(g_i \in I_r) = e^{-u_r} - e^{-u_{r+1}}$ (where $e^{-u_G} = 0$),
- $J(y_i) \in \{0, \dots, H - 1\}$ with exact uniform probabilities $1 / H$.

All routing decisions depend **solely** on the discrete bin labels $\{I(g_i), J(y_i)\}$ and never on the continuous coordinates inside the bins. Consequently, conditioned on the entire discrete-bin $\sigma$-algebra $\mathcal{G} = \sigma(\{I(g_i), J(y_i)\}_{i \ge 1})$:
1. The continuous gaps $g_i$ remain mutually independent with $g_i \sim \mathrm{Exp}(W) \mid I_{I(g_i)}$.
2. The continuous heights $y_i$ remain mutually independent with $y_i \sim \mathrm{Uniform}(J_{J(y_i)})$, independent of $\{g_i\}$.
3. For any two points $P_a, P_b$ with $a < b$, the conditional expected Euclidean edge length is
   $$\mathbb{E}\big[\|P_b - P_a\|_2 \,\big|\, \mathcal{G}\big] = \mathbb{E}\!\left[\sqrt{\left(\sum_{m=a+1}^{b} g_m\right)^2 + (y_b - y_a)^2} \,\Bigg|\, \mathcal{G}\right] =: E_{\mathrm{dist}}\big(c(a, b),\, |J(y_b) - J(y_a)|\big),$$
   which depends **only** on the gap-bin multiplicity tuple $c(a, b) = (c_0, \dots, c_{G-1})$ (where $c_r = |\{m \in \{a+1, \dots, b\} : I(g_m) = r\}|$) and the height-bin separation $\Delta r = |J(y_b) - J(y_a)| \in \{0, \dots, H - 1\}$.

### 3.2 Sliding-Window State Space and Valid Tour Invariants
Fix window length $L \ge 2$, let $S = L - 1$, and fix an unvisited-slot cap $U_{\max} \le S - 1$. A **post-shift state** $s \in \mathcal{S}_{\mathrm{full}}$ describes the $S$ most recently revealed Poisson points in slots $\{0, 1, \dots, S - 1\}$ (ordered by arrival index):
- A head bitmask $\mathrm{hm} \subset \{0, \dots, S - 1\}$ with $|\mathrm{hm}| = 1$ identifying the unique current tour head.
- An unvisited bitmask $\mathrm{um} \subset \{0, \dots, S - 1\}$ disjoint from $\mathrm{hm}$ with $|\mathrm{um}| \le U_{\max}$. All remaining slots in $\{0, \dots, S - 1\} \setminus (\mathrm{hm} \cup \mathrm{um})$ are **dead** (already visited with degree $2$ and never touched by any future edge).
- Height bins $y_i \in \{0, \dots, H - 1\}$ for the live slots $i \in \mathrm{hm} \cup \mathrm{um}$ (dead-slot heights are forgotten).
- Gap bins $g_i \in \{0, \dots, G - 1\}$ for $i \in \{\mathrm{fl}, \dots, S - 2\}$, where $\mathrm{fl} = \min(\mathrm{hm} \cup \mathrm{um})$ is the leftmost live slot (gaps to the left of $\mathrm{fl}$ never lie between any two live or future slots and are forgotten).

**Step Transition (Arrival + Local Moves + Shift):**
When the next Poisson point arrives with independent discrete labels $(g_{\mathrm{new}}, y_{\mathrm{new}})$, it is placed into slot $S = L - 1$ as `UNVISITED`, forming an $L$-slot window $\{0, 1, \dots, L - 1\}$ with unvisited mask $\mathrm{um}_{\mathrm{new}} = \mathrm{um} \cup \{S\}$. We execute a sequence of $m \ge 0$ legal **head-extension moves** $u \to v$ (connecting the current `HEAD` $u$ to an `UNVISITED` slot $v$, marking $u$ `DEAD`, removing $v$ from `UNVISITED`, and setting $v$ as the new `HEAD`), terminating in a configuration where **slot $0$ is `DEAD`** and $|\mathrm{um}'| \le U_{\max}$:
- **Case 0** (slot $0$ already `DEAD` and $|\mathrm{um}_{\mathrm{new}}| \le U_{\max}$): $0$ moves.
- **Case 0b** (slot $0$ already `DEAD` and $|\mathrm{um}_{\mathrm{new}}| = U_{\max} + 1$): $1$ move $h_0 \to v$ for any $v \in \mathrm{um}_{\mathrm{new}}$.
- **Case 1** (slot $0$ is `HEAD`): $1$ move $0 \to v$ for any $v \in \mathrm{um}_{\mathrm{new}}$.
- **Case 2** (slot $0$ is `UNVISITED`): any sequence of $0$ or more moves among $\mathrm{um}_{\mathrm{new}} \setminus \{0\}$ leaving at least one unvisited slot $w \ne 0$, followed by moving to slot $0$ and immediately exiting $0 \to w$ (marking slot $0$ `DEAD` and leaving $|\mathrm{um}'| \le U_{\max} - 1 < U_{\max}$).

Because slot $S$ is always newly unvisited, at least one valid transition always exists. Dropping dead slot $0$ shifts $\{1, \dots, L - 1\} \mapsto \{0, \dots, S - 1\}$, yielding a valid post-shift state $s' \in \mathcal{S}_{\mathrm{full}}$.

**Path Invariant:** Starting from $\{P_1, \dots, P_S\}$ with $P_1$ as initial `HEAD` and $P_2, \dots, P_S$ as `UNVISITED` (and advancing greedily if $S - 1 > U_{\max}$), running $T = n - S$ shifts visits every point shifted off slot $0$ with exact degree $2$ (except $P_1$ of degree $1$ and the final `HEAD` of degree $1$), never forms a cycle or disconnects the path, and leaves at most $U_{\max}$ unvisited points in the final window, which are appended greedily at expected cost $O(L(W + L/W)) = O(1)$. Hence for every $n \ge L$, the policy produces a valid Hamiltonian path $\mathcal{P}_n$ through $\{P_1, \dots, P_n\}$.

### 3.3 Vertical Reflection Symmetry
For even $H$, define the involution $\sigma: \mathcal{S}_{\mathrm{full}} \to \mathcal{S}_{\mathrm{full}}$ reflecting every live height bin $y_i \mapsto H - 1 - y_i$. Since every edge distance depends only on $|y_i - y_j| = |(H - 1 - y_i) - (H - 1 - y_j)|$ and $y_{\mathrm{new}} \sim \mathrm{Uniform}(\{0, \dots, H - 1\})$ is reflection-invariant, the Bellman operator $T$ commutes with $\sigma$. Every state has a unique canonical representative in $\mathcal{S}_{\mathrm{sym}} = \{s \in \mathcal{S}_{\mathrm{full}} : y_{\mathrm{fl}} < H / 2\}$ of cardinality $|\mathcal{S}_{\mathrm{sym}}| = |\mathcal{S}_{\mathrm{full}}| / 2$. For $L = 6, G = 4, H = 8, U_{\max} = 4$, $|\mathcal{S}_{\mathrm{sym}}| = 31{,}305{,}300$ ($|\mathcal{S}_{\mathrm{full}}| = 62{,}610{,}600$).

---

## 4. Bellman Potential Telescoping Certificate

### Lemma 4.1 (Bellman Telescoping Upper Bound)
Suppose $D^+(c, \Delta r) \ge E_{\mathrm{dist}}(c, \Delta r)$ for all $1 \le \sum c_r \le L - 1$ and $0 \le \Delta r < H$, and $p_r^+ \ge p_r$ for all $0 \le r < G$. Let $h: \mathcal{S}_{\mathrm{sym}} \to \mathbb{R}_{\ge 0}$ be any **non-negative** bounded function (extended symmetrically to $\mathcal{S}_{\mathrm{full}}$ by $h(\sigma(s)) = h(s)$). Define the upper-bounding Bellman operator
$$(T^+ h)(s) := \sum_{g=0}^{G-1} p_g^+ \cdot \frac{1}{H} \sum_{y=0}^{H-1} \min_{a \in \mathcal{A}(s, g, y)} \Big( c^+(s, g, y, a) + h(s'(s, g, y, a)) \Big),$$
where $c^+$ sums $D^+$ over the edges added by action $a$. If
$$(T^+ h)(s) - h(s) \le U \qquad \text{for all } s \in \mathcal{S}_{\mathrm{sym}},$$
then $\beta_2 \le U$.

*Proof.* Because $D^+ \ge 0$ and $h \ge 0$, every inner minimum $M^+(s, g, y) = \min_a (c^+ + h(s'))$ is **non-negative**. Since $p_g^+ \ge p_g$ and $D^+ \ge E_{\mathrm{dist}}$, for every state $s \in \mathcal{S}_{\mathrm{full}}$ the greedy policy $a^*(s, g, y)$ minimizing $c^+ + h(s')$ satisfies
$$\mathbb{E}\big[ C_t + h(s_t) \,\big|\, \mathcal{G}_{t-1} \big] \le (T^+ h)(s_{t-1}) \le h(s_{t-1}) + U,$$
where $C_t$ is the true continuous Euclidean length of the edges added at step $t$ (by conditioning on $\mathcal{G}_t$ first and using $\mathbb{E}[C_t \mid \mathcal{G}_t] \le c^+$). Taking unconditional expectations and summing over deterministic steps $t = 1, \dots, n - S$ telescopes to
$$\mathbb{E}\!\left[\sum_{t=1}^{n-S} C_t\right] \le (n - S) U + \mathbb{E}[h(s_0)] - \mathbb{E}[h(s_{n-S})] \le n \cdot U + \|h\|_\infty.$$
Adding the $O(1)$ expected cost of finishing the $\le U_{\max}$ remaining points in the final window and applying Lemma 2.2 gives $\beta_2 \le U$. $\square$

---

## 5. Exact Edmundson–Madansky Discretization and Tail Bound

### Lemma 5.1 (Convex-Order Dominance and Independent Sums)
1. *(Edmundson–Madansky)* For any random variable $Z$ supported on $[a, b]$ with mean $\mu = \mathbb{E}[Z]$ and any convex function $\phi: [a, b] \to \mathbb{R}$,
   $$\mathbb{E}[\phi(Z)] \le \frac{b - \mu}{b - a} \phi(a) + \frac{\mu - a}{b - a} \phi(b).$$
2. *(Closure under Independent Sums)* If $\tilde{\nu}_1, \dots, \tilde{\nu}_k$ are discrete probability measures convex-order dominating independent random variables $Z_1, \dots, Z_k$ (i.e., $\mathbb{E}[\phi(Z_i)] \le \int \phi \, d\tilde{\nu}_i$ for all convex $\phi$), then the discrete convolution $\tilde{\nu}_1 * \dots * \tilde{\nu}_k$ convex-order dominates $\sum_{i=1}^k Z_i$.

*Proof.* (1) follows by integrating the secant inequality $\phi(z) \le \frac{b - z}{b - a}\phi(a) + \frac{z - a}{b - a}\phi(b)$. (2) follows by induction, conditioning on $Z_1, \dots, Z_{k-1}$ and using convexity of $z \mapsto \phi(z + x_0)$. $\square$

### Lemma 5.2 (Unbounded Gap Tail Decomposition)
Let $g \sim \mathrm{Exp}(W) \mid [\gamma_{G-1}, \infty)$ and fix a cutoff $T = \gamma_{G-1} + \Delta_T$ ($\Delta_T > 0$). Write $g = \min(g, T) + (g - T)_+$. For any $c_{G-1}$ i.i.d. copies $g_1, \dots, g_{c_{G-1}}$, any independent non-negative random variable $X_{\mathrm{bnd}}$, and any real random variable $Y$, the Euclidean triangle inequality $\|(X + d, Y)\|_2 \le \|(X, Y)\|_2 + d$ ($d \ge 0$) gives pointwise
$$\sqrt{\left(X_{\mathrm{bnd}} + \sum_{i=1}^{c_{G-1}} g_i\right)^2 + Y^2} \le \sqrt{\left(X_{\mathrm{bnd}} + \sum_{i=1}^{c_{G-1}} \min(g_i, T)\right)^2 + Y^2} + \sum_{i=1}^{c_{G-1}} (g_i - T)_+.$$
By the memoryless property of $\mathrm{Exp}(W)$, $\mathbb{E}[(g_i - T)_+ \mid g_i \ge \gamma_{G-1}] = e^{-W \Delta_T} / W$. Thus replacing each unbounded gap by $\min(g_i, T)$ (whose probability mass $e^{-W\Delta_T}$ at $T$ is included in the discrete measure $\tilde{\nu}_{G-1}$) and adding $c_{G-1} \cdot e^{-W \Delta_T} / W$ is an exact, 100% rigorous upper bound.

### Exact Common-Grid Construction
Choosing $M_{\mathrm{step}} = 32$ so that $du = 1/32$ divides all dimensionless cutpoints $u_r \in \{0, \frac{3}{8}, \frac{7}{8}, \frac{13}{8}\}$ and $\Delta_T W = 20$:
- On each uniform dimensionless subinterval $[u_a, u_b] = [j \cdot du, (j+1) \cdot du]$ inside bin $I_r$, the exact conditional Edmundson–Madansky weights simplify without catastrophic cancellation to
  $$w_{\mathrm{left}}(j) = \frac{e^{-u_a}}{p_r} \cdot \frac{e^{-du} - 1 + du}{du}, \qquad w_{\mathrm{right}}(j) = \frac{e^{-u_a}}{p_r} \cdot \frac{1 - (1 + du)e^{-du}}{du},$$
  both strictly positive since $e^{-du} > 1 - du$ and $e^{du} > 1 + du$.
- On $[-h, h]$, the triangular vertical difference $V = Y_2 - Y_1$ with PDF $(h - |v|) / h^2$ is partitioned into $2 N_y = 64$ equal subintervals of width $h / 32$, yielding exact rational Edmundson–Madansky weights.
- Because all gap measures lie on the common lattice $\frac{1}{32 W} \mathbb{Z}_{\ge 0}$, convolving up to $L - 1 = 5$ measures requires only 1D discrete array convolutions, and since $(x, y) \mapsto \sqrt{x^2 + y^2}$ is jointly convex, integrating against $\tilde{\nu}_V$ and adding $c_{G-1} e^{-20} / W$ yields a rigorous upper bound $D^+(c, \Delta r)$ for every one of the $125 \times 8 = 1{,}000$ entries.

---

## 6. Exact Integer Verification Protocol and Results

### 6.1 Integer Scaling
Choose $S_{\mathrm{scale}} = 2^{27}$ and $P_{\mathrm{scale}} = 2^{25}$. Every gap probability is rounded upward to an integer $p_r^+ = \lceil p_r \cdot P_{\mathrm{scale}} \rceil$, every E-M edge expectation is rounded upward to an integer $D_{\mathrm{int}}[c, \Delta r] = \lceil D^+(c, \Delta r) \cdot S_{\mathrm{scale}} \rceil$, and the potential is stored as exact non-negative 64-bit integers $H_{\mathrm{int}}[s] \ge 0$ representing $h(s) = H_{\mathrm{int}}[s] / S_{\mathrm{scale}}$. The exact integer Bellman inequality verified for every $s \in \mathcal{S}_{\mathrm{sym}}$ is:
$$\sum_{g=0}^{G-1} p_g^+ \sum_{y=0}^{H-1} M_{\mathrm{int}}(s, g, y) - H \cdot P_{\mathrm{scale}} \cdot H_{\mathrm{int}}[s] \le U_{\mathrm{num}},$$
which rigorously implies $(T^+ h)(s) - h(s) \le U_{\mathrm{num}} / (H \cdot P_{\mathrm{scale}} \cdot S_{\mathrm{scale}})$.

### 6.2 Two Completely Independent Rigorous Verifiers
1. **Verifier 1 (`verify/verify_c_gmp.c`)**: Pure C + GMP (`mpz_t` / `mpq_t`) + 128-bit integer arithmetic (`__int128`), using **zero floating-point operations** in any bound calculation. Exponentials $e^{-1/M_{\mathrm{step}}}$ are enclosed via 36-term alternating Taylor series in `mpq_t` (error $< 3 \times 10^{-42}$); all fixed-point E-M weights and convolutions are rounded strictly upward at 96-bit fixed-point precision (`mpz_cdiv_q_2exp`); every $\sqrt{x^2 + y^2}$ is upper-bounded via exact integer ceiling square root (`mpz_sqrtrem` + 1).
2. **Verifier 2 (`verify/verify_python_arb.py`)**: Pure Python + `python-flint` (`arb` rigorous ball arithmetic at 40 decimal digits / ~133 bits precision) + vectorized exact `int64` Bellman verification (with explicit overflow guard $< 2^{62}$), plus an independent pure-scalar `flint.arb` re-evaluation of the worst-case state and 25 deterministic sample states. Shares **zero code** with Verifier 1.

### 6.3 Calibration, Monte Carlo Validation, and Negative Controls
- **BHH (1959) Calibration (`calibrate.py`)**: Rigorous `flint.arb` enclosure at $W = \sqrt{3}$ gives $[0.92106598, 0.92134963]$, matching the classical BHH constant $\approx 0.92116$ and $10^6$-sample Monte Carlo ($0.921525 \pm 0.000564$).
- **Certified Result (`results/`)**:
  - Canonical symmetric state count: $|\mathcal{S}_{\mathrm{sym}}| = 31{,}305{,}300$ ($|\mathcal{S}_{\mathrm{full}}| = 62{,}610{,}600$).
  - Potential range: $\min_s H_{\mathrm{int}}[s] = 0$, $\max_s H_{\mathrm{int}}[s] = 1{,}483{,}999{,}434$ ($\approx 11.0567$).
  - Both independent verifiers agree bit-for-bit on the exact 128-bit maximum residual numerator $U_{\mathrm{num}} = 30{,}461{,}943{,}335{,}205{,}903$ over denominator $H \cdot P_{\mathrm{scale}} \cdot S_{\mathrm{scale}} = 8 \cdot 2^{25} \cdot 2^{27} = 2^{55} = 36{,}028{,}797{,}018{,}963{,}968$, attained at canonical state $\mathrm{worst\_sid} = 22{,}010{,}810$, giving
    $$\beta_2 \le \frac{30{,}461{,}943{,}335{,}205{,}903}{2^{55}} = 0.845488771639303\ldots < 0.845488771640.$$
  - Pure scalar `flint.arb` spot-check across $26$ states (including $\mathrm{worst\_sid} = 22{,}010{,}810$) confirms $\max \le 0.845488611052 \le U_{\mathrm{num}} / 2^{55}$.
- **Monte Carlo End-to-End Tour Validation (`mc_validate.c`)**:
  - Infinite Poisson strip ($N = 1{,}000{,}000$ points, $W = 2.2$): constructs a valid Hamiltonian path visiting every point exactly once with empirical length per point $0.845298$ (strictly below and within $1.9 \times 10^{-4}$ of the certified bound $0.845489$).
  - Real $[0, 1]^2$ closed TSP tour ($N = 200{,}000$ i.i.d. uniform points, $204$ serpentine strips): constructs a valid single closed Hamiltonian cycle visiting all $200{,}000$ points exactly once with $L_N / \sqrt{N} = 0.848691$ (the $+0.0034$ finite-size offset matches the expected $O(1/\sqrt{N})$ serpentine strip-turnaround overhead).
- **Negative Controls (`verify/test_negative_controls.py`)**: All 7 adversarial controls—(NC1) claimed bound tightened by $1$ integer ULP ($\approx 2.78 \times 10^{-17}$), (NC2a) unsafe tail cutoff $\Delta_T = 2/W$, (NC2b) omitted tail excess in $D_{\mathrm{int}}$, (NC3) broken E-M convexity (lowered $D_{\mathrm{int}}$ entry), (NC4a) negative potential entry, (NC4b) perturbed potential violating Bellman inequality, and (NC5) non-increasing gap cutpoints—are strictly **rejected by BOTH independent verifiers**.

---

## 7. Reproducibility

Run the full verification suite from the `c12a_upper` directory:
```bash
bash verify/replay.sh
```
This verifies SHA-256 checksums in `results/SHA256SUMS`, compiles Verifier 1 and the Monte Carlo validator, executes the BHH calibration, runs BOTH independent verifiers on `results/`, validates constructed Hamiltonian tours via Monte Carlo, and runs all 7 negative controls.
