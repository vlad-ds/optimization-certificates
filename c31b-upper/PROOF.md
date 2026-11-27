# A Rigorous Upper Bound $C_{31b} \le 0.678862$ for the Four-Letter Chvátal–Sankoff Constant

## 1. Main Theorem

Let $\Sigma = \{0, 1, 2, 3\}$ be a four-letter alphabet, and let $X_n, Y_n \in \Sigma^n$ be two independent uniformly random strings of length $n$. Let $\lambda_{n,4} = \mathrm{LCS}(X_n, Y_n)$ denote the length of their longest common subsequence, and let
$$C_{31b} = \gamma_4 := \lim_{n \to \infty} \frac{\mathbb{E}[\lambda_{n,4}]}{n}$$
be the four-letter (DNA) Chvátal–Sankoff constant.

**Theorem 1.**
$$C_{31b} \le 0.678861544257 < 0.678862.$$

This improves upon the previous best upper bound $0.679701^*$ (from Lueker's automaton $M_6$ with $8{,}502{,}177$ states at $z = 0.1570$) by $0.000839$.

---

## 2. The Single-Step Mask-Closed Automaton $S^{**}_{h_x, h_y}$

### 2.1 Motivation: Overcoming the Edge Explosion of $M_h$ for $k = 4$

In Lueker's upper-bound framework [L2009, Section 3.2], the automaton $M_h$ consumes truncated *minimal match pairs* $(u' c, v' c)$ in a single macro-transition. While for a binary alphabet ($k=2$) there are only $4h - 2$ minimal match pairs per state, for $k = 4$ the two non-matching prefixes $u', v' \in (\Sigma \setminus \{c\})^*$ may both be simultaneously non-empty whenever $\mathrm{chars}(u') \cap \mathrm{chars}(v') = \emptyset$. Consequently, the average out-degree of $M_h$ explodes combinatorially: at $h = 5$ ($290{,}442$ $S_4$-orbits), $M_5$ already has $254{,}379{,}665$ distinct transitions ($409{,}634{,}897$ raw minimal match pairs, average out-degree $\approx 876$), and at $h = 6$ ($8{,}502{,}177$ $S_4$-orbits) the transition table reaches tens of billions of edges. Moreover, truncating $|u'|, |v'|$ at $h - 1$ introduces a substantial generating-function tail factor $(1 - (k-1)z)^{-1} \approx (1 - 0.47)^{-1} \approx 1.89$.

We eliminate both bottlenecks simultaneously by factoring the canonical backtracking alignment into **single-character steps** with **zero truncation** and **exact supersequence-monotonicity mask closure**. Every state in the resulting automaton $S^{**}_{h_x, h_y}$ has out-degree at most $3k = 12$ (empirically $\approx 6.19$ at $(h_x, h_y) = (7, 6)$), making asymmetric history lengths beyond $h = 6$ tractable completely in RAM with exact 128-bit integer certification.

### 2.2 Canonical Backtracking Path

For any pair of strings $(X, Y) \in \Sigma^n \times \Sigma^n$, let $L(i, j) = \mathrm{LCS}(X[1..i], Y[1..j])$ be the standard dynamic-programming table ($0 \le i, j \le n$):
$$L(i, 0) = L(0, j) = 0, \qquad L(i, j) = \begin{cases} L(i-1, j-1) + 1 & \text{if } X[i] = Y[j], \\ \max(L(i-1, j), L(i, j-1)) & \text{otherwise.} \end{cases}$$

Define the **canonical UP-first backtracking path** from $(n, n)$ to $(0, 0)$ by repeatedly applying the first matching rule at $(i, j)$:
1. **(UP)** If $i > 0$ and $L(i, j) = L(i-1, j)$, step to $(i-1, j)$.
2. **(LEFT)** Else if $j > 0$ and $L(i, j) = L(i, j-1)$, step to $(i, j-1)$.
3. **(DIAG)** Otherwise, $i > 0$, $j > 0$, $L(i, j) = L(i-1, j) + 1 = L(i, j-1) + 1$, which necessarily implies $X[i] = Y[j]$ and $L(i, j) = L(i-1, j-1) + 1$; step to $(i-1, j-1)$.

Reversing this path yields a unique forward sequence of **DOWN** steps $(i, j) \to (i+1, j)$ (reading 1 character of $X$), **RIGHT** steps $(i, j) \to (i, j+1)$ (reading 1 character of $Y$), and **DIAG** steps $(i, j) \to (i+1, j+1)$ (reading 1 matched character $c$ in both $X$ and $Y$).

**Lemma 1 (Phase Structure and Exact Disjointness Between Consecutive Matches).**
Along the forward canonical path from $(0, 0)$ to the $m$-th (final) DIAG match $(i_m, j_m)$:
1. Every step between two consecutive DIAG matches $(i_{r-1}, j_{r-1})$ and $(i_r, j_r)$ (or from $(0, 0)$ to $(i_1, j_1)$) consists of $b \ge 0$ RIGHT steps followed by $a \ge 0$ DOWN steps, followed by the DIAG step $(c, c)$. In particular, no RIGHT step can immediately follow a DOWN step.
2. Let $L_0 = L(i_{r-1}, j_{r-1})$. At every intermediate cell $(i, j)$ between $(i_{r-1}, j_{r-1})$ and $(i_r - 1, j_r - 1)$, $L(i, j) = L_0$ is constant.
3. Let $v'$ be the letters appended during the RIGHT phase and $u'$ the letters appended during the DOWN phase. Then $\mathrm{chars}(u') \cap \mathrm{chars}(v') = \emptyset$, and $c \notin \mathrm{chars}(u') \cup \mathrm{chars}(v')$.
4. **(Supersequence Monotonicity)** Suppose at some cell $(i, j)$ in the segment (where $L(i, j) = L_0$), appending a letter $d \in \Sigma$ to $X$ satisfies $L(X[1..i]\,d,\; Y[1..j]) \ge L_0 + 1$. Then for every subsequent cell $(i', j') \ge (i, j)$ in the same segment before the next DIAG match, $X[1..i']\,d$ is a supersequence of $X[1..i]\,d$ and $Y[1..j']$ is a supersequence of $Y[1..j]$, so
   $$L(X[1..i']\,d,\; Y[1..j']) \ge L_0 + 1.$$
   Consequently, $d$ can **never** occur as a future DOWN step nor as the next DIAG match letter $c$.
5. Symmetrically, if at some cell $(i, j)$ in the segment $L(X[1..i],\; Y[1..j]\,d) \ge L_0 + 1$, then $L(X[1..i'],\; Y[1..j']\,d) \ge L_0 + 1$ for all $(i', j') \ge (i, j)$ in the segment; hence $d$ can **never** occur as a future RIGHT step nor as the next DIAG match letter $c$.

*Proof.*
(1) If a RIGHT step $(i, j) \to (i, j+1)$ followed a DOWN step $(i-1, j) \to (i, j)$, then $L(i, j+1) = L(i, j) = L(i-1, j) \le L(i-1, j+1) \le L(i, j+1)$, forcing $L(i-1, j+1) = L(i, j+1)$. Thus UP backtracking would have taken priority over LEFT at $(i, j+1)$, contradiction.
(2) Immediate because neither DOWN nor RIGHT changes $L$.
(3) If $d \in \mathrm{chars}(u') \cap \mathrm{chars}(v')$, matching $d$ yields $L(i_r - 1, j_r - 1) \ge L_0 + 1$, contradicting (2). If $c \in \mathrm{chars}(u')$, then $L(i_r - 1, j_r) \ge L_0 + 1 = L(i_r, j_r)$, contradicting that $(i_r, j_r)$ is a canonical DIAG step; similarly $c \notin \mathrm{chars}(v')$.
(4)–(5) Immediate from the monotonicity of $\mathrm{LCS}$ with respect to subsequences, since any future DOWN step with $d$ requires $L(X[1..i']\,d, Y[1..j']) = L_0$, any future RIGHT step with $d$ requires $L(X[1..i'], Y[1..j']\,d) = L_0$, and a DIAG match with $c$ requires both $L(X[1..i']\,c, Y[1..j']) = L_0$ and $L(X[1..i'], Y[1..j']\,c) = L_0$. $\square$

### 2.3 Definition of the Automaton $S^{**}_{h_x, h_y}$

Fix history lengths $h_x, h_y \ge 2$ and alphabet $\Sigma = \{0, 1, 2, 3\}$ plus a padding sentinel $\bot$ (matching no letter). A state is a tuple
$$q = (x, y, dx, dy, V_{\mathrm{forb}}, U_{\mathrm{forb}})$$
where:
- $x \in (\Sigma \cup \{\bot\})^{h_x}$ and $y \in (\Sigma \cup \{\bot\})^{h_y}$ record the last $h_x$ characters of $X$ and last $h_y$ characters of $Y$ (left-padded with $\bot$ initially);
- $dx \in \{0, 1\}^{h_x}$ and $dy \in \{0, 1\}^{h_y}$ encode relative boundary values $D_{\mathrm{col}}[r] \le 0$ ($0 \le r \le h_x$, with $D_{\mathrm{col}}[h_x] = 0$ and $D_{\mathrm{col}}[r-1] = D_{\mathrm{col}}[r] - dx_r$) and $D_{\mathrm{row}}[s] \le 0$ ($0 \le s \le h_y$, with $D_{\mathrm{row}}[h_y] = 0$ and $D_{\mathrm{row}}[s-1] = D_{\mathrm{row}}[s] - dy_s$);
- $V_{\mathrm{forb}} \subseteq \Sigma$ is a subset of letters proven forbidden for all remaining DOWN and DIAG steps in the current inter-match segment;
- $U_{\mathrm{forb}} \subseteq \Sigma$ is empty ($U_{\mathrm{forb}} = \emptyset$) during the RIGHT phase and non-empty during the DOWN phase, containing letters proven forbidden for the next DIAG match.

The initial state is $q_0 = (\bot^{h_x}, \bot^{h_y}, 0^{h_x}, 0^{h_y}, \emptyset, \emptyset)$.

Given any state $q$ and any letter $d \in \Sigma$, define the lower-bound single-row and single-column DP extensions $\mathrm{row}_d[0..h_y]$ and $\mathrm{col}_d[0..h_x]$ by:
$$\mathrm{row}_d[0] = D_{\mathrm{row}}[0], \qquad \mathrm{row}_d[s] = \begin{cases} D_{\mathrm{row}}[s-1] + 1 & \text{if } y_s = d \neq \bot, \\ \max(D_{\mathrm{row}}[s], \mathrm{row}_d[s-1]) & \text{otherwise,} \end{cases}$$
$$\mathrm{col}_d[0] = D_{\mathrm{col}}[0], \qquad \mathrm{col}_d[r] = \begin{cases} D_{\mathrm{col}}[r-1] + 1 & \text{if } x_r = d \neq \bot, \\ \max(D_{\mathrm{col}}[r], \mathrm{col}_d[r-1]) & \text{otherwise.} \end{cases}$$
Let $R_{\mathrm{forb}}(q) = \{d \in \Sigma : \mathrm{row}_d[h_y] \ge 1\}$ and $C_{\mathrm{forb}}(q) = \{d \in \Sigma : \mathrm{col}_d[h_x] \ge 1\}$, and write $V_{\mathrm{eff}} = V_{\mathrm{forb}} \cup R_{\mathrm{forb}}(q)$.

**Mask-closure filter $\mathrm{close}(q')$:** Given a candidate next state $q' = (x', y', dx', dy', V', U')$, set $V'' = V' \cup R_{\mathrm{forb}}(q')$, set $U'' = U' \cup C_{\mathrm{forb}}(q')$ if $U' \neq \emptyset$ (else $U'' = \emptyset$), and **reject** $q'$ if $V'' \cup U'' \cup C_{\mathrm{forb}}(q') = \Sigma$ (since no letter remains available for the next DIAG match).

From state $q$, the outgoing transitions are:
1. **DOWN($d$)** ($d \in \Sigma$, type $B$, weight $z$): allowed if $d \notin V_{\mathrm{eff}}$ and $\mathrm{row}_d[h_y] = 0$. Shifts $x \leftarrow (x_2, \dots, x_{h_x}, d)$, $dx \leftarrow (dx_2, \dots, dx_{h_x}, 0)$, $dy_s \leftarrow \mathrm{row}_d[s] - \mathrm{row}_d[s-1]$, $V' = V_{\mathrm{eff}}$, $U' = U_{\mathrm{forb}} \cup C_{\mathrm{forb}}(q) \cup \{d\}$, and applies $\mathrm{close}(\cdot)$.
2. **RIGHT($d$)** ($d \in \Sigma$, type $B$, weight $z$): allowed if $U_{\mathrm{forb}} = \emptyset$, $\mathrm{col}_d[h_x] = 0$, and (when $x_{h_x} \neq \bot$, i.e. $i > 0$) $\mathrm{col}_d[h_x - 1] < 0$. Shifts $y \leftarrow (y_2, \dots, y_{h_y}, d)$, $dy \leftarrow (dy_2, \dots, dy_{h_y}, 0)$, $dx_r \leftarrow \mathrm{col}_d[r] - \mathrm{col}_d[r-1]$, $V' = V_{\mathrm{eff}} \cup \{d\}$, $U' = \emptyset$, and applies $\mathrm{close}(\cdot)$.
3. **DIAG($c$)** ($c \in \Sigma$, type $C$, weight $z^2 / \lambda$): allowed if $c \notin V_{\mathrm{eff}} \cup U_{\mathrm{forb}} \cup C_{\mathrm{forb}}(q)$, $\mathrm{row}_c[h_y] = 0$, and $\mathrm{col}_c[h_x] = 0$. Shifts $x \leftarrow (x_2, \dots, x_{h_x}, c)$, $y \leftarrow (y_2, \dots, y_{h_y}, c)$, $dx \leftarrow (\mathrm{col}_c[2]-\mathrm{col}_c[1], \dots, \mathrm{col}_c[h_x]-\mathrm{col}_c[h_x-1], 1)$, $dy \leftarrow (\mathrm{row}_c[2]-\mathrm{row}_c[1], \dots, \mathrm{row}_c[h_y]-\mathrm{row}_c[h_y-1], 1)$, $V' = \emptyset$, $U' = \emptyset$, and applies $\mathrm{close}(\cdot)$.

**Theorem 2 (Covering Invariant of $S^{**}_{h_x, h_y}$).**
For every pair $(X, Y) \in \Sigma^n \times \Sigma^n$ with $\mathrm{LCS}(X, Y) = m \ge 1$, let $(i_m, j_m)$ be its final canonical DIAG match. Starting at $q_0$, the forward canonical path from $(0, 0)$ to $(i_m, j_m)$ is **accepted** by $S^{**}_{h_x, h_y}$, and at every cell $(i, j)$ along this path the automaton state $q = (x, y, dx, dy, V_{\mathrm{forb}}, U_{\mathrm{forb}})$ satisfies:
- $x$ and $y$ equal the last $h_x$ chars of $X[1..i]$ and last $h_y$ chars of $Y[1..j]$ (padded with $\bot$ for indices $\le 0$);
- $D_{\mathrm{col}}[r] \le L(i - h_x + r, j) - L(i, j)$ for all $0 \le r \le h_x$ (with $L(a, b) := 0$ for $a \le 0$ or $b \le 0$);
- $D_{\mathrm{row}}[s] \le L(i, j - h_y + s) - L(i, j)$ for all $0 \le s \le h_y$;
- Every $d \in V_{\mathrm{forb}}$ is forbidden for all remaining DOWN and DIAG steps in the current segment;
- $U_{\mathrm{forb}} = \emptyset$ during the RIGHT phase, and every $d \in U_{\mathrm{forb}}$ is forbidden for the next DIAG match.

*Proof.*
By induction on the step index. At $(0, 0)$, $D_{\mathrm{col}} \equiv 0 = L(\cdot, 0)$ and $D_{\mathrm{row}} \equiv 0 = L(0, \cdot)$, and $V_{\mathrm{forb}} = U_{\mathrm{forb}} = \emptyset$.

At any step $(i, j)$ satisfying the invariant, since $D_{\mathrm{row}}[0] \le L(i, j-h_y) - L(i, j) \le L(i+1, j-h_y) - L(i, j)$ and the LCS recurrence is monotone in all inputs, induction on $s = 1, \dots, h_y$ yields $\mathrm{row}_d[s] \le L(X[1..i]\,d,\; Y[1..j-h_y+s]) - L(i, j)$ for every $d \in \Sigma$. Symmetrically, $\mathrm{col}_d[r] \le L(X[1..i-h_x+r],\; Y[1..j]\,d) - L(i, j)$ for every $d \in \Sigma$.

- If $\mathrm{row}_d[h_y] \ge 1$, then $L(X[1..i]\,d, Y[1..j]) \ge L(i, j) + 1$, so by Lemma 1(4) adding $d$ to $V_{\mathrm{forb}}$ preserves the invariant.
- If $\mathrm{col}_d[h_x] \ge 1$, then $L(X[1..i], Y[1..j]\,d) \ge L(i, j) + 1$, so by Lemma 1(5) adding $d$ to $U_{\mathrm{forb}}$ (once in the DOWN phase) preserves the invariant, and $d$ cannot be the next DIAG match.
- On a true canonical DOWN($d$) step: $L(i+1, j) = L(i, j)$, so $0 = D_{\mathrm{row}}[h_y] \le \mathrm{row}_d[h_y] \le L(i+1, j) - L(i, j) = 0 \implies \mathrm{row}_d[h_y] = 0$, and $d \notin V_{\mathrm{eff}}$ by invariant; hence DOWN($d$) is accepted and preserves the boundary inequalities.
- On a true canonical RIGHT($d$) step: $L(i, j+1) = L(i, j)$, so $\mathrm{col}_d[h_x] = 0$; when $i > 0$ ($x_{h_x} \neq \bot$), UP did not take priority at $(i, j+1)$, so $L(i-1, j+1) = L(i, j+1) - 1$, giving $\mathrm{col}_d[h_x - 1] \le -1 < 0$; hence RIGHT($d$) is accepted and preserves the invariant.
- On a true canonical DIAG($c$) step: $L(i+1, j+1) = L(i, j) + 1$ and $L(i+1, j) = L(i, j+1) = L(i, j)$, so $\mathrm{row}_c[h_y] = \mathrm{col}_c[h_x] = 0$ and $c \notin V_{\mathrm{eff}} \cup U_{\mathrm{forb}} \cup C_{\mathrm{forb}}(q)$; subtracting $1$ from the new corner $(h_x+1, h_y+1)$ preserves the relative boundary lower bounds.
- Finally, because the path ends at $(i_m, j_m)$ (a DIAG match), every intermediate state along the path has at least one future DIAG match letter $c^* \notin V'' \cup U'' \cup C_{\mathrm{forb}}(q')$, so $\mathrm{close}(q')$ never rejects any intermediate state on the path. Moreover, at the final DIAG match $(i_m, j_m)$ itself, the DIAG transition resets $V' = U' = \emptyset$ and sets $dx_{h_x} = dy_{h_y} = 1$, forcing $D_{\mathrm{row}}[s] \le -1$ for all $s < h_y$ and $D_{\mathrm{col}}[r] \le -1$ for all $r < h_x$; hence $\mathrm{row}_d[h_y] \le 0$ and $\mathrm{col}_d[h_x] \le 0$ for every $d \in \Sigma$, so $R_{\mathrm{forb}}(q') = C_{\mathrm{forb}}(q') = \emptyset$ and $V'' \cup U'' \cup C_{\mathrm{forb}}(q') = \emptyset \neq \Sigma$, ensuring $\mathrm{close}(q')$ never rejects $(i_m, j_m)$. $\square$

---

## 3. Exact $S_4$ Alphabet-Permutation Quotient Lumping Lemma

Let $G = S_4$ be the symmetric group of all $24$ permutations of $\Sigma = \{0, 1, 2, 3\}$ (fixing $\bot$). For $\pi \in S_4$, define the action $\pi \cdot q = (\pi(x), \pi(y), dx, dy, \pi(V_{\mathrm{forb}}), \pi(U_{\mathrm{forb}}))$.

**Lemma 2 (Exact $S_4$ Equivariance and Lumping).**
Let $\mathcal{Q}$ be the full reachable state space of $S^{**}_{h_x, h_y}$ and $\overline{\mathcal{Q}} = \mathcal{Q} / S_4$ the set of $S_4$-orbits, represented by canonicalizing letters in order of first appearance (scanning $x$ right-to-left, then $y$ right-to-left, then $V_{\mathrm{forb}}$, then $U_{\mathrm{forb}}$). Let $B, C$ be the non-match and match adjacency matrices on $\mathcal{Q}$, and let $\overline{B}, \overline{C}$ be the induced quotient matrices on $\overline{\mathcal{Q}}$ where $(\overline{B})_{[q], [q']}$ counts the transitions from $q$ into the orbit $[q']$ (and identically for $\overline{C}$). Then:
1. Every transition rule of $S^{**}_{h_x, h_y}$ depends only on character equalities ($y_s = d$, $x_r = d$) and set membership ($d \in V_{\mathrm{forb}}$, $d \in U_{\mathrm{forb}}$). Therefore, for every $\pi \in S_4$, $q \xrightarrow{\tau(d)} q'$ is an accepted transition of type $\tau \in \{\mathrm{DOWN}, \mathrm{RIGHT}, \mathrm{DIAG}\}$ if and only if $\pi \cdot q \xrightarrow{\tau(\pi(d))} \pi \cdot q'$ is an accepted transition of the same type $\tau$.
2. Consequently, for every state $q \in \mathcal{Q}$, every $\pi \in S_4$, and every orbit $O \in \overline{\mathcal{Q}}$,
   $$\sum_{q' \in O} B_{q, q'} = \sum_{q' \in O} B_{\pi \cdot q, q'}, \qquad \sum_{q' \in O} C_{q, q'} = \sum_{q' \in O} C_{\pi \cdot q, q'}.$$
3. Therefore, if a strictly positive vector $\bar{v} \in \mathbb{R}_{>0}^{\overline{\mathcal{Q}}}$ satisfies
   $$(z \overline{B} + \tfrac{z^2}{\lambda} \overline{C}) \bar{v} \le \bar{v}$$
   component-wise on $\overline{\mathcal{Q}}$, then its orbit-constant lift $v_q := \bar{v}_{[q]} > 0$ satisfies
   $$(z B + \tfrac{z^2}{\lambda} C) v \le v$$
   identically at every state $q \in \mathcal{Q}$ of the unquotiented automaton.

*Proof.*
Immediate from (1)–(2): for any $q \in \mathcal{Q}$,
$$\big((z B + \tfrac{z^2}{\lambda} C) v\big)_q = \sum_{O \in \overline{\mathcal{Q}}} \bar{v}_O \left(z \sum_{q' \in O} B_{q, q'} + \frac{z^2}{\lambda} \sum_{q' \in O} C_{q, q'}\right) = \big((z \overline{B} + \tfrac{z^2}{\lambda} \overline{C}) \bar{v}\big)_{[q]} \le \bar{v}_{[q]} = v_q.$$
(Note that the canonical UP-first tie-breaking rule is *not* symmetric under swapping $X \leftrightarrow Y$, so we quotient strictly by $S_4$ and do not impose $Z_2$ string-swap symmetry.) $\square$

> **Remark (Unconditional Orbit-Minimum Lift).** Even without proving orbit-invariance of a specific representative selector $\mathrm{canon}: \mathcal{Q} \to \mathcal{Q}$ (provided only that $\mathrm{canon}(q) \in S_4 \cdot q$ for all $q$), the spectral conclusion of Theorem 3 holds unconditionally: let $R \subseteq \mathcal{Q}$ be the BFS closure of $q_0$ under the compressed transitions $u \mapsto \mathrm{canon}(t)$, on which the verifiers check the matrix inequality at every $u \in R$. By induction on path length via $S_4$-equivariance (Lemma 2(1)), $S(q) := R \cap (S_4 \cdot q)$ is non-empty for every reachable $q \in \mathcal{Q}$. Defining $v_q := \min_{u \in S(q)} V_u \ge v_{\min} > 0$, any $u^* \in S(q)$ attaining $V_{u^*} = v_q$ satisfies $q = \pi \cdot u^*$ for some $\pi \in S_4$, and each outgoing transition $q \to q'$ corresponds to $u^* \to t'$ with $\mathrm{canon}(t') \in S(q')$, giving $v_{q'} \le V_{\mathrm{canon}(t')}$ and hence $(M v)_q \le (M_{\mathrm{quot}} V)_{u^*} \le V_{u^*} = v_q$. In addition, exhaustive checks on $S^{**}_{2,2}$ ($N=247$) and $S^{**}_{3,3}$ ($N=4{,}060$) and on the $5{,}000$-state sample of $S^{**}_{7,6}$ find zero orbit splits ($\mathrm{canon}(\pi \cdot q) = \mathrm{canon}(q)$ for all $\pi \in S_4$).

---

## 4. Spectral Upper Bound on $C_{31b}$

**Theorem 3 (Transfer-Matrix Upper Bound).**
Suppose $z \in (0, 1/4)$, $\lambda \in (0, 1)$, and $\bar{v} \in \mathbb{R}_{>0}^{\overline{\mathcal{Q}}}$ satisfies
$$\big(z \overline{B} + \tfrac{z^2}{\lambda} \overline{C}\big) \bar{v} \le \bar{v}$$
at every reachable canonical orbit (including the start orbit $[q_0]$). Then
$$C_{31b} \le \frac{2 \log(4 z)}{\log \lambda}.$$

*Proof.*
By Lemma 2, the lifted vector $v_q = \bar{v}_{[q]} \ge v_{\min} > 0$ satisfies $M v \le v$ on the full automaton $\mathcal{Q}$, where $M := z B + \lambda^{-1} z^2 C \ge 0$. By induction, $M^\ell v \le v$ for every integer $\ell \ge 0$.

Fix $n \ge 1$ and $1 \le m \le n$. Every pair $(X, Y) \in \Sigma^n \times \Sigma^n$ with $\mathrm{LCS}(X, Y) = m$ has a unique final canonical DIAG match $(i_m, j_m)$ ($m \le i_m, j_m \le n$), preceded by a unique forward canonical path of $m$ DIAG steps and $(i_m + j_m - 2m)$ non-match steps — total length $\ell = i_m + j_m - m \in [m, 2n - m]$ — which by Theorem 2 is accepted by $S^{**}_{h_x, h_y}$ starting at $q_0$. Distinct prefixes $(X[1..i_m], Y[1..j_m])$ have distinct canonical paths, and each prefix extends to at most $4^{2n - i_m - j_m}$ pairs in $\Sigma^n \times \Sigma^n$. Since $4z < 1$ and $i_m + j_m \le 2n$, we have $(4z)^{-(i_m + j_m)} \le (4z)^{-2n}$. Hence:
$$\Pr[\mathrm{LCS}(X_n, Y_n) = m] \le \sum_{i_m = m}^{n} \sum_{j_m = m}^{n} \frac{\#\{\text{prefixes to } (i_m, j_m)\}}{4^{i_m + j_m}} \le \frac{\lambda^m}{(4z)^{2n}} \sum_{\ell = m}^{2n - m} \sum_{\substack{\text{accepted path } \pi \\ |\pi| = \ell,\; m \text{ DIAG}}} z^{i_m + j_m} \lambda^{-m}.$$
Because every accepted path of length $\ell$ from $q_0$ with $m$ DIAG steps contributes $z^{i_m + j_m} \lambda^{-m} v_{\mathrm{end}(\pi)} \ge z^{i_m + j_m} \lambda^{-m} v_{\min}$ to $(M^\ell v)_{q_0} \le v_{q_0}$, we obtain
$$\Pr[\mathrm{LCS}(X_n, Y_n) = m] \le (2n + 1) \frac{v_{q_0}}{v_{\min}} \cdot \frac{\lambda^m}{(4z)^{2n}}.$$
For any $\alpha > \frac{2 \log(4z)}{\log \lambda}$, since $\log \lambda < 0$ we have $\lambda^\alpha / (4z)^2 < 1$, so summing over $m \ge \alpha n$ gives $\Pr[\mathrm{LCS}(X_n, Y_n) \ge \alpha n] \to 0$ exponentially as $n \to \infty$. Because $\mathrm{LCS}(X_n, Y_n) \le n$, it follows that $C_{31b} = \lim_{n \to \infty} \mathbb{E}[\mathrm{LCS}(X_n, Y_n)] / n \le \alpha$ for all $\alpha > 2 \log(4z) / \log \lambda$. $\square$

---

## 5. Exact Calibration

Before certifying $S^{**}_{7,6}$, our independent implementation of Lueker's automaton $M_h$ (`src/calibrate_mh.cpp`, recorded in `results/calibration_log.txt`) reproduces every benchmark in the literature:

### 5.1 Lueker (2009) Table II ($k = 2$)

| $h$ | Non-padded orbits (Expected) | $z$ | Computed $\lambda$ | Lueker $\lambda$ | Bound $\le$ | Lueker bound |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 7 (7) | 0.2118 | 0.131204211497 | 0.131204211 | 0.845855 | 0.845855 |
| 3 | 98 (98) | 0.2422 | 0.177752610443 | 0.177752610 | 0.839250 | 0.839250 |
| 4 | 1,020 (1,020) | 0.2642 | 0.217017510099 | 0.217017510 | 0.835072 | 0.835072 |
| 5 | 10,160 (10,160) | 0.2828 | 0.254100606060 | 0.254100606 | 0.831909 | 0.831910 |
| 6 | 89,960 (89,960) | 0.2980 | 0.287155608669 | 0.287155609 | 0.829529 | 0.829530 |

### 5.2 Exact $S_4$ Quotient vs. Unquotiented Equivalence ($k = 4$)

| Automaton | $z$ | $S_4$-quotient orbits | Unquotiented states | Reduction | $|\lambda_{\text{quot}} - \lambda_{\text{unquot}}|$ |
|---|---:|---:|---:|---:|---:|
| $M_2$ ($k=4$) | 0.1400 | 10 | 148 | $14.80\times$ | $0.00 \times 10^{0}$ |
| $M_3$ ($k=4$) | 0.1480 | 309 | 6,208 | $20.09\times$ | $8.33 \times 10^{-17}$ |
| $M_4$ ($k=4$) | 0.1530 | 9,427 | 213,880 | $22.69\times$ | $5.55 \times 10^{-17}$ |

### 5.3 Four-Letter Calibration Against [J2026a] ($k = 4$)

| Automaton | Non-padded orbits | Expected [J2026a] | $z$ | Computed $\lambda$ | Bound $\le$ (Expected) |
|---|---:|---:|---:|---:|---:|
| $M_5$ ($k=4$) | **290,442** | 290,442 | 0.1496 | 0.222621806946 | **0.683622** ($\le 0.683622$) |
| $M_6$ ($k=4$) | **8,502,177** | 8,502,177 | — | (exact BFS state-count match) | — |

---

## 6. Certified World-Record Computation and Dual Independent Verification

### 6.1 Progression of $S^{**}_{h_x, h_y}$ Bounds for $k = 4$

| Automaton | Total orbits $N$ | Non-padded orbits | Transitions | $z = P_Z / Q_Z$ | Certified $\lambda = P_L / Q_L$ | Certified $C_{31b} \le$ |
|---|---:|---:|---:|---:|---:|---:|
| $S^{**}_{3,3}$ | 4,060 | — | — | $37/250$ | $0.2228773872$ | $0.698471$ |
| $S^{**}_{5,5}$ | 2,079,163 | 1,869,459 | 12,498,419 | $3/20$ | $224537179/10^9$ | $0.683968$ |
| $S^{**}_{6,6}$ | 53,384,569 | 48,935,466 | 326,618,126 | $39/250$ | $249965064/10^9$ | $0.680314$ |
| **$S^{**}_{7,6}$** | **282,744,268** | **261,585,638** | **1,751,235,917** | **$79/500$** | **$258756234/10^9$** | **$0.678862$** |

### 6.2 Exact Integer Certificate for $S^{**}_{7,6}$

The witness vector $V \in \mathbb{Z}_{>0}^{N}$ (stored in ascending canonical 64-bit state-key order as `results/s2_7_6_witness.u32`, $N = 282{,}744{,}268$ entries, $V_u \in [7{,}895{,}899,\; 1{,}073{,}741{,}824]$) with rational parameters
$$z = \frac{P_Z}{Q_Z} = \frac{79}{500} = 0.158, \qquad \lambda = \frac{P_L}{Q_L} = \frac{258{,}756{,}234}{10^9} = 0.258756234$$
satisfies the **exact integer inequality** (with zero floating-point arithmetic):
$$(P_Z Q_Z P_L) \sum_{t \in B(u)} V_t + (P_Z^2 Q_L) \sum_{t \in C(u)} V_t \le (Q_Z^2 P_L) V_u \qquad \forall u \in \{0, 1, \dots, 282{,}744{,}267\}.$$
Every intermediate quantity is bounded by $12 \cdot 2^{30} \cdot 500^2 \cdot 10^9 < 2^{86} \ll 2^{127}$, so 128-bit signed integer arithmetic is completely overflow-free and exact.

### 6.3 Two Completely Independent Verifiers

The certificate was verified end-to-end by two independent implementations sharing zero code with each other or with the solver:

1. **Verifier 1 (`verify/verifier1_fe.c` — Pure C11, IEEE-754 `fesetround(FE_UPWARD)` / `FE_DOWNWARD`):**
   - Independently rebuilds all $N = 282{,}744{,}268$ canonical states ($261{,}585{,}638$ non-padded) and $1{,}751{,}235{,}917$ transitions from scratch via explicit DP extensions, sorts canonical keys independently of traversal order, verifies witness length and strict positivity $V_u \ge 1$.
   - Self-tests hardware directed rounding (`FE_UPWARD` and `FE_DOWNWARD`) inside every worker thread.
   - Verifies $z_{\uparrow} \sum_{B(u)} V_t + (z_{\uparrow}^2 / \lambda_{\downarrow}) \sum_{C(u)} V_t \le V_u$ at every single state with `0` violations (`max_ratio_up = 0.999999999328 <= 1.0`, `min_ratio_dn_nopad = 0.999999871481`), certifying outward $C_{31b} \le 0.678861544256 < 0.678862$.

2. **Verifier 2 (`verify/verifier2_exact.cpp` + `verify/verifier2_arb.py` — Exact `__int128` + Python `flint.arb` & `mpmath.iv`):**
   - Runs a $100{,}000$-pair random string covering audit ($1{,}888{,}947$ canonical LCS matches, `0` rejections).
   - Independently rebuilds all $N = 282{,}744{,}268$ states and $1{,}751{,}235{,}917$ transitions and checks the exact 128-bit integer inequality at every state with `0` violations, establishing the exact spectral bracket
     $$\lambda \in \left[\frac{258{,}756{,}197}{10^9},\; \frac{258{,}756{,}234}{10^9}\right].$$
   - Pure-Python reference (`verify/verifier2_arb.py`) independently re-derives transitions on $5{,}000$ sampled states of $S^{**}_{7,6}$ ($30{,}781$ transitions) with `0` mismatches, verifies $S^{**}_{3,3}$ exhaustively in exact `fractions.Fraction`, and evaluates the final transcendental bound in two independent rigorous interval libraries:
     - **`python-flint` Arb (256-bit):** $C_{31b} \in [0.67886154425612590514,\; 0.67886154425612590514]$
     - **`mpmath.iv` (80 decimal digits):** $C_{31b} \in [0.67886154425612590513955\dots,\; 0.67886154425612590513955\dots]$
     - Spectral lower limit of $S^{**}_{7,6}$ at $z = 79/500$: $\ge 0.678861472451$.

### 6.4 Negative Controls

All 17 negative-control tests (`verify/negative_controls.py`, logged in `results/negative_controls.log`) were rejected by both verifiers:
- Tighter invalid bound claims (`0.678861` on $S^{**}_{7,6}$; `0.683967` on $S^{**}_{5,5}$)
- $\lambda$ set $10^{-9}$ below the certified spectral radius lower bound
- Single corrupted witness entry ($V_{1000}$ reduced)
- Single zero witness entry ($V_0 = 0$)
- Corrupted transition edge (injected spurious DIAG transition)
- Out-of-domain parameters ($z = 1/4$ and $\lambda = 1$)
- Truncated witness file (wrong byte length)

---

## 7. Reproducibility

Run the complete verification pipeline (checksums, calibration, both independent verifiers on $S^{**}_{7,6}$, Python Arb/mpmath.iv cross-check, and all 17 negative controls) with:

```bash
bash verify/replay.sh
```

To regenerate the witness from scratch (4 threads, $\le 16.3$ GB peak RAM, $\approx 10.4$ minutes on Apple Silicon):

```bash
clang++ -O3 -std=c++20 -pthread src/solver_s2.cpp -o src/solver_s2
./src/solver_s2 7 6 29 79 500 results/s2_7_6
```

## References

- [L2009] G. S. Lueker, *Improved bounds on the average length of longest common subsequences*, Journal of the ACM 56(3), Article 17 (2009), 1–38.
- [DP1995] V. Dančík and M. Paterson, *Upper bounds for the expected length of a longest common subsequence of two binary sequences*, Random Structures & Algorithms 6(4) (1995), 449–458.
- [J2026a] L. Jack, *Upper bounds on the Chvátal–Sankoff constants for alphabets of size 3 to 15* (2026).
