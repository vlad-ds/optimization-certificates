# First-Principles Proof of $\kappa \ge \frac{901}{2000} = 0.4505$ for Korenblum's Constant ($C_{68}$)

## 1. Problem Statement and Main Theorem

Let $\mathbb{D} := \{z \in \mathbb{C} : |z| < 1\}$ be the open unit disk. The Bergman space $\mathcal{A}^2(\mathbb{D})$ consists of all holomorphic functions $f : \mathbb{D} \to \mathbb{C}$ with finite norm
$$\|f\|_2 := \left( \frac{1}{\pi} \int_{\mathbb{D}} |f(z)|^2 \, dA(z) \right)^{1/2} < \infty,$$
where $dA$ is two-dimensional Lebesgue measure. Writing $f(z) = \sum_{k=0}^{\infty} a_k z^k$, Parseval's identity on the circle $C_r := \{z \in \mathbb{C} : |z| = r\}$ gives
$$M_2(r, f)^2 := \frac{1}{2\pi} \int_0^{2\pi} |f(r e^{i\theta})|^2 \, d\theta = \sum_{k=0}^{\infty} |a_k|^2 r^{2k} = \sum_{k=0}^{\infty} |a_k|^2 t^k \qquad (t = r^2 \in [0, 1)),$$
and integrating in polar coordinates ($dA = r \, dr \, d\theta = \frac{1}{2} \, dt \, d\theta$) yields
$$\|f\|_2^2 = \int_0^1 M_2(\sqrt{t}, f)^2 \, dt = \sum_{k=0}^{\infty} \frac{|a_k|^2}{k+1}.$$

For $c \in (0, 1)$, let $A(c, 1) := \{z \in \mathbb{C} : c < |z| < 1\}$. Korenblum's constant $\kappa = C_{68} \in (0, 1)$ is the supremum of all $c \in (0, 1)$ such that whenever $f, g \in \mathcal{A}^2(\mathbb{D})$ satisfy
$$|f(z)| \le |g(z)| \qquad \text{for all } z \in A(c, 1),$$
it follows that $\|f\|_2 \le \|g\|_2$.

**Theorem 1 (Main Result).**
$$\kappa \ge \frac{901}{2000} = 0.4505.$$

Every analytic ingredient in the proof is established below from elementary complex analysis, hyperbolic geometry in the Minkowski hyperboloid and Klein disk models, and Jensen's inequality, with zero unproved external lemmas. All finite-precision arithmetic steps in the accompanying certificate `certificates/record_0.4505.json` are independently verified by two zero-code-sharing rigorous interval checkers:
- **Verifier A (`verify_arb.py`)**: Python with `python-flint` (`flint.arb`) at 256-bit ball arithmetic.
- **Verifier B (`verify_mpfr.c`)**: Pure C99 with GMP + MPFR at 320-bit directed-rounding `[lo, hi]` interval arithmetic.

---

## 2. Möbius Reduction and Case Split at the Origin

Let $f, g \in \mathcal{A}^2(\mathbb{D})$ satisfy $|f(z)| \le |g(z)|$ on $A(c, 1)$. If $g \equiv 0$, then $f \equiv 0$ and $\|f\|_2 = \|g\|_2$. Assume $g \not\equiv 0$. On $A(c, 1)$, every zero of $g$ is also a zero of $f$ of at least the same multiplicity, so $\varphi := f/g$ has removable singularities and extends to a holomorphic function $\varphi : A(c, 1) \to \overline{\mathbb{D}}$ with $|\varphi(z)| \le 1$. If $|\varphi(z_0)| = 1$ at some $z_0 \in A(c, 1)$, then by the maximum modulus principle $\varphi$ is unimodular constant, so $\|f\|_2 = \|g\|_2$. Hence we may assume $|\varphi(z)| < 1$ on $A(c, 1)$.

**Lemma 2.1 (Global Möbius Invariance Identity).** For any constant $\alpha \in \mathbb{D}$, define holomorphic functions on $\mathbb{D}$:
$$u(z) := f(z) - \alpha g(z), \qquad v(z) := g(z) - \bar{\alpha} f(z).$$
Then for every $z \in \mathbb{D}$,
$$|v(z)|^2 - |u(z)|^2 = (1 - |\alpha|^2)\left(|g(z)|^2 - |f(z)|^2\right).$$
Consequently:
1. $|u(z)| < |v(z)|$ for all $z \in A(c, 1)$, and $u/v = (\varphi - \alpha)/(1 - \bar{\alpha}\varphi) : A(c, 1) \to \mathbb{D}$ is holomorphic.
2. $\|v\|_2^2 - \|u\|_2^2 = (1 - |\alpha|^2)(\|g\|_2^2 - \|f\|_2^2)$, so $\|f\|_2 \le \|g\|_2 \iff \|u\|_2 \le \|v\|_2$.

*Proof.* Direct expansion gives
$$|g - \bar{\alpha}f|^2 - |f - \alpha g|^2 = \left(|g|^2 - 2\operatorname{Re}(\bar{\alpha}f\bar{g}) + |\alpha|^2|f|^2\right) - \left(|f|^2 - 2\operatorname{Re}(\alpha g\bar{f}) + |\alpha|^2|g|^2\right) = (1 - |\alpha|^2)(|g|^2 - |f|^2).$$
Integrating over $\mathbb{D}$ with respect to $\frac{1}{\pi}dA$ yields (2). $\square$

Applying Lemma 2.1 splits every pair $(f, g)$ into two exhaustive cases:
- **Case 1 ($|f(0)| \le |g(0)|$).** If $|f(0)| = |g(0)|$, leave $(f, g)$ unchanged; then $|a_0|^2 - |b_0|^2 = 0$. If $|f(0)| < |g(0)|$, take $\alpha = f(0)/g(0) \in \mathbb{D}$ and replace $(f, g)$ by $(u, v)$; then $u(0) = 0$. In either subcase, after relabeling, $p_0 := \max(|a_0|^2 - |b_0|^2, 0) = 0$.
- **Case 2 ($|f(0)| > |g(0)|$).** Take $\alpha = \overline{g(0)/f(0)} \in \mathbb{D}$ and replace $(f, g)$ by $(u, v)$. Then $v(0) = g(0) - (g(0)/f(0))f(0) = 0$ and $u(0) = f(0)(1 - |\alpha|^2) \ne 0$. After relabeling, $b_0 = g(0) = 0$ and $a_0 = f(0) \ne 0$, so $q_0 = 0$ and $p_0 = |a_0|^2 > 0$.

---

## 3. Exact Möbius Pseudodistance of the Annulus via Covering Strip and Concavity

Fix $c \in (0, 1)$, let $L := \log(1/c) > 0$, and $T := 2\pi^2 / L$. Define the universal covering map from the vertical strip $\mathcal{S} := \{\zeta = \xi + i\eta : \log c < \xi < 0, \, \eta \in \mathbb{R}\}$ to $A(c, 1)$ by $z = e^\zeta$, and map $\mathcal{S}$ conformally onto the upper half-plane $\mathbb{H} := \{\omega \in \mathbb{C} : \operatorname{Im} \omega > 0\}$ by
$$\omega(\zeta) := \exp\left( \frac{i\pi}{L}(\zeta - \log c) \right) = e^{-y} e^{ix}, \qquad x := \frac{\pi(\xi - \log c)}{L} \in (0, \pi), \quad y := \frac{\pi \eta}{L} \in \mathbb{R}.$$
Translating $\eta \mapsto \eta + 2\pi n$ ($n \in \mathbb{Z}$) scales $\omega$ by $e^{-nT}$. For any two points $z = r e^{i\phi}$ and $a = r_a e^{i\phi_a}$ in $A(c, 1)$ with $x = \frac{\pi \log(r/c)}{L}$, $x_a = \frac{\pi \log(r_a/c)}{L}$, and $\Delta\phi = \phi - \phi_a \in [-\pi, \pi]$, the $n$-th covering-strip Blaschke factor in $\mathbb{H}$ has squared modulus
$$\left| \frac{\omega - \omega_n}{\omega - \overline{\omega_n}} \right|^2 = \frac{|e^{-y}e^{ix} - e^{-(y_a + nT)}e^{ix_a}|^2}{|e^{-y}e^{ix} - e^{-(y_a + nT)}e^{-ix_a}|^2} = \frac{\cosh(dy_n) - \cos(x - x_a)}{\cosh(dy_n) - \cos(x + x_a)} = \frac{\sinh^2(dy_n/2) + \sin^2((x - x_a)/2)}{\sinh^2(dy_n/2) + \sin^2((x + x_a)/2)},$$
where $dy_n := \frac{\pi \Delta\phi}{L} + nT$. Define the $N$-th partial sum and full Green's function of $A(c, 1)$:
$$g_A^{(N)}(z, a) := \frac{1}{2} \sum_{n=-N}^{N} \log\left( \frac{\sinh^2(dy_n/2) + \sin^2((x + x_a)/2)}{\sinh^2(dy_n/2) + \sin^2((x - x_a)/2)} \right), \qquad g_A(z, a) := \lim_{N \to \infty} g_A^{(N)}(z, a).$$
Since $\sin^2((x+x_a)/2) - \sin^2((x-x_a)/2) = \sin(x)\sin(x_a) > 0$ for all $x, x_a \in (0, \pi)$, every summand is strictly positive; hence $0 < g_A^{(N)}(z, a) < g_A(z, a)$ for every $N \ge 0$, and the series converges exponentially (terms decay as $O(e^{-|n|T})$).

**Lemma 3.1 (Covering-Strip Green's Function & Flux Properties).**
1. For fixed $a \in A(c, 1)$, $z \mapsto g_A(z, a)$ is positive and harmonic on $A(c, 1) \setminus \{a\}$, vanishes continuously on $\partial A(c, 1)$, and has a logarithmic pole $g_A(z, a) = -\log|z - a| + O(1)$ as $z \to a$.
2. Its circle mean on $|z| = \rho \in (c, 1)$ is
   $$\frac{1}{2\pi} \int_0^{2\pi} g_A(\rho e^{i\theta}, a) \, d\theta = \begin{cases} \frac{\log(\rho/c)\log(1/|a|)}{L} & (c < \rho \le |a|), \\ \frac{\log(|a|/c)\log(1/\rho)}{L} & (|a| \le \rho < 1). \end{cases}$$
   In particular, its inner radial flux $\Phi(g_A(\cdot, a)) := \lim_{\rho \to c^+} \frac{1}{2\pi} \int_0^{2\pi} \rho \frac{\partial}{\partial \rho} g_A(\rho e^{i\theta}, a) \, d\theta$ equals $\frac{\log(1/|a|)}{L} = 1 - \frac{x_a}{\pi} \in (0, 1)$.
3. For fixed $r, r_a \in (c, 1)$, $\theta \mapsto g_A(r e^{i\theta}, r_a)$ is strictly decreasing on $(0, \pi]$.

*Proof.* (1) follows from the uniform convergence on compacta of the positive harmonic series in $\mathbb{H}$ and its $2\pi$-periodicity in $\eta$. (2) follows because the circle mean $m(\rho)$ of a harmonic function on $A(c, |a|)$ and on $A(|a|, 1)$ is affine in $\log \rho$, vanishes at $\rho = c$ and $\rho = 1$, is continuous at $\rho = |a|$, and has slope jump $\rho m'(\rho)\big|_{|a|^+}^{|a|^-} = 1$ from the logarithmic singularity at $a$. For (3), consider for any fixed $r_a \in (c, 1)$ and any angle $\alpha \in (0, \pi)$ the harmonic function $v_\alpha(z) := g_A(z, r_a) - g_A(z, r_a e^{2i\alpha})$ on the open half-annulus $A_\alpha := \{z \in A(c, 1) : \operatorname{Im}(z e^{-i\alpha}) < 0\}$ containing $r_a$ (since $\operatorname{Im}(r_a e^{-i\alpha}) = -r_a \sin\alpha < 0$) and bounded by the diameter through $e^{i\alpha}$. On $\partial A_\alpha$, $v_\alpha = 0$ on $|z| = c$, $|z| = 1$, and on the reflection diameter (by rotational and reflection symmetry of $g_A$), while $v_\alpha(z) \to +\infty$ as $z \to r_a \in A_\alpha$ and $r_a e^{2i\alpha} \notin \overline{A_\alpha}$. By the minimum principle for harmonic functions, $v_\alpha(z) > 0$ on $A_\alpha \setminus \{r_a\}$. Taking $z = r e^{i\theta}$ with $0 < \theta < \theta' \le \pi$ and $\alpha = \frac{1}{2}(\theta + \theta') \in (0, \pi)$ gives $\operatorname{Im}(z e^{-i\alpha}) = -r \sin(\frac{\theta' - \theta}{2}) < 0$, so $z \in A_\alpha \setminus \{r_a\}$ and $g_A(r e^{i\theta}, r_a) > g_A(r e^{i\theta}, r_a e^{i(\theta + \theta')}) = g_A(r e^{i\theta'}, r_a)$, proving that $\theta \mapsto g_A(r e^{i\theta}, r_a)$ is strictly decreasing on $(0, \pi]$ for every $r, r_a \in (c, 1)$. $\square$

**Lemma 3.2 (Strict Concavity in $x_a$).** Suppose $c \ge 0.01$ (so $s_0 := \sinh(\pi^2/(2L)) > 1$). For any fixed $r \in (c, 1)$ (with $x = \frac{\pi \log(r/c)}{L} \in (0, \pi)$), the function
$$f(x_a) := g_A\left(r e^{i\pi}, \, c e^{L x_a / \pi}\right), \qquad x_a \in [0, \pi],$$
is strictly concave on $[0, \pi]$ with $f(0) = f(\pi) = 0$.

*Proof.* At $\Delta\phi = \pi$, $dy_n/2 = \frac{(2n+1)\pi^2}{2L}$, so $A_n := \sinh^2(dy_n/2) + \frac{1}{2} \ge \sinh^2(\pi^2/(2L)) + \frac{1}{2} > \frac{3}{2} > 1$ for every $n \in \mathbb{Z}$. Each summand of $2 f(x_a)$ is
$$h_n(x_a) = \log\left(A_n - \tfrac{1}{2}\cos(x + x_a)\right) - \log\left(A_n - \tfrac{1}{2}\cos(x - x_a)\right).$$
Writing $q_n(u) := \log(A_n - \frac{1}{2}\cos u)$, we have $q_n''(u) = F_n(\cos u)$ where $F_n(t) := \frac{\frac{1}{2} A_n t - \frac{1}{4}}{(A_n - \frac{1}{2}t)^2}$. Differentiating on $t \in [-1, 1]$:
$$F_n'(t) = \frac{\frac{1}{2}A_n^2 + \frac{1}{4}A_n t - \frac{1}{4}}{(A_n - \frac{1}{2}t)^3} \ge \frac{\frac{1}{4}(2A_n + 1)(A_n - 1)}{(A_n - \frac{1}{2}t)^3} > 0 \qquad (A_n > 1).$$
Hence $F_n$ is strictly increasing on $[-1, 1]$. For all $x, x_a \in (0, \pi)$, $\cos(x + x_a) = \cos x \cos x_a - \sin x \sin x_a < \cos(x - x_a)$, so
$$h_n''(x_a) = F_n(\cos(x + x_a)) - F_n(\cos(x - x_a)) < 0.$$
Summing over $n \in \mathbb{Z}$ gives $f''(x_a) < 0$ on $(0, \pi)$, and $f(0) = f(\pi) = 0$ directly from $\sin^2((x+x_a)/2) = \sin^2((x-x_a)/2)$ at $x_a \in \{0, \pi\}$. $\square$

**Theorem 3.3 (Exact Annulus Möbius Pseudodistance Bound).** Let $c \in [0.01, 1)$ and let $\varphi : A(c, 1) \to \mathbb{D}$ be holomorphic. For any $r \in (c, 1)$ and any two points $z_1, z_2 \in C_r$ separated by angle $\theta \in (0, \pi]$,
$$\left| \frac{\varphi(z_1) - \varphi(z_2)}{1 - \overline{\varphi(z_1)}\varphi(z_2)} \right| \le d_A(r; \theta) := \exp\left( -g_A(r e^{i\theta}, r) - g_A(r e^{i\pi}, c/r) \right) < d_A^{(N)}(r; \theta) := \exp\left( -g_A^{(N)}(r e^{i\theta}, r) - g_A^{(N)}(r e^{i\pi}, c/r) \right)$$
for every integer $N \ge 0$.

*Proof.* By rotational invariance of $A(c, 1)$, set $z_1 = r$, $z_2 = r e^{i\theta}$, and define $F(z) := \frac{\varphi(z) - \varphi(r)}{1 - \overline{\varphi(r)}\varphi(z)}$. Then $F : A(c, 1) \to \mathbb{D}$ is holomorphic with $F(r) = 0$, and we must bound $|F(z_2)|$. Assume $F \not\equiv 0$. For any sub-annulus $A(c', r')$ ($c < c' < r < r' < 1$) on whose boundary $F$ has no zeros, let $\{z_1 = r, z_2^*, \dots, z_M^*\}$ be the zeros of $F$ in $A(c', r')$ (counted with multiplicity) and let $g_{c', r'}$ be the Green's function of $A(c', r')$. The function
$$u(z) := -\log|F(z)| - \sum_{j=1}^{M} g_{c', r'}(z, z_j^*)$$
is harmonic and non-negative on $A(c', r')$ (since $-\log|F| > 0$ on $\partial A(c', r')$ while $g_{c', r'} = 0$ on $\partial A(c', r')$). By the Poisson-Riesz representation on $A(c', r')$, $u(z) = \int_{|w|=c'} P_{c', r'}(z, w) \, d\sigma_{c'}(w) + \int_{|w|=r'} P_{c', r'}(z, w) \, d\sigma_{r'}(w)$ for non-negative boundary measures $\sigma_{c'}, \sigma_{r'}$. By the argument principle on the circle $|z| = \rho$ just inside $|z| = c'$, the inner flux of $-\log|F|$ is an integer:
$$\Phi(-\log|F|) = -\frac{1}{2\pi} \int_0^{2\pi} \rho \frac{\partial}{\partial \rho} \log|F(\rho e^{i\phi})| \, d\phi = -\operatorname{Wind}(F|_{|z|=\rho}) \in \mathbb{Z}.$$
On the other hand, letting $x_j := \frac{\pi \log(|z_j^*|/c')}{L'}$ ($L' = \log(r'/c')$), Lemma 3.1(2) gives $\Phi(g_{c', r'}(\cdot, z_j^*)) = 1 - x_j/\pi \in (0, 1)$, while a unit Poisson mass on $|w| = r'$ contributes inner flux $+1/L'$ and on $|w| = c'$ contributes inner flux $-1/L'$. Setting $\alpha_j := 1 - x_j/\pi \in (0, 1)$ (so $\alpha_1 = 1 - x/\pi$), $m_1 := \sigma_{r'}(\{|w|=r'\})/L' \ge 0$, and $m_c := \sigma_{c'}(\{|w|=c'\})/L' \ge 0$, the integer-flux condition reads:
$$\sum_{j=2}^{M} \alpha_j + m_1 - m_c \equiv 1 - \alpha_1 = \frac{x}{\pi} \pmod{1}.$$
By Lemma 3.1(3), $g_{c', r'}(z_2, z_j^*) \ge g_{c', r'}(z_2, -|z_j^*|e^{i\theta}) = f_{c', r'}(x_j) =: h(\alpha_j)$, where $h(\alpha) := f_{c', r'}(\pi(1 - \alpha))$ is strictly concave on $[0, 1]$ with $h(0) = h(1) = 0$ (Lemma 3.2). Similarly, taking the radial normal derivative of Lemma 3.1(3) at the two boundaries shows that every point on $|w| = r'$ satisfies $P_{c', r'}(z_2, w) \ge \frac{1}{L'} h'(0^+)$ and every point on $|w| = c'$ satisfies $P_{c', r'}(z_2, w) \ge \frac{1}{L'} |h'(1^-)|$.

Because $h$ is concave on $[0, 1]$ with $h(0) = h(1) = 0$, it satisfies two elementary inequalities:
- *Subadditivity modulo $1$:* For any $a, b \in [0, 1]$:
  - If $s := a + b \le 1$ (with $s > 0$), then $a = \frac{a}{s} s + (1 - \frac{a}{s}) \cdot 0$ and $b = \frac{b}{s} s + (1 - \frac{b}{s}) \cdot 0$, so concavity and $h(0) = 0$ give $h(a) + h(b) \ge \frac{a+b}{s} h(s) = h(a + b)$.
  - If $a + b \ge 1$ and $s := a + b - 1 \in [0, 1)$ (with $1 - s > 0$), then $a = \frac{1-a}{1-s} s + \frac{a-s}{1-s} \cdot 1$ and $b = \frac{1-b}{1-s} s + \frac{b-s}{1-s} \cdot 1$, so concavity and $h(1) = 0$ give $h(a) + h(b) \ge \frac{(1-a)+(1-b)}{1-s} h(s) = h(a + b - 1)$.
- *Tangent bounds for boundary masses:* Writing $\{y\} := y - \lfloor y \rfloor \in [0, 1)$, concavity gives $m_1 h'(0^+) \ge \{m_1\} h'(0^+) \ge h(\{m_1\})$ and $m_c |h'(1^-)| \ge \{m_c\} |h'(1^-)| \ge h(1 - \{m_c\})$ for all $m_1, m_c \ge 0$.

Combining subadditivity modulo $1$ by induction over the finite list $\{\alpha_2, \dots, \alpha_M, \{m_1\}, 1 - \{m_c\}\}$ whose sum is congruent to $x/\pi \pmod{1}$ immediately yields
$$\sum_{j=2}^M g_{c', r'}(z_2, z_j^*) + u(z_2) \ge \sum_{j=2}^M h(\alpha_j) + m_1 h'(0^+) + m_c |h'(1^-)| \ge h\left(\frac{x}{\pi}\right) = g_{c', r'}(r e^{i\pi}, c'r'/r).$$
Hence $-\log|F(z_2)| \ge g_{c', r'}(z_2, r) + g_{c', r'}(r e^{i\pi}, c'r'/r)$. Letting $c' \to c^+$ and $r' \to 1^-$ (via monotone convergence on exhaustion annuli) gives $-\log|F(z_2)| \ge g_A(r e^{i\theta}, r) + g_A(r e^{i\pi}, c/r)$, proving $|F(z_2)| \le d_A(r; \theta) < d_A^{(N)}(r; \theta)$. $\square$

---

## 4. Profile Inequality and Hyperbolic Kirszbraun Theorem

Let $D_A^{(N)}(r; \theta) := 2\operatorname{artanh}(d_A^{(N)}(r; \theta))$ be the hyperbolic upper bound corresponding to Theorem 3.3, and set $R_0^{(N)}(r) := \frac{1}{2} D_A^{(N)}(r; \pi)$ and $\tau_0^{(N)}(r) := \tanh(R_0^{(N)}(r)/2)$.

**Lemma 4.1 (Profile Inequality).** Suppose $c \ge 0.25$ (so $a := \frac{\pi^2}{2L} \ge 3.55$). For every $r \in (c, 1)$, every $N \ge 1$, and every $\theta \in (0, \pi]$,
$$\sinh\left( \frac{D_A^{(N)}(r; \theta)}{2} \right) \le \sinh\left( R_0^{(N)}(r) \right) \sin\left( \frac{\theta}{2} \right).$$

*Proof.* Set $G_N(\theta) := g_A^{(N)}(r e^{i\theta}, r) + g_A^{(N)}(r e^{i\pi}, c/r)$. Since $\sinh^2(D_A^{(N)}/2) = \frac{d^2}{1 - d^2} = \frac{1}{e^{2 G_N(\theta)} - 1}$, the desired inequality is equivalent to
$$\left(e^{2 G_N(\theta)} - 1\right)\sin^2(\theta/2) \ge e^{2 G_N(\pi)} - 1 \qquad \forall \theta \in (0, \pi].$$
Write $s := \sin x \in (0, 1]$, $y := \frac{\pi\theta}{L} \in (0, 2a]$, and $u := a - \frac{y}{2} = \frac{a}{\pi}(\pi - \theta) \in [0, a)$. Pair $n = 0$ with $n = -1$ in $g_A^{(N)}(r e^{i\theta}, r)$:
$$P_0(\theta) := \left(1 + \frac{s^2}{\sinh^2(a - u)}\right)\left(1 + \frac{s^2}{\sinh^2(a + u)}\right),$$
and denote the product of all remaining factors in $e^{2 G_N(\theta)}$ by $A(\theta) := e^{2 G_N(\theta)} / P_0(\theta)$. For $N \ge 1$, the remaining terms in $g_A^{(N)}(r e^{i\theta}, r)$ decompose into symmetric pairs $P_n(\theta) = \left(1 + \frac{s^2}{\sinh^2(2na + y/2)}\right)\left(1 + \frac{s^2}{\sinh^2(2(n+1)a - y/2)}\right)$ ($1 \le n \le N - 1$) plus the single $n = +N$ factor $1 + \frac{s^2}{\sinh^2(2Na + y/2)}$. Setting $h_0(v) := \log(1 + s^2/\sinh^2 v)$, we have $-h_0'(v) = \frac{2s^2 \coth v}{\sinh^2 v + s^2}$, a product of two positive strictly decreasing functions on $(0, \infty)$; thus $h_0$ is strictly convex, so each $P_n(\theta)$ is strictly decreasing on $(0, \pi]$, and the $n = +N$ factor is likewise strictly decreasing in $y$. Hence $A(\theta) \ge A(\pi) > 1$ for all $\theta \in (0, \pi]$.

Moreover, at $\theta = \pi$, $e^{2 g_A^{(N)}(r e^{i\pi}, c/r)} \le \left(1 + \frac{s^2}{\sinh^2 a}\right)^2 \prod_{n=1}^{N} \left(1 + \frac{s^2}{\sinh^2((2n+1)a)}\right)^2$, and for $a \ge 3.55$, $\sinh(a) > 17$, $\sinh(3a) > 20000$, so $A(\pi) - 1 \le 1.01 \cdot A(\pi)(P_0(\pi) - 1) \le \frac{2.03 \, A(\pi) s^2}{\sinh^2 a}$. Also
$$P_0(\theta) - 1 = s^2 \left( \frac{1}{\sinh^2(a-u)} + \frac{1}{\sinh^2(a+u)} \right) + \frac{s^4}{\sinh^2(a-u)\sinh^2(a+u)}.$$
Since $\sinh(a - u)\sinh(a + u) = \sinh^2 a - \sinh^2 u \le \sinh^2 a$, the $s^4$ term satisfies
$$\frac{s^4 \cos^2(\frac{\pi u}{2a})}{\sinh^2(a-u)\sinh^2(a+u)} - \frac{s^4}{\sinh^4 a} \ge -\frac{s^4}{\sinh^4 a}\sin^2\left(\frac{\pi u}{2a}\right) \ge -\frac{0.01 s^2}{\sinh^2 a}\sin^2\left(\frac{\pi u}{2a}\right).$$
Therefore, with $\sin(\theta/2) = \cos(\frac{\pi u}{2a})$,
$$\frac{(A(\pi)P_0(\theta) - 1)\sin^2(\theta/2) - (A(\pi)P_0(\pi) - 1)}{A(\pi) s^2} \ge \left(\frac{1}{\sinh^2(a-u)} + \frac{1}{\sinh^2(a+u)}\right)\cos^2\left(\frac{\pi u}{2a}\right) - \frac{2}{\sinh^2 a} - \frac{2.04}{\sinh^2 a}\sin^2\left(\frac{\pi u}{2a}\right).$$
Using the exact series $\frac{1}{\sinh^2 v} = 4 \sum_{m=1}^{\infty} m e^{-2mv}$ ($v > 0$), we obtain for all $u \in [0, a)$:
$$\frac{1}{\sinh^2(a-u)} + \frac{1}{\sinh^2(a+u)} = 8 \sum_{m=1}^{\infty} m e^{-2ma} \cosh(2mu) \ge 8 \sum_{m=1}^{\infty} m e^{-2ma} \cosh(2u) = \frac{2\cosh(2u)}{\sinh^2 a}.$$
- For $u \in [0, a/2]$: $\cos^2(\frac{\pi u}{2a}) \ge \frac{1}{2}$, $\cosh(2u) \ge 1 + 2u^2$, and $\sin^2(\frac{\pi u}{2a}) \le \frac{\pi^2 u^2}{4a^2}$, so the RHS is at least
  $$\frac{2}{\sinh^2 a}\left( (\cosh(2u) - 1)\cos^2\left(\frac{\pi u}{2a}\right) - 2.02 \sin^2\left(\frac{\pi u}{2a}\right) \right) \ge \frac{2 u^2}{\sinh^2 a}\left(1 - \frac{2.02 \pi^2}{4 a^2}\right) > 0 \qquad (a \ge 3.55).$$
- For $u \in [a/2, a)$: let $v := a - u \in (0, a/2]$. By concavity of $\sin$ on $[0, \pi/2]$, $\cos(\frac{\pi u}{2a}) = \sin(\frac{\pi v}{2a}) \ge \frac{v}{a}$; and by convexity of $\sinh$ on $[0, a/2]$, $\sinh(v) \le v \frac{\sinh(a/2)}{a/2}$. Hence
  $$\frac{\cos^2(\frac{\pi u}{2a})}{\sinh^2(a-u)} \ge \frac{(v/a)^2}{v^2 (\sinh(a/2)/(a/2))^2} = \frac{1}{4\sinh^2(a/2)} = \frac{\cosh^2(a/2)}{\sinh^2 a} > \frac{9}{\sinh^2 a} > \frac{4.04}{\sinh^2 a} \qquad (a \ge 3.55).$$
In both intervals the difference is $\ge 0$, completing the proof. $\square$

**Theorem 4.2 (Minimum Enclosing Hyperbolic Disk of $\varphi(C_r)$ via Minkowski Kirszbraun).** Let $c \ge 0.25$ and $r \in (c, 1)$. For every holomorphic $\varphi : A(c, 1) \to \mathbb{D}$, the compact image $K := \varphi(C_r) \subset \mathbb{D}$ has a unique minimum enclosing closed hyperbolic disk $B_{\mathbb{H}}(\alpha_r, R)$ ($\alpha_r \in \mathbb{D}$, $R \ge 0$), and its radius satisfies
$$R \le R_0^{(N)}(r) = \frac{1}{2} D_A^{(N)}(r; \pi) \qquad \text{for every } N \ge 1.$$

*Proof.* Embed the hyperbolic plane $\mathbb{H}^2$ as the upper sheet of the hyperboloid $\{w = (w_0, w_1, w_2) \in \mathbb{R}^{2,1} : \langle w, w \rangle_M = -1, \, w_0 > 0\}$ with Minkowski form $\langle x, y \rangle_M := -x_0 y_0 + x_1 y_1 + x_2 y_2$, where $\cosh d_{\mathbb{H}}(w, w') = -\langle w, w' \rangle_M$. Under the Klein projective disk map $w \mapsto (w_1/w_0, w_2/w_0) \in \mathbb{D}$, hyperbolic geodesics are Euclidean line segments and closed hyperbolic disks $B_{\mathbb{H}}(a, \rho) = \{w : -\langle a, w \rangle_M \le \cosh\rho\}$ are compact convex Euclidean ellipses.

*Existence and uniqueness:* Since $a \mapsto \cosh d_{\mathbb{H}}(a, w) = -\langle a, w \rangle_M$ is strictly geodesically convex on $\mathbb{H}^2$ (along any unit-speed geodesic $\gamma(s)$, $\frac{d^2}{ds^2} \cosh d(\gamma(s), w) = \cosh d(\gamma(s), w) > 0$), the function $F(a) := \max_{w \in K} \cosh d_{\mathbb{H}}(a, w)$ is strictly quasiconvex and coercive, hence attains a unique global minimum at some $\alpha_r \in \mathbb{H}^2$ with radius $R = \operatorname{arcosh} F(\alpha_r)$.

*Radius bound $R \le R_0 := R_0^{(N)}(r)$:* Apply a hyperbolic isometry so $\alpha_r = e_0 = (1, 0, 0)$ (corresponding to $0 \in \mathbb{D}$), and set $\partial_R K := \{w \in K : d_{\mathbb{H}}(e_0, w) = R\}$. We claim $e_0$ lies in the hyperbolic convex hull $\operatorname{conv}_{\mathbb{H}}(\partial_R K)$: if not, by the finite-dimensional hyperplane separation theorem in the Klein disk model there is a unit vector $v \in \mathbb{R}^2$ such that $(w_1, w_2) \cdot v \ge \epsilon > 0$ for all $w \in \partial_R K$. Moving $e_0$ to $a(s) = (\cosh s, \sinh s \cdot v)$ for small $s > 0$ satisfies $-\langle a(s), w \rangle_M = w_0 \cosh s - \sinh s ((w_1, w_2) \cdot v) < \cosh R$ on a neighborhood of $\partial_R K$, while all points outside that neighborhood remain strictly inside radius $R$, contradicting minimality of $R$.

By Carathéodory's theorem in the 2D Klein disk, $e_0 \in \operatorname{conv}_{\mathbb{H}}(\{w_1, \dots, w_m\})$ for some $m \in \{1, 2, 3\}$ points $w_i \in \partial_R K$ (images of $r e^{i\theta_i} \in C_r$ under the isometry-shifted $\varphi$). If $m = 1$, $R = 0 \le R_0$. For $m \in \{2, 3\}$, $e_0 = \sum_{i=1}^m \lambda_i w_i$ with $\lambda_i > 0$ and $\sum_{i=1}^m \lambda_i \cosh R = 1$. Now place $m$ comparison points $p_i := (\cosh R_0, \sinh R_0 \cos\theta_i, \sinh R_0 \sin\theta_i) \in \mathbb{H}^2$ on the circle of radius $R_0$ around $e_0$. Their hyperbolic chord lengths satisfy $\sinh(d_{\mathbb{H}}(p_i, p_j)/2) = \sinh(R_0)\sin(|\theta_i - \theta_j|/2)$. By Theorem 3.3 and Lemma 4.1,
$$d_{\mathbb{H}}(w_i, w_j) \le D_A^{(N)}(r; |\theta_i - \theta_j|) \le d_{\mathbb{H}}(p_i, p_j) \qquad \forall i, j \in \{1, \dots, m\}.$$
Define $v := \sum_{i=1}^m \lambda_i p_i \in \mathbb{R}^{2,1}$. Then $v_0 > 0$ and
$$-\langle v, v \rangle_M = \sum_{i, j=1}^{m} \lambda_i \lambda_j \cosh d_{\mathbb{H}}(p_i, p_j) \ge \sum_{i, j=1}^{m} \lambda_i \lambda_j \cosh d_{\mathbb{H}}(w_i, w_j) = -\left\langle \sum_{i=1}^m \lambda_i w_i, \sum_{j=1}^m \lambda_j w_j \right\rangle_M = -\langle e_0, e_0 \rangle_M = 1.$$
Since $v_0^2 - v_1^2 - v_2^2 = -\langle v, v \rangle_M \ge 1$ and $v_0 > 0$, we have $v_0 \ge 1$. On the other hand, $v_0 = \sum_{i=1}^m \lambda_i \cosh R_0 = \frac{\cosh R_0}{\cosh R}$. Thus $1 \le \frac{\cosh R_0}{\cosh R}$, i.e., $R \le R_0$. $\square$

---

## 5. Circle-Mean Quadratic Elimination and the Minkowski–Jensen $p_0$-Bonus

Fix $r \in (c, 1)$ ($t = r^2$), let $R_0 := R_0^{(N)}(r)$, $\tau_0 := \tanh(R_0/2)$, and let $B_{\mathbb{H}}(\alpha_r, R)$ ($R \le R_0$) be the minimum enclosing disk of $\varphi(C_r)$ from Theorem 4.2. Set
$$\psi(z) := \frac{\varphi(z) - \alpha_r}{1 - \bar{\alpha}_r \varphi(z)}, \qquad u_r(z) := f(z) - \alpha_r g(z), \qquad v_r(z) := g(z) - \bar{\alpha}_r f(z).$$
Write $A(t) := \sum_{k=0}^\infty |a_k|^2 t^k$, $B(t) := \sum_{k=0}^\infty |b_k|^2 t^k$, $C(t) := \sum_{k=0}^\infty a_k \bar{b}_k t^k$, and define the nonnegative difference sequences
$$p_k := \max(|a_k|^2 - |b_k|^2, 0), \qquad q_k := \max(|b_k|^2 - |a_k|^2, 0), \qquad P(t) := \sum_{k=0}^\infty p_k t^k, \qquad Q(t) := \sum_{k=0}^\infty q_k t^k.$$

**Lemma 5.1 (Lagrange–Discriminant Elimination with $p_0$-Bonus).** Suppose that on $C_r$ ($t = r^2$) there exist constants $\tilde{\tau} \in (0, 1)$ and $\delta \ge 0$ such that
$$M_2(r, u_r)^2 + \delta p_0 \le \tilde{\tau}^2 M_2(r, v_r)^2.$$
Then
$$P(t) + \delta p_0 \le \tilde{\tau}^2 Q(t).$$

*Proof.* If $Q(t) = 0$, then $B(t) \le A(t)$ together with $A(t) \le B(t)$ gives $A(t) = B(t)$, so $|f| = |g|$ on $C_r$, impossible since $|\varphi| < 1$. Thus $Q(t) > 0$ and $B(t) > A(t) \ge 0$. Expanding $M_2(r, u_r)^2$ and $M_2(r, v_r)^2$ by Parseval with $s := |\alpha_r| \in [0, 1)$ and using $\operatorname{Re}(\bar{\alpha}_r C(t)) \le s |C(t)|$ gives
$$(B - \tilde{\tau}^2 A) s^2 - 2(1 - \tilde{\tau}^2)|C| s + (A + \delta p_0 - \tilde{\tau}^2 B) \le 0.$$
Since $B - \tilde{\tau}^2 A \ge (1 - \tilde{\tau}^2) B > 0$, this upward-opening quadratic in $s$ must have non-negative discriminant:
$$(1 - \tilde{\tau}^2)^2 |C|^2 \ge (B - \tilde{\tau}^2 A)(A - \tilde{\tau}^2 B) + \delta p_0 (B - \tilde{\tau}^2 A) = (1 - \tilde{\tau}^2)^2 AB - \tilde{\tau}^2(B - A)^2 + \delta p_0 (B - \tilde{\tau}^2 A).$$
Rearranging yields
$$(1 - \tilde{\tau}^2)^2 (AB - |C|^2) + \delta p_0 (B - \tilde{\tau}^2 A) \le \tilde{\tau}^2 (B - A)^2.$$
Setting $x_k := |a_k| t^{k/2}$, $y_k := |b_k| t^{k/2}$, $I_+ := \{k : x_k > y_k\}$, $I_- := \{k : y_k \ge x_k\}$, Lagrange's identity and the exact identity $(x_j y_k - x_k y_j)^2 = (x_j^2 - y_j^2)(y_k^2 - x_k^2) + (x_j x_k - y_j y_k)^2 \ge (x_j^2 - y_j^2)(y_k^2 - x_k^2)$ give
$$AB - |C|^2 \ge \sum_{0 \le j < k} (x_j y_k - x_k y_j)^2 \ge \sum_{j \in I_+, \, k \in I_-} (x_j^2 - y_j^2)(y_k^2 - x_k^2) = P(t) Q(t).$$
Moreover, $B - A = Q - P$ and $B \ge Q$ imply $B - \tilde{\tau}^2 A = (1 - \tilde{\tau}^2) B + \tilde{\tau}^2(B - A) \ge (1 - \tilde{\tau}^2) Q + \tilde{\tau}^2(Q - P) = Q - \tilde{\tau}^2 P$. Substituting both bounds gives
$$(1 - \tilde{\tau}^2)^2 PQ + \delta p_0 (Q - \tilde{\tau}^2 P) \le \tilde{\tau}^2 (Q - P)^2.$$
Note the exact algebraic factorization $\tilde{\tau}^2(Q - P)^2 - (1 - \tilde{\tau}^2)^2 PQ = (Q - \tilde{\tau}^2 P)(\tilde{\tau}^2 Q - P)$. Since $Q > 0$, $P \le Q$, and $\tilde{\tau}^2 < 1$, we have $Q - \tilde{\tau}^2 P \ge (1 - \tilde{\tau}^2) Q > 0$. Dividing both sides by $Q - \tilde{\tau}^2 P$ yields $\delta p_0 \le \tilde{\tau}^2 Q - P$, i.e., $P(t) + \delta p_0 \le \tilde{\tau}^2 Q(t)$. $\square$

In particular, setting $\delta = 0$ and $\tilde{\tau} = \tau_0$ (using $|\psi(z)| \le \tau_0$ on $C_r$) immediately yields $P(t) \le \tau_0(t)^2 Q(t)$ for both Case 1 and Case 2!

**Theorem 5.2 (Minkowski–Jensen $p_0$-Bonus in Case 2).** Assume Case 2 ($b_0 = g(0) = 0$, $a_0 = f(0) \ne 0$, so $p_0 = |a_0|^2 > 0$). Fix $r \in (c, 1)$, $R_0 = R_0^{(N)}(r)$, $\tau_0 = \tanh(R_0/2)$, and any $\eta > 0$ such that $\tau_0^{-2} - \eta > 1$. Set $\tilde{\tau}^2 := (\tau_0^{-2} - \eta)^{-1} \in (\tau_0^2, 1)$. For $\theta \in [-\pi, \pi]$, let $h(\theta) := d_{\mathbb{H}}(0, \psi(r e^{i\theta})) \in [0, R]$ and
$$\Delta(\theta) := \frac{1}{|\psi(r e^{i\theta})|^2} - \frac{1}{\tau_0^2} = \frac{2}{\cosh h(\theta) - 1} - \frac{2}{\cosh R_0 - 1} \ge 0.$$
Then:
1. $M_2(r, u_r)^2 + \tilde{\tau}^2 C_{\psi} \, p_0 \le \tilde{\tau}^2 M_2(r, v_r)^2$, where $C_\psi := \exp\left(\frac{1}{2\pi} \int_{-\pi}^{\pi} \log(\Delta(\theta) + \eta) \, d\theta\right)$.
2. Furthermore, $C_\psi \ge C_{\mathrm{MJ}}(c, r, \eta)$ where $C_{\mathrm{MJ}}$ is the infimum over:
   - $R \in (0, R_0]$: flat cap $\Delta(\theta) \ge \frac{2}{\cosh R - 1} - \frac{2}{\cosh R_0 - 1}$;
   - $m = 2$ contact points at angles $0, \pi + \alpha_2$ ($\alpha_2 \in [0, \pi - \phi_{\min}^{(2)}(R)]$, where $\cosh D_A^{(N)}(r; \phi_{\min}^{(2)}) \ge \cosh(2R)$):
     $$\cosh h(\theta) \le \min\left(\cosh R, \, \frac{\cosh D_A^{(N)}(r; |\theta|) + \cosh D_A^{(N)}(r; \pi - \operatorname{dist}_{S^1}(\theta, \alpha_2))}{2\cosh R}\right);$$
   - $m = 3$ contact points with weights $p_1 \ge p_2 \ge p_3 > 0$ ($p_1 + p_2 + p_3 = 1$, $p_1 \le \frac{1}{2}$, parameterized by $q := 1 - 2p_1 \in [0, \frac{1}{3}]$ and $p_3 \in [q, \frac{1+q}{4}]$, with $p_2 = \frac{1+q}{2} - p_3$), pairwise arc separations satisfying $\phi_{12} + \phi_{23} + \phi_{31} \le 2\pi$ and
     $$\cosh D_A^{(N)}(r; \phi_{12}) \ge 1 + \sinh^2 R \cdot \frac{1 - 2p_3}{2 p_1 p_2}, \quad \cosh D_A^{(N)}(r; \phi_{23}) \ge 1 + \sinh^2 R \cdot \frac{q}{2 p_2 p_3}, \quad \cosh D_A^{(N)}(r; \phi_{31}) \ge 1 + \sinh^2 R \cdot \frac{1 - 2p_2}{2 p_3 p_1},$$
     and angles $\theta_1 = 0$, $\theta_2 + \pi = \alpha_2 \in [0, \pi - \phi_{12}]$, $\theta_3 + \pi = \alpha_3 \in [-(\pi - \phi_{31}), \pi - \phi_{31}]$ with $\operatorname{dist}_{S^1}(\alpha_2, \alpha_3) \ge \phi_{23}$:
     $$\cosh h(\theta) \le \min\left(\cosh R, \, \frac{p_1 \cosh D_A^{(N)}(r; |\theta|) + p_2 \cosh D_A^{(N)}(r; \pi - \operatorname{dist}_{S^1}(\theta, \alpha_2)) + p_3 \cosh D_A^{(N)}(r; \pi - \operatorname{dist}_{S^1}(\theta, \alpha_3))}{\cosh R}\right).$$

*Proof.*
(1) Since $b_0 = 0$, we have $u_r(0) = f(0) - \alpha_r g(0) = a_0 \ne 0$. Hence $\psi \not\equiv 0$ (so $R > 0$ and $\psi$ has only finitely many zeros on $C_r$). For every $\theta$ with $\psi(r e^{i\theta}) \ne 0$,
$$|v_r(r e^{i\theta})|^2 = \frac{|u_r(r e^{i\theta})|^2}{|\psi(r e^{i\theta})|^2} = \left(\frac{1}{\tau_0^2} - \eta\right)|u_r(r e^{i\theta})|^2 + (\Delta(\theta) + \eta)|u_r(r e^{i\theta})|^2.$$
Averaging over $\theta \in [-\pi, \pi]$ and applying Jensen's inequality for $\exp$ together with Jensen's formula for the holomorphic function $u_r$ on $|z| \le r$ ($\frac{1}{2\pi}\int_{-\pi}^{\pi} \log|u_r(r e^{i\theta})|^2 \, d\theta \ge \log|u_r(0)|^2 = \log|a_0|^2 = \log p_0$):
$$M_2(r, v_r)^2 \ge \frac{1}{\tilde{\tau}^2} M_2(r, u_r)^2 + \exp\left(\frac{1}{2\pi}\int_{-\pi}^\pi \log(\Delta(\theta) + \eta)\, d\theta + \log p_0\right) = \frac{1}{\tilde{\tau}^2} M_2(r, u_r)^2 + C_\psi p_0.$$
Multiplying through by $\tilde{\tau}^2$ gives (1).

(2) From the proof of Theorem 4.2, $e_0 = \sum_{i=1}^m \lambda_i w_i$ with $m \in \{2, 3\}$, $w_i = (\cosh R, \sinh R \cdot u_i) \in \partial_R \psi(C_r)$ ($u_i \in S^1$), $\lambda_i > 0$, and $p_i := \lambda_i \cosh R > 0$ satisfying $\sum_{i=1}^m p_i = 1$ and $\sum_{i=1}^m p_i u_i = 0$. Taking the Minkowski inner product of $e_0 = \frac{1}{\cosh R} \sum_{i=1}^m p_i w_i$ with $-\psi(r e^{i\theta})$ yields
$$\cosh h(\theta) = \frac{1}{\cosh R} \sum_{i=1}^m p_i \cosh d_{\mathbb{H}}(w_i, \psi(r e^{i\theta})) \le \frac{1}{\cosh R} \sum_{i=1}^m p_i \cosh D_A^{(N)}(r; \operatorname{dist}_{S^1}(\theta, \theta_i)).$$
Since $\operatorname{dist}_{S^1}(\theta, \theta_i) = \pi - \operatorname{dist}_{S^1}(\theta, \theta_i + \pi)$, rotating $S^1$ so $\theta_1 = 0$ and reflecting $S^1$ so $\alpha_2 := \theta_2 + \pi \in [0, \pi]$ gives the stated formulas.
- For $m = 2$: $p_1 u_1 + p_2 u_2 = 0 \implies p_1 = p_2 = \frac{1}{2}$ and $u_2 = -u_1$, so $d_{\mathbb{H}}(w_1, w_2) = 2R \le D_A^{(N)}(r; \pi - \alpha_2)$.
- For $m = 3$: reorder so $p_1 \ge p_2 \ge p_3 > 0$. Then $p_1 = |p_1 u_1| = |-p_2 u_2 - p_3 u_3| \le p_2 + p_3 = 1 - p_1 \implies p_1 \le \frac{1}{2}$, so $q := 1 - 2p_1 \in [0, \frac{1}{3}]$. Moreover $p_3 = 1 - p_1 - p_2 \ge 1 - 2p_1 = q$ and $2p_3 \le p_2 + p_3 = \frac{1+q}{2} \implies p_3 \le \frac{1+q}{4}$. Expanding $|p_1 u_1 + p_2 u_2|^2 = |-p_3 u_3|^2 = p_3^2$ yields
  $$2 p_1 p_2 (1 - u_1 \cdot u_2) = (p_1 + p_2)^2 - p_3^2 = (1 - p_3)^2 - p_3^2 = 1 - 2p_3,$$
  and symmetrically for $(u_2, u_3)$ and $(u_3, u_1)$. Since $\cosh d_{\mathbb{H}}(w_i, w_j) = \cosh^2 R - \sinh^2 R \, (u_i \cdot u_j) = 1 + \sinh^2 R \, (1 - u_i \cdot u_j) \le \cosh D_A^{(N)}(r; \phi_{ij})$, all three pairwise arc inequalities hold. Finally, for any three points on $S^1$, the sum of their three shortest-arc distances $\phi_{12} + \phi_{23} + \phi_{31}$ is at most $2\pi$, and $\operatorname{dist}_{S^1}(\alpha_2, \alpha_3) = \phi_{23}$. $\square$

---

## 6. Unified Moment-Duality Criterion and Analytic Tail Bounds

**Theorem 6.1 (Unified Moment-Duality Criterion).** Fix $c \in [0.25, 1)$ and $R \in (c^2, 1)$. Consider a positive Borel measure on $[c^2, 1]$ of the form
$$d\mu(t) = \sum_{j=1}^{m} w_j \, \delta_{t_j} + \mathbf{1}_{[R, 1]}(t) \, dt$$
with $c^2 = t_1 < t_2 < \dots < t_m = R$, $w_j > 0$, $\eta_j, \delta_j \ge 0$ ($\eta_1 = \delta_1 = 0$), and $\tilde{\tau}_1^2 := 1$. Suppose:
- **(MJ)** For each $j \ge 2$: if $\delta_j = 0$, then $\eta_j = 0$ and $\tilde{\tau}_j^2 = \tau_0^{(N)}(t_j)^2$; if $\delta_j > 0$, then $\tilde{\tau}_j^2 = ((\tau_0^{(N)}(t_j))^{-2} - \eta_j)^{-1} \in (0, 1)$ and $\delta_j \le \tilde{\tau}_j^2 C_{\mathrm{MJ}}(c, \sqrt{t_j}, \eta_j)$.
- **(Tail slope)** $K_{\mathrm{tail}} > 0$ satisfies $1 - \tau_0^{(N)}(t)^2 \ge K_{\mathrm{tail}} (1 - t)$ for all $t \in [R, 1)$.
- **(M0)** $\sum_{j=1}^m w_j \le R$ and $\sum_{j=1}^m w_j (1 + \delta_j) \ge R$.
- **(M1)** $\sum_{j=1}^m w_j t_j^k \ge \frac{R^{k+1}}{k+1}$ for every integer $k \ge 1$.
- **(M2)** $\sum_{j=1}^m w_j \tilde{\tau}_j^2 t_j^k \le \frac{R^{k+1}}{k+1} + K_{\mathrm{tail}} \left(\frac{1 - R^{k+1}}{k+1} - \frac{1 - R^{k+2}}{k+2}\right)$ for every integer $k \ge 1$.

Then $\kappa \ge c$.

*Proof.* Let $f, g \in \mathcal{A}^2(\mathbb{D})$ satisfy $|f| \le |g|$ on $A(c, 1)$, reduced to Case 1 or Case 2 by Section 2. Note that $\int_R^1 t^k \, dt = \frac{1 - R^{k+1}}{k+1}$ and $\int_R^1 (1 - t) t^k \, dt = \frac{1 - R^{k+1}}{k+1} - \frac{1 - R^{k+2}}{k+2}$. Thus (M1) is equivalent to $\int_{c^2}^1 t^k \, d\mu(t) \ge \frac{1}{k+1}$ for all $k \ge 1$, while (M2) implies $\int_{c^2}^1 \tilde{\tau}(t)^2 t^k \, d\mu(t) \le \frac{1}{k+1}$ for all $k \ge 1$ (setting $\tilde{\tau}(t) := \tau_0^{(N)}(t)$ and $\delta(t) := 0$ on $(R, 1]$).
- **In Case 1 ($p_0 = 0$):** At every $t \in [c^2, 1)$, $P(t) \le \tau_0^{(N)}(t)^2 Q(t) \le \tilde{\tau}(t)^2 Q(t)$. For $k = 0$, $\int_{c^2}^1 \tilde{\tau}(t)^2 \, d\mu(t) \le \mu([c^2, 1]) = \sum w_j + (1 - R) \le 1 = \frac{1}{0+1}$ by (M0). By Tonelli's theorem (all terms nonnegative):
  $$\sum_{k=1}^\infty \frac{p_k}{k+1} \le \int_{c^2}^1 P(t) \, d\mu(t) \le \int_{c^2}^1 \tilde{\tau}(t)^2 Q(t) \, d\mu(t) = \sum_{k=0}^\infty q_k \int_{c^2}^1 \tilde{\tau}(t)^2 t^k \, d\mu(t) \le \sum_{k=0}^\infty \frac{q_k}{k+1}.$$
- **In Case 2 ($q_0 = 0$, $p_0 = |a_0|^2 > 0$):** By Lemma 5.1 and Theorem 5.2, $P(t) + \delta(t) p_0 \le \tilde{\tau}(t)^2 Q(t)$ for all $t \in [c^2, 1)$. By (M0), $\mu([c^2, 1]) + \sum_{j=1}^m w_j \delta_j = \sum_{j=1}^m w_j(1 + \delta_j) + (1 - R) \ge 1$. Applying Tonelli's theorem:
  $$p_0 + \sum_{k=1}^\infty \frac{p_k}{k+1} \le p_0 \int_{c^2}^1 (1 + \delta(t)) \, d\mu(t) + \sum_{k=1}^\infty p_k \int_{c^2}^1 t^k \, d\mu(t) = \int_{c^2}^1 (P(t) + \delta(t)p_0) \, d\mu(t) \le \int_{c^2}^1 \tilde{\tau}(t)^2 Q(t) \, d\mu(t) \le \sum_{k=1}^\infty \frac{q_k}{k+1}.$$
In both cases, $\|f\|_2^2 - \|g\|_2^2 = \sum_{k=0}^\infty \frac{p_k - q_k}{k+1} \le 0$, so $\|f\|_2 \le \|g\|_2$. $\square$

**Lemma 6.2 (Elementary Analytic Tail Slope and Large-$k$ Tails).**
1. *(Tail slope on $[R, 1)$).* For $t \in [R, 1)$, let $u := \pi - x = \frac{\pi}{2L}\log(1/t) \in (0, u_{\max}]$ where $u_{\max} := \frac{\pi}{2L}\log(1/R) < \frac{\pi}{2}$. Since $\log(1/t) \ge 1 - t$ and $\sin u \ge \frac{\sin u_{\max}}{u_{\max}} u$, we have $\sin x \ge \alpha_0 (1 - t)$ with $\alpha_0 := \frac{\sin u_{\max}}{u_{\max}} \frac{\pi}{2L}$. Retaining only $n \in \{0, -1\}$ in $g_A^{(N)}$ with $s_0 := \sinh(\frac{\pi^2}{2L})$ gives
   $$e^{G_N(t)} \ge \left(1 + \frac{\sin^2 x}{s_0^2}\right)\left(1 + \frac{\sin^2 x}{s_0^2 + 1}\right) \ge 1 + \beta_0 \sin^2 x, \qquad \beta_0 := \frac{1}{s_0^2} + \frac{1}{s_0^2 + 1}.$$
   Hence $1 - d_A^{(N)}(t)^2 = 1 - e^{-2G_N(t)} \ge \frac{2\beta_0 \sin^2 x}{1 + 2\beta_0 \sin^2 x} \ge \gamma_0^2 \sin^2 x$, where $\gamma_0 := \sqrt{\frac{2\beta_0}{1 + 2\beta_0 \sin^2 u_{\max}}}$. Setting $s(t) := \sqrt{1 - d_A^{(N)}(t)^2} \ge \gamma_0 \alpha_0 (1 - t)$ and using that $s \mapsto \frac{2s}{1+s}$ is increasing on $[0, 1]$ gives
   $$1 - \tau_0^{(N)}(t)^2 = \frac{2 s(t)}{1 + s(t)} \ge \frac{2 \gamma_0 \alpha_0}{1 + \gamma_0 \alpha_0 (1 - R)} (1 - t) \qquad \forall t \in [R, 1).$$
   *(For the historical `strip_jung` calibration mode, the same derivation with $S(t) = \frac{2}{\sqrt{3}}\frac{d_2}{\sqrt{1-d_2^2}} \le \frac{\sqrt{2/3}\,s_0}{\alpha_0(1-t)} =: \frac{S_{\mathrm{coeff}}}{1-t}$ and $1 - \tau^2 = \frac{2}{1 + \sqrt{1+S^2}}$ gives $1 - \tau^2 \ge \frac{2 / S_{\mathrm{coeff}}}{1 + (1 + 1/(2 S_{\min}))(1-R)/S_{\mathrm{coeff}}}(1 - t)$ with $S_{\min} := S_{\mathrm{coeff}}/(1 - R)$.)*
2. *(First-moment tail $k \ge K_1$).* Because $t_m = R$ and $w_j > 0$, if $w_m (K_1 + 1) \ge R$ then for all $k \ge K_1$: $\sum_{j=1}^m w_j t_j^k \ge w_m R^k \ge \frac{R^{k+1}}{k+1}$.
3. *(Second-moment tail $k \ge K_2$).* Choose $R < R_1 < R_2 < 1$. For all $k \ge K_2$,
   $$\sum_{j=1}^m w_j \tilde{\tau}_j^2 t_j^k \le \sum_{j=1}^m w_j t_j^k \le R_1^k \sum_{j=1}^m w_j \left(\frac{t_j}{R_1}\right)^{K_2},$$
   while
   $$K_{\mathrm{tail}} \int_R^1 (1 - t) t^k \, dt \ge K_{\mathrm{tail}} \int_{R_1}^{R_2} (1 - t) t^k \, dt \ge K_{\mathrm{tail}} (R_2 - R_1)(1 - R_2) R_1^k.$$
   Therefore, verifying the single inequality $\sum_{j=1}^m w_j (t_j / R_1)^{K_2} < K_{\mathrm{tail}} (R_2 - R_1)(1 - R_2)$ establishes (M2) for every integer $k \ge K_2$. $\square$

---

## 7. Certified Results, Historical Calibration, and Negative Controls

Running both independent verifiers (`verify_arb.py` at 256-bit Arb ball arithmetic and `verify_mpfr.c` at 320-bit directed-rounding MPFR interval arithmetic) via `./replay.sh` produces identical verified margins:

| Certificate | Bound $c$ | Mechanism | Atoms | $K_1$ | $K_2$ | Min Rel. M1 Margin | Min Rel. M2 Margin | Arb-256 | MPFR-320 |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: | :---: |
| `cal_wikstrom_0.4263` | $4263/10000 = 0.4263$ | 2-zero strip + Jung | 15 | 18,941 | 27,503 | $+3.747\times 10^{-5}$ ($k=371$) | $+3.661\times 10^{-5}$ ($k=5307$) | PASS | PASS |
| `cal_pinho_0.432` | $54/125 = 0.4320$ | Exact Pinho (2026) 12 atoms | 12 | 31,279 | 24,000 | $+2.096\times 10^{-6}$ ($k=5714$) | $+2.285\times 10^{-7}$ ($k=8502$) | PASS | PASS |
| `cal_kirszbraun_0.446` | $223/500 = 0.4460$ | Exact $d_A$ + Kirszbraun | 19 | 17,376 | 27,227 | $+1.588\times 10^{-6}$ ($k=8471$) | $+2.084\times 10^{-6}$ ($k=5057$) | PASS | PASS |
| **`record_0.4505`** | **$901/2000 = 0.4505$** | **Exact $d_A$ + Kirszbraun + Minkowski–Jensen** | **12** | **14,510** | **27,308** | **$+1.174\times 10^{-5}$ ($k=6734$)** | **$+1.174\times 10^{-5}$ ($k=1103$)** | **PASS** | **PASS** |

For `record_0.4505`, total measure mass is $\mu([c^2, 1]) \approx 0.99239187 < 1$, Case-2 zeroth moment is $\mu([c^2, 1]) + \sum w_j \delta_j \approx 1.00001186 > 1$, the $K_2$ tail ratio is $6.867 \times 10^{-5} < 1$, and all 5 Minkowski–Jensen bonus atoms (`t = 304779/500000 = 0.609558`, `836521/1000000 = 0.836521`, `46529/50000 = 0.930580`, `193773/200000 = 0.968865`, `39407/40000 = 0.985175`) pass with strictly positive certified lower-bound margins.

Twelve distinct tampered negative controls (`neg01`–`neg12`, testing inflated $c$, overstated $K_{\mathrm{tail}}$, inflated Minkowski–Jensen $\delta_1$, M0 deficit, M0 mass overflow, M1 violation, M2 violation, broken $K_1$ tail, broken $K_2$ tail, negative atom weight, boundary bonus at $t_0 = c^2$, and mode/bonus mismatch) are rejected **12/12** by both Verifier A and Verifier B.
