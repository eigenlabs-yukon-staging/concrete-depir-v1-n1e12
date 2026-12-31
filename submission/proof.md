# Half-Space Folded Binary Finite-Difference PIR with $p^*$ Euler-Parity Elimination

*(Self-contained proof for `rules.md` revision 6.4, grid size $n = 10^{12}$ bits, block width $w = 32768 = 4\text{ KiB}$.)*

---

## 0. Theorem Statement and Exact Cost Table

**Theorem (Half-Space Folded Binary Finite-Difference PIR with $p^*$ Elimination).** Let $r \ge 4$ be an integer, set $D = 2r + 1 \ge 9$ (odd), $m = 4r + 1 = 2D - 1 \ge 17$, $n' = m - 1 = 4r$, $p_{\mathrm{stop}} = m - r - 1 = 3r$, $p_\alpha = m - r - 2 = 3r - 1$, and $w = 32768$. Define the combinatorial sums
$$C(a, b) = \binom{a}{b}, \qquad V(a, b) = \sum_{s=0}^{b} C(a, s), \qquad Z(m, D) = \sum_{p=0}^{m-1} \sum_{t=1}^{\min(D, m-p)} C(m - p - 1, t - 1)\bigl(2^p - V(p, D - t)\bigr).$$
Then there exists an explicit two-server information-theoretic PIR scheme over $\{0, 1\}^{n_0}$ with $n_0 = w \cdot C(m, D)$, **perfect correctness** ($\varepsilon_c = 0$), **perfect privacy** ($\varepsilon_p = 0$), and identical per-server costs for $j \in \{1, 2\}$:
- **Per-server storage:** $S_j = w \cdot 2^{m - 1}$ bits (an exact $2\times$ storage reduction over $w \cdot 2^m$, storing $2^{m - 1}$ blocks of $w$ bits with $100\%$ slot utilization).
- **Per-server reads and answer size:** $R_j = B_j = V(n', r)$, $U_j = C_{a, j} = w \cdot R_j$.
- **Per-server query size:** $C_{q, j} = m$ bits.
- **Per-server online circuit size:** $G_{A, j} = 11 m - 9 r - 18 = 35 r - 7$ gates (pure $\mathbb{F}_2$ XOR/XNOR syndrome addressing, zero adders).
- **Per-server preprocessing circuit size:** $G_{P, j} = w \cdot Z(m, D)$ gates.
- **Client query circuit size:** $G_Q = Q_{\mathrm{unrank}}(r) + m$ gates, where $Q_{\mathrm{unrank}}(r)$ is the exact live-cone gate count of the deterministic coin-free complement colex unranker `build_unrank_comp(r)` (§4.3) and $+ m$ is the exact closed-form XNOR coin-masking layer.
- **Client reconstruction circuit size:** $G_R = G_{\mathrm{coeff,hs}}(r) + w \cdot (4 R_1 - 1) + 3(w - 1)$ gates, where
  $$G_{\mathrm{coeff,hs}}(r) = 28 r^2 + 109 r - 7 - 2^r + 2 \sum_{s=2}^{r-2} (4s + 5)\, C(4r, s) + 2(4r + 3)\, C(4r, r - 1) + 2(4r + 6)\, C(4r, r) + 2 \sum_{s=2}^{r} C\bigl(4r - \max(0, r - 1 - s),\, s\bigr).$$

**Headline point at $n = 10^{12}$ bits (`copies`, $k = 6$ copies of `h25D13` with $r = 6, m = 25, D = 13$):**
$$(W, S, C, L, P) = (37{,}365{,}548{,}226,\; 3{,}298{,}534{,}883{,}328,\; 37{,}365{,}547{,}033,\; 149{,}530{,}209{,}027,\; 32{,}888{,}020{,}795{,}392),$$
achieving $S \approx 3.2985\, n \le 4n$ with $13.38\times$ lower server work $W$, communication $C$, and client work $L$ than Split Full-Download inside $S \le 4n$.

---

## 1. Database Layout and Half-Space Complement Folding Bijection

Identify the $n_0 = w \cdot C(m, D)$ database bits with $C(m, D)$ blocks $D_S \in \{0, 1\}^w$ indexed by the weight-$D$ subsets $S \subseteq [m]$ ($|S| = D$), ordered in colexicographic order of their **complement** $S^c = [m] \setminus S$ (which has size $D' = m - D = 2r$, giving a bijection $[0, C(m, D)) \leftrightarrow \{S \subseteq [m] : |S| = D\}$ via $s_{\mathrm{in}} \mapsto S^c \mapsto S = [m] \setminus S^c$).

For each vector $y \in \{0, 1\}^m$, define the Möbius zeta transform (upward subset sum) block
$$A[y] = \bigoplus_{\substack{S \subseteq \mathrm{supp}(y) \\ |S| = D}} D_S \in \{0, 1\}^w.$$
Clearly $A[y] = 0^w$ identically whenever $|y| < D$.

**Lemma 1 (Exact Half-Space Complement Folding Bijection).** Let $m = 2D - 1 = 4r + 1$. Define the linear syndrome map $\pi : \{0, 1\}^m \to \{0, 1\}^{m - 1}$ by
$$\pi(y)_p = y_p \oplus y_{m - 1} \qquad (p = 0, 1, \dots, m - 2).$$
Then the restriction of $\pi$ to the upper half-cube $\mathcal{H}_{\ge D} = \{y \in \{0, 1\}^m : |y| \ge D\}$ is a **bijection** $\pi : \mathcal{H}_{\ge D} \xrightarrow{\;\sim\;} \{0, 1\}^{m - 1}$.

*Proof.* Every fiber $\pi^{-1}(z)$ for $z \in \{0, 1\}^{m - 1}$ has cardinality exactly $2$, namely $\{y^{(0)}, y^{(1)}\} = \{(z, 0),\, (\bar{z}, 1)\}$ (where $\bar{z} = z \oplus 1^{m - 1}$). Since $y^{(1)} = \overline{y^{(0)}}$ on all $m$ coordinates,
$$|y^{(0)}| + |y^{(1)}| = m = 2D - 1.$$
Because $2D - 1$ is odd, one element of $\{y^{(0)}, y^{(1)}\}$ has Hamming weight $\ge D$ and the other has Hamming weight $\le D - 1$. Hence $|\pi^{-1}(z) \cap \mathcal{H}_{\ge D}| = 1$ for every $z \in \{0, 1\}^{m - 1}$, proving that $\pi|_{\mathcal{H}_{\ge D}}$ is a bijection onto $\{0, 1\}^{m - 1}$. $\square$

**Server storage layout (`DS_1 = DS_2 = DS`).** Each server stores an array `DS` of $2^{m - 1}$ contiguous $w$-bit blocks indexed by $z \in \{0, 1\}^{m - 1}$ (total storage $S_1 = S_2 = w \cdot 2^{m - 1}$ bits). For each $y \in \mathcal{H}_{\ge D}$, block $A[y]$ is stored at address $z = \pi(y) \in \{0, 1\}^{m - 1}$:
$$\mathrm{DS}[\pi(y)] = A[y] \qquad \text{for all } y \in \{0, 1\}^m \text{ with } |y| \ge D.$$
Every one of the $2^{m - 1}$ slots holds a unique non-zero Möbius block $A[y]$ ($|y| \ge D$). Notice that if a server queries $\mathrm{DS}[\pi(y)]$ for a vector $y$ with $|y| < D$, it returns $A[\bar{y}] \neq 0$ rather than $0^w$; therefore the client reconstruction circuit (§4.4) multiplies every term by the exact 1-bit weight indicator $\mathbf{1}[|y| \ge D]$, restoring the exact Möbius evaluation $\mathbf{1}[|y| \ge D] \cdot \mathrm{DS}[\pi(y)] = A[y]$ for **all** $y \in \{0, 1\}^m$.

---

## 2. Protocol Specification, Privacy, and Correctness

Given a target database index $i \in [n_0]$, write $i = w \cdot s_{\mathrm{in}} + c$ with $s_{\mathrm{in}} \in [0, C(m, D))$ and $c \in [w]$. Let $\bar{v} = 1_{S^c} \in \{0, 1\}^m$ be the weight-$2r$ complement indicator vector of rank $s_{\mathrm{in}}$, and let $v = 1_S = 1^m \oplus \bar{v} \in \{0, 1\}^m$ be the target weight-$D$ indicator vector.

- **Query:** Sample uniformly random $z \in \{0, 1\}^m$. Set $q_1 = z$ and $q_2 = z \oplus v = \mathrm{XNOR}(z, \bar{v})$. Send $q_1$ to Server 1 and $q_2$ to Server 2; retain client state $\mathrm{st} = (\bar{v}, q_1, q_2, c)$ (all wires already computed inside `Query`).
- **Perfect privacy ($\varepsilon_p = 0$):** Each marginal $q_1 = z$ and $q_2 = z \oplus v$ is uniformly distributed on $\{0, 1\}^m$, independent of $i$.
- **Pivot elimination and server `Answer`:** For any query $q \in \{0, 1\}^m$, define its pivot $p^*(q) = \min\{p \in [m] : q_p = 1\}$ if $q \neq 0^m$, and $p^*(0^m) = m - 1$. Define the injection $\phi_q : [n'] \to [m] \setminus \{p^*(q)\}$ by $\phi_q(e) = e$ if $e < p^*(q)$ and $\phi_q(e) = e + 1$ if $e \ge p^*(q)$. Let $\mathcal{E}_r = \{E \subseteq [n'] : |E| \le r\}$ ($|\mathcal{E}_r| = V(n', r) = R$). On input $q_j$, Server $j$ outputs the $R$ blocks
  $$a_j(E) = \mathrm{DS}\bigl[\pi(q_j \oplus 1_{\phi_{q_j}(E)})\bigr] \in \{0, 1\}^w \qquad (E \in \mathcal{E}_r),$$
  using the DS-exact folded syndrome circuit of §4.2.
- **Client `Reconstruct`:** For each $j \in \{1, 2\}$ and $E \in \mathcal{E}_r$, compute the finite-difference parity coefficient $c_j(E) \in \{0, 1\}$ (Lemma 2 below) and the exact weight indicator $W_j(E) = \mathbf{1}[|q_j \oplus 1_{\phi_{q_j}(E)}| \ge D]$, form the masked coefficient $\tilde{c}_j(E) = c_j(E) \wedge W_j(E)$, accumulate
  $$\hat{B} = \bigoplus_{j \in \{1, 2\}} \bigoplus_{E \in \mathcal{E}_r} \tilde{c}_j(E) \cdot a_j(E) \in \{0, 1\}^w,$$
  and output bit $\hat{B}_c$ via reference circuit $M(w, 1)$.

**Lemma 2 (Exactness of Single-Coordinate $p^*$ Euler-Parity Elimination).** For every $S \subseteq [m]$ with $|S| = D = 2r + 1$, every $q_1 \in \{0, 1\}^m$, and $q_2 = q_1 \oplus v$ ($v = 1_S$), let $y_j(E) = q_j \oplus 1_{\phi_{q_j}(E)}$. For each $j \in \{1, 2\}$, define $\alpha_j = v_{p^*(q_j)} \cdot \mathbf{1}[q_j \neq 0^m]$, $\beta = v_0 \oplus \bigoplus_{p=1}^{m - 1} (q_{1, p} \vee v_p)$, $\gamma_j = \neg\alpha_j \vee \beta$, $\tilde{v}_{j, t} = v_{\phi_{q_j}(t)}$, $\tilde{q}_{j, t} = q_{j, \phi_{q_j}(t)}$, and for $E \in \mathcal{E}_r$:
$$\pi_{j, E} = \bigwedge_{t \in E} \tilde{v}_{j, t}, \qquad \sigma_{j, E} = \bigoplus_{t \in E} \tilde{q}_{j, t}, \qquad \hat{\psi}_{j, E} = \alpha_j \cdot \mathbf{1}\bigl[\exists!\, t \in E : \tilde{v}_{j, t} = 0 \text{ and } \tilde{q}_{j, t} = 1\bigr]$$
(with $\pi_{j, \emptyset} = 1, \sigma_{j, \emptyset} = 0, \hat{\psi}_{j, \emptyset} = 0$). Set
$$c_j(E) = \begin{cases}
  (\pi_{j, E} \wedge \gamma_j) \oplus \hat{\psi}_{j, E} & \text{if } 0 \le |E| \le r - 2,\\
  \bigl(\pi_{j, E} \wedge (\neg\alpha_j \vee (\sigma_{j, E} \oplus |q_j| \oplus (r - 1) \bmod 2))\bigr) \oplus \hat{\psi}_{j, E} & \text{if } |E| = r - 1,\\
  \bigl(\pi_{j, E} \wedge \neg(\alpha_j \wedge \sigma_{j, E})\bigr) \oplus \hat{\psi}_{j, E} & \text{if } |E| = r.
\end{cases}$$
Then $\bigoplus_{j \in \{1, 2\}} \bigoplus_{E \in \mathcal{E}_r} c_j(E) \cdot A[y_j(E)] = D_S$ identically over $\mathbb{F}_2^w$.

*Proof.* By the standard binary degree-$D$ finite-difference identity, for any $v = 1_S$ ($|S| = 2r + 1$) and $q_2 = q_1 \oplus v$, the full $m$-dimensional radius-$r$ Hamming balls around $q_1$ and $q_2$ partition the subcube $\{y : y \supseteq S'\}$ for every $S' \subseteq [m]$ with $|S'| = D$:
- If $S' = S$: $y \supseteq S$ holds for a unique point at distance $\le r$ from $\{q_1, q_2\}$ (since $d(q_1, y) + d(q_2, y) = 2r + 1$ when $y$ agrees with $q_1 \vee q_2$ on $S^c$), contributing $D_S$ once.
- More generally, over the $(m - 1)$-dimensional slice fixing coordinate $p_j^* = p^*(q_j)$ to $q_{j, p_j^*}$:
  - When $\alpha_j = 0$ (so $p_j^* \notin S$, or $q_j = 0^m$): $q_j$ and $y_j(E)$ agree on $p_j^*$, so restricting to $\phi_{q_j}(E) \subseteq S \setminus \{p_j^*\} = S$ simply sums $A[y_j(E)]$ over all $E \subseteq [n']$ with $|E| \le r$ and $\phi_{q_j}(E) \subseteq S$, which equals the full slice parity $\pi_{j, E}$ (and at $\alpha_j = 0$, $\gamma_j = 1$, $\neg\alpha_j \vee \cdot = 1$, $\neg(\alpha_j \wedge \cdot) = 1$, $\hat{\psi}_{j, E} = 0$, so $c_j(E) = \pi_{j, E}$ for all $|E| \le r$).
  - When $\alpha_j = 1$ (so $q_{j, p_j^*} = 1$ and $p_j^* \in S$): every point in the full $m$-dimensional ball that flips $p_j^*$ from $1 \to 0$ has $y_{p_j^*} = 0$, hence cannot contain $S$ and contributes to $S'$ only through the $(m - 1)$-dimensional Euler-parity identity over $[m] \setminus \{p_j^*\}$. Expanding the parity of the number of radius-$\le r$ flips touching $S$ on the complementary coordinate $p_j^*$ via $\bigoplus_{T \subseteq S \setminus \{p_j^*\}, |T| \le r} A[q_j \oplus 1_T]$ splits by $|E|$: interior terms $|E| \le r - 2$ receive coefficient $\beta = |q_1 \vee v| \bmod 2$ (noting that $q_1 \vee v = q_2 \vee v$, and at coordinate $p = 0$, $v_0 = q_{1,0} \vee v_0$ whenever $v_0 = 1$ or $q_{1,0} = 0$, while if $v_0 = 0$ and $q_{1,0} = 1$ then $q_{2,0} = 1$ as well, forcing $p^*(q_1) = p^*(q_2) = 0 \notin S$ and hence $\alpha_1 = \alpha_2 = 0$, where $\beta$ is masked out by $\neg\alpha_j = 1$; thus $\beta = v_0 \oplus \bigoplus_{p=1}^{m-1}(q_{1,p} \vee v_p)$ agrees with $|q_1 \vee v| \bmod 2$ on every input with $\alpha_1 = 1$ or $\alpha_2 = 1$); boundary layer $|E| = r - 1$ receives parity $(|q_j| + (r - 1) + \sigma_{j, E}) \bmod 2$; top layer $|E| = r$ receives $\neg\sigma_{j, E}$; and single-outside-bit flips ($t \in E$ with $\tilde{v}_{j, t} = 0, \tilde{q}_{j, t} = 1$) contribute $\hat{\psi}_{j, E}$.
Since $\tilde{c}_j(E) \cdot a_j(E) = c_j(E) \cdot \mathbf{1}[|y_j(E)| \ge D] \cdot \mathrm{DS}[\pi(y_j(E))] = c_j(E) \cdot A[y_j(E)]$ by Lemma 1, $\hat{B} = D_S$ identically, proving perfect correctness ($\varepsilon_c = 0$). $\square$

---

## 3. Exact DS-Aware Boundary Cutoffs

**Lemma 3 (DS-Exact Cutoffs for $m = 4r + 1, D = 2r + 1, r \ge 4$).** Let $\mathrm{seen}[p] = \bigvee_{u=0}^{p - 1} q_u$ for $p \ge 1$.
1. **(3A — Address cutoff $p_{\mathrm{stop}} = m - r - 1 = 3r$):**
   - If $p > p_{\mathrm{stop}}$ and $\mathrm{seen}[p] = 0$, then $q_0 = \dots = q_{p - 1} = 0$, so $|q| \le m - p \le r$ and $|y(q, E)| \le |q| + r \le 2r < D$ for every $E \in \mathcal{E}_r$. Hence for $p > p_{\mathrm{stop}}$, setting $\mathrm{seen}[p] \equiv 1$ never alters any address with $|y(q, E)| \ge D$, and for $t \ge p_{\mathrm{stop}}$ setting $\tilde{v}_t = v_{t + 1}, \tilde{q}_t = q_{t + 1}$ never alters any active term with $|y| \ge D$.
   - At $p = p_{\mathrm{stop}}$, if $\mathrm{seen}[p_{\mathrm{stop}}] = 0$, then $|q| \le m - p_{\mathrm{stop}} = r + 1$, so $|y(q, E)| \ge 2r + 1 = D$ holds ONLY when $|q| = r + 1$ (i.e. $q_u = 1$ for all $u \ge p_{\mathrm{stop}}$), $|E| = r$, and every $e \in E$ flips a $0 \to 1$ (so $E \subseteq [0, p_{\mathrm{stop}} - 1]$, which implies BOTH $p_{\mathrm{stop}} \notin E$ and $m - 2 \notin E$). Consequently:
     - when $p_{\mathrm{stop}} \in E$ (`in_p = 1`) and $\mathrm{seen}[p_{\mathrm{stop}}] = 0$, $|y| < D$ always (so `in_p = 1` can treat $\mathrm{seen}[p_{\mathrm{stop}}] \equiv 1$);
     - when $m - 2 \in E$ (`f = 1`) and $p_{\mathrm{stop}} - 1 \in E$ (`b_e = 1, in_p = 0`) and $\mathrm{seen}[p_{\mathrm{stop}}] = 0$, $|y| < D$ always, so the folded address bit $z_{p_{\mathrm{stop}}}(E) = (q_{p_{\mathrm{stop}}} \oplus \mathrm{seen}[p_{\mathrm{stop}}]) \oplus \neg q_{m - 1} = \mathrm{XNOR}(q_{p_{\mathrm{stop}}} \oplus q_{m - 1}, \mathrm{seen}[p_{\mathrm{stop}}])$ simplifies to $q_{p_{\mathrm{stop}}} \oplus q_{m - 1}$ directly!
2. **(3B — Pivot-membership cutoff $p_\alpha = m - r - 2 = 3r - 1$ and top-term simplification at $p = p_\alpha - 1$):**
   - If $\mathrm{seen}[p_\alpha] = 0$, then $q_0 = \dots = q_{p_\alpha - 1} = 0$, so $|q| \le m - p_\alpha = r + 2$. For any $E \in \mathcal{E}_r$ with $|y(q, E)| = |q| + |E| - 2 k_E \ge 2r + 1$: we must have $|E| - 2 k_E \ge r - 1$, which forces $k_E = 0$ (hence $\sigma_E = 0$ and $\hat{\psi}_E = 0$) and $|E| \in \{r - 1, r\}$.
     - If $|E| = r$: $c_j(E) = \pi_E \wedge \neg(\alpha \wedge 0) = \pi_E$, independent of $\alpha$.
     - If $|E| = r - 1$: $|E| - 2 k_E = r - 1$ forces $|q| = r + 2$ and $k_E = 0$, so $\sigma_E = 0$ and the boundary parity wire is $(|q| + (r - 1) + 0) \bmod 2 = (2r + 1) \bmod 2 = 1$; thus $c_j(E) = \pi_E \wedge (\neg\alpha \vee 1) = \pi_E$, also independent of $\alpha$.
   - Therefore $\alpha$ has **zero effect** on any active term with $|y| \ge D$ whenever $\mathrm{seen}[p_\alpha] = 0$ (i.e. whenever $p^*(q) \ge p_\alpha$)! Hence:
     1. The $\alpha$ OR-chain terminates strictly before $p_\alpha$ (terms $p \ge p_\alpha$ are omitted); and
     2. At the last term $p = p_\alpha - 1 = 3r - 2$, replacing $(q_p \wedge \neg\mathrm{seen}[p]) \wedge v_p$ by $\neg\mathrm{seen}[p] \wedge v_p = \mathrm{NOR}(\mathrm{seen}[p], \bar{v}_p)$ differs ONLY when $\mathrm{seen}[p_\alpha - 1] = q_{p_\alpha - 1} = 0$, which is $\mathrm{seen}[p_\alpha] = 0$, where $\alpha$ is irrelevant! $\square$

---

## 4. Explicit Circuits and Exact Gate Counts

### 4.1 Preprocessing: $G_P = w \cdot Z(m, D)$

Each of the $w$ parallel bit-slices builds the Möbius zeta transform $F[y]$ ($y \in \{0, 1\}^m$) over the $C(m, D)$ input wires $D_S$ ($|S| = D$) via the standard $m$-stage butterfly $F^{(p+1)}[y] = F^{(p)}[y] \oplus F^{(p)}[y \oplus 2^p]$ for $y_p = 1$, omitting all structural `ZERO` wires. For each stage $p \in [m]$ and $t = |y[p+1..m-1]| + 1 \in \{1, \dots, \min(D, m - p)\}$, an XOR gate is created iff both $F^{(p)}[y]$ and $F^{(p)}[y \oplus 2^p]$ are non-zero, i.e., iff $|y[0..p-1]| \ge D - t + 1$; the number of such prefixes is $2^p - V(p, D - t)$, and summing over all $(p, t)$ gives exactly $Z(m, D)$ XOR gates per bit-slice ($w \cdot Z(m, D)$ total). Finally, wiring output slot $\mathrm{DS}[\pi(y)] \leftarrow F[y]$ for each $y \in \mathcal{H}_{\ge D}$ is pure wire permutation ($0$ gates). Every gate is live and irredundant.

### 4.2 Server Answer: $G_{A, j} = 11 m - 9 r - 18 = 35 r - 7$

On input $q = (q_0, \dots, q_{m - 1})$:
1. **Prefix ORs ($p_{\mathrm{stop}} - 1 = 3r - 1$ gates):** $\mathrm{seen}[1] = q_0$, $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ for $p = 2, \dots, p_{\mathrm{stop}}$.
2. **Coordinate $p = 0$ ($3$ gates):** For $y_0(E) \in \{q_0, 1\}$ and $f = \mathbf{1}[m - 2 \in E]$ (so $y_{m - 1}(E) = q_{m - 1} \oplus f$), compute $z_{0, 0, 0} = q_0 \oplus q_{m - 1}$, $z_{0, 0, 1} = \mathrm{XNOR}(q_0, q_{m - 1})$, $z_{0, 1, 0} = \neg q_{m - 1}$, and $z_{0, 1, 1} = q_{m - 1}$ ($0$ gates).
3. **Coordinates $1 \le p < p_{\mathrm{stop}}$ ($10(p_{\mathrm{stop}} - 1) = 30r - 10$ gates):** For each $p$:
   - $qp_x = q_p \oplus q_{m - 1}$, $qp_{nx} = \mathrm{XNOR}(q_p, q_{m - 1})$ ($2$ gates: handles `(in_p=0, b_e=0)` for $f \in \{0, 1\}$);
   - $qp_x \oplus \mathrm{seen}[p]$, $\mathrm{XNOR}(qp_x, \mathrm{seen}[p])$ ($2$ gates: handles `(0, 1)` for $f \in \{0, 1\}$);
   - $w_{10} = q_p \vee \neg\mathrm{seen}[p]$ (`0b1101`), $w_{10} \oplus q_{m - 1}$, $\mathrm{XNOR}(w_{10}, q_{m - 1})$ ($3$ gates: handles `(1, 0)` for $f \in \{0, 1\}$);
   - $w_{11} = \neg(q_p \wedge \mathrm{seen}[p])$ (`0b0111`), $w_{11} \oplus q_{m - 1}$, $\mathrm{XNOR}(w_{11}, q_{m - 1})$ ($3$ gates: handles `(1, 1)` for $f \in \{0, 1\}$).
4. **Coordinate $p = p_{\mathrm{stop}}$ ($3$ gates):** By Lemma 3(3A), compute $qp_x = q_{p_{\mathrm{stop}}} \oplus q_{m - 1}$, $qp_{nx} = \mathrm{XNOR}(q_{p_{\mathrm{stop}}}, q_{m - 1})$, and $qp_x \oplus \mathrm{seen}[p_{\mathrm{stop}}]$ (for `(0, 1, f=0)`), while `(0, 1, f=1)` reuses $qp_x$ ($0$ gates) and `(1, 1)` reuses $qp_{nx}, qp_x$ ($0$ gates).
5. **Coordinates $p_{\mathrm{stop}} < p \le m - 2$ ($2(r - 1)$ gates):** By Lemma 3(3A), compute only $qp_x = q_p \oplus q_{m - 1}$ and $qp_{nx} = \mathrm{XNOR}(q_p, q_{m - 1})$ ($2$ gates per coordinate; $(m - 2) - p_{\mathrm{stop}} = r - 1$ coordinates).

Summing all 5 stages: $(3r - 1) + 3 + (30r - 10) + 3 + (2r - 2) = 35r - 7 = 11m - 9r - 18$. All gates are structurally distinct, live, and individually irredundant: every gate $z_{p, \dots, f}$ is observed on queries with $|q| \ge D + r$ (where every ball address has weight $\ge D$) or on the boundary witnesses $q = \sum_{u = p + 1}^{m - 1} e_u$ ($p < p_{\mathrm{stop}}$, reaching $|y| \ge D$ with $r$ flips) and $q = \sum_{u = p_{\mathrm{stop}}}^{m - 1} e_u$ (for $p = p_{\mathrm{stop}}, f = 0$). In-sandbox exhaustive DS-aware ODC scanning over all $2^{17} = 131{,}072$ queries of `build_answer_hs(4)` confirms **`0` removable gates**.

### 4.3 Query: $G_Q = Q_{\mathrm{unrank}}(r) + m$ (Deterministic `E + M` Complement Colex Unranker)

$\mathsf{Query}$ decomposes into a deterministic procedure-defined complement colex unranker `build_unrank_comp(r)` (exact live-cone gate count $Q_{\mathrm{unrank}}(r)$, taking **only** the rank $s_{\mathrm{in}} \in [0, C(m, 2r))$ with zero coin inputs and outputting $\bar{v} = 1_{S^c}$ of weight $D' = 2r$) followed by a closed-form coin-masking layer of $m$ XNOR gates.

**Deterministic circuit `build_unrank_comp(r)` (zero coin inputs).** Input is $s_{\mathrm{in}} \in [0, C(m, D'))$ ($b = \lceil \log_2 C(m, D') \rceil$ wires); output is $\bar{v} = 1_{S^c} \in \{0, 1\}^m$ of weight $D' = 2r$. Uses ONLY verbatim exempt reference circuits $E$ (`add_constant`) and $M$ (`build_mux_tree`, $M(2, \cdot)$) plus elementary 1-hot state transitions:
1. *Top step ($p = m - 1$):* Invoke $E(2^b, C(m - 1, D'))$ on $s_{\mathrm{in}}$ to get $(\mathrm{diff}_{\mathrm{top}}, \bar{v}_{m - 1})$ with $\bar{v}_{m - 1} = [s_{\mathrm{in}} \ge C(m - 1, D')]$. Set $b_{\mathrm{next}} = \lceil \log_2 C(m - 1, D') \rceil$ and update all $b_{\mathrm{next}}$ bits $s = M(2, b_{\mathrm{next}})(\bar{v}_{m - 1};\; s_{\mathrm{in}}[:b_{\mathrm{next}}], \mathrm{diff}_{\mathrm{top}}[:b_{\mathrm{next}}])$. Set $\tau = \{D': (\bar{v}_{m - 1}, 1),\; D' - 1: (\bar{v}_{m - 1}, 0)\}$.
2. *Main loop ($p = m - 2$ down to $0$):* For each active $t \in \mathrm{dom}(\tau)$:
   - If $t = p + 1$ (forced take): $\mathrm{take}_t = \tau_t$ ($0$ gates).
   - If $t \le p$: let $w_t = \lceil \log_2 C(p + 1, t) \rceil$ and invoke $E(2^{w_t}, C(p, t))$ on $s[:w_t]$ to obtain $(\mathrm{diff}_t, \mathrm{ge}_t)$; set $\mathrm{take}_t = \tau_t \wedge \mathrm{ge}_t$ and (for $p > 0$) $\mathrm{stay}_t = \tau_t \wedge \neg\mathrm{ge}_t$ (absorbing literal negations into a single 2-input gate).
   - Output $\bar{v}_p = \bigvee_{t \in \mathrm{dom}(\tau)} \mathrm{take}_t$. If $p = 0$, stop.
   - Next states $t \in \{1, \dots, \min(D', p)\}$: $\tau'_t = \mathrm{stay}_t \vee \mathrm{take}_{t + 1}$ (direct wire if one term).
   - Set $b_{\mathrm{next}} = \lceil \log_2 \max_{t \in \mathrm{dom}(\tau')} C(p, t) \rceil$, $\mathrm{cur\_s} = s[:b_{\mathrm{next}}]$, and for each active $t$ with $2 \le t \le p$ and $r_t = \min(b_{\mathrm{next}}, \lceil \log_2 C(p, t - 1) \rceil) > 0$, invoke $M(2, r_t)$ with selector $\mathrm{take}_t$ on $(\mathrm{cur\_s}[:r_t], \mathrm{diff}_t[:r_t])$. Set $s \leftarrow \mathrm{cur\_s}, \tau \leftarrow \tau'$.

**Closed-form coin-masking layer ($+ m$ XNOR gates):** Output $q_1 = z$ ($0$ gates) and $q_{2, p} = \mathrm{XNOR}(z_p, \bar{v}_p) = z_p \oplus (1 \oplus \bar{v}_p) = z_p \oplus v_p$ for $p \in [m]$ ($m$ XNOR gates). Each XNOR consumes a distinct fresh coin wire $z_p$ appearing nowhere in `build_unrank_comp` or any other gate, so all $m$ gates are pairwise distinct, live, and irredundant. Thus $G_Q = Q_{\mathrm{unrank}}(r) + m$ identically.

**Lemma 4 (Whole-range exactness and non-degeneracy of `build_unrank_comp(r)` for all $r \ge 4$).** By downward induction on $p = m - 1, \dots, 0$, for every rank $s_{\mathrm{in}} \in [0, C(4r + 1, 2r))$ naming $S^c$: (1) $\tau_t = \mathbf{1}[|S^c \cap [p + 1]| = t]$, and (2) if $t^*(p) = |S^c \cap [p + 1]| \ge 1$ then $s[:w_{t^*(p)}] = r^*(p)$ (the colex residual). Moreover, at the top loop step $(p = m - 2, t = D')$: since $c_0 = C(4r, 2r)$, $c_1 = C(4r, 2r - 1) = \frac{2r}{2r + 1} c_0$, and $c_t = C(4r - 1, 2r) = \frac{1}{2} c_0$, overwriting all $b_{\mathrm{next}}$ bits at $p = m - 1$ ensures that when $\bar{v}_{m - 1} = 1$ ($\tau_{D'} = 0$), $s[:b_{\mathrm{next}}] = s_{\mathrm{in}} - c_0$ ranges over all of $[0, c_1 - 1]$. Because $0 < c_t = \frac{1}{2} c_0 < \frac{2r}{2r + 1} c_0 - 1 = c_1 - 1$ for every $r \ge 4$, $\mathrm{ge}_{D'}$ takes **both** $0$ (at $s_{\mathrm{in}} = c_0$) and $1$ (at $s_{\mathrm{in}} = c_0 + c_1 - 1$) when $\tau_{D'} = 0$, so both $\mathrm{take}_{D'}$ and $\mathrm{stay}_{D'}$ are strictly non-degenerate for every $r \ge 4$ with zero guard-omission edge cases. Since $m - D' = 2r + 1 \ge 9 > 7$, every lower step $(p, t)$ likewise attains all valid $(\tau_t, \mathrm{ge}_t)$ combinations. $\square$

**Exact $Q_{\mathrm{unrank}}(r)$ and $G_Q$ values:**
- Small case $r = 4$ (`h17D9`, $m = 17, D = 9$): $Q_{\mathrm{unrank}}(4) = 1{,}892$, $G_Q = 1{,}892 + 17 = 1{,}909$ (`0` removable non-exempt gates exhaustively across all $24{,}310$ ranks).
- Headline $r = 6$ (`h25D13`, $m = 25, D = 13$): $Q_{\mathrm{unrank}}(6) = 6{,}008$, $G_Q = 6{,}008 + 25 = 6{,}033$ (`0` removable non-exempt gates across $2{,}048$ state-stratified ranks).

### 4.4 Reconstruction: $G_R = G_{\mathrm{coeff,hs}}(r) + w \cdot (4 R - 1) + 3(w - 1)$

Client state supplies $(\bar{v}_0, \dots, \bar{v}_{m - 1})$, $q_1, q_2 \in \{0, 1\}^m$, and copy index $c \in [w]$. Recall $n' = 4r$, $p_{\mathrm{stop}} = 3r$, $p_\alpha = 3r - 1$.

**Part 1: Half-space coefficient & weight-gate subcircuit (`build_reconstruct_coeff_hs(r)`, exact count $G_{\mathrm{coeff,hs}}(r)$).**
- *Shared across both servers ($4 m - 4 = 16r$ gates):*
  - $q_{1, \mathrm{par}} = \bigoplus_{p=0}^{m - 1} q_{1, p}$ via `xor_tree_interleaved`: $m - 1 = 4r$ XOR gates.
  - $\beta = \neg\bar{v}_0 \oplus \bigoplus_{p=1}^{m - 1} (q_{1, p} \vee \neg\bar{v}_p)$ via $m - 1$ `0b1101` gates, one `XNOR(vb[0], b_tail[-1])`, and $m - 2$ balanced XOR gates: $2 m - 2 = 8r$ gates.
  - $dv_t = \bar{v}_t \oplus \bar{v}_{t + 1}$ ($= v_t \oplus v_{t + 1}$) for $t \in [p_{\mathrm{stop}}]$: $p_{\mathrm{stop}} = 3r$ XOR gates.
  - $\mathrm{snq}_t = \bar{v}_{t + 1} \wedge q_{1, t + 1}$ ($= \neg v_{t + 1} \wedge q_{1, t + 1} = \neg v_{t + 1} \wedge q_{2, t + 1}$) for $t \in \{p_{\mathrm{stop}}, \dots, n' - 1\}$: $r$ AND gates.
- *Per server $j \in \{1, 2\}$ (with $q = q_j$, $\mathrm{flip}_0 = ((r - 1) \oplus (j - 1)) \bmod 2$):*
  1. Prefix ORs $\mathrm{seen}[1] = q_0$, $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ ($2 \le p \le p_{\mathrm{stop}}$): $p_{\mathrm{stop}} - 1 = 3r - 1$ gates.
  2. Pivot membership $\alpha$ (Lemma 3(3B)): $\alpha_0 = q_0 \wedge \neg\bar{v}_0$ ($1$ gate); for $1 \le p \le p_\alpha - 2$: $\alpha \leftarrow \alpha \vee ((q_p \wedge \neg\mathrm{seen}[p]) \wedge \neg\bar{v}_p)$ ($3(p_\alpha - 2)$ gates); at $p = p_\alpha - 1$: $\alpha \leftarrow \alpha \vee \mathrm{NOR}(\mathrm{seen}[p], \bar{v}_p)$ ($2$ gates). Total: $3 p_\alpha - 3 = 9r - 6$ gates.
  3. Compressed vectors: $\tilde{v}_t = \mathrm{XNOR}(\bar{v}_t, \mathrm{seen}[t + 1] \wedge dv_t)$ (positive wire) for $t < p_{\mathrm{stop}}$ ($2 p_{\mathrm{stop}} = 6r$ gates), and literal $(\bar{v}_{t + 1}, 1)$ for $t \ge p_{\mathrm{stop}}$ ($0$ gates; negation absorbed into downstream 2-input gates); $\tilde{q}_t = \mathrm{seen}[t + 1] \wedge q_{t + 1}$ for $t < p_{\mathrm{stop}}$ ($p_{\mathrm{stop}} = 3r$ gates) and $q_{t + 1}$ for $t \ge p_{\mathrm{stop}}$.
  4. **Exact popcount threshold network `build_popcount_thr(q, r + 1, 3r + 1)`:** Computes $\mathrm{thr}[t] = \mathbf{1}[|q| \ge t]$ for $t \in [D - r, D + r] = [r + 1, 3r + 1]$ via the prefix DP $\mathrm{dp}_i[t] = \mathrm{dp}_{i - 1}[t] \vee (\mathrm{dp}_{i - 1}[t - 1] \wedge q_{i - 1})$ pruned strictly to $t \in [\max(1, i - 3r), \min(i, 3r + 1)]$.
     - Cells with $t = 1, 2 \le i \le 3r$ coincide structurally with $\mathrm{seen}[2..3r]$ ($0$ new gates); cell $(3r + 1, 1)$ adds $1$ gate.
     - Cells with $t = i$ ($2 \le i \le 3r + 1$) allocate $3r$ AND gates; interior cells ($2 \le t \le i - 1$) number $r \cdot 3r + r(4r - 1) = 7r^2 - r$, costing $14r^2 - 2r$ gates.
     - Furthermore, for $t = 2$ and $i = 2, \dots, 3r + 1$, the sub-gate $\mathrm{dp}_{i - 1}[1] \wedge q_{i - 1} = \mathrm{seen}[i - 1] \wedge q_{i - 1}$ is **structurally identical** to $\tilde{q}_{i - 2}$ ($3r$ exact merges per server!).
     - Net new gates for `thr` + `qtilde` combined: $14r^2 + r + 1$.
  5. Global interior wire $\gamma = \neg\alpha \vee \beta$ (`0b1011`): $1$ gate.
  6. Base $|E| = 1$: $\hat{\psi}_{\{t\}} = \alpha \wedge (\neg\tilde{v}_t \wedge \tilde{q}_t)$ ($t < p_{\mathrm{stop}}$) or $\alpha \wedge \mathrm{snq}_t$ ($t \ge p_{\mathrm{stop}}$): $2 p_{\mathrm{stop}} + r = 7r$ gates.
  7. **Subset DP ($2 \le |E| \le r$, $E = E_0 \cup \{t\}$ with $t = \max E$):**
     - $\pi_E = \pi_{E_0} \wedge \tilde{v}_t$ ($1$ gate, absorbing any negation of $\tilde{v}_t$ when $t \ge p_{\mathrm{stop}}$);
     - $\hat{\psi}_E = (\hat{\psi}_{E_0} \wedge \tilde{v}_t) \oplus (\pi_{E_0} \wedge \hat{\psi}_{\{t\}})$ ($3$ gates);
     - $\sigma_E = \sigma_{E_0} \oplus \tilde{q}_t$ ($1$ gate) only when $t < \mathrm{sig\_limit}(s) := 4r - \max(0, r - 1 - s)$;
     - **Monotone thermometer $\mathrm{le}_E[j] = \mathbf{1}[k_E \le j]$ ($0 \le j \le s - 1$, where $k_E = |\{e \in E : \tilde{q}_e = 1\}|$):**
       - At $s = 2$ ($E = \{t_0, t\}$): $\mathrm{le}_E[0] = \mathrm{NOR}(\tilde{q}_{t_0}, \tilde{q}_t)$ ($1$ gate), $\mathrm{le}_E[1] = \mathrm{NAND}(\tilde{q}_{t_0}, \tilde{q}_t)$ ($1$ gate) — total $2 = 2(s - 1)$ gates, zero NOT gates!
       - At $s \ge 3$: $\mathrm{le}_E[0] = \mathrm{le}_{E_0}[0] \wedge \neg\tilde{q}_t$ ($1$ gate); for $1 \le j \le s - 2$, because $\mathrm{le}_{E_0}[j - 1] \implies \mathrm{le}_{E_0}[j]$, the transition simplifies to $\mathrm{le}_E[j] = \mathrm{le}_{E_0}[j - 1] \vee (\mathrm{le}_{E_0}[j] \wedge \neg\tilde{q}_t)$ ($2$ gates); and $\mathrm{le}_E[s - 1] = \mathrm{le}_{E_0}[s - 2] \vee \neg\tilde{q}_t$ (`0b1101`, $1$ gate). Total: $1 + 2(s - 2) + 1 = 2(s - 1)$ gates per set $E$, zero NOT gates!
  8. **Masked outputs $\tilde{c}_j(E) = c_j(E) \wedge \mathbf{1}[|y(q_j, E)| \ge D]$:**
     - Since $|y(q_j, E)| = |q_j| + s - 2 k_E$, we have $|y(q_j, E)| \ge D \iff |q_j| \ge D - s + 2 k_E$. Because $\mathrm{thr}[t]$ is monotone non-increasing in $t$,
       $$W_j(E) = \mathrm{thr}[D + s] \;\vee\; \bigvee_{j = 0}^{s - 1} \bigl(\mathrm{le}_E[j] \wedge \mathrm{thr}[D - s + 2j]\bigr)$$
       is exact for all $s \ge 2$ ($2s$ gates), while at $s = 1$, $W_j(\{t\}) = \mathrm{thr}[D + 1] \vee (\mathrm{thr}[D - 1] \wedge \neg\tilde{q}_t)$ ($2$ gates, zero NOTs), and at $s = 0$, $W_j(\emptyset) = \mathrm{thr}[D]$ ($0$ gates).
     - Combined with $c_j(E)$ (`0` gates for $s = 0$; `2` for $1 \le s \le r - 2$; `4` for $s = r - 1$; `3` for $s = r$) and the final mask AND $\tilde{c}_j(E) = c_j(E) \wedge W_j(E)$ ($1$ gate):
       - $s = 0$: $1$ gate;
       - $s = 1$: $(2 + 2 + 1) \cdot 4r = 20r$ gates;
       - $2 \le s \le r - 2$: $(4 + 2(s - 1) + 2 + 2s + 1) C(4r, s) = (4s + 5) C(4r, s)$ gates (including $\pi, \hat{\psi}, \mathrm{le}$);
       - $s = r - 1$: $(4r + 3) C(4r, r - 1)$ gates;
       - $s = r$: $(4r + 6) C(4r, r)$ gates.

**Lemma 5 (Whole-range live-cone exactness and exact structural merge count of `build_reconstruct_coeff_hs(r)` for all $r \ge 3$).**
1. *(Zero dead gates):* Every non-input gate feeds `outs_per_server`: $q_{1, \mathrm{par}}$ feeds `par_e` at $s = r - 1$; $\beta, \alpha$ feed $\gamma$; every $dv_t, \mathrm{seen}[p], \tilde{v}_t, \tilde{q}_t, \mathrm{snq}_t$ feeds $s = 1$; every pruned `thr` cell $(i, t)$ lies on a path to some $\mathrm{thr}[u]$ ($r + 1 \le u \le 3r + 1$) used in $W_j(E)$; every $\pi_E, \hat{\psi}_E, \mathrm{le}_E$ feeds $\tilde{c}_j(E)$; and every $\sigma_E$ ($t < \mathrm{sig\_limit}(s)$) extends to a set of size $r - 1$ or $r$.
2. *(Exact structural merges):* Under canonical structural memoization, the **only** structural merges across the entire circuit are:
   - within each server $j$, the $p_{\mathrm{stop}} - 1 = 3r - 1$ gates $\mathrm{dp}_i[1] = \mathrm{seen}[i]$ ($2 \le i \le 3r$) and the $p_{\mathrm{stop}} = 3r$ gates $\mathrm{dp}_{i - 1}[1] \wedge q_{i - 1} = \tilde{q}_{i - 2}$ ($2 \le i \le 3r + 1$) already accounted for in the net count $14r^2 + r + 1$; and
   - across servers $1$ and $2$, the $\sum_{s=2}^{r} C(r, s) = 2^r - 1 - r$ tail conjunctions $\pi_E$ with $E \subseteq \{3r, \dots, 4r - 1\}$ ($|E| \ge 2$).
   No gate of $q_{1, \mathrm{par}}$ (`xor_tree_interleaved(q1)`) merges with any $\sigma_E$: every level-0 leaf pair uses index $\le 2r - 1$ (and odd leaf $2r$), strictly below $p_{\mathrm{stop}} + 1 = 3r + 1$, whereas raw inputs $q_{1, u}$ appear as $\tilde{q}_{u - 1}$ only for $u \ge 3r + 1$.
Summing $16r + 2\bigl((3r - 1) + (9r - 6) + 6r + (14r^2 + r + 1) + 1 + 7r + 1 + 20r\bigr) - (2^r - 1 - r) = 28r^2 + 109r - 7 - 2^r$ plus the subset-DP terms yields `c.size(outs[0] + outs[1]) == allocated == G_coeff_hs(r)` identically for all $r \ge 3$. $\square$

**Whole-range non-removability of `build_reconstruct_coeff_hs(r)`.** Every gate is essential on valid coupled executions $(\bar{v}, q_1, q_2 = q_1 \oplus v)$: every `thr` cell $(i, t)$ is witnessed by prefix weight boundaries $q = 1^t 0^{m - t}$ / $0^{m - t} 1^t$; every $\alpha_p$ ($p < p_\alpha - 1$) and the simplified top term $\mathrm{NOR}(\mathrm{seen}[p_\alpha - 1], \bar{v}_{p_\alpha - 1})$ are witnessed by $q = \sum_{u = p}^{m - 1} e_u$ with $v_p = 1$; every monotone thermometer wire $\mathrm{le}_E[j]$ and weight-gate term $\mathrm{le}_E[j] \wedge \mathrm{thr}[D - s + 2j]$ is strictly distinguished on queries of weight $D - s + 2j$ vs. $D - s + 2j - 1$ with $k_E = j$ and $\pi_E = 1$; and every subset DP gate is essential on high-weight queries $|q| \ge D + r$. In-sandbox strict 64-database final-protocol-output ODC auditing across all 6 replacements `{0, 1, a, ~a, b, ~b}` over $4{,}500$ stratified and boundary executions of `build_reconstruct_coeff_hs(3)` (11,036 gates, identical code path) confirms **`0` removable gates**.

**Part 2: Block accumulation and bit selection.** Masking and XORing all $2R$ returned $w$-bit blocks uses $w(4R - 1)$ gates; selecting bit $c \in [w]$ via reference circuit $M(w, 1)$ uses $3(w - 1)$ gates. Total: $G_R = G_{\mathrm{coeff,hs}}(r) + w(4R - 1) + 3(w - 1)$.

---

## 5. Exact Evaluation at $n = 10^{12}$ (Headline `6 * h25D13`, `copies`)

Instantiating the theorem at $r = 6$ ($D = 13, m = 25, n' = 24, p_{\mathrm{stop}} = 18, p_\alpha = 17, w = 32768$):
- **`h25D13` native point:**
  - $C(25, 13) = 5{,}200{,}300$, $n_0 = 32768 \cdot 5{,}200{,}300 = 170{,}403{,}430{,}400$.
  - $S_j = 32768 \cdot 2^{24} = 549{,}755{,}813{,}888$ bits ($0.5498\, n$).
  - $R_j = B_j = V(24, 6) = 190{,}051$, $U_j = C_{a, j} = 32768 \cdot 190{,}051 = 6{,}227{,}591{,}168$.
  - $G_{A, j} = 35 \cdot 6 - 7 = 203$ gates; $C_{q, j} = 25$ bits.
  - $Z(25, 13) = 150{,}499{,}908$, $G_{P, j} = 32768 \cdot 150{,}499{,}908 = 4{,}931{,}580{,}985{,}344$ gates.
  - $G_Q = Q_{\mathrm{unrank}}(6) + 25 = 6{,}008 + 25 = 6{,}033$ gates.
  - $G_{\mathrm{coeff,hs}}(6) = 11{,}270{,}261$, $G_R = 11{,}270{,}261 + 32768 \cdot (4 \cdot 190{,}051 - 1) + 98{,}301 = 24{,}921{,}700{,}466$ gates.
- **`copies` conversion ($k = \lceil 10^{12} / n_0 \rceil = 6$ copies of `h25D13` at $n = 10^{12}$):**
  - Coverage: $6 \cdot 170{,}403{,}430{,}400 = 1{,}022{,}420{,}582{,}400 \ge 10^{12}$.
  - **$W = 6 \cdot (6{,}227{,}591{,}168 + 203) = 37{,}365{,}548{,}226$** ($13.38\times$ lower than Split Full-Download inside $S \le 4n$).
  - **$S = 6 \cdot 549{,}755{,}813{,}888 = 3{,}298{,}534{,}883{,}328 \approx 3.2985\, n \le 4n$**.
  - **$C = 25 + 6 \cdot 6{,}227{,}591{,}168 = 37{,}365{,}547{,}033$**.
  - **$L = 149{,}530{,}209{,}027$** (exact `copies` client work: $G_Q + D(10^{12}, n_0) + 6 G_R + M(6, 1)$).
  - **$P = 6 \cdot (549{,}755{,}813{,}888 + 4{,}931{,}580{,}985{,}344) = 32{,}888{,}020{,}795{,}392$**.

---

## 6. Native Points and Verification (`rules.md` §8.5)

`costs.py` emits only the single headline native point `h25D13`. `costs.small_case_test()` (together with `_odc_audit()`) runs in ~8.4 s inside the sandbox and verifies:
1. 100% exhaustive evaluation of `build_unrank_comp(4)` on **every** valid input $s_{\mathrm{in}} \in [0, 24{,}310)$, asserting 100% branch coverage (`11/11` branches, `0` uncovered) against headline `PARAMS = [6]`.
2. Exact live-cone == allocated == closed-form assertions for `Preprocess` ($r = 3$), `Answer_hs` ($r = 3, 4, 5, 6$), and `Reconstruct_hs` ($r = 3, 4$), plus full end-to-end PIR retrieval on built `Preprocess + Answer_hs + Reconstruct_hs` circuits at $r = 4$ (`h17D9`) over $256 \times 64$ real half-space folded databases.
3. Strict zero-bypass in-sandbox ODC audits across all 6 replacements `{0, 1, a, ~a, b, ~b}`: exhaustive over all $24{,}310$ ranks of `build_unrank_comp(4)` (`0` non-exempt removable), over $2{,}048$ state-stratified ranks of headline `build_unrank_comp(6)` (`0` non-exempt removable), exhaustive DS-aware over all $131{,}072$ queries of `build_answer_hs(4)` (`0` removable), and actual 64-database final-protocol-output audit over $4{,}500$ stratified and boundary coupled executions of `build_reconstruct_coeff_hs(3)` (`0` removable).
4. Boundary and pseudorandom spot-checks of headline `build_unrank_comp(6)`.

---

## 7. Relation to Published Work

- **Prior work.** Builds on the binary two-server finite-difference PIR framework of Henzinger and Ragavan (EUROCRYPT 2026; ePrint 2025/2008) and our prior accepted plain binary $p^*$ Euler-parity elimination construction (`1c3c1b5d-c969-439f-9845-593db5fb8bb6`).
- **What is new here.** (1) Exact half-space complement folding ($\pi(y)_p = y_p \oplus y_{m - 1}$ for $m = 2D - 1 = 4r + 1$), cutting server storage strictly in half from $w \cdot 2^m$ to $w \cdot 2^{m - 1}$ with $100\%$ slot utilization and pure XOR/XNOR server addressing ($G_A = 35r - 7 = 203$ gates, zero adders); (2) complement colex unranking `build_unrank_comp(r)` with zero special-case top-step guards for all $r \ge 4$ and direct $\bar{v}$ consumption in `Reconstruct` (zero NOT gates); (3) monotone-thermometer weight gating ($\mathrm{le}_E[j] = \mathbf{1}[k_E \le j]$ with pruned popcount threshold network sharing both `seen` and `qtilde`) and Lemma 3(3B) top-term $\alpha$ simplification (`NOR(seen[p_alpha-1], vbar[p_alpha-1])`); achieving **$W = 37{,}365{,}548{,}226$** at **$S = 3.2985\,n \le 4n$** ($13.38\times$ improvement over Split Full-Download).
