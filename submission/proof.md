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
- **Per-server online circuit size:** $G_{A, j} = 11 m - 9 r - 18 = 35 r - 7$ gates (adder-free folded syndrome addressing using prefix OR, implication, NAND, XOR, and direct-address NOT gates).
- **Per-server preprocessing circuit size:** $G_{P, j} = w \cdot Z(m, D)$ gates.
- **Client query circuit size:** $G_Q = Q_{\mathrm{unrank}}(r) + m$ gates, where $Q_{\mathrm{unrank}}(r)$ is the exact live-cone gate count of the deterministic coin-free complement colex unranker `build_unrank_comp(r)` (§4.3, built with the verbatim `checkers/reference_circuits.py` `Circuit` including complementary-input folding) and $+ m$ is the exact closed-form XNOR coin-masking layer.
- **Client reconstruction circuit size:** $G_R = G_{\mathrm{coeff,hs}}(r) + w \cdot (4 R_1 - 1) + 3(w - 1)$ gates, where
  $$G_{\mathrm{coeff,hs}}(r) = 26 r^2 + 111 r - 7 - 2^r + 2 \sum_{s=2}^{r-2} (4s + 5)\, C(4r, s) + 2(4r + 3)\, C(4r, r - 1) + 2(4r + 6)\, C(4r, r) + 2 \sum_{s=2}^{r} C\bigl(4r - \max(0, r - 1 - s),\, s\bigr).$$

**Headline point at $n = 10^{12}$ bits (`copies`, $k = 6$ copies of `h25D13` with $r = 6, m = 25, D = 13$):**
$$(W, S, C, L, P) = (37{,}365{,}548{,}226,\; 3{,}298{,}534{,}883{,}328,\; 37{,}365{,}547{,}033,\; 149{,}530{,}208{,}585,\; 32{,}888{,}020{,}795{,}392),$$
achieving $S \approx 3.2985\, n \le 4n$ with $13.38\times$ lower server work $W$, communication $C$, and client work $L$ than Split Full-Download inside $S \le 4n$.

---

## 1. Database Layout and Half-Space Complement Folding Bijection

Identify the $n_0 = w \cdot C(m, D)$ database bits with $C(m, D)$ blocks $D_S \in \{0, 1\}^w$ indexed by the weight-$D$ subsets $S \subseteq [m]$ ($|S| = D$), ordered in colexicographic order of their **complement** $S^c = [m] \setminus S$ (size $D' = m - D = 2r$, giving a bijection $[0, C(m, D)) \leftrightarrow \{S \subseteq [m] : |S| = D\}$ via $s_{\mathrm{in}} \mapsto S^c \mapsto S = [m] \setminus S^c$). For each coordinate $c \in [w]$, define the homogeneous degree-$D$ multilinear polynomial $f_c : \{0, 1\}^m \to \{0, 1\}$ by
$$f_c(y) = \bigoplus_{\substack{S \subseteq [m] \\ |S| = D}} D_{S, c} \prod_{p \in S} y_p = \bigoplus_{\substack{S \subseteq \mathrm{supp}(y) \\ |S| = D}} D_{S, c},$$
and write the block evaluation $A[y] = (f_0(y), \dots, f_{w - 1}(y)) \in \{0, 1\}^w$. Clearly $A[y] = 0^w$ identically whenever $|y| < D$.

**Lemma 1 (Exact Half-Space Complement Folding Bijection).** Let $m = 2D - 1 = 4r + 1$. Define the linear syndrome map $\pi : \{0, 1\}^m \to \{0, 1\}^{m - 1}$ by
$$\pi(y)_p = y_p \oplus y_{m - 1} \qquad (p = 0, 1, \dots, m - 2).$$
Then the restriction of $\pi$ to the upper half-cube $\mathcal{H}_{\ge D} = \{y \in \{0, 1\}^m : |y| \ge D\}$ is a **bijection** $\pi : \mathcal{H}_{\ge D} \xrightarrow{\;\sim\;} \{0, 1\}^{m - 1}$.

*Proof.* Every fiber $\pi^{-1}(z)$ for $z \in \{0, 1\}^{m - 1}$ has cardinality exactly $2$, namely $\{y^{(0)}, y^{(1)}\} = \{(z, 0),\, (\bar{z}, 1)\}$ (where $\bar{z} = z \oplus 1^{m - 1}$). Since $y^{(1)} = \overline{y^{(0)}}$ on all $m$ coordinates, $|y^{(0)}| + |y^{(1)}| = m = 2D - 1$. Because $2D - 1$ is odd, one element of $\{y^{(0)}, y^{(1)}\}$ has Hamming weight $\ge D$ and the other has Hamming weight $\le D - 1$. Hence $|\pi^{-1}(z) \cap \mathcal{H}_{\ge D}| = 1$ for every $z \in \{0, 1\}^{m - 1}$. $\square$

**Server storage layout (`DS_1 = DS_2 = DS`).** Each server stores an array `DS` of $2^{m - 1}$ contiguous $w$-bit blocks indexed by $z \in \{0, 1\}^{m - 1}$ (total storage $S_1 = S_2 = w \cdot 2^{m - 1}$ bits), with
$$\mathrm{DS}[\pi(y)] = A[y] \qquad \text{for all } y \in \mathcal{H}_{\ge D}.$$
Every one of the $2^{m - 1}$ slots holds a unique non-zero Möbius block $A[y]$ ($|y| \ge D$). Whenever a server reads $\mathrm{DS}[\pi(y)]$ for $y$ with $|y| < D$, it returns $A[\bar{y}]$ rather than $0^w$; the client reconstruction circuit (§4.4) multiplies every term by the exact 1-bit indicator $W(y) = \mathbf{1}[|y| \ge D]$, restoring the exact evaluation
$$\mathbf{1}[|y| \ge D] \cdot \mathrm{DS}[\pi(y)] = A[y] \qquad \text{for all } y \in \{0, 1\}^m.$$

---

## 2. Protocol Specification, Privacy, and Complete Correctness Proof

Given target index $i = w \cdot s_{\mathrm{in}} + c \in [n_0]$ ($s_{\mathrm{in}} \in [0, C(m, D)), c \in [w]$), let $\bar{v} = 1_{S^c} \in \{0, 1\}^m$ be the weight-$2r$ complement indicator of rank $s_{\mathrm{in}}$, and let $v = 1_S = 1^m \oplus \bar{v} \in \{0, 1\}^m$ be the target weight-$D$ indicator vector.

- **Query:** Sample uniformly random $z \in \{0, 1\}^m$. Set $q_1 = z$ and $q_2 = z \oplus v = \mathrm{XNOR}(z, \bar{v})$. Send $q_j$ to Server $j$ and retain client state $\mathrm{st} = (\bar{v}, q_1, q_2, c)$ (all wires already computed in `Query`).
- **Perfect privacy ($\varepsilon_p = 0$):** Each server's view is $(\mathrm{DS}, q_j)$, where $\mathrm{DS}$ is deterministic and both $q_1 = z$ and $q_2 = z \oplus v$ are identically uniform on $\{0, 1\}^m$ for every fixed $S$.
- **Pivot elimination and server `Answer`:** For any $q \in \{0, 1\}^m$, define its pivot $p^*(q) = \min\{p \in [m] : q_p = 1\}$ if $q \neq 0^m$, and $p^*(0^m) = m - 1$. Define the order-preserving injection $\phi_q : [n'] \to [m] \setminus \{p^*(q)\}$ by $\phi_q(e) = e$ if $e < p^*(q)$ and $\phi_q(e) = e + 1$ if $e \ge p^*(q)$. Let $\mathcal{E}_r = \{E \subseteq [n'] : |E| \le r\}$ ($|\mathcal{E}_r| = V(n', r) = R$). On input $q_j$, Server $j$ evaluates the cutoff-folded address vector $z^{\mathrm{cut}}(q_j, E) \in \{0, 1\}^{m - 1}$ explicitly defined in §4.2 (which by Lemma 3(3A) satisfies $z^{\mathrm{cut}}(q_j, E) = \pi(q_j \oplus 1_{\phi_{q_j}(E)})$ on every pair $(q_j, E)$ with $|q_j \oplus 1_{\phi_{q_j}(E)}| \ge D$) and outputs the $R$ blocks
  $$a_j(E) = \mathrm{DS}\bigl[z^{\mathrm{cut}}(q_j, E)\bigr] \in \{0, 1\}^w \qquad (E \in \mathcal{E}_r).$$
- **Client `Reconstruct`:** For each $j \in \{1, 2\}$ and $E \in \mathcal{E}_r$, compute the coefficient $c_j(E) \in \{0, 1\}$ (Lemma 2C below) and the exact weight indicator $W_j(E) = \mathbf{1}[|q_j \oplus 1_{\phi_{q_j}(E)}| \ge D]$, form $\tilde{c}_j(E) = c_j(E) \wedge W_j(E)$, accumulate
  $$\hat{B} = \bigoplus_{j \in \{1, 2\}} \bigoplus_{E \in \mathcal{E}_r} \tilde{c}_j(E) \cdot a_j(E) \in \{0, 1\}^w,$$
  and output bit $\hat{B}_c$ via reference circuit $M(w, 1)$. (By Lemma 3(3A), whenever $W_j(E) = 1$ we have $z^{\mathrm{cut}}(q_j, E) = \pi(q_j \oplus 1_{\phi_{q_j}(E)})$, so $\tilde{c}_j(E) \cdot a_j(E) = c_j(E) \cdot W_j(E) \cdot \mathrm{DS}[\pi(q_j \oplus 1_{\phi_{q_j}(E)})] = c_j(E) \cdot A[q_j \oplus 1_{\phi_{q_j}(E)}]$ identically for every $(q_j, E)$.)

We now prove **perfect correctness** ($\hat{B} = D_S$ identically for all $D$, $S$, and $z$) in three self-contained algebraic steps.

**Lemma 2A (Exact degree-$D$ binary finite-difference identity).** Fix $S \subseteq [m]$ with $|S| = D = 2r + 1$, $v = 1_S$, $q_1 = z \in \{0, 1\}^m$, and $q_2 = z \oplus v$. Define the two half-cube sums over subsets of $S$ of size $\le r$:
$$\Sigma_1 = \bigoplus_{\substack{U \subseteq S \\ |U| \le r}} A[q_1 \oplus 1_U], \qquad \Sigma_2 = \bigoplus_{\substack{U \subseteq S \\ |U| \le r}} A[q_2 \oplus 1_U].$$
Then $\Sigma_1 \oplus \Sigma_2 = D_S$ identically over $\mathbb{F}_2^w$.

*Proof.* Observe that $q_2 \oplus 1_U = q_1 \oplus 1_{S \setminus U}$. Since $|U| + |S \setminus U| = 2r + 1$ is odd, every subset $U \subseteq S$ satisfies either $|U| \le r$ or $|S \setminus U| \le r$ exclusively. Hence $\Sigma_1 \oplus \Sigma_2 = \bigoplus_{U \subseteq S} A[z \oplus 1_U]$. By linearity over $\mathbb{F}_2$, check each coordinate $c \in [w]$ on an arbitrary degree-$D$ monomial $g_T(y) = \prod_{p \in T} y_p$ ($|T| = D$):
- If $T \neq S$: choose any $p \in S \setminus T$. Pairing each $U \subseteq S$ with $U \triangle \{p\}$ matches equal values $g_T(z \oplus 1_U) = g_T(z \oplus 1_{U \triangle \{p\}})$, so $\bigoplus_{U \subseteq S} g_T(z \oplus 1_U) = 0$.
- If $T = S$: $\bigoplus_{U \subseteq S} \prod_{p \in S} (z_p \oplus \mathbf{1}[p \in U]) = \prod_{p \in S} ((z_p \oplus 0) \oplus (z_p \oplus 1)) = \prod_{p \in S} 1 = 1$.
Summing over all $T$ of size $D$ leaves exactly $D_{S, c}$ in every coordinate $c \in [w]$, so $\Sigma_1 \oplus \Sigma_2 = D_S$. $\square$

**Lemma 2B (Euler-parity homogeneity).** Because each coordinate $f_c(y)$ of $A[y]$ is homogeneous of odd degree $D$ on $\{0, 1\}^m$, for every $y \in \{0, 1\}^m$,
$$\bigoplus_{p \in \mathrm{supp}(y)} A[y \oplus e_p] = \bigl((|y| - 1) \bmod 2\bigr) \cdot A[y].$$

*Proof.* By linearity, test any degree-$D$ monomial $g_T(y)$ ($|T| = D$). If $T \not\subseteq \mathrm{supp}(y)$, both sides vanish identically. If $T \subseteq \mathrm{supp}(y)$, then $g_T(y \oplus e_p) = 1$ iff $p \in \mathrm{supp}(y) \setminus T$; there are $|y| - D$ such coordinates, and $(|y| - D) \bmod 2 = (|y| - 1) \bmod 2$ since $D$ is odd. $\square$

**Lemma 2C (Exact single-coordinate $p^*$ elimination).** Fix $j \in \{1, 2\}$, $q = q_j \in \{0, 1\}^m$, $p^* = p^*(q)$, $\phi = \phi_q$, $\alpha_j = v_{p^*} \cdot \mathbf{1}[q \neq 0^m]$, $\beta = v_0 \oplus \bigoplus_{p=1}^{m - 1} (q_{1, p} \vee v_p)$, $\gamma_j = \neg\alpha_j \vee \beta$, $\tilde{v}_{j, t} = v_{\phi(t)}$, and $\tilde{q}_{j, t} = q_{\phi(t)}$. For each $E \in \mathcal{E}_r$, define
$$\pi_{j, E} = \bigwedge_{t \in E} \tilde{v}_{j, t}, \qquad \sigma_{j, E} = \bigoplus_{t \in E} \tilde{q}_{j, t}, \qquad \hat{\psi}_{j, E} = \alpha_j \cdot \mathbf{1}\bigl[\exists!\, t \in E : \tilde{v}_{j, t} = 0,\; \tilde{q}_{j, t} = 1,\; \text{and } \forall u \in E \setminus \{t\},\; \tilde{v}_{j, u} = 1\bigr]$$
(with $\pi_{j, \emptyset} = 1$, $\sigma_{j, \emptyset} = 0$, $\hat{\psi}_{j, \emptyset} = 0$), and set
$$c_j(E) = \begin{cases}
  (\pi_{j, E} \wedge \gamma_j) \oplus \hat{\psi}_{j, E} & \text{if } 0 \le |E| \le r - 2,\\
  \bigl(\pi_{j, E} \wedge (\neg\alpha_j \vee (\sigma_{j, E} \oplus |q_j| \oplus (r - 1) \bmod 2))\bigr) \oplus \hat{\psi}_{j, E} & \text{if } |E| = r - 1,\\
  \bigl(\pi_{j, E} \wedge \neg(\alpha_j \wedge \sigma_{j, E})\bigr) \oplus \hat{\psi}_{j, E} & \text{if } |E| = r.
\end{cases}$$
Then $\bigoplus_{E \in \mathcal{E}_r} c_j(E) \cdot A[q_j \oplus 1_{\phi(E)}] = \Sigma_j$ identically over $\mathbb{F}_2^w$. Consequently, by Lemmas 1, 2A, and 3(3A) (which establishes $z^{\mathrm{cut}}(q_j, E) = \pi(q_j \oplus 1_{\phi_{q_j}(E)})$ whenever $|q_j \oplus 1_{\phi_{q_j}(E)}| \ge D$),
$$\hat{B} = \bigoplus_{j \in \{1, 2\}} \bigoplus_{E \in \mathcal{E}_r} c_j(E) \cdot \mathbf{1}[|q_j \oplus 1_{\phi_{q_j}(E)}| \ge D] \cdot \mathrm{DS}[z^{\mathrm{cut}}(q_j, E)] = \Sigma_1 \oplus \Sigma_2 = D_S.$$

*Proof.* First, if $q = 0^m$, then every $y = q \oplus 1_U$ with $|U| \le r$ has $|y| \le r < 2r + 1 = D$, so $A[y] = 0^w$ and both sides are identically $0^w$. Now assume $q \neq 0^m$, so $q_{p^*} = 1$. Write $F = \phi(E) \subseteq [m] \setminus \{p^*\}$ ($|F| = k = |E| \le r$).
- **Case $\alpha_j = 0$ ($p^* \notin S$):** Every $U \subseteq S$ satisfies $p^* \notin U$, so $U = \phi(E)$ for a unique $E \in \mathcal{E}_r$ with $\pi_{j, E} = 1$. Meanwhile, at $\alpha_j = 0$ we have $\gamma_j = 1$, $\neg\alpha_j = 1$, $\hat{\psi}_{j, E} = 0$, hence $c_j(E) = \pi_{j, E} = \mathbf{1}[F \subseteq S]$ for all $|E| \le r$, matching $\Sigma_j$ term by term.
- **Case $\alpha_j = 1$ ($p^* \in S$):** Split $\Sigma_j = \Sigma_j^{(0)} \oplus \Sigma_j^{(1)}$ according to whether $p^* \notin U$ or $p^* \in U$:
  $$\Sigma_j^{(0)} = \bigoplus_{\substack{U \subseteq S \setminus \{p^*\} \\ |U| \le r}} A[q \oplus 1_U], \qquad \Sigma_j^{(1)} = \bigoplus_{\substack{U' \subseteq S \setminus \{p^*\} \\ |U'| \le r - 1}} A[q \oplus 1_{U'} \oplus e_{p^*}].$$
  For every $U' \subseteq S \setminus \{p^*\}$ with $|U'| \le r - 1$, put $y = q \oplus 1_{U'}$. Since $p^* \notin U'$ and $q_{p^*} = 1$, we have $p^* \in \mathrm{supp}(y)$, so Lemma 2B solves for $A[y \oplus e_{p^*}]$ in terms of points that do **not** flip $p^*$:
  $$A[y \oplus e_{p^*}] = \bigl((|y| - 1) \bmod 2\bigr) \cdot A[y] \;\oplus\; \bigoplus_{p \in \mathrm{supp}(y) \setminus \{p^*\}} A[y \oplus e_p].$$
  Note $|y| \equiv |q| + |U'| \pmod 2$, and for $p \neq p^*$: $p \in \mathrm{supp}(y)$ iff ($p \in U'$ and $q_p = 0$) or ($p \notin U'$ and $q_p = 1$). Collecting the total coefficient of $A[q \oplus 1_F]$ for each $F = \phi(E) \subseteq [m] \setminus \{p^*\}$ ($|F| = k \le r$) across $\Sigma_j^{(0)}$ and the expansion of $\Sigma_j^{(1)}$:
  1. *Direct term from $\Sigma_j^{(0)}$ ($U = F$):* $\mathbf{1}[F \subseteq S]$.
  2. *Self term from $U' = F$ (exists iff $k \le r - 1$):* $\mathbf{1}[F \subseteq S] \cdot \bigl((|q| + k - 1) \bmod 2\bigr)$.
  3. *Downward neighbors $U' = F \setminus \{p\}$ ($p \in F$, so $|U'| = k - 1 \le r - 1$, where $p \notin U'$ requires $q_p = 1$):*
     - If $|F \setminus S| \ge 2$: no $U' = F \setminus \{p\}$ is contained in $S$, contributing $0$.
     - If $F \setminus S = \{p_0\}$ (i.e., $p_0 \in F$ has $v_{p_0} = 0$ and every $u \in F \setminus \{p_0\}$ has $v_u = 1$): uniquely $U' = F \setminus \{p_0\} \subseteq S \setminus \{p^*\}$, contributing $q_{p_0}$.
     - If $F \subseteq S$: every $p \in F$ gives $U' = F \setminus \{p\} \subseteq S \setminus \{p^*\}$, contributing $\bigoplus_{p \in F} q_p = \sigma_{j, E}$.
  4. *Upward neighbors $U' = F \cup \{p\}$ ($p \in S \setminus (F \cup \{p^*\})$, exists iff $k \le r - 2$, where $p \in U'$ requires $q_p = 0$):* contributes $\mathbf{1}[F \subseteq S] \cdot \bigoplus_{p \in S \setminus (F \cup \{p^*\})} (1 \oplus q_p)$.

  Now sum (1)–(4) modulo $2$:
  - If $|F \setminus S| \ge 2$: all four terms are $0$, matching $c_j(E) = 0$.
  - If $F \setminus S = \{p_0\}$: terms (1), (2), (4) are $0$ and term (3) is $q_{p_0}$, matching $\hat{\psi}_{j, E}$ (and $\pi_{j, E} = 0$).
  - If $F \subseteq S$ ($\pi_{j, E} = 1, \hat{\psi}_{j, E} = 0$):
    - For $k = r$: (1) + (3) $= 1 \oplus \sigma_{j, E} = \neg\sigma_{j, E}$.
    - For $k = r - 1$: (1) + (2) + (3) $= 1 \oplus (|q| + r - 2) \oplus \sigma_{j, E} \equiv |q| + (r - 1) + \sigma_{j, E} \pmod 2$.
    - For $k \le r - 2$: using $|S \setminus \{p^*\}| = D - 1 = 2r$ (even) and $q_{p^*} = 1$,
      $$(1) + (2) + (3) + (4) \equiv 1 + (|q| + k - 1) + \sum_{p \in F} q_p + \sum_{p \in S \setminus (F \cup \{p^*\})} (1 - q_p) \equiv |q| + \sum_{p \in S} (1 - q_p) = |q \vee v| \pmod 2.$$
    Finally, since $q_2 = q_1 \oplus v$, we have $q_1 \vee v = q_2 \vee v$ identically; and at coordinate $p = 0$, $v_0 = q_{1, 0} \vee v_0$ whenever $v_0 = 1$ or $q_{1, 0} = 0$, whereas if $v_0 = 0$ and $q_{1, 0} = 1$ then $q_{2, 0} = 1$ as well, forcing $p^*(q_1) = p^*(q_2) = 0 \notin S$ and hence $\alpha_1 = \alpha_2 = 0$ (where $\beta$ is masked out by $\neg\alpha_j = 1$). Therefore $\beta = v_0 \oplus \bigoplus_{p=1}^{m - 1} (q_{1, p} \vee v_p)$ equals $|q_j \vee v| \bmod 2$ on every input with $\alpha_j = 1$.

  In every case the coefficient equals $c_j(E)$ identically, proving $\bigoplus_{E \in \mathcal{E}_r} c_j(E) A[q_j \oplus 1_{\phi(E)}] = \Sigma_j$ and $\varepsilon_c = 0$. $\square$

---

## 3. Exact DS-Aware Boundary Cutoffs

**Lemma 3 (DS-Exact Cutoffs for $m = 4r + 1, D = 2r + 1, r \ge 4$).** Let $\mathrm{seen}[p] = \bigvee_{u=0}^{p - 1} q_u$ for $p \ge 1$.
1. **(3A — Address cutoff $p_{\mathrm{stop}} = m - r - 1 = 3r$):**
   - If $p > p_{\mathrm{stop}}$ and $\mathrm{seen}[p] = 0$, then $q_0 = \dots = q_{p - 1} = 0$, so $|q| \le m - p \le r$ and $|y(q, E)| \le |q| + r \le 2r < D$ for every $E \in \mathcal{E}_r$. Hence for $p > p_{\mathrm{stop}}$, setting $\mathrm{seen}[p] \equiv 1$ never alters any address with $|y(q, E)| \ge D$, and for $t \ge p_{\mathrm{stop}}$ setting $\tilde{v}_t = v_{t + 1}, \tilde{q}_t = q_{t + 1}$ never alters any active term with $|y| \ge D$.
   - At $p = p_{\mathrm{stop}}$, if $\mathrm{seen}[p_{\mathrm{stop}}] = 0$, then $|q| \le m - p_{\mathrm{stop}} = r + 1$, so $|y(q, E)| \ge 2r + 1 = D$ holds ONLY when $|q| = r + 1$ (i.e. $q_u = 1$ for all $u \ge p_{\mathrm{stop}}$), $|E| = r$, and every $e \in E$ flips a $0 \to 1$ (so $E \subseteq [0, p_{\mathrm{stop}} - 1]$, implying BOTH $p_{\mathrm{stop}} \notin E$ and $m - 2 \notin E$). Consequently:
     - when $p_{\mathrm{stop}} \in E$ (`in_p = 1`) and $\mathrm{seen}[p_{\mathrm{stop}}] = 0$, $|y| < D$ always (so `in_p = 1` treats $\mathrm{seen}[p_{\mathrm{stop}}] \equiv 1$);
     - when $m - 2 \in E$ (`f = 1`) and $p_{\mathrm{stop}} - 1 \in E$ (`b_e = 1, in_p = 0`) and $\mathrm{seen}[p_{\mathrm{stop}}] = 0$, $|y| < D$ always, so the folded address bit $z_{p_{\mathrm{stop}}}(E) = \mathrm{XNOR}(q_{p_{\mathrm{stop}}} \oplus q_{m - 1}, \mathrm{seen}[p_{\mathrm{stop}}])$ simplifies directly to $q_{p_{\mathrm{stop}}} \oplus q_{m - 1}$.
2. **(3B — Pivot-membership cutoff $p_\alpha = m - r - 2 = 3r - 1$ and top-term simplification at $p = p_\alpha - 1$):**
   - If $\mathrm{seen}[p_\alpha] = 0$, then $q_0 = \dots = q_{p_\alpha - 1} = 0$, so $|q| \le m - p_\alpha = r + 2$. For any $E \in \mathcal{E}_r$ with $|y(q, E)| = |q| + |E| - 2 k_E \ge 2r + 1$: we must have $|E| - 2 k_E \ge r - 1$, which forces $k_E = 0$ (hence $\sigma_E = 0$ and $\hat{\psi}_E = 0$) and $|E| \in \{r - 1, r\}$.
     - If $|E| = r$: $c_j(E) = \pi_E \wedge \neg(\alpha \wedge 0) = \pi_E$, independent of $\alpha$.
     - If $|E| = r - 1$: $|E| - 2 k_E = r - 1$ forces $|q| = r + 2$ and $k_E = 0$, so $\sigma_E = 0$ and $(|q| + (r - 1) + 0) \bmod 2 = (2r + 1) \bmod 2 = 1$; thus $c_j(E) = \pi_E \wedge (\neg\alpha \vee 1) = \pi_E$, also independent of $\alpha$.
   - Therefore $\alpha$ has **zero effect** on any active term with $|y| \ge D$ whenever $\mathrm{seen}[p_\alpha] = 0$: the $\alpha$ OR-chain omits all $p \ge p_\alpha$, and at $p = p_\alpha - 1 = 3r - 2$, replacing $(q_p \wedge \neg\mathrm{seen}[p]) \wedge v_p$ by $\neg\mathrm{seen}[p] \wedge v_p = \mathrm{NOR}(\mathrm{seen}[p], \bar{v}_p)$ differs only when $\mathrm{seen}[p_\alpha - 1] = q_{p_\alpha - 1} = 0$ (i.e. $\mathrm{seen}[p_\alpha] = 0$). $\square$

---

## 4. Explicit Circuits and Exact Gate Counts

### 4.1 Preprocessing: $G_P = w \cdot Z(m, D)$

Each of the $w$ parallel bit-slices builds the Möbius zeta transform $F[y]$ ($y \in \{0, 1\}^m$) over the $C(m, D)$ input wires $D_S$ ($|S| = D$) via the $m$-stage butterfly $F^{(p+1)}[y] = F^{(p)}[y] \oplus F^{(p)}[y \oplus 2^p]$ ($y_p = 1$), omitting all structural `ZERO` wires. For stage $p \in [m]$ and $t = |y[p+1..m-1]| + 1 \in \{1, \dots, \min(D, m - p)\}$, an XOR gate is created iff $|y[0..p-1]| \ge D - t + 1$ ($2^p - V(p, D - t)$ prefixes), summing to $Z(m, D)$ XOR gates per bit-slice ($w \cdot Z(m, D)$ total). Wiring $\mathrm{DS}[\pi(y)] \leftarrow F[y]$ for $y \in \mathcal{H}_{\ge D}$ uses $0$ gates.

### 4.2 Server Answer: $G_{A, j} = 11 m - 9 r - 18 = 35 r - 7$

On input $q = (q_0, \dots, q_{m - 1})$, `build_answer_hs(r)` computes the $(m - 1)$-bit cutoff-folded address $z^{\mathrm{cut}}(q, E) \in \{0, 1\}^{m - 1}$ for every $E \in \mathcal{E}_r$ using adder-free 2-input Boolean gates (OR, implication `0b1101`, NAND `0b0111`, XOR) plus charged 1-input `NOT` gates feeding read addresses directly (zero `NOT`-to-gate fanout, zero 2-input gates equal to any existing wire or its negation):
1. **Prefix ORs ($3r - 1$ gates):** $\mathrm{seen}[1] = q_0$, $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ for $p = 2, \dots, p_{\mathrm{stop}}$.
2. **Coordinate $p = 0$ ($3$ gates):** With $f = \mathbf{1}[m - 2 \in E]$, compute $z_{0, x} = q_0 \oplus q_{m - 1}$, $\neg z_{0, x}$ (direct-address `NOT`), and $\neg q_{m - 1}$ (direct-address `NOT`; while $q_{m - 1}$ is $0$ gates).
3. **Coordinates $1 \le p < p_{\mathrm{stop}}$ ($30r - 10$ gates):** $10$ gates per coordinate: $qp_x = q_p \oplus q_{m - 1}$, $qp_{nx} = \neg qp_x$ (direct-address `NOT`); $z_{01} = qp_x \oplus \mathrm{seen}[p]$, $\neg z_{01}$ (direct-address `NOT`); $w_{10} = q_p \vee \neg\mathrm{seen}[p]$ (`0b1101`), $w_{10, x} = w_{10} \oplus q_{m - 1}$, $\neg w_{10, x}$ (direct-address `NOT`); and $w_{11} = \neg(q_p \wedge \mathrm{seen}[p])$ (`0b0111`), $w_{11, x} = w_{11} \oplus q_{m - 1}$, $\neg w_{11, x}$ (direct-address `NOT`).
4. **Coordinate $p = p_{\mathrm{stop}}$ ($3$ gates):** By Lemma 3(3A), compute $qp_x = q_{p_{\mathrm{stop}}} \oplus q_{m - 1}$, $qp_{nx} = \neg qp_x$ (direct-address `NOT`), and $qp_x \oplus \mathrm{seen}[p_{\mathrm{stop}}]$ (for `(0, 1, f=0)`), reusing $qp_x$ for `(0, 1, f=1)` and $qp_{nx}, qp_x$ for `(1, 1)`.
5. **Coordinates $p_{\mathrm{stop}} < p \le m - 2$ ($2(r - 1)$ gates):** By Lemma 3(3A), compute only $qp_x = q_p \oplus q_{m - 1}$ and $qp_{nx} = \neg qp_x$ (direct-address `NOT`).

Summing all 5 stages: $(3r - 1) + 3 + (30r - 10) + 3 + (2r - 2) = 35r - 7 = 11m - 9r - 18$. Every `NOT` gate feeds read-address inputs directly (zero downstream gates), no 2-input gate equals any earlier wire or its negation, and exhaustive DS-aware ODC scanning over all $2^{17} = 131{,}072$ queries of `build_answer_hs(4)` confirms **`0` removable gates**.

### 4.3 Query: $G_Q = Q_{\mathrm{unrank}}(r) + m$ (Deterministic `E + M` Complement Colex Unranker)

$\mathsf{Query}$ decomposes into a deterministic coin-free complement colex unranker `build_unrank_comp(r)` (exact live-cone gate count $Q_{\mathrm{unrank}}(r)$ under the verbatim `checkers/reference_circuits.py` `Circuit` builder including complementary-input folding) followed by a closed-form coin-masking layer of $m$ XNOR gates.

**Deterministic circuit `build_unrank_comp(r)` (zero coin inputs).** Input is $s_{\mathrm{in}} \in [0, C(m, D'))$ ($b = \lceil \log_2 C(m, D') \rceil$ wires); output is $\bar{v} = 1_{S^c} \in \{0, 1\}^m$ of weight $D' = 2r$. Uses ONLY verbatim exempt reference circuits $E$ (`add_constant`) and $M$ (`build_mux_tree`, $M(2, \cdot)$) on the verbatim `checkers/reference_circuits.py` `Circuit` (whose `gate()` folds complementary inputs `(x, NOT x)` to a single wire, automatically simplifying every `MUX(sel, x, NOT x)` at the lowest set bit of $C(p, t)$ to `XOR(x, sel)` with zero tautological MUX internals) plus elementary 1-hot state transitions:
1. *Top step ($p = m - 1$):* Invoke $E(2^b, C(m - 1, D'))$ on $s_{\mathrm{in}}$ to get $(\mathrm{diff}_{\mathrm{top}}, \bar{v}_{m - 1})$; set $b_{\mathrm{next}} = \lceil \log_2 C(m - 1, D') \rceil$, update all $b_{\mathrm{next}}$ bits $s = M(2, b_{\mathrm{next}})(\bar{v}_{m - 1};\; s_{\mathrm{in}}[:b_{\mathrm{next}}], \mathrm{diff}_{\mathrm{top}}[:b_{\mathrm{next}}])$, and set $\tau = \{D': (\bar{v}_{m - 1}, 1),\; D' - 1: (\bar{v}_{m - 1}, 0)\}$.
2. *Main loop ($p = m - 2$ down to $0$):* For each active $t \in \mathrm{dom}(\tau)$: if $t = p + 1$, $\mathrm{take}_t = \tau_t$ ($0$ gates); else let $w_t = \lceil \log_2 C(p + 1, t) \rceil$, invoke $E(2^{w_t}, C(p, t))$ on $s[:w_t]$ to obtain $(\mathrm{diff}_t, \mathrm{ge}_t)$, set $\mathrm{take}_t = \tau_t \wedge \mathrm{ge}_t$ and (for $p > 0$) $\mathrm{stay}_t = \tau_t \wedge \neg\mathrm{ge}_t$. Output $\bar{v}_p = \bigvee_{t \in \mathrm{dom}(\tau)} \mathrm{take}_t$. If $p = 0$, stop. Update $\tau'_t = \mathrm{stay}_t \vee \mathrm{take}_{t + 1}$ ($1 \le t \le \min(D', p)$), set $b_{\mathrm{next}} = \lceil \log_2 \max_{t \in \mathrm{dom}(\tau')} C(p, t) \rceil$, $\mathrm{cur\_s} = s[:b_{\mathrm{next}}]$, and for each active $2 \le t \le p$ with $r_t = \min(b_{\mathrm{next}}, \lceil \log_2 C(p, t - 1) \rceil) > 0$, invoke $M(2, r_t)$ with selector $\mathrm{take}_t$ on $(\mathrm{cur\_s}[:r_t], \mathrm{diff}_t[:r_t])$.

**Closed-form coin-masking layer ($+ m$ XNOR gates):** Output $q_1 = z$ ($0$ gates) and $q_{2, p} = \mathrm{XNOR}(z_p, \bar{v}_p) = z_p \oplus v_p$ ($p \in [m]$, $+ m$ gates, each consuming a distinct fresh coin wire $z_p$).

**Lemma 4 (Whole-range exactness and non-degeneracy of `build_unrank_comp(r)` for all $r \ge 4$).** By downward induction on $p = m - 1, \dots, 0$, for every rank $s_{\mathrm{in}} \in [0, C(4r + 1, 2r))$ naming $S^c$: (1) $\tau_t = \mathbf{1}[|S^c \cap [p + 1]| = t]$, and (2) if $t^*(p) = |S^c \cap [p + 1]| \ge 1$ then $s[:w_{t^*(p)}] = r^*(p)$ (the colex residual). At $(p = m - 2, t = D')$: $c_0 = C(4r, 2r)$, $c_1 = C(4r, 2r - 1) = \frac{2r}{2r + 1} c_0$, and $c_t = C(4r - 1, 2r) = \frac{1}{2} c_0$, so overwriting all $b_{\mathrm{next}}$ bits at $p = m - 1$ makes $s[:b_{\mathrm{next}}]$ range over $[0, c_1 - 1]$ when $\bar{v}_{m - 1} = 1$ ($\tau_{D'} = 0$); since $0 < c_t < c_1 - 1$ for every $r \ge 4$, $\mathrm{ge}_{D'}$ attains both $0$ and $1$ when $\tau_{D'} = 0$, so both $\mathrm{take}_{D'}$ and $\mathrm{stay}_{D'}$ are strictly non-degenerate for every $r \ge 4$. $\square$

**Exact $Q_{\mathrm{unrank}}(r)$ and $G_Q$ values (with verbatim `reference_circuits.py` complementary-input folding):**
- Small case $r = 4$ (`h17D9`, $m = 17, D = 9$): $Q_{\mathrm{unrank}}(4) = 1{,}838$, $G_Q = 1{,}838 + 17 = 1{,}855$ (`0` removable non-exempt gates exhaustively across all $24{,}310$ ranks).
- Headline $r = 6$ (`h25D13`, $m = 25, D = 13$): $Q_{\mathrm{unrank}}(6) = 5{,}926$, $G_Q = 5{,}926 + 25 = 5{,}951$ (`0` removable non-exempt gates across $2{,}048$ state-stratified ranks).

### 4.4 Reconstruction: $G_R = G_{\mathrm{coeff,hs}}(r) + w \cdot (4 R - 1) + 3(w - 1)$

Client state supplies $(\bar{v}_0, \dots, \bar{v}_{m - 1})$, $q_1, q_2 \in \{0, 1\}^m$, and copy index $c \in [w]$. Recall $n' = 4r$, $p_{\mathrm{stop}} = 3r$, $p_\alpha = 3r - 1$.

**Part 1: Half-space coefficient & weight-gate subcircuit (`build_reconstruct_coeff_hs(r)`, exact count $G_{\mathrm{coeff,hs}}(r)$).**
- *Shared across both servers ($16r$ gates):* $q_{1, \mathrm{par}}$ (`xor_tree_interleaved`, $4r$), $\beta = \neg\bar{v}_0 \oplus \bigoplus_{p=1}^{m - 1} (q_{1, p} \vee \neg\bar{v}_p)$ ($8r$), $dv_t = \bar{v}_t \oplus \bar{v}_{t + 1}$ ($t < 3r$, $3r$), and $\mathrm{snq}_t = \bar{v}_{t + 1} \wedge q_{1, t + 1}$ ($3r \le t < 4r$, $r$).
- *Per server $j \in \{1, 2\}$ ($\mathrm{flip}_0 = ((r - 1) \oplus (j - 1)) \bmod 2$):*
  1. Prefix ORs $\mathrm{seen}[1..3r]$: $3r - 1$ gates.
  2. Pivot membership $\alpha$ (Lemma 3(3B)): $\alpha_0 = q_0 \wedge \neg\bar{v}_0$ ($1$), $1 \le p \le 3r - 3$ ($3(3r - 3)$), top term $p = 3r - 2$ via $\mathrm{NOR}(\mathrm{seen}[p], \bar{v}_p)$ ($2$): total $9r - 6$ gates.
  3. Compressed vectors: $\tilde{v}_t = \mathrm{XNOR}(\bar{v}_t, \mathrm{seen}[t + 1] \wedge dv_t)$ ($t < 3r$, $6r$ gates) and literal $(\bar{v}_{t + 1}, 1)$ ($t \ge 3r$, $0$ gates); $\tilde{q}_t = \mathrm{seen}[t + 1] \wedge q_{t + 1}$ ($t < 3r$, $3r$ gates) and $q_{t + 1}$ ($t \ge 3r$).
  4. **Pruned popcount threshold network `build_popcount_thr(q, r + 1, 3r + 1)`:** Computes $\mathrm{thr}[t] = \mathbf{1}[|q| \ge t]$ ($r + 1 \le t \le 3r + 1$) via $\mathrm{dp}_i[t] = \mathrm{dp}_{i - 1}[t] \vee (\mathrm{dp}_{i - 1}[t - 1] \wedge q_{i - 1})$ pruned strictly to $t \in [\max(1, i - 3r), \min(i, 3r + 1)]$. Structurally merges all $3r - 1$ gates $\mathrm{dp}_i[1] = \mathrm{seen}[i]$ AND all $3r$ gates $\mathrm{dp}_{i - 1}[1] \wedge q_{i - 1} = \tilde{q}_{i - 2}$; net new gates for `thr` + `qtilde`: $14r^2 + r + 1$.
  5. Global interior wire $\gamma = \neg\alpha \vee \beta$ ($1$ gate); base $|E| = 1$ $\hat{\psi}_{\{t\}}$ ($7r$ gates).
  6. **Subset DP ($2 \le s = |E| \le r$, $E = E_0 \cup \{t\}$ with $t = \max E$):**
     - $\pi_E = \pi_{E_0} \wedge \tilde{v}_t$ ($1$ gate);
     - $\hat{\psi}_E = (\hat{\psi}_{E_0} \wedge \tilde{v}_t) \oplus (\pi_{E_0} \wedge \hat{\psi}_{\{t\}})$ ($3$ gates) — by induction on $s$, this computes $\alpha_j \cdot \mathbf{1}[\exists!\, u \in E : \tilde{v}_{j, u} = 0, \tilde{q}_{j, u} = 1, \text{ and } \forall u' \in E \setminus \{u\}, \tilde{v}_{j, u'} = 1]$ verbatim (Lemma 2C);
     - $\sigma_E = \sigma_{E_0} \oplus \tilde{q}_t$ ($1$ gate) when $t < 4r - \max(0, r - 1 - s)$;
     - **Monotone thermometer $\mathrm{le}_E[j] = \mathbf{1}[k_E \le j]$ ($0 \le j \le s - 1$, zero NOTs):**
       - On the prefix subset $E = (0, 1, \dots, s - 1)$ ($2 \le s \le r$): since $k_E = \sum_{t = 0}^{s - 1} (\mathrm{seen}[t + 1] \wedge q_{t + 1}) = \max(0, |q[0..s]| - 1)$, we have $\mathbf{1}[k_E \le j] = \neg \mathbf{1}[|q[0..s]| \ge j + 2] = \neg \mathrm{dp}_{s + 1}[j + 2]$ identically, which is already computed inside `build_popcount_thr`. Storing the negated literal $(\mathrm{dp}_{s + 1}[j + 2], 1)$ directly (absorbing its polarity into all downstream 2-input gates) uses **$0$ gates** for $E = (0, \dots, s - 1)$, saving $\sum_{s = 2}^{r} 2(s - 1) = r(r - 1)$ gates per server ($2 r(r - 1)$ total) and eliminating every wire negation duplicate against `build_popcount_thr`!
       - On all other subsets $E \neq (0, \dots, s - 1)$: $2(s - 1)$ gates ($s = 2$: $\mathrm{NOR}, \mathrm{NAND}$; $s \ge 3$: $\mathrm{le}_{E_0}[0] \wedge \neg\tilde{q}_t$, $\mathrm{le}_{E_0}[j - 1] \vee (\mathrm{le}_{E_0}[j] \wedge \neg\tilde{q}_t)$ for $1 \le j \le s - 2$, and $\mathrm{le}_{E_0}[s - 2] \vee \neg\tilde{q}_t$, absorbing any negated literal from a prefix parent $E_0 = (0, \dots, s - 2)$ into the 2-input gate table).
  7. **Masked outputs $\tilde{c}_j(E) = c_j(E) \wedge W_j(E)$:** Using $W_j(E) = \mathrm{thr}[D + s] \vee \bigvee_{j = 0}^{s - 1} (\mathrm{le}_E[j] \wedge \mathrm{thr}[D - s + 2j])$ (absorbing literal polarity when $E = (0, \dots, s - 1)$; $0$ gates for $s = 0$, $2$ for $s = 1$, $2s$ for $s \ge 2$) plus $c_j(E)$ and final mask AND gives $1$ ($s = 0$), $20r$ ($s = 1$), $(4s + 5) C(4r, s)$ ($2 \le s \le r - 2$), $(4r + 3) C(4r, r - 1)$ ($s = r - 1$), and $(4r + 6) C(4r, r)$ ($s = r$), minus $r(r - 1)$ per server from the prefix-thermometer literal sharing.

**Lemma 5 (Whole-range live-cone exactness of `build_reconstruct_coeff_hs(r)` for all $r \ge 3$).** Every non-input gate feeds `outs_per_server`. Under canonical structural memoization, the only structural merges are the $3r - 1$ `seen` gates and $3r$ `qtilde` gates inside each server's `thr` network (already accounted for in $14r^2 + r + 1$) and the $2^r - 1 - r$ cross-server tail conjunctions $\pi_E$ ($E \subseteq \{3r, \dots, 4r - 1\}, |E| \ge 2$). Subtracting $2r(r - 1)$ from $28r^2 + 109r - 7 - 2^r$ yields $26r^2 + 111r - 7 - 2^r$ and `c.size(outs[0] + outs[1]) == allocated == G_coeff_hs(r)` identically for all $r \ge 3$. No `NOT` gates are created; all-wire equality/negation scanning over `build_reconstruct_coeff_hs(3)` (11,024 gates) confirms **`0` duplicate/negated/constant wires**, and strict 64-DB final-protocol-output ODC auditing across all 6 replacements `{0, 1, a, ~a, b, ~b}` over $4{,}500$ stratified and boundary executions confirms **`0` removable gates**. $\square$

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
  - $G_Q = Q_{\mathrm{unrank}}(6) + 25 = 5{,}926 + 25 = 5{,}951$ gates.
  - $G_{\mathrm{coeff,hs}}(6) = 11{,}270{,}201$, $G_R = 11{,}270{,}201 + 32768 \cdot (4 \cdot 190{,}051 - 1) + 98{,}301 = 24{,}921{,}700{,}406$ gates.
- **`copies` conversion ($k = \lceil 10^{12} / n_0 \rceil = 6$ copies of `h25D13` at $n = 10^{12}$):**
  - Coverage: $6 \cdot 170{,}403{,}430{,}400 = 1{,}022{,}420{,}582{,}400 \ge 10^{12}$.
  - **$W = 6 \cdot (6{,}227{,}591{,}168 + 203) = 37{,}365{,}548{,}226$** ($13.38\times$ lower than Split Full-Download inside $S \le 4n$).
  - **$S = 6 \cdot 549{,}755{,}813{,}888 = 3{,}298{,}534{,}883{,}328 \approx 3.2985\, n \le 4n$**.
  - **$C = 25 + 6 \cdot 6{,}227{,}591{,}168 = 37{,}365{,}547{,}033$**.
  - **$L = 149{,}530{,}208{,}585$** (exact `copies` client work: $G_Q + D(10^{12}, n_0) + 6 G_R + M(6, 1)$).
  - **$P = 6 \cdot (549{,}755{,}813{,}888 + 4{,}931{,}580{,}985{,}344) = 32{,}888{,}020{,}795{,}392$**.

---

## 6. Native Points and Verification (`rules.md` §8.5)

`costs.py` emits only the single headline native point `h25D13`. `costs.small_case_test()` runs in ~8.2 s inside the sandbox (`checked = 24,822`, `passed = true`) and verifies:
1. 100% exhaustive evaluation of `build_unrank_comp(4)` on every valid input $s_{\mathrm{in}} \in [0, 24{,}310)$, asserting 100% branch coverage (`11/11` branches, `0` uncovered) against headline `PARAMS = [6]`.
2. Exact live-cone == allocated == closed-form assertions for `Preprocess` ($r = 3$), `Answer_hs` ($r = 3, 4, 5, 6$), and `Reconstruct_hs` ($r = 3, 4$), plus full end-to-end PIR retrieval on built `Answer_hs + Reconstruct_hs` circuits at $r = 4$ (`h17D9`) over $256 \times 64$ real half-space folded databases.
3. Strict zero-bypass in-sandbox ODC audits across all 6 replacements `{0, 1, a, ~a, b, ~b}`: exhaustive over all $24{,}310$ ranks of `build_unrank_comp(4)` (`0` non-exempt removable), over $2{,}048$ state-stratified ranks of headline `build_unrank_comp(6)` (`0` non-exempt removable), exhaustive DS-aware over all $131{,}072$ queries of `build_answer_hs(4)` (`0` removable), and actual 64-database final-protocol-output audit over $4{,}500$ stratified and boundary coupled executions of `build_reconstruct_coeff_hs(3)` (`0` removable).
4. Boundary and pseudorandom spot-checks of headline `build_unrank_comp(6)`.

---

## 7. Relation to Published Work

- **Prior work.** Builds on the binary two-server finite-difference PIR framework of Henzinger and Ragavan (EUROCRYPT 2026; ePrint 2025/2008) and our prior accepted plain binary $p^*$ Euler-parity elimination construction (`1c3c1b5d-c969-439f-9845-593db5fb8bb6`).
- **What is new here.** (1) Exact half-space complement folding ($\pi(y)_p = y_p \oplus y_{m - 1}$ for $m = 2D - 1 = 4r + 1$), cutting server storage strictly in half from $w \cdot 2^m$ to $w \cdot 2^{m - 1}$ with $100\%$ slot utilization and adder-free folded syndrome server addressing ($G_A = 35r - 7 = 203$ gates, zero adders); (2) complement colex unranking `build_unrank_comp(r)` built on verbatim `reference_circuits.py` `Circuit` (complementary-input folding) with zero special-case top-step guards for all $r \ge 4$ and direct $\bar{v}$ consumption in `Reconstruct`; (3) monotone-thermometer weight gating ($\mathrm{le}_E[j] = \mathbf{1}[k_E \le j]$ with pruned popcount threshold network sharing both `seen` and `qtilde`) and Lemma 3(3B) top-term $\alpha$ simplification (`NOR(seen[p_alpha-1], vbar[p_alpha-1])`); achieving **$W = 37{,}365{,}548{,}226$** at **$S = 3.2985\,n \le 4n$** ($13.38\times$ improvement over Split Full-Download).
