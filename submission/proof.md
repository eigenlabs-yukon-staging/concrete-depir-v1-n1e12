# Hybrid Half-Space Folded Binary Finite-Difference PIR and Split Full-Download Direct Sum ($S \le 2n$)

*(Self-contained proof for `rules.md` revision 6.4, grid size $n = 10^{12}$ bits, block width $w = 32768 = 4\text{ KiB}$.)*

---

## 0. Theorem Statements and Exact Cost Summary

This submission combines two perfectly correct ($\varepsilon_c = 0$), perfectly private ($\varepsilon_p = 0$) two-server PIR schemes via an automatic `direct_sum` conversion (`rules.md` §5.3) to achieve a **$-54.13\%$** ($2.18\times$) reduction in server work $W$, communication $C$, and client work $L$ inside the tight storage budget $S \le 2n$ at $n = 10^{12}$ bits.

**Theorem A (Half-Space Folded Binary Finite-Difference PIR with $p^*$ Elimination).** Let $r \ge 4$ be an integer, set $D = 2r + 1 \ge 9$ (odd), $m = 4r + 1 = 2D - 1 \ge 17$, $n' = m - 1 = 4r$, $p_{\mathrm{stop}} = m - r - 1 = 3r$, $p_\alpha = m - r - 2 = 3r - 1$, and $w = 32768$. Define
$$C(a, b) = \binom{a}{b}, \qquad V(a, b) = \sum_{s=0}^{b} C(a, s), \qquad Z(m, D) = \sum_{p=0}^{m-1} \sum_{t=1}^{\min(D, m-p)} C(m - p - 1, t - 1)\bigl(2^p - V(p, D - t)\bigr).$$
Then there exists an explicit two-server information-theoretic PIR scheme over $\{0, 1\}^{n_0}$ with $n_0 = w \cdot C(m, D)$, **perfect correctness** ($\varepsilon_c = 0$), **perfect privacy** ($\varepsilon_p = 0$), and identical per-server costs for $j \in \{1, 2\}$:
- **Per-server storage:** $S_j = w \cdot 2^{m - 1}$ bits ($2\times$ storage reduction over $w \cdot 2^m$, storing $2^{m - 1}$ blocks of $w$ bits with $100\%$ slot utilization).
- **Per-server reads and answer size:** $R_j = B_j = V(n', r)$, $U_j = C_{a, j} = w \cdot R_j$.
- **Per-server query size:** $C_{q, j} = m$ bits.
- **Per-server online circuit size:** $G_{A, j} = 11 m - 9 r - 18 = 35 r - 7$ gates (adder-free folded syndrome addressing using prefix OR, implication, NAND, XOR, and direct-address NOT gates).
- **Per-server preprocessing circuit size:** $G_{P, j} = w \cdot Z(m, D)$ gates.
- **Client query circuit size:** $G_Q = Q_{\mathrm{unrank}}(r) + m$ gates, where $Q_{\mathrm{unrank}}(r)$ is the exact live-cone gate count of the deterministic coin-free complement colex unranker `build_unrank_comp(r)` (§4.3, built with the verbatim `checkers/reference_circuits.py` `Circuit` including complementary-input folding) and $+ m$ is the exact closed-form XNOR coin-masking layer.
- **Client reconstruction circuit size:** $G_R = G_{\mathrm{coeff,hs}}(r) + w \cdot (4 R_1 - 1) + 3(w - 1)$ gates, where
  $$G_{\mathrm{coeff,hs}}(r) = 26 r^2 + 111 r - 7 - 2^r + 2 \sum_{s=2}^{r-2} (4s + 5)\, C(4r, s) + 2(4r + 3)\, C(4r, r - 1) + 2(4r + 6)\, C(4r, r) + 2 \sum_{s=2}^{r} C\bigl(4r - \max(0, r - 1 - s),\, s\bigr).$$

**Theorem B (Split Full-Download PIR with Lupanov 2-Level 1-Hot Selection).** Let $n_0 \ge 4$ and $b_1 \ge 1$ be integers with $s_1 := 2^{b_1} < n_0$, and let $w = 32768$. Set $h_1 = \lceil n_0 / 2 \rceil$, $h_2 = \lfloor n_0 / 2 \rfloor$, $q = \lceil n_0 / s_1 \rceil \ge 2$, and $r_{\mathrm{tail}} = n_0 - (q - 1) s_1 \in [1, s_1]$. Define the recurrence $G_{\mathrm{oh2}}(b)$ for $b \ge 1$ by
$$G_{\mathrm{oh2}}(1) = 0, \qquad G_{\mathrm{oh2}}(2) = 4, \qquad G_{\mathrm{oh2}}(b) = G_{\mathrm{oh2}}(\lfloor b / 2 \rfloor) + G_{\mathrm{oh2}}(\lceil b / 2 \rceil) + 2^b \quad (b \ge 3).$$
Then there exists an explicit two-server PIR scheme over $\{0, 1\}^{n_0}$ with $\varepsilon_c = 0$, $\varepsilon_p = 0$, per-server costs $S_j = U_j = C_{a, j} = h_j$, $R_j = B_j = \lceil h_j / w \rceil$, $G_{A, j} = G_{P, j} = C_{q, j} = 0$ ($j \in \{1, 2\}$), and client gate counts
$$G_Q = 0, \qquad G_R = G_{\mathrm{oh2}}(b_1) + 2 n_0 + 2 q - 3 - \mathbf{1}[r_{\mathrm{tail}} = 1].$$

**Headline point at $n = 10^{12}$ bits (`direct_sum` $857 \cdot \text{h17D9} + 1 \cdot \text{sfd317322362880b20}$):**
$$(W, S, C, L, P) = (229{,}344{,}132{,}413,\; 1{,}999{,}054{,}667{,}776,\; 229{,}344{,}018{,}449,\; 917{,}528{,}412{,}583,\; 12{,}418{,}496{,}757{,}760),$$
achieving $S \approx 1.999055\, n \le 2n$ with $2.18\times$ lower server work $W$, communication $C$, and client work $L$ than Split Full-Download ($W = 500{,}000{,}030{,}720$).

---

## 1. Scheme A: Half-Space Complement Folding Bijection & Layout

Identify the $n_0 = w \cdot C(m, D)$ database bits with $C(m, D)$ blocks $D_S \in \{0, 1\}^w$ indexed by the weight-$D$ subsets $S \subseteq [m]$ ($|S| = D$), ordered in colexicographic order of their **complement** $S^c = [m] \setminus S$ (size $D' = m - D = 2r$). For each coordinate $c \in [w]$, define the homogeneous degree-$D$ multilinear polynomial $f_c : \{0, 1\}^m \to \{0, 1\}$ by
$$f_c(y) = \bigoplus_{\substack{S \subseteq [m] \\ |S| = D}} D_{S, c} \prod_{p \in S} y_p = \bigoplus_{\substack{S \subseteq \mathrm{supp}(y) \\ |S| = D}} D_{S, c},$$
and write $A[y] = (f_0(y), \dots, f_{w - 1}(y)) \in \{0, 1\}^w$, so $A[y] = 0^w$ identically whenever $|y| < D$.

**Lemma 1 (Exact Half-Space Complement Folding Bijection).** Let $m = 2D - 1 = 4r + 1$. Define the linear syndrome map $\pi : \{0, 1\}^m \to \{0, 1\}^{m - 1}$ by
$$\pi(y)_p = y_p \oplus y_{m - 1} \qquad (p = 0, 1, \dots, m - 2).$$
Then the restriction of $\pi$ to $\mathcal{H}_{\ge D} = \{y \in \{0, 1\}^m : |y| \ge D\}$ is a **bijection** $\pi : \mathcal{H}_{\ge D} \xrightarrow{\;\sim\;} \{0, 1\}^{m - 1}$.

*Proof.* Every fiber $\pi^{-1}(z)$ ($z \in \{0, 1\}^{m - 1}$) has cardinality $2$, namely $\{(z, 0),\, (\bar{z}, 1)\}$. Since $|(z, 0)| + |(\bar{z}, 1)| = m = 2D - 1$ is odd, exactly one vector in each fiber lies in $\mathcal{H}_{\ge D}$. $\square$

**Server storage (`DS_1 = DS_2 = DS`).** Each server stores an array `DS` of $2^{m - 1}$ contiguous $w$-bit blocks ($S_1 = S_2 = w \cdot 2^{m - 1}$ bits) with $\mathrm{DS}[\pi(y)] = A[y]$ for all $y \in \mathcal{H}_{\ge D}$. Multiplying every returned block by $\mathbf{1}[|y| \ge D]$ in `Reconstruct` restores $\mathbf{1}[|y| \ge D] \cdot \mathrm{DS}[\pi(y)] = A[y]$ identically for all $y \in \{0, 1\}^m$.

---

## 2. Scheme A: Protocol, Privacy, and Complete Correctness Proof

Given $i = w \cdot s_{\mathrm{in}} + c \in [n_0]$ ($s_{\mathrm{in}} \in [0, C(m, D)), c \in [w]$), let $\bar{v} = 1_{S^c} \in \{0, 1\}^m$ be the weight-$2r$ complement indicator of rank $s_{\mathrm{in}}$, and $v = 1_S = 1^m \oplus \bar{v}$.
- **Query:** Sample uniformly random $z \in \{0, 1\}^m$, set $q_1 = z$ and $q_2 = z \oplus v = \mathrm{XNOR}(z, \bar{v})$, send $q_j$ to Server $j$, and keep client state $\mathrm{st} = (\bar{v}, q_1, q_2, c)$ (all wires already computed in `Query`). Both marginals $q_1, q_2$ are uniform on $\{0, 1\}^m$, giving **perfect privacy** ($\varepsilon_p = 0$).
- **Pivot elimination and server `Answer`:** For $q \in \{0, 1\}^m$, define $p^*(q) = \min\{p \in [m] : q_p = 1\}$ if $q \neq 0^m$, else $p^*(0^m) = m - 1$, and $\phi_q : [n'] \to [m] \setminus \{p^*(q)\}$ by $\phi_q(e) = e$ for $e < p^*(q)$ and $e + 1$ for $e \ge p^*(q)$. Let $\mathcal{E}_r = \{E \subseteq [n'] : |E| \le r\}$ ($|\mathcal{E}_r| = V(n', r) = R$). Server $j$ evaluates the cutoff-folded address $z^{\mathrm{cut}}(q_j, E) \in \{0, 1\}^{m - 1}$ explicitly defined in §4.2 (satisfying $z^{\mathrm{cut}}(q_j, E) = \pi(q_j \oplus 1_{\phi_{q_j}(E)})$ whenever $|q_j \oplus 1_{\phi_{q_j}(E)}| \ge D$ by Lemma 3(3A)) and outputs $a_j(E) = \mathrm{DS}[z^{\mathrm{cut}}(q_j, E)] \in \{0, 1\}^w$ for all $E \in \mathcal{E}_r$.
- **Client `Reconstruct`:** Compute $c_j(E) \in \{0, 1\}$ (Lemma 2C) and $W_j(E) = \mathbf{1}[|q_j \oplus 1_{\phi_{q_j}(E)}| \ge D]$, set $\tilde{c}_j(E) = c_j(E) \wedge W_j(E)$, accumulate $\hat{B} = \bigoplus_{j \in \{1, 2\}} \bigoplus_{E \in \mathcal{E}_r} \tilde{c}_j(E) \cdot a_j(E) \in \{0, 1\}^w$, and output $\hat{B}_c$ via reference circuit $M(w, 1)$. (By Lemma 3(3A), whenever $W_j(E) = 1$ we have $z^{\mathrm{cut}}(q_j, E) = \pi(q_j \oplus 1_{\phi_{q_j}(E)})$, so $\tilde{c}_j(E) \cdot a_j(E) = c_j(E) \cdot A[q_j \oplus 1_{\phi_{q_j}(E)}]$ identically.)

**Lemma 2A (Exact degree-$D$ binary finite-difference identity).** Fix $S \subseteq [m]$ with $|S| = D = 2r + 1$, $v = 1_S$, $q_1 = z \in \{0, 1\}^m$, and $q_2 = z \oplus v$. Define
$$\Sigma_1 = \bigoplus_{\substack{U \subseteq S \\ |U| \le r}} A[q_1 \oplus 1_U], \qquad \Sigma_2 = \bigoplus_{\substack{U \subseteq S \\ |U| \le r}} A[q_2 \oplus 1_U].$$
Then $\Sigma_1 \oplus \Sigma_2 = D_S$ identically over $\mathbb{F}_2^w$.

*Proof.* Since $q_2 \oplus 1_U = q_1 \oplus 1_{S \setminus U}$ and $|U| + |S \setminus U| = 2r + 1$ is odd, every $U \subseteq S$ satisfies $|U| \le r$ or $|S \setminus U| \le r$ exclusively, so $\Sigma_1 \oplus \Sigma_2 = \bigoplus_{U \subseteq S} A[z \oplus 1_U]$. On any degree-$D$ monomial $g_T(y) = \prod_{p \in T} y_p$ ($|T| = D$): if $T \neq S$, pick $p \in S \setminus T$ and pair $U$ with $U \triangle \{p\}$ to get $0$; if $T = S$, $\bigoplus_{U \subseteq S} \prod_{p \in S} (z_p \oplus \mathbf{1}[p \in U]) = \prod_{p \in S} ((z_p \oplus 0) \oplus (z_p \oplus 1)) = 1$. Hence $\Sigma_1 \oplus \Sigma_2 = D_S$. $\square$

**Lemma 2B (Euler-parity homogeneity).** Because each coordinate $f_c(y)$ is homogeneous of odd degree $D$, for every $y \in \{0, 1\}^m$,
$$\bigoplus_{p \in \mathrm{supp}(y)} A[y \oplus e_p] = \bigl((|y| - 1) \bmod 2\bigr) \cdot A[y].$$

*Proof.* On any degree-$D$ monomial $g_T(y)$: if $T \not\subseteq \mathrm{supp}(y)$, both sides are $0$; if $T \subseteq \mathrm{supp}(y)$, $g_T(y \oplus e_p) = 1$ iff $p \in \mathrm{supp}(y) \setminus T$, contributing $(|y| - D) \bmod 2 = (|y| - 1) \bmod 2$ since $D$ is odd. $\square$

**Lemma 2C (Exact single-coordinate $p^*$ elimination).** Fix $j \in \{1, 2\}$, $q = q_j \in \{0, 1\}^m$, $p^* = p^*(q)$, $\phi = \phi_q$, $\alpha_j = v_{p^*} \cdot \mathbf{1}[q \neq 0^m]$, $\beta = v_0 \oplus \bigoplus_{p=1}^{m - 1} (q_{1, p} \vee v_p)$, $\gamma_j = \neg\alpha_j \vee \beta$, $\tilde{v}_{j, t} = v_{\phi(t)}$, and $\tilde{q}_{j, t} = q_{\phi(t)}$. For each $E \in \mathcal{E}_r$, define
$$\pi_{j, E} = \bigwedge_{t \in E} \tilde{v}_{j, t}, \qquad \sigma_{j, E} = \bigoplus_{t \in E} \tilde{q}_{j, t}, \qquad \hat{\psi}_{j, E} = \alpha_j \cdot \mathbf{1}\bigl[\exists!\, t \in E : \tilde{v}_{j, t} = 0,\; \tilde{q}_{j, t} = 1,\; \text{and } \forall u \in E \setminus \{t\},\; \tilde{v}_{j, u} = 1\bigr]$$
(with $\pi_{j, \emptyset} = 1$, $\sigma_{j, \emptyset} = 0$, $\hat{\psi}_{j, \emptyset} = 0$), and set
$$c_j(E) = \begin{cases}
  (\pi_{j, E} \wedge \gamma_j) \oplus \hat{\psi}_{j, E} & \text{if } 0 \le |E| \le r - 2,\\
  \bigl(\pi_{j, E} \wedge (\neg\alpha_j \vee (\sigma_{j, E} \oplus |q_j| \oplus (r - 1) \bmod 2))\bigr) \oplus \hat{\psi}_{j, E} & \text{if } |E| = r - 1,\\
  \bigl(\pi_{j, E} \wedge \neg(\alpha_j \wedge \sigma_{j, E})\bigr) \oplus \hat{\psi}_{j, E} & \text{if } |E| = r.
\end{cases}$$
Then $\bigoplus_{E \in \mathcal{E}_r} c_j(E) \cdot A[q_j \oplus 1_{\phi(E)}] = \Sigma_j$ identically, so by Lemmas 1 and 2A, $\hat{B} = \Sigma_1 \oplus \Sigma_2 = D_S$ ($\varepsilon_c = 0$).

*Proof.* If $q = 0^m$, every $|U| \le r$ has $|q \oplus 1_U| \le r < D$, so both sides vanish. Now assume $q \neq 0^m$ ($q_{p^*} = 1$) and write $F = \phi(E) \subseteq [m] \setminus \{p^*\}$ ($|F| = k \le r$).
- **$\alpha_j = 0$ ($p^* \notin S$):** Every $U \subseteq S$ has $p^* \notin U$, and $c_j(E) = \pi_{j, E} = \mathbf{1}[F \subseteq S]$, matching $\Sigma_j$ term by term.
- **$\alpha_j = 1$ ($p^* \in S$):** Split $\Sigma_j = \Sigma_j^{(0)} \oplus \Sigma_j^{(1)}$ by $p^* \notin U$ vs. $p^* \in U$. For every $U' \subseteq S \setminus \{p^*\}$ ($|U'| \le r - 1$), putting $y = q \oplus 1_{U'}$ gives $p^* \in \mathrm{supp}(y)$, so Lemma 2B replaces $A[y \oplus e_{p^*}]$ by $((|y| - 1) \bmod 2) A[y] \oplus \bigoplus_{p \in \mathrm{supp}(y) \setminus \{p^*\}} A[y \oplus e_p]$. Collecting all contributions to $A[q \oplus 1_F]$:
  1. *Direct ($U = F$):* $\mathbf{1}[F \subseteq S]$.
  2. *Self ($U' = F$, $k \le r - 1$):* $\mathbf{1}[F \subseteq S]((|q| + k - 1) \bmod 2)$.
  3. *Downward ($U' = F \setminus \{p\}$, $q_p = 1$):* $0$ if $|F \setminus S| \ge 2$; $q_{p_0}$ if $F \setminus S = \{p_0\}$; $\sigma_{j, E}$ if $F \subseteq S$.
  4. *Upward ($U' = F \cup \{p\}$, $p \in S \setminus (F \cup \{p^*\})$, $k \le r - 2$, $q_p = 0$):* $\mathbf{1}[F \subseteq S] \bigoplus_{p \in S \setminus (F \cup \{p^*\})} (1 \oplus q_p)$.

  Summing (1)–(4) mod 2 gives $0$ for $|F \setminus S| \ge 2$; $\hat{\psi}_{j, E}$ for $|F \setminus S| = 1$; and for $F \subseteq S$: $\neg\sigma_{j, E}$ ($k = r$), $(|q| + (r - 1) + \sigma_{j, E}) \bmod 2$ ($k = r - 1$), and $|q \vee v| \bmod 2$ ($k \le r - 2$, using $|S \setminus \{p^*\}| = 2r$ even and $q_{p^*} = 1$). Since $q_1 \vee v = q_2 \vee v$, and $v_0 \neq q_{1, 0} \vee v_0$ only when $v_0 = 0, q_{1, 0} = q_{2, 0} = 1$ (forcing $p_1^* = p_2^* = 0 \notin S$, hence $\alpha_1 = \alpha_2 = 0$), $\beta = v_0 \oplus \bigoplus_{p=1}^{m - 1} (q_{1, p} \vee v_p)$ equals $|q_j \vee v| \bmod 2$ whenever $\alpha_j = 1$. Thus the coefficient equals $c_j(E)$ identically. $\square$

---

## 3. Scheme A: Exact DS-Aware Boundary Cutoffs

**Lemma 3 (DS-Exact Cutoffs for $m = 4r + 1, D = 2r + 1, r \ge 4$).** Let $\mathrm{seen}[p] = \bigvee_{u=0}^{p - 1} q_u$ ($p \ge 1$).
1. **(3A — Address cutoff $p_{\mathrm{stop}} = 3r$):**
   - For $p > p_{\mathrm{stop}}$: if $\mathrm{seen}[p] = 0$, then $|q| \le m - p \le r$, so $|y(q, E)| \le |q| + r \le 2r < D$ for all $E \in \mathcal{E}_r$. Thus setting $\mathrm{seen}[p] \equiv 1$ ($p > p_{\mathrm{stop}}$) and $\tilde{v}_t = v_{t + 1}, \tilde{q}_t = q_{t + 1}$ ($t \ge p_{\mathrm{stop}}$) never alters any active term with $|y| \ge D$.
   - At $p = p_{\mathrm{stop}}$: if $\mathrm{seen}[p_{\mathrm{stop}}] = 0$, then $|q| \le r + 1$, so $|y(q, E)| \ge 2r + 1$ holds ONLY when $q_u = 1$ for all $u \ge p_{\mathrm{stop}}$, $|E| = r$, and $E \subseteq [0, p_{\mathrm{stop}} - 1]$ (forcing $p_{\mathrm{stop}} \notin E$ and $m - 2 \notin E$). Hence `in_p = 1` treats $\mathrm{seen}[p_{\mathrm{stop}}] \equiv 1$, and `(in_p = 0, b_e = 1, f = 1)` simplifies $z_{p_{\mathrm{stop}}}(E) = \mathrm{XNOR}(q_{p_{\mathrm{stop}}} \oplus q_{m - 1}, \mathrm{seen}[p_{\mathrm{stop}}])$ directly to $q_{p_{\mathrm{stop}}} \oplus q_{m - 1}$.
2. **(3B — Pivot-membership cutoff $p_\alpha = 3r - 1$ and top term $p = p_\alpha - 1$):**
   - If $\mathrm{seen}[p_\alpha] = 0$, then $|q| \le m - p_\alpha = r + 2$. Any $E \in \mathcal{E}_r$ with $|y(q, E)| = |q| + |E| - 2 k_E \ge 2r + 1$ forces $k_E = 0$ ($\sigma_E = 0, \hat{\psi}_E = 0$) and $|E| \in \{r - 1, r\}$. If $|E| = r$, $c_j(E) = \pi_E$. If $|E| = r - 1$, necessarily $|q| = r + 2$, so $(|q| + (r - 1) + 0) \bmod 2 = 1$ and $c_j(E) = \pi_E$.
   - Hence $\alpha$ is irrelevant on all active terms when $\mathrm{seen}[p_\alpha] = 0$: terms $p \ge p_\alpha$ are omitted, and at $p = p_\alpha - 1 = 3r - 2$, replacing $(q_p \wedge \neg\mathrm{seen}[p]) \wedge v_p$ by $\neg\mathrm{seen}[p] \wedge v_p = \mathrm{NOR}(\mathrm{seen}[p], \bar{v}_p)$ differs only when $\mathrm{seen}[p_\alpha] = 0$. $\square$

---

## 4. Scheme A: Explicit Circuits and Exact Gate Counts

### 4.1 Preprocessing: $G_P = w \cdot Z(m, D)$

Each of the $w$ parallel bit-slices evaluates the $m$-stage Möbius zeta butterfly $F^{(p+1)}[y] = F^{(p)}[y] \oplus F^{(p)}[y \oplus 2^p]$ ($y_p = 1$) over the $C(m, D)$ input wires $D_S$, omitting all structural `ZERO` wires. Counting active gates per stage gives $Z(m, D)$ XOR gates per bit-slice ($w \cdot Z(m, D)$ total). Wiring $\mathrm{DS}[\pi(y)] \leftarrow F[y]$ for $y \in \mathcal{H}_{\ge D}$ uses $0$ gates.

### 4.2 Server Answer: $G_{A, j} = 11 m - 9 r - 18 = 35 r - 7$

On input $q = (q_0, \dots, q_{m - 1})$, `build_answer_hs(r)` computes the $(m - 1)$-bit cutoff-folded address $z^{\mathrm{cut}}(q, E) \in \{0, 1\}^{m - 1}$ for every $E \in \mathcal{E}_r$ using adder-free 2-input Boolean gates (OR, implication `0b1101`, NAND `0b0111`, XOR) plus charged 1-input `NOT` gates feeding read addresses directly (zero `NOT`-to-gate fanout, zero 2-input gates equal to any earlier wire or its negation):
1. **Prefix ORs ($3r - 1$ gates):** $\mathrm{seen}[1] = q_0$, $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ ($2 \le p \le p_{\mathrm{stop}}$).
2. **Coordinate $p = 0$ ($3$ gates):** With $f = \mathbf{1}[m - 2 \in E]$, compute $z_{0, x} = q_0 \oplus q_{m - 1}$, $\neg z_{0, x}$ (direct-address `NOT`), and $\neg q_{m - 1}$ (direct-address `NOT`; $q_{m - 1}$ is $0$ gates).
3. **Coordinates $1 \le p < p_{\mathrm{stop}}$ ($30r - 10$ gates):** $10$ gates per coordinate: $qp_x = q_p \oplus q_{m - 1}$, $qp_{nx} = \neg qp_x$ (direct-address `NOT`); $z_{01} = qp_x \oplus \mathrm{seen}[p]$, $\neg z_{01}$ (direct-address `NOT`); $w_{10} = q_p \vee \neg\mathrm{seen}[p]$ (`0b1101`), $w_{10, x} = w_{10} \oplus q_{m - 1}$, $\neg w_{10, x}$ (direct-address `NOT`); and $w_{11} = \neg(q_p \wedge \mathrm{seen}[p])$ (`0b0111`), $w_{11, x} = w_{11} \oplus q_{m - 1}$, $\neg w_{11, x}$ (direct-address `NOT`).
4. **Coordinate $p = p_{\mathrm{stop}}$ ($3$ gates):** By Lemma 3(3A), compute $qp_x = q_{p_{\mathrm{stop}}} \oplus q_{m - 1}$, $qp_{nx} = \neg qp_x$ (direct-address `NOT`), and $qp_x \oplus \mathrm{seen}[p_{\mathrm{stop}}]$ (for `(0, 1, f=0)`), reusing $qp_x$ for `(0, 1, f=1)` and $qp_{nx}, qp_x$ for `(1, 1)`.
5. **Coordinates $p_{\mathrm{stop}} < p \le m - 2$ ($2(r - 1)$ gates):** By Lemma 3(3A), compute only $qp_x = q_p \oplus q_{m - 1}$ and $qp_{nx} = \neg qp_x$ (direct-address `NOT`).

Total: $35r - 7$. Every `NOT` gate feeds read-address inputs directly (zero downstream gates), no 2-input gate equals any earlier wire or its negation, and exhaustive DS-aware ODC scanning over all $2^{17} = 131{,}072$ queries of headline `build_answer_hs(4)` confirms **`0` removable gates**.

### 4.3 Query: $G_Q = Q_{\mathrm{unrank}}(r) + m$ (Deterministic `E + M` Complement Colex Unranker)

$\mathsf{Query}$ consists of the deterministic coin-free complement colex unranker `build_unrank_comp(r)` (taking only rank $s_{\mathrm{in}} \in [0, C(m, 2r))$ and outputting $\bar{v} = 1_{S^c}$, built on the verbatim `checkers/reference_circuits.py` `Circuit` including complementary-input folding so every `MUX(sel, x, NOT x)` simplifies directly to `XOR(x, sel)` with zero tautological MUX internals) followed by the closed-form coin-masking layer $q_1 = z$ ($0$ gates) and $q_{2, p} = \mathrm{XNOR}(z_p, \bar{v}_p)$ ($p \in [m]$, $+ m$ gates, each consuming a distinct fresh coin wire $z_p$).

`build_unrank_comp(r)` uses only verbatim exempt reference circuits $E$ (`add_constant`) and $M$ (`build_mux_tree`, $M(2, \cdot)$) plus elementary 1-hot state transitions:
1. *Top step ($p = m - 1$):* Invoke $E(2^b, C(m - 1, D'))$ on $s_{\mathrm{in}}$ to get $(\mathrm{diff}_{\mathrm{top}}, \bar{v}_{m - 1})$; set $b_{\mathrm{next}} = \lceil \log_2 C(m - 1, D') \rceil$, update all $b_{\mathrm{next}}$ bits $s = M(2, b_{\mathrm{next}})(\bar{v}_{m - 1}; s_{\mathrm{in}}[:b_{\mathrm{next}}], \mathrm{diff}_{\mathrm{top}}[:b_{\mathrm{next}}])$, and set $\tau = \{D': (\bar{v}_{m - 1}, 1),\, D' - 1: (\bar{v}_{m - 1}, 0)\}$.
2. *Loop ($p = m - 2$ down to $0$):* For each active $t \in \mathrm{dom}(\tau)$: if $t = p + 1$, $\mathrm{take}_t = \tau_t$; else invoke $E(2^{w_t}, C(p, t))$ ($w_t = \lceil \log_2 C(p + 1, t) \rceil$) on $s[:w_t]$ to obtain $(\mathrm{diff}_t, \mathrm{ge}_t)$, set $\mathrm{take}_t = \tau_t \wedge \mathrm{ge}_t$ and (for $p > 0$) $\mathrm{stay}_t = \tau_t \wedge \neg\mathrm{ge}_t$. Output $\bar{v}_p = \bigvee_t \mathrm{take}_t$. For $p > 0$, update $\tau'_t = \mathrm{stay}_t \vee \mathrm{take}_{t + 1}$ ($1 \le t \le \min(D', p)$) and update $s[:b_{\mathrm{next}}]$ via $M(2, r_t)$ with selector $\mathrm{take}_t$ for each active $2 \le t \le p$.

**Lemma 4 (Exactness and non-degeneracy for all $r \ge 4$).** By downward induction on $p$, $\tau_t = \mathbf{1}[|S^c \cap [p + 1]| = t]$ and $s[:w_{t^*}]$ equals the colex residual. At $(p = m - 2, t = D')$, $c_0 = C(4r, 2r)$, $c_1 = \frac{2r}{2r + 1} c_0$, and $c_t = \frac{1}{2} c_0 \in (0, c_1 - 1)$ for all $r \ge 4$, so $\mathrm{ge}_{D'}$ attains both $0$ and $1$ when $\tau_{D'} = 0$ (no degenerate top-step guards). At our headline parameter $r = 4$ (`h17D9`), `build_unrank_comp(4)` has $Q_{\mathrm{unrank}}(4) = 1{,}838$, $G_Q = 1{,}838 + 17 = 1{,}855$, and is **100% exhaustively verified** on all $C(17, 8) = 24{,}310$ valid ranks with **`0` non-exempt removable gates**. $\square$

### 4.4 Reconstruction: $G_R = G_{\mathrm{coeff,hs}}(r) + w \cdot (4 R - 1) + 3(w - 1)$

Client state supplies $(\bar{v}, q_1, q_2, c)$.
- **Part 1 (`build_reconstruct_coeff_hs(r)`, exact count $G_{\mathrm{coeff,hs}}(r)$):**
  - *Shared ($16r$ gates):* $q_{1, \mathrm{par}}$ (`xor_tree_interleaved`, $4r$), $\beta = \neg\bar{v}_0 \oplus \bigoplus_{p=1}^{m - 1} (q_{1, p} \vee \neg\bar{v}_p)$ ($8r$), $dv_t = \bar{v}_t \oplus \bar{v}_{t + 1}$ ($t < 3r$, $3r$), and $\mathrm{snq}_t = \bar{v}_{t + 1} \wedge q_{1, t + 1}$ ($3r \le t < 4r$, $r$).
  - *Per server $j \in \{1, 2\}$ ($\mathrm{flip}_0 = ((r - 1) \oplus (j - 1)) \bmod 2$):*
    1. Prefix ORs $\mathrm{seen}[1..3r]$: $3r - 1$ gates.
    2. Pivot membership $\alpha$ (Lemma 3(3B)): $\alpha_0 = q_0 \wedge \neg\bar{v}_0$ ($1$), $1 \le p \le 3r - 3$ ($3(3r - 3)$), top term $p = 3r - 2$ via $\mathrm{NOR}(\mathrm{seen}[p], \bar{v}_p)$ ($2$): total $9r - 6$ gates.
    3. Compressed vectors: $\tilde{v}_t = \mathrm{XNOR}(\bar{v}_t, \mathrm{seen}[t + 1] \wedge dv_t)$ ($t < 3r$, $6r$ gates) and literal $(\bar{v}_{t + 1}, 1)$ ($t \ge 3r$, $0$ gates); $\tilde{q}_t = \mathrm{seen}[t + 1] \wedge q_{t + 1}$ ($t < 3r$, $3r$ gates) and $q_{t + 1}$ ($t \ge 3r$).
    4. **Pruned popcount threshold network `build_popcount_thr(q, r + 1, 3r + 1)`:** Structurally merges all $3r - 1$ gates $\mathrm{dp}_i[1] = \mathrm{seen}[i]$ AND all $3r$ gates $\mathrm{dp}_{i - 1}[1] \wedge q_{i - 1} = \tilde{q}_{i - 2}$; net new gates for `thr` + `qtilde`: $14r^2 + r + 1$.
    5. Global wire $\gamma = \neg\alpha \vee \beta$ ($1$ gate); base $|E| = 1$ $\hat{\psi}_{\{t\}}$ ($7r$ gates).
    6. **Subset DP ($2 \le s = |E| \le r$, $E = E_0 \cup \{t\}$):** $\pi_E$ ($1$ gate), $\hat{\psi}_E = (\hat{\psi}_{E_0} \wedge \tilde{v}_t) \oplus (\pi_{E_0} \wedge \hat{\psi}_{\{t\}})$ ($3$ gates, matching Lemma 2C verbatim), $\sigma_E$ ($1$ gate when $t < 4r - \max(0, r - 1 - s)$), and monotone thermometer $\mathrm{le}_E[j] = \mathbf{1}[k_E \le j]$ ($0 \le j \le s - 1$, zero NOTs: on the prefix subset $E = (0, \dots, s - 1)$ we share the exact negated threshold literal $(\mathrm{dp}_{s + 1}[j + 2], 1)$ from `build_popcount_thr` at $0$ gates, saving $r(r - 1)$ gates per server; on all other subsets $2(s - 1)$ gates).
    7. **Masked outputs $\tilde{c}_j(E) = c_j(E) \wedge W_j(E)$:** Using $W_j(E) = \mathrm{thr}[D + s] \vee \bigvee_{j = 0}^{s - 1} (\mathrm{le}_E[j] \wedge \mathrm{thr}[D - s + 2j])$ ($0$ gates for $s = 0$, $2$ for $s = 1$, $2s$ for $s \ge 2$) plus $c_j(E)$ and final AND gives $1$ ($s = 0$), $20r$ ($s = 1$), $(4s + 5) C(4r, s)$ ($2 \le s \le r - 2$), $(4r + 3) C(4r, r - 1)$ ($s = r - 1$), and $(4r + 6) C(4r, r)$ ($s = r$).
  - Across servers $1$ and $2$, the only cross-server merges are the $2^r - 1 - r$ tail conjunctions $\pi_E$ ($E \subseteq \{3r, \dots, 4r - 1\}, |E| \ge 2$). Summing yields `c.size(outs) == allocated == G_coeff_hs(r)` identically for all $r \ge 3$ (at $r = 4$: $G_{\mathrm{coeff,hs}}(4) = 110{,}287$). Strict 64-DB final-protocol-output ODC auditing across all 6 replacements `{0, 1, a, ~a, b, ~b}` on `build_reconstruct_coeff_hs(3)` (11,024 gates, zero duplicate/negated wires, identical code path) over $4{,}500$ stratified and boundary executions confirms **`0` removable gates**.
- **Part 2 (Block accumulation & bit selection):** Masking and XORing all $2R$ returned $w$-bit blocks uses $w(4R - 1)$ gates; selecting bit $c \in [w]$ via reference circuit $M(w, 1)$ uses $3(w - 1)$ gates.

---

## 5. Scheme B: Split Full-Download with Lupanov 2-Level 1-Hot Selection

Given database $X \in \{0, 1\}^{n_0}$ ($n_0 \ge 4$) and parameter $b_1 \ge 1$ with $s_1 = 2^{b_1} < n_0$:
1. **Storage & Preprocess ($G_{P, j} = 0$):** Server 1 stores even-indexed bits $DS_1[t] = X[2t]$ ($0 \le t < h_1 = \lceil n_0 / 2 \rceil$) packed contiguously into $R_1 = \lceil h_1 / w \rceil$ 4 KiB blocks; Server 2 stores odd-indexed bits $DS_2[t] = X[2t + 1]$ ($0 \le t < h_2 = \lfloor n_0 / 2 \rfloor$) in $R_2 = \lceil h_2 / w \rceil$ blocks. Pure wiring ($0$ gates).
2. **Query ($G_Q = 0, C_{q, j} = 0$):** Send empty queries $q_1 = q_2 = \emptyset$ and retain client state $\mathrm{st} = i \in \{0, 1\}^\ell$ ($\ell = \lceil \log_2 n_0 \rceil$). Perfect privacy ($\varepsilon_p = 0$) is immediate.
3. **Answer ($G_{A, j} = 0$):** Server $j$ reads all $R_j$ blocks at hard-wired distinct addresses $0, \dots, R_j - 1$ ($B_j = R_j$) and outputs all $h_j$ bits $a_j = DS_j$ directly ($U_j = C_{a, j} = h_j$).
4. **Reconstruct (`build_reconstruct_split(n0, b1)`, $G_R = G_{\mathrm{oh2}}(b_1) + 2 n_0 + 2 q - 3 - \mathbf{1}[r_{\mathrm{tail}} = 1]$):**
   - Interleave $(a_1, a_2)$ by wire ordering into $Y[0 \dots n_0 - 1]$ with $Y[k] = X[k]$ ($0$ gates).
   - **Stage 1 (`build_onehot_pow2(c, i[:b1], b1)`, $G_{\mathrm{oh2}}(b_1)$ gates):** Balanced half-split 1-hot decoder returning $L[v] = \mathbf{1}[i \bmod s_1 = v]$ ($v \in [s_1]$): $0$ gates for $b = 1$, $4$ minterm gates for $b = 2$, and recursively `H[u] & L[v]` ($2^b$ gates, absorbing negation for $b_{\mathrm{lo}} = 1, v = 0$) for $b \ge 3$. By strong induction on $b$, Stage 1 builds exactly $G_{\mathrm{oh2}}(b)$ distinct, ODC-irredundant gates.
   - **Stage 2 (Per-block 1-hot inner selection, $2 n_0 - q - \mathbf{1}[r_{\mathrm{tail}} = 1]$ gates):** Partition $Y$ into $q = \lceil n_0 / s_1 \rceil$ contiguous blocks of size $\mathrm{cnt}_u$ ($s_1$ for $u < q - 1$, $r_{\mathrm{tail}}$ for $u = q - 1$). If $\mathrm{cnt}_u = 1$, pass $B[u] = Y[u s_1]$ ($0$ gates); otherwise compute $B[u] = \bigvee_{v = 0}^{\mathrm{cnt}_u - 1} (L[v] \wedge Y[u s_1 + v])$ ($2 \mathrm{cnt}_u - 1$ gates: $\mathrm{cnt}_u$ masking gates plus $\mathrm{cnt}_u - 1$ OR gates). Since $L$ is 1-hot, $B[u] = Y[u s_1 + (i \bmod s_1)]$ whenever $i \bmod s_1 < \mathrm{cnt}_u$.
   - **Stage 3 (Outer MUX tree `build_mux_tree(c, B, i[b1:])`, $3(q - 1)$ gates):** Exact reference multiplexer tree $M(q, 1)$ selecting $B[\lfloor i / s_1 \rfloor] = Y[i] = X[i]$ ($\varepsilon_c = 0$).

The three stages act on disjoint wire families (never merging any gates), giving exact total $G_R = G_{\mathrm{oh2}}(b_1) + 2 n_0 + 2 q - 3 - \mathbf{1}[r_{\mathrm{tail}} = 1]$. Every gate is whole-range ODC-irredundant without even exempting $M$; strict zero-exemption ODC auditing inside `costs.py` confirms **`0` removable gates** on both `(17, 2)` ($r_{\mathrm{tail}} = 1$) and `(19, 2)` (odd $q$, partial $r_{\mathrm{tail}} = 3$).

---

## 6. Exact Evaluation at $n = 10^{12}$ (`direct_sum` $857 \cdot \text{h17D9} + 1 \cdot \text{sfd317322362880b20}$)

1. **Native point `h17D9` (Theorem A at $r = 4, D = 9, m = 17, n' = 16, w = 32768$):**
   - $C(17, 9) = 24{,}310$, $n_0 = 32768 \cdot 24{,}310 = 796{,}590{,}080$.
   - $S_j = 32768 \cdot 2^{16} = 2{,}147{,}483{,}648$ bits.
   - $R_j = B_j = V(16, 4) = 2{,}517$, $U_j = C_{a, j} = 32768 \cdot 2{,}517 = 82{,}477{,}056$.
   - $G_{A, j} = 35 \cdot 4 - 7 = 133$ gates; $C_{q, j} = 17$ bits.
   - $Z(17, 9) = 371{,}034$, $G_{P, j} = 32768 \cdot 371{,}034 = 12{,}158{,}042{,}112$ gates.
   - $G_Q = Q_{\mathrm{unrank}}(4) + 17 = 1{,}838 + 17 = 1{,}855$ gates.
   - $G_{\mathrm{coeff,hs}}(4) = 110{,}287$, $G_R = 110{,}287 + 32768 \cdot (4 \cdot 2{,}517 - 1) + 98{,}301 = 330{,}084{,}044$ gates.

2. **Native point `sfd317322362880b20` (Theorem B at $n_0 = 317{,}322{,}362{,}880, b_1 = 20$):**
   - $h_1 = h_2 = 158{,}661{,}181{,}440$ (an exact multiple of $w = 32768$: $R_j = B_j = 4{,}841{,}955$, $w \cdot R_j = 158{,}661{,}181{,}440 = U_j = C_{a, j} = S_j$).
   - $G_{A, j} = G_{P, j} = C_{q, j} = G_Q = 0$.
   - $s_1 = 2^{20} = 1{,}048{,}576$, $q = \lceil 317{,}322{,}362{,}880 / 1{,}048{,}576 \rceil = 302{,}623$, $r_{\mathrm{tail}} = 196{,}608 \ne 1$.
   - $G_{\mathrm{oh2}}(20) = 1{,}050{,}816$, so $G_R = 1{,}050{,}816 + 2 \cdot 317{,}322{,}362{,}880 + 2 \cdot 302{,}623 - 3 = 634{,}646{,}381{,}819$ gates.

3. **Nominated `direct_sum` conversion (`a = 857` copies of `h17D9` + `b = 1` copy of `sfd317322362880b20` at $n = 10^{12}$):**
   - Coverage: $857 \cdot 796{,}590{,}080 + 1 \cdot 317{,}322{,}362{,}880 = 1{,}000{,}000{,}061{,}440 \ge 10^{12}$ (slack $61{,}440$ bits).
   - **$W = 857 \cdot (82{,}477{,}056 + 133) + 1 \cdot (158{,}661{,}181{,}440 + 0) = 229{,}344{,}132{,}413$** ($-54.13\%$ vs. Split Full-Download's $500{,}000{,}030{,}720$).
   - **$S = 857 \cdot 2{,}147{,}483{,}648 + 1 \cdot 158{,}661{,}181{,}440 = 1{,}999{,}054{,}667{,}776 \approx 1.999055\, n \le 2n$**.
   - **$C = 17 + 857 \cdot 82{,}477{,}056 + 0 + 1 \cdot 158{,}661{,}181{,}440 = 229{,}344{,}018{,}449$**.
   - **$L = 917{,}528{,}412{,}583$** (exact `direct_sum` client work: $857 \cdot 330{,}084{,}044 + 634{,}646{,}381{,}819 + 1{,}855 + 0 + 3{,}201$ routing/mux overhead verified by `depir_point`).
   - **$P = 857 \cdot (2{,}147{,}483{,}648 + 12{,}158{,}042{,}112) + 1 \cdot (158{,}661{,}181{,}440 + 0) = 12{,}418{,}496{,}757{,}760$**.

---

## 7. Native Points and Verification (`rules.md` §8.5)

`costs.py` emits only the two headline native points (`h17D9` and `sfd317322362880b20`) and the single nominated direct sum. `costs.small_case_test()` runs in ~6.8 s inside the sandbox (`checked = 24,638`, `passed = true`) and verifies:
1. **100% exhaustive verification of headline `build_unrank_comp(4)`** on every valid rank $s_{\mathrm{in}} \in [0, 24{,}310)$, with `11/11` branches matched (`0` uncovered) and **`0` non-exempt removable gates** in an exhaustive ODC scan (built with verbatim `reference_circuits.py` complementary-input folding).
2. **Exact live-cone == allocated == closed-form checks** for `Preprocess` ($r = 3$), `Answer_hs` ($r = 3, 4, 5, 6$), `Reconstruct_hs` ($r = 3, 4$), and `build_reconstruct_split` (`(16, 2), (17, 2), (19, 2), (20, 3)`), plus full end-to-end PIR retrieval on headline `h17D9` over $256 \times 64$ real half-space folded databases and on all 4 SFD small cases.
3. **Strict zero-bypass ODC audits across all 6 replacements `{0, 1, a, ~a, b, ~b}`:** exhaustive on all $24{,}310$ ranks of `build_unrank_comp(4)` (`0`), exhaustive DS-aware on all $131{,}072$ queries of headline `build_answer_hs(4)` (`0`), 64-DB final-protocol-output audit over $4{,}500$ stratified executions of `build_reconstruct_coeff_hs(3)` (`0`), and zero-exemption audit of `build_reconstruct_split` on `(17, 2)` and `(19, 2)` (`0`).

---

## 8. Relation to Published Work

- **Prior work.** Builds on the binary two-server finite-difference PIR framework of Henzinger and Ragavan (EUROCRYPT 2026; ePrint 2025/2008), our accepted plain binary $p^*$ elimination (`1c3c1b5d-c969-439f-9845-593db5fb8bb6`), and our accepted Split Full-Download Lupanov 2-level 1-hot scheme (`ec34c4c0-5fdf-4dd6-94e7-374f4d6a52fe`).
- **What is new here.** Combining our Half-Space Complement-Folded Binary Finite-Difference PIR (`h17D9`, $r = 4$) with Split Full-Download in a tight `direct_sum` ($857 \cdot \text{h17D9} + 1 \cdot \text{sfd317322362880b20}$), slashing $S \le 2n$ server work $W$ by **$-54.13\%$** (from $500{,}000{,}030{,}720$ down to **$229{,}344{,}132{,}413$**), communication $C$ by **$-54.13\%$**, and client work $L$ by **$-54.12\%$** at $S = 1.999055\,n$.
