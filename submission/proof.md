# Weighted Binary Finite-Difference PIR with Single-Coordinate Euler-Parity Elimination (4 KiB Records)

> Written against `rules.md` revision 6.4, sections 2 to 8, for grid size $n = 10^{12}$ bits. Every cost below is exact for the circuits described. `costs.py` evaluates the cost theorem (§0, §5), lists the 7 native points for $n = 10^{12}$ (§6), and exhaustively verifies the query circuit, simulation invariants, closed-form gate counts, and end-to-end PIR correctness (§4, `small_case_test()`).

**Notation.** $w = 32768 = 2^{15}$ (one 4 KiB block). $C(a, b) = \binom{a}{b}$ is a binomial coefficient, zero when $b < 0$ or $b > a$. $V(m, r) = \sum_{s=0}^{r} C(m, s)$ (and $0$ for $r < 0$). $[m] = \{0, \dots, m - 1\}$. For $U \subseteq [m]$, $1_U \in \{0, 1\}^m$ is its indicator vector, $|y| = \sum_p y_p$ is Hamming weight, $\mathrm{supp}(y) = \{p : y_p = 1\}$, and $\mathrm{int}(y) = \sum_p y_p 2^p$. All bit arithmetic is over $\mathbb{F}_2$; $\oplus$ is XOR, $\wedge$ is AND, $\vee$ is OR, $\neg$ is NOT.

---

## 0. The theorem

**Theorem.** Let $m_1$ and $D$ be integers with $D$ odd and $5 \le D \le m_1 / 2$. Put $r = (D - 1)/2 \ge 2$, $m = m_1 + 1$, $n' = m_1 - 1$, and $w = 32768$. There is a two-server information-theoretic PIR scheme for databases of

$$n_0 = w \cdot \big(C(m_1, D) + C(m_1, D - 2)\big)$$

bits, with **perfect correctness** ($\varepsilon_c = 0$) and **perfect one-server privacy** ($\varepsilon_p = 0$), whose fixed Boolean circuits have, for each server $j \in \{1, 2\}$ (both servers identical),

| Quantity | Exact value |
|---|---|
| $S_j$ (bits stored) | $w \cdot 2^{m_1 + 1}$ |
| $R_j$ (read nodes) | $R = V(m_1 - 1, r) + V(m_1 - 1, r - 2)$ |
| $B_j$ (distinct blocks read) | $R$ |
| $U_j$ (distinct stored bits used) | $w \cdot R$ |
| $G_{A, j}$ (answer gates) | $4 m_1 - 6$ |
| $G_{P, j}$ (preprocessing gates) | $w \cdot \big(Z(m_1, D) + Z(m_1, D - 2) + 2^{m_1} - V(m_1, D - 1)\big)$ |
| $C_{q, j}$, $C_{a, j}$ (message lengths) | $m_1 + 1$, $w \cdot R$ |

and, for the client,

$$G_Q = Q_w(m_1, D),$$
$$G_R = G_{\mathrm{coeff}}(m_1, D) + w \cdot \big(4 R - 1 - \mathbf{1}[r = 2]\big) + 3(w - 1),$$

where:
- $Z(m_1, d) = \sum_{p=0}^{m_1 - 1} \sum_{t=1}^{\min(d, m_1 - p)} C(m_1 - p - 1, t - 1) \cdot \big(2^p - V(p, d - t)\big)$,
- $Q_w(m_1, D)$ is the exact number of gates of the query circuit `build_query_weighted(m1, D)` of §4.3 (a procedure-defined count, rules §3, §8), and
- $G_{\mathrm{coeff}}(m_1, D)$ is the exact closed-form integer expression of §4.4:

$$G_{\mathrm{coeff}}(m_1, D) = (4 m_1 - 4) + 2 \cdot G_{\mathrm{srv}}(m_1, r),$$

with

$$G_{\mathrm{srv}}(m_1, r) = (9 m_1 - 9) + 5 \sum_{s=2}^{r} C(n', s) + 2 \sum_{s=1}^{r - 2} C(n', s) + 4\, C(n', r - 1) + 3\, C(n', r) + \Delta_1(n', r),$$

where

$$\Delta_1(n', r) = \begin{cases} 0 & \text{if } r = 2, \\ 2 + 3 n' & \text{if } r = 3, \\ 1 + \sum_{s=1}^{r - 4} C(n', s) + 5\, C(n', r - 3) + 4\, C(n', r - 2) & \text{if } r \ge 4. \end{cases}$$

Hence the five scored costs are

$$W = w \cdot R + (4 m_1 - 6), \qquad S = w \cdot 2^{m_1 + 1}, \qquad C = (m_1 + 1) + w \cdot R,$$
$$L = Q_w(m_1, D) + G_R, \qquad P = w \cdot 2^{m_1 + 1} + G_{P, j},$$

with error bounds $\varepsilon_c = \varepsilon_p = 0$ (`"perfect"`).

At the headline point $(m_1, D) = (32, 9)$ ($r = 4$, $n_0 = 1{,}029{,}395{,}447{,}808 \ge 10^{12}$, padded to $n = 10^{12}$), this gives:

$$W = 1{,}210{,}908{,}794, \quad S = 281{,}474{,}976{,}710{,}656, \quad C = 1{,}210{,}908{,}705,$$
$$L = 4{,}844{,}302{,}160, \quad P = 2{,}659{,}778{,}677{,}407{,}744,$$

strictly dominating the starter (`m33D9`) on all five costs ($-21.27\%$ in $W$, equal $S$, $-21.27\%$ in $C$, $-21.26\%$ in $L$, and $-4.93\%$ in $P$).

---

## 1. The scheme

**Weighted variables and monomials.** Consider $m = m_1 + 1$ binary variables $(y_0, \dots, y_{m_1 - 1}, y_{m_1}) \in \{0, 1\}^{m_1} \times \{0, 1\}$, where the $m_1$ *main* coordinates $0, \dots, m_1 - 1$ have weight $1$ and the single *auxiliary* coordinate $m_1$ has weight $2$. For any subset $U \subseteq [m_1 + 1]$, define its weighted size

$$\mathrm{wt}(U) = |U \cap [m_1]| + 2 \cdot \mathbf{1}[m_1 \in U].$$

Let $\mathcal{M} = \{T \subseteq [m_1 + 1] : \mathrm{wt}(T) = D\}$ be the family of weighted-degree-$D$ subsets. It partitions into:
- *Type 0* ($m_1 \notin T$): $D$-subsets of $[m_1]$ ($C(m_1, D)$ sets), and
- *Type 1* ($m_1 \in T$): $T = T' \cup \{m_1\}$ with $T' \subseteq [m_1]$ and $|T'| = D - 2$ ($C(m_1, D - 2)$ sets).

Thus $|\mathcal{M}| = M = C(m_1, D) + C(m_1, D - 2)$.

**Index.** The index $i \in [n_0]$ arrives as $\lceil \log_2 n_0 \rceil$ unsigned binary wires. Since $w = 2^{15}$, its low 15 bits are the copy number $c = i \bmod w$ and the remaining $b = \lceil \log_2 M \rceil$ bits are the rank $s = \lfloor i / w \rfloor \in [M]$ (wiring only). The rank names a unique $S \in \mathcal{M}$:
- If $0 \le s < C(m_1, D)$, then $m_1 \notin S$ and $S = \{c_1 < \dots < c_D\} \subseteq [m_1]$ is the $s$-th $D$-subset in colex order ($s = \sum_{t=1}^{D} C(c_t, t)$).
- If $C(m_1, D) \le s < M$, then $m_1 \in S$ and $S \setminus \{m_1\} = \{c_1 < \dots < c_{D - 2}\} \subseteq [m_1]$ is the $(s - C(m_1, D))$-th $(D - 2)$-subset in colex order ($s = C(m_1, D) + \sum_{t=1}^{D - 2} C(c_t, t)$).

**Polynomials.** Partition the database into $w$ copies. Copy $c \in [w]$ assigns coefficient $a^c_T = x_{w \cdot \mathrm{rank}(T) + c}$ to each $T \in \mathcal{M}$ and defines the weighted-homogeneous multilinear polynomial over $\mathbb{F}_2$:

$$f_c(y, y_{m_1}) = f_{c, 0}(y) \oplus y_{m_1} \cdot f_{c, 1}(y), \qquad y \in \{0, 1\}^{m_1},\ y_{m_1} \in \{0, 1\},$$

where

$$f_{c, 0}(y) = \bigoplus_{\substack{T \subseteq [m_1] \\ |T| = D}} a^c_T \prod_{p \in T} y_p, \qquad f_{c, 1}(y) = \bigoplus_{\substack{T' \subseteq [m_1] \\ |T'| = D - 2}} a^c_{T' \cup \{m_1\}} \prod_{p \in T'} y_p.$$

**Stored structure (both servers identical).** For every $(y, y_{m_1}) \in \{0, 1\}^{m_1} \times \{0, 1\}$, block number $\mathrm{int}(y) + y_{m_1} \cdot 2^{m_1} \in [2^{m_1 + 1}]$ stores the $w$ bits $f_0(y, y_{m_1}), \dots, f_{w - 1}(y, y_{m_1})$, with bit $c$ at offset $c$. Thus $S_j = w \cdot 2^{m_1 + 1}$ bits, and every block is one aligned 4 KiB record.

**Query.** On index $(s, c)$ and $m_1 + 1$ uniform coins $z = (z_0, \dots, z_{m_1}) \in \{0, 1\}^{m_1 + 1}$, the client computes $v = 1_S \in \{0, 1\}^{m_1 + 1}$ and $q_2 = z \oplus v$. It sends $q_1 = z$ to server 1 and $q_2 = z \oplus v$ to server 2, and retains client state $(v, q_{1, 0..m_1 - 1}, q_{2, 0..m_1 - 1}, c)$.

**Answer.** Server $j \in \{1, 2\}$ receives $q_j = (q, q_{m_1}) \in \{0, 1\}^{m_1} \times \{0, 1\}$. Define the pivot coordinate

$$p^* = \begin{cases} \min \{p \in [m_1] : q_p = 1\} & \text{if } q \ne 0^{m_1}, \\ m_1 - 1 & \text{if } q = 0^{m_1}, \end{cases}$$

and the order-preserving bijection $\phi_{p^*} : [m_1 - 1] \to [m_1] \setminus \{p^*\}$ given by $\phi_{p^*}(t) = t$ for $t < p^*$ and $\phi_{p^*}(t) = t + 1$ for $t \ge p^*$. Server $j$ reads and returns $R = V(m_1 - 1, r) + V(m_1 - 1, r - 2)$ blocks in fixed public order (by size, then lexicographically):
1. *Slice 0:* for every $E \subseteq [m_1 - 1]$ with $|E| \le r$, read block $\big(q \oplus 1_{\phi_{p^*}(E)},\ q_{m_1}\big)$;
2. *Slice 1:* for every $E \subseteq [m_1 - 1]$ with $|E| \le r - 2$, read block $\big(q \oplus 1_{\phi_{p^*}(E)},\ q_{m_1} \oplus 1\big)$.

The answer $a_j$ is the concatenation of these $R$ blocks ($w \cdot R$ bits).

**Reconstruction.** From $(v, q_{1, 0..m_1 - 1}, q_{2, 0..m_1 - 1})$, the client computes 1-bit linear-combination coefficients $c_j(b_E, E) \in \{0, 1\}$ for each server $j \in \{1, 2\}$ and each returned block (Lemma 5), XORs bitwise over the $w$ positions all blocks with $c_j(b_E, E) = 1$, and selects bit $c$ with a multiplexer tree.

---

## 2. Correctness

Fix any database $x \in \{0, 1\}^{n_0}$, any index $i$ (giving $c \in [w]$ and $S \in \mathcal{M}$ with $\mathrm{wt}(S) = D$), and any coin string $z \in \{0, 1\}^{m_1 + 1}$. Write $S_{\mathrm{main}} = S \cap [m_1]$ and $s_{m_1} = \mathbf{1}[m_1 \in S]$.

**Lemma 1 (Weighted Finite-Difference Identity).** $\bigoplus_{U \subseteq S} f_c(z \oplus 1_U) = a^c_S$.

*Proof.* By linearity over $\mathbb{F}_2$, it suffices to check a single monomial $g_T(y, y_{m_1}) = \prod_{p \in T} y_p$ with $T \in \mathcal{M}$. If $T = S$, the sum factors as $\prod_{p \in S} ((z_p \oplus 0) \oplus (z_p \oplus 1)) = 1$. If $T \ne S$, then since $\mathrm{wt}(T) = D = \mathrm{wt}(S)$ and every coordinate has positive weight ($1$ or $2$), $S$ cannot be a proper subset of $T$ (otherwise $\mathrm{wt}(S) < \mathrm{wt}(T)$). Hence there exists $p \in S \setminus T$; pairing $U \subseteq S$ with $U \triangle \{p\}$ cancels pairwise because $g_T$ does not depend on coordinate $p$. $\square$

**Lemma 2 (Two-Server Weighted Ball Split).** Put $q_1 = z$ and $q_2 = z \oplus 1_S$. Then

$$a^c_S = \Sigma_1 \oplus \Sigma_2, \qquad \Sigma_j := \bigoplus_{\substack{E \subseteq S \\ \mathrm{wt}(E) \le r}} f_c(q_j \oplus 1_E).$$

*Proof.* For every $U \subseteq S$, $\mathrm{wt}(U) + \mathrm{wt}(S \setminus U) = \mathrm{wt}(S) = D = 2r + 1$. Because $2r + 1$ is odd, exactly one of $\mathrm{wt}(U) \le r$ or $\mathrm{wt}(S \setminus U) \le r$ holds. Terms with $\mathrm{wt}(U) \le r$ appear once in $\Sigma_1$ via $E = U$; terms with $\mathrm{wt}(S \setminus U) \le r$ appear once in $\Sigma_2$ via $E = S \setminus U$, since $q_2 \oplus 1_{S \setminus U} = z \oplus 1_S \oplus 1_{S \setminus U} = z \oplus 1_U$. $\square$

Notice that $E \subseteq S$ with $\mathrm{wt}(E) \le r$ splits cleanly into two slices:
- Slice 0 ($m_1 \notin E$): $E \subseteq S_{\mathrm{main}}$ with $|E| \le r$;
- Slice 1 ($m_1 \in E$, active iff $s_{m_1} = 1$): $E = E_{\mathrm{main}} \cup \{m_1\}$ with $E_{\mathrm{main}} \subseteq S_{\mathrm{main}}$ and $|E_{\mathrm{main}}| \le r - 2$.

**Lemma 3 (Euler-Parity Homogeneity Identity).** For every $y \in \{0, 1\}^{m_1}$ and every $b \in \{0, 1\}$,

$$\bigoplus_{p \in \mathrm{supp}(y)} f_c(y \oplus e_p, b) = \big((|y| - 1) \bmod 2\big) \cdot f_c(y, b).$$

*Proof.* For any homogeneous multilinear polynomial $h(y) = \bigoplus_{|T| = d} c_T \prod_{p \in T} y_p$ of odd degree $d$ on $\{0, 1\}^{m_1}$ and any $y \in \{0, 1\}^{m_1}$: each $T \subseteq \mathrm{supp}(y)$ of size $d$ appears in $h(y \oplus e_p)$ for every $p \in \mathrm{supp}(y) \setminus T$, i.e., exactly $|y| - d$ times (and $0$ times if $|y| < d$, when both sides are $0$). Since $d$ is odd, $|y| - d \equiv |y| - 1 \pmod 2$, so $\bigoplus_{p \in \mathrm{supp}(y)} h(y \oplus e_p) = ((|y| - 1) \bmod 2) \cdot h(y)$. Both $f_{c, 0}$ (degree $D$, odd) and $f_{c, 1}$ (degree $D - 2$, odd) satisfy this identity with the *same* parity factor $(|y| - 1) \bmod 2$. Adding $f_{c, 0} \oplus b \cdot f_{c, 1}$ proves the lemma for both $b \in \{0, 1\}$. $\square$

**Lemma 4 (Single-Coordinate $p^*$ Elimination and the $q = 0^{m_1}$ Edge Case).** Fix server $j \in \{1, 2\}$, query $q_j = (q, q_{m_1})$, pivot $p^*$ as in §1, and slice $b_E \in \{0, 1\}$ with radius $R_b = r$ (for $b_E = 0$) or $R_b = r - 2$ (for $b_E = 1$). Let $b = q_{m_1} \oplus b_E$ and $\Sigma_{j, b_E} = \bigoplus_{E \subseteq S_{\mathrm{main}},\ |E| \le R_b} f_c(q \oplus 1_E, b)$.
1. If $q = 0^{m_1}$, then for every $F \subseteq [m_1]$ with $|F| \le R_b \le r$, we have $|q \oplus 1_F| = |F| \le r < 2r - 1 = D - 2 < D$ (using $D \ge 5 \iff r \ge 2$). Hence $f_c(q \oplus 1_F, b) = 0$ identically for *every* point in the ball, so $\Sigma_{j, b_E} = 0$ and *every* linear combination of the blocks returned by server $j$ equals $0 = \Sigma_{j, b_E}$.
2. If $q \ne 0^{m_1}$, then $q_{p^*} = 1$. For every $E \subseteq S_{\mathrm{main}}$ with $|E| \le R_b$ and $p^* \in E$ (which can occur only when $p^* \in S_{\mathrm{main}}$ and $R_b \ge 1$), write $E = E' \cup \{p^*\}$ with $p^* \notin E'$ and $|E'| \le R_b - 1$, and put $y = q \oplus 1_{E'}$. Then $y_{p^*} = 1$ and $|y| \equiv |q| + |E'| \pmod 2$. Solving Lemma 3 for $f_c(q \oplus 1_E, b) = f_c(y \oplus e_{p^*}, b)$ yields

$$f_c(q \oplus 1_{E' \cup \{p^*\}}, b) = \big((|q| + |E'| + 1) \bmod 2\big) \cdot f_c(q \oplus 1_{E'}, b) \;\oplus\; \bigoplus_{\substack{p \in [m_1] \setminus \{p^*\} \\ y_p = 1}} f_c(q \oplus 1_{E' \triangle \{p\}}, b).$$

Every term on the right-hand side has $p^* \notin E'$, $p^* \notin E' \triangle \{p\}$, and $|E' \triangle \{p\}| \le |E'| + 1 \le R_b$, so every term is among the blocks returned by server $j$ in slice $b_E$. $\square$

**Lemma 5 (Exact Closed-Form Reconstruction Coefficients).** Assume $q \ne 0^{m_1}$ (by Lemma 4(1), when $q = 0^{m_1}$ any coefficient vector evaluates to $0 = \Sigma_{j, b_E}$). Let $\alpha = \mathbf{1}[p^* \in S_{\mathrm{main}}]$, $q_{\mathrm{par}} = |q| \bmod 2$, and $\beta = \bigoplus_{p=0}^{m_1 - 1} (q_p \vee v_p)$. For any $F \subseteq [m_1] \setminus \{p^*\}$ with $|F| \le R_b$, let $k = |F|$. Collecting all contributions to $f_c(q \oplus 1_F, b)$ in $\Sigma_{j, b_E}$ after applying Lemma 4(2) gives the exact coefficient $c(F) \in \{0, 1\}$:
- If $|F \setminus S_{\mathrm{main}}| \ge 2$: $c(F) = 0$.
- If $F \setminus S_{\mathrm{main}} = \{p_0\}$ (exactly one element outside $S_{\mathrm{main}}$): $c(F) = \alpha \wedge q_{p_0}$ (when $R_b \ge 1$; and $0$ if $R_b = 0$).
- If $F \subseteq S_{\mathrm{main}}$:
  - If $\alpha = 0$ or $R_b = 0$: $c(F) = 1$.
  - If $\alpha = 1$ and $R_b \ge 1$:
    - $k = R_b$: $c(F) = 1 \oplus \bigoplus_{p \in F} q_p$;
    - $k = R_b - 1$: $c(F) = q_{\mathrm{par}} \oplus (k \bmod 2) \oplus \bigoplus_{p \in F} q_p$;
    - $k \le R_b - 2$: $c(F) = \beta$ (independent of $F$!).

Moreover, across servers 1 and 2 ($q_1 = z_{0..m_1 - 1}$, $q_2 = q_1 \oplus v_{0..m_1 - 1}$):
1. $q_{2, \mathrm{par}} = \neg q_{1, \mathrm{par}}$ because $|S_{\mathrm{main}}| \in \{D, D - 2\}$ is always odd;
2. $\beta_1 = \beta_2 = \beta$ because $(z_p \oplus v_p) \vee v_p = z_p \vee v_p$ for every $p \in [m_1]$;
3. Replacing $q_{1, 0} \vee v_0$ by $v_0$ in $\beta$ preserves all outputs on every valid execution: the two differ only when $q_{1, 0} = 1$ and $v_0 = 0$, in which case $q_{2, 0} = q_{1, 0} \oplus v_0 = 1$ as well, forcing $p_1^* = p_2^* = 0$ and $\alpha_1 = \alpha_2 = v_0 = 0$, so neither server observes $\beta$ ($\gamma_j = \neg\alpha_j \vee \beta = 1$).

*Proof.* Four terms in Lemma 4(2) can produce $F$ ($p^* \notin F, |F| = k \le R_b$):
1. *Direct term* ($E = F$, $p^* \notin E$): contributes $\mathbf{1}[F \subseteq S_{\mathrm{main}}]$.
2. *Self term* ($E' = F$, requires $\alpha = 1$ and $k \le R_b - 1$): contributes $\mathbf{1}[F \subseteq S_{\mathrm{main}}] \cdot ((|q| + k + 1) \bmod 2)$.
3. *Downward neighbor* ($E' = F \setminus \{p\}$ for $p \in F$; always $|E'| = k - 1 \le R_b - 1$, requires $\alpha = 1$ and $R_b \ge 1$): we need $F \setminus \{p\} \subseteq S_{\mathrm{main}}$ and $(q \oplus 1_{E'})_p = q_p = 1$. If $|F \setminus S_{\mathrm{main}}| \ge 2$ no $p$ qualifies; if $F \setminus S_{\mathrm{main}} = \{p_0\}$ only $p = p_0$ qualifies, contributing $q_{p_0}$; if $F \subseteq S_{\mathrm{main}}$ every $p \in F$ qualifies, contributing $\bigoplus_{p \in F} q_p$.
4. *Upward neighbor* ($E' = F \cup \{p\}$ for $p \in [m_1] \setminus (F \cup \{p^*\})$; requires $\alpha = 1$ and $k \le R_b - 2$): we need $F \cup \{p\} \subseteq S_{\mathrm{main}}$ and $(q \oplus 1_{E'})_p = 1 \oplus q_p = 1$, contributing $\mathbf{1}[F \subseteq S_{\mathrm{main}}] \cdot \bigoplus_{p \in S_{\mathrm{main}} \setminus (F \cup \{p^*\})} (1 \oplus q_p)$.

Summing (1)–(4) mod 2 for $F \subseteq S_{\mathrm{main}}$ with $\alpha = 1$:
- For $k = R_b$: (1)+(3) $= 1 \oplus \bigoplus_{p \in F} q_p$.
- For $k = R_b - 1$: (1)+(2)+(3) $= 1 \oplus (q_{\mathrm{par}} \oplus k \oplus 1) \oplus \bigoplus_{p \in F} q_p = q_{\mathrm{par}} \oplus k \oplus \bigoplus_{p \in F} q_p$.
- For $k \le R_b - 2$: note $\bigoplus_{p \in F} q_p = k \oplus \bigoplus_{p \in F} (1 \oplus q_p)$ and $1 \oplus q_{p^*} = 0$ (since $q_{p^*} = 1$), so (1)+(2)+(3)+(4) equals
  $$q_{\mathrm{par}} \oplus \bigoplus_{p \in S_{\mathrm{main}}} (1 \oplus q_p) = \bigoplus_{p = 0}^{m_1 - 1} \big(q_p \oplus (v_p \wedge \neg q_p)\big) = \bigoplus_{p = 0}^{m_1 - 1} (q_p \vee v_p) = \beta.$$

Properties (1)–(3) follow immediately from the displayed identities. Multiplying slice 1 by $v_{m_1}$ and summing slices 0 and 1 over $j \in \{1, 2\}$ recovers $\Sigma_1 \oplus \Sigma_2 = a^c_S = x_i$ for every database, index, and coin string: **correctness is perfect** ($\varepsilon_c = 0$). $\square$

---

## 3. Privacy

Server $j$'s view consists of its deterministic preprocessed data structure $DS_j$ and its query $q_j \in \{0, 1\}^{m_1 + 1}$; servers use no coins and their read addresses and answers are deterministic functions of $(DS_j, q_j)$. Since $z$ is uniform on $\{0, 1\}^{m_1 + 1}$, $q_1 = z$ is uniform on $\{0, 1\}^{m_1 + 1}$, and for every fixed $v = 1_S \in \{0, 1\}^{m_1 + 1}$, $q_2 = z \oplus v$ is also uniform on $\{0, 1\}^{m_1 + 1}$. Thus for every database and every pair of indices, each server's complete view has the exact same distribution: **privacy is perfect** ($\varepsilon_p = 0$).

---

## 4. Circuits and exact gate counts

Every gate is any Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (`rules.md` §3).

### 4.1 Preprocessing: $G_{P, j} = w \cdot \big(Z(m_1, D) + Z(m_1, D - 2) + 2^{m_1} - V(m_1, D - 1)\big)$

Per copy $c \in [w]$, build $f_{c, 0}(y)$ and $f_{c, 1}(y)$ on $\{0, 1\}^{m_1}$ separately via the $m_1$-step subset zeta transform ($p = 0, \dots, m_1 - 1$; for every $y$ with $y_p = 1$, replace $F(y)$ by $F(y) \oplus F(y \oplus e_p)$):
1. Starting from $F_0(y) = a^c_y$ for $|y| = D$ and $0$ otherwise, a step charges a gate iff both inputs are non-constant, i.e., upper weight $t \in [1, \min(D, m_1 - p)]$ and lower weight $a \ge D - t + 1$: exactly $Z(m_1, D)$ XOR gates. All input pairs are distinct and non-constant.
2. Starting from $F_1(y) = a^c_{y \cup \{m_1\}}$ for $|y| = D - 2$ and $0$ otherwise, the same transform charges exactly $Z(m_1, D - 2)$ XOR gates.
3. For slice $y_{m_1} = 0$, output $F_0(y)$ (wiring, 0 gates). For slice $y_{m_1} = 1$, output $F_0(y) \oplus F_1(y)$:
   - If $|y| < D - 2$: both are constant $0$ (0 gates).
   - If $D - 2 \le |y| \le D - 1$: $F_0(y) = 0$ and $F_1(y)$ is non-constant, so output wire $F_1(y)$ (0 gates).
   - If $|y| \ge D$: both $F_0(y)$ and $F_1(y)$ are non-constant and depend on disjoint subsets of input bits (Type 0 vs. Type 1 coefficients), so every pair is distinct, non-equal, and non-complementary: exactly $2^{m_1} - V(m_1, D - 1)$ XOR gates.

The $w$ copies are independent, giving $G_{P, j} = w \cdot (Z(m_1, D) + Z(m_1, D - 2) + 2^{m_1} - V(m_1, D - 1))$. Every block $(y, y_{m_1})$ is read and output on execution $q_j = (y, y_{m_1})$ at read node $E = \emptyset$ of slice 0, so no stored bit is padding (`rules.md` §5 kind 1). `costs.small_case_test()` builds `build_preprocess_1copy(m1, D)` and verifies this exact gate count on $(10, 5)$, $(11, 5)$, and $(14, 7)$.

### 4.2 Answer: $G_{A, j} = 4 m_1 - 6$, $R_j = B_j = V(m_1 - 1, r) + V(m_1 - 1, r - 2)$, $U_j = w \cdot R_j$

On input $q_j = (q_0, \dots, q_{m_1 - 1}, q_{m_1})$, define prefix ORs $\mathrm{seen}[0] = 0$, $\mathrm{seen}[1] = q_0$, and for $p = 2, \dots, m_1 - 1$:

$$\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1} \qquad (m_1 - 2 \text{ OR gates}).$$

Then $\mathrm{seen}[p] = \mathbf{1}[p > p^*]$ for every $p \in [m_1]$ (including when $q = 0^{m_1}$, where $p^* = m_1 - 1$ and $\mathrm{seen}[p] = 0$ for all $p$). For each read node indexed by $(E, b_{\mathrm{last}})$ ($E \subseteq [m_1 - 1]$, $b_{\mathrm{last}} \in \{0, 1\}$), coordinate $p \in [m_1]$ belongs to $\phi_{p^*}(E)$ iff $(p \in E \wedge p < p^*) \vee (p - 1 \in E \wedge p > p^*)$. Using $p < p^* \iff \neg\mathrm{seen}[p] \wedge \neg q_p$, each bit of the $(m_1 + 1)$-bit block address $\mathrm{addr}[0..m_1]$ (with constant base $0$) simplifies as follows:
- **$p = 0$:** $\mathrm{addr}[0] = q_0$ if $0 \notin E$, and $q_0 \oplus \neg q_0 = 1$ (constant `ONE`, **0 gates**) if $0 \in E$.
- **$1 \le p \le m_1 - 2$:** write $a = \mathbf{1}[p \in E]$, $b = \mathbf{1}[p - 1 \in E]$ (public constants per read node):
  - $(a, b) = (0, 0)$: $q_p$ (wire, 0 gates);
  - $(a, b) = (1, 0)$: $q_p \oplus (\neg\mathrm{seen}[p] \wedge \neg q_p) = q_p \vee \neg\mathrm{seen}[p]$ (table `0b1101`, 1 gate);
  - $(a, b) = (0, 1)$: $q_p \oplus \mathrm{seen}[p]$ (XOR, 1 gate);
  - $(a, b) = (1, 1)$: $q_p \oplus (\mathrm{seen}[p] \vee \neg q_p) = \neg(q_p \wedge \mathrm{seen}[p])$ (NAND, table `0b0111`, 1 gate).
  Because $r \ge 2$ and $m_1 - 1 \ge 9$, all three patterns $(1, 0), (0, 1), (1, 1)$ occur for every $p \in \{1, \dots, m_1 - 2\}$ (via $E = \{p\}, \{p - 1\}, \{p - 1, p\}$), and since $q_p$ is independent of $\mathrm{seen}[p]$ all three gates are distinct: $3(m_1 - 2)$ gates.
- **$p = m_1 - 1$:** $\mathrm{addr}[m_1 - 1] = q_{m_1 - 1}$ if $m_1 - 2 \notin E$, and $q_{m_1 - 1} \oplus \mathrm{seen}[m_1 - 1]$ if $m_1 - 2 \in E$ (**1 gate**, used since $r \ge 2$).
- **$p = m_1$:** $\mathrm{addr}[m_1] = q_{m_1}$ for slice 0 ($b_{\mathrm{last}} = 0$) and $\neg q_{m_1}$ for slice 1 ($b_{\mathrm{last}} = 1$, **1 NOT gate**, feeding read addresses directly and thus exempt from NOT-absorption; used since $r - 2 \ge 0$).

Total answer gates:

$$G_{A, j} = (m_1 - 2) + 3(m_1 - 2) + 1 + 1 = 4 m_1 - 6.$$

For any fixed $q_j$, $\phi_{p^*}$ is injective on subsets of $[m_1 - 1]$ and slices 0 and 1 differ on bit $m_1$, so all $R = V(m_1 - 1, r) + V(m_1 - 1, r - 2)$ read addresses are pairwise distinct on every execution: $B_j = R$, no static duplicate reads exist, and every bit of every read block is forwarded to $a_j$, giving $U_j = w \cdot R$. Exhaustive `odc_scan.py` scans on $(10, 5), (11, 5), (12, 5), (14, 7)$ confirm **0** removable gates.

### 4.3 Query: $G_Q = Q_w(m_1, D)$

`build_query_weighted(m1, D)` takes the rank $s$ ($b = \lceil \log_2 M \rceil$ wires) and coins $z \in \{0, 1\}^{m_1 + 1}$, unranks $s \mapsto v = 1_S$ via `build_unrank_weighted`, and outputs $v$ and $q_2 = z \oplus v$ (absorbing any primary-output negation of $v_p$ into XNOR).

**Uniform structural construction (`build_unrank_weighted`).** All internal wires are tracked as signed literals `(wire, polarity)` via `lgate`, folding constants, single-argument tables, equal inputs, and complementary inputs, and deduplicating identical gates (`Circuit.gate`). At compile time, for every reachable true remaining count $t^* \in \{0, \dots, D\}$, the builder tracks:
- a sound union of closed integer intervals `bus_iv[t*]` (merged with `merge_iv_c`, hull-collapsed when `len(res) > IV_CAP = 8`; block splits via `split_blocks_c` hull-collapsed when `ke - k > BLOCK_CAP = 4`),
- the set `pending_shifts[t*]` of bit indices $j$ where a Rule-4b shift $+2^j$ may be active, and
- an optional flag `r4b_msb_only[t*] = (w_{t*} - 1, C(p, t*))`.

The construction proceeds in two phases:
1. **Top step ($p = m_1$, weight-2 coordinate).** Compare $s \ge C(m_1, D)$ on $w_{\mathrm{top}} = b$ bits against capacity $M = C(m_1, D) + C(m_1, D - 2)$ and residual width $\mathrm{rem\_w}_{\mathrm{top}} = \lceil \log_2 C(m_1, D - 2) \rceil$, skipping any carry bit $j \ge \mathrm{rem\_w}_{\mathrm{top}}$ with $k_j = 1$, bit $j$ of $C(m_1, D)$ equal to $0$, and $(C(m_1, D) \mathbin{\&} \neg(2^{j+1} - 1)) \mid 2^j \ge M$ (top Rule 3), and emitting the final active carry gate non-negated as $v_{m_1}$. Update bits $j < \mathrm{rem\_w}_{\mathrm{top}}$ of $s$ via carry-delta subtraction of $C(m_1, D)$ gated by $v_{m_1}$ (applying Rule 4b when `_check_multistep_r4b(m1, D, j, C(m1, D), M, is_top=True)` holds, which checks the forced-take chain starting at $(m_1 - 1, D - 2)$). Trim $s$ to $\lceil \log_2 C(m_1, D) \rceil$ bits (note $C(m_1, D) \ge C(m_1, D - 2)$ since $D \le m_1 / 2$) and initialize the state flags $T = \{D : \neg v_{m_1},\ D - 2 : v_{m_1}\}$ with sound interval sets `bus_iv[D] = [(0, C(m1, D) - 1)]` and `bus_iv[D - 2]`.
2. **Main loop ($p = m_1 - 1$ down to $0$).** Execute the exact same five structural rules as the starter's colex unranker (per-step bus trim to $b_p = \lceil \log_2 \max_{t \in T} C(p + 1, t) \rceil$; per-state ripple carry with Rule-3 cap-prefix carry folding; Rule-5 sound guard omission using `bus_iv`; Rule-1 skipping $t = 1$ residual updates; Rule-2 trimming to $\mathrm{rem\_w}$ and Rule-4/4b carry-delta / multi-step observability folding). Because $D \ge 5$ and $m_1 \ge 2D$, state $t = 1$ (from initial state $D - 2$) is already reached by $p = m_1 - D + 2 \ge D + 2 \ge 7$, so $0 \in \mathrm{dom}(\mathrm{bus\_iv})$ whenever $p \le 4$; no Rule-5b special case is needed, and every physical state flag $\tau_t$ ($t \in \{1, \dots, D\}$) is *exact* one-hot at every step $p = m_1 - 1, \dots, 0$.

**Whole-range correctness invariant (for all odd $D$ with $5 \le D \le m_1 / 2$).** For any valid rank $s_0 \in [0, M)$ naming $S \in \mathcal{M}$, let $(t^*, r^*)$ at step $p \in \{m_1 - 1, \dots, 0\}$ be the exact remaining count $t^* = |S \cap [p + 1]| \in \{0, \dots, D\}$ and colex residual $r^* \in [0, C(p + 1, t^*))$. By downward induction on $p = m_1 - 1, \dots, 0$:
- **(I1)** For every $t \in T$, $\tau_t = \mathbf{1}[t^* = t]$ (exact one-hot; no Rule-5b exception exists).
- **(I2)** If $t^* \ge 1$, $s_{\mathrm{bus}} \bmod 2^{w_{t^*}} = r^* + \delta$ where $\delta = 0$, or $\delta = 2^j$ with $j \in \mathrm{pending\_shifts}[t^*]$ satisfying the forced-take chain contract $C(p - k, t^* - k) \le r^*_k < 2^j$ until $t^* - k = 1$ or $\mathrm{rem\_w} \le j$; and if `r4b_msb_only[t*] = (w_{t*} - 1, C(p, t*))`, then $s_{w_{t^*} - 1} = \mathbf{1}[r^* \ge C(p, t^*)]$.
- **(I3)** $t^* \in \mathrm{dom}(\mathrm{bus\_iv})$ and $s_{\mathrm{bus}} \in \mathrm{bus\_iv}[t^*]$.

*Proof sketch.* Base ($p = m_1 - 1$): top step compares $s_0 \ge C(m_1, D)$ exactly (top Rule 3 skips only bits where $s_0 < M$ forces $s_{0, j} = 0$ on the boundary prefix), setting $v_{m_1} = \mathbf{1}[m_1 \in S]$, $T = \{D: \neg v_{m_1}, D - 2: v_{m_1}\}$, and subtracting $C(m_1, D)$ on bits $< \mathrm{rem\_w}_{\mathrm{top}}$ when $v_{m_1} = 1$ (with any top Rule-4b shift verified by `_check_multistep_r4b` along $(m_1 - 1, D - 2), \dots$). Thus (I1)–(I3) hold at $p = m_1 - 1$. Inductive step $p \to p - 1$: identical to the exact one-hot case of the colex unranker — for every active $t \ne t^*$, (I3) ensures any Rule-5 unguarded comparison returns $0$ (or for $t = 1, t^* \ge 1$ is dominated by $\iota_{t^*} = 1$ without modifying $s$ or $\tau_1$); hence $v_p = \mathbf{1}[p \in S]$, $\iota_t = \mathbf{1}[t^* = t \wedge p \in S]$ for all $t \ge 2$, preserving (I1), (I2), and the sound interval over-approximation (I3). $\square$

**Exact `Q_w(m1, D)` values for the 7 listed points:**

| $(m_1, D)$ | `Q_w(m1, D)` | $(m_1, D)$ | `Q_w(m1, D)` | $(m_1, D)$ | `Q_w(m1, D)` | $(m_1, D)$ | `Q_w(m1, D)` |
|---|---:|---|---:|---|---:|---|---:|
| (25, 11) | 4,204 | (26, 11) | 4,683 | (27, 9) | 4,425 | (28, 9) | 4,791 |
| (29, 11) | 6,120 | (30, 9) | 5,500 | (32, 9) | 6,241 | | |

**ODC verification scope (`checkers/odc_scan.py`):**
- *Exhaustively verified `0` removable gates (`const=0, own_input=0, absorbable_not=0` across 100% of ranks and masks):* all 13 in-range pairs $(m_1, D)$ with $5 \le D \le m_1/2$ and $M \le 20{,}000$, namely $(10,5), (11,5), (12,5), (13,5), (14,5), (14,7), (15,5), (15,7), (16,5), (16,7), (17,5), (18,5), (19,5)$.
- *100% witness-certified `0` removable gates on all 7 listed `PARAMS`:* on every listed point including headline $(32, 9)$ (`6,241` gates), state-stratified boundary witness vectors verified separating valid ranks for **100%** of gates (`0` removable gates and `0` absorbable NOTs).

**Exhaustive small-case, invariant, and branch-coverage verification (`rules.md` §8.5).** `costs.small_case_test()` exhaustively checks all 8 cases in `SMALL_CASES = [(6, 5), (10, 5), (11, 5), (12, 5), (13, 5), (14, 5), (14, 7), (16, 5)]` on **every** valid rank $s \in [0, M)$ and **every** mask $z \in \{0, 1\}^{m_1 + 1}$ (30.64 billion output-wire checks in ~28 s), mechanically verifies `(I1)-(I3)` on every rank and step, verifies exact `Preprocess`, `Answer`, and `Reconstruct` gate counts and end-to-end PIR retrieval on `(10, 5)`, `(11, 5)`, and `(14, 7)` (plus closed-form `Answer` and `Reconstruct` gate counts at $r = 4$ on `(18, 9)`), and asserts `branch_coverage_report(SMALL_CASES, PARAMS)` has **0** uncovered branches. Source-line tracing confirms **423** executed lines in `SMALL_CASES` vs. **412** in `PARAMS` (**0** missing lines). (As explicitly permitted by `rules.md` §8.5, `(6, 5)` lies outside $D \le m_1/2$ to cover `top_r4b_kb1` in 3,328 exhaustive inputs.)

| Construction branch | Exhaustive firings (`SMALL_CASES`) | Listed `PARAMS` firings (7 pts) | Exhaustive cases firing it |
|---|---:|---:|---|
| `block_hull_collapse` | 12 | 662 | `(14, 5)`×2, `(16, 5)`×10 |
| `carry_kb0` | 932 | 7,913 | all 8 |
| `carry_kb1` | 871 | 6,956 | all 8 |
| `const_zero` | 42 | 69 | all 8 |
| `iv_hull_collapse` | 2 | 24 | `(14, 5)`×1, `(16, 5)`×1 |
| `rule1_skip_t1` | 70 | 142 | all 8 |
| `rule2_trim_rem_w` | 266 | 1,214 | all 8 |
| `rule3_cap_prefix_skip` | 36 | 242 | all 7 in-range |
| `rule3_only_msb_ge` | 1 | 0 | `(6, 5)`×1 |
| `rule4_normal_kb0` | 672 | 6,725 | all 8 |
| `rule4_normal_kb1` | 603 | 5,866 | all 8 |
| `rule4b_1step_kb0` | 15 | 48 | all 8 |
| `rule4b_1step_kb1` | 18 | 63 | all 8 |
| `rule4b_multistep_kb1` | 2 | 27 | `(14, 7)`×2 |
| `rule4b_pend_skip` | 4 | 81 | `(14, 7)`×4 |
| `rule5_guarded` | 334 | 1,356 | all 8 |
| `rule5_t1_dom` | 2 | 0 | `(6, 5)`×2 |
| `rule5_unguarded` | 2 | 0 | `(6, 5)`×2 |
| `top_carry_kb0` | 46 | 92 | all 8 |
| `top_carry_kb1` | 35 | 74 | all 8 |
| `top_r4_normal_kb0` | 36 | 82 | all 8 |
| `top_r4_normal_kb1` | 29 | 68 | all 8 |
| `top_r4b_kb0` | 1 | 0 | `(13, 5)`×1 |
| `top_r4b_kb1` | 1 | 1 | `(6, 5)`×1 |
| `top_rule3_skip` | 2 | 2 | `(16, 5)`×2 |

### 4.4 Reconstruction: $G_R = G_{\mathrm{coeff}}(m_1, D) + w \cdot (4 R - 1 - \mathbf{1}[r = 2]) + 3(w - 1)$

Client state provides $(v_0, \dots, v_{m_1})$, $(q_{1, 0}, \dots, q_{1, m_1 - 1})$, $(q_{2, 0}, \dots, q_{2, m_1 - 1})$, and copy index $c \in [w]$. Write $n' = m_1 - 1$.

**Part 1: Coefficient subcircuit ($G_{\mathrm{coeff}}(m_1, D)$ gates).**
- *Shared across both servers ($4 m_1 - 4$ gates):*
  - $q_{1, \mathrm{par}} = \bigoplus_{p=0}^{m_1 - 1} q_{1, p}$: $m_1 - 1$ XOR gates (by Lemma 5(1), $q_{2, \mathrm{par}} = \neg q_{1, \mathrm{par}}$ is absorbed without gates).
  - $\beta = v_0 \oplus \bigoplus_{p=1}^{m_1 - 1} (q_{1, p} \vee v_p)$ (using Lemma 5(2)–(3)): $(m_1 - 1)$ OR gates + $(m_1 - 1)$ XOR gates $= 2 m_1 - 2$ gates.
  - Adjacent differences $dv_t = v_t \oplus v_{t + 1}$ for $t \in [n']$: $m_1 - 1$ XOR gates (shared by both servers' $\tilde{v}_t$ multiplexers).
- *Per server $j \in \{1, 2\}$ ($G_{\mathrm{srv}}(m_1, r)$ gates each, with $q = q_{j, 0..m_1 - 1}$):*
  1. Prefix ORs $\mathrm{seen}[1] = q_0$, $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ ($p = 2..m_1 - 1$): $m_1 - 2$ gates.
  2. Pivot membership $\alpha = v_{p^*} = (q_0 \wedge v_0) \vee \bigvee_{p=1}^{m_1 - 2} ((q_p \wedge \neg\mathrm{seen}[p]) \wedge v_p) \vee ((\neg\mathrm{seen}[m_1 - 1]) \wedge v_{m_1 - 1})$: $1 + 2(m_1 - 2) + 1 + (m_1 - 1) = 3 m_1 - 3$ gates.
  3. Compressed vectors $\tilde{v}_t = v_t \oplus (\mathrm{seen}[t + 1] \wedge dv_t)$ ($2 n'$ gates) and $\tilde{q}_t = \mathrm{seen}[t + 1] \wedge q_{t + 1}$ ($n'$ gates; note that when $\mathrm{seen}[t + 1] = 0$, $q_t = 0$ identically, so no 3-gate MUX is needed!).
  4. Global interior wire $\gamma = \neg\alpha \vee \beta$ (table `0b1011`): $1$ gate.
  5. Subset DP over $E \subseteq [n']$, $1 \le |E| \le r$:
     - $|E| = 1$: $\pi_{\{t\}} = \tilde{v}_t$ (wire), $\sigma_{\{t\}} = \tilde{q}_t$ (wire), and $\hat{\psi}_{\{t\}} = \alpha \wedge (\tilde{q}_t \wedge \neg\tilde{v}_t)$ ($2 n'$ gates).
     - $2 \le |E| \le r$ (with $E = E_0 \cup \{t\}$, $t = \max E$): $\pi_E = \pi_{E_0} \wedge \tilde{v}_t$ (1 gate), $\hat{\psi}_E = (\hat{\psi}_{E_0} \wedge \tilde{v}_t) \oplus (\pi_{E_0} \wedge \hat{\psi}_{\{t\}})$ (3 gates), and $\sigma_E = \sigma_{E_0} \oplus \tilde{q}_t$ (1 gate): $5 \sum_{s=2}^{r} C(n', s)$ gates.
     (Note: summing the linear terms $m_1 - 2 + 3 m_1 - 3 + 2 n' + n' + 1 + 2 n' = 9 m_1 - 9$.)
  6. Slice-0 coefficients ($R_0 = r \ge 2$):
     - $|E| = 0$: $c_j(0, \emptyset) = \gamma$ (0 gates).
     - $1 \le |E| \le r - 2$: $(\pi_E \wedge \gamma) \oplus \hat{\psi}_E$ ($2 \sum_{s=1}^{r - 2} C(n', s)$ gates).
     - $|E| = r - 1$: $(\pi_E \wedge (\neg\alpha \vee (\sigma_E \oplus q_{1, \mathrm{par}} \oplus \mathrm{flip}))) \oplus \hat{\psi}_E$ where $\mathrm{flip} = ((r - 1) \oplus \mathbf{1}[j = 2]) \bmod 2$ (using XOR or XNOR for the parity bit, so 4 gates per set: $4\, C(n', r - 1)$ gates).
     - $|E| = r$: $(\pi_E \wedge \neg(\alpha \wedge \sigma_E)) \oplus \hat{\psi}_E$ (3 gates per set: $3\, C(n', r)$ gates).
  7. Slice-1 coefficients ($R_1 = r - 2$, gated by $v_{m_1}$):
     - If $r = 2$: $R_1 = 0$, only $E = \emptyset$ with shared coefficient $v_{m_1}$ (0 gates).
     - If $r = 3$: $R_1 = 1$. For $|E| = 0$: $v_{m_1} \wedge (\neg\alpha \vee (q_{1, \mathrm{par}} \oplus \mathbf{1}[j = 2]))$ (2 gates). For $|E| = 1$: note $(\tilde{v}_t \wedge \neg(\alpha \wedge \tilde{q}_t)) \oplus (\alpha \wedge \tilde{q}_t \wedge \neg\tilde{v}_t) = \tilde{v}_t \oplus (\alpha \wedge \tilde{q}_t)$, so $v_{m_1} \wedge (\tilde{v}_t \oplus (\alpha \wedge \tilde{q}_t))$ takes 3 gates per $t$: $2 + 3 n'$ gates.
     - If $r \ge 4$: $R_1 = r - 2 \ge 2$. For $|E| = 0$: $v_{m_1} \wedge \gamma$ (1 gate). For $1 \le |E| \le r - 4$: $v_{m_1} \wedge c_j(0, E)$ (1 gate each). For $|E| = r - 3$: $v_{m_1} \wedge ((\pi_E \wedge (\neg\alpha \vee (\sigma_E \oplus q_{1, \mathrm{par}} \oplus \mathrm{flip}))) \oplus \hat{\psi}_E)$ (5 gates each). For $|E| = r - 2$: $v_{m_1} \wedge ((\pi_E \wedge \neg(\alpha \wedge \sigma_E)) \oplus \hat{\psi}_E)$ (4 gates each).

All gates have distinct non-constant input pairs, so no two gates merge; `costs.small_case_test()` builds `build_reconstruct_coeff(m1, D)` and verifies exact equality with `coeff_gates(m1, D)` on $(10, 5)$, $(11, 5)$, $(14, 7)$, and $(18, 9)$. Exhaustive `odc_scan.py` over all $380{,}928$ valid $(S, z)$ pairs on $(10, 5)$ and stratified scans covering every pivot tail on $(14, 7)$ and $(18, 9)$ confirm **0** removable gates.

**Part 2: Block accumulation and bit selection.**
- If $r = 2$: for each of the $w$ bit positions, mask all $2(R - 1)$ slice-0 blocks ($2R - 2$ ANDs), combine the two slice-1 blocks via $v_{m_1} \wedge (A_{1, \mathrm{slice1}} \oplus A_{2, \mathrm{slice1}})$ (1 XOR + 1 AND), and XOR the $2R - 1$ masked results ($2R - 2$ XORs): $w(4 R - 2)$ gates.
- If $r \ge 3$: all $2R$ coefficients are distinct and non-constant; per bit position, mask all $2R$ blocks ($2R$ ANDs) and XOR them ($2R - 1$ XORs): $w(4 R - 1)$ gates.
- Select bit $c \in [w]$ from the resulting $w$-bit vector with the reference multiplexer tree $M(w, 1)$: $3(w - 1)$ gates.

Total reconstruction gates: $G_R = G_{\mathrm{coeff}}(m_1, D) + w(4 R - 1 - \mathbf{1}[r = 2]) + 3(w - 1)$.

---

## 5. The cost theorem

Collecting §4.1–§4.4, both servers are identical and every quantity in §0 is exact for the circuits described. `costs.py` evaluates these exact expressions in `point(m1, D)`. At the headline point `w32D9` ($m_1 = 32, D = 9, r = 4$):
- $n_0 = 32768 \cdot (28{,}048{,}800 + 3{,}365{,}856) = 1{,}029{,}395{,}447{,}808 \ge 10^{12}$ (padded to $n = 10^{12}$).
- $R = V(31, 4) + V(31, 2) = 36{,}457 + 497 = 36{,}954$, $G_A = 4 \cdot 32 - 6 = 122$, so $W = 32768 \cdot 36{,}954 + 122 = 1{,}210{,}908{,}794$.
- $S = 32768 \cdot 2^{33} = 281{,}474{,}976{,}710{,}656$.
- $C = 33 + 32768 \cdot 36{,}954 = 1{,}210{,}908{,}705$.
- $G_Q = 6{,}241$, $G_{\mathrm{coeff}} = 595{,}698$, $G_R = 595{,}698 + 32768 \cdot (4 \cdot 36{,}954 - 1) + 98{,}301 = 4{,}844{,}295{,}919$, so $L = 4{,}844{,}302{,}160$.
- $G_P = 32768 \cdot (38{,}266{,}967{,}907 + 30{,}033{,}166{,}961 + 4{,}279{,}934{,}123) = 2{,}378{,}303{,}700{,}697{,}088$, so $P = 2{,}659{,}778{,}677{,}407{,}744$.

---

## 6. Native points

`costs.py` declares 7 native points targeting $n = 10^{12}$ across storage budgets $S \le 16n, 64n, 140n, 281n$:

| ID | $(m_1, D)$ | $n_0$ | $k = \lceil 10^{12} / n_0 \rceil$ | Effective $S / n$ | Effective $W$ at $n = 10^{12}$ |
|---|---|---:|---:|---:|---:|
| `w32D9` (headline) | (32, 9) | $1.029 \times 10^{12}$ | 1 (pad) | 281.5 | **1,210,908,794** |
| `w30D9` | (30, 9) | $5.355 \times 10^{11}$ | 2 (copies) | 140.7 | **1,853,161,700** |
| `w28D9` | (28, 9) | $2.651 \times 10^{11}$ | 4 (copies) | 70.4 | **2,783,052,200** |
| `w27D9` | (27, 9) | $1.827 \times 10^{11}$ | 6 (copies) | 52.8 | **3,588,883,044** |
| `w29D11` | (29, 11) | $1.462 \times 10^{12}$ | 1 (pad) | 35.2 | **4,132,733,038** |
| `w26D11` | (26, 11) | $3.556 \times 10^{11}$ | 3 (copies) | 13.2 | **6,982,730,022** |
| `w25D11` | (25, 11) | $2.130 \times 10^{11}$ | 5 (copies) | 11.0 | **9,466,675,670** |

No automatic direct sums are nominated.

---

## 7. Relation to published work

- **Prior work.** Builds on the two-server binary finite-difference PIR framework of Henzinger and Ragavan (*Two-Server Private Information Retrieval in Sublinear Time and Quasilinear Space*, EUROCRYPT 2026; ePrint 2025/2008) and the starter submission's 4 KiB record layout and colex unranking framework.
- **What is new here.** Two synergistic algebraic and circuit improvements over the homogeneous binary finite-difference baseline:
  1. *Weighted-homogeneous binary polynomials with an even-weight coordinate:* assigning weight 2 to $y_{m_1}$ combines a degree-$D$ slice $f_0$ and a degree-$(D - 2)$ slice $f_1$ inside a single $2^{m_1 + 1}$-block truth table. Because flipping $y_{m_1}$ consumes weight 2 of the radius-$r$ budget, the $f_1$ slice requires only radius $r - 2$ instead of $r - 1$, cutting $V(33, 4) = 46{,}938$ down to $V(32, 4) + V(32, 2) = 41{,}978$ ($-10.6\%$) while also reducing preprocessing gates.
  2. *Single-coordinate Euler-parity ($p^*$) elimination:* because $D$ and $D - 2$ are both odd, both slices satisfy the identical Euler-parity identity $\bigoplus_{p \in \mathrm{supp}(y)} f(y \oplus e_p, b) = ((|y| - 1) \bmod 2) f(y, b)$. Deleting the least set coordinate $p^*$ of $q_j$ reduces reads further from $V(m_1, r) + V(m_1, r - 2)$ to $V(m_1 - 1, r) + V(m_1 - 1, r - 2)$ (e.g., $41{,}978 \to 36{,}954$ at $m_1 = 32, D = 9$, total $-21.27\%$ vs. starter) using only $4 m_1 - 6$ server gates and an exact closed-form, ODC-irredundant client reconstruction circuit.
