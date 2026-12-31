# Weighted Binary Finite-Difference PIR with $p^*$ Euler-Parity Elimination (4 KiB Records)

Exact concrete costs under `rules.md` (revision 6.4), block size $w = 32768$ (4 KiB), for database size $n = 10^{12}$ bits.

Notation: $w = 32768$. $C(a, b) = \binom{a}{b}$ ($0$ if $b < 0$ or $b > a$). $V(m, r) = \sum_{s=0}^{r} C(m, s)$ ($0$ if $r < 0$). $[m] = \{0, \dots, m - 1\}$. For $U \subseteq [m]$, $1_U \in \{0, 1\}^m$ is its indicator vector and $\mathrm{int}(y) = \sum_{p} y_p 2^p$. All bit arithmetic is over $\mathbb{F}_2$; $\oplus$ denotes XOR and $e_p$ denotes the $p$-th standard basis vector.

---

## 0. Main theorem

**Theorem.** Let $m_1$ and $D$ be integers with $D$ odd and $7 \le D \le m_1 / 2$. Put $r = (D - 1) / 2 \ge 3$, $n' = m_1 - 1$, $p_{\mathrm{stop}} = m_1 - r + 1$, $p_\alpha = m_1 - r$, $t_{qt} = m_1 - r - 1$, $M = C(m_1, D) + C(m_1, D - 2)$, and $R = V(n', r) + V(n', r - 2)$. There is a two-server PIR protocol $(\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$ for databases of $n_0 = w \cdot M$ bits with **perfect correctness** ($\varepsilon_c = 0$) and **perfect one-server privacy** ($\varepsilon_p = 0$) whose exact per-server quantities (identical for $j \in \{1, 2\}$) and exact client gate counts are:

| Quantity | Exact expression (both servers $j \in \{1, 2\}$) |
|---|---|
| $n_0$ | $w \cdot \big(C(m_1, D) + C(m_1, D - 2)\big)$ |
| $S_j$ | $w \cdot 2^{m_1 + 1}$ |
| $R_j$ | $V(n', r) + V(n', r - 2)$ |
| $B_j$ | $V(n', r) + V(n', r - 2)$ |
| $U_j$ | $w \cdot \big(V(n', r) + V(n', r - 2)\big)$ |
| $G_{A, j}$ | $4 m_1 - 3 r + 1$ |
| $G_{P, j}$ | $w \cdot \big(Z(m_1, D) + Z(m_1, D - 2) + 2^{m_1} - V(m_1, D - 1)\big)$ |
| $C_{q, j}$, $C_{a, j}$ | $m_1 + 1$, $\; w \cdot R$ |
| $G_Q$ | $Q_{\mathrm{unrank}}(m_1, D) + (m_1 + 1)$ (deterministic `build_unrank_weighted` + coin XORs, §4.3) |
| $G_R$ | $G_{\mathrm{coeff}}(m_1, D) + w \cdot (4 R - 1) + 3(w - 1)$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

where
$$Z(m, d) = \sum_{p=0}^{m-1} \sum_{t=1}^{\min(d, m - p)} C(m - p - 1, t - 1)\,\big(2^p - V(p, d - t)\big),$$
and the exact reconstruction coefficient subcircuit count $G_{\mathrm{coeff}}(m_1, D)$ is
$$G_{\mathrm{coeff}}(m_1, D) = (4 m_1 - 4) + 2 \big(L_{\mathrm{lin}} + G_{\mathrm{DP}} + G_{\mathrm{sl0}} + G_{\mathrm{sl1}}\big) - \big(2^{r - 2} - 1 - (r - 2)\big) - \Delta_{\mathrm{par}}(r),$$
with
- $L_{\mathrm{lin}} = (p_{\mathrm{stop}} - 1) + (3 p_\alpha - 2) + 2 p_{\mathrm{stop}} + t_{qt} + 1 + (n' + p_{\mathrm{stop}}) = 9 m_1 - 8 r$,
- $G_{\mathrm{DP}} = 4 \sum_{s=2}^{r} C(n', s) + \sum_{s=2}^{r} C\big(n' - \max(0, r - 3 - s),\, s\big)$ (which equals $5 \sum_{s=2}^{r} C(n', s)$ for $r \in \{3, 4, 5\}$),
- $G_{\mathrm{sl0}} = 2 \sum_{s=1}^{r - 2} C(n', s) + 4\, C(n', r - 1) + 3\, C(n', r)$,
- $G_{\mathrm{sl1}} = 2 + 3 n'$ if $r = 3$, and $G_{\mathrm{sl1}} = 1 + \sum_{s=1}^{r - 4} C(n', s) + 5\, C(n', r - 3) + 4\, C(n', r - 2)$ if $r \ge 4$,
- $\Delta_{\mathrm{par}}(r) = \sum_{s=2}^{r} C\big(r - \max(0, r - 3 - s),\, s\big) + r + \mathbf{1}[r \ge 4]\, C(r, r - 3)$ (exact server-2 top-$r$ parity sharing for $E \subseteq \{t_{qt}, \dots, n' - 1\}$: $\Delta_{\mathrm{par}}(3) = 7$, $\Delta_{\mathrm{par}}(4) = 19$, $\Delta_{\mathrm{par}}(5) = 41$).

---

## 1. The protocol and data-structure layout

### 1.1 Weighted monomial family and index mapping
Assign weight $1$ to coordinates $0, \dots, m_1 - 1$ and weight $2$ to coordinate $m_1$. For $S \subseteq [m_1 + 1]$, define its weighted degree $\mathrm{wt}(S) := |S \cap [m_1]| + 2 \cdot \mathbf{1}[m_1 \in S]$. Let $\mathcal{M} = \{S \subseteq [m_1 + 1] : \mathrm{wt}(S) = D\}$. Then $\mathcal{M}$ partitions into:
- **Type 0** ($m_1 \notin S$, $|S| = D$): $C(m_1, D)$ subsets, ordered in colex order and assigned ranks $0, \dots, C(m_1, D) - 1$;
- **Type 1** ($m_1 \in S$, $|S \cap [m_1]| = D - 2$): $C(m_1, D - 2)$ subsets, ordered in colex order of $S \cap [m_1]$ and assigned ranks $C(m_1, D), \dots, M - 1$.

The binary index $i \in [w \cdot M]$ splits by wiring ($w = 2^{15}$) into copy index $c = i \bmod w \in [w]$ (low 15 wires) and rank $s = \lfloor i / w \rfloor \in [M]$ (remaining $\lceil \log_2 M \rceil$ wires), naming $S \in \mathcal{M}$ with indicator $v = 1_S \in \{0, 1\}^{m_1 + 1}$.

### 1.2 Weighted polynomials and layout of $DS_j$
Split the database $x \in \{0, 1\}^{w M}$ into $w$ copies: copy $c \in [w]$ has one coefficient $a^c_T = x_{w \cdot \mathrm{rank}(T) + c}$ per $T \in \mathcal{M}$, defining the weighted-homogeneous multilinear polynomial on $\{0, 1\}^{m_1} \times \{0, 1\}$:
$$f_c(y, y_{m_1}) = f_{c, 0}(y) \oplus y_{m_1} \cdot f_{c, 1}(y),$$
where
$$f_{c, 0}(y) = \bigoplus_{\substack{T \subseteq [m_1] \\ |T| = D}} a^c_T \prod_{p \in T} y_p, \qquad f_{c, 1}(y) = \bigoplus_{\substack{T' \subseteq [m_1] \\ |T'| = D - 2}} a^c_{T' \cup \{m_1\}} \prod_{p \in T'} y_p.$$

Both servers store identical data structures $DS_1 = DS_2 \in \{0, 1\}^{w \cdot 2^{m_1 + 1}}$. For every $(y, y_{m_1}) \in \{0, 1\}^{m_1 + 1}$, block number $\mathrm{int}(y, y_{m_1}) = \mathrm{int}(y) + y_{m_1} \cdot 2^{m_1} \in [2^{m_1 + 1}]$ stores the $w$ bits $(f_0(y, y_{m_1}), \dots, f_{w - 1}(y, y_{m_1}))$ in bit positions $0, \dots, w - 1$. Notice that for every database $x$, $f_c(y, 0) = 0$ identically whenever $|y| < D$, and $f_c(y, 1) = 0$ identically whenever $|y| < D - 2$.

### 1.3 Protocol overview
1. **Preprocess.** Both servers compute $DS_j$ via two subset zeta transforms plus slice XORs (§4.1).
2. **Query.** On $(s, c)$ and uniform coins $z \in \{0, 1\}^{m_1 + 1}$, compute $v = 1_S$ (§4.3), send $q_1 = z$ (wiring) to server 1 and $q_2 = z \oplus v$ to server 2, and keep client state $(v, q_{1, 0..m_1 - 1}, q_{2, 0..m_1 - 1}, c)$.
3. **Answer.** On $q_j = (q, q_{m_1}) \in \{0, 1\}^{m_1} \times \{0, 1\}$, server $j$ computes the DS-exact shifted ball addresses (§4.2) for all $R = V(n', r) + V(n', r - 2)$ pairs $(b_{\mathrm{last}}, E)$ with $(b_{\mathrm{last}} = 0, |E| \le r)$ or $(b_{\mathrm{last}} = 1, |E| \le r - 2)$ ($E \subseteq [n']$), reads those $R$ blocks, and returns them as $a_j \in \{0, 1\}^{w R}$.
4. **Reconstruct.** The client computes the $2R$ exact $\mathbb{F}_2$ reconstruction coefficients $c_j(b_{\mathrm{last}}, E)$ (§4.4), masks and XORs all $2R$ returned blocks bitwise across $w$ bits, and selects bit $c$ using $M(w, 1)$.

---

## 2. Correctness ($\varepsilon_c = 0$)

Fix any database $x$, any index $(c, S)$ ($S \in \mathcal{M}$, $S_{\mathrm{main}} := S \cap [m_1]$), and any coin string $z \in \{0, 1\}^{m_1 + 1}$. Write $q_1 = z$ and $q_2 = z \oplus 1_S$.

**Lemma 1 (Weighted finite difference).** $\bigoplus_{U \subseteq S} f_c(z \oplus 1_U) = a^c_S$.

*Proof.* By linearity over $\mathbb{F}_2$, consider one monomial $g_T(y, y_{m_1}) = \prod_{p \in T} y_p$ with $T \in \mathcal{M}$ ($\mathrm{wt}(T) = D$). If some $p \in S \setminus T$, pairing $U$ with $U \triangle \{p\}$ cancels $\bigoplus_{U \subseteq S} g_T(z \oplus 1_U) = 0$. Otherwise $S \subseteq T$; since every coordinate has strictly positive weight and $\mathrm{wt}(S) = \mathrm{wt}(T) = D$, we must have $T = S$, giving $\prod_{p \in S} ((z_p \oplus 0) \oplus (z_p \oplus 1)) = 1$. $\square$

**Lemma 2 (Weighted ball partition).** For $j \in \{1, 2\}$, define server $j$'s full weighted ball sum
$$\Sigma_j := \bigoplus_{\substack{E \subseteq S \\ \mathrm{wt}(E) \le r}} f_c(q_j \oplus 1_E).$$
Then $\Sigma_1 \oplus \Sigma_2 = a^c_S$.

*Proof.* Since $\mathrm{wt}(U) + \mathrm{wt}(S \setminus U) = \mathrm{wt}(S) = D = 2r + 1$ is odd, every $U \subseteq S$ satisfies either $\mathrm{wt}(U) \le r$ or $\mathrm{wt}(S \setminus U) \le r$ exclusively. Server 1's sum covers all $U = E$ with $\mathrm{wt}(U) \le r$, and since $q_2 \oplus 1_E = z \oplus 1_{S \setminus E}$, server 2's sum covers all $U = S \setminus E$ with $\mathrm{wt}(U) \ge r + 1$. By Lemma 1, $\Sigma_1 \oplus \Sigma_2 = a^c_S$. $\square$

Explicitly, $\mathrm{wt}(E) \le r$ splits into:
- *Slice 0* ($m_1 \notin E$, $E \subseteq S_{\mathrm{main}}$, $|E| \le r$): evaluations $f_c(q \oplus 1_E, q_{m_1})$;
- *Slice 1* ($m_1 \in E$, requires $v_{m_1} = 1$, $E' = E \setminus \{m_1\} \subseteq S_{\mathrm{main}}$, $|E'| \le r - 2$): evaluations $f_c(q \oplus 1_{E'}, q_{m_1} \oplus 1)$.

**Lemma 3 (Euler-parity homogeneity on both slices).** Because $f_{c, 0}$ has odd degree $D$ and $f_{c, 1}$ has odd degree $D - 2$ on $\{0, 1\}^{m_1}$, for every $y \in \{0, 1\}^{m_1}$ and every $b \in \{0, 1\}$,
$$\bigoplus_{p \in \mathrm{supp}(y)} f_c(y \oplus e_p, b) = \big((|y| - 1) \bmod 2\big) \cdot f_c(y, b).$$

*Proof.* By linearity, test any monomial $g_T(y) = \prod_{u \in T} y_u$ of odd degree $d \in \{D, D - 2\}$. If $T \not\subseteq \mathrm{supp}(y)$, both sides are $0$. If $T \subseteq \mathrm{supp}(y)$, then $g_T(y \oplus e_p) = 1$ iff $p \in \mathrm{supp}(y) \setminus T$, contributing $(|y| - d) \bmod 2 = (|y| - 1) \bmod 2$ since $d$ is odd, matching the right-hand side. $\square$

**Lemma 4 (Exact single-coordinate $p^*$ elimination and DS-aware boundary cutoffs).** Fix a server query $q_j = (q, q_{m_1})$ and a slice $(b_{\mathrm{last}}, R_b) \in \{(0, r), (1, r - 2)\}$ (so the effective slice bit is $b_{\mathrm{eff}} = q_{m_1} \oplus b_{\mathrm{last}}$ and the slice sum is $\Sigma_{j, b} = \bigoplus_{E \subseteq S_{\mathrm{main}},\, |E| \le R_b} f_c(q \oplus 1_E, b_{\mathrm{eff}})$). Let $p^* := \min\{p \in [m_1] : q_p = 1\}$ if $q \ne 0^{m_1}$, and $p^* := m_1 - 1$ if $q = 0^{m_1}$. Define the order-preserving map $\phi_{p^*} : [n'] \to [m_1] \setminus \{p^*\}$ by $\phi_{p^*}(t) = t$ if $t < p^*$ and $t + 1$ if $t \ge p^*$, and set $\alpha := v_{p^*} = \mathbf{1}[p^* \in S_{\mathrm{main}}]$, $q_{\mathrm{par}} := |q| \bmod 2$, and $\beta := \bigoplus_{p=0}^{m_1 - 1} (q_p \vee v_p)$.

1. *Exact $p^*$ elimination:* For every $q \ne 0^{m_1}$, every $E \subseteq [m_1]$ with $p^* \in E$ and $|E| \le R_b$ can be written as $E = E' \cup \{p^*\}$ with $p^* \notin E', |E'| \le R_b - 1$. Setting $y = q \oplus 1_{E'}$ (which has $y_{p^*} = q_{p^*} = 1$) in Lemma 3 expresses $f_c(q \oplus 1_E, b_{\mathrm{eff}}) = f_c(y \oplus e_{p^*}, b_{\mathrm{eff}})$ as
   $$f_c(y \oplus e_{p^*}, b_{\mathrm{eff}}) = \big((|y| - 1) \bmod 2\big) f_c(y, b_{\mathrm{eff}}) \oplus \bigoplus_{p \in \mathrm{supp}(y) \setminus \{p^*\}} f_c(y \oplus e_p, b_{\mathrm{eff}}),$$
   where every evaluation on the right lies at a subset $F \subseteq [m_1] \setminus \{p^*\}$ with $|F| \le R_b$. Collecting the coefficient $c(F)$ of each $f_c(q \oplus 1_F, b_{\mathrm{eff}})$ ($F = \phi_{p^*}(E)$, $E \subseteq [n']$, $|E| = k \le R_b$) yields:
   - If $|F \setminus S_{\mathrm{main}}| \ge 2$: $c(F) = 0$.
   - If $F \setminus S_{\mathrm{main}} = \{p_0\}$: $c(F) = \alpha \wedge q_{p_0}$ (for $R_b \ge 1$).
   - If $F \subseteq S_{\mathrm{main}}$:
     - If $\alpha = 0$: $c(F) = 1$.
     - If $\alpha = 1$:
       - $k = R_b$: $c(F) = 1 \oplus \bigoplus_{p \in F} q_p$;
       - $k = R_b - 1$: $c(F) = q_{\mathrm{par}} \oplus (k \bmod 2) \oplus \bigoplus_{p \in F} q_p$;
       - $k \le R_b - 2$: $c(F) = \beta$.
   (When $q = 0^{m_1}$, every $F$ with $|F| \le r$ has $|q \oplus 1_F| \le r < 2r - 1 = D - 2 < D$, so every evaluation vanishes identically and any coefficient assignment gives $0 = \Sigma_{j, b}$.)

2. *Cross-server identities:* With $q_1 = z_{0..m_1 - 1}$ and $q_2 = q_1 \oplus v_{0..m_1 - 1}$:
   - $q_{2, \mathrm{par}} = \neg q_{1, \mathrm{par}}$ because $|S_{\mathrm{main}}| \in \{D, D - 2\}$ is always odd;
   - $\beta_1 = \beta_2 = \beta$ because $(q_{1, p} \oplus v_p) \vee v_p = q_{1, p} \vee v_p$;
   - replacing $q_{1, 0} \vee v_0$ by $v_0$ in $\beta$ preserves all outputs because they differ only when $q_{1, 0} = 1, v_0 = 0$, which forces $q_{2, 0} = 1$, $p_1^* = p_2^* = 0$, and $\alpha_1 = \alpha_2 = 0$, so neither server observes $\beta$.

3. *Sharp DS-aware boundary cutoffs ($r \ge 3$):* Every preprocessed block $DS_j[y, b_{\mathrm{eff}}]$ is identically $0$ unless $|y| \ge D - 2 = 2r - 1$ (and $|y| \ge D = 2r + 1$ when $b_{\mathrm{eff}} = 0$). Using $p_{\mathrm{stop}} = m_1 - r + 1$, $p_\alpha = m_1 - r$, and $t_{qt} = m_1 - r - 1$:
   - **(A) Hardwiring $\mathrm{seen}[p] = 1$ for $p > p_{\mathrm{stop}}$ and simplifying $p = p_{\mathrm{stop}}$ in $\mathsf{Answer}_j$:** Whenever $\mathrm{seen}[p] = 0$ for $p \ge p_{\mathrm{stop}} + 1 = m_1 - r + 2$, we have $|q| \le m_1 - p \le r - 2$, so every ball address has weight $\le (r - 2) + r = 2r - 2 < D - 2$ and reads a constant-zero block regardless of $\mathrm{seen}[p]$. At $p = p_{\mathrm{stop}}$, the gate $q_p \vee \neg\mathrm{seen}[p]$ differs from $q_p$ only when $\mathrm{seen}[p] = 0$ and $q_p = 0$, which gives $|q| \le r - 2$ (all zero blocks); and the gate $\neg(q_p \wedge \mathrm{seen}[p])$ (used only when both $p - 1, p \in E$) differs from $\neg q_p$ only when $\mathrm{seen}[p] = 0$ and $q_p = 1$, in which case $p^* = p$ so $p \in E$ shifts to $p + 1$: either $q_{p + 1} = 1$ (flipping $p + 1$ decreases weight by $1$, leaving weight $\le (r - 1) + (r - 1) - 1 = 2r - 3 < D - 2$) or $q_{p + 1} = 0$ (so $|q| \le r - 2$, leaving weight $\le 2r - 2 < D - 2$). Thus the simplified $\mathsf{Answer}_j$ of §4.2 outputs the exact same answer $a_j$ as full $\phi_{p^*}$ on every database $x$ and every query $q_j$.
   - **(B) Stopping $\alpha_j$ at $p < p_\alpha = m_1 - r$ and stopping $\tilde{q}_t$ at $t < t_{qt} = m_1 - r - 1$ in $\mathsf{Reconstruct}$:** Suppose $\mathrm{seen}[p_\alpha] = 0$ (i.e., $q_0 = \dots = q_{m_1 - r - 1} = 0$), so $|q| \le r$. For any ball block $(b_{\mathrm{last}}, E)$ to be non-zero on some database, we must have $|q \oplus 1_{\phi(E)}| \ge D - 2 = 2r - 1$. Since $|E| \le r$ (slice 0) and $|E| \le r - 2$ (slice 1 gives weight $\le 2r - 2 < D - 2$), only slice-0 blocks with $|E| \in \{r - 1, r\}$ can be non-zero, and ONLY when every coordinate in $\phi(E)$ has $q_p = 0$ (flipping any $q_p = 1$ reduces weight to $\le r + (r - 1) - 1 = 2r - 2 < D - 2$). For every such block, $\bigoplus_{p \in \phi(E)} q_p = 0$ and $\psi_E = 0$:
     - if $|E| = r$, $c(F) = 1 \oplus 0 = 1$ (both for $\alpha = 0$ and $\alpha = 1$);
     - if $|E| = r - 1$, then $|q|$ must equal $r$ (else weight $\le (r - 1) + (r - 1) = 2r - 2 < D - 2$), so $q_{\mathrm{par}} = r \bmod 2$ and $c(F) = r \oplus (r - 1) \oplus 0 \equiv 1 \pmod 2$ (again identical for $\alpha = 0$ and $\alpha = 1$!).
     Hence setting $\alpha_j = 0$ whenever $\mathrm{seen}[p_\alpha] = 0$ preserves $\mathsf{Reconstruct}$'s output identically on every $(x, i, z)$. Moreover, because $\alpha_j = 0$ whenever $\mathrm{seen}[p_\alpha] = 0$ (and $\tilde{q}_t$ affects outputs ONLY through $\sigma_E$ and $\psi_E$, which are gated off whenever $\alpha_j = 0$), replacing $\tilde{q}_t = \mathrm{seen}[t + 1] \wedge q_{t + 1}$ by $q_{t + 1}$ for all $t \ge p_\alpha - 1 = t_{qt}$ (where $\mathrm{seen}[t + 1] = 1$ whenever $\mathrm{seen}[p_\alpha] = 1$) also preserves $\mathsf{Reconstruct}$'s output identically on every $(x, i, z)$.

*Proof of Part 1.* Expanding Lemma 3 for $F \subseteq [m_1] \setminus \{p^*\}$, $|F| = k \le R_b$, four terms contribute: (i) direct term $E = F$: $\mathbf{1}[F \subseteq S_{\mathrm{main}}]$; (ii) self term $E' = F$ ($\alpha = 1, k \le R_b - 1$): $\mathbf{1}[F \subseteq S_{\mathrm{main}}](q_{\mathrm{par}} \oplus k \oplus 1)$; (iii) downward neighbor $E' = F \setminus \{p\}$ ($\alpha = 1, R_b \ge 1$): contributes $\bigoplus_{p \in F} q_p$ if $F \subseteq S_{\mathrm{main}}$, $q_{p_0}$ if $F \setminus S_{\mathrm{main}} = \{p_0\}$, and $0$ otherwise; (iv) upward neighbor $E' = F \cup \{p\}$ ($\alpha = 1, k \le R_b - 2$): contributes $\mathbf{1}[F \subseteq S_{\mathrm{main}}] \bigoplus_{p \in S_{\mathrm{main}} \setminus (F \cup \{p^*\})} (1 \oplus q_p)$. Summing (i)–(iv) mod 2 yields the formulas in Part 1 (using $\bigoplus_{p \in F} q_p = k \oplus \bigoplus_{p \in F} (1 \oplus q_p)$ and $1 \oplus q_{p^*} = 0$ for $k \le R_b - 2$). Combining with Lemmas 1–2 proves **perfect correctness** ($\varepsilon_c = 0$). $\square$

---

## 3. Privacy ($\varepsilon_p = 0$)

Server $j$'s view consists of its deterministic preprocessed data structure $DS_j$ and its query $q_j \in \{0, 1\}^{m_1 + 1}$ (servers use no coins and run deterministic circuits). Since $z$ is uniform on $\{0, 1\}^{m_1 + 1}$, both $q_1 = z$ and $q_2 = z \oplus 1_S$ are identically uniform on $\{0, 1\}^{m_1 + 1}$ for every fixed $S \in \mathcal{M}$. Hence **privacy is perfect** ($\varepsilon_p = 0$).

---

## 4. Explicit circuits, exact gate counts, and no-padding verification

### 4.1 Preprocessing: $G_{P, j} = w \cdot \big(Z(m_1, D) + Z(m_1, D - 2) + 2^{m_1} - V(m_1, D - 1)\big)$
Per copy $c \in [w]$, run the $m_1$-step subset zeta transform separately on $f_{c, 0}$ (degree $D$, $Z(m_1, D)$ XOR gates) and $f_{c, 1}$ (degree $D - 2$, $Z(m_1, D - 2)$ XOR gates). Slice $y_{m_1} = 0$ outputs $f_{c, 0}(y)$ by wiring; slice $y_{m_1} = 1$ outputs $0$ for $|y| < D - 2$, wire $f_{c, 1}(y)$ for $D - 2 \le |y| \le D - 1$, and $f_{c, 0}(y) \oplus f_{c, 1}(y)$ for $|y| \ge D$ ($2^{m_1} - V(m_1, D - 1)$ XOR gates on disjoint variable supports). Every block $(y, y_{m_1})$ is read and output on execution $q_j = (y, y_{m_1})$ at $E = \emptyset$ of slice 0 (Kind-1 compliant). `costs.small_case_test()` builds `build_preprocess_1copy(14, 7)` and confirms the exact count.

### 4.2 Answer: $G_{A, j} = 4 m_1 - 3 r + 1$, $R_j = B_j = V(n', r) + V(n', r - 2)$, $U_j = w \cdot R_j$
By Lemma 4(3A), with $p_{\mathrm{stop}} = m_1 - r + 1 \le m_1 - 2$ (since $r \ge 3$):
1. Compute prefix ORs $\mathrm{seen}[1] = q_0$ (wire), $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ for $p = 2, \dots, p_{\mathrm{stop}}$: **$p_{\mathrm{stop}} - 1 = m_1 - r$ OR gates**.
2. For each coordinate $p \in [m_1 + 1]$ and public pattern $(a, b) = (\mathbf{1}[p \in E], \mathbf{1}[p - 1 \in E])$ of read node $(b_{\mathrm{last}}, E)$:
   - $p = 0$: $q_0$ if $0 \notin E$, constant `ONE` if $0 \in E$ (**$0$ gates**).
   - $1 \le p < p_{\mathrm{stop}}$: $(0, 0) \mapsto q_p$, $(1, 0) \mapsto q_p \vee \neg\mathrm{seen}[p]$ (`0b1101`), $(0, 1) \mapsto q_p \oplus \mathrm{seen}[p]$, $(1, 1) \mapsto \neg(q_p \wedge \mathrm{seen}[p])$ (`0b0111`). Since $r \ge 3$, all three non-trivial patterns occur, giving **$3(p_{\mathrm{stop}} - 1) = 3(m_1 - r)$ gates**.
   - $p = p_{\mathrm{stop}}$: $(0, 0)$ and $(1, 0) \mapsto q_p$ ($0$ gates), $(0, 1) \mapsto q_p \oplus \mathrm{seen}[p]$ (1 XOR), $(1, 1) \mapsto \neg q_p$ (1 NOT feeding read addresses directly, exempt from NOT-absorption): **$2$ gates**.
   - $p_{\mathrm{stop}} < p \le m_1 - 1$: $q_p$ if $p - 1 \notin E$, $\neg q_p$ if $p - 1 \in E$ (NOT feeding read addresses directly): **$m_1 - 1 - p_{\mathrm{stop}} = r - 2$ gates**.
   - $p = m_1$: $q_{m_1}$ for $b_{\mathrm{last}} = 0$, $\neg q_{m_1}$ for $b_{\mathrm{last}} = 1$ (NOT feeding read addresses directly): **$1$ gate**.

Summing gives the exact closed form:
$$G_{A, j} = (m_1 - r) + 3(m_1 - r) + 2 + (r - 2) + 1 = 4 m_1 - 3 r + 1.$$
On every execution with $\mathrm{seen}[p_{\mathrm{stop}}] = 1$, all $R$ read addresses are pairwise distinct, so no static duplicate reads exist (Kind-4 compliant), worst-case distinct blocks read is $B_j = R$, and all $w R$ read bits are forwarded to $a_j$ ($U_j = w R$).

**Whole-range DS-aware non-removability of $\mathsf{Answer}_j$ (all $r \ge 3, m_1 \ge 2D$).** Every gate is essential on non-zero blocks ($|y| \ge D - 2 = 2r - 1$ on slice 1):
- For every $2 \le p \le p_{\mathrm{stop}}$, $\mathrm{seen}[p] = \bigvee_{u < p} q_u$ is distinguished from $\mathrm{seen}[p - 1]$ and $q_{p - 1}$ on slice-1 query $q = e_{p - 1} \oplus \sum_{u = p + 1}^{m_1 - 1} e_u$ (weight $1 + (m_1 - 1 - p) \ge r - 1$; at $E = \{p - 1\} \cup F'$ with $|F'| = r - 1$ zero bits of $q$, $|q \oplus 1_{\phi(E)}| \ge 2r - 1 = D - 2$ is non-zero, and $\mathrm{seen}[p] = 1$ flips bit $p$ whereas $\mathrm{seen}[p - 1] = 0$ does not); similarly $q = e_0 \oplus \sum_{u = p + 1}^{m_1 - 1} e_u$ distinguishes $\mathrm{seen}[p]$ from $q_{p - 1}$.
- For $1 \le p < p_{\mathrm{stop}} = m_1 - r + 1$, all four pairs $(q_p, \mathrm{seen}[p]) \in \{0, 1\}^2$ occur on queries whose slice-1 ball address $q \oplus 1_{\phi(E)}$ achieves weight $\ge D - 2 = 2r - 1$ (non-zero in $DS_j$):
  - $(0, 0)$: $q = \sum_{u = p + 1}^{m_1 - 1} e_u$ (weight $m_1 - 1 - p \ge r - 1$ since $p \le m_1 - r$; flipping $E$ of size $r$ containing $p$ and $r - 1$ other zero bits in $\{0..p-1\}$ yields ball weight $(m_1 - 1 - p) + r \ge 2r - 1 = D - 2$);
  - $(1, 0)$: $q = e_p \oplus \sum_{u = p + 1}^{m_1 - 1} e_u$ (weight $\ge r$; flipping $E$ of size $r$ of zero bits in $\{0..p-1\}$ yields ball weight $\ge 2r > D - 2$);
  - $(0, 1)$ and $(1, 1)$: $q = 1^{m_1} \oplus e_p$ and $q = 1^{m_1}$ (weight $\ge m_1 - 1 \ge D + r$, so every ball address has weight $\ge D$).
  Hence the three gates $(1, 0), (0, 1), (1, 1)$ realize distinct non-degenerate functions of $(q_p, \mathrm{seen}[p])$ on non-zero ball blocks (including at $p = p_{\mathrm{stop}} - 1$, e.g., $p = 28$ at $m_1 = 32, D = 9$, where $|q| = 3$ or $4$ still reaches ball weight $3 + 4 = 7 = D - 2$ or $4 + 4 = 8 > D - 2$).
- At $p = p_{\mathrm{stop}}$, $(0, 1) = q_p \oplus \mathrm{seen}[p]$ is distinguished from $\neg q_p$ on $q = \sum_{u = p_{\mathrm{stop}}}^{m_1 - 1} e_u$ (weight $r - 1$, where $\mathrm{seen}[p_{\mathrm{stop}}] = 0, q_{p_{\mathrm{stop}}} = 1$, and flipping $E$ of size $r$ containing $p_{\mathrm{stop}} - 1$ reaches ball weight $2r - 1 = D - 2$); and every direct-address NOT gate $\neg q_p$ ($p \ge p_{\mathrm{stop}}$) and $\neg q_{m_1}$ feeds read addresses directly and flips an active address bit on $q = 1^{m_1 + 1}$.
In addition, `costs.py`'s `small_case_test()` executes an in-sandbox strict exhaustive DS-aware single-gate replacement scan (checking all `{0, 1, a, ~a, b, ~b}` including semantic constant/equivalent-wire equality) over all $2^{15} = 32{,}768$ queries of `build_answer(14, 7)`, confirming `answer_14_7_ds_aware_removable = 0`.

### 4.3 Query: $G_Q = Q_{\mathrm{unrank}}(m_1, D) + (m_1 + 1)$ (Elementary `E + M` Weighted Colex Unranker)
$\mathsf{Query}$ decomposes into a deterministic procedure-defined weighted colex unranker `build_unrank_weighted(m1, D)` (exact gate count $Q_{\mathrm{unrank}}(m_1, D)$, taking **only** the rank $s_{\mathrm{in}} \in [0, M)$ with zero coin inputs) followed by a closed-form coin-masking layer of $m_1 + 1$ XOR gates. `build_unrank_weighted(m1, D)` uses **only** verbatim copies of the exempt reference circuits $E$ (`add_constant`) and $M$ (`build_mux_tree`, specifically $M(2, \cdot)$) from `checkers/reference_circuits.py`, together with elementary 1-hot state transitions — with **zero** Rule-4b shifts, **zero** Rule-3 carry skips, and **zero** interval-hull enclosures.

**Deterministic circuit `build_unrank_weighted(m1, D)` (no coin inputs).** Input is rank $s_{\mathrm{in}} \in [0, M)$ ($b = \lceil \log_2 M \rceil$ wires); output is $v = 1_S \in \{0, 1\}^{m_1 + 1}$.
1. *Top step ($p = m_1$):* Invoke $E(2^b, C(m_1, D))$ on $s_{\mathrm{in}}$ to obtain $(\mathrm{diff}_{\mathrm{top}}, v_{m_1})$ where $v_{m_1} = [s_{\mathrm{in}} \ge C(m_1, D)]$ and $\mathrm{diff}_{\mathrm{top}} = (s_{\mathrm{in}} - C(m_1, D)) \bmod 2^b$. Set $b_{\mathrm{next}} = \lceil \log_2 C(m_1, D) \rceil$ (note $C(m_1, D) \ge C(m_1, D - 2)$ since $D \le m_1 / 2$) and invoke $M(2, b_{\mathrm{next}})$ (`build_mux_tree`) with selector $v_{m_1}$ on $(s_{\mathrm{in}}[:b_{\mathrm{next}}], \mathrm{diff}_{\mathrm{top}}[:b_{\mathrm{next}}])$ to form $s$ of width $b_{\mathrm{next}}$. Initialize 1-hot state flags $\tau_D = \neg v_{m_1}$ (signed literal `(v_m1, 1)`) and $\tau_{D - 2} = v_{m_1}$.
2. *Main loop ($p = m_1 - 1$ down to $0$):* Maintain exact 1-hot flags $\tau_t$ for reachable $t \in \{1, \dots, \min(D, p + 1)\}$ and residual bus $s$ of width $b_p = \lceil \log_2 \max_{t \in \mathrm{dom}(\tau)} C(p + 1, t) \rceil$. For each active $t \in \mathrm{dom}(\tau)$:
   - If $t = p + 1$ (forced take, $C(p, p + 1) = 0$): set $\mathrm{take}_t = \tau_t$ ($0$ gates; no `stay` branch).
   - If $t \le p$: let $w_t = \lceil \log_2 C(p + 1, t) \rceil \le b_p$ and invoke $E(2^{w_t}, C(p, t))$ on $s[:w_t]$ to obtain $(\mathrm{diff}_t, \mathrm{ge}_t)$ with $\mathrm{ge}_t = [s[:w_t] \ge C(p, t)]$.
     - Set $\mathrm{take}_t = \mathrm{ge}_t$ if either (a) $p = m_1 - 1, t = D$, and $C(m_1, D - 2) \le C(m_1 - 1, D)$, or (b) $p = m_1 - 2, t = D$, and $B_{\mathrm{pm2}}(m_1, D) < C(m_1 - 2, D)$, where $B_{\mathrm{pm2}}(m_1, D) = \max(b_1, b_2, b_3)$ is the exact upper bound on the low $w_D = \lceil \log_2 C(m_1 - 1, D) \rceil$ bits of $s$ across all three $\tau_D = 0$ transitions leaving step $p = m_1 - 1$:
       - $b_1 = C(m_1 - 1, D - 2) - 1$ (Type-1 stay, $s < C(m_1 - 1, D - 2)$);
       - $b_2 = \max_{s_{\mathrm{old}} \in [C(m_1 - 1, D - 2),\, C(m_1, D - 2))} \bigl((s_{\mathrm{old}} \mathbin{\&} \mathrm{mask}_{1}) + (s_{\mathrm{old}} - C(m_1 - 1, D - 2))\bigr)$ (Type-1 take, overwriting low $r_1 = \min(w_D, \lceil \log_2 C(m_1 - 1, D - 3) \rceil)$ bits with $\mathrm{mask}_1 = (2^{w_D} - 1) \oplus (2^{r_1} - 1)$);
       - $b_3 = \max_{s_{\mathrm{old}} \in [C(m_1 - 1, D),\, C(m_1, D))} \bigl((s_{\mathrm{old}} \mathbin{\&} \mathrm{mask}_{0}) + (s_{\mathrm{old}} - C(m_1 - 1, D))\bigr)$ (Type-0 take, overwriting low $r_0 = \min(w_D, \lceil \log_2 C(m_1 - 1, D - 1) \rceil)$ bits with $\mathrm{mask}_0 = (2^{w_D} - 1) \oplus (2^{r_0} - 1)$).
       Because $C(m_1, D - 2) < C(m_1, D) \le 2 C(m_1 - 1, D) \le 2^{w_D + 1}$ (as $D \le m_1 / 2$), in both $b_2$ and $b_3$ the block index $q = \lfloor s_{\mathrm{old}} / 2^r \rfloor$ wraps modulo $2^{w_D - r}$ at most once, so each maximum is achieved at the end of either the final block $q_{\mathrm{hi}} = \lfloor \mathrm{hi} / 2^r \rfloor$ or the pre-wrap block $2^{w_D - r} - 1$ (if in range) and is evaluated in $O(1)$ time (`_max_partial_update`). Otherwise set $\mathrm{take}_t = \tau_t \wedge \mathrm{ge}_t$.
     - Set $\mathrm{stay}_t = \tau_t \wedge \neg\mathrm{ge}_t$ for $p > 0$ (absorbing literal polarity of $\tau_t$ into a single 2-input gate).
   - Output $v_p = \bigvee_{t \in \mathrm{dom}(\tau)} \mathrm{take}_t$. If $p = 0$, exit the loop.
   - Update next reachable states $t \in \{1, \dots, \min(D, p)\}$: $\tau'_t = \mathrm{stay}_t \vee \mathrm{take}_{t + 1}$ (direct wire if only one term exists).
   - Set $b_{\mathrm{next}} = \lceil \log_2 \max_{t \in \mathrm{dom}(\tau')} C(p, t) \rceil$, initialize $\mathrm{cur\_s} = s[:b_{\mathrm{next}}]$, and for each active $t$ with $2 \le t \le p$, let $r_t = \min(b_{\mathrm{next}}, \lceil \log_2 C(p, t - 1) \rceil)$ and if $r_t > 0$ invoke $M(2, r_t)$ with selector $\mathrm{take}_t$ on $(\mathrm{cur\_s}[:r_t], \mathrm{diff}_t[:r_t])$. Set $s \leftarrow \mathrm{cur\_s}$, $\tau \leftarrow \tau'$.

**Closed-form coin-masking layer ($+ (m_1 + 1)$ XOR gates):** Output $q_1 = z$ (pure wiring, $0$ gates) and $q_{2, p} = z_p \oplus v_p$ for $p = 0, \dots, m_1$ ($m_1 + 1$ XOR gates). Because each XOR gate consumes a distinct independent coin wire $z_p$ appearing nowhere in `build_unrank_weighted` or in any other XOR gate, all $m_1 + 1$ XOR gates are pairwise distinct, cannot structurally merge with `build_unrank_weighted`, lie in the live cone of $q_2$, and are individually irredundant. Hence $G_Q = Q_{\mathrm{unrank}}(m_1, D) + (m_1 + 1)$ identically.

**Lemma 5 (Whole-range exactness of `build_unrank_weighted` for all odd $D$ with $7 \le D \le m_1 / 2$).** For every valid rank $s_{\mathrm{in}} \in [0, M)$ naming $S \in \mathcal{M}$, let $t^*(p) = |S \cap [p + 1]|$ and $r^*(p) = \sum_{u \in S \cap [p + 1]} C(u, \mathrm{pos}(u)) \in [0, C(p + 1, t^*(p)))$ be the exact remaining count and colex residual entering step $p \in \{m_1 - 1, \dots, 0\}$. Then at every step $p$:
1. *(Exact 1-hot state):* For every $t \in \mathrm{dom}(\tau)$, $\tau_t = \mathbf{1}[t^*(p) = t]$.
2. *(Exact residual):* If $t^*(p) \ge 1$, then $s[:w_{t^*(p)}]$ holds the exact unsigned binary value $r^*(p)$ (and at $p = m_1 - 1$, all $b_{m_1 - 1}$ bits of $s$ hold $r^*(m_1 - 1)$).

*Proof.* By downward induction on $p = m_1 - 1, \dots, 0$.
- *Base ($p = m_1 - 1$):* By exactness of $E(2^b, C(m_1, D))$, $v_{m_1} = [s_{\mathrm{in}} \ge C(m_1, D)] = \mathbf{1}[m_1 \in S]$. When $v_{m_1} = 0$, $s_{\mathrm{in}} \in [0, C(m_1, D)) \subseteq [0, 2^{b_{\mathrm{next}}})$, $t^* = D$, and $M(2, b_{\mathrm{next}})$ outputs $s = s_{\mathrm{in}}[:b_{\mathrm{next}}] = r^*$. When $v_{m_1} = 1$, $s_{\mathrm{in}} - C(m_1, D) \in [0, C(m_1, D - 2)) \subseteq [0, C(m_1, D)) \subseteq [0, 2^{b_{\mathrm{next}}})$, $t^* = D - 2$, and $M(2, b_{\mathrm{next}})$ outputs $s = \mathrm{diff}_{\mathrm{top}}[:b_{\mathrm{next}}] = r^*$ on all $b_{\mathrm{next}}$ bits. Both (1) and (2) hold at $p = m_1 - 1$.
- *Inductive step ($p \to p - 1$):* By (1), at most one $\tau_t$ is $1$ (none if $t^* = 0$, and uniquely $t = t^*$ if $t^* \ge 1$). First check the two unguarded cases at $t = D$:
  - Case (a) ($p = m_1 - 1, C(m_1, D - 2) \le C(m_1 - 1, D)$): if $t^* = D - 2$, then by the Base Case all $b_{m_1 - 1} = w_D$ bits of $s$ hold $r^* < C(m_1, D - 2) \le C(m_1 - 1, D)$, so $\mathrm{ge}_D = 0 = \tau_D \wedge \mathrm{ge}_D$.
  - Case (b) ($p = m_1 - 2, B_{\mathrm{pm2}}(m_1, D) < C(m_1 - 2, D)$): entering step $p = m_1 - 1$, $\tau$ is supported solely on $\{D, D - 2\}$ and all $b_{m_1 - 1} \ge w_D$ bits of $s$ equal the exact unsigned residual $s_{\mathrm{old}}$ ($s_{\mathrm{old}} < C(m_1, D)$ if $t^* = D$, or $s_{\mathrm{old}} < C(m_1, D - 2)$ if $t^* = D - 2$). Hence $\tau_D = 0$ at $p = m_1 - 2$ occurs in **exactly three** exhaustive cases:
    1. *Type-1 stay* ($v_{m_1} = 1$, $s_{\mathrm{old}} < C(m_1 - 1, D - 2)$): $s$ is unchanged, so $s[:w_D] = s_{\mathrm{old}} \le b_1$.
    2. *Type-1 take* ($v_{m_1} = 1$, $s_{\mathrm{old}} \in [C(m_1 - 1, D - 2), C(m_1, D - 2))$): since $D \ge 7$, $2 \le D - 2 \le m_1 - 1$, so $M(2, r_1)$ replaces bits $[0, r_1)$ of $s[:w_D]$ by $\mathrm{diff} = s_{\mathrm{old}} - C(m_1 - 1, D - 2) \in [0, C(m_1 - 1, D - 3)) \subseteq [0, 2^{r_1})$ while preserving bits $[r_1, w_D)$ of $s_{\mathrm{old}}$; thus $s[:w_D] = (s_{\mathrm{old}} \mathbin{\&} \mathrm{mask}_1) + \mathrm{diff} \le b_2$.
    3. *Type-0 take* ($v_{m_1} = 0$, $s_{\mathrm{old}} \in [C(m_1 - 1, D), C(m_1, D))$): $M(2, r_0)$ replaces bits $[0, r_0)$ of $s[:w_D]$ by $\mathrm{diff} = s_{\mathrm{old}} - C(m_1 - 1, D) \in [0, C(m_1 - 1, D - 1)) \subseteq [0, 2^{r_0})$ while preserving bits $[r_0, w_D)$ of $s_{\mathrm{old}}$; thus $s[:w_D] = (s_{\mathrm{old}} \mathbin{\&} \mathrm{mask}_0) + \mathrm{diff} \le b_3$.
    For both (2) and (3), within each aligned $2^r$-block $[q 2^r, (q + 1) 2^r)$ the high bits $(q 2^r) \mathbin{\&} \mathrm{mask}$ are constant and $\mathrm{diff}$ increases strictly with $s_{\mathrm{old}}$; across blocks, since $\mathrm{hi} < C(m_1, D) \le 2 C(m_1 - 1, D) \le 2^{w_D + 1}$ (for $D \le m_1 / 2$), $q$ wraps modulo $2^{w_D - r}$ at most once, so the maximum occurs at either $q_{\mathrm{hi}} = \lfloor \mathrm{hi} / 2^r \rfloor$ or $2^{w_D - r} - 1$. Therefore $s[:w_D] \le \max(b_1, b_2, b_3) = B_{\mathrm{pm2}}(m_1, D) < C(m_1 - 2, D)$ identically whenever $\tau_D = 0$, forcing $\mathrm{ge}_D = 0 = \tau_D \wedge \mathrm{ge}_D$.
  In both cases, when $\tau_D = 1$, $\mathrm{ge}_D = \tau_D \wedge \mathrm{ge}_D$ trivially. Hence for **every** $t \in \mathrm{dom}(\tau)$ at every step $p$:
  - if $t = p + 1$, then $t^* = p + 1$ forces $p \in S$ (only $p + 1$ coordinates remain), so $\mathrm{take}_{p + 1} = \mathbf{1}[t^* = p + 1 \wedge p \in S]$;
  - if $t \le p$, then by (2) when $t^* = t$ we have $s[:w_t] = r^*$, so $\mathrm{ge}_t = [r^* \ge C(p, t)] = \mathbf{1}[p \in S]$ by the combinatorial number system, giving $\mathrm{take}_t = \mathbf{1}[t^* = t \wedge p \in S]$ and $\mathrm{stay}_t = \mathbf{1}[t^* = t \wedge p \notin S]$.
  Therefore $v_p = \bigvee_t \mathrm{take}_t = \mathbf{1}[p \in S]$ and $\tau'_t = \mathrm{stay}_t \vee \mathrm{take}_{t + 1} = \mathbf{1}[t^*(p - 1) = t]$, establishing (1) at $p - 1$. Finally, for (2) at $p - 1$: suppose $t^*(p - 1) \ge 1$.
  - If $p \notin S$: then all $\mathrm{take}_t = 0$, $t^*(p - 1) = t^*(p)$, $r^*(p - 1) = r^*(p) < C(p, t^*)$, so $M(2, \cdot)$ leaves $s$ unchanged and $s[:w_{t^*(p - 1)}] = r^*(p - 1)$.
  - If $p \in S$ and $t^*(p) = p + 1$: then $C(p, p + 1) = 0$, all $\mathrm{take}_t$ with $t \le p$ are $0$, $r^*(p - 1) = r^*(p) = 0$ (since $C(p + 1, p + 1) = 1$), and $s$ is unchanged.
  - If $p \in S$ and $2 \le t^*(p) \le p$: then uniquely $\mathrm{take}_{t^*(p)} = 1$ while all other $\mathrm{take}_{t'} = 0$, so the sequential $M(2, r_t)$ chain replaces $s[:r_{t^*}]$ by $\mathrm{diff}_{t^*}[:r_{t^*}] = r^*(p) - C(p, t^*) = r^*(p - 1) \in [0, C(p, t^* - 1))$, where $r_{t^*} = \lceil \log_2 C(p, t^* - 1) \rceil = w_{t^*(p - 1)}$. (If $t^*(p) = 1$ and $p \in S$, then $t^*(p - 1) = 0$ and (2) is vacuous.)
  Thus (1) and (2) hold for all $p = m_1 - 1, \dots, 0$, and $v = 1_S$ identically for all $s_{\mathrm{in}} \in [0, M)$. $\square$

**Exact headline $Q_{\mathrm{unrank}}$ and $G_Q$:** $Q_{\mathrm{unrank}}(26, 7) = 5{,}080 \implies G_Q(26, 7) = 5{,}080 + 27 = 5{,}107$; and $Q_{\mathrm{unrank}}(28, 11) = 9{,}452 \implies G_Q(28, 11) = 9{,}452 + 29 = 9{,}481$.

**Whole-range non-removability of `build_unrank_weighted`:** Every non-exempt gate is a 1-hot state transition (`take_t = tau_t & ge_t`, `stay_t = tau_t & ~ge_t`, `next_tau_t = stay_t | take_{t+1}`, or output OR `v_p = OR_t take_t`). Across valid ranks $s_{\mathrm{in}} \in [0, M)$, for every reachable $(p, t)$ with $1 \le t \le p$ there exist valid subsets $S \in \mathcal{M}$ reaching state $t$ at step $p$ with both $p \in S$ ($\tau_t = 1, \mathrm{ge}_t = 1$) and $p \notin S$ ($\tau_t = 1, \mathrm{ge}_t = 0$), and whenever neither unguarded condition (a)/(b) holds, there exist subsets reaching a different state $t' \ne t$ with $\mathrm{ge}_t = 1$ ($\tau_t = 0, \mathrm{ge}_t = 1$) and $\mathrm{ge}_t = 0$ ($\tau_t = 0, \mathrm{ge}_t = 0$); hence every guarded `take_t`, `stay_t`, `next_tau_t`, and `v_p` OR gate takes a non-degenerate function of its two operands that flips output $v$. In addition, `costs.py`'s `small_case_test()` runs in-sandbox strict single-gate ODC scans (checking all `{0, 1, a, ~a, b, ~b}` including semantic equality, exempting only verbatim reference $E$ and $M$ subcircuits) exhaustively over all $5{,}434$ valid ranks of `build_unrank_weighted(14, 7)` and over $2{,}048$ state-stratified ranks (covering every reachable $(p, t)$ transition on both slices) of BOTH headline circuits `build_unrank_weighted(26, 7)` and `build_unrank_weighted(28, 11)`, confirming `0` removable non-exempt gates on all three.

### 4.4 Reconstruction: $G_R = G_{\mathrm{coeff}}(m_1, D) + w \cdot (4 R - 1) + 3(w - 1)$

Client state supplies $(v_0, \dots, v_{m_1})$, $(q_{1, 0}, \dots, q_{1, m_1 - 1})$, $(q_{2, 0}, \dots, q_{2, m_1 - 1})$, and copy index $c \in [w]$. Recall $n' = m_1 - 1$, $p_{\mathrm{stop}} = m_1 - r + 1$, $p_\alpha = m_1 - r$, $t_{qt} = m_1 - r - 1$.

**Part 1: DS-exact coefficient subcircuit (`build_reconstruct_coeff`, exact count $G_{\mathrm{coeff}}(m_1, D)$).**
- *Shared across both servers ($4 m_1 - 4$ gates):*
  - $q_{1, \mathrm{par}} = \bigoplus_{p=0}^{m_1 - 1} q_{1, p}$ via the interleaved balanced binary XOR tree `xor_tree_interleaved` (pairing $(0, m_1 - 1), (1, m_1 - 2), \dots$ at level 0 so no level-0 pair combines two high-tail wires $p \ge m_1 - r$, and every internal node has support size $\le \lceil m_1 / 2 \rceil < m_1 - (r - 1)$, preventing any merge or ODC match with $\sigma_E$ or $q_{1, \mathrm{par}} \oplus \sigma_E$): $m_1 - 1$ XOR gates.
  - $\beta = v_0 \oplus \bigoplus_{p=1}^{m_1 - 1} (q_{1, p} \vee v_p)$ via `xor_tree_interleaved` (using Lemma 4(2)): $(m_1 - 1)$ ORs $+ (m_1 - 1)$ XORs $= 2 m_1 - 2$ gates.
  - Adjacent differences $dv_t = v_t \oplus v_{t + 1}$ for $t \in [p_{\mathrm{stop}}]$: $p_{\mathrm{stop}}$ XOR gates.
  - Shared tail masked queries $\mathrm{snq}_t = \neg v_{t + 1} \wedge q_{1, t + 1}$ for $t \in \{p_{\mathrm{stop}}, \dots, n' - 1\}$ (identical to $\neg v_{t + 1} \wedge q_{2, t + 1}$ since $q_{2, u} = q_{1, u} \oplus v_u$!): $n' - p_{\mathrm{stop}} = r - 2$ gates.
  Sum of shared gates: $(m_1 - 1) + (2 m_1 - 2) + (m_1 - r + 1) + (r - 2) = 4 m_1 - 4$.
- *Per server $j \in \{1, 2\}$ (with $q = q_{j, 0..m_1 - 1}$):*
  1. Prefix ORs $\mathrm{seen}[1] = q_0$, $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ for $p = 2, \dots, p_{\mathrm{stop}}$: $p_{\mathrm{stop}} - 1$ gates.
  2. Pivot membership $\alpha = (q_0 \wedge v_0) \vee \bigvee_{p=1}^{p_\alpha - 1} ((q_p \wedge \neg\mathrm{seen}[p]) \wedge v_p)$ (stopping at $p < p_\alpha$ by Lemma 4(3B)): $1 + 2(p_\alpha - 1) + (p_\alpha - 1) = 3 p_\alpha - 2$ gates.
  3. Compressed vectors $\tilde{v}_t = v_t \oplus (\mathrm{seen}[t + 1] \wedge dv_t)$ for $t < p_{\mathrm{stop}}$ and $v_{t + 1}$ for $t \ge p_{\mathrm{stop}}$ ($2 p_{\mathrm{stop}}$ gates); $\tilde{q}_t = \mathrm{seen}[t + 1] \wedge q_{t + 1}$ for $t < t_{qt}$ and $q_{t + 1}$ for $t \ge t_{qt}$ by Lemma 4(3B) ($t_{qt}$ gates).
  4. Global interior wire $\gamma = \neg\alpha \vee \beta$ (`0b1011`): $1$ gate.
  5. Subset DP over $E \subseteq [n']$, $1 \le |E| \le r$:
     - $|E| = 1$: $\pi_{\{t\}} = \tilde{v}_t$, $\sigma_{\{t\}} = \tilde{q}_t$, $\hat{\psi}_{\{t\}} = \alpha \wedge (\neg\tilde{v}_t \wedge \tilde{q}_t)$ using $\mathrm{snq}_t$ for $t \ge p_{\mathrm{stop}}$ ($2 p_{\mathrm{stop}} + (n' - p_{\mathrm{stop}}) = n' + p_{\mathrm{stop}}$ gates).
     - $2 \le |E| \le r$ ($E = E_0 \cup \{t\}, t = \max E$): $\pi_E = \pi_{E_0} \wedge \tilde{v}_t$ (1 gate) and $\hat{\psi}_E = (\hat{\psi}_{E_0} \wedge \tilde{v}_t) \oplus (\pi_{E_0} \wedge \hat{\psi}_{\{t\}})$ (3 gates) for all $E \subseteq [n']$, giving $4 \sum_{s=2}^{r} C(n', s)$ gates; and $\sigma_E = \sigma_{E_0} \oplus \tilde{q}_t$ (1 gate) only when $t < \mathrm{sig\_limit}(s) := n' - \max(0, r - 3 - s)$ (equivalently $E \subseteq [\mathrm{sig\_limit}(s)]$), giving $\sum_{s=2}^{r} C(n' - \max(0, r - 3 - s), s)$ gates. (For $r \in \{3, 4, 5\}$, $\max(0, r - 3 - s) = 0$ for all $s \ge 2$, so $\mathrm{sig\_limit}(s) = n'$ and $G_{\mathrm{DP}} = 5 \sum_{s=2}^{r} C(n', s)$; for $r \ge 6$, omitting $\sigma_E$ with $\max E \ge n' - (r - 3 - s)$ avoids creating non-extendable $\sigma_E$ gates that would lie outside the live cone of the outputs.)
     Note that $(p_{\mathrm{stop}} - 1) + (3 p_\alpha - 2) + 2 p_{\mathrm{stop}} + t_{qt} + 1 + (n' + p_{\mathrm{stop}}) = (m_1 - r) + (3 m_1 - 3 r - 2) + (2 m_1 - 2 r + 2) + (m_1 - r - 1) + 1 + (2 m_1 - r) = 9 m_1 - 8 r = L_{\mathrm{lin}}$.
  6. *Top-$r$ server-2 parity sharing ($\Delta_{\mathrm{par}}(r)$ saved gates):* On server $j = 2$, every consumer of $\sigma_{2, E}$ and $\mathrm{par}_{2, E}$ is guarded by $\alpha_2 = 1 \wedge \pi_{2, E} = 1$ (including through larger sets $E' \supseteq E$ in the $\sigma$-DAG, since $\pi_{2, E'} = 1 \implies \pi_{2, E} = 1$). Whenever $\alpha_2 = 1$, $p_2^* \le p_\alpha - 1 = t_{qt}$, so $\mathrm{seen}_2[t + 1] = 1$ and $\tilde{v}_{2, t} = v_{t + 1}$ for every $t \ge t_{qt}$. Hence for every $E \subseteq \{t_{qt}, \dots, n' - 1\}$ ($r$ indices, all satisfying $\tilde{q}_{j, t} = q_{j, t + 1}$ unconditionally), $\alpha_2 = 1 \wedge \pi_{2, E} = 1 \implies v_{t + 1} = 1$ for all $t \in E$, giving
     $$\sigma_{2, E} = \bigoplus_{t \in E} q_{2, t + 1} = \bigoplus_{t \in E} (q_{1, t + 1} \oplus 1) = \sigma_{1, E} \oplus (|E| \bmod 2)$$
     and
     $$\mathrm{par}_{2, E} = \sigma_{2, E} \oplus q_{1, \mathrm{par}} \oplus (|E| \bmod 2) \oplus 1 = \mathrm{par}_{1, E} \oplus (|E| \bmod 2) \oplus 1.$$
     Therefore, on server $2$ we omit all $\sum_{s=2}^{r} C(r - \max(0, r - 3 - s), s)$ XOR gates $\sigma_{2, E}$ ($E \subseteq \{t_{qt}, \dots, n' - 1\}, |E| \ge 2$) and all $r + \mathbf{1}[r \ge 4]\, C(r, r - 3)$ parity gates $\mathrm{par}_{2, E}$ ($E \subseteq \{t_{qt}, \dots, n' - 1\}$, $|E| \in \{r - 1, r - 3\}$), directly wiring the server-$2$ selection gate `sel` to the existing server-$1$ wire $\sigma_{1, E}$ or $\mathrm{par}_{1, E}$ (with gate truth table `0b1011` vs `0b0111` absorbing the exact constant parity flip). Conversely, for every $E$ with $\min E = t_0 < t_{qt}$, choosing $q_{2, 0} = v_0 = 1$, $q_{2, p} = v_p$ for $p \le t_0$ (forcing $q_{1, 0..t_0} = 0$, $\mathrm{seen}_1[t_0 + 1] = 0$, $\tilde{q}_{1, t_0} = 0$), $v_{t + 1} = 1$ for all $t \in E$, and $q_{1, t + 1} = 0$ for $t \in E \setminus \{t_0\}$ (feasible since $1 + |E| \le r + 1 < D$) fixes $\alpha_2 = \pi_{2, E} = 1$ and $\sigma_{1, E} = 0$ while $\sigma_{2, E}$ varies freely with $q_{1, t_0 + 1}$; hence no server-2 parity gate with $\min E < t_{qt}$ can be rewired to server 1.
  7. Slice-0 coefficients ($R_0 = r \ge 3$): $c_j(0, \emptyset) = \gamma$ ($0$ gates); $1 \le |E| \le r - 2$: $(\pi_E \wedge \gamma) \oplus \hat{\psi}_E$ ($2 \sum_{s=1}^{r - 2} C(n', s)$); $|E| = r - 1$: $(\pi_E \wedge (\neg\alpha \vee (\sigma_E \oplus q_{1, \mathrm{par}} \oplus \mathrm{flip}_0))) \oplus \hat{\psi}_E$ ($4\, C(n', r - 1)$ on server 1; $r$ fewer `par_e` gates on server 2); $|E| = r$: $(\pi_E \wedge \neg(\alpha \wedge \sigma_E)) \oplus \hat{\psi}_E$ ($3\, C(n', r)$).
  8. Slice-1 coefficients ($R_1 = r - 2 \ge 1$, gated by $v_{m_1}$):
     - If $r = 3$: $v_{m_1} \wedge (\neg\alpha \vee (q_{1, \mathrm{par}} \oplus \mathbf{1}[j = 2]))$ (2 gates) and $v_{m_1} \wedge (\tilde{v}_t \oplus (\alpha \wedge \tilde{q}_t))$ ($3 n'$ gates): $2 + 3 n'$ gates.
     - If $r \ge 4$: $v_{m_1} \wedge \gamma$ ($1$ gate); $1 \le |E| \le r - 4$: $v_{m_1} \wedge c_j(0, E)$ ($\sum_{s=1}^{r - 4} C(n', s)$); $|E| = r - 3$: $v_{m_1} \wedge ((\pi_E \wedge (\neg\alpha \vee (\sigma_E \oplus q_{1, \mathrm{par}} \oplus \mathrm{flip}_1))) \oplus \hat{\psi}_E)$ ($5\, C(n', r - 3)$ on server 1; $C(r, r - 3)$ fewer `par_e` gates on server 2); $|E| = r - 2$: $v_{m_1} \wedge ((\pi_E \wedge \neg(\alpha \wedge \sigma_E)) \oplus \hat{\psi}_E)$ ($4\, C(n', r - 2)$).

**Lemma 6 (Whole-range live-cone exactness and exact structural merge count of `build_reconstruct_coeff`).** For every integer $m_1$ and odd $D$ with $7 \le D \le m_1 / 2$ ($r = (D - 1)/2 \ge 3$, $m_1 \ge 4r + 2$):
1. *(Zero dead gates / live-cone exactness):* Every non-input gate allocated by `build_reconstruct_coeff(m1, D)` lies in the live cone of `outs_per_server` (i.e., `c.size(outs_per_server[0] + outs_per_server[1])` equals the total number of distinct non-input nodes created):
   - Every shared gate feeds an output: the root $q_{1, \mathrm{par}}$ feeds `par_e` in $c_1(0, E)$ for $|E| = r - 1$ ($C(n', r - 1) \ge 1$); $\beta$ feeds $\gamma = c_1(0, \emptyset)$; each $dv_t$ ($t < p_{\mathrm{stop}}$) feeds $\tilde{v}_t = \pi_{\{t\}}$ which feeds $c_1(0, \{t\})$ (since $1 \le r - 2$); each $\mathrm{snq}_t$ ($p_{\mathrm{stop}} \le t < n'$) feeds $\hat{\psi}_{\{t\}}$ which feeds $c_1(0, \{t\})$.
   - For each server $j \in \{1, 2\}$: $\mathrm{seen}[p]$ ($2 \le p \le p_{\mathrm{stop}}$) feeds $\tilde{v}_{p - 1} = \pi_{\{p - 1\}}$; every $\alpha$-term and $\alpha$ feeds $\gamma = c_j(0, \emptyset)$; each $\tilde{v}_t$ ($t < p_{\mathrm{stop}}$) feeds $c_j(0, \{t\})$; each $\tilde{q}_t$ ($t < t_{qt}$) feeds $\neg\tilde{v}_t \wedge \tilde{q}_t \to \hat{\psi}_{\{t\}} \to c_j(0, \{t\})$; every $\pi_E$ and $\hat{\psi}_E$ ($1 \le |E| \le r$) directly feeds output $c_j(0, E)$; every output gate of $s_0$ and $s_1$ and its immediate subgates directly feed `outs_per_server[j - 1]`.
   - Every created $\sigma_E$ ($2 \le s \le r$, $E \subseteq [\mathrm{sig\_limit}(s)]$) is live: if $s \in \{r - 1, r\}$ it directly feeds $c_j(0, E)$; if $r \ge 4$ and $s \in \{r - 3, r - 2\}$ it directly feeds $c_j(1, E)$; if $r \ge 6$ and $2 \le s \le r - 4$, then $\max E < n' - (r - 3 - s)$, so appending $n' - (r - 3 - s), \dots, n' - 1$ extends $E$ step-by-step through created $\sigma_{E_k}$ gates to a set $E'$ of size $r - 3$ whose $\sigma_{E'}$ directly feeds $c_j(1, E')$. (Conversely, every $\sigma_{E'}$ needed at size $r - 3, r - 2, r - 1, r$ has all proper prefixes $E$ of size $s < r - 3$ satisfying $\max E \le \max E' - (r - 3 - s) < n' - (r - 3 - s) = \mathrm{sig\_limit}(s)$, so all required operands exist.)
2. *(Exact structural merges):* Under canonical structural memoization `("g", table, min(a, b), max(a, b))`, no gate collapses to a constant/wire (all gate operands are distinct wire IDs with no complementary pairs) and the **only** structural merges across the entire circuit are the $\sum_{s=2}^{r - 2} C(r - 2, s) = 2^{r - 2} - 1 - (r - 2)$ tail conjunctions $\pi_E$ with $E \subseteq \{p_{\mathrm{stop}}, \dots, n' - 1\}$ and $|E| \ge 2$ shared between servers $1$ and $2$:
   - Within server $j$, $\tilde{v}_0, \dots, \tilde{v}_{n' - 1}$ are pairwise distinct wire IDs (each $t < p_{\mathrm{stop}}$ is a distinct `XOR` gate and each $t \ge p_{\mathrm{stop}}$ is distinct input $v_{t + 1}$), and $\tilde{q}_0, \dots, \tilde{q}_{n' - 1}$ are pairwise distinct wire IDs (distinct `AND` gates for $t < t_{qt}$ and distinct inputs $q_{j, t + 1}$ for $t \ge t_{qt}$); by induction on $|E|$, $\pi_E$, $\hat{\psi}_E$, and $\sigma_E$ uniquely encode the sorted tuple $E$ and have pairwise distinct wire IDs.
   - No node of $q_{1, \mathrm{par}}$ (`xor_tree_interleaved(q1)`) merges with any $\sigma_E$: every level-0 pair of `xor_tree_interleaved(q1)` pairs $q_{1, \ell}$ and $q_{1, m_1 - 1 - \ell}$ with $\ell \le \lfloor (m_1 - 2) / 2 \rfloor$, and an odd middle leaf is $q_{1, \lfloor (m_1 - 1) / 2 \rfloor}$; because $m_1 \ge 4 r + 2$, we have $\lfloor (m_1 - 1) / 2 \rfloor < m_1 - r = t_{qt} + 1$, whereas raw inputs $q_{1, u}$ appear as $\tilde{q}_{u - 1}$ only for $u \ge m_1 - r$. Thus no level-0 or higher node of $q_{1, \mathrm{par}}$ has both operands in $\{\tilde{q}_t\} \cup \{\sigma_E\}$.
   - Between server $1$ and server $2$, input wires $q_1$ and $q_2$ are disjoint, so $\mathrm{seen}_j, \alpha_j, \gamma_j, \tilde{q}_{j, t}, \hat{\psi}_{j, E}, \sigma_{j, E}$, all slice-0/slice-1 output gates, and $\tilde{v}_{j, t}$ for $t < p_{\mathrm{stop}}$ have strictly disjoint wire IDs across $j \in \{1, 2\}$. Only $\tilde{v}_{j, t} = v_{t + 1}$ for the $n' - p_{\mathrm{stop}} = r - 2$ tail indices $t \in \{p_{\mathrm{stop}}, \dots, n' - 1\}$ coincide across both servers, so by induction on $|E| \ge 2$, $\pi_{1, E} = \pi_{2, E}$ iff $E \subseteq \{p_{\mathrm{stop}}, \dots, n' - 1\}$ (since $r - 2 \le r$, all $2^{r - 2} - 1 - (r - 2)$ such subsets of size $\ge 2$ occur in the DP). No other `AND` gate in the circuit takes two inputs from $\{v_{p_{\mathrm{stop}} + 1}, \dots, v_{m_1 - 1}\}$ or earlier tail $\pi_E$ gates.
   - Similarly, all gate classes (`dv`, `beta`, `shared_nq`, `seen`, `alpha`, `gamma`, `par_e`, `s0`, `s1`) have pairwise disjoint operand-wire signatures and never merge with each other.
Therefore the live-cone gate count of `build_reconstruct_coeff(m1, D)` equals $G_{\mathrm{coeff}}(m_1, D)$ identically for all odd $D$ with $7 \le D \le m_1 / 2$. $\square$

**Whole-range DS-aware non-removability of `build_reconstruct_coeff` under coupled inputs $q_2 = q_1 \oplus v$ (all $7 \le D \le m_1 / 2$).** On valid executions $(v, q_1, q_2 = q_1 \oplus v)$:
- *Shared gates:* $q_{1, \mathrm{par}}$ depends on all $m_1$ independent coin bits $q_{1, p}$ (flipping any $q_{1, p}$ flips $q_{1, \mathrm{par}}$ while keeping valid $q_2 = q_1 \oplus v$, and observed at $|E| = r - 1$ with $\alpha = 1, \pi_E = 1$); every leaf $q_{1, p} \vee v_p$ ($p \ge 1$) and XOR node of $\beta$ is essential because choosing $v$ with $v_0 = 1, q_{1, 0} = 1$ sets $p_1^* = 0, \alpha_1 = 1$ (so $\gamma_1 = \beta$ is directly output at $c_1(0, \emptyset)$ on high-weight non-zero $q_1$) while $q_{1, p}$ and $v_p$ independently cover all 4 pairs in $\{0, 1\}^2$; each $dv_t$ ($t < p_{\mathrm{stop}}$) is essential since $\tilde{v}_t$ selects $v_t$ when $\mathrm{seen}[t + 1] = 0$ and $v_{t + 1}$ when $\mathrm{seen}[t + 1] = 1$; each $\mathrm{snq}_t = \neg v_{t + 1} \wedge q_{1, t + 1}$ ($t \ge p_{\mathrm{stop}}$) equals $\neg v_{t + 1} \wedge q_{2, t + 1}$ and is observed via $\hat{\psi}_{\{t\}}$ on $c_j(0, \{t\})$ when $\alpha_j = 1, v_{t + 1} = 0, q_{1, t + 1} = 1$.
- *Per-server linear and boundary gates:* Each $\mathrm{seen}[p]$ ($2 \le p \le p_{\mathrm{stop}}$) is essential for $\tilde{v}_{p - 1}$ on the boundary witness $q_j = e_{p - 1} \oplus \sum_{u = p + 1}^{m_1 - 1} e_u$ (weight $\ge r - 1$, reaching non-zero slice-1 block weight $\ge D - 2$ with $v_{p - 1} \ne v_p$); each $\alpha$ term for $0 \le p < p_\alpha = m_1 - r$ is essential on $q_j = \sum_{u = p}^{m_1 - 1} e_u$ (weight $\ge r + 1$, where slice-0 $|E| = r - 2$ reaches weight $\ge 2r - 1 = D - 2$ on slice 1 and observes $\gamma_j = \neg \alpha_j \vee \beta$); each $\tilde{q}_t = \mathrm{seen}[t + 1] \wedge q_{t + 1}$ ($t < t_{qt}$) is distinguished from $q_{t + 1}$ when $\mathrm{seen}[t + 1] = 0$ and $q_{t + 1} = 1$ (so $p^* = t + 1 < p_\alpha$, $\alpha_j = v_{t + 1}$ can be $1$, and $\hat{\psi}_{\{t\}}$ must be $0$, not $1$).
- *Subset DP and output gates:* Every $\pi_E, \hat{\psi}_E, \sigma_E$ and slice-0/slice-1 output gate is non-constant and non-degenerate on valid high-weight queries ($|q_1|, |q_2| \ge D + r$, where EVERY ball block on both slices is non-zero in $DS_j$ and $v \in \mathcal{M}$ freely varies over all subsets of size $D$ or $D - 2$ with $q_1$ independent of $v$!). Because `xor_tree_interleaved` pairs $(0, m_1 - 1), \dots$, no internal node of $q_{1, \mathrm{par}}$ matches any $\sigma_E \oplus q_{1, \mathrm{par}}$ for $|E| \le r$.
In addition, `costs.py`'s `small_case_test()` executes an in-sandbox strict single-gate replacement scan on `build_reconstruct_coeff(14, 7)` directly evaluating the **actual database-dependent final protocol output bit** $\bigoplus_{j, b, E} c_j(b, E) \cdot DS_j[\mathrm{addr}_j(b, E)]$ over $64$ independent real preprocessed databases across $3{,}240$ stratified and critical-boundary valid coupled executions $(v, q_1, q_2 = q_1 \oplus v)$ (never skipping semantic constant/equivalent-wire replacements), confirming `reconstruct_14_7_protocol_output_removable = 0`.

**Part 2: Block accumulation and bit selection.** Since $r \ge 3$, all $2R$ coefficients are pairwise distinct and non-constant. For each of the $w$ bit positions, mask all $2R$ blocks ($2R$ ANDs) and XOR them ($2R - 1$ XORs): $w(4 R - 1)$ gates. Finally, select bit $c \in [w]$ via reference multiplexer tree $M(w, 1)$: $3(w - 1)$ gates. Total: $G_R = G_{\mathrm{coeff}}(m_1, D) + w(4 R - 1) + 3(w - 1)$.

---

## 5. Exact evaluation at $n = 10^{12}$ (nominated `direct_sum`: `3*w26D7 + 1*w28D11`)

1. **Component `w26D7`** ($m_1 = 26, D = 7, r = 3, n' = 25, p_{\mathrm{stop}} = 24, p_\alpha = 23, t_{qt} = 22$):
   - $n_0 = 32768 \cdot (657{,}800 + 65{,}780) = 23{,}710{,}269{,}440$.
   - $S = 32768 \cdot 2^{27} = 4{,}398{,}046{,}511{,}104$; $R = B = V(25, 3) + V(25, 1) = 2{,}626 + 26 = 2{,}652$; $U = 86{,}900{,}736$; $G_A = 4 \cdot 26 - 3 \cdot 3 + 1 = 96$.
   - $G_P = 32768 \cdot (462{,}960{,}064 + 335{,}125{,}910 + 66{,}794{,}952) = 28{,}340{,}418{,}183{,}168$.
   - $C_q = 27$, $C_a = 86{,}900{,}736$; $Q_{\mathrm{unrank}}(26, 7) = 5{,}080$, $G_Q = 5{,}107$; $G_{\mathrm{coeff}} = 42{,}967$, $G_R = 347{,}711{,}444$.

2. **Component `w28D11`** ($m_1 = 28, D = 11, r = 5, n' = 27, p_{\mathrm{stop}} = 24, p_\alpha = 23, t_{qt} = 22$):
   - $n_0 = 32768 \cdot (21{,}474{,}180 + 6{,}906{,}900) = 929{,}991{,}229{,}440$.
   - $S = 32768 \cdot 2^{29} = 17{,}592{,}186{,}044{,}416$; $R = B = V(27, 5) + V(27, 3) = 101{,}584 + 3{,}304 = 104{,}888$; $U = 3{,}436{,}969{,}984$; $G_A = 4 \cdot 28 - 3 \cdot 5 + 1 = 98$.
   - $G_P = 32768 \cdot (2{,}443{,}539{,}373 + 2{,}310{,}635{,}097 + 243{,}614{,}123) = 163{,}767{,}536{,}615{,}424$.
   - $C_q = 29$, $C_a = 3{,}436{,}969{,}984$; $Q_{\mathrm{unrank}}(28, 11) = 9{,}452$, $G_Q = 9{,}481$; $G_{\mathrm{coeff}} = 1{,}681{,}005$, $G_R = 13{,}749{,}626{,}474$.

3. **Direct sum `3*w26D7 + 1*w28D11`** (`rules.md` §4.4, total capacity $3 \cdot 23{,}710{,}269{,}440 + 929{,}991{,}229{,}440 = 1{,}001{,}122{,}037{,}760 \ge 10^{12}$, only $0.112\%$ padding):
   - **$W = 3 \cdot (86{,}900{,}736 + 96) + (3{,}436{,}969{,}984 + 98) = 3{,}697{,}672{,}578$** ($-23.45\%$ vs. our accepted $S \le 16n$ frontier `4,830,396,765`!).
   - **$S = 3 \cdot 4{,}398{,}046{,}511{,}104 + 17{,}592{,}186{,}044{,}416 = 30{,}786{,}325{,}577{,}728 \approx 30.786\, n \le 32\, n$**.
   - **$C = 3{,}697{,}672{,}248$** bits.
   - **$L = 14{,}792{,}775{,}826$** gates (including exact `rules.md` §4.4 direct-sum routing & output-selection overhead).
   - **$P = 279{,}575{,}116{,}742{,}656$** units.

---

## 6. Headline points and verification (`rules.md` §8.5)

`costs.py` emits the two native points `w26D7` and `w28D11` and nominates the `direct_sum` conversion `3*w26D7 + 1*w28D11` at $n = 10^{12}$, establishing a new $S \le 32n$ regime record ($W = 3{,}697{,}672{,}578$, $-23.45\%$ below `3*b26D9 + 1*b28D11`).

`costs.small_case_test()` (together with `_odc_audit_14_7()` in `costs.py`) runs in ~18 s inside the sandbox and verifies:
1. 100% exhaustive evaluation of `build_unrank_weighted(m1, D)` on **every** valid input $s_{\mathrm{in}} \in [0, M)$ across `SMALL_CASES = [(14, 7), (15, 7), (16, 7), (17, 7), (19, 7)]` ($118{,}332$ distinct valid ranks exhaustively verified across all $m_1 + 1$ output wires), asserting 100% branch coverage (`16/16` branches including all three `_max_partial_update` helper branches `mpu_full_width`, `mpu_partial_pre_wrap`, and `mpu_partial_no_pre_wrap`, 0 uncovered) against `PARAMS = [(26, 7), (28, 11)]`.
2. Full end-to-end PIR retrieval on built `Preprocess + Unrank + Coin-Mask + Answer + Reconstruct` circuits at `(14, 7)` over 64 databases, plus exact live-cone and allocated gate-count assertions (`c.size(outs) == allocated == formula`) for `Answer` and `Reconstruct` across all three radii $r = 3, 4, 5$ on `(14, 7), (15, 7), (18, 9), (22, 11)`.
3. In-sandbox strict single-gate ODC non-removability audits: exhaustive over all $5{,}434$ ranks of `build_unrank_weighted(14, 7)` (0 non-exempt removable), over $2{,}048$ state-stratified ranks of BOTH headline circuits `build_unrank_weighted(26, 7)` and `build_unrank_weighted(28, 11)` (0 non-exempt removable on both), exhaustive DS-aware over all $32{,}768$ queries of `build_answer(14, 7)` (0 removable), and actual 64-database final-protocol-output scan over $3{,}240$ stratified valid coupled executions of `build_reconstruct_coeff(14, 7)` (0 removable).
4. Boundary and pseudorandom query spot-checks on both headline points `w26D7` and `w28D11`.

---

## 7. Relation to published work

- **Prior work.** Builds on the two-server binary finite-difference PIR framework of Henzinger and Ragavan (*Two-Server Private Information Retrieval in Sublinear Time and Quasilinear Space*, EUROCRYPT 2026; ePrint 2025/2008) and the starter baseline's 4 KiB record layout.
- **What is new here.** (1) Weighted-homogeneous binary polynomials with a weight-2 auxiliary coordinate combining degree-$D$ and degree-$(D - 2)$ slices inside one $2^{m_1 + 1}$-block table ($-10.6\%$ reads at the same storage); (2) single-coordinate Euler-parity ($p^*$) elimination valid identically on both odd-degree slices (cutting reads further to $V(m_1 - 1, r) + V(m_1 - 1, r - 2)$, total $-21.27\%$ vs. starter `m33D9` on $W, C, L$ and $-4.93\%$ on $P$ at equal $S$); (3) sharp DS-aware boundary cutoffs ($p_{\mathrm{stop}}, p_\alpha, t_{qt}$) eliminating all DS-invisible gates in both $\mathsf{Answer}_j$ and $\mathsf{Reconstruct}$; and (4) an elementary `E + M` weighted colex unranker with a complete whole-range inductive proof.
