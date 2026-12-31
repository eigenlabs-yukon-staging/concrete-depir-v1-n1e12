# Binary Finite-Difference PIR with $p^*$ Euler-Parity Elimination and Direct-Sum Storage Optimization (4 KiB Records)

Exact concrete costs under `rules.md` (revision 6.4), block size $w = 32768$ (4 KiB), for database size $n = 10^{12}$ bits.

Notation: $w = 32768$. $C(a, b) = \binom{a}{b}$ ($0$ if $b < 0$ or $b > a$). $V(m, r) = \sum_{s=0}^{r} C(m, s)$ ($0$ if $r < 0$). $[m] = \{0, \dots, m - 1\}$. For $U \subseteq [m]$, $1_U \in \{0, 1\}^m$ is its indicator vector and $\mathrm{int}(y) = \sum_{p} y_p 2^p$. All bit arithmetic is over $\mathbb{F}_2$; $\oplus$ denotes XOR and $e_p$ denotes the $p$-th standard basis vector.

---

## 0. Main theorem

**Theorem.** Let $m$ and $D$ be integers with $D$ odd and $7 \le D \le (m - 1) / 2$ (equivalently $m \ge 2 D + 1$). Put $r = (D - 1) / 2 \ge 3$, $n' = m - 1$, $p_{\mathrm{stop}} = m - r - 1$, $p_\alpha = m - r - 2$, $t_{qt} = m - r - 3$, $M = C(m, D)$, and $R = V(n', r)$. There is a two-server PIR protocol $(\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$ for databases of $n_0 = w \cdot M$ bits with **perfect correctness** ($\varepsilon_c = 0$) and **perfect one-server privacy** ($\varepsilon_p = 0$) whose exact per-server quantities (identical for $j \in \{1, 2\}$) and exact client gate counts are:

| Quantity | Exact expression (both servers $j \in \{1, 2\}$) |
|---|---|
| $n_0$ | $w \cdot C(m, D)$ |
| $S_j$ | $w \cdot 2^m$ |
| $R_j$ | $V(n', r)$ |
| $B_j$ | $V(n', r)$ |
| $U_j$ | $w \cdot V(n', r)$ |
| $G_{A, j}$ | $4 m - 3 r - 6$ |
| $G_{P, j}$ | $w \cdot Z(m, D)$ |
| $C_{q, j}$, $C_{a, j}$ | $m$, $\; w \cdot R$ |
| $G_Q$ | $Q_{\mathrm{unrank}}(m, D) + m$ (deterministic `build_unrank_plain` + $m$ coin XORs, §4.3) |
| $G_R$ | $G_{\mathrm{coeff}}(m, D) + w \cdot (4 R - 1) + 3(w - 1)$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

where
$$Z(m, D) = \sum_{p=0}^{m-1} \sum_{t=1}^{\min(D, m - p)} C(m - p - 1, t - 1)\,\big(2^p - V(p, D - t)\big),$$
and the exact reconstruction coefficient subcircuit count $G_{\mathrm{coeff}}(m, D)$ is
$$G_{\mathrm{coeff}}(m, D) = (4 m - 4) + 2 \big(L_{\mathrm{lin}} + G_{\mathrm{DP}} + G_{\mathrm{sl0}}\big) - \big(2^r - 1 - r\big),$$
with
- $L_{\mathrm{lin}} = (p_{\mathrm{stop}} - 1) + (3 p_\alpha - 2) + 2 p_{\mathrm{stop}} + t_{qt} + 1 + (n' + p_{\mathrm{stop}}) = 9 m - 8 r - 16$,
- $G_{\mathrm{DP}} = 4 \sum_{s=2}^{r} C(n', s) + \sum_{s=2}^{r} C\big(n' - \max(0, r - 1 - s),\, s\big)$ (which equals $5 \sum_{s=2}^{r} C(n', s)$ for $r = 3$),
- $G_{\mathrm{sl0}} = 2 \sum_{s=1}^{r - 2} C(n', s) + 4\, C(n', r - 1) + 3\, C(n', r)$.

---

## 1. The protocol and data-structure layout

### 1.1 Monomial family, index mapping, and layout of $DS_j$
Let $\mathcal{M} = \{S \subseteq [m] : |S| = D\}$, ordered in colex order and assigned ranks $0, \dots, M - 1$ where $M = C(m, D)$. The binary index $i \in [w \cdot M]$ splits by pure wiring ($w = 2^{15}$) into copy index $c = i \bmod w \in [w]$ (low 15 wires) and rank $s = \lfloor i / w \rfloor \in [M]$ (remaining $\lceil \log_2 M \rceil$ wires), naming $S \in \mathcal{M}$ with indicator $v = 1_S \in \{0, 1\}^m$.

Split the database $x \in \{0, 1\}^{w M}$ into $w$ copies: copy $c \in [w]$ has one coefficient $a^c_T = x_{w \cdot \mathrm{rank}(T) + c}$ per $T \in \mathcal{M}$, defining the homogeneous degree-$D$ multilinear polynomial on $\{0, 1\}^m$:
$$f_c(y) = \bigoplus_{\substack{T \subseteq [m] \\ |T| = D}} a^c_T \prod_{p \in T} y_p.$$
Both servers store identical data structures $DS_1 = DS_2 \in \{0, 1\}^{w \cdot 2^m}$: for every $y \in \{0, 1\}^m$, block number $\mathrm{int}(y) \in [2^m]$ stores $(f_0(y), \dots, f_{w - 1}(y))$ in bit positions $0, \dots, w - 1$. Notice that for every database $x$, $f_c(y) = 0$ identically whenever $|y| < D = 2r + 1$.

### 1.2 Protocol overview
1. **Preprocess.** Both servers compute $DS_j$ via the $m$-step subset zeta transform (§4.1).
2. **Query.** On $(s, c)$ and uniform coins $z \in \{0, 1\}^m$, compute $v = 1_S$ via `build_unrank_plain(m, D)` (§4.3), send $q_1 = z$ (wiring) to server 1 and $q_2 = z \oplus v$ to server 2, and keep client state $(v, q_1, q_2, c)$.
3. **Answer.** On $q_j \in \{0, 1\}^m$, server $j$ computes the DS-exact shifted ball addresses (§4.2) for all $R = V(n', r)$ subsets $E \subseteq [n']$ with $|E| \le r$, reads those $R$ blocks, and returns them as $a_j \in \{0, 1\}^{w R}$.
4. **Reconstruct.** The client computes the $2R$ exact $\mathbb{F}_2$ reconstruction coefficients $c_j(E)$ (§4.4), masks and XORs all $2R$ returned blocks bitwise across $w$ bits, and selects bit $c$ using reference circuit $M(w, 1)$.

---

## 2. Correctness ($\varepsilon_c = 0$)

Fix any database $x$, any index $(c, S)$ ($|S| = D = 2r + 1$), and any coin string $z \in \{0, 1\}^m$. Write $q_1 = z$ and $q_2 = z \oplus 1_S$.

**Lemma 1 (Binary finite difference & ball partition).** $\bigoplus_{U \subseteq S} f_c(z \oplus 1_U) = a^c_S$. Defining $\Sigma_j := \bigoplus_{E \subseteq S,\, |E| \le r} f_c(q_j \oplus 1_E)$ for $j \in \{1, 2\}$, we have $\Sigma_1 \oplus \Sigma_2 = a^c_S$.

*Proof.* For any monomial $g_T(y) = \prod_{p \in T} y_p$ with $|T| = D$: if $p \in S \setminus T$, pairing $U$ with $U \triangle \{p\}$ cancels $\bigoplus_{U \subseteq S} g_T(z \oplus 1_U) = 0$; otherwise $S \subseteq T$ forces $T = S$, giving $\prod_{p \in S} ((z_p \oplus 0) \oplus (z_p \oplus 1)) = 1$. Since $|U| + |S \setminus U| = 2r + 1$ is odd, every $U \subseteq S$ satisfies $|U| \le r$ or $|S \setminus U| \le r$ exclusively, so $\Sigma_1 \oplus \Sigma_2 = \bigoplus_{U \subseteq S} f_c(z \oplus 1_U) = a^c_S$. $\square$

**Lemma 2 (Euler-parity homogeneity).** Because $f_c$ is homogeneous of odd degree $D$ on $\{0, 1\}^m$, for every $y \in \{0, 1\}^m$,
$$\bigoplus_{p \in \mathrm{supp}(y)} f_c(y \oplus e_p) = \big((|y| - 1) \bmod 2\big) \cdot f_c(y).$$

*Proof.* By linearity, test any monomial $g_T(y)$ with $|T| = D$. If $T \not\subseteq \mathrm{supp}(y)$, both sides are $0$. If $T \subseteq \mathrm{supp}(y)$, then $g_T(y \oplus e_p) = 1$ iff $p \in \mathrm{supp}(y) \setminus T$, contributing $(|y| - D) \bmod 2 = (|y| - 1) \bmod 2$ since $D$ is odd. $\square$

**Lemma 3 (Exact single-coordinate $p^*$ elimination and sharp DS-aware boundary cutoffs).** Fix a server query $q = q_j \in \{0, 1\}^m$. Let $p^* := \min\{p \in [m] : q_p = 1\}$ if $q \ne 0^m$, and $p^* := m - 1$ if $q = 0^m$. Define the order-preserving map $\phi_{p^*} : [n'] \to [m] \setminus \{p^*\}$ by $\phi_{p^*}(t) = t$ if $t < p^*$ and $t + 1$ if $t \ge p^*$, and put $\alpha := v_{p^*} = \mathbf{1}[p^* \in S]$, $q_{\mathrm{par}} := |q| \bmod 2$, and $\beta := \bigoplus_{p=0}^{m - 1} (q_p \vee v_p)$.

1. *Exact $p^*$ elimination:* For $q \ne 0^m$, applying Lemma 2 to $y = q \oplus 1_{E'}$ for every $E = E' \cup \{p^*\} \subseteq S$ ($p^* \notin E', |E'| \le r - 1$) expresses $\Sigma_j = \bigoplus_{E \subseteq [n'],\, |E| \le r} c(F) f_c(q \oplus 1_F)$ with $F = \phi_{p^*}(E)$, $|F| = k \le r$, and:
   - If $|F \setminus S| \ge 2$: $c(F) = 0$.
   - If $F \setminus S = \{p_0\}$: $c(F) = \alpha \wedge q_{p_0}$.
   - If $F \subseteq S$:
     - If $\alpha = 0$: $c(F) = 1$.
     - If $\alpha = 1$: $c(F) = 1 \oplus \bigoplus_{p \in F} q_p$ for $k = r$; $c(F) = q_{\mathrm{par}} \oplus (k \bmod 2) \oplus \bigoplus_{p \in F} q_p$ for $k = r - 1$; and $c(F) = \beta$ for $k \le r - 2$.
   (When $q = 0^m$, every $F$ with $|F| \le r$ has $|q \oplus 1_F| \le r < 2r + 1 = D$, so every evaluation vanishes identically.)

2. *Cross-server identities:* With $q_1 = z$ and $q_2 = q_1 \oplus v$: $q_{2, \mathrm{par}} = \neg q_{1, \mathrm{par}}$ (since $|S| = D$ is odd); $\beta_1 = \beta_2 = \beta$; and replacing $q_{1, 0} \vee v_0$ by $v_0$ in $\beta$ preserves all outputs because they differ only when $q_{1, 0} = 1, v_0 = 0$, which forces $q_{2, 0} = 1$, $p_1^* = p_2^* = 0$, and $\alpha_1 = \alpha_2 = 0$, so neither server observes $\beta$.

3. *Sharp DS-aware boundary cutoffs ($r \ge 3$):* Every preprocessed block $DS_j[y]$ is identically $0$ unless $|y| \ge D = 2r + 1$. Set $p_{\mathrm{stop}} = m - r - 1$, $p_\alpha = m - r - 2$, and $t_{qt} = m - r - 3$ (all $\ge 1$ since $m \ge 2D = 4r + 2$).
   - **(A) Hardwiring $\mathrm{seen}[p] = 1$ for $p > p_{\mathrm{stop}}$ and simplifying $p = p_{\mathrm{stop}}$ in $\mathsf{Answer}_j$:** Whenever $\mathrm{seen}[p] = 0$ for $p \ge p_{\mathrm{stop}} + 1 = m - r$, we have $|q| \le m - p \le r$, so every ball address has weight $\le r + r = 2r < D$ and reads a constant-zero block regardless of $\mathrm{seen}[p]$. At $p = p_{\mathrm{stop}} = m - r - 1$, the gate $q_p \vee \neg\mathrm{seen}[p]$ differs from $q_p$ only when $\mathrm{seen}[p] = 0$ and $q_p = 0$, which gives $|q| \le r$ (all zero blocks); and $\neg(q_p \wedge \mathrm{seen}[p])$ (used only when both $p - 1, p \in E$) differs from $\neg q_p$ only when $\mathrm{seen}[p] = 0$ and $q_p = 1$, in which case $p^* = p$ so $p \in E$ shifts to $p + 1$: either $q_{p + 1} = 1$ (flipping $p + 1$ decreases weight by $1$, leaving weight $\le (r + 1) + (r - 1) - 1 = 2r - 1 < D$) or $q_{p + 1} = 0$ (so $|q| \le r$, leaving weight $\le 2r < D$). Thus the simplified $\mathsf{Answer}_j$ of §4.2 outputs the exact same answer $a_j$ as full $\phi_{p^*}$ on every database $x$ and every query $q_j$.
   - **(B) Stopping $\alpha_j$ at $p < p_\alpha = m - r - 2$ and stopping $\tilde{q}_t$ at $t < t_{qt} = m - r - 3$ in $\mathsf{Reconstruct}$:** Suppose $\mathrm{seen}[p_\alpha] = 0$ (i.e., $q_0 = \dots = q_{m - r - 3} = 0$), so $|q| \le r + 2$. For any ball block $E$ to be non-zero on some database, we must have $|q \oplus 1_{\phi(E)}| \ge 2r + 1$. Since $|E| \le r$, only $|E| \in \{r - 1, r\}$ can reach weight $\ge 2r + 1$, and ONLY when every coordinate in $\phi(E)$ has $q_p = 0$ (flipping even one bit with $q_p = 1$ caps weight at $(r + 2) + (r - 1) - 1 = 2r < D$). For every such block, $\sigma_E = \bigoplus_{p \in \phi(E)} q_p = 0$ and $\psi_E = 0$:
     - if $|E| = r$, $c(F) = 1 \oplus 0 = 1$ (identical for $\alpha = 0$ and $\alpha = 1$);
     - if $|E| = r - 1$, then $|q|$ must equal $r + 2$ (else weight $\le (r + 1) + (r - 1) = 2r < D$), so $q_{\mathrm{par}} = (r + 2) \bmod 2 = r \bmod 2$ and $c(F) = r \oplus (r - 1) \oplus 0 \equiv 1 \pmod 2$ (again identical for $\alpha = 0$ and $\alpha = 1$).
     Hence setting $\alpha_j = 0$ whenever $\mathrm{seen}[p_\alpha] = 0$ preserves $\mathsf{Reconstruct}$'s output identically on every $(x, i, z)$. Because $\tilde{q}_t$ affects outputs ONLY through $\sigma_E$ and $\psi_E$ (both gated off when $\alpha_j = 0$), replacing $\tilde{q}_t = \mathrm{seen}[t + 1] \wedge q_{t + 1}$ by $q_{t + 1}$ for all $t \ge p_\alpha - 1 = t_{qt}$ (where $\mathrm{seen}[t + 1] = 1$ whenever $\mathrm{seen}[p_\alpha] = 1$) also preserves $\mathsf{Reconstruct}$'s output identically.

*Proof of Part 1.* Expanding Lemma 2 for $F \subseteq [m] \setminus \{p^*\}$, $|F| = k \le r$, four terms contribute: (i) direct term $E = F$: $\mathbf{1}[F \subseteq S]$; (ii) self term $E' = F$ ($\alpha = 1, k \le r - 1$): $\mathbf{1}[F \subseteq S](q_{\mathrm{par}} \oplus k \oplus 1)$; (iii) downward neighbor $E' = F \setminus \{p\}$ ($\alpha = 1$): $\bigoplus_{p \in F} q_p$ if $F \subseteq S$, $q_{p_0}$ if $F \setminus S = \{p_0\}$, else $0$; (iv) upward neighbor $E' = F \cup \{p\}$ ($\alpha = 1, k \le r - 2$): $\mathbf{1}[F \subseteq S] \bigoplus_{p \in S \setminus (F \cup \{p^*\})} (1 \oplus q_p)$. Summing (i)–(iv) mod 2 yields Part 1, proving **perfect correctness** ($\varepsilon_c = 0$). $\square$

---

## 3. Privacy ($\varepsilon_p = 0$)

Server $j$'s view is $(DS_j, q_j)$ where $DS_j$ is deterministic and $q_1 = z$, $q_2 = z \oplus 1_S$ are both identically uniform on $\{0, 1\}^m$ for every fixed $S \in \mathcal{M}$. Hence **privacy is perfect** ($\varepsilon_p = 0$).

---

## 4. Explicit circuits, exact gate counts, and no-padding verification

### 4.1 Preprocessing: $G_{P, j} = w \cdot Z(m, D)$
Per copy $c \in [w]$, run the $m$-step subset zeta transform on $f_c$ (degree $D$), requiring exact $Z(m, D)$ XOR gates on distinct monomial supports; every block $y \in \{0, 1\}^m$ is read and output on execution $q_j = y$ at $E = \emptyset$ (Kind-1 compliant). `costs.small_case_test()` builds `build_preprocess_1copy(14, 7)` and confirms `live == allocated == Z(14, 7)`.

### 4.2 Answer: $G_{A, j} = 4 m - 3 r - 6$, $R_j = B_j = V(n', r)$, $U_j = w \cdot R_j$
By Lemma 3(3A), with $p_{\mathrm{stop}} = m - r - 1$:
1. Prefix ORs $\mathrm{seen}[1] = q_0$ (wire), $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ for $p = 2, \dots, p_{\mathrm{stop}}$: **$p_{\mathrm{stop}} - 1 = m - r - 2$ gates**.
2. Coordinate wires for each $p \in [m]$ and public pattern $(a, b) = (\mathbf{1}[p \in E], \mathbf{1}[p - 1 \in E])$:
   - $p = 0$: $q_0$ if $0 \notin E$, `ONE` if $0 \in E$ (**$0$ gates**).
   - $1 \le p < p_{\mathrm{stop}}$: $(0, 0) \mapsto q_p$, $(1, 0) \mapsto q_p \vee \neg\mathrm{seen}[p]$ (`0b1101`), $(0, 1) \mapsto q_p \oplus \mathrm{seen}[p]$, $(1, 1) \mapsto \neg(q_p \wedge \mathrm{seen}[p])$ (`0b0111`): **$3(p_{\mathrm{stop}} - 1) = 3(m - r - 2)$ gates**.
   - $p = p_{\mathrm{stop}}$: $(0, 0), (1, 0) \mapsto q_p$, $(0, 1) \mapsto q_p \oplus \mathrm{seen}[p]$, $(1, 1) \mapsto \neg q_p$ (NOT feeding read addresses directly): **$2$ gates**.
   - $p_{\mathrm{stop}} < p \le m - 1$: $q_p$ if $p - 1 \notin E$, $\neg q_p$ if $p - 1 \in E$ (NOT feeding read addresses directly): **$m - 1 - p_{\mathrm{stop}} = r$ gates**.

Total: $(m - r - 2) + 3(m - r - 2) + 2 + r = 4 m - 3 r - 6$ gates (all live, zero merges). On any execution with $\mathrm{seen}[p_{\mathrm{stop}}] = 1$, all $R$ addresses are pairwise distinct (Kind-4 compliant, $B_j = R$, $U_j = w R$).

**Whole-range DS-aware non-removability of $\mathsf{Answer}_j$ (all $7 \le D \le (m - 1) / 2$).** Every gate is essential on non-zero ball blocks $|q \oplus 1_{\phi(E)}| \ge D = 2r + 1$:
- For every $2 \le p \le p_{\mathrm{stop}} = m - r - 1$, $\mathrm{seen}[p]$ is distinguished from $\mathrm{seen}[p - 1]$ on $q = e_{p - 1} \oplus \sum_{u = p + 1}^{m - 1} e_u$ (weight $1 + (m - 1 - p) \ge r + 1$; flipping $E$ of size $r$ containing $p - 1$ and $r - 1$ other zero bits of $q$ yields ball weight $\ge 2r + 1 = D$, non-zero in $DS_j$), and from $q_{p - 1}$ on $q = e_0 \oplus \sum_{u = p + 1}^{m - 1} e_u$ (same weight $\ge r + 1$, ball weight $\ge D$).
- For every $1 \le p < p_{\mathrm{stop}}$, all four pairs $(q_p, \mathrm{seen}[p]) \in \{0, 1\}^2$ occur on queries whose ball addresses achieve weight $\ge D$:
  - $(0, 0)$: $q = \sum_{u = p + 1}^{m - 1} e_u$ (weight $m - 1 - p \ge r + 1$ since $p \le m - r - 2$; flipping $r$ zero bits including $p$ yields ball weight $\ge 2r + 1 = D$);
  - $(1, 0)$: $q = e_p \oplus \sum_{u = p + 1}^{m - 1} e_u$ (weight $\ge r + 2$; flipping $r$ zero bits in $\{0..p-1\}$ yields ball weight $\ge 2r + 2 > D$);
  - $(0, 1)$ and $(1, 1)$: $q = 1^m \oplus e_p$ and $q = 1^m$ (weight $\ge m - 1 \ge D + r$, so every ball address has weight $\ge D$).
  Hence the three gates $(1, 0), (0, 1), (1, 1)$ realize distinct non-degenerate functions of $(q_p, \mathrm{seen}[p])$ on non-zero ball blocks.
- At $p = p_{\mathrm{stop}}$, $(0, 1) = q_p \oplus \mathrm{seen}[p]$ is distinguished from $\neg q_p$ on $q = \sum_{u = p_{\mathrm{stop}}}^{m - 1} e_u$ (weight $r + 1$, flipping $r$ zero bits including $p_{\mathrm{stop}} - 1$ yields ball weight $2r + 1 = D$); and every direct-address NOT gate $\neg q_p$ ($p \ge p_{\mathrm{stop}}$) flips an active address bit on $q = 1^m$.
In addition, `costs.py`'s `small_case_test()` executes an in-sandbox strict exhaustive DS-aware single-gate replacement scan (checking all `{0, 1, a, ~a, b, ~b}` including semantic equality) over all $2^{15} = 32{,}768$ queries of `build_answer(15, 7)`, confirming `answer_15_7_ds_aware_removable = 0`.

### 4.3 Query: $G_Q = Q_{\mathrm{unrank}}(m, D) + m$ (Deterministic `E + M` Binary Colex Unranker)
$\mathsf{Query}$ decomposes into a deterministic procedure-defined binary colex unranker `build_unrank_plain(m, D)` (exact gate count $Q_{\mathrm{unrank}}(m, D)$, taking **only** the rank $s_{\mathrm{in}} \in [0, M)$ with zero coin inputs) followed by a closed-form coin-masking layer of $m$ XOR gates.

**Deterministic circuit `build_unrank_plain(m, D)` (no coin inputs).** Input is rank $s_{\mathrm{in}} \in [0, C(m, D))$ ($b = \lceil \log_2 C(m, D) \rceil$ wires); output is $v = 1_S \in \{0, 1\}^m$. Uses ONLY verbatim exempt reference circuits $E$ (`add_constant`) and $M$ (`build_mux_tree`, $M(2, \cdot)$) plus elementary 1-hot state transitions:
1. *Top step ($p = m - 1$):* Invoke $E(2^b, C(m - 1, D))$ on $s_{\mathrm{in}}$ to get $(\mathrm{diff}_{\mathrm{top}}, v_{m - 1})$ with $v_{m - 1} = [s_{\mathrm{in}} \ge C(m - 1, D)]$. Set $b_{\mathrm{next}} = \lceil \log_2 \max(C(m - 1, D), C(m - 1, D - 1)) \rceil$ and $r_{\mathrm{top}} = \min(b_{\mathrm{next}}, \lceil \log_2 C(m - 1, D - 1) \rceil)$, initialize $s = s_{\mathrm{in}}[:b_{\mathrm{next}}]$, and overwrite $s[:r_{\mathrm{top}}]$ via $M(2, r_{\mathrm{top}})$ with selector $v_{m - 1}$ on $(s[:r_{\mathrm{top}}], \mathrm{diff}_{\mathrm{top}}[:r_{\mathrm{top}}])$. Set $\tau = \{D: (v_{m - 1}, 1),\, D - 1: (v_{m - 1}, 0)\}$.
2. *Main loop ($p = m - 2$ down to $0$):* For each active $t \in \mathrm{dom}(\tau)$:
   - If $t = p + 1$ (forced take): $\mathrm{take}_t = \tau_t$ ($0$ gates).
   - If $t \le p$: let $w_t = \lceil \log_2 C(p + 1, t) \rceil$ and invoke $E(2^{w_t}, C(p, t))$ on $s[:w_t]$ to obtain $(\mathrm{diff}_t, \mathrm{ge}_t)$. At the top step $(p = m - 2, t = D)$, let $[l_{v_1}, h_{v_1}]$ be the exact closed interval of integer values taken by $s[:w_D]$ when $v_{m - 1} = 1$ (computed over $s_{\mathrm{in}} \in [C(m - 1, D), C(m, D))$ where low $r_{\mathrm{top}}$ bits hold $s_{\mathrm{in}} - C(m - 1, D)$ and high $w_D - r_{\mathrm{top}}$ bits retain $s_{\mathrm{in}}[r_{\mathrm{top}}..w_D - 1]$):
     - if $p = m - 2, t = D$ and $h_{v_1} < C(m - 2, D)$ (`top_D_take_unguarded`), then $v_{m - 1} = 1 \implies \mathrm{ge}_D = 0$, so set $\mathrm{take}_D = \mathrm{ge}_D$ (omitting the redundant $\neg v_{m - 1}$ guard); else set $\mathrm{take}_t = \tau_t \wedge \mathrm{ge}_t$;
     - if $p > 0$: if $p = m - 2, t = D$ and $l_{v_1} \ge C(m - 2, D)$ (`top_D_stay_unguarded`), then $v_{m - 1} = 1 \implies \mathrm{ge}_D = 1$, so set $\mathrm{stay}_D = (\mathrm{ge}_D, 1)$ (i.e. $\neg\mathrm{ge}_D$, omitting the redundant $\neg v_{m - 1}$ guard); else set $\mathrm{stay}_t = \tau_t \wedge \neg\mathrm{ge}_t$ (absorbing any literal negation into a single 2-input gate).
   - Output $v_p = \bigvee_{t \in \mathrm{dom}(\tau)} \mathrm{take}_t$. If $p = 0$, stop.
   - Update next states $t \in \{1, \dots, \min(D, p)\}$: $\tau'_t = \mathrm{stay}_t \vee \mathrm{take}_{t + 1}$ (direct wire if one term).
   - Set $b_{\mathrm{next}} = \lceil \log_2 \max_{t \in \mathrm{dom}(\tau')} C(p, t) \rceil$, $\mathrm{cur\_s} = s[:b_{\mathrm{next}}]$, and for each active $t$ with $2 \le t \le p$ and $r_t = \min(b_{\mathrm{next}}, \lceil \log_2 C(p, t - 1) \rceil) > 0$, invoke $M(2, r_t)$ with selector $\mathrm{take}_t$ on $(\mathrm{cur\_s}[:r_t], \mathrm{diff}_t[:r_t])$. Set $s \leftarrow \mathrm{cur\_s}, \tau \leftarrow \tau'$.

**Closed-form coin-masking layer ($+ m$ XOR gates):** Output $q_1 = z$ (pure wiring, $0$ gates) and $q_{2, p} = z_p \oplus v_p$ for $p \in [m]$ ($m$ XOR gates). Each XOR consumes a distinct fresh coin wire $z_p$ appearing nowhere in `build_unrank_plain` or any other XOR gate, so all $m$ gates are pairwise distinct, cannot structurally merge with `build_unrank_plain`, are live, and are individually irredundant. Thus $G_Q = Q_{\mathrm{unrank}}(m, D) + m$ identically.

**Lemma 4 (Whole-range exactness of `build_unrank_plain` for all odd $D$ with $7 \le D \le (m - 1) / 2$).** By downward induction on $p = m - 1, \dots, 0$, for every rank $s_{\mathrm{in}} \in [0, C(m, D))$ naming $S$, let $t^*(p) = |S \cap [p + 1]|$ and $r^*(p) \in [0, C(p + 1, t^*(p)))$ be the colex residual entering step $p$: (1) $\tau_t = \mathbf{1}[t^*(p) = t]$ for all $t \in \mathrm{dom}(\tau)$, and (2) if $t^*(p) \ge 1$ then $s[:w_{t^*(p)}] = r^*(p)$ (and whenever $r_{\mathrm{top}} = b_{\mathrm{next}}$, all $b_{\mathrm{next}} = w_D$ bits of $s$ hold $r^*(m - 2)$).

*Proof.* Base ($p = m - 1$): $E(2^b, C(m - 1, D))$ sets $v_{m - 1} = [s_{\mathrm{in}} \ge C(m - 1, D)] = \mathbf{1}[m - 1 \in S]$. Since $D \le (m - 1)/2$, $C(m - 1, D) \ge C(m - 1, D - 1)$, so $b_{\mathrm{next}} = \lceil \log_2 C(m - 1, D) \rceil = w_D$ and $r_{\mathrm{top}} = \lceil \log_2 C(m - 1, D - 1) \rceil = w_{D - 1} \le b_{\mathrm{next}}$. If $v_{m - 1} = 0$, $s_{\mathrm{in}} < C(m - 1, D) \le 2^{b_{\mathrm{next}}}$ is left unchanged by $M(2, r_{\mathrm{top}})$, so $s[:w_D] = s_{\mathrm{in}} = r^*(m - 2)$. If $v_{m - 1} = 1$, $s_{\mathrm{in}} - C(m - 1, D) \in [0, C(m - 1, D - 1)) \subseteq [0, 2^{r_{\mathrm{top}}})$, so $M(2, r_{\mathrm{top}})$ sets $s[:w_{D - 1}] = \mathrm{diff}_{\mathrm{top}}[:r_{\mathrm{top}}] = r^*(m - 2)$ while leaving $s[r_{\mathrm{top}}..w_D - 1] = s_{\mathrm{in}}[r_{\mathrm{top}}..w_D - 1]$; thus $s[:w_D] \in [l_{v_1}, h_{v_1}]$ identically. Inductive step ($p \to p - 1$): by (1), at most one $\tau_t = 1$ (uniquely $t = t^*(p)$ if $t^*(p) \ge 1$). At $(p = m - 2, t = D)$, if $h_{v_1} < C(m - 2, D)$, then $v_{m - 1} = 1 \implies s[:w_D] < C(m - 2, D) \implies \mathrm{ge}_D = 0$, so $\mathrm{ge}_D = \tau_D \wedge \mathrm{ge}_D$; likewise if $l_{v_1} \ge C(m - 2, D)$, then $v_{m - 1} = 1 \implies \mathrm{ge}_D = 1 \implies \neg\mathrm{ge}_D = 0$, so $\neg\mathrm{ge}_D = \tau_D \wedge \neg\mathrm{ge}_D$. Hence for every $t \in \mathrm{dom}(\tau)$, $\mathrm{take}_t = \mathbf{1}[t^* = t \wedge p \in S]$, $\mathrm{stay}_t = \mathbf{1}[t^* = t \wedge p \notin S]$ (for $p > 0$), $v_p = \mathbf{1}[p \in S]$, and $\tau'_t = \mathbf{1}[t^*(p - 1) = t]$. When $p \notin S$ (or $t^* = p + 1$, where $r^*(p) = r^*(p - 1) = 0$), all $M(2, \cdot)$ selectors are $0$ and $s$ is preserved; when $p \in S$ and $2 \le t^* \le p$, uniquely $\mathrm{take}_{t^*} = 1$, so $M(2, r_{t^*})$ writes $r^*(p) - C(p, t^*) = r^*(p - 1)$ into $s[:w_{t^* - 1}]$. $\square$

**Exact $Q_{\mathrm{unrank}}(m, D)$ and $G_Q = Q_{\mathrm{unrank}}(m, D) + m$ values for the 2 emitted native points:**
`(31, 7): 6,361 + 31 = 6,392`, `(32, 9): 9,413 + 32 = 9,445`.

**Whole-range non-removability of `build_unrank_plain`:** Every non-exempt gate is a 1-hot state transition (`take_t`, `stay_t`, `next_tau_t`, or output `v_p` OR). Because $m \ge 2D + 1$ implies $m - D \ge D + 1 \ge 8$, every step $(p, t)$ has valid ranks taking all relevant combinations of $(\tau_t, \mathrm{ge}_t)$ (including $p' = 8$ for $t = 1$ at $p = 4$), and both top-step guard-omission cases at $p = m - 2, t = D$ are explicitly omitted whenever $h_{v_1} < C(m - 2, D)$ (`top_D_take_unguarded`) or $l_{v_1} \ge C(m - 2, D)$ (`top_D_stay_unguarded`). In addition, `costs.py`'s `small_case_test()` executes in-sandbox strict single-gate ODC scans (checking all `{0, 1, a, ~a, b, ~b}` including semantic equality, exempting only verbatim $E$ and $M$ subcircuits) exhaustively over all $6{,}435$ valid ranks of `(15, 7)` and over $2{,}048$ state-stratified ranks (covering every reachable $(p, t)$ transition) of headline `(31, 7)` and `(32, 9)`, confirming `0` removable non-exempt gates on all three.

### 4.4 Reconstruction: $G_R = G_{\mathrm{coeff}}(m, D) + w \cdot (4 R - 1) + 3(w - 1)$

Client state supplies $(v_0, \dots, v_{m - 1})$, $(q_{1, 0}, \dots, q_{1, m - 1})$, $(q_{2, 0}, \dots, q_{2, m - 1})$, and copy index $c \in [w]$. Recall $n' = m - 1$, $p_{\mathrm{stop}} = m - r - 1$, $p_\alpha = m - r - 2$, $t_{qt} = m - r - 3$.

**Part 1: DS-exact coefficient subcircuit (`build_reconstruct_coeff`, exact count $G_{\mathrm{coeff}}(m, D)$).**
- *Shared across both servers ($4 m - 4$ gates):*
  - $q_{1, \mathrm{par}} = \bigoplus_{p=0}^{m - 1} q_{1, p}$ via `xor_tree_interleaved`: $m - 1$ XOR gates.
  - $\beta = v_0 \oplus \bigoplus_{p=1}^{m - 1} (q_{1, p} \vee v_p)$ via `xor_tree_interleaved`: $(m - 1) + (m - 1) = 2 m - 2$ gates.
  - Adjacent differences $dv_t = v_t \oplus v_{t + 1}$ for $t \in [p_{\mathrm{stop}}]$: $p_{\mathrm{stop}}$ XOR gates.
  - Shared tail masked queries $\mathrm{snq}_t = \neg v_{t + 1} \wedge q_{1, t + 1}$ for $t \in \{p_{\mathrm{stop}}, \dots, n' - 1\}$ (identical to $\neg v_{t + 1} \wedge q_{2, t + 1}$ since $q_{2, u} = q_{1, u} \oplus v_u$): $n' - p_{\mathrm{stop}} = r$ gates.
  Sum of shared gates: $(m - 1) + (2 m - 2) + (m - r - 1) + r = 4 m - 4$.
- *Per server $j \in \{1, 2\}$ (with $q = q_j$):*
  1. Prefix ORs $\mathrm{seen}[1] = q_0$, $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ for $p = 2, \dots, p_{\mathrm{stop}}$: $p_{\mathrm{stop}} - 1 = m - r - 2$ gates.
  2. Pivot membership $\alpha = (q_0 \wedge v_0) \vee \bigvee_{p=1}^{p_\alpha - 1} ((q_p \wedge \neg\mathrm{seen}[p]) \wedge v_p)$ (stopping at $p < p_\alpha$ by Lemma 3(3B)): $3 p_\alpha - 2 = 3 m - 3 r - 8$ gates.
  3. Compressed vectors $\tilde{v}_t = v_t \oplus (\mathrm{seen}[t + 1] \wedge dv_t)$ for $t < p_{\mathrm{stop}}$ and $v_{t + 1}$ for $t \ge p_{\mathrm{stop}}$ ($2 p_{\mathrm{stop}} = 2 m - 2 r - 2$ gates); $\tilde{q}_t = \mathrm{seen}[t + 1] \wedge q_{t + 1}$ for $t < t_{qt}$ and $q_{t + 1}$ for $t \ge t_{qt}$ ($t_{qt} = m - r - 3$ gates).
  4. Global interior wire $\gamma = \neg\alpha \vee \beta$ (`0b1011`): $1$ gate.
  5. Subset DP over $E \subseteq [n']$, $1 \le |E| \le r$:
     - $|E| = 1$: $\pi_{\{t\}} = \tilde{v}_t$, $\sigma_{\{t\}} = \tilde{q}_t$, $\hat{\psi}_{\{t\}} = \alpha \wedge (\neg\tilde{v}_t \wedge \tilde{q}_t)$ using $\mathrm{snq}_t$ for $t \ge p_{\mathrm{stop}}$: $2 p_{\mathrm{stop}} + (n' - p_{\mathrm{stop}}) = n' + p_{\mathrm{stop}} = 2 m - r - 2$ gates.
     (Linear subtotal: $(m - r - 2) + (3 m - 3 r - 8) + (2 m - 2 r - 2) + (m - r - 3) + 1 + (2 m - r - 2) = 9 m - 8 r - 16 = L_{\mathrm{lin}}$.)
     - $2 \le |E| \le r$ ($E = E_0 \cup \{t\}, t = \max E$): $\pi_E = \pi_{E_0} \wedge \tilde{v}_t$ (1 gate) and $\hat{\psi}_E = (\hat{\psi}_{E_0} \wedge \tilde{v}_t) \oplus (\pi_{E_0} \wedge \hat{\psi}_{\{t\}})$ (3 gates) for all $E \subseteq [n']$ ($4 \sum_{s=2}^{r} C(n', s)$ gates); and $\sigma_E = \sigma_{E_0} \oplus \tilde{q}_t$ (1 gate) only when $t < \mathrm{sig\_limit}(s) := n' - \max(0, r - 1 - s)$ ($\sum_{s=2}^{r} C(n' - \max(0, r - 1 - s), s)$ gates).
  6. Coefficients ($r \ge 3$): $c_j(\emptyset) = \gamma$ ($0$ gates); $1 \le |E| \le r - 2$: $(\pi_E \wedge \gamma) \oplus \hat{\psi}_E$ ($2 \sum_{s=1}^{r - 2} C(n', s)$); $|E| = r - 1$: $(\pi_E \wedge (\neg\alpha \vee (\sigma_E \oplus q_{1, \mathrm{par}} \oplus \mathrm{flip}_0))) \oplus \hat{\psi}_E$ ($4\, C(n', r - 1)$); $|E| = r$: $(\pi_E \wedge \neg(\alpha \wedge \sigma_E)) \oplus \hat{\psi}_E$ ($3\, C(n', r)$).

**Lemma 5 (Whole-range live-cone exactness and exact structural merge count of `build_reconstruct_coeff`).** For every integer $m$ and odd $D$ with $7 \le D \le m / 2$ ($r = (D - 1)/2 \ge 3$, $m \ge 4r + 2$):
1. *(Zero dead gates):* Every non-input gate allocated by `build_reconstruct_coeff(m, D)` lies in the live cone of `outs_per_server`: $q_{1, \mathrm{par}}$ feeds `par_e` at $|E| = r - 1$; $\beta$ and $\alpha$ feed $\gamma = c_j(\emptyset)$; each $dv_t$ ($t < p_{\mathrm{stop}}$), $\mathrm{seen}[p]$ ($2 \le p \le p_{\mathrm{stop}}$), $\tilde{v}_t$ ($t < p_{\mathrm{stop}}$), $\tilde{q}_t$ ($t < t_{qt}$), and $\mathrm{snq}_t$ ($t \ge p_{\mathrm{stop}}$) feeds $c_j(\{t\})$ (since $1 \le r - 2$); every $\pi_E$ and $\hat{\psi}_E$ ($1 \le |E| \le r$) directly feeds $c_j(E)$; every created $\sigma_E$ ($2 \le s \le r$, $E \subseteq [\mathrm{sig\_limit}(s)]$) either directly feeds $c_j(E)$ (for $s \in \{r - 1, r\}$) or extends by appending $n' - (r - 1 - s), \dots, n' - 1$ through created $\sigma$ gates to a set $E'$ of size $r - 1$ feeding $c_j(E')$ (and conversely every proper prefix of every size-$(r - 1)$ or size-$r$ set satisfies $\max E < \mathrm{sig\_limit}(|E|)$).
2. *(Exact structural merges):* Under canonical structural memoization, no gate collapses and the **only** structural merges across the entire circuit are the $\sum_{s=2}^{r} C(r, s) = 2^r - 1 - r$ tail conjunctions $\pi_E$ with $E \subseteq \{p_{\mathrm{stop}}, \dots, n' - 1\}$ ($|E| \ge 2$) shared between servers $1$ and $2$:
   - Within server $j$, $\tilde{v}_t$ and $\tilde{q}_t$ have pairwise distinct wire IDs, so $\pi_E, \hat{\psi}_E, \sigma_E$ uniquely encode the sorted tuple $E$.
   - No node of $q_{1, \mathrm{par}}$ (`xor_tree_interleaved(q1)`) merges with any $\sigma_E$: every level-0 pair uses $q_{1, \ell}$ with $\ell \le \lfloor (m - 2)/2 \rfloor$ and an odd middle leaf is $q_{1, \lfloor (m - 1)/2 \rfloor}$; since $m \ge 4r + 2$, $\lfloor (m - 1)/2 \rfloor \le 2r + \lfloor (m - 4r - 2)/2 \rfloor < m - r - 2 = t_{qt} + 1$ (indeed $(m - r - 2) - (m - 1)/2 = m/2 - r - 3/2 \ge (2r + 1) - r - 3/2 = r - 1/2 > 0$ for all $r \ge 3$), whereas raw inputs $q_{1, u}$ appear as $\tilde{q}_{u - 1}$ only for $u \ge t_{qt} + 1 = m - r - 2$.
   - Across servers $1$ and $2$, $q_1$ and $q_2$ are disjoint, so only the $n' - p_{\mathrm{stop}} = r$ tail wires $\tilde{v}_{j, t} = v_{t + 1}$ ($t \in \{p_{\mathrm{stop}}, \dots, n' - 1\}$) coincide, yielding $\pi_{1, E} = \pi_{2, E}$ iff $E \subseteq \{p_{\mathrm{stop}}, \dots, n' - 1\}$ ($|E| \ge 2$, exact count $2^r - 1 - r$). No other gate class shares operand signatures.
Hence `c.size(outs_per_server[0] + outs_per_server[1])` equals total allocated non-input gates and equals $G_{\mathrm{coeff}}(m, D)$ identically for all odd $D$ with $7 \le D \le m / 2$. $\square$

**Whole-range DS-aware non-removability of `build_reconstruct_coeff` under coupled inputs $q_2 = q_1 \oplus v$ (all $7 \le D \le (m - 1) / 2$).** On valid executions $(v, q_1, q_2 = q_1 \oplus v)$: $q_{1, \mathrm{par}}$ depends on all $m$ independent coin bits $q_{1, p}$ (observed at $|E| = r - 1$ with $\alpha = 1, \pi_E = 1$); every leaf $q_{1, p} \vee v_p$ ($p \ge 1$) and XOR node of $\beta$ is essential at $v_0 = q_{1, 0} = 1$ (where $p_1^* = 0, \alpha_1 = 1$ exposes $\gamma_1 = \beta$ directly at $c_1(\emptyset)$ on high-weight $q_1$); each $dv_t$ ($t < p_{\mathrm{stop}}$) and $\mathrm{snq}_t$ ($t \ge p_{\mathrm{stop}}$) is observed at $c_j(\{t\})$; each $\mathrm{seen}[p]$ ($2 \le p \le p_{\mathrm{stop}}$) is essential for $\tilde{v}_{p - 1}$ on the boundary witness $q_j = e_{p - 1} \oplus \sum_{u = p + 1}^{m - 1} e_u$ (weight $\ge r + 1$, reaching $|q_j \oplus 1_{\phi(E)}| \ge 2r + 1 = D$); each $\alpha$-term for $p < p_\alpha$ is essential on $q_j = \sum_{u = p}^{m - 1} e_u$ (weight $\ge r + 3$, observing $\gamma_j$ at $|E| = r - 2$); each $\tilde{q}_t$ ($t < t_{qt}$) is distinguished from $q_{t + 1}$ at $p^* = t + 1 < p_\alpha$; and every subset DP and output gate is non-constant and non-degenerate on high-weight queries $|q_1|, |q_2| \ge D + r$. In addition, `costs.py`'s `small_case_test()` executes an in-sandbox strict single-gate replacement scan on `build_reconstruct_coeff(15, 7)` directly evaluating the **actual database-dependent final protocol output bit** $\bigoplus_{j, E} c_j(E) \cdot DS_j[\mathrm{addr}_j(E)]$ over $64$ independent real preprocessed databases across $3{,}300$ stratified and critical-boundary valid coupled executions $(v, q_1, q_2 = q_1 \oplus v)$ (never skipping semantic constant/equivalent-wire replacements), confirming `reconstruct_15_7_protocol_output_removable = 0`.

**Part 2: Block accumulation and bit selection.** Masking and XORing all $2R$ returned $w$-bit blocks uses $w(4 R - 1)$ gates; selecting bit $c \in [w]$ via reference circuit $M(w, 1)$ uses $3(w - 1)$ gates. Total: $G_R = G_{\mathrm{coeff}}(m, D) + w(4 R - 1) + 3(w - 1)$.

---

## 5. Exact evaluation at $n = 10^{12}$ (headline direct sum `1 * b31D7 + 1 * b32D9`)

Combining $a = 1$ copy of native point `b31D7` ($m = 31, D = 7, r = 3$) and $b = 1$ copy of `b32D9` ($m = 32, D = 9, r = 4$) via the standard `direct_sum` conversion (`rules.md` §5.3):
- **`b31D7`:** $n_0 = 32768 \cdot 2{,}629{,}575 = 86{,}165{,}913{,}600$, $S = 70{,}368{,}744{,}177{,}664$, $R = B = V(30, 3) = 4{,}526$, $U = 148{,}307{,}968$, $G_A = 109$, $G_P = 32768 \cdot 15{,}007{,}379{,}968 = 491{,}761{,}826{,}791{,}424$, $C_q = 31$, $C_a = 148{,}307{,}968$, $G_Q = 6{,}361 + 31 = 6{,}392$, $G_R = 73{,}504 + 32768 \cdot (4 \cdot 4{,}526 - 1) + 98{,}301 = 593{,}370{,}909$.
- **`b32D9`:** $n_0 = 32768 \cdot 28{,}048{,}800 = 919{,}103{,}078{,}400$, $S = 140{,}737{,}488{,}355{,}328$, $R = B = V(31, 4) = 36{,}457$, $U = 1{,}194{,}622{,}976$, $G_A = 110$, $G_P = 32768 \cdot 38{,}266{,}967{,}907 = 1{,}253{,}932{,}004{,}376{,}576$, $C_q = 32$, $C_a = 1{,}194{,}622{,}976$, $G_Q = 9{,}413 + 32 = 9{,}445$, $G_R = 591{,}517 + 32768 \cdot (4 \cdot 36{,}457 - 1) + 98{,}301 = 4{,}779{,}148{,}954$.
- **Direct sum `1 * b31D7 + 1 * b32D9` at $n = 10^{12}$:**
  - Coverage: $86{,}165{,}913{,}600 + 919{,}103{,}078{,}400 = 1{,}005{,}268{,}992{,}000 \ge 10^{12}$.
  - **$W = 32768 \cdot (4{,}526 + 36{,}457) + (109 + 110) = 1{,}342{,}931{,}163$** ($-12.7\%$ vs. starter `m33D9`, inside $S \le 256n$).
  - **$S = 70{,}368{,}744{,}177{,}664 + 140{,}737{,}488{,}355{,}328 = 211{,}106{,}232{,}532{,}992 \approx 211.11\, n \le 256\, n$** ($-25.0\%$ vs. `w32D9` and starter `m33D9`).
  - **$C = (31 + 32) + (148{,}307{,}968 + 1{,}194{,}622{,}976) = 1{,}342{,}931{,}007$**.
  - **$L = 5{,}372{,}536{,}064$** (exact `direct_sum` client work: $G_Q(X) + G_Q(Y) + D/E$ index routing + $G_R(X) + G_R(Y) + 3$).
  - **$P = 211{,}106{,}232{,}532{,}992 + 491{,}761{,}826{,}791{,}424 + 1{,}253{,}932{,}004{,}376{,}576 = 1{,}956{,}800{,}063{,}700{,}992$** ($-30.1\%$ vs. starter `m33D9`, $-26.4\%$ vs. `w32D9`).

---

## 6. Native points, direct-sum nomination, and verification (`rules.md` §8.5)

`costs.py` emits the two headline native points `b31D7` and `b32D9` together with the single nominated automatic direct sum `{n: 10^12, X: "b31D7", a: 1, Y: "b32D9", b: 1}` (`direct_sums()` and `mode == "size"` JSON output).

`costs.small_case_test()` (together with `_odc_audit()` in `costs.py`) runs in ~20 s inside the sandbox and verifies:
1. 100% exhaustive evaluation of `build_unrank_plain(m, D)` on **every** valid input $s_{\mathrm{in}} \in [0, C(m, D))$ across `SMALL_CASES = [(15, 7), (16, 7), (18, 7), (19, 7)]` ($100{,}087$ distinct valid ranks), asserting 100% branch coverage (`14/14` branches including `top_range_split`, `top_D_take_unguarded`, and `top_D_stay_unguarded`, 0 uncovered) against `PARAMS = [(31, 7), (32, 9)]`.
2. Full end-to-end PIR retrieval on built `Preprocess + Unrank + Coin-Mask + Answer + Reconstruct` circuits at `(15, 7)` over 64 databases, plus `c.size(outs) == allocated == formula` assertions for `Answer` and `Reconstruct` at $r = 3, 4$ on `(15, 7), (16, 7), (19, 9)`.
3. In-sandbox strict single-gate ODC non-removability audits (flagging any semantic constant, equivalent-wire, or output-preserving replacement) reported directly in `small_case_test` JSON output: exhaustive over all $6{,}435$ ranks of `build_unrank_plain(15, 7)` (0 non-exempt removable), over $2{,}048$ state-stratified ranks of headline `(31, 7)` and `(32, 9)` (0 non-exempt removable on both), exhaustive DS-aware over all $32{,}768$ queries of `build_answer(15, 7)` (0 removable), and actual 64-database final-protocol-output scan over $3{,}300$ stratified and boundary valid coupled executions $(v, q_1, q_2 = q_1 \oplus v)$ of `build_reconstruct_coeff(15, 7)` (0 removable).
4. Boundary and pseudorandom spot-checks across both listed `PARAMS`.

---

## 7. Relation to published work

- **Prior work.** Builds on the binary two-server finite-difference PIR framework of Henzinger and Ragavan (EUROCRYPT 2026; ePrint 2025/2008) and our prior accepted plain binary $p^*$ submission (`1c3c1b5d-c969-439f-9845-593db5fb8bb6`, `3 * b26D9 + 1 * b28D11` for $S \le 16n$).
- **What is new here.** Exercises both exact top-step $v_{m - 1} = 1$ unranker guard omissions (`top_D_take_unguarded` on `b31D7` and `top_D_stay_unguarded` on `b32D9`, both exhaustively verified on `(19, 7)` and `(18, 7)`) and nominates the $S \le 256n$ direct sum **`1 * b31D7 + 1 * b32D9`**, achieving **$W = 1{,}342{,}931{,}163$** at **$S = 211.11\,n \le 256\,n$** and strictly dominating the starter `m33D9` on all 5 objectives (`-12.7% W/C/L`, `-25.0% S`, `-30.1% P`).
