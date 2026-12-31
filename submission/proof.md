# Compact-Storage Binary Finite-Difference PIR with $p^*$ Euler-Parity Elimination and 3-Way Trie-EM Ranker (4 KiB Records)

Exact concrete costs under `rules.md` (revision 6.4), block size $w = 32768$ (4 KiB), for database size $n = 10^{12}$ bits.

Notation: $w = 32768 = 2^{15}$. $C(a, b) = \binom{a}{b}$ ($0$ if $b < 0$ or $b > a$). $V(m, r) = \sum_{s=0}^{r} C(m, s)$ ($0$ if $r < 0$). $V_{\ge d}(p) := \sum_{k=d}^{p} C(p, k)$ for $1 \le d \le p$, $V_{\ge d}(p) := 2^p$ for $d \le 0$, and $V_{\ge d}(p) := 0$ for $d > p$. $[m] = \{0, \dots, m - 1\}$. For $U \subseteq [m]$, $1_U \in \{0, 1\}^m$ is its indicator vector and $\mathrm{int}(y) = \sum_{p=0}^{m-1} y_p 2^p$. All bit arithmetic is over $\mathbb{F}_2$; $\oplus$ denotes XOR and $e_p$ denotes the $p$-th standard basis vector. For a positive integer $N$, $\mathrm{bw}(N) = \max(1, \lceil \log_2 N \rceil)$ and for $v \ge 0$, $\mathrm{bw}_{\max}(v) = \lfloor \log_2 v \rfloor + 1$ ($0$ if $v = 0$).

---

## 0. Main theorem

**Theorem.** Let $m, D, m_A, m_B, m_{\mathrm{lo}}$ be integers with $D \ge 7$ odd, $m \ge 2D$, $r = (D - 1) / 2 \ge 3$, $n' = m - 1$, $p_{\mathrm{stop}} = m - r - 1$, $p_\alpha = m - r - 2$, $m_A + m_B + m_{\mathrm{lo}} = m$, and
$$r + 2 \le m_A \le D - 1,\qquad 3 \le m_B \le D,\qquad 6 \le m_{\mathrm{lo}} \le p_{\mathrm{stop}},\qquad m_A + m_B \ge D,\qquad m_A + m_{\mathrm{lo}} \ge D + 1,\qquad m_B + m_{\mathrm{lo}} \ge D + 1.$$
Put $M = C(m, D)$, $V_{\ge D}(m) := V_{\ge D}(m, D) = \sum_{k=D}^{m} C(m, k)$, and $R = V(n', r)$. There is a two-server PIR protocol $(\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$ for databases of $n_0 = w \cdot M$ bits with **perfect correctness** ($\varepsilon_c = 0$) and **perfect one-server privacy** ($\varepsilon_p = 0$) whose exact per-server quantities (identical for $j \in \{1, 2\}$) and exact client gate counts are:

| Quantity | Exact expression (both servers $j \in \{1, 2\}$) |
|---|---|
| $n_0$ | $w \cdot C(m, D)$ |
| $S_j$ | $w \cdot V_{\ge D}(m, D)$ |
| $R_j$ | $V(n', r)$ |
| $B_j$ | $V(n', r)$ |
| $U_j$ | $w \cdot V(n', r)$ |
| $G_{A, j}$ | $G_A(m, D, m_A, m_B, m_{\mathrm{lo}})$ (deterministic 3-Way Trie-EM ranker `build_answer_compact`, §4.2) |
| $G_{P, j}$ | $w \cdot Z(m, D)$ |
| $C_{q, j}$, $C_{a, j}$ | $m$, $\; w \cdot V(n', r)$ |
| $G_Q$ | $Q_{\mathrm{unrank}}(m, D) + m$ (deterministic `build_unrank_plain` + $m$ coin XORs, §4.3) |
| $G_R$ | $G_{\mathrm{coeff}}(m, D) + w \cdot (4 R - 1) + 3(w - 1)$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

where
$$Z(m, D) = \sum_{p=0}^{m-1} \sum_{t=1}^{\min(D, m - p)} C(m - p - 1, t - 1)\,\big(2^p - V(p, D - t)\big),$$
and the exact reconstruction coefficient subcircuit count $G_{\mathrm{coeff}}(m, D)$ is
$$G_{\mathrm{coeff}}(m, D) = 4(m - 1) + 2\Big((9m - 8r - 15) + G_{\mathrm{qge}}(m, D) + G_{\mathrm{DP}}(m, D) + G_{\mathrm{out}}(m, D)\Big) - (2^r - 1 - r) - \Delta_{\mathrm{par}}(r),$$
with
- $G_{\mathrm{qge}}(m, D) = (6r + 1)m - 10r^2 - 6r - 1$ (exact closed-form live-cone gate count of the 0-NOT popcount threshold DP `build_popcount_thr_range` on $m$ inputs for threshold range $[D - r, D + r] = [r + 1, 3r + 1]$, §4.4),
- $G_{\mathrm{DP}}(m, D) = \sum_{s=2}^{r} \Big((2s + 2)\, C(n', s) + C\big(n' - \max(0, r - 1 - s),\, s\big)\Big)$,
- $G_{\mathrm{out}}(m, D) = 1 + \sum_{s=1}^{r - 2} (2s + 3)\, C(n', s) + (2r + 3)\, C(n', r - 1) + (2r + 4)\, C(n', r)$,
- $\Delta_{\mathrm{par}}(r) = \sum_{s=2}^{r} C\big(r - \max(0, r - 1 - s),\, s\big) + r$ (exact server-2 top-$r$ parity sharing for $E \subseteq \{p_{\mathrm{stop}}, \dots, n' - 1\}$).

At the nominated native point `c26D11` ($m = 26, D = 11, (m_A, m_B, m_{\mathrm{lo}}) = (10, 7, 9)$) under the `copies` conversion $4 \times \mathrm{c26D11}$ for $n = 10^{12}$ bits ($4 \cdot n_0 = 1{,}012{,}683{,}243{,}520 \ge 10^{12}$), the protocol achieves exact scores
$$(W, S, C, L, P) = (9{,}054{,}094{,}892,\; 7{,}358{,}197{,}530{,}624,\; 8{,}966{,}111{,}258,\; 35{,}878{,}987{,}728,\; 77{,}158{,}854{,}688{,}768),$$
fitting inside the $S \le 8n$ regime ($S / n = 7.3582$) and reducing $W$ by $26.96\%$, $S$ by $7.69\%$, $C$ by $27.67\%$, and $L$ by $27.65\%$ compared to the prior $S \le 8n$ record `5*b23D9 + 6*b25D11` ($W = 12{,}395{,}316{,}044$).

---

## 1. The protocol and compact data-structure layout

### 1.1 Monomial family and index mapping
Let $\mathcal{M} = \{S \subseteq [m] : |S| = D\}$ ($|\mathcal{M}| = M = C(m, D)$), ordered in colex order and assigned ranks $0, \dots, M - 1$. The database index $i \in [w \cdot M]$ splits by wiring ($w = 2^{15}$) into copy index $c = i \bmod w \in [w]$ (low 15 wires) and rank $s = \lfloor i / w \rfloor \in [M]$ (remaining $\lceil \log_2 M \rceil$ wires), naming $S \in \mathcal{M}$ with indicator $v = 1_S \in \{0, 1\}^m$.

### 1.2 Compact data-structure layout of $DS_j$
Split $x \in \{0, 1\}^{w M}$ into $w$ copies: copy $c \in [w]$ has one coefficient $a^c_T = x_{w \cdot \mathrm{rank}(T) + c}$ per $T \in \mathcal{M}$, defining the homogeneous degree-$D$ multilinear polynomial on $\{0, 1\}^m$:
$$f_c(y) = \bigoplus_{\substack{T \subseteq [m] \\ |T| = D}} a^c_T \prod_{p \in T} y_p.$$
Observe that $f_c(y) = 0$ identically on every database whenever $|y| < D$. Standard plain binary finite-difference PIR stores all $2^m$ blocks, wasting $V(m, D - 1)$ all-zero blocks (for $m = 26, D = 11$, $2^{26} = 67{,}108{,}864$ vs $V_{\ge 11}(26) = 56{,}138{,}592$, eliminating $16.35\%$ of storage — enough to pack $4$ copies of `c26D11` cleanly inside $S \le 8n$ at $S = 7.358n$, whereas $4 \times \mathrm{b26D11}$ requires $8.796n > 8n$!).

In our compact-storage protocol, both servers store identical data structures $DS_1 = DS_2 \in \{0, 1\}^{w \cdot V_{\ge D}(m, D)}$ containing **only** the $V_{\ge D}(m, D)$ non-zero blocks $\{y \in \{0, 1\}^m : |y| \ge D\}$, ordered by increasing integer value $\mathrm{int}(y) = \sum_{p=0}^{m-1} y_p 2^p$. For every $y \in \{0, 1\}^m$, define the zero-clamped combinatorial rank function
$$\mathrm{rank}_{\ge D}(y) := \sum_{\substack{p \in [m] \\ y_p = 1}} V_{\ge D - w_>(y, p)}(p), \qquad w_>(y, p) := \sum_{u = p + 1}^{m - 1} y_u.$$

**Lemma 1 (Universal Zero-Clamping In-Bounds Theorem & Exact Compact Ranking).** For every $m \ge D \ge 1$ and every $y \in \{0, 1\}^m$:
1. *(Exact ranking on support):* If $|y| \ge D$, then $\mathrm{rank}_{\ge D}(y) = \big|\{z \in \{0, 1\}^m : |z| \ge D \text{ and } \mathrm{int}(z) < \mathrm{int}(y)\}\big| \in [0, V_{\ge D}(m, D) - 1]$.
2. *(Universal in-bounds guarantee):* For **every** $y \in \{0, 1\}^m$ (including $|y| < D$),
   $$0 \le \mathrm{rank}_{\ge D}(y) \le V_{\ge D}(m, D) - 1.$$

*Proof.* Let $p_1 > p_2 > \dots > p_t$ be the indices where $y_p = 1$ ($t = |y|$), so $w_>(y, p_j) = j - 1$ and $\mathrm{rank}_{\ge D}(y) = \sum_{j=1}^{t} V_{\ge D - (j - 1)}(p_j)$. For each $j \in \{1, \dots, t\}$, define
$$S_j := \big\{z \in \{0, 1\}^m : |z| \ge D,\; z_u = y_u \text{ for all } u > p_j,\; z_{p_j} = 0\big\}.$$
Because $z$ agrees with $y$ above $p_j$ (contributing exactly $j - 1$ ones) and has $z_{p_j} = 0$, the condition $|z| \ge D$ holds iff the low $p_j$ bits $z_{0..p_j - 1}$ have Hamming weight $\ge D - (j - 1)$. Hence $|S_j| = V_{\ge D - (j - 1)}(p_j)$ identically (including $0$ whenever $D - (j - 1) > p_j$, and $2^{p_j}$ whenever $D - (j - 1) \le 0$).
- Every $z \in S_j$ has $p_j = \max\{p \in [m] : z_p \ne y_p\}$ (with $z_{p_j} = 0 < 1 = y_{p_j}$), so the sets $S_1, \dots, S_t$ are **pairwise disjoint** and satisfy $\bigsqcup_{j=1}^{t} S_j = \{z \in \{0, 1\}^m : |z| \ge D \text{ and } \mathrm{int}(z) < \mathrm{int}(y)\}$.
- This immediately proves (1) when $|y| \ge D$ (since $y$ itself lies in $\{z : |z| \ge D\}$ and is strictly larger than every $z \in \bigsqcup_j S_j$).
- For (2), every $z \in S_j$ has $z_{p_j} = 0$, so $1^m \notin \bigsqcup_{j=1}^{t} S_j$, while $1^m \in \{z : |z| \ge D\}$ (since $m \ge D$). Therefore
  $$0 \le \mathrm{rank}_{\ge D}(y) = \sum_{j=1}^{t} |S_j| = \left|\bigsqcup_{j=1}^{t} S_j\right| \le \big|\{z : |z| \ge D\} \setminus \{1^m\}\big| = V_{\ge D}(m, D) - 1. \quad \square$$

Lemma 1 is the key structural enabler of zero-overhead compact storage: the server ranker `Answer_compact` **never** needs any $|y| \ge D$ threshold test or address clamping/masking gates; evaluating $\mathrm{rank}_{\ge D}(y)$ directly is guaranteed in-bounds for all $2^m$ binary vectors $y$!

### 1.3 Protocol overview
1. **Preprocess.** Both servers compute $DS_j \in \{0, 1\}^{w \cdot V_{\ge D}(m, D)}$ by running the exact pruned subset zeta transform (§4.1) and emitting only the $V_{\ge D}(m, D)$ blocks with $|y| \ge D$ in $\mathrm{rank}_{\ge D}(y)$ order.
2. **Query.** On $(s, c)$ and uniform coins $z \in \{0, 1\}^m$, compute $v = 1_S$ (§4.3), send $q_1 = z$ (wiring) to server 1 and $q_2 = z \oplus v$ to server 2, and keep client state $(v, q_1, q_2, c)$.
3. **Answer.** On $q_j \in \{0, 1\}^m$, server $j$ computes the $R = V(n', r)$ shifted ball vectors $y_E$ (with DS-aware boundary simplification at $p \ge p_{\mathrm{stop}}$) and maps each $y_E$ directly to its compact storage index $\mathrm{addr}_E = \mathrm{rank}_{\ge D}(y_E) \in [0, V_{\ge D}(m, D))$ via the Pure 3-Way Trie-EM ranker (§4.2), reads those $R$ blocks from $DS_j$, and returns them as $a_j \in \{0, 1\}^{w R}$.
4. **Reconstruct.** The client computes the $2R$ exact masked $\mathbb{F}_2$ reconstruction coefficients $c_{\mathrm{eff}, j}(E) = c_j(E) \wedge \mathbf{1}[|q_j \oplus 1_{\phi_{p^*}(E)}| \ge D]$ (§4.4), masks and XORs all $2R$ returned blocks bitwise across $w$ bits, and selects bit $c$ using $M(w, 1)$.

---

## 2. Correctness ($\varepsilon_c = 0$)

Fix any database $x$, any index $(c, S)$ ($S \in \mathcal{M}$, $|S| = D$), and any coin string $z \in \{0, 1\}^m$. Put $q_1 = z$ and $q_2 = z \oplus 1_S$.

**Lemma 2 (Finite difference, odd-degree ball partition, and Euler-parity homogeneity).**
1. $\bigoplus_{U \subseteq S} f_c(z \oplus 1_U) = a^c_S$.
2. Defining $\Sigma_j := \bigoplus_{E \subseteq S,\, |E| \le r} f_c(q_j \oplus 1_E)$ for $j \in \{1, 2\}$, we have $\Sigma_1 \oplus \Sigma_2 = a^c_S$ (since $D = 2r + 1$ is odd, every $U \subseteq S$ satisfies exclusively $|U| \le r$ or $|S \setminus U| \le r$).
3. Because $f_c$ is homogeneous of odd degree $D$, for every $y \in \{0, 1\}^m$,
   $$\bigoplus_{p \in \mathrm{supp}(y)} f_c(y \oplus e_p) = \big((|y| - 1) \bmod 2\big) \cdot f_c(y).$$

*Proof.* Standard over $\mathbb{F}_2$ by linearity on monomials $g_T(y) = \prod_{u \in T} y_u$ of odd degree $|T| = D$: (1) if $p \in S \setminus T$, pairing $U$ with $U \triangle \{p\}$ cancels; if $S \subseteq T$, then $|S| = |T| = D$ forces $T = S$ and $\prod_{p \in S} ((z_p \oplus 0) \oplus (z_p \oplus 1)) = 1$. (2) $q_2 \oplus 1_E = z \oplus 1_{S \setminus E}$ partitions $2^S$ into $\{|U| \le r\}$ and $\{|U| \ge r + 1\}$. (3) If $T \not\subseteq \mathrm{supp}(y)$, both sides are $0$; if $T \subseteq \mathrm{supp}(y)$, then $g_T(y \oplus e_p) = 1$ iff $p \in \mathrm{supp}(y) \setminus T$, contributing $(|y| - D) \bmod 2 = (|y| - 1) \bmod 2$ since $D$ is odd. $\square$

**Lemma 3 (Exact single-coordinate $p^*$ elimination, DS-aware cutoffs, and compact-storage masking).** Fix server $j \in \{1, 2\}$ with query $q = q_j \in \{0, 1\}^m$. Let $p^* := \min\{p \in [m] : q_p = 1\}$ if $q \ne 0^m$, and $p^* := m - 1$ if $q = 0^m$. Define $\phi_{p^*} : [n'] \to [m] \setminus \{p^*\}$ by $\phi_{p^*}(t) = t$ for $t < p^*$ and $t + 1$ for $t \ge p^*$. Set $\alpha := v_{p^*}$, $q_{\mathrm{par}} := |q| \bmod 2$, and $\beta := \bigoplus_{p=0}^{m-1} (q_p \vee v_p)$.

1. *Exact $p^*$ elimination:* Applying Lemma 2(3) to $y = q \oplus 1_{E'}$ for every $E = E' \cup \{p^*\} \subseteq [m]$ with $|E| \le r$ expresses $\Sigma_j = \bigoplus_{E \subseteq [n'],\, |E| \le r} c_j(E) \cdot f_c(q \oplus 1_{\phi_{p^*}(E)})$, where for $F = \phi_{p^*}(E)$ ($|E| = s \le r$):
   - $|F \setminus S| \ge 2 \implies c_j(E) = 0$;
   - $F \setminus S = \{p_0\} \implies c_j(E) = \alpha \wedge q_{p_0}$;
   - $F \subseteq S$: $c_j(E) = 1$ if $\alpha = 0$; and if $\alpha = 1$, $c_j(E) = \beta$ for $s \le r - 2$, $c_j(E) = q_{\mathrm{par}} \oplus (s \bmod 2) \oplus \bigoplus_{p \in F} q_p$ for $s = r - 1$, and $c_j(E) = 1 \oplus \bigoplus_{p \in F} q_p$ for $s = r$.
2. *Cross-server identities:* Since $|S| = D$ is odd and $q_2 = q_1 \oplus v$, $q_{2, \mathrm{par}} = \neg q_{1, \mathrm{par}}$, $\beta_1 = \beta_2 = \beta$, and replacing $q_{1, 0} \vee v_0$ by $v_0$ in $\beta$ preserves all outputs (they differ only when $q_{1, 0} = 1, v_0 = 0$, forcing $q_{2, 0} = 1$, $p_1^* = p_2^* = 0$, and $\alpha_1 = \alpha_2 = 0$).
3. *Compact-storage masking identity:* Since $f_c(y) = 0$ identically whenever $|y| < D$, multiplying every coefficient by $\mathrm{geD}_j(E) := \mathbf{1}[|q_j \oplus 1_{\phi_{p^*}(E)}| \ge D]$ yields $c_{\mathrm{eff}, j}(E) = c_j(E) \wedge \mathrm{geD}_j(E)$ satisfying
   $$\bigoplus_{\substack{E \subseteq [n'] \\ |E| \le r}} c_{\mathrm{eff}, j}(E) \cdot DS_j\big[\mathrm{addr}_j(E)\big] = \bigoplus_{\substack{E \subseteq [n'] \\ |E| \le r,\, |q_j \oplus 1_{\phi_{p^*}(E)}| \ge D}} c_j(E) \cdot f_c(q_j \oplus 1_{\phi_{p^*}(E)}) = \Sigma_j,$$
   provided only that: (a) $\mathrm{addr}_j(E) \in [0, V_{\ge D}(m, D))$ for every $E$ and every $q_j$ (guaranteed by Lemma 1(2)), and (b) $\mathrm{addr}_j(E) = \mathrm{rank}_{\ge D}(q_j \oplus 1_{\phi_{p^*}(E)})$ whenever $|q_j \oplus 1_{\phi_{p^*}(E)}| \ge D$.
4. *Sharp DS-aware boundary cutoffs ($p_{\mathrm{stop}} = m - r - 1$, $p_\alpha = m - r - 2$):*
   - **(A) Stage 0 of $\mathsf{Answer}_j$:** Hardwiring $\mathrm{seen}[p] = 1$ for $p > p_{\mathrm{stop}}$ and simplifying $p = p_{\mathrm{stop}}$ ($(1, 0) \mapsto q_p$, $(1, 1) \mapsto \neg q_p$) produces the exact shifted vector $y_E = q_j \oplus 1_{\phi_{p^*}(E)}$ on every $(q_j, E)$ with $|q_j \oplus 1_{\phi_{p^*}(E)}| \ge D$:
     - If $\mathrm{seen}[p] = 0$ for some $p \ge p_{\mathrm{stop}} + 1 = m - r$, then $|q| \le m - p \le r$, so $|q \oplus 1_{\phi(E)}| \le r + r = 2r < D$.
     - At $p = p_{\mathrm{stop}} = m - r - 1$: $(1, 0)$ differs from $q_p$ only when $\mathrm{seen}[p] = 0, q_p = 0$, giving $|q| \le r$ and $|y| \le 2r < D$; $(1, 1)$ (both $p - 1, p \in E$) differs from $\neg q_p$ only when $\mathrm{seen}[p] = 0, q_p = 1$, giving $p^* = p$ so $p \in E$ shifts to $p + 1$: if $q_{p + 1} = 1$, flipping $p + 1$ decreases weight by $1$, leaving $|y| \le (r + 1) + (r - 1) - 1 = 2r - 1 < D$; if $q_{p + 1} = 0$, then $|q| \le r$, leaving $|y| \le 2r < D$.
     Moreover, even when $\mathrm{seen}[p_{\mathrm{stop}}] = 0$, the simplified Stage 0 outputs a well-defined vector $y_E \in \{0, 1\}^m$, so by Lemma 1(2) the ranker still emits an in-bounds address $\mathrm{rank}_{\ge D}(y_E) \in [0, V_{\ge D}(m, D))$.
   - **(B) Stopping $\alpha_j$ at $p < p_\alpha = m - r - 2$ and collapsing $p = p_\alpha - 1$ to $\neg\mathrm{seen}[p_\alpha - 1] \wedge v_{p_\alpha - 1}$ in $\mathsf{Reconstruct}$:** Suppose $\mathrm{seen}[p_\alpha] = 0$, so $q_0 = \dots = q_{p_\alpha - 1} = 0$ and $|q| \le m - p_\alpha = r + 2$. For any $E \subseteq [n']$ of size $s \le r$, write $u = |\{p \in \phi_{p^*}(E) : q_p = 1\}|$. Then $|q \oplus 1_{\phi(E)}| = |q| + s - 2u \le (r + 2) + s - 2u$. Whenever $|q \oplus 1_{\phi(E)}| \ge D = 2r + 1$:
     - $u \ge 1$ is impossible ($(r + 2) + r - 2 = 2r < 2r + 1$), so $u = 0$, forcing $\sigma_E = 0$ and $\hat{\psi}_E = 0$;
     - $s \le r - 2$ is impossible ($(r + 2) + (r - 2) = 2r < 2r + 1$), so $s \in \{r - 1, r\}$;
     - if $s = r - 1$, then $|q| + (r - 1) \ge 2r + 1 \implies |q| = r + 2$, so $q_{\mathrm{par}} \oplus (r - 1) \oplus \sigma_E \equiv (r + 2) + (r - 1) \equiv 1 \pmod 2$, giving $\mathrm{sel} = \neg\alpha \vee 1 = 1$;
     - if $s = r$, then $\sigma_E = 0$, giving $\mathrm{sel} = \neg(\alpha \wedge 0) = 1$.
     Thus whenever $\mathrm{seen}[p_\alpha] = 0$, every block with $\mathrm{geD}_j(E) = 1$ has $c_{\mathrm{eff}, j}(E) = \pi_E$ identically **independent of $\alpha_j$**! Consequently, both (i) stopping the $\alpha_j$ OR-chain at $p < p_\alpha$, and (ii) replacing $(q_{p_\alpha - 1} \wedge \neg\mathrm{seen}[p_\alpha - 1]) \wedge v_{p_\alpha - 1}$ by $\neg\mathrm{seen}[p_\alpha - 1] \wedge v_{p_\alpha - 1}$ (which differs ONLY when $\mathrm{seen}[p_\alpha - 1] = 0, q_{p_\alpha - 1} = 0$, i.e., $\mathrm{seen}[p_\alpha] = 0$!), preserve every masked coefficient $c_{\mathrm{eff}, j}(E)$ identically!
   - **(C) Exactness of $\mathrm{geD}_j(E)$ using compressed $\tilde{q}_t$:** Because $q_j$ and $\tilde{q}_t = q_{\phi_{p^*}(t)}$ agree on all coordinates $t$ whenever $\mathrm{seen}[p_{\mathrm{stop}}] = 1$ (and whenever $\mathrm{seen}[p_{\mathrm{stop}}] = 0$ we have $|q_j| \le r + 1$, where $|q_j \oplus 1_{\phi(E)}| \ge 2r + 1$ forces $|q_j| = r + 1, s = r$, and $q_p = 0$ for all $p \in \phi(E)$, so $\tilde{q}_t = 0$ identically for all $t \in E$, matching $q_{\phi_{p^*}(t)} = 0$!), defining $k_E := \sum_{t \in E} \tilde{q}_t$ satisfies
     $$|q_j \oplus 1_{\phi_{p^*}(E)}| = |q_j| + |E| - 2 k_E \ge D \iff \big(|q_j| \ge D - s\big) \wedge \bigwedge_{u=1}^{s} \big(k_E \ge u \implies |q_j| \ge D - s + 2u\big),$$
     since $0 \le k_E \le s \le r$ and $D - s + 2u \le D + r = (3D - 1) / 2 < 2D \le m$ for all $m \ge 2D$.

Combining Lemmas 1–3 proves **perfect correctness** ($\varepsilon_c = 0$). $\square$

---

## 3. Privacy ($\varepsilon_p = 0$)

Server $j$'s view consists of its deterministic preprocessed data structure $DS_j$ and its query $q_j \in \{0, 1\}^m$ (servers use no coins and run deterministic circuits). Since $z$ is uniform on $\{0, 1\}^m$, both $q_1 = z$ and $q_2 = z \oplus 1_S$ are identically uniform on $\{0, 1\}^m$ for every fixed $S \in \mathcal{M}$. Hence **privacy is perfect** ($\varepsilon_p = 0$).

---

## 4. Explicit circuits, exact gate counts, and no-padding verification

### 4.1 Preprocessing: $G_{P, j} = w \cdot Z(m, D)$
Per copy $c \in [w]$, run the exact pruned $m$-step subset zeta transform (`build_preprocess_compact_1copy`): initialize $F[1_S] = a^c_S$ for all $S \in \mathcal{M}$, and for $p = 0, \dots, m - 1$, for every active $y$ with $y_p = 0$, set $F[y \oplus e_p] \leftarrow F[y \oplus e_p] \oplus F[y]$ if $y \oplus e_p$ is already active, else $F[y \oplus e_p] \leftarrow F[y]$ (wiring). Emit ONLY the $V_{\ge D}(m, D)$ wires $F[y]$ with $|y| \ge D$ in increasing $\mathrm{int}(y)$ order. Because every intermediate node created has $|y| \ge D$ (weights only increase as bits are set), **every** gate created during the transform feeds at least one output with $|y| \ge D$ and the live-cone size is identically $Z(m, D)$ per copy ($w \cdot Z(m, D)$ total). Every block $DS_j[\mathrm{rank}_{\ge D}(y)]$ is read and output on execution $q_j = y$ at $E = \emptyset$ (Kind-1 compliant). `costs.small_case_test()` builds `build_preprocess_compact_1copy` on $(14, 7)$ and $(15, 7)$ and verifies exact live-cone count $Z(m, D)$.

### 4.2 Answer: Pure 3-Way Trie-EM Ranker (`build_answer_compact`, §0)
Let $m = m_A + m_B + m_{\mathrm{lo}}$ partition $[m]$ in standard bit order into three contiguous blocks:
- **Low block $L$**: coordinates $[0, m_{\mathrm{lo}})$ ($6 \le m_{\mathrm{lo}} \le p_{\mathrm{stop}}$),
- **Mid block $B$**: coordinates $[m_{\mathrm{lo}}, m_{\mathrm{lo}} + m_B)$ ($3 \le m_B \le D$),
- **Top block $A$**: coordinates $[m_{\mathrm{lo}} + m_B, m)$ ($r + 2 \le m_A \le D - 1$, $m_A + m_B \ge D$, $m_A + m_{\mathrm{lo}} \ge D + 1$, $m_B + m_{\mathrm{lo}} \ge D + 1$).

Let $W_{\mathrm{bits}} := \mathrm{bw}_{\max}(V_{\ge D}(m, D) - 1)$, $k_{\mathrm{hi}} := \min(D, m_{\mathrm{lo}} - 1)$, and let $\mathrm{tz}_A := v_2\!\big(\gcd_{0 \le p < m_A,\, 0 \le w < m_A - p} V_{\ge D - w}(p + m_B + m_{\mathrm{lo}})\big)$ be the exact number of guaranteed trailing zeros in $\mathrm{rk}_A(y_A)$. For any vector $y = (y_A, y_B, y_L) \in \{0, 1\}^m$ with $w_A = |y_A|$ and $w_B = |y_B|$, $\mathrm{rank}_{\ge D}(y)$ decomposes additively as:
$$\mathrm{rank}_{\ge D}(y) = \underbrace{\sum_{\substack{p \in [m_A] \\ y_{A, p} = 1}} V_{\ge D - w_>(y_A, p)}(p + m_B + m_{\mathrm{lo}})}_{\mathrm{rk}_A(y_A)\;\text{($W_{\mathrm{bits}}$ bits, $\mathrm{tz}_A$ trailing 0s)}} + \underbrace{\sum_{\substack{p \in [m_B] \\ y_{B, p} = 1}} V_{\ge D - w_A - w_>(y_B, p)}(p + m_{\mathrm{lo}})}_{\mathrm{rk}_B(y_B;\, w_A)\;\text{($\le \max_{w_A} w_B(w_A)$ bits)}} + \underbrace{\mathrm{rank}_{\ge k}(y_L)}_{\mathrm{rk}_{\mathrm{lo}}(y_L;\, k)\;\text{($m_{\mathrm{lo}}$ bits)}},$$
where $k := \max(0, D - w_A - w_B)$. Notice that for $k = 0$, $\mathrm{rank}_{\ge 0}(y_L) = \mathrm{int}(y_L)$ (pure raw wires $y_L$!); for $1 \le k \le k_{\mathrm{hi}}$, $\mathrm{rank}_{\ge k}(y_L) < V_{\ge k}(m_{\mathrm{lo}})$ fits in $\mathrm{bw}_{\max}(V_{\ge k}(m_{\mathrm{lo}}) - 1)$ bits; and for $k \ge m_{\mathrm{lo}}$, $\mathrm{rank}_{\ge k}(y_L) = 0$ identically (since $V_{\ge k - w_>(p)}(p) = 0$ for all $p \in [m_{\mathrm{lo}}]$). Moreover, when $0 \in E$ ($y_{L, 0} = 1$ constantly), $\mathrm{rank}_{\ge 1}(y_L) = \mathrm{int}(y_L) - 1$ is always even, so bit $0$ of $\mathrm{rk}_{\mathrm{lo}}(y_L; 1)$ is hardwired to `ZERO`.

**Explicit 5-stage deterministic circuit `build_answer_compact(m, D, mA, mB, m_lo)` (with subcircuit-scoped memoization):**
The circuit builder partitions structural memoization (`c.memo.clear()`) across its disjoint subcircuits: Stage 0, Block $A$, Block $B$, Block $L$, each $l_B$'s Stage 2 MUX group, each $(l_A, l_B)$'s `HI_ADD` (per bit), `_convolve_eq_to_k`, and $k = 0$ hoist, and each ball point's Stage 3 `rk_lo` (per bit) and `BLK_ADD` (per bit). Within each subcircuit, structural deduplication is active; across distinct subcircuits, zero cross-subcircuit memoization occurs by definition of the circuit.
- **Stage 0 (Shifted ball literals):** Build prefix ORs $\mathrm{seen}[1] = q_0$, $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ ($2 \le p \le p_{\mathrm{stop}}$) and the DS-aware literal table `bl[(p, a, b)]` (§2 Lemma 3(4A)) for all $p \in \{1, \dots, m - 1\}$. Collect the unique block literal tuples $\mathcal{U}_A$, $\mathcal{U}_B$, $\mathcal{U}_L$, unique upper pairs $\mathcal{U}_H = \{(l_A, l_B)\}$ grouped by $l_B$ (`by_B`), and `ball_keys` across all $E \subseteq [n'], |E| \le r$.
- **Stage 1 (Block A, Block B, Block L tries using verbatim exempt $E$ and $M$, each preceded by `c.memo.clear()`):**
  - *Block A:* On the top-down prefix trie of $\mathcal{U}_A$ (MSB to LSB), maintain $(\mathrm{rk}_A, \mathrm{pop}_A)$ via verbatim $E$ (`add_constant`) and $M$ (`build_mux_tree`), plus exact clamped 1-hot weight flags $\mathrm{eq}_A[w_A] = \mathbf{1}[|y_A| = w_A]$ ($0 \le w_A \le m_A$) via `_build_eq_trie_clamped`.
  - *Block B:* On the prefix trie of $\mathcal{U}_B$, maintain $\mathrm{rk}_B(y_B; w_A)$ for each $w_A \in \{0, \dots, m_A\}$ at exact bit-width $w_B(w_A) := \mathrm{bw}_{\max}(V_{\ge D - w_A}(m_B + m_{\mathrm{lo}}) - V_{\ge D - w_A - m_B}(m_{\mathrm{lo}}))$, plus clamped 1-hot flags $\mathrm{eq}_B[w_B]$ ($0 \le w_B \le m_B$).
  - *Block L:* On the prefix trie of $\mathcal{U}_L$, maintain $\mathrm{rk}_{\mathrm{lo}}(y_L; k)$ for each $k \in \{1, \dots, k_{\mathrm{hi}}\}$ at exact bit-width $\mathrm{bw}_{\max}(V_{\ge k}(m_{\mathrm{lo}}) - 1)$, setting bit $0$ of $k = 1$ to `ZERO` whenever $l_{L, 0} = \mathrm{ONE}$.
- **Stage 2 (Upper-pair merge grouped by $l_B$ in `by_B`):**
  1. Call `c.memo.clear()`, then for each $l_A \in \mathrm{by\_B}[l_B]$, select $\mathrm{rk}_{B, \mathrm{sel}}(l_A, l_B) \leftarrow M(\{\mathrm{rk}_B(l_B; w_A)\}_{w_A=0}^{m_A},\; \mathrm{pop}_A(l_A))$ via verbatim `build_mux_tree` (zero-padded to $\max_{w_A} w_B(w_A)$).
  2. For each $l_A \in \mathrm{by\_B}[l_B]$:
     - Compute $\mathrm{rk}_{\mathrm{hi}} = \mathrm{rk}_A + \mathrm{rk}_{B, \mathrm{sel}}$ via `_build_add_tz` (`c.memo.clear()` before each bit $p \ge \mathrm{tz}_A$, `omit_top_carry_and = (m == 2 * D)`).
     - Call `c.memo.clear()`, then convolve $(\mathrm{eq}_A, \mathrm{eq}_B)$ via `_convolve_eq_to_k` into exact 1-hot flags $\mathrm{eq}_k[k] = \mathbf{1}[\max(0, D - w_A - w_B) = k]$ for $0 \le k \le k_{\mathrm{hi}}$.
     - Call `c.memo.clear()`, then hoist the $k = 0$ conjunctions $\mathrm{eq}_k[0] \wedge w$ once per distinct low wire $(b, w)$ used across all $l_L$ paired with $(l_A, l_B)$.
- **Stage 3 (Per-ball selection and final addition over $E \subseteq [n'], |E| \le r$):**
  1. Assemble $\mathrm{rk}_{\mathrm{lo}}$ of width $m_{\mathrm{lo}}$: for each bit $b \in [m_{\mathrm{lo}}]$, call `c.memo.clear()`, then OR together the hoisted $k = 0$ term and $\mathrm{eq}_k[k] \wedge \mathrm{lo\_by\_k}[k][b]$ over all $k \in \{1, \dots, k_{\mathrm{hi}}\}$ whose bit $b$ is non-zero.
  2. Emit $\mathrm{addr}_E = \mathrm{rk}_{\mathrm{hi}} + \mathrm{rk}_{\mathrm{lo}}$ via `_build_add_tz` (`tz = 0`, `c.memo.clear()` before each bit, `omit_top_carry_and = (m == 2 * D)`).

**Lemma 4 (Exact `omit_top_carry_and` identity at $m = 2D$).** Whenever $m = 2D$ ($D \ge 2$), $W_{\mathrm{bits}} = 2D$, and for both `HI_ADD` ($\mathrm{rk}_A + \mathrm{rk}_{B, \mathrm{sel}}$) and `BLK_ADD` ($\mathrm{rk}_{\mathrm{hi}} + \mathrm{rk}_{\mathrm{lo}}$), at bit position $p = W_{\mathrm{bits}} - 2$ (where the second addend has width $\le W_{\mathrm{bits}} - 2$, so $b_p = 0$), the input carry $c_{\mathrm{in}}(p)$ satisfies $a_p = 0 \implies c_{\mathrm{in}}(p) = 0$ identically across all $2^m$ vectors $y \in \{0, 1\}^m$. Consequently $c_{\mathrm{out}}(p) = a_p \wedge c_{\mathrm{in}}(p) = c_{\mathrm{in}}(p)$, saving $1$ AND gate per adder.

*Proof.* By symmetry of binomial coefficients, $V_{\ge D}(2D - 1, D) = \frac{1}{2} \cdot 2^{2D - 1} = 2^{2D - 2} = 2^{W_{\mathrm{bits}} - 2}$ exactly, and $V_{\ge D}(2D, D) = 2^{2D - 1} + \frac{1}{2} C(2D, D) < 2^{W_{\mathrm{bits}} - 1} + 2^{W_{\mathrm{bits}} - 2}$ (since $C(2D, D) < 2^{2D - 1}$ for all $D \ge 2$), so $W_{\mathrm{bits}} = 2D$. Let $a + b$ be either $\mathrm{rk}_A(y_A) + \mathrm{rk}_B(y_B; w_A)$ or $\mathrm{rk}_{\mathrm{hi}}(y_A, y_B) + \mathrm{rk}_{\mathrm{lo}}(y_L; k)$, so $a \ge 0$, $0 \le b < 2^{W_{\mathrm{bits}} - 2}$, and by Lemma 1(2) $a + b \le \mathrm{rank}_{\ge D}(y) \le V_{\ge D}(2D, D) - 1 < 2^{W_{\mathrm{bits}} - 1} + 2^{W_{\mathrm{bits}} - 2}$. Suppose $a_{W_{\mathrm{bits}} - 2} = 0$:
- If $a_{W_{\mathrm{bits}} - 1} = 0$, then $a < 2^{W_{\mathrm{bits}} - 2} = V_{\ge D}(2D - 1, D)$, which forces $y_{m - 1} = 0$ (since $y_{m - 1} = 1$ contributes $V_{\ge D}(2D - 1, D) = 2^{W_{\mathrm{bits}} - 2}$ to $\mathrm{rk}_A \le a$). With $y_{m - 1} = 0$, every bit lies in $[m - 1]$, so $a + b \le \mathrm{rank}_{\ge D}(0, 1^{m - 1}) = V_{\ge D}(2D - 1, D) - 1 = 2^{W_{\mathrm{bits}} - 2} - 1$, forcing $c_{\mathrm{in}}(W_{\mathrm{bits}} - 2) = 0$.
- If $a_{W_{\mathrm{bits}} - 1} = 1$, then $a \ge 2^{W_{\mathrm{bits}} - 1}$. Subtracting $2^{W_{\mathrm{bits}} - 1}$ from $a + b < 2^{W_{\mathrm{bits}} - 1} + 2^{W_{\mathrm{bits}} - 2}$ gives $(a - 2^{W_{\mathrm{bits}} - 1}) + b < 2^{W_{\mathrm{bits}} - 2}$. Because $a_{W_{\mathrm{bits}} - 2} = 0$, $a - 2^{W_{\mathrm{bits}} - 1} = a \bmod 2^{W_{\mathrm{bits}} - 2}$, so $(a \bmod 2^{W_{\mathrm{bits}} - 2}) + b < 2^{W_{\mathrm{bits}} - 2}$, again forcing $c_{\mathrm{in}}(W_{\mathrm{bits}} - 2) = 0$.
Thus $a_{W_{\mathrm{bits}} - 2} \wedge c_{\mathrm{in}}(W_{\mathrm{bits}} - 2) = c_{\mathrm{in}}(W_{\mathrm{bits}} - 2)$ identically. $\square$

**Lemma 5 (Whole-range exactness of `answer_compact_gates` via by-construction subcircuit-scoped memoization bijection).** For every admissible tuple $(m, D, m_A, m_B, m_{\mathrm{lo}})$ in the theorem range ($D \ge 7$ odd, $m \ge 2D$, $r + 2 \le m_A \le D - 1$, $3 \le m_B \le D$, $6 \le m_{\mathrm{lo}} \le p_{\mathrm{stop}}$, $m_A + m_B \ge D$, $m_A + m_{\mathrm{lo}} \ge D + 1$, $m_B + m_{\mathrm{lo}} \ge D + 1$), the live-cone gate count of `build_answer_compact(m, D, mA, mB, m_lo)` equals the exact sum $g_{S0} + g_A + g_B + g_L + g_{S2} + g_{S3,\mathrm{sel}} + g_{S3,\mathrm{add}}$ computed by `answer_compact_gates(m, D, mA, mB, m_lo)` with zero approximation and zero hashing.

*Proof.* Because `build_answer_compact` clears `c.memo` at the entry of every subcircuit (Block $A$, Block $B$, Block $L$, each $l_B$'s Stage 2 MUX group, each bit of `HI_ADD`, each `_convolve_eq_to_k`, each $k = 0$ hoist, each bit of Stage 3 `rk_lo`, and each bit of `BLK_ADD`), every gate node allocated in one subcircuit receives a strictly larger node index than every gate node allocated in all earlier subcircuits and can never hit a memo entry from any other subcircuit. Thus the set of gate nodes in the monolithic circuit `c` partitions into pairwise-disjoint subsets corresponding to these subcircuits, and it suffices to establish (i) exact node-for-node bijection between each subcircuit of `c` and its counterpart counted by `answer_compact_gates`, and (ii) exact live-cone reachability from `addrs`.

1. *Stage 0 ($g_{S0}$) and Stage 1 blocks ($g_A, g_B, g_L$):*
   - Stage 0 (`_make_stage0(m, D)`) is replayed identically in `c0`, `cA`, `cB`, `cL` (all followed by `memo.clear()`). Every gate in `s0_roots` feeds some $E \subseteq [n']$ with $|E| \le 2 \le r$, so all $g_{S0}$ Stage 0 gates are live.
   - `cA`, `cB`, `cL` execute the exact same builders on the exact same Stage 0 wire IDs with cleared `memo`, so their newly allocated nodes are literally identical to Block $A$, Block $B$, and Block $L$ in `c`. Subtracting $g_{S0}$ from `size(s0_roots + rX)` counts precisely the newly allocated nodes in Block $X$ that lie in the live cone of the exported boundary wire list `rX`.
   - *Exactness of exported boundary wire lists (`rA`, `rB`, `rL`):* No wire outside `rA`, `rB`, `rL` is ever read by Stage 2 or Stage 3 (for Block $A$, bits $0 \dots \mathrm{tz}_A - 1$ of $\mathrm{rk}_A$ are identically `ZERO` by definition of $\mathrm{tz}_A$; for Block $L$, bit $0$ of $k = 1$ when $l_{L, 0} = \mathrm{ONE}$ is replaced by `ZERO` before collecting `rL`). Conversely, every non-constant wire in `rA`, `rB`, `rL` is strictly live in `addrs`:
     - *Block $B$ (`tB[lB][0][wA]` and `eqB`):* Since every coordinate in Block $A$ and Block $B$ lies in $[m_{\mathrm{lo}}, m)$ ($m_{\mathrm{lo}} \ge 6 > 0$), Stage 0 never emits `ONE` on $A$ or $B$, so every $l_A$ and $l_B$ admits the all-zero evaluation $y_A = 0^{m_A}, y_B = 0^{m_B}$ where $\mathrm{rk}_A = 0$, $\mathrm{rk}_B(\cdot; w_A) = 0$ for all $w_A$, and every intermediate wire of `build_mux_tree` evaluates to $0$. By soundness of `Circuit`, no wire of `rkA` or `cands_B` (or any intermediate level of `build_mux_tree`) can equal `ONE`, nor can two candidate wires be complements `("not", a)` of each other! Also every bit of $\mathrm{pop}_A[:\mathrm{popA\_w}]$ is non-constant (since $|y_A|$ spans $[0, m_A]$). Therefore `MUX(s, a, b)` never drops a non-constant candidate wire $a$ or $b$, keeping every wire of `tB[lB][0][wA]` live in $\mathrm{rk}_{B, \mathrm{sel}}$. For $\mathrm{eq}_B[w_B]$ ($0 \le w_B \le m_B$), choosing $w_A = m_A$ gives $k = \max(0, D - m_A - w_B) \le \max(0, D - m_A) \le m_{\mathrm{lo}} - 1$ (since $m_A + m_{\mathrm{lo}} \ge D + 1$) and $k \le D$, so $k \le k_{\mathrm{hi}}$ and every $\mathrm{eq}_B[w_B]$ feeds `_convolve_eq_to_k`.
     - *Block $A$ (`rkA[tz_A:]`, `popA[:popA_w]`, `eqA`):* Every non-constant wire of `rkA[tz_A:]` feeds `HI_ADD` (which is strictly linear in $a_p$ with $b_p, c_{\mathrm{in}}$ from disjoint subcircuits, never equal to $a_p$ or $\neg a_p$). For `popA[level]` ($0 \le \mathrm{level} < \mathrm{popA\_w}$), the first pair at `level` in `build_mux_tree` distinguishes $w_A = 0$ from $w_A = 2^{\mathrm{level}} \le m_A \le D - 1$; at $y_B = (1, 0, \dots, 0)$, $0 < D - 2^{\mathrm{level}} < D \le m_B - 1 + m_{\mathrm{lo}}$ (since $m_B + m_{\mathrm{lo}} \ge D + 1$), so $V_{\ge D - 2^{\mathrm{level}}}(m_B - 1 + m_{\mathrm{lo}}) > V_{\ge D}(m_B - 1 + m_{\mathrm{lo}})$, ensuring the two sub-MUX vectors are functionally distinct and every bit of `popA[:popA_w]` is strictly live. For $\mathrm{eq}_A[w_A]$ ($0 \le w_A \le m_A$), choosing $w_B = m_B$ gives $k = \max(0, D - w_A - m_B) \le \max(0, D - m_B) \le m_{\mathrm{lo}} - 1$ (since $m_B + m_{\mathrm{lo}} \ge D + 1$), so every $\mathrm{eq}_A[w_A]$ feeds `_convolve_eq_to_k`.
     - *Block $L$ (`lo_by_k[1..k_hi]`):* Since $m_A + m_B \ge D$, $w_A + w_B$ spans $[0, m_A + m_B] \supseteq [0, D]$, so $\mathrm{eq}_k$ contains every $k \in \{0, 1, \dots, k_{\mathrm{hi}}\}$; every $l_L \in \mathcal{U}_L$ pairs with at least one $(l_A, l_B)$, so every non-`ZERO` wire of `lo_by_k[k]` feeds Stage 3.

2. *Stage 2 per-$l_B$ MUX replay (`cm` in `answer_compact_gates`):*
   - For each $l_B \in \mathcal{U}_B$, `b_cands_canon[lB]` records exact `(base, is_not)` identities from `cB` and `popA_canon[lA]` records exact `(base, is_not)` identities from `cA`. Because $A$ and $B$ are disjoint coordinate intervals and `cA, cB` were separated by `c.memo.clear()`, no base wire in `b_cands_canon[lB]` can ever equal any base wire in `popA_canon[lA]` (including Stage 0 wires).
   - `cm` allocates disjoint `"in"` nodes for distinct base wires, creates the pre-existing `("not", base)` wires into `dec_nots`, and then calls **`cm.memo.clear()`** immediately before running `for lA in lA_list: build_mux_tree(cm, cands_m, sel_by_A[lA])` in the exact same order as `build_answer_compact`.
   - Hence `cm` preserves the exact wire-identity and `("not", base)` graph of `(cands_B, {popA(lA) : lA in lA_list})` with an identical cleared memo table, establishing an **exact 1-to-1 gate bijection** between `lB`'s MUX group in `c` and the live non-`dec_nots` gates of `cm`. Moreover, every wire of `sel_out = rkB_sel` feeds `HI_ADD` -> `BLK_ADD` -> `addrs` (strictly live).

3. *Stage 2 `HI_ADD`, `_convolve_eq_to_k`, $k = 0$ hoist, and Stage 3 (`rk_lo` and `BLK_ADD`):*
   - *`_convolve_eq_to_k`:* Executed with cleared `c.memo`. Every $\mathrm{eq}_A[w_A]$ ($0 \le w_A \le m_A$) and $\mathrm{eq}_B[w_B]$ ($0 \le w_B \le m_B$) is a non-constant indicator of a disjoint non-empty Hamming-weight event (with $m_A + 1 \ge 6$, $m_B + 1 \ge 4$ events, so no two within a block are equal or complements), and Block $A$ vs Block $B$ are disjoint node sets. Thus every pair $(w_A, w_B)$ produces a distinct fresh gate, every `OR` combines distinct fresh gates, and every $\mathrm{eq}_k[k]$ ($0 \le k \le k_{\mathrm{hi}}$) feeds Stage 3 (for $k = 0$ in `k0_vec`; for $1 \le k \le k_{\mathrm{hi}}$ in `rk_lo`, since $V_{\ge k}(m_{\mathrm{lo}}) - 1 \ge m_{\mathrm{lo}} \ge 6 > 0$ guarantees non-`ZERO` bits in `lo_by_k[k]` for every $l_L$). Exact count: `_convolve_gate_count(mA, mB, D, k_hi)`.
   - *$k = 0$ hoist:* Executed with cleared `c.memo`. `sw0 = eq_k[0][0]` is freshly created in `_convolve_eq_to_k`, and distinct $(b, w) \in \mathrm{hi\_used\_lo}[(l_A, l_B)]$ have pairwise distinct non-constant Stage 0 wires $w$ (distinct coordinates $b$ or distinct Stage 0 functions at $b$). Every `c.AND(sw0, w)` creates 1 fresh live gate, giving exact count `len(hi_used_lo[(lA, lB)])`.
   - *Stage 3 `rk_lo`:* For each bit $b \in [m_{\mathrm{lo}}]$ (preceded by `c.memo.clear()`), `terms[0] = k0_vec[b]` is a Stage 2 wire (never `ZERO` or `ONE`). Each $k \in \{1, \dots, k_{\mathrm{hi}}\}$ with `lo_by_k[k][b] != ZERO` combines a distinct Stage 2 wire `eq_k[k]` with a non-constant Block $L$ wire (`lo_by_k[k]` evaluates to $0$ on $y_L = 0^{m_{\mathrm{lo}}}$ or $e_0$, so never `ONE`), creating 1 fresh gate, followed by $n_{k1}$ fresh `OR` gates ($2 n_{k1}$ live gates total). Every output `rk_lo[b]` is non-constant (`!= ZERO, ONE`) and lies in Stage 2/3, strictly disjoint from `rk_hi`.
   - *`HI_ADD` and `BLK_ADD` (`_add_tz_exact_gates`):* For `HI_ADD`, $\mathrm{tz}_A < \max_{w_A} w_B(w_A) \le W_{\mathrm{bits}}$: setting $N := m_B + m_{\mathrm{lo}} \ge D + 1$ and $d := D - m_A + 1$ ($2 \le d \le D - 4 < N$), since $m_A \ge r + 2 \ge 5 \ge 2$ the $\gcd$ defining $\mathrm{tz}_A$ contains both $V_{\ge d}(N)$ and $V_{\ge d + 1}(N)$, so $2^{\mathrm{tz}_A} \mid (V_{\ge d}(N) - V_{\ge d + 1}(N)) = C(N, d) > 0$, whence by Kummer's theorem $\mathrm{tz}_A \le v_2(C(N, d)) \le \lfloor \log_2 N \rfloor = \mathrm{bw}_{\max}(N) - 1$; meanwhile $S_1 := V_{\ge d - 1}(N) - V_{\ge d - 1 - m_B}(m_{\mathrm{lo}})$ counts all $(z_B, z_L)$ with $z_B \ne 1^{m_B}$ and $|z_B| + |z_L| \ge d - 1$, which includes all $m_B (2^{m_{\mathrm{lo}}} - 1)$ pairs with $|z_B| = m_B - 1, z_L \ne 0^{m_{\mathrm{lo}}}$ (since $d - 1 \le m_B$), giving $S_1 \ge m_B(2^{m_{\mathrm{lo}}} - 1) > m_B + m_{\mathrm{lo}} = N$ (as $m_{\mathrm{lo}} \ge 6 \implies 2^{m_{\mathrm{lo}}} - 2 > m_{\mathrm{lo}}$) and hence $\max_{w_A} w_B(w_A) \ge \mathrm{bw}_{\max}(S_1) \ge \mathrm{bw}_{\max}(N) > \mathrm{tz}_A$, while $m_A \ge 5 \implies \max_{w_A} w_B(w_A) \le m - 5 \le W_{\mathrm{bits}} - 2$ (similarly $m_{\mathrm{lo}} \le p_{\mathrm{stop}} \le W_{\mathrm{bits}} - 2$ when $m = 2D$). For both `HI_ADD` and `BLK_ADD`, every input wire is either `ZERO` or a non-constant wire (never `ONE`, as both addends vanish at $y = 0^m$ or $y_A = y_B = 0$), the two addends come from strictly disjoint earlier subcircuits (so $a_p \notin \{b_p, \neg b_p\}$), and `c.memo.clear()` at the start of every bit $p$ ensures the carry wire is freshly allocated after all inputs and precludes any cross-bit memo collision. Therefore `_add_tz_exact_gates(a_var, b_var, tz, omit_top)` tracks the exact bit-constancy (`ZERO` vs non-constant wire) of every sum and carry wire bit-by-bit and returns the **exact** live-cone gate count of `_build_add_tz` (together with exact `hi_var` for `BLK_ADD`).

Summing over all disjoint subcircuits gives the exact live-cone gate count of `build_answer_compact` for every admissible tuple in the theorem range. $\square$

`costs.small_case_test()` additionally verifies `build_answer_compact.size() == answer_compact_gates` (`DIFF == 0`) directly on ALL three `ANSWER_SMALL_CASES` — $(14, 7; 5, 3, 6)$ (`91,556 == 91,556`), $(15, 7; 5, 4, 6)$ (`129,979 == 129,979`), and $(16, 7; 5, 5, 6)$ (`194,520 == 194,520`) — covering $m = 2D$, $m > 2D$, $\mathrm{tz}_A = 0$, and $\mathrm{tz}_A = 1$.

**Non-removability of `Answer_compact`:** Every gate of Stage 1 (`_build_trie_em_block`) and the `rkB_sel` MUX tree is constructed strictly via verbatim exempt reference circuits $E$ (`add_constant`) and $M$ (`build_mux_tree`). Every non-exempt gate belongs to Stage 0, the clamped 1-hot weight tries $\mathrm{eq}_A / \mathrm{eq}_B$, `_convolve_eq_to_k`, the $k = 0$ hoist, Stage 3 $\mathrm{rk}_{\mathrm{lo}}$ selection, or `HI_ADD` / `BLK_ADD`. `costs.small_case_test()` verifies:
1. An exhaustive $2^{14} = 16{,}384$-query strict single-gate ODC scan (checking all `{0, 1, a, ~a, b, ~b}` on every non-exempt gate) on `build_answer_compact(14, 7; 5, 3, 6)` finds **`0` removable non-exempt gates**.
2. An exhaustive $2^{m_A + m_B} = 2^{17} = 131{,}072$-state carry-reachability audit (`_audit_headline_adders`) on the headline point `c26D11` (`(26, 11; 10, 7, 9)`) confirms that every carry wire in `HI_ADD` and `BLK_ADD` takes both values $\{0, 1\}$ and that the top carry AND gate (`omit_top_carry_and = False` since $m > 2D$) is strictly non-removable (`a_{W-2} = 0 \wedge c_{\mathrm{in}} = 1` occurs on both adders).

### 4.3 Query: $G_Q = Q_{\mathrm{unrank}}(m, D) + m$ (Elementary `E + M` Plain Colex Unranker)
$\mathsf{Query}$ decomposes into a deterministic plain colex unranker `build_unrank_plain(m, D)` (zero coin inputs, using **only** verbatim copies of the exempt reference circuits $E$ and $M(2, \cdot)$ plus elementary 1-hot state transitions) followed by $m$ coin-masking XOR gates $q_{2, p} = z_p \oplus v_p$ (with $q_1 = z$ by wiring).

- *Top step ($p = m - 1$):* Invoke $E(2^b, C(m - 1, D))$ on $s_{\mathrm{in}}$ ($b = \lceil \log_2 C(m, D) \rceil$) to obtain $(\mathrm{diff}_{\mathrm{top}}, v_{m - 1})$. Set $b_{\mathrm{next}} = \mathrm{bw}(\max(C(m - 1, D), C(m - 1, D - 1)))$, $r_{\mathrm{top}} = \min(b_{\mathrm{next}}, \mathrm{bw}(C(m - 1, D - 1)))$, and invoke $M(2, r_{\mathrm{top}})$ on $(s_{\mathrm{in}}[:r_{\mathrm{top}}], \mathrm{diff}_{\mathrm{top}}[:r_{\mathrm{top}}])$ to update the low $r_{\mathrm{top}}$ bits of $s = s_{\mathrm{in}}[:b_{\mathrm{next}}]$. Set $\tau_D = \neg v_{m - 1}$ and $\tau_{D - 1} = v_{m - 1}$.
- *Main loop ($p = m - 2$ down to $0$):* For each active $t \in \mathrm{dom}(\tau)$:
  - If $t = p + 1$ (forced take): $\mathrm{take}_t = \tau_t$ ($0$ gates).
  - If $t \le p$: invoke $E(2^{w_t}, C(p, t))$ on $s[:w_t]$ ($w_t = \mathrm{bw}(C(p + 1, t))$) to obtain $(\mathrm{diff}_t, \mathrm{ge}_t)$, and set $\mathrm{take}_t = \tau_t \wedge \mathrm{ge}_t$. For $p > 0$, set $\mathrm{stay}_t = \neg\mathrm{ge}_t$ if $p = m - 2, t = D$, and $\min_{\mathrm{other}}(m, D) \ge C(m - 2, D)$ (since along $\tau_D = 0$, $s[:w_D] = (s_{\mathrm{in}} \mathbin{\&} \mathrm{mask}_{\mathrm{hi}}) + (s_{\mathrm{in}} - C(m - 1, D)) \ge \min_{\mathrm{other}}(m, D) \ge C(m - 2, D)$ forces $\mathrm{ge}_D = 1$, hence $\neg\mathrm{ge}_D = 0 = \tau_D \wedge \neg\mathrm{ge}_D$; exact $O(1)$ evaluation in `_min_other_at_pm2_plain` checks the at most two $2^{r_1}$-aligned candidate blocks $q_{\mathrm{lo}}$ and $2^{w_D - r_1}$); otherwise set $\mathrm{stay}_t = \tau_t \wedge \neg\mathrm{ge}_t$.
  - Output $v_p = \bigvee_t \mathrm{take}_t$, update $\tau'_t = \mathrm{stay}_t \vee \mathrm{take}_{t + 1}$, and update $s[:r_t]$ via $M(2, r_t)$ for $2 \le t \le p$.

Correctness follows by downward induction on $p = m - 1, \dots, 0$ maintaining exact 1-hot $\tau_t = \mathbf{1}[|S \cap [p + 1]| = t]$ and exact unsigned colex residual $s[:w_{t^*}] = r^*(p)$ (at `c26D11`, $w_D = 23 > r_1 = 22$ and $\min_{\mathrm{other}}(26, 11) = 4{,}194{,}304 \ge C(24, 11) = 2{,}496{,}144$, so `stay_D_unguarded` fires cleanly at $p = 24, t = 11$, saving $1$ gate and matching exhaustive case $(18, 7)$). For `c26D11`, $Q_{\mathrm{unrank}}(26, 11) = 6{,}509$ and $G_Q = 6{,}509 + 26 = 6{,}535$.

`costs.small_case_test()` exhaustively verifies `build_unrank_plain` across ALL ranks of $(14, 7)$, $(15, 7)$, $(16, 7)$, and $(18, 7)$ (covering 100% of branches including `pm2_plain_partial_width`, `pm2_plain_no_wrap_cand`, and `stay_D_unguarded`), and runs strict single-gate ODC audits confirming `0` removable non-exempt gates exhaustively on $(15, 7)$ ($6{,}435$ ranks) and on $2{,}048$ state-stratified ranks of headline `(26, 11)`.

### 4.4 Reconstruction: $G_R = G_{\mathrm{coeff}}(m, D) + w \cdot (4 R - 1) + 3(w - 1)$

**Part 1: Exact compact coefficient subcircuit (`build_reconstruct_compact_coeff`, exact count $G_{\mathrm{coeff}}(m, D)$).**
- *Shared across both servers ($4(m - 1)$ gates):*
  - $q_{1, \mathrm{par}} = \bigoplus_{p=0}^{m-1} q_{1, p}$ via `xor_tree_interleaved`: $m - 1$ XOR gates;
  - $\beta = v_0 \oplus \bigoplus_{p=1}^{m-1} (q_{1, p} \vee v_p)$ via `xor_tree_interleaved`: $2(m - 1)$ gates;
  - $dv_t = v_t \oplus v_{t + 1}$ for $t \in [p_{\mathrm{stop}}]$: $p_{\mathrm{stop}}$ gates;
  - $\mathrm{snq}_t = \neg v_{t + 1} \wedge q_{1, t + 1}$ for $t \in \{p_{\mathrm{stop}}, \dots, n' - 1\}$: $n' - p_{\mathrm{stop}}$ gates.
  Total shared gates: $(m - 1) + 2(m - 1) + n' = 4(m - 1)$.
- *Per server $j \in \{1, 2\}$ (with $q = q_j$):*
  1. Prefix ORs $\mathrm{seen}[1] = q_0$, $\mathrm{seen}[p] = \mathrm{seen}[p - 1] \vee q_{p - 1}$ ($2 \le p \le p_{\mathrm{stop}}$): $p_{\mathrm{stop}} - 1$ gates.
  2. Pivot membership $\alpha_j = (q_0 \wedge v_0) \vee \bigvee_{p=1}^{p_\alpha - 2} ((q_p \wedge \neg\mathrm{seen}[p]) \wedge v_p) \vee (\neg\mathrm{seen}[p_\alpha - 1] \wedge v_{p_\alpha - 1})$ (using Lemma 3(4B)): $1 + 3(p_\alpha - 2) + 2 = 3 p_\alpha - 3$ gates.
  3. Compressed vectors $\tilde{v}_t = v_t \oplus (\mathrm{seen}[t + 1] \wedge dv_t)$ ($t < p_{\mathrm{stop}}$) and $v_{t + 1}$ ($t \ge p_{\mathrm{stop}}$): $2 p_{\mathrm{stop}}$ gates; $\tilde{q}_t = \mathrm{seen}[t + 1] \wedge q_{t + 1}$ ($t < p_{\mathrm{stop}}$) and $q_{t + 1}$ ($t \ge p_{\mathrm{stop}}$): $p_{\mathrm{stop}}$ gates; $\gamma_j = \neg\alpha_j \vee \beta$: $1$ gate.
  4. 0-NOT popcount threshold DP `qge` = `build_popcount_thr_range` on `[q[i] for i in _mid_out_idx(m)]` computing $\mathrm{qge}[k] = \mathbf{1}[|q| \ge k]$ for $lo = D - r = r + 1 \le k \le hi = D + r = 3r + 1$ ($hi < 2D \le m$). At step $\mathrm{idx} \in [0, m - 1]$ ($\mathrm{rem} = m - 1 - \mathrm{idx}$), DP state $k \in [1, hi]$ is active iff $k - 1 \le \mathrm{idx} \le \min(m - 1, m - 1 - lo + k)$, creating 1 AND gate (for $k \ge 2$, combining `dp[k - 1]` with `x`) at every active step and 1 OR gate at every active step with $\mathrm{idx} \ge k$. Every created wire depends on a distinct prefix-subset threshold and feeds the live outputs $\mathrm{qge}[lo..hi]$ with zero merges, giving exact closed-form live-cone gate count:
     - $k = 1$: $0$ ANDs and $m - lo$ ORs;
     - $2 \le k \le lo - 1$: $lo - 2$ thresholds, each with $(m - lo + 1)$ ANDs and $(m - lo)$ ORs, totaling $(lo - 2)(2m - 2lo + 1)$;
     - $lo \le k \le hi$: each $k$ has $(m - k + 1)$ ANDs and $(m - k)$ ORs, totaling $\sum_{k=lo}^{hi} (2m - 2k + 1) = (hi - lo + 1)(2m + 1 - lo - hi)$.
     Substituting $lo = r + 1$ and $hi = 3r + 1$ gives
     $$G_{\mathrm{qge}}(m, D) = (m - r - 1) + (r - 1)(2m - 2r - 1) + (2r + 1)(2m - 4r - 1) = (6r + 1)m - 10r^2 - 6r - 1.$$
     Using middle-out ordering `_mid_out_idx(m)` ensures every level-1 AND/OR gate mixes coordinates outside the suffix $\{p_{\mathrm{stop}}, \dots, m - 1\}$, preventing any structural merge with $\mathrm{seen}$ or $\mathrm{kge}$.
  5. Subset DP over $E \subseteq [n']$, $1 \le |E| \le r$:
     - $|E| = 1$: $\pi_{\{t\}} = \tilde{v}_t$, $\sigma_{\{t\}} = \tilde{q}_t$, $\mathrm{kge}_{\{t\}}[1] = \tilde{q}_t$, $\hat{\psi}_{\{t\}} = \alpha \wedge (\neg\tilde{v}_t \wedge \tilde{q}_t)$ (reusing $\mathrm{snq}_t$ for $t \ge p_{\mathrm{stop}}$): $p_{\mathrm{stop}} + n'$ gates.
       Note that $(p_{\mathrm{stop}} - 1) + (3 p_\alpha - 3) + (3 p_{\mathrm{stop}} + 1) + (p_{\mathrm{stop}} + n') = 5(m - r - 1) + 3(m - r - 2) + (m - 1) - 3 = 9m - 8r - 15$.
     - $2 \le |E| = s \le r$ ($E = E_0 \cup \{t\}$, $t = \max E$): $\pi_E$ (1 gate), $\hat{\psi}_E$ (3 gates), $\sigma_E$ (1 gate if $t < n' - \max(0, r - 1 - s)$), and threshold indicators $\mathrm{kge}_E[u] = \mathbf{1}[\sum_{i \in E} \tilde{q}_i \ge u]$ for $1 \le u \le s$: $1$ OR for $u = 1$, $2$ gates (1 AND + 1 OR) for $2 \le u \le s - 1$, and $1$ AND for $u = s$, totaling $2s - 2$ gates for $\mathrm{kge}_E$ and $4 + (2s - 2) = 2s + 2$ gates per $E$ (plus $\sigma_E$). Summing gives $G_{\mathrm{DP}}(m, D)$.
  6. *Top-$r$ server-2 parity sharing ($\Delta_{\mathrm{par}}(r)$ saved gates):* On server 2, whenever $\alpha_2 = 1 \wedge \pi_{2, E} = 1$ for $E \subseteq \{p_{\mathrm{stop}}, \dots, n' - 1\}$ ($r$ indices), we have $p_2^* \le p_\alpha - 1 < p_{\mathrm{stop}}$, so $\mathrm{seen}_2[t + 1] = 1$, $\tilde{v}_{2, t} = v_{t + 1} = 1$, and $\tilde{q}_{2, t} = q_{2, t + 1} = q_{1, t + 1} \oplus 1$ for all $t \in E$. Hence $\sigma_{2, E} = \sigma_{1, E} \oplus (|E| \bmod 2)$ and $\mathrm{par}_{2, E} = \mathrm{par}_{1, E} \oplus (|E| \bmod 2) \oplus 1$. Sharing $\sigma_{1, E}$ and $\mathrm{par}_{1, E}$ from server 1 saves $\Delta_{\mathrm{par}}(r) = \sum_{s=2}^{r} C(r - \max(0, r - 1 - s), s) + r$ gates. Conversely, for any $E$ with $\min E = t_0 < p_{\mathrm{stop}}$, choosing $q_{2, 0} = v_0 = 1$, $q_{2, p} = v_p$ for $p \le t_0$ (so $q_{1, 0..t_0} = 0$ and $\tilde{q}_{1, t_0} = 0$), $v_{t + 1} = 1$ for $t \in E$, and $q_{1, t + 1} = 0$ for $t \in E \setminus \{t_0\}$ (feasible since $1 + |E| \le r + 1 < D$) fixes $\alpha_2 = \pi_{2, E} = 1$ and $\sigma_{1, E} = 0$ while $\sigma_{2, E}$ varies freely with $q_{1, t_0 + 1}$, proving no gate with $\min E < p_{\mathrm{stop}}$ can be rewired to server 1.
  7. Output masking (`compute_geD` + final AND): for $s = 0$, $c_{\mathrm{eff}, j}(\emptyset) = \gamma_j \wedge \mathrm{qge}[D]$ ($1$ gate). For $1 \le s \le r$, computing $\mathrm{geD}_j(E) = \mathrm{qge}[D - s] \wedge \bigwedge_{u=1}^{s} (\neg\mathrm{kge}_E[u] \vee \mathrm{qge}[D - s + 2u])$ uses $2s$ gates (`0b1011` + `AND` per $u \in \{1, \dots, s\}$, valid since $D - s + 2u \le D + r < m$ for all $m \ge 2D$), plus $c_{\mathrm{raw}}$ ($2$ for $s \le r - 2$, $4$ for $s = r - 1$, $3$ for $s = r$) and $1$ final `AND`, totaling $G_{\mathrm{out}}(m, D)$ gates per server.
- *Exact structural merges ($-(2^r - 1 - r)$):* Every non-input gate lies in the live cone of `outs_per_server`, and by disjointness of $(q_1, q_2)$ and coordinate-set uniqueness of $\mathrm{kge}_E$, $\pi_E$, $\hat{\psi}_E$, $\sigma_E$, and `qge` (middle-out ordering), the **only** structural merges across the entire circuit are the $\sum_{s=2}^{r} C(r, s) = 2^r - 1 - r$ tail conjunctions $\pi_E$ ($E \subseteq \{p_{\mathrm{stop}}, \dots, n' - 1\}, |E| \ge 2$) shared between servers 1 and 2.

`costs.small_case_test()` directly constructs `build_reconstruct_compact_coeff` on $(14, 7)$, $(15, 7)$, $(18, 9)$ ($r = 4$), and $(22, 11)$ ($r = 5$), confirming exact live-cone count `live == allocated == coeff_compact_gates(m, D)` (`DIFF == 0`) on all four, AND runs a strict 64-DB final-protocol-output ODC audit on `Reconstruct_compact(14, 7)` confirming **`0` removable gates**.

**Part 2: Block accumulation and copy selection ($+ w \cdot (4 R - 1) + 3(w - 1)$ gates).**
Identical to standard $w$-copy reconstruction: for each copy bit $c \in [w]$, compute $2R$ masked products $c_{\mathrm{eff}, j}(E) \wedge a_{j, E, c}$ ($2 w R$ AND gates) and XOR all $2R$ masked bits ($w (2R - 1)$ XOR gates), totaling $w (4R - 1)$ gates; then select bit $c$ via $M(w, 1)$ ($3(w - 1)$ gates). Summing gives $G_R = G_{\mathrm{coeff}}(m, D) + w (4R - 1) + 3(w - 1)$.

---

## 5. Exact numerical evaluation at $n = 10^{12}$ (`4 * c26D11`)

For `c26D11` ($m = 26, D = 11, (m_A, m_B, m_{\mathrm{lo}}) = (10, 7, 9)$, $r = 5$, $n' = 25$, $p_{\mathrm{stop}} = 20$, $p_\alpha = 19$, $w = 32768$):
- $M = C(26, 11) = 7{,}726{,}160 \implies n_0 = 32768 \times 7{,}726{,}160 = 253{,}170{,}810{,}880$ bits.
- $V_{\ge 11}(26) = 56{,}138{,}592 \implies S_1 = S_2 = 32768 \times 56{,}138{,}592 = 1{,}839{,}549{,}382{,}656$ bits ($W_{\mathrm{bits}} = 26$, $\mathrm{tz}_A = 0$, $\max w_B = 16$, $k_{\mathrm{hi}} = 8$).
- $R_1 = R_2 = B_1 = B_2 = V(25, 5) = 68{,}406 \implies U_1 = U_2 = C_{a, 1} = C_{a, 2} = 32768 \times 68{,}406 = 2{,}241{,}527{,}808$.
- $G_{A, 1} = G_{A, 2} = \text{answer\_compact\_gates}(26, 11, 10, 7, 9) = 21{,}995{,}915$ (only $0.981\%$ of $U_j$!).
- $Z(26, 11) = 532{,}536{,}752 \implies G_{P, 1} = G_{P, 2} = 32768 \times 532{,}536{,}752 = 17{,}450{,}164{,}289{,}536$.
- $C_{q, 1} = C_{q, 2} = 26$; $Q_{\mathrm{unrank}}(26, 11) = 6{,}509 \implies G_Q = 6{,}535$.
- $G_{\mathrm{qge}}(26, 11) = 525$, $\Delta_{\mathrm{par}}(5) = 18$, $G_{\mathrm{coeff}}(26, 11) = 3{,}568{,}490 \implies G_R = 3{,}568{,}490 + 32768 \cdot (4 \cdot 68{,}406 - 1) + 3 \cdot 32767 = 8{,}969{,}745{,}255$.

Under the `copies` conversion (`rules.md §4.1`) with $a = 4$ copies of `c26D11` ($4 \cdot n_0 = 1{,}012{,}683{,}243{,}520 \ge 10^{12}$, query shared across copies, copy-selection `M(4, 1)` + index-split overhead $= 173$ gates computed by `checkers/depir_point.py`):
- $W = 4 \cdot (2{,}241{,}527{,}808 + 21{,}995{,}915) = 9{,}054{,}094{,}892$,
- $S = 4 \cdot 1{,}839{,}549{,}382{,}656 = 7{,}358{,}197{,}530{,}624$ ($7.3582\, n \le 8n$),
- $C = 26 + 4 \cdot 2{,}241{,}527{,}808 = 8{,}966{,}111{,}258$,
- $L = 6{,}535 + 4 \cdot 8{,}969{,}745{,}255 + 173 = 35{,}878{,}987{,}728$,
- $P = 4 \cdot (1{,}839{,}549{,}382{,}656 + 17{,}450{,}164{,}289{,}536) = 77{,}158{,}854{,}688{,}768$.

---

## 6. Verification (`costs.py` `small_case_test` and ODC audits)

Running `python3 costs.py` with `{"mode": "small_case_test", "k": 12}` in the Docker sandbox verifies:
1. **100% branch coverage (Query & Answer):** Every branch of `build_unrank_plain`, `_min_other_at_pm2_plain`, and `build_answer_compact` (`tz_A == 0` vs `tz_A > 0`, `omit_top_carry_and` True vs False) executed at `c26D11` (including `pm2_plain_partial_width`, `pm2_plain_no_wrap_cand`, and `stay_D_unguarded`) is covered by the exhaustively evaluated `UNRANK_SMALL_CASES` `[(14, 7), (15, 7), (16, 7), (18, 7)]` and `ANSWER_SMALL_CASES` `[(14, 7, 5, 3, 6), (15, 7, 5, 4, 6), (16, 7, 5, 5, 6)]`.
2. **Exhaustive `build_unrank_plain` evaluation:** All $M$ ranks of $(14, 7)$, $(15, 7)$, $(16, 7)$, and $(18, 7)$ ($49{,}743$ ranks total) match direct colex unranking bit-for-bit, plus 128 boundary/random ranks on headline $(26, 11)$.
3. **100% Exhaustive $2^m$ `build_answer_compact` evaluation + `DIFF == 0` decomposition:** On ALL three `ANSWER_SMALL_CASES` $(14, 7; 5, 3, 6)$, $(15, 7; 5, 4, 6)$, and $(16, 7; 5, 5, 6)$ (all strictly inside the admissible theorem range), verifies `build_answer_compact.size() == answer_compact_gates`, universal in-bounds `< V_ge(m, D)`, and exact rank equality on every $|q \oplus 1_{\phi(E)}| \ge D$ across ALL $2^{14} + 2^{15} + 2^{16} = 114{,}688$ queries exhaustively.
4. **Exhaustive `build_popcount_thr_range` (`G_qge`) evaluation:** Exhaustively evaluates `build_popcount_thr_range` on all $2^{14} = 16{,}384$ inputs of $(14, 7)$ and all $2^{15} = 32{,}768$ inputs of $(15, 7)$, verifying bit-for-bit threshold equality and exact match against closed-form $(6r + 1)m - 10r^2 - 6r - 1$ (plus exact live-cone count verification on $(18, 9)$, $(22, 11)$, and headline $(26, 11)$).
5. **End-to-end PIR retrieval:** Full built circuits `Preprocess_compact` + `Unrank` + `Coin-Mask` + `Answer_compact` + `Reconstruct_compact` recover every tested record across 64 random databases on $(14, 7; 5, 3, 6)$ and $(15, 7; 5, 4, 6)$, plus exact live-cone `Reconstruct_compact` count verification on $(18, 9)$ and $(22, 11)$.
6. **Strict in-sandbox ODC audits:**
   - `build_unrank_plain(15, 7)` exhaustive ($6{,}435$ ranks): `0` non-exempt removable gates.
   - `build_unrank_plain(26, 11)` state-stratified ($2{,}048$ ranks): `0` non-exempt removable gates.
   - `build_answer_compact(14, 7; 5, 3, 6)` exhaustive ($16{,}384$ queries): `0` non-exempt removable gates.
   - Headline `c26D11` `HI_ADD` / `BLK_ADD` exhaustive $2^{17} = 131{,}072$-state carry-reachability audit: all active carries take both values $\{0, 1\}$ and the top carry AND gate is non-removable.
   - `build_reconstruct_compact_coeff(14, 7)` strict 64-DB final-protocol-output ODC audit evaluated directly against the **actual outputs of `build_answer_compact(14, 7; 5, 3, 6)`** on `Preprocess_compact(14, 7)`: `0` removable gates.

---

## 7. Relation to prior work

Builds on plain binary finite-difference two-server PIR (Chor–Goldreich–Kushilevitz–Sudan 1998, Beimel–Ishai–Kushilevitz–Raymond 2002), our prior accepted plain binary FD submission (`1c3c1b5d-c969-439f-9845-593db5fb8bb6`, `3*b26D9 + 1*b28D11`), and top-$r$ server-2 parity sharing (`df4fad30-90ec-473f-b7bb-863f855cd7df`, `3*w26D7 + 1*w28D11`). Applying compact $\mathrm{rank}_{\ge D}(y)$ storage at $(m, D) = (26, 11)$ reduces per-copy storage from $2^{26} w = 2.199\text{ Tbits}$ to $V_{\ge 11}(26) w = 1.840\text{ Tbits}$ ($-16.35\%$), allowing $4$ copies of `c26D11` to fit inside the $S \le 8n$ regime ($S = 7.358n$) and cutting server work $W$ by $26.96\%$ ($9.054\text{B}$ vs $12.395\text{B}$) compared to the prior $S \le 8n$ record `5*b23D9 + 6*b25D11` (`17c91f8b-b975-4a11-beee-34f67f2a9689`).
