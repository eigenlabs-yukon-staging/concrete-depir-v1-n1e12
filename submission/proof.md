# Plain + Weighted Binary Finite-Difference Direct Sum (`1*b30D9 + 1*w30D9`, $S \le 128n$ Record)

*(Self-contained proof for `rules.md` revision 6.4, grid size $n = 10^{12}$ bits, block width $w = 32768 = 4\text{ KiB}$.)*

Notation: $w = 32768$. $C(a, b) = \binom{a}{b}$ ($0$ if $b < 0$ or $b > a$). $V(m, r) = \sum_{s=0}^{r} C(m, s)$ ($0$ if $r < 0$). $[m] = \{0, \dots, m - 1\}$. For $U \subseteq [m]$, $1_U \in \{0, 1\}^m$ is its indicator vector and $\mathrm{int}(y) = \sum_p y_p 2^p$. All bit arithmetic is over $\mathbb{F}_2$; $\oplus$ denotes XOR and $e_p$ denotes the $p$-th standard basis vector.
$$Z(m, d) = \sum_{p=0}^{m-1} \sum_{t=1}^{\min(d, m - p)} C(m - p - 1, t - 1)\,\bigl(2^p - V(p, d - t)\bigr).$$

---

## 0. Main Theorems and Headline Direct Sum at $n = 10^{12}$

We combine two perfectly correct ($\varepsilon_c = 0$), perfectly private ($\varepsilon_p = 0$) binary finite-difference PIR protocols with single-coordinate $p^*$ Euler-parity elimination, sharp DS-aware boundary cutoffs, and verbatim `E + M` deterministic colex unranking via the `direct_sum` conversion (`rules.md` §4.4):

**Theorem A (Plain Binary Finite-Difference PIR with $p^*$ Elimination, `b{m}D{D}`).** Let $m$ and $D$ be integers with $D$ odd and $7 \le D \le (m - 1) / 2$. Put $r = (D - 1) / 2 \ge 3$, $n' = m - 1$, $p_{\mathrm{stop}} = m - r - 1$, $p_\alpha = m - r - 2$, $t_{qt} = m - r - 3$, $M = C(m, D)$, and $R = V(n', r)$. There exists a two-server PIR protocol for $n_0 = w \cdot M$ bits with $\varepsilon_c = \varepsilon_p = 0$ and identical per-server costs:
- $S_j = w \cdot 2^m$, $R_j = B_j = V(n', r)$, $U_j = w \cdot R_j$, $G_{A, j} = 4 m - 3 r - 6$, $G_{P, j} = w \cdot Z(m, D)$, $C_{q, j} = m$, $C_{a, j} = w \cdot R_j$;
- $G_Q = Q_{\mathrm{unrank}}^{\mathrm{plain}}(m, D) + m$, $G_R = G_{\mathrm{coeff}}^{\mathrm{plain}}(m, D) + w(4 R - 1) + 3(w - 1)$, where
  $$G_{\mathrm{coeff}}^{\mathrm{plain}}(m, D) = (4 m - 4) + 2\bigl(L_{\mathrm{lin}} + G_{\mathrm{DP}} + G_{\mathrm{sl0}}\bigr) - (2^r - 1 - r),$$
  with $L_{\mathrm{lin}} = 9 m - 8 r - 16$, $G_{\mathrm{DP}} = 4 \sum_{s=2}^{r} C(n', s) + \sum_{s=2}^{r} C(n' - \max(0, r - 1 - s), s)$, and $G_{\mathrm{sl0}} = 2 \sum_{s=1}^{r - 2} C(n', s) + 4 C(n', r - 1) + 3 C(n', r)$.

**Theorem B (Weighted Binary Finite-Difference PIR with $p^*$ Elimination, `w{m1}D{D}`).** Let $m_1$ and $D$ be integers with $D$ odd and $7 \le D \le m_1 / 2$. Put $r = (D - 1) / 2 \ge 3$, $n' = m_1 - 1$, $p_{\mathrm{stop}} = m_1 - r + 1$, $p_\alpha = m_1 - r$, $t_{qt} = m_1 - r - 1$, $M = C(m_1, D) + C(m_1, D - 2)$, and $R = V(n', r) + V(n', r - 2)$. There exists a two-server PIR protocol for $n_0 = w \cdot M$ bits with $\varepsilon_c = \varepsilon_p = 0$ and identical per-server costs:
- $S_j = w \cdot 2^{m_1 + 1}$, $R_j = B_j = V(n', r) + V(n', r - 2)$, $U_j = w \cdot R_j$, $G_{A, j} = 4 m_1 - 3 r + 1$, $G_{P, j} = w \cdot \bigl(Z(m_1, D) + Z(m_1, D - 2) + 2^{m_1} - V(m_1, D - 1)\bigr)$, $C_{q, j} = m_1 + 1$, $C_{a, j} = w \cdot R_j$;
- $G_Q = Q_{\mathrm{unrank}}^{\mathrm{wt}}(m_1, D) + (m_1 + 1)$, $G_R = G_{\mathrm{coeff}}^{\mathrm{wt}}(m_1, D) + w(4 R - 1) + 3(w - 1)$, where
  $$G_{\mathrm{coeff}}^{\mathrm{wt}}(m_1, D) = (4 m_1 - 4) + 2\bigl(L_{\mathrm{lin}} + G_{\mathrm{DP}} + G_{\mathrm{sl0}} + G_{\mathrm{sl1}}\bigr) - \bigl(2^{r - 2} - 1 - (r - 2)\bigr),$$
  with $L_{\mathrm{lin}} = 9 m_1 - 8 r$, $G_{\mathrm{DP}} = 4 \sum_{s=2}^{r} C(n', s) + \sum_{s=2}^{r} C(n' - \max(0, r - 3 - s), s)$, $G_{\mathrm{sl0}} = 2 \sum_{s=1}^{r - 2} C(n', s) + 4 C(n', r - 1) + 3 C(n', r)$, and $G_{\mathrm{sl1}} = 2 + 3 n'$ (if $r = 3$) or $1 + \sum_{s=1}^{r - 4} C(n', s) + 5 C(n', r - 3) + 4 C(n', r - 2)$ (if $r \ge 4$).

**Headline direct sum at $n = 10^{12}$ (`1*b30D9 + 1*w30D9`, capacity $1{,}004{,}342{,}476{,}800 \ge 10^{12}$):**
$$(W, S, C, L, P) = (1{,}838{,}874{,}835,\; 105{,}553{,}116{,}266{,}496,\; 1{,}838{,}874{,}685,\; 7{,}356{,}555{,}078,\; 1{,}005{,}875{,}177{,}357{,}312),$$
establishing a new **$S \le 128\,n$ regime record** ($S \approx 105.55\,n \le 128\,n$) with $W$ **$25.28\%$ lower** than our accepted $S \le 64\,n$ frontier (`1*b26D7 + 3*b29D9`, $W = 2{,}460{,}877{,}183$).

---

## 1. Proof of Theorem A: Plain Binary Finite-Difference PIR (`b{m}D{D}`)

### 1.1 Polynomial encoding, protocol, correctness ($\varepsilon_c = 0$), and privacy ($\varepsilon_p = 0$)
Order $\mathcal{M} = \{S \subseteq [m] : |S| = D\}$ in colex order ($0, \dots, M - 1$). Index $i \in [w M]$ splits by pure wiring into copy $c = i \bmod w$ (low 15 bits) and rank $s = \lfloor i / w \rfloor \in [M]$ naming $S$ with indicator $v = 1_S \in \{0, 1\}^m$. Copy $c$ defines $f_c(y) = \bigoplus_{|T| = D} a^c_T \prod_{p \in T} y_p$ on $\{0, 1\}^m$, and both servers store $DS_1 = DS_2 \in \{0, 1\}^{w \cdot 2^m}$ with block $\mathrm{int}(y)$ holding $(f_0(y), \dots, f_{w - 1}(y))$. Note $f_c(y) = 0$ identically whenever $|y| < D = 2r + 1$.
- **Query:** Compute $v = 1_S$ via `build_unrank_plain(m, D)`, pick uniform coins $z \in \{0, 1\}^m$, send $q_1 = z$ ($0$ gates) and $q_2 = z \oplus v$ ($m$ XORs), and keep state $(v, q_1, q_2, c)$. Both $q_1, q_2$ are identically uniform on $\{0, 1\}^m$, so $\varepsilon_p = 0$.
- **Finite difference & Euler-parity $p^*$ elimination:** By standard multilinear finite differences over $\mathbb{F}_2$, $\bigoplus_{U \subseteq S} f_c(z \oplus 1_U) = a^c_S$. Because $|S| = 2r + 1$ is odd, every $U \subseteq S$ satisfies $|U| \le r$ or $|S \setminus U| \le r$ exclusively, so $\Sigma_1 \oplus \Sigma_2 = a^c_S$ where $\Sigma_j = \bigoplus_{E \subseteq S, |E| \le r} f_c(q_j \oplus 1_E)$. Because $f_c$ is homogeneous of odd degree $D$, $\bigoplus_{p \in \mathrm{supp}(y)} f_c(y \oplus e_p) = ((|y| - 1) \bmod 2) f_c(y)$ for all $y \in \{0, 1\}^m$. Defining pivot $p^* = \min\{p \in [m] : q_p = 1\}$ (or $m - 1$ if $q = 0^m$) and order-preserving map $\phi_{p^*} : [n'] \to [m] \setminus \{p^*\}$, substituting Euler's identity for every $E = E' \cup \{p^*\} \subseteq S$ ($|E'| \le r - 1$) eliminates $p^*$ completely and expresses $\Sigma_j = \bigoplus_{E \subseteq [n'], |E| \le r} c(F) f_c(q \oplus 1_F)$ with $F = \phi_{p^*}(E)$, $\alpha = v_{p^*}$, $q_{\mathrm{par}} = |q| \bmod 2$, $\beta = \bigoplus_{p=0}^{m-1} (q_p \vee v_p)$:
  - $|F \setminus S| \ge 2 \implies c(F) = 0$; $F \setminus S = \{p_0\} \implies c(F) = \alpha \wedge q_{p_0}$;
  - $F \subseteq S, \alpha = 0 \implies c(F) = 1$;
  - $F \subseteq S, \alpha = 1 \implies c(F) = 1 \oplus \bigoplus_{p \in F} q_p$ ($|F| = r$), $q_{\mathrm{par}} \oplus (|F| \bmod 2) \oplus \bigoplus_{p \in F} q_p$ ($|F| = r - 1$), and $\beta$ ($|F| \le r - 2$).
  Cross-server identities: $q_{2, \mathrm{par}} = \neg q_{1, \mathrm{par}}$; $\beta_1 = \beta_2 = \beta$; and replacing $q_{1, 0} \vee v_0$ by $v_0$ in $\beta$ preserves all outputs (differs only when $q_{1, 0} = 1, v_0 = 0 \implies \alpha_1 = \alpha_2 = 0$).
- **Sharp DS-aware boundary cutoffs ($p_{\mathrm{stop}} = m - r - 1, p_\alpha = m - r - 2, t_{qt} = m - r - 3$):**
  - **(A)** Whenever $\mathrm{seen}[p] = 0$ for $p > p_{\mathrm{stop}}$, $|q| \le r$, so every ball address has weight $\le 2r < D$ ($DS = 0$). At $p = p_{\mathrm{stop}}$, $q_p \vee \neg \mathrm{seen}[p]$ differs from $q_p$ only when $\mathrm{seen}[p] = q_p = 0$ ($|q| \le r$, all zero blocks), and $\neg(q_p \wedge \mathrm{seen}[p])$ differs from $\neg q_p$ only when $\mathrm{seen}[p] = 0, q_p = 1$ ($p^* = p$, so $p \in E$ shifts to $p + 1$ and leaves weight $\le 2r < D$).
  - **(B)** Whenever $\mathrm{seen}[p_\alpha] = 0$, $|q| \le r + 2$; only $|E| \in \{r - 1, r\}$ with all $\phi(E)$ on $q_p = 0$ can reach weight $\ge 2r + 1$, where $\sigma_E = \psi_E = 0$ and $c(F) = 1$ identically for $\alpha \in \{0, 1\}$. Thus stopping $\alpha_j$ at $p < p_\alpha$ and setting $\tilde{q}_t = q_{t + 1}$ for $t \ge t_{qt}$ (since $\tilde{q}_t$ acts only when $\alpha_j = 1$, where $\mathrm{seen}[p_\alpha] = 1$) preserves $\mathsf{Reconstruct}$ identically ($\varepsilon_c = 0$).

### 1.2 Explicit circuits and exact gate counts (Theorem A)
1. **Preprocess (`build_preprocess_plain`, $G_{P, j} = w \cdot Z(m, D)$):** Per copy $c \in [w]$, run the $m$-step subset zeta transform on degree-$D$ monomials: exact $Z(m, D)$ XOR gates on distinct supports; every block is read at $q_j = y, E = \emptyset$.
2. **Answer (`build_answer_plain`, $G_{A, j} = 4 m - 3 r - 6$):** Prefix ORs $\mathrm{seen}[2..p_{\mathrm{stop}}]$ ($p_{\mathrm{stop}} - 1$ gates); coordinate wires at $1 \le p < p_{\mathrm{stop}}$ ($3(p_{\mathrm{stop}} - 1)$ gates: `0b1101`, `XOR`, `0b0111`), $p = p_{\mathrm{stop}}$ ($2$ gates: `XOR`, direct-address `NOT`), and $p > p_{\mathrm{stop}}$ ($r$ direct-address `NOT`s). Total: $(m - r - 2) + 3(m - r - 2) + 2 + r = 4 m - 3 r - 6$. All $R = V(n', r)$ addresses are distinct whenever $\mathrm{seen}[p_{\mathrm{stop}}] = 1$ ($B_j = R_j, U_j = w R_j$). Exhaustive DS-aware ODC scan on `(15, 7)` ($32{,}768$ queries) confirms `0` removable gates.
3. **Query (`build_unrank_plain` + $m$ coin XORs, $G_Q = Q_{\mathrm{unrank}}^{\mathrm{plain}}(m, D) + m$):** Built with verbatim `checkers/reference_circuits.py` `Circuit`, $E$ (`add_constant`), and $M$ (`build_mux_tree`), plus 1-hot state transitions from $p = m - 1$ down to $0$:
   - Top step ($p = m - 1$): $E(2^b, C(m - 1, D))$ on $s_{\mathrm{in}}$ gives $(\mathrm{diff}_{\mathrm{top}}, v_{m - 1})$; set $b_{\mathrm{next}} = \lceil \log_2 C(m - 1, D) \rceil$, $r_{\mathrm{top}} = \lceil \log_2 C(m - 1, D - 1) \rceil$, overwrite $s[:r_{\mathrm{top}}]$ via $M(2, r_{\mathrm{top}})$ with selector $v_{m - 1}$, and set $\tau = \{D: (v_{m - 1}, 1), D - 1: (v_{m - 1}, 0)\}$.
   - Loop ($p = m - 2$ down to $0$): for each active $t \in \mathrm{dom}(\tau)$, if $t = p + 1$ set $\mathrm{take}_t = \tau_t$; else invoke $E(2^{w_t}, C(p, t))$ on $s[:w_t]$ ($w_t = \lceil \log_2 C(p + 1, t) \rceil$) to get $(\mathrm{diff}_t, \mathrm{ge}_t)$:
     - Set $\mathrm{take}_t = \mathrm{ge}_t$ if $p = m - 2, t = D$, $r_{\mathrm{top}} = b_{\mathrm{next}}$, and $C(m - 1, D - 1) \le C(m - 2, D)$; else $\mathrm{take}_t = \tau_t \wedge \mathrm{ge}_t$.
     - **Exact $p = m - 2$ unguarded `stay[D]` refinement:** For $p > 0$, if $p = m - 2, t = D$, and $M_{\min}(m, D) \ge C(m - 2, D)$, where $M_{\min}(m, D)$ is the exact minimum of $((s_{\mathrm{old}} \mathbin{\&} \mathrm{mask}_{\mathrm{hi}}) + (s_{\mathrm{old}} - C(m - 1, D)))$ over $s_{\mathrm{old}} \in [C(m - 1, D), C(m, D))$ ($w_D = \lceil \log_2 C(m - 1, D) \rceil$, $r_{\mathrm{top}} = \min(w_D, \lceil \log_2 C(m - 1, D - 1) \rceil)$, $\mathrm{mask}_{\mathrm{hi}} = (2^{w_D} - 1) \oplus (2^{r_{\mathrm{top}}} - 1)$): $0$ if $w_D \le r_{\mathrm{top}}$, and otherwise $\min\bigl((q_{\mathrm{lo}} 2^{r_{\mathrm{top}}}) \mathbin{\&} \mathrm{mask}_{\mathrm{hi}},\; 2^{w_D} - C(m - 1, D)\bigr)$ (including the second term iff $q_{\mathrm{lo}} < 2^{w_D - r_{\mathrm{top}}} \le q_{\mathrm{hi}}$, where $q_{\mathrm{lo}} = \lfloor C(m - 1, D) / 2^{r_{\mathrm{top}}} \rfloor$ and $q_{\mathrm{hi}} = \lfloor (C(m, D) - 1) / 2^{r_{\mathrm{top}}} \rfloor$, since $C(m, D) \le 2 C(m - 1, D) \le 2^{w_D + 1}$ wraps modulo $2^{w_D}$ at most once). Whenever $v_{m - 1} = 1$, $s[:w_D] \ge M_{\min}(m, D) \ge C(m - 2, D)$, so $v_{m - 1} \implies \mathrm{ge}_D$ and therefore $\mathrm{stay}_D = \neg v_{m - 1} \wedge \neg \mathrm{ge}_D = \neg \mathrm{ge}_D$ (signed literal `(ge_D, 1)`, $0$ gates!). Otherwise $\mathrm{stay}_t = \tau_t \wedge \neg \mathrm{ge}_t$.
     - Output $v_p = \bigvee_t \mathrm{take}_t$, update $\tau'_t = \mathrm{stay}_t \vee \mathrm{take}_{t + 1}$, and update $s[:r_t]$ via $M(2, r_t)$ for $2 \le t \le p$.
   - Followed by $m$ coin XORs $q_{2, p} = z_p \oplus v_p$ (distinct fresh coin wires -> $+ m$ gates exactly).
   - At `(30, 9)`: $M_{\min}(30, 9) = 2^{23} = 8{,}388{,}608 \ge 6{,}906{,}900 = C(28, 9)$, saving the sole removable `NOR(v_29, ge_9)` gate -> $Q_{\mathrm{unrank}}^{\mathrm{plain}}(30, 9) = 8{,}263$, $G_Q = 8{,}293$ (verified `0` non-exempt removable gates across 2,048 stratified ranks; small case `(18, 7)` hits the same branch and is verified exhaustively on all $31{,}824$ ranks!).
4. **Reconstruct (`build_reconstruct_coeff_plain` + accumulation + $M(w, 1)$):** Shared $4 m - 4$ gates (`xor_tree_interleaved` for $q_{1, \mathrm{par}}$ and $\beta$, $dv_t$, $\mathrm{snq}_t$); per-server linear ($L_{\mathrm{lin}} = 9 m - 8 r - 16$), subset DP ($G_{\mathrm{DP}}$ with dead-free $\mathrm{sig\_limit}(s) = n' - \max(0, r - 1 - s)$), and slice-0 outputs ($G_{\mathrm{sl0}}$), minus the exact $2^r - 1 - r$ tail-$\pi_E$ structural merges ($E \subseteq \{p_{\mathrm{stop}}, \dots, n' - 1\}, |E| \ge 2$). Plus $w(4 R - 1) + 3(w - 1)$ accumulation and $M(w, 1)$ bit selection.

---

## 2. Proof of Theorem B: Weighted Binary Finite-Difference PIR (`w{m1}D{D}`)

### 2.1 Weighted polynomial encoding, protocol, correctness ($\varepsilon_c = 0$), and privacy ($\varepsilon_p = 0$)
Assign weight $1$ to coordinates $0, \dots, m_1 - 1$ and weight $2$ to coordinate $m_1$. Let $\mathcal{M} = \{S \subseteq [m_1 + 1] : |S \cap [m_1]| + 2 \cdot \mathbf{1}[m_1 \in S] = D\}$, partitioning into Type 0 ($m_1 \notin S, |S| = D$, ranks $0 \dots C(m_1, D) - 1$) and Type 1 ($m_1 \in S, |S \cap [m_1]| = D - 2$, ranks $C(m_1, D) \dots M - 1$). Copy $c \in [w]$ defines $f_c(y, y_{m_1}) = f_{c, 0}(y) \oplus y_{m_1} f_{c, 1}(y)$ on $\{0, 1\}^{m_1} \times \{0, 1\}$, where $\deg(f_{c, 0}) = D$ (odd) and $\deg(f_{c, 1}) = D - 2$ (odd). Both servers store $DS_1 = DS_2 \in \{0, 1\}^{w \cdot 2^{m_1 + 1}}$ at block $\mathrm{int}(y) + y_{m_1} 2^{m_1}$. Note $f_c(y, 0) = 0$ if $|y| < D$ and $f_c(y, 1) = 0$ if $|y| < D - 2$.
- **Query:** Compute $v = 1_S$ via `build_unrank_weighted(m1, D)`, mask with uniform coins $z \in \{0, 1\}^{m_1 + 1}$ ($q_1 = z$, $q_2 = z \oplus v$, $m_1 + 1$ XORs, $\varepsilon_p = 0$).
- **Weighted ball partition & Euler-parity $p^*$ elimination:** Every $U \subseteq S$ has $\mathrm{wt}(U) + \mathrm{wt}(S \setminus U) = D = 2r + 1$, so exclusively $\mathrm{wt}(U) \le r$ or $\mathrm{wt}(S \setminus U) \le r$. On slice $0$ ($m_1 \notin U$, $b = 0$) the weight-1 radius is $r$; on slice $1$ ($m_1 \in U$, $b = 1$) the weight-1 radius is $r - 2$. Because **both** $f_{c, 0}$ and $f_{c, 1}$ are homogeneous of odd degree in $y \in \{0, 1\}^{m_1}$, Euler's parity identity $\bigoplus_{p \in \mathrm{supp}(y)} f_c(y \oplus e_p, y_{m_1}) = ((|y| - 1) \bmod 2) f_c(y, y_{m_1})$ holds identically on **both** slices! Applying pivot $p^* = \min\{p \in [m_1] : q_p = 1\}$ (or $m_1 - 1$ if $q_{0..m_1-1} = 0$) eliminates $p^*$ on both slices simultaneously, reducing per-server reads to $R = V(n', r) + V(n', r - 2)$ with identical coefficient formula (with radius $R_0 = r$ on slice $0$ and $R_1 = r - 2$ gated by $v_{m_1}$ on slice $1$).
- **Sharp DS-aware boundary cutoffs ($p_{\mathrm{stop}} = m_1 - r + 1, p_\alpha = m_1 - r, t_{qt} = m_1 - r - 1$):** Since slice $1$ vanishes for $|y| < D - 2 = 2r - 1$ (2 lower than $D$), shifting the three cutoffs up by $+2$ preserves every non-zero block on both slices identically ($\varepsilon_c = 0$).

### 2.2 Explicit circuits and exact gate counts (Theorem B)
1. **Preprocess (`build_preprocess_weighted`):** Per copy, run the $m_1$-step zeta transform on $f_{c, 0}$ ($Z(m_1, D)$ XORs) and $f_{c, 1}$ ($Z(m_1, D - 2)$ XORs), then XOR $f_{c, 0}(y) \oplus f_{c, 1}(y)$ on every $y$ with $|y| \ge D$ ($2^{m_1} - V(m_1, D - 1)$ XORs). Total: $G_{P, j} = w \cdot (Z(m_1, D) + Z(m_1, D - 2) + 2^{m_1} - V(m_1, D - 1))$.
2. **Answer (`build_answer_weighted`, $G_{A, j} = 4 m_1 - 3 r + 1$):** Same structure as Theorem A with $p_{\mathrm{stop}} = m_1 - r + 1$, plus $1$ direct-address `NOT` gate $\neg q_{m_1}$ for slice $1$: $(m_1 - r) + 3(m_1 - r) + 2 + (r - 2) + 1 = 4 m_1 - 3 r + 1$ gates. Exhaustive DS-aware ODC scan on `(14, 7)` ($32{,}768$ queries) confirms `0` removable gates.
3. **Query (`build_unrank_weighted` + $(m_1 + 1)$ coin XORs, $G_Q = Q_{\mathrm{unrank}}^{\mathrm{wt}}(m_1, D) + m_1 + 1$):** Top step ($p = m_1$) compares $s_{\mathrm{in}} \ge C(m_1, D)$ via $E$ and selects $s$ via $M(2, \lceil \log_2 C(m_1, D) \rceil)$, initializing $\tau = \{D: (v_{m_1}, 1), D - 2: (v_{m_1}, 0)\}$; main loop ($p = m_1 - 1$ down to $0$) runs verbatim $E$ + $M$ 1-hot transitions. At $t = D$, $\mathrm{take}_D = \mathrm{ge}_D$ (unguarded) iff either (a) $p = m_1 - 1$ and $C(m_1, D - 2) \le C(m_1 - 1, D)$, or (b) $p = m_1 - 2$ and $B_{\mathrm{pm2}}(m_1, D) = \max(b_1, b_2, b_3) < C(m_1 - 2, D)$, where $b_1 = C(m_1 - 1, D - 2) - 1$ (Type-1 stay), $b_2 = \max_{s_{\mathrm{old}} \in [C(m_1 - 1, D - 2), C(m_1, D - 2))} ((s_{\mathrm{old}} \mathbin{\&} \mathrm{mask}_1) + (s_{\mathrm{old}} - C(m_1 - 1, D - 2)))$ (Type-1 take overwriting low $r_1 = \min(w_D, \lceil \log_2 C(m_1 - 1, D - 3) \rceil)$ bits), and $b_3 = \max_{s_{\mathrm{old}} \in [C(m_1 - 1, D), C(m_1, D))} ((s_{\mathrm{old}} \mathbin{\&} \mathrm{mask}_0) + (s_{\mathrm{old}} - C(m_1 - 1, D)))$ (Type-0 take overwriting low $r_0 = \min(w_D, \lceil \log_2 C(m_1 - 1, D - 1) \rceil)$ bits), each evaluated exactly in $O(1)$ time (`_max_partial_update`, checking the final block $q_{\mathrm{hi}}$ and pre-wrap block $2^{w_D - r} - 1$ since $C(m_1, D) \le 2^{w_D + 1}$). These three cases exhaust all $\tau_D = 0$ transitions leaving $p = m_1 - 1$, guaranteeing $\mathrm{ge}_D = 0$ whenever $\tau_D = 0$ for all admissible $7 \le D \le m_1 / 2$. At `(30, 9)`: $Q_{\mathrm{unrank}}^{\mathrm{wt}}(30, 9) = 9{,}079$, $G_Q = 9{,}110$ (`0` non-exempt removable gates across 2,048 stratified ranks).
4. **Reconstruct (`build_reconstruct_coeff_weighted` + accumulation + $M(w, 1)$):** Shared $4 m_1 - 4$ gates; per-server linear ($L_{\mathrm{lin}} = 9 m_1 - 8 r$), dead-free subset DP ($G_{\mathrm{DP}}$ with $\mathrm{sig\_limit}(s) = n' - \max(0, r - 3 - s)$), slice-0 outputs ($G_{\mathrm{sl0}}$), and $v_{m_1}$-gated slice-1 outputs ($G_{\mathrm{sl1}}$), minus the exact $2^{r - 2} - 1 - (r - 2)$ tail-$\pi_E$ structural merges ($E \subseteq \{p_{\mathrm{stop}}, \dots, n' - 1\}, |E| \ge 2$). Plus $w(4 R - 1) + 3(w - 1)$.

---

## 3. Exact Evaluation at $n = 10^{12}$ (`direct_sum`: `1*b30D9 + 1*w30D9`)

1. **Component `b30D9` (Theorem A, $m = 30, D = 9, r = 4, n' = 29, p_{\mathrm{stop}} = 25, p_\alpha = 24, t_{qt} = 23$):**
   - $n_0 = 32768 \cdot 14{,}307{,}150 = 468{,}816{,}691{,}200$.
   - $S = 32768 \cdot 2^{30} = 35{,}184{,}372{,}088{,}832$; $R = B = V(29, 4) = 27{,}841$; $U = 912{,}293{,}888$; $G_A = 4 \cdot 30 - 3 \cdot 4 - 6 = 102$.
   - $G_P = 32768 \cdot 9{,}456{,}999{,}633 = 309{,}886{,}963{,}974{,}144$.
   - $C_q = 30, C_a = 912{,}293{,}888$; $Q_{\mathrm{unrank}}^{\mathrm{plain}}(30, 9) = 8{,}263 \implies G_Q = 8{,}293$; $G_{\mathrm{coeff}}^{\mathrm{plain}} = 452{,}081 \implies G_R = 3{,}649{,}693{,}166$.
2. **Component `w30D9` (Theorem B, $m_1 = 30, D = 9, r = 4, n' = 29, p_{\mathrm{stop}} = 27, p_\alpha = 26, t_{qt} = 25$):**
   - $n_0 = 32768 \cdot (14{,}307{,}150 + 2{,}035{,}800) = 535{,}525{,}785{,}600$.
   - $S = 32768 \cdot 2^{31} = 70{,}368{,}744{,}177{,}664$; $R = B = V(29, 4) + V(29, 2) = 27{,}841 + 436 = 28{,}277$; $U = 926{,}580{,}736$; $G_A = 4 \cdot 30 - 3 \cdot 4 + 1 = 109$.
   - $G_P = 32768 \cdot (9{,}456{,}999{,}633 + 7{,}496{,}564{,}684 + 1{,}065{,}084{,}887) = 590{,}435{,}097{,}116{,}672$.
   - $C_q = 31, C_a = 926{,}580{,}736$; $Q_{\mathrm{unrank}}^{\mathrm{wt}}(30, 9) = 9{,}079 \implies G_Q = 9{,}110$; $G_{\mathrm{coeff}}^{\mathrm{wt}} = 455{,}719 \implies G_R = 3{,}706{,}844{,}196$.
3. **Direct sum `1*b30D9 + 1*w30D9`** (`rules.md` §4.4, capacity $468{,}816{,}691{,}200 + 535{,}525{,}785{,}600 = 1{,}004{,}342{,}476{,}800 \ge 10^{12}$, only $0.434\%$ padding):
   - **$W = (912{,}293{,}888 + 102) + (926{,}580{,}736 + 109) = 1{,}838{,}874{,}835$** ($-25.28\%$ vs. $S \le 64n$!).
   - **$S = 35{,}184{,}372{,}088{,}832 + 70{,}368{,}744{,}177{,}664 = 105{,}553{,}116{,}266{,}496 \approx 105.55\,n \le 128\,n$**.
   - **$C = 1{,}838{,}874{,}685$** bits.
   - **$L = 7{,}356{,}555{,}078$** gates (including exact `rules.md` §4.4 direct-sum routing & output-selection overhead).
   - **$P = 1{,}005{,}875{,}177{,}357{,}312$** units.

---

## 4. Verification (`rules.md` §8.5)

`costs.py` (`{"mode": "small_case_test", "k": 12}`) runs in ~14 s (`passed = true`, `checked = 80,955`, `branches_covered = true`, `24/24` branches covered across both unrankers) and verifies:
1. 100% exhaustive evaluation of `build_unrank_plain` across `[(15, 7), (16, 7), (18, 7)]` ($49{,}699$ ranks, exercising `stay_D_unguarded` at `(18, 7)`) and `build_unrank_weighted` across `[(14, 7), (15, 7), (16, 7)]` ($30{,}680$ ranks).
2. Full end-to-end PIR retrieval on built `Preprocess + Unrank + Coin-Mask + Answer + Reconstruct` circuits for both plain `(15, 7)` and weighted `(14, 7)` over 64 databases, plus exact `live == allocated == closed` checks at $r = 4$ on plain `(19, 9)` and weighted `(18, 9)`.
3. Strict single-gate ODC audits confirming `0` non-exempt removable gates on exhaustive `unrank_plain(15, 7)` (`6,435` ranks), exhaustive `unrank_weighted(14, 7)` (`5,434` ranks), 2,048-rank stratified `unrank_plain(30, 9)`, 2,048-rank stratified `unrank_weighted(30, 9)`, exhaustive DS-aware `answer_plain(15, 7)` (`32,768` queries), and exhaustive DS-aware `answer_weighted(14, 7)` (`32,768` queries).
4. Boundary and pseudorandom spot-checks on both headline unrankers `b30D9` and `w30D9`.

---

## 5. Relation to Published Work

Builds on Henzinger–Ragavan (EUROCRYPT 2026) and our accepted Plain (`1c3c1b5d`) and Weighted (`bf79121c`) Binary FD + $p^*$ PIR constructions, combining `b30D9` and `w30D9` via `direct_sum` (with the new `stay_D_unguarded` exact ODC refinement in `build_unrank_plain`) to achieve a new **$S \le 128\,n$ regime record** ($W = 1{,}838{,}874{,}835$, $-25.28\%$ below $S \le 64\,n$).
