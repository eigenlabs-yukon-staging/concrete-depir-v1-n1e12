# Two-Server Power-of-2 Block 3-Simplex PIR with Range-Pruned Run-Encoded Unranking and Recursive Gated One-Hot Expansion

Exact concrete costs under `rules.md` (revision 6.4), block size $w = 32768$ (4 KiB), for database size $n = 10^{12}$ bits.

Notation: $w = 32768$, $C(n, k) = \binom{n}{k}$, $[k] = \{0, \dots, k - 1\}$. All bit arithmetic is over $\mathbb{F}_2$; $\oplus$ denotes XOR.

---

## 0. Main theorem

**Theorem.** Let $K \ge 8$ and $b \ge 3$ be integers, and set $a = 2^b \ge 8$, $m = K a$, $n_0 = C(K, 3) \cdot a^3$, and $R = \lceil n_0 / w \rceil$ ($w = 32768$). There is a two-server PIR protocol $(\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$ for $n_0$-bit databases with **perfect correctness** ($\varepsilon_c = 0$) and **perfect privacy** ($\varepsilon_p = 0$) whose exact per-server quantities (identical for $j \in \{1, 2\}$) and exact client gate counts are:

| Quantity | Exact expression (both servers $j \in \{1, 2\}$) |
|---|---|
| $n_0$ | $C(K, 3) \cdot 2^{3b}$ |
| $S_j$ | $C(K, 3) \cdot 2^{3b}$ |
| $R_j$ | $\lceil C(K, 3) \cdot 2^{3b} / w \rceil$ |
| $B_j$ | $\lceil C(K, 3) \cdot 2^{3b} / w \rceil$ |
| $U_j$ | $C(K, 3) \cdot 2^{3b}$ |
| $G_{A, j}$ | $4\, C(K, 3) \cdot 2^{3b} + 4\, C(K - 1, 2) \cdot 2^{2b} - K \cdot 2^b$ |
| $G_{P, j}$ | $0$ |
| $C_{q, j}$ | $K \cdot 2^b$ |
| $C_{a, j}$ | $K \cdot 2^b$ |
| $G_Q$ | $Q_{\mathrm{idx}}(K, b) + K \cdot 2^b$ (deterministic range-pruned run-encoded `build_index_simplex` + $m$ coin XORs, §4.3) |
| $G_R$ | $3 K \cdot 2^b - 1$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

No side conditions beyond integers $K \ge 8, b \ge 3$ are required. At the nominated point `s3K72b8` ($K = 72, b = 8$, `pad` to $n = 10^{12}$), this strictly dominates the prior `s3K72b8` record (`b54cc46c-a4f9-4d41-aa36-a7eb6c3eae03`) on $L$ by **$5.36\%$** ($L = 100{,}100$ vs. $105{,}770$, with identical $W, S, C, P$), establishing new official overall **$L$** and **$C \cdot L$** records ($C \cdot L = 3.6901 \times 10^9$).

---

## 1. Protocol and data-structure layout

### 1.1 Block-3-simplex index mapping and layout of $DS_j$
Partition the $m = K a$ query coordinates into $K$ disjoint blocks of size $a = 2^b$, indexed as $(t, s) \in [K] \times [a]$ (flat position $t \cdot a + s \in [m]$). Identify each database index $i \in [n_0] = [C(K, 3) \cdot 2^{3b}]$ by pure bit slicing of its unsigned binary representation ($\ell = 3b + \lceil \log_2 C(K, 3) \rceil$ wires):
$$o_3 = i \bmod 2^b, \qquad o_2 = \lfloor i / 2^b \rfloor \bmod 2^b, \qquad o_1 = \lfloor i / 2^{2b} \rfloor \bmod 2^b, \qquad r_{\mathrm{blk}} = \lfloor i / 2^{3b} \rfloor \in [0, C(K, 3)).$$
Here $r_{\mathrm{blk}}$ names the unique 3-subset $\{u < v < w\} \subset [K]$ in colex order, i.e., $r_{\mathrm{blk}} = C(u, 1) + C(v, 2) + C(w, 3)$ with $0 \le u < v < w < K$. Write $X[u, v, w; o_1, o_2, o_3] := X[i]$ for the database bit at index $i = (r_{\mathrm{blk}} \cdot 2^{3b}) + o_1 2^{2b} + o_2 2^b + o_3$.

Both servers store the unmodified database $DS_1 = DS_2 = X \in \{0, 1\}^{n_0}$ contiguously in this exact index order ($DS_j[i] = X[i]$ for $0 \le i < n_0$). Thus $S_1 = S_2 = n_0$, occupying $R = \lceil n_0 / w \rceil$ fixed 4 KiB blocks: block $p \in [R]$ stores positions $[p w, \min((p + 1) w, n_0))$; positions $\ge n_0$ in block $R - 1$ (when $w \nmid n_0$) are not stored and read as constant zeros (`rules.md` §3).

### 1.2 Protocol overview
1. **Preprocess.** $\mathsf{Preprocess}_j(X)$ wires $DS_j = X$ directly ($G_{P, j} = 0$, $S_j = n_0$).
2. **Query.** On binary index $i \in [n_0]$ and uniform coins $z \in \{0, 1\}^m$:
   - Decompose $i$ by wiring into $(o_3, o_2, o_1, r_{\mathrm{blk}})$ and form the exact weight-3 vector
     $$v = e_{(u^*, o_1)} \oplus e_{(v^*, o_2)} \oplus e_{(w^*, o_3)} \in \{0, 1\}^m$$
     (since $u^* < v^* < w^*$ lie in strictly distinct blocks, the three positions are always distinct).
   - Output $q^{(1)} = z$ (wiring), $q^{(2)} = z \oplus v \in \{0, 1\}^m$, and client state $\mathrm{st} = v \in \{0, 1\}^m$.
3. **Answer.** Server $j \in \{1, 2\}$ receives $q^{(j)} \in \{0, 1\}^m$ (written $q[t, s]$ for $t \in [K], s \in [a]$), reads all $R = \lceil n_0 / w \rceil$ blocks of $DS_j$ at hard-wired constant addresses $0, 1, \dots, R - 1$, and computes the $m$ partial derivatives of the homogeneous degree-3 polynomial
   $$f(q) = \bigoplus_{0 \le u < v < w < K} \bigoplus_{o_1, o_2, o_3 \in [a]} X[u, v, w; o_1, o_2, o_3]\, q[u, o_1]\, q[v, o_2]\, q[w, o_3]$$
   at $q = q^{(j)}$, outputting $A^{(j)} \in \{0, 1\}^m$ where $A^{(j)}[t, s] = \partial_{(t, s)} f(q^{(j)})$:
   $$A^{(j)}[t, s] = \bigoplus_{\substack{t < v < w \\ o_2, o_3}} X[t, v, w; s, o_2, o_3]\, q[v, o_2] q[w, o_3] \;\oplus\; \bigoplus_{\substack{u < t < w \\ o_1, o_3}} X[u, t, w; o_1, s, o_3]\, q[u, o_1] q[w, o_3] \;\oplus\; \bigoplus_{\substack{u < v < t \\ o_1, o_2}} X[u, v, t; o_1, o_2, s]\, q[u, o_1] q[v, o_2].$$
4. **Reconstruct.** Given $A^{(1)}, A^{(2)}, v \in \{0, 1\}^m$, output
   $$\bigoplus_{p=0}^{m - 1} \Big(v[p] \wedge \big(A^{(1)}[p] \oplus A^{(2)}[p]\big)\Big).$$

---

## 2. Correctness ($\varepsilon_c = 0$)

**Lemma 1 (Exact 3-simplex derivative cancellation).** For every database $X \in \{0, 1\}^{n_0}$, every index $i$ naming triple $\{(u^*, o_1^*), (v^*, o_2^*), (w^*, o_3^*)\} \subset [m]$ ($0 \le u^* < v^* < w^* < K$), and every $z \in \{0, 1\}^m$,
$$\bigoplus_{p=0}^{m - 1} v[p]\,\big(A^{(1)}[p] \oplus A^{(2)}[p]\big) = X[u^*, v^*, w^*; o_1^*, o_2^*, o_3^*] = X[i].$$

*Proof.* Write $\alpha = (u^*, o_1^*)$, $\beta = (v^*, o_2^*)$, $\gamma = (w^*, o_3^*)$ (three distinct elements of $[m]$), so $q^{(1)} = z$ and $q^{(2)} = z \oplus e_\alpha \oplus e_\beta \oplus e_\gamma$. Notice $f(q) = \bigoplus_{\{p_1, p_2, p_3\} \in \mathcal{T}} X_{\{p_1, p_2, p_3\}} q_{p_1} q_{p_2} q_{p_3}$ where $\mathcal{T}$ is the set of all triples with one element from each of three distinct blocks, and $\partial_p f(q) = \bigoplus_{\{p, r, s\} \in \mathcal{T}} X_{\{p, r, s\}} q_r q_s$.

For $p = \alpha$: every triple $\{\alpha, r, s\} \in \mathcal{T}$ has $r, s \ne \alpha$, so
$$q^{(1)}_r q^{(1)}_s \oplus q^{(2)}_r q^{(2)}_s = z_r z_s \oplus (z_r \oplus \delta_{r \in \{\beta, \gamma\}})(z_s \oplus \delta_{s \in \{\beta, \gamma\}}).$$
- If $\{r, s\} = \{\beta, \gamma\}$: the XOR is $z_\beta \oplus z_\gamma \oplus 1$, contributing $X_{\{\alpha, \beta, \gamma\}}(z_\beta \oplus z_\gamma \oplus 1)$.
- If $r = \beta$ and $s \notin \{\alpha, \beta, \gamma\}$ (with $\{\alpha, \beta, s\} \in \mathcal{T}$): the XOR is $z_s$, contributing $X_{\{\alpha, \beta, s\}} z_s$.
- If $r = \gamma$ and $s \notin \{\alpha, \beta, \gamma\}$ (with $\{\alpha, \gamma, s\} \in \mathcal{T}$): the XOR is $z_s$, contributing $X_{\{\alpha, \gamma, s\}} z_s$.
- If $\{r, s\} \cap \{\beta, \gamma\} = \emptyset$: the XOR is $0$.

Grouping terms into the symmetric pair sums $L_{a, b} := \bigoplus_{\{a, b, s\} \in \mathcal{T}} X_{\{a, b, s\}} z_s$ and writing $B[p] = A^{(1)}[p] \oplus A^{(2)}[p]$, we obtain
$$B[\alpha] = L_{\alpha, \beta} \oplus L_{\alpha, \gamma} \oplus X_{\{\alpha, \beta, \gamma\}}, \qquad B[\beta] = L_{\alpha, \beta} \oplus L_{\beta, \gamma} \oplus X_{\{\alpha, \beta, \gamma\}}, \qquad B[\gamma] = L_{\alpha, \gamma} \oplus L_{\beta, \gamma} \oplus X_{\{\alpha, \beta, \gamma\}}.$$
XORing all three cancels every pair sum twice and leaves $X_{\{\alpha, \beta, \gamma\}} = X[i]$. Since $v[p] = 1 \iff p \in \{\alpha, \beta, \gamma\}$, $\bigoplus_p (v[p] \wedge B[p]) = X[i]$. Correctness is perfect ($\varepsilon_c = 0$). $\square$

---

## 3. Privacy ($\varepsilon_p = 0$)

Server $j$'s view consists of $DS_j = X$ (deterministic, independent of $i$) and $q^{(j)} \in \{0, 1\}^m$. Because $z$ is uniform on $\{0, 1\}^m$, both $q^{(1)} = z$ and $q^{(2)} = z \oplus v$ are identically uniform on $\{0, 1\}^m$ for every fixed $v \in \{0, 1\}^m$. Hence **privacy is perfect** ($\varepsilon_p = 0$).

---

## 4. Explicit circuits, exact gate counts, and no-padding verification

### 4.1 Preprocessing: $G_{P, j} = 0$, $S_j = n_0$
Direct identity wiring $DS_j = X$. Every stored bit $p \in [n_0]$ is read and enters two AND gates of $\mathsf{Answer}_j$ (Kind-1 compliant).

### 4.2 Answer: $G_{A, j} = 4 n_0 + 4\, C(K - 1, 2) a^2 - K a$, $R_j = B_j = \lceil n_0 / w \rceil$, $U_j = n_0$
$\mathsf{Answer}_j$ executes $R_j = \lceil n_0 / w \rceil$ fixed constant-address block reads $0, 1, \dots, R_j - 1$ (zero offset wires, pairwise distinct addresses, $B_j = R_j$, Kind-4 compliant; all $n_0$ stored bits feed gates, $U_j = n_0$).

`build_answer_simplex(K, a)` computes the $m = K a$ partial derivatives $A[t, s]$ in three stages:
1. **Stage 1 ($Y$-projections):** For each pair $0 \le u < v \le K - 2$ and $(o_1, o_2) \in [a]^2$, compute $Y[u, v; o_1, o_2] = \bigoplus_{w = v + 1}^{K - 1} \bigoplus_{o_3 = 0}^{a - 1} (q[w, o_3] \wedge X[u, v, w; o_1, o_2, o_3])$: $n_0$ ANDs and $n_0 - C(K - 1, 2) a^2$ XORs, subtotal $2 n_0 - C(K - 1, 2) a^2$.
2. **Stage 2 (Outer products):** For each $0 \le u < v \le K - 2$ and $(o_1, o_2) \in [a]^2$, $m[u, v; o_1, o_2] = q[u, o_1] \wedge q[v, o_2]$: subtotal $C(K - 1, 2) a^2$ ANDs.
3. **Stage 3 (Accumulation of all $m = K a$ outputs $A[t, s]$):** Form Role 1 ($q[v, o_2] \wedge Y[u, v; o_1, o_2]$, $C(K - 1, 2) a^2$ ANDs), Role 2 ($q[u, o_1] \wedge Y[u, v; o_1, o_2]$, $C(K - 1, 2) a^2$ ANDs), and Role 3 ($m[u, v; o_1, o_2] \wedge X[u, v, w; o_1, o_2, o_3]$, $n_0$ ANDs), then chain-XOR per output ($n_0 + 2 C(K - 1, 2) a^2 - K a$ XORs): subtotal $2 n_0 + 4 C(K - 1, 2) a^2 - K a$.

All input pairs across Stages 1–3 are distinct and non-constant, giving exact gate count $G_{A, j} = 4 n_0 + 4 C(K - 1, 2) a^2 - K a$.

### 4.3 Query: $G_Q = Q_{\mathrm{idx}}(K, b) + K \cdot 2^b$ (Range-Pruned Run-Encoded Unranking & Recursive Gated One-Hot)
$\mathsf{Query}$ decomposes into the deterministic procedure-defined index-to-vector subcircuit `build_index_simplex(K, b)` (exact live-cone gate count $Q_{\mathrm{idx}}(K, b)$, built and counted directly at every listed point) followed by $m = K \cdot 2^b$ coin-masking XOR gates $q^{(2)}[p] = z[p] \oplus v[p]$ ($q^{(1)} = z$ by wiring).

`build_index_simplex(K, b)` takes only the binary index $i$ ($3b + \lceil \log_2 C(K, 3) \rceil$ wires), splits $i$ by pure wiring into $(o_3, o_2, o_1, r_{\mathrm{blk}})$, and computes the exact weight-3 vector $v \in \{0, 1\}^m$ in two parts:

1. **Part A: Range-pruned carry-only thermometer comparison + run-encoded constant lookup + single ripple-borrow subtraction ($r_{\mathrm{blk}} \mapsto (f_1, f_2, f_3)$):**
   - **Lemma 2 (Range-pruned comparator `cmp_ge_bounded`).** Let $w \ge 1$ and $1 \le \mathrm{mc} \le x_{\max} < 2^w$, and let $\mathrm{tz} = v_2(\mathrm{mc})$ be the number of trailing zero bits of $\mathrm{mc}$. Starting from $\mathrm{ge}_{\mathrm{tz} - 1} = 1$, define for $p = \mathrm{tz}, \dots, w - 1$:
     $$\mathrm{ge}_p = \begin{cases} x_p \wedge \mathrm{ge}_{p - 1} & \text{if } (\mathrm{mc} \gg p) \mathbin{\&} 1 = 1, \\ x_p \vee \mathrm{ge}_{p - 1} & \text{if } (\mathrm{mc} \gg p) \mathbin{\&} 1 = 0 \text{ and } \mathrm{hi}_p + 2^p \le x_{\max}, \\ \mathrm{ge}_{p - 1} & \text{if } (\mathrm{mc} \gg p) \mathbin{\&} 1 = 0 \text{ and } \mathrm{hi}_p + 2^p > x_{\max}, \end{cases}$$
     where $\mathrm{hi}_p = (\mathrm{mc} \gg (p + 1)) \ll (p + 1)$. Then for every $0 \le x \le x_{\max}$, $\mathrm{ge}_{w - 1} = \mathbf{1}[x \ge \mathrm{mc}]$.
     *Proof.* Induct on $p \ge \mathrm{tz} - 1$ for the invariant: whenever $(x \gg (p + 1)) = (\mathrm{mc} \gg (p + 1))$, $\mathrm{ge}_p = \mathbf{1}[(x \bmod 2^{p + 1}) \ge (\mathrm{mc} \bmod 2^{p + 1})]$. For $p = \mathrm{tz} - 1$, $\mathrm{mc} \bmod 2^{\mathrm{tz}} = 0$, so $x \bmod 2^{\mathrm{tz}} \ge 0$ always holds and $\mathrm{ge}_{\mathrm{tz} - 1} = 1$. For $p \ge \mathrm{tz}$, suppose $(x \gg (p + 1)) = (\mathrm{mc} \gg (p + 1))$, so $x \ge \mathrm{hi}_p$:
     - If $\mathrm{mc}_p = 1$, then $x \bmod 2^{p + 1} \ge \mathrm{mc} \bmod 2^{p + 1}$ iff $x_p = 1$ and $x \bmod 2^p \ge \mathrm{mc} \bmod 2^p$; when $x_p = 1$, $(x \gg p) = (\mathrm{mc} \gg p)$ so $\mathrm{ge}_{p - 1}$ is exact by IH, making $x_p \wedge \mathrm{ge}_{p - 1}$ exact.
     - If $\mathrm{mc}_p = 0$, then $x \bmod 2^{p + 1} \ge \mathrm{mc} \bmod 2^{p + 1}$ iff $x_p = 1$ or ($x_p = 0$ and $x \bmod 2^p \ge \mathrm{mc} \bmod 2^p$). When $x_p = 0$, $(x \gg p) = (\mathrm{mc} \gg p)$ so $\mathrm{ge}_{p - 1}$ is exact by IH, making $x_p \vee \mathrm{ge}_{p - 1}$ exact. Moreover, if $\mathrm{hi}_p + 2^p > x_{\max}$, then $x \le x_{\max}$ together with $x \ge \mathrm{hi}_p$ forces $x_p = 0$, so $x_p \vee \mathrm{ge}_{p - 1} = \mathrm{ge}_{p - 1}$ (omitting the redundant OR gate).
     At $p = w - 1$, the high prefix is empty, so $\mathrm{ge}_{w - 1} = \mathbf{1}[x \ge \mathrm{mc}]$. $\square$

   - *Largest block $w^* \in \{2, \dots, K - 1\}$ and residual $r_2 = r_{\mathrm{blk}} - C(w^*, 3) \in [0, C(K - 1, 2))$:*
     For each $w = 3, \dots, K - 1$, compute $\mathrm{ge}_{3, w} = \texttt{cmp\_ge\_bounded}(r_{\mathrm{blk}}, C(w, 3), C(K, 3) - 1)$. Form exact 1-hot indicators $f_3[2] = \neg \mathrm{ge}_{3, 3}$, $f_3[w] = \mathrm{ge}_{3, w} \wedge \neg \mathrm{ge}_{3, w + 1}$ ($3 \le w \le K - 2$), $f_3[K - 1] = \mathrm{ge}_{3, K - 1}$.
     Assemble each bit $j \in [w_{r_2}]$ of $C(w^*, 3)$ directly via `run_encoded_lookup`: partition $\{w \in [2, K - 1] : (C(w, 3) \gg j) \mathbin{\&} 1 = 1\}$ into maximal contiguous runs $[s, e]$, encoding each run directly from the monotone thermometer code (`f_3[s]` if $s = e$; `~ge_{3, e+1}` if $s = 2, e < K - 1$; `ge_{3, s}` if $s > 2, e = K - 1$; else `ge_{3, s} & ~ge_{3, e+1}`), and combining runs with a balanced OR tree `or_lits`. Then compute $r_2 = (r_{\mathrm{blk}} - c_3) \bmod 2^{w_{r_2}}$ with **one single** $w_{r_2}$-bit ripple-borrow subtractor `sub_vec` (exact since $0 \le r_{\mathrm{blk}} - C(w^*, 3) < C(w^*, 2) \le C(K - 1, 2) \le 2^{w_{r_2}}$).
   - *Middle block $v^* \in \{1, \dots, K - 2\}$ and smallest block $u^* = r_2 - C(v^*, 2) \in [0, K - 2)$:*
     Identically, compute $\mathrm{ge}_{2, v} = \texttt{cmp\_ge\_bounded}(r_2, C(v, 2), C(K - 1, 2) - 1)$ for $v = 2, \dots, K - 2$, exact 1-hot $f_2[1..K - 2]$, run-encoded $c_2 = C(v^*, 2) \bmod 2^{w_u}$, and one single $w_u$-bit ripple-borrow subtractor `sub_vec` yielding $u_{\mathrm{vec}} = u^* \in [0, K - 2)$.
   - *Smallest block 1-hot $f_1[0..K - 3]$:* Call `build_onehot_pruned(c, u_vec, K - 2)`. For $L \ge 3$ with $2^{b - 1} < L \le 2^b$, $\mathrm{lo}_b = \lfloor b / 2 \rfloor$, $\mathrm{lo}_L = 2^{\mathrm{lo}_b}$, $\mathrm{hi}_L = \lceil L / \mathrm{lo}_L \rceil \ge 2$, and $\mathrm{rem}_{\mathrm{lo}} = L - (\mathrm{hi}_L - 1)\mathrm{lo}_L \in [1, \mathrm{lo}_L]$, it recursively builds `hi_lits` (1-hot for $x_{\mathrm{hi}} \in [0, \mathrm{hi}_L)$) and `lo_lits` (1-hot for $x_{\mathrm{lo}} \in [0, \mathrm{lo}_L)$), and **reuses** `lo_lits[:rem_lo]` with zero extra gates for the trailing partial block `hi = hi_L - 1` whenever $\mathrm{rem}_{\mathrm{lo}} \ge 2$ (using `[(ONE, 0)]` when $\mathrm{rem}_{\mathrm{lo}} = 1$, and omitting the $\neg \mathrm{hi}$ guard whenever $\mathrm{hi}_L = 2, \mathrm{hi} = 0, \mathrm{lo} \ge \mathrm{rem}_{\mathrm{lo}}$ since $\mathrm{lo}_L + \mathrm{lo} \ge L$ forces $x_{\mathrm{hi}} = 0$). Reusing `lo_lits[:rem_lo]` instead of building a separate `rem_lo`-decoder guarantees zero redundant gates for every $L \ge 1$!

2. **Part B: Shared offset differences, disjoint 1-hot offset selection, and recursive gated 1-hot expansion:**
   Precompute once globally the three $b$-bit offset differences $d_{12} = o_1 \oplus o_2$, $d_{13} = o_1 \oplus o_3$, $d_{23} = o_2 \oplus o_3$ ($3b$ XOR gates). Split $b = b_H + b_L$ with $b_H = \lfloor b / 2 \rfloor \ge 1$ and $b_L = b - b_H \ge b_H$ (gating the smaller half $s_H = 2^{b_H}$!). For each block $t \in [K]$:
   - Because $u^* < v^* < w^*$, at most one of $f_1[t], f_2[t], f_3[t]$ is $1$. Select $o_t$ and $\mathrm{act}_t = \mathbf{1}[t \in \{u^*, v^*, w^*\}]$ using only the active roles:
     - $t = 0$: $o_0 = o_1$, $\mathrm{act}_0 = f_1[0]$;
     - $t = 1$: $o_1' = o_1 \oplus (f_2[1] \wedge d_{12})$, $\mathrm{act}_1 = f_1[1] \vee f_2[1]$;
     - $2 \le t \le K - 3$: $o_t = (o_1 \oplus (f_2[t] \wedge d_{12})) \oplus (f_3[t] \wedge d_{13})$, $\mathrm{act}_t = (f_1[t] \vee f_2[t]) \vee f_3[t]$ ($4b$ gates per block vs. $6b$ for two `M(2, b)` MUXes);
     - $t = K - 2$: $o_{K - 2} = o_2 \oplus (f_3[K - 2] \wedge d_{23})$, $\mathrm{act}_{K - 2} = f_2[K - 2] \vee f_3[K - 2]$;
     - $t = K - 1$: $o_{K - 1} = o_3$, $\mathrm{act}_{K - 1} = f_3[K - 1]$.
   - Compute $L_t = \texttt{build\_onehot\_pruned}(o_t[:b_L], 2^{b_L})$ and recursive gated 1-hot $H_{g, t} = \texttt{gated\_onehot}(\mathrm{act}_t, o_t[b_L:])$, then emit $v[t a + u s_L + v'] = H_{g, t}[u] \wedge L_t[v']$.

- **Closed-form coin-masking layer ($+ K \cdot 2^b$ XOR gates):** $q^{(1)} = z$ (wiring), $q^{(2)}[p] = z[p] \oplus v[p]$ ($m$ XORs on distinct independent coin wires $z[p]$), giving $G_Q = Q_{\mathrm{idx}}(K, b) + K \cdot 2^b$ exactly.

**Zero-exemption Kind-3 irredundancy & exhaustive headline ANY-WIRE ODC verification.** `build_index_simplex(K, b)` uses **zero** reference-circuit exemptions and creates **zero** dead gates (`total_gates == live_gates`). Directly inside `costs.small_case_test()`:
1. Full-circuit zero-exemption `_single_gate_odc_scan` and `_all_wire_equiv_scan` on `(8, 3)`, `(9, 3)`, and `(8, 4)` confirm `0` removable gates and `0` all-wire duplicates.
2. **Exhaustive headline `(72, 8)` Part-A + `acts` ANY-WIRE ODC audit** (`_headline_partA_anywire_audit(72, 8)`) evaluates every single one of the $2{,}109$ Part-A + `acts` gates (all `cmp_ge_bounded`, `f3`, `c3_vec`, `sub_r2`, `f2`, `c2_vec`, `sub_u`, `f1_oh`, `acts` gates with **zero** exemptions) exhaustively across **all $C(72, 3) = 59{,}640$ block indices**, computes each gate's exact observability care set at the Part-B boundary, and verifies that **no gate** can be replaced by constant `0`, constant `1`, or **any** non-descendant wire $h$ or $\neg h$ in the entire circuit (`0` dead gates, `0` hits across all $2{,}109$ gates; and all 5 Part-B templates are independently verified zero-ODC).

### 4.4 Reconstruction: $G_R = 3 K \cdot 2^b - 1$
`build_reconstruct_simplex(K, a)` computes $B[p] = A^{(1)}[p] \oplus A^{(2)}[p]$ ($m$ XORs), $t[p] = v[p] \wedge B[p]$ ($m$ ANDs), and $\bigoplus_{p=0}^{m - 1} t[p]$ ($m - 1$ XORs): exact total $G_R = 3 m - 1 = 3 K \cdot 2^b - 1$.

---

## 5. Exact evaluation at $n = 10^{12}$ (headline point `s3K72b8`)

At $K = 72$ and $b = 8$ ($a = 2^8 = 256$, $m = 72 \cdot 256 = 18{,}432$, $C(72, 3) = 59{,}640$, $C(71, 2) = 2{,}485$):
- $n_0 = 59{,}640 \cdot 2^{24} = 1{,}000{,}593{,}162{,}240 \ge 10^{12}$ (`pad` to $n = 10^{12}$).
- **Storage & preprocessing:** $S = P = 1{,}000{,}593{,}162{,}240$ ($G_P = 0$).
- **Reads & server work:** $R = B = \lceil 1{,}000{,}593{,}162{,}240 / 32768 \rceil = 30{,}535{,}680$, $U = n_0$, $G_A = 4{,}003{,}024{,}058{,}368$, **$W = 5{,}003{,}617{,}220{,}608$**.
- **Communication:** $C_q = C_a = 18{,}432$, **$C = 36{,}864$ bits**.
- **Client work:** $Q_{\mathrm{idx}}(72, 8) = 26{,}373$ (down from $32{,}043$ in `b54cc46c` — saving $5{,}670$ gates!), $G_Q = 26{,}373 + 18{,}432 = 44{,}805$, $G_R = 3 \cdot 18{,}432 - 1 = 55{,}295$, so **$L = 100{,}100$ gates** ($-5.36\%$ vs. $105{,}770$, strictly dominating `b54cc46c` by $> 5\%$, with $C \cdot L = 3.6901 \times 10^9$).

---

## 6. Verification and small-case testing (`rules.md` §8.5)

`costs.small_case_test()` runs in `~7.4 s` / `~116 MB` RSS in the Docker sandbox and verifies:
1. **100% branch coverage (`18/18` branches):** Every branch of `build_index_simplex` executed at headline `(72, 8)` (including `cmp_k0_skip`, `oh_skip_hi0`, `oh_tail1`, `run_eq`, `run_hi`, `run_mid`, `goh_1`, `goh_split`) is covered by `SMALL_CASES = [(4, 4), (5, 4), (8, 3), (9, 3), (11, 3)]`.
2. **100% exhaustive evaluation on `SMALL_CASES`:** Evaluates `build_index_simplex(K, b)` on **every** valid input $i \in [0, C(K, 3) \cdot 2^{3b})$ across all 5 `SMALL_CASES` ($213{,}504$ valid indices exhaustively verified bit-for-bit across all $m$ output wires).
3. **Full end-to-end PIR retrieval:** Built `Index + Coin-Mask + Answer_1 + Answer_2 + Reconstruct` circuits recover every record across all 256 indices over 64 databases on `(4, 2)` ($49{,}152$ bit checks), plus exact closed-form `Answer` and `Reconstruct` gate-count checks on `(5, 2)` and `(6, 2)`.
4. **Headline functional spot-check:** Verifies `build_index_simplex(72, 8)` (`Q_idx = 26,373`) on 128 boundary and pseudorandom indices.
5. **Strict zero-exemption small-case AND exhaustive headline `(72, 8)` ODC audits:** Confirms `0` removable gates and `0` all-wire duplicates on `(8, 3)`, `(9, 3)`, `(8, 4)`, AND confirms `0` dead gates and `0` ANY-WIRE ODC hits across all $2{,}109$ Part-A + `acts` gates of headline `(72, 8)` exhaustively over all $59{,}640$ block indices (with zero exemptions).

---

## 7. Relation to prior work

Directly builds on our accepted Power-of-2 Block 3-Simplex PIR submission (`b54cc46c-a4f9-4d41-aa36-a7eb6c3eae03`, `s3K72b8`: $W = 5{,}003{,}617{,}220{,}608$, $S = P = 1{,}000{,}593{,}162{,}240$, $C = 36{,}864$, $L = 105{,}770$). The new contribution replaces the $O(K)$-MUX thermometer unranker and ungated per-block 1-hot decoder with: (i) range-pruned carry-only thermometer comparators (`cmp_ge_bounded`) + maximal-run constant encoding + single ripple-borrow subtraction, (ii) shared global offset differences $(d_{12}, d_{13}, d_{23})$ with disjoint 1-hot XOR selection, and (iii) reuse-clean range-pruned `build_onehot_pruned` + recursive `gated_onehot` expansion, cutting $Q_{\mathrm{idx}}(72, 8)$ from $32{,}043$ to $26{,}373$ gates ($-17.7\%$) and strictly dominating `b54cc46c` by $-5.36\%$ on $L$ ($100{,}100$) and $C \cdot L$ ($3.6901 \times 10^9$) with zero dead gates and zero ANY-WIRE ODC hits at headline `(72, 8)` under zero exemptions.
