# Two-Server Power-of-2 Block 3-Simplex PIR with Thermometer Unranking and Gated 1-Hot Expansion

Exact concrete costs under `rules.md` (revision 6.4), block size $w = 32768$ (4 KiB), for database size $n = 10^{12}$ bits.

Notation: $w = 32768$, $C(n, k) = \binom{n}{k}$, $[k] = \{0, \dots, k - 1\}$. All bit arithmetic is over $\mathbb{F}_2$; $\oplus$ denotes XOR.

---

## 0. Main theorem

**Theorem.** Let $K \ge 4$ and $b \ge 2$ be integers, and set $a = 2^b \ge 4$, $m = K a$, $n_0 = C(K, 3) \cdot a^3$, and $R = \lceil n_0 / w \rceil$ ($w = 32768$). There is a two-server PIR protocol $(\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$ for $n_0$-bit databases with **perfect correctness** ($\varepsilon_c = 0$) and **perfect privacy** ($\varepsilon_p = 0$) whose exact per-server quantities (identical for $j \in \{1, 2\}$) and exact client gate counts are:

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
| $G_Q$ | $Q_{\mathrm{idx}}(K, b) + K \cdot 2^b$ (deterministic `build_index_simplex` + $m$ coin XORs, §4.3) |
| $G_R$ | $3 K \cdot 2^b - 1$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

No side conditions beyond integers $K \ge 4, b \ge 2$ are required. Note that $C = 2 K a \approx 2 (6 n_0)^{1/3} \approx 3.634\, n_0^{1/3}$ improves the communication constant over the 3D cube ($6\, n_0^{1/3}$) by nearly $40\%$ while keeping zero preprocessing ($G_P = 0$) and $S = P = n_0 \approx n$.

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
- If $\{r, s\} = \{\beta, \gamma\}$: the XOR is $z_\beta z_\gamma \oplus (z_\beta \oplus 1)(z_\gamma \oplus 1) = z_\beta \oplus z_\gamma \oplus 1$, contributing $X_{\{\alpha, \beta, \gamma\}}(z_\beta \oplus z_\gamma \oplus 1)$.
- If $r = \beta$ and $s \notin \{\alpha, \beta, \gamma\}$ (with $\{\alpha, \beta, s\} \in \mathcal{T}$): the XOR is $z_\beta z_s \oplus (z_\beta \oplus 1) z_s = z_s$, contributing $X_{\{\alpha, \beta, s\}} z_s$.
- If $r = \gamma$ and $s \notin \{\alpha, \beta, \gamma\}$ (with $\{\alpha, \gamma, s\} \in \mathcal{T}$): the XOR is $z_\gamma z_s \oplus (z_\gamma \oplus 1) z_s = z_s$, contributing $X_{\{\alpha, \gamma, s\}} z_s$.
- If $\{r, s\} \cap \{\beta, \gamma\} = \emptyset$: the XOR is $z_r z_s \oplus z_r z_s = 0$.

Grouping the $X_{\{\alpha, \beta, \gamma\}} z_\gamma$ term with the second case and the $X_{\{\alpha, \beta, \gamma\}} z_\beta$ term with the third case, define the symmetric pair sums
$$L_{\alpha, \beta} := \bigoplus_{\substack{s \in [m] \\ \{\alpha, \beta, s\} \in \mathcal{T}}} X_{\{\alpha, \beta, s\}}\, z_s, \qquad L_{\alpha, \gamma} := \bigoplus_{\substack{s \in [m] \\ \{\alpha, \gamma, s\} \in \mathcal{T}}} X_{\{\alpha, \gamma, s\}}\, z_s, \qquad L_{\beta, \gamma} := \bigoplus_{\substack{s \in [m] \\ \{\beta, \gamma, s\} \in \mathcal{T}}} X_{\{\beta, \gamma, s\}}\, z_s.$$
Writing $B[p] = A^{(1)}[p] \oplus A^{(2)}[p]$, we obtain:
$$B[\alpha] = L_{\alpha, \beta} \oplus L_{\alpha, \gamma} \oplus X_{\{\alpha, \beta, \gamma\}},$$
and by exact symmetry among the three distinct coordinates $\{\alpha, \beta, \gamma\}$:
$$B[\beta] = L_{\alpha, \beta} \oplus L_{\beta, \gamma} \oplus X_{\{\alpha, \beta, \gamma\}}, \qquad B[\gamma] = L_{\alpha, \gamma} \oplus L_{\beta, \gamma} \oplus X_{\{\alpha, \beta, \gamma\}}.$$
XORing $B[\alpha] \oplus B[\beta] \oplus B[\gamma]$ cancels $L_{\alpha, \beta}$, $L_{\alpha, \gamma}$, and $L_{\beta, \gamma}$ twice ($1 \oplus 1 = 0$) and leaves $X_{\{\alpha, \beta, \gamma\}}$ three times ($1 \oplus 1 \oplus 1 = 1$):
$$B[\alpha] \oplus B[\beta] \oplus B[\gamma] = X_{\{\alpha, \beta, \gamma\}} = X[i].$$
Since $v[p] = 1$ iff $p \in \{\alpha, \beta, \gamma\}$, $\bigoplus_p (v[p] \wedge B[p]) = B[\alpha] \oplus B[\beta] \oplus B[\gamma] = X[i]$. Correctness is perfect ($\varepsilon_c = 0$). $\square$

---

## 3. Privacy ($\varepsilon_p = 0$)

Server $j$'s view consists of $DS_j = X$ (deterministic, independent of $i$) and $q^{(j)} \in \{0, 1\}^m$. Because $z$ is uniform on $\{0, 1\}^m$, $q^{(1)} = z$ is uniform on $\{0, 1\}^m$, and for every fixed $v \in \{0, 1\}^m$, $q^{(2)} = z \oplus v$ is identically uniform on $\{0, 1\}^m$. Hence **privacy is perfect** ($\varepsilon_p = 0$).

---

## 4. Explicit circuits, exact gate counts, and no-padding verification

### 4.1 Preprocessing: $G_{P, j} = 0$, $S_j = n_0$
Direct identity wiring $DS_j = X$. Every stored bit $p \in [n_0]$ is read and enters two AND gates of $\mathsf{Answer}_j$ (Kind-1 compliant).

### 4.2 Answer: $G_{A, j} = 4 n_0 + 4\, C(K - 1, 2) a^2 - K a$, $R_j = B_j = \lceil n_0 / w \rceil$, $U_j = n_0$
$\mathsf{Answer}_j$ executes $R_j = \lceil n_0 / w \rceil$ fixed constant-address block reads $0, 1, \dots, R_j - 1$ (zero offset wires, pairwise distinct addresses, $B_j = R_j$, Kind-4 compliant; all $n_0$ stored bits feed gates, $U_j = n_0$).

`build_answer_simplex(K, a)` computes the $m = K a$ partial derivatives $A[t, s]$ in three stages:
1. **Stage 1 ($Y$-projections):** For each pair $0 \le u < v \le K - 2$ ($C(K - 1, 2)$ pairs) and $(o_1, o_2) \in [a]^2$, compute
   $$Y[u, v; o_1, o_2] = \bigoplus_{w = v + 1}^{K - 1} \bigoplus_{o_3 = 0}^{a - 1} \big(q[w, o_3] \wedge X[u, v, w; o_1, o_2, o_3]\big).$$
   Each $(u, v, o_1, o_2)$ sums $(K - 1 - v) a \ge 4$ terms. Across all pairs, this uses $\sum_{0 \le u < v < K - 1} (K - 1 - v) a^3 = C(K, 3) a^3 = n_0$ AND gates and $n_0 - C(K - 1, 2) a^2$ XOR gates: subtotal $2 n_0 - C(K - 1, 2) a^2$ gates.
2. **Stage 2 (Outer products $m[u, v; o_1, o_2]$):** For each $0 \le u < v \le K - 2$ and $(o_1, o_2) \in [a]^2$, compute $m[u, v; o_1, o_2] = q[u, o_1] \wedge q[v, o_2]$: subtotal $C(K - 1, 2) a^2$ AND gates.
3. **Stage 3 (Accumulation of all $m = K a$ outputs $A[t, s]$):** Form the AND terms for all three roles:
   - Role 1 ($t = u \in [0, K - 2)$): $q[v, o_2] \wedge Y[u, v; o_1, o_2]$ for $u < v \le K - 2$ ($C(K - 1, 2) a^2$ ANDs);
   - Role 2 ($t = v \in [1, K - 1)$): $q[u, o_1] \wedge Y[u, v; o_1, o_2]$ for $0 \le u < v$ ($C(K - 1, 2) a^2$ ANDs);
   - Role 3 ($t = w \in [2, K)$): $m[u, v; o_1, o_2] \wedge X[u, v, w; o_1, o_2, o_3]$ for $0 \le u < v < w$ ($n_0$ ANDs).
   Total Stage-3 ANDs: $T_{\mathrm{AND}} = n_0 + 2\, C(K - 1, 2) a^2$. Every output $A[t, s]$ receives at least one term (for $t = 0$: $(K - 2) a$ Role-1 terms; for $1 \le t \le K - 2$: $t a$ Role-2 terms; for $t = K - 1$: $C(K - 1, 2) a^2$ Role-3 terms), so chain-XORing per output uses exactly $T_{\mathrm{AND}} - K a$ XORs: subtotal $2 n_0 + 4\, C(K - 1, 2) a^2 - K a$ gates.

All input pairs across Stages 1–3 are distinct and non-constant, giving exact gate count:
$$G_{A, j} = \big(2 n_0 - C(K - 1, 2) a^2\big) + C(K - 1, 2) a^2 + \big(2 n_0 + 4\, C(K - 1, 2) a^2 - K a\big) = 4 n_0 + 4\, C(K - 1, 2) a^2 - K a.$$
Every output bit $A[t, s]$ depends on a unique subset of $X$ bits (Kind-2 compliant), and every gate in Stages 1–3 computes a distinct non-constant polynomial over independent $(X, q) \in \{0, 1\}^{n_0 + m}$; `odc_scan.py --full` confirms **0** removable gates on `(K = 4, a = 2)`.

### 4.3 Query: $G_Q = Q_{\mathrm{idx}}(K, b) + K \cdot 2^b$
$\mathsf{Query}$ decomposes into a deterministic procedure-defined index-to-vector subcircuit `build_index_simplex(K, b)` (exact gate count $Q_{\mathrm{idx}}(K, b)$) followed by a closed-form coin-masking layer of $m = K \cdot 2^b$ XOR gates:

- **Deterministic subcircuit `build_index_simplex(K, b)` (no coin inputs):** Takes only the binary index $i$ ($3b + \lceil \log_2 C(K, 3) \rceil$ wires), splits $i$ by pure wiring into $(o_3, o_2, o_1, r_{\mathrm{blk}})$, and computes the exact weight-3 vector $v \in \{0, 1\}^m$ in two parts using ONLY verbatim exempt reference circuits $E$ (`add_constant`) and $M$ (`build_mux_tree`), our balanced half-split 1-hot decoder `build_onehot`, and elementary 2-input gates:

1. **Part A: Thermometer block-triple unranking ($r_{\mathrm{blk}} \mapsto (f_1, f_2, f_3)$):**
   - *Largest block $w^* \in \{2, \dots, K - 1\}$ and residual $r_2 = r_{\mathrm{blk}} - C(w^*, 3) \in [0, C(K - 1, 2))$:*
     For each $w = 3, \dots, K - 1$, invoke $E(2^{w_{\mathrm{blk}}}, C(w, 3))$ on $r_{\mathrm{blk}}$ to obtain $(\mathrm{diff}_{3, w}, \mathrm{ge}_{3, w})$ with $\mathrm{ge}_{3, w} = [r_{\mathrm{blk}} \ge C(w, 3)]$. Because $0 = C(2, 3) < C(3, 3) < \dots < C(K - 1, 3) < C(K, 3)$, the bits $\mathrm{ge}_{3, w}$ form a monotone thermometer code: $\mathrm{ge}_{3, w} = 1$ iff $w \le w^*$. Thus the 1-hot indicators $f_3[w] = [w^* = w]$ are exact:
     $$f_3[2] = \neg \mathrm{ge}_{3, 3},\qquad f_3[w] = \mathrm{ge}_{3, w} \wedge \neg \mathrm{ge}_{3, w + 1}\;\;(3 \le w \le K - 2),\qquad f_3[K - 1] = \mathrm{ge}_{3, K - 1}.$$
     Initializing $r_2 = r_{\mathrm{blk}}[:w_{r_2}]$ ($w_{r_2} = \lceil \log_2 C(K - 1, 2) \rceil$) and sequentially applying $M(2, w_{r_2})$ with selector $\mathrm{ge}_{3, w}$ on $(r_2, \mathrm{diff}_{3, w}[:w_{r_2}])$ for $w = 3, \dots, K - 1$ overwrites $r_2$ for all $w \le w^*$ and leaves it unchanged for all $w > w^*$; hence after $w = K - 1$, $r_2 = \mathrm{diff}_{3, w^*}[:w_{r_2}] = r_{\mathrm{blk}} - C(w^*, 3) \in [0, C(w^*, 2)) \subseteq [0, C(K - 1, 2))$ identically (for $w^* = 2$, all $\mathrm{ge}_{3, w} = 0$ and $r_2 = r_{\mathrm{blk}} \in [0, C(2, 2)) = \{0\}$).
   - *Middle block $v^* \in \{1, \dots, K - 2\}$ and smallest block $u^* = r_2 - C(v^*, 2) \in [0, K - 2)$:*
     Identically, for $v = 2, \dots, K - 2$, invoke $E(2^{w_{r_2}}, C(v, 2))$ on $r_2$ to get $(\mathrm{diff}_{2, v}, \mathrm{ge}_{2, v})$ with $\mathrm{ge}_{2, v} = [r_2 \ge C(v, 2)] = [v \le v^*]$, forming exact 1-hot $f_2[1] = \neg \mathrm{ge}_{2, 2}$, $f_2[v] = \mathrm{ge}_{2, v} \wedge \neg \mathrm{ge}_{2, v + 1}$ ($2 \le v \le K - 3$), $f_2[K - 2] = \mathrm{ge}_{2, K - 2}$. Initializing $u_{\mathrm{vec}} = r_2[:w_u]$ ($w_u = \lceil \log_2(K - 2) \rceil$) and sequentially applying $M(2, w_u)$ with selector $\mathrm{ge}_{2, v}$ on $(u_{\mathrm{vec}}, \mathrm{diff}_{2, v}[:w_u])$ for $v = 2, \dots, K - 2$ yields $u_{\mathrm{vec}} = r_2 - C(v^*, 2) = u^* \in [0, v^*) \subseteq [0, K - 2)$ identically.
   - *Smallest block 1-hot $f_1[0..K - 3]$:* Call `build_onehot(c, u_vec, K - 2)` (balanced half-split range-aware 1-hot decoder: exact and 0-ODC on $[0, K - 2)$ for all $K - 2 \ge 2$).

2. **Part B: Per-block offset selection, gated balanced 1-hot expansion, and coin masking:**
   Split $b = b_L + b_H$ with $b_L = \lfloor b / 2 \rfloor \ge 1$, $b_H = b - b_L \ge 1$, $s_L = 2^{b_L}$, $s_H = 2^{b_H}$. For each block $t \in [K]$:
   - Select the active offset $o_t \in \{0, 1\}^b$ and activity bit $\mathrm{act}_t = \mathbf{1}[t \in \{u^*, v^*, w^*\}]$ using only the roles possible at block $t$:
     - $t = 0$: $o_0 = o_1$, $\mathrm{act}_0 = f_1[0]$.
     - $t = 1$: $o_1' = M(2, b)(f_2[1], o_1, o_2)$, $\mathrm{act}_1 = f_1[1] \vee f_2[1]$.
     - $2 \le t \le K - 3$: $o_{12} = M(2, b)(f_2[t], o_1, o_2)$, $o_t = M(2, b)(f_3[t], o_{12}, o_3)$, $\mathrm{act}_t = (f_1[t] \vee f_2[t]) \vee f_3[t]$.
     - $t = K - 2$: $o_{K - 2} = M(2, b)(f_3[K - 2], o_2, o_3)$, $\mathrm{act}_{K - 2} = f_2[K - 2] \vee f_3[K - 2]$.
     - $t = K - 1$: $o_{K - 1} = o_3$, $\mathrm{act}_{K - 1} = f_3[K - 1]$.
     (Whenever a literal selector has $\mathrm{neg} = 1$, $M(2, b)$ swaps its two vector arguments instead of emitting a NOT gate.)
   - Decode $L_t = \texttt{build\_onehot}(o_t[:b_L], s_L)$ and $H_t = \texttt{build\_onehot}(o_t[b_L:], s_H)$, gate $H_{g, t}[u] = \mathrm{act}_t \wedge H_t[u]$ for $u \in [s_H]$, and emit $v[t a + u s_L + v'] = H_{g, t}[u] \wedge L_t[v']$ for all $(u, v') \in [s_H] \times [s_L]$ (absorbing any $\mathrm{neg} = 1$ literal into a single 2-input gate).

- **Closed-form coin-masking layer ($+ K \cdot 2^b$ XOR gates):** Output $q^{(1)} = z$ (pure wiring, $0$ gates) and $q^{(2)}[p] = z[p] \oplus v[p]$ for each $p \in [m]$ ($m = K \cdot 2^b$ XOR gates). Because each XOR gate consumes a distinct independent coin input wire $z[p]$ that appears nowhere inside `build_index_simplex` or in any other XOR gate, all $m$ XOR gates are pairwise distinct, cannot structurally merge with `build_index_simplex`, lie in the live cone of $q^{(2)}$, and are individually irredundant (flipping $z[p]$ flips $q^{(2)}[p]$). Hence $G_Q = Q_{\mathrm{idx}}(K, b) + K \cdot 2^b$ exactly.

**Whole-range correctness and Kind-3 irredundancy of `build_index_simplex` (all $K \ge 4, b \ge 2$).** Part A computes exact $(f_1, f_2, f_3)$ by the thermometer identity above; since $u^* < v^* < w^*$, at most one of $f_1[t], f_2[t], f_3[t]$ is $1$ for every block $t$, so $o_t$ equals the exact offset ($o_1, o_2,$ or $o_3$) whenever $\mathrm{act}_t = 1$, and $v[t a + s] = \mathrm{act}_t \wedge [o_t = s]$ is exact for all $t \in [K], s \in [a]$. Every non-exempt gate is irredundant: every $f_3[w] = \mathrm{ge}_{3, w} \wedge \neg \mathrm{ge}_{3, w + 1}$ ($3 \le w \le K - 2$) takes values $(0, 1, 0)$ at $w^* = 2, w, K - 1$ (and similarly for $f_2[v]$); `build_onehot` is inductively 0-ODC; every block $t$ has both $\mathrm{act}_t = 0$ and $\mathrm{act}_t = 1$ across valid triples (since $K \ge 4$) with $o_t$ ranging over all $[0, 2^b)$ independently when $\mathrm{act}_t = 1$. Exhaustive `odc_scan.py` scans (exempting only verbatim $E$ and $M$) confirm **0** removable gates on `(4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (4, 3), (5, 3)` and on `(16, 4)` across all 560 block triples.

### 4.4 Reconstruction: $G_R = 3 K \cdot 2^b - 1$
`build_reconstruct_simplex(K, a)` computes $B[p] = A^{(1)}[p] \oplus A^{(2)}[p]$ ($m$ XORs), $t[p] = v[p] \wedge B[p]$ ($m$ ANDs), and $\bigoplus_{p=0}^{m - 1} t[p]$ ($m - 1$ XORs): exact total $G_R = 3 m - 1 = 3 K \cdot 2^b - 1$. Every wire $v[p]$ takes both $0$ and $1$ on valid indices, and on real PIR executions $(X, z)$ the three target bits $(B[\alpha], B[\beta], B[\gamma])$ map surjectively onto $\{0, 1\}^3$ while all other $B[p]$ vary independently. Full `odc_scan.py --full` verification on `(4, 2)` over 1,024 real PIR executions confirms **0** removable gates.

---

## 5. Exact evaluation at $n = 10^{12}$ (headline point `s3K72b8`)

At $K = 72$ and $b = 8$ ($a = 2^8 = 256$, $m = 72 \cdot 256 = 18{,}432$, $C(72, 3) = 59{,}640$, $C(71, 2) = 2{,}485$):
- $n_0 = 59{,}640 \cdot 2^{24} = 59{,}640 \cdot 16{,}777{,}216 = 1{,}000{,}593{,}162{,}240 \ge 10^{12}$ (`pad` to $n = 10^{12}$, only $0.059\%$ storage overhead).
- **Storage & preprocessing:** $S = P = 1{,}000{,}593{,}162{,}240$ ($G_P = 0$).
- **Reads & server work:** $R = B = \lceil 1{,}000{,}593{,}162{,}240 / 32768 \rceil = 30{,}535{,}680$, $U = n_0$, and
  $$G_A = 4 \cdot 1{,}000{,}593{,}162{,}240 + 4 \cdot 2{,}485 \cdot 65{,}536 - 18{,}432 = 4{,}003{,}024{,}058{,}368,$$
  so **$W = 32768 \cdot 30{,}535{,}680 + 4{,}003{,}024{,}058{,}368 = 5{,}003{,}617{,}220{,}608$**.
- **Communication:** $C_q = C_a = 18{,}432$, so **$C = 36{,}864$ bits**.
- **Client work:** $Q_{\mathrm{idx}}(72, 8) = 32{,}043$, $G_Q = Q_{\mathrm{idx}}(72, 8) + 18{,}432 = 50{,}475$, $G_R = 3 \cdot 18{,}432 - 1 = 55{,}295$, so **$L = 105{,}770$ gates**.

---

## 6. Verification and small-case testing (`rules.md` §8.5)

`costs.small_case_test()` runs in ~1 s and verifies:
1. 100% exhaustive evaluation of the procedure-defined deterministic circuit `build_index_simplex(K, b)` on **every** valid input $i \in [0, C(K, 3) \cdot 2^{3b})$ across all 8 `SMALL_CASES = [(4,2), (5,2), (6,2), (7,2), (8,2), (12,2), (4,3), (5,4)]` ($65{,}088$ distinct valid indices exhaustively verified across every output wire), asserting 100% branch coverage (`20/20` branches, 0 uncovered).
2. Full end-to-end PIR retrieval on built `Index + Coin-Mask + Answer_1 + Answer_2 + Reconstruct` circuits at `(4, 2)` across all 256 indices over 64 databases each, plus exact closed-form `Answer` and `Reconstruct` gate-count assertions on `(4, 2), (5, 2), (6, 2)`.
3. Boundary and pseudorandom query spot-checks on headline `PARAMS = [(72, 8)]`.

No automatic direct sums are nominated.

---

## 7. Relation to published work

- **Prior work.** Degree-3 partial-derivative two-server PIR with $O(n^{1/3})$ communication over $\mathbb{F}_2$ (embedding $n = \binom{m}{3}$ into the 3-simplex) goes back to Chor–Goldreich–Kushilevitz–Sudan (1995) and Woodruff–Yekhanin (*A Geometric Approach to Information-Theoretic Private Information Retrieval*, CCC 2005 / SIAM J. Comput. 2007).
- **Concrete refinements here.** Partitioning the $m = K \cdot 2^b$ coordinates into $K$ power-of-2 blocks eliminates all constant-division circuits (`D`) via pure wire slicing, reduces unranking to a tiny thermometer-code `E + M` block-triple unranker on $K = 72$ blocks (only $\approx 6{,}800$ gates) plus gated balanced 1-hot expansion ($G_Q = 50{,}475$), and factors server partial-derivative evaluation through shared $Y[u, v; o_1, o_2]$ projections ($G_A = 4 n_0 + 4\binom{K - 1}{2} a^2 - m$). At $n = 10^{12}$, `s3K72b8` lowers $C$ to **$36{,}864$ bits** ($-38.6\%$ vs. 3D Cube) and $L$ to **$105{,}770$ gates** ($-30.4\%$ vs. 3D Cube).
