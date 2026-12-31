# Zero-Masking Affine-Pad Mixed-$T$ Bilinear Four-Russians 3-Simplex PIR (4 KiB Records)

Exact concrete costs under `rules.md` (revision 6.4), block size $w = 32768$ (4 KiB), for database size $n = 10^{12}$ bits.

Notation: $w = 32768 = 2^{15}$. $C(a, b) = \binom{a}{b}$ ($0$ if $b < 0$ or $b > a$). $[K] = \{0, \dots, K - 1\}$. All arithmetic on database bits is over $\mathbb{F}_2$; $\oplus$ denotes XOR.

---

## 0. Main theorem

**Theorem.** Let $K \ge 4$, $b \ge 3$ ($a = 2^b \ge 8$), and $k = 2^c \ge 2$ be integers satisfying $k \cdot (K - 2) \cdot a = w$ (or in general $w_{\mathrm{blk}} = k(K - 2)a$ for small-case testing), and for each group $u \in [K]$ let $P_u = (g_{u, 0}, \dots, g_{u, T_u - 1})$ be a chunk partition of $a$ with $T_u \ge 2$, $\sum_{i=0}^{T_u - 1} g_{u, i} = a$, $g_{u, i} \ge 3$, and at least $3$ groups containing $g_{\max} := \max_{u, i} g_{u, i}$. Put $m = K \cdot a$, $n_0 = k \cdot C(K, 3) \cdot a^3$, $E_u := \sum_{i=0}^{T_u - 1} (2^{g_{u, i}} - 1)$, $N_{\mathrm{tiles}} := \sum_{0 \le u < v < K} T_u T_v$, and $E_{\mathrm{pairs}} := \sum_{0 \le u < v < K} E_u E_v$.

There is a two-server PIR protocol $(\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$ for databases of $n_0 = k \cdot C(K, 3) \cdot a^3$ bits with **perfect correctness** ($\varepsilon_c = 0$) and **perfect one-server privacy** ($\varepsilon_p = 0$) whose exact per-server quantities (identical for $j \in \{1, 2\}$) and exact client gate counts are:

| Quantity | Exact expression (both servers $j \in \{1, 2\}$) |
|---|---|
| $n_0$ | $k \cdot C(K, 3) \cdot a^3$ |
| $S_j$ | $w \cdot (N_{\mathrm{tiles}} + E_{\mathrm{pairs}})$ |
| $R_j$ | $N_{\mathrm{tiles}}$ |
| $B_j$ | $N_{\mathrm{tiles}}$ |
| $U_j$ | $w \cdot N_{\mathrm{tiles}}$ |
| $G_{A, j}$ | $\sum_{u=0}^{K-1} (7a - 6 T_u) + \sum_{0 \le u < v < K} \sum_{i, j} \big(3 \min(g_{u, i}, g_{v, j}) + 6 \max(g_{u, i}, g_{v, j}) - 3\big) + N_{\mathrm{tiles}} \cdot w - k \cdot m$ |
| $G_{P, j}$ | $k a^2 C(K - 1, 2) \sum_{u=0}^{K-1} (E_u - a) + w \cdot E_{\mathrm{pairs}} + w \cdot (N_{\mathrm{tiles}} - 2 C(K, 2))$ |
| $C_{q, j}$, $C_{a, j}$ | $m$, $\; k \cdot m$ |
| $G_Q$ | $Q_{\mathrm{idx}}(K, b) + m$ (deterministic E+M 3-simplex unranker `build_index_simplex` + $m$ coin XORs, §3.3) |
| $G_R$ | $3 k m - k + 3(k - 1)$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

At the nominated native point `s3frpK130b7c2` ($K = 130, b = 7, a = 128, k = 2$, $54$ groups with balanced $T_1 = 19$ partition $(7^{14}, 6^5)$ and $76$ groups with balanced $T_2 = 20$ partition $(7^8, 6^{12})$; $n_0 = 1{,}500{,}554{,}199{,}040 \ge 10^{12}$), under the `pad` conversion at $n = 10^{12}$ bits, the protocol achieves exact scores:
$$(W, S, C, L, P) = (210{,}953{,}049{,}829,\; 997{,}516{,}181{,}962{,}752,\; 49{,}920,\; 157{,}049,\; 2{,}057{,}539{,}455{,}614{,}976),$$
reducing $W$ by $37.50\%$, $C$ by $1.52\%$, $W \cdot C$ by **$38.45\%$** ($1.0531 \times 10^{16}$ vs $1.7108 \times 10^{16}$), and $W \cdot L$ by **$33.41\%$** ($3.3130 \times 10^{16}$ vs $4.9751 \times 10^{16}$) compared to the prior record `s3frK66b8c2` (`211a3603`).

---

## 1. Protocol overview and zero-masking affine-pad layout

### 1.1 Multi-copy 3-simplex indexing and degree-3 polynomials
Partition $[m] = [K \cdot a]$ into $K$ contiguous groups of size $a = 2^b$. The database $x \in \{0, 1\}^{n_0}$ is indexed by copy $d \in [k]$, ordered group triple $0 \le p < q < r < K$, and within-group offsets $(o_p, o_q, o_r) \in [a]^3$, defining $k$ homogeneous degree-3 multilinear polynomials on $\{0, 1\}^m$:
$$f_d(y) = \bigoplus_{0 \le p < q < r < K} \bigoplus_{o_p, o_q, o_r \in [a]} X_{d, p, q, r}[o_p, o_q, o_r] \, y_{p, o_p} y_{q, o_q} y_{r, o_r}.$$
The 1st-order partial derivative of $f_d$ with respect to coordinate $(w_{\mathrm{out}}, o_w)$ is the bilinear sum
$$\partial_{w_{\mathrm{out}}, o_w} f_d(y) = \bigoplus_{\substack{0 \le u < v < K \\ u, v \ne w_{\mathrm{out}}}} \bigoplus_{i=0}^{T_u - 1} \bigoplus_{j=0}^{T_v - 1} T_{u, v, i, j}\big[y_{u, i},\, y_{v, j}\big]_{d, w_{\mathrm{out}}, o_w},$$
where $y_{u, i} \in \{0, 1\}^{g_{u, i}}$ is chunk $i$ of group $u$ in $y$, and for every pair $0 \le u < v < K$ and chunk pair $(i, j) \in [T_u] \times [T_v]$, $T_{u, v, i, j}[x_i, y_j] \in \{0, 1\}^{w}$ packs all $k \cdot (K - 2) \cdot a = w$ target coordinates $(d \in [k], w_{\mathrm{out}} \in [K] \setminus \{u, v\}, o_w \in [a])$ into one exact 4 KiB block! Notice $T_{u, v, i, j}[x_i, y_j] = 0^w$ whenever $x_i = 0$ or $y_j = 0$.

### 1.2 Eliminating $N_{\mathrm{tiles}} \cdot w$ server masking gates via Unique Copy-Swapped Diagonal-First Affine Pads
In standard bilinear Four-Russians 3-simplex PIR (`211a3603`), omitting zero chunks from each tile table saves storage, but forces the server to AND every read 4 KiB block with a 1-bit non-zero flag $\mathrm{nz}_{u, v, i, j} = \mathrm{nz}(y_{u, i}) \wedge \mathrm{nz}(y_{v, j})$, costing $N_{\mathrm{tiles}} \cdot w$ extra AND gates ($33\%$ of total server work $W$!).

We eliminate **all** $N_{\mathrm{tiles}} \cdot w$ data-path masking gates by assigning each pair $0 \le u < v < K$ ($M = T_u T_v \ge 4$ tiles) a sequence of $M$ $w$-bit **affine pads** $P^{(u, v)}_{i, j} \in \{0, 1\}^w$ satisfying $\bigoplus_{i, j} P^{(u, v)}_{i, j} = 0^w$:
- Order the $M = T_u T_v$ chunk pairs in **diagonal-first order** $\pi_0 = (0, 0)$, $\pi_1 = (1, 1)$, followed by the remaining $(i, j)$ in row-major order.
- Let $\mathrm{others}(u, v) = (w_0 < \dots < w_{K - 3})$ list $[K] \setminus \{u, v\}$, and let $s_{u, i} = \sum_{i' < i} g_{u, i'}$ be the start offset of chunk $i$ in group $u$.
- For the first $M - 1$ tiles $(i, j) = \pi_t$ ($0 \le t < M - 1$), define bit position $\mathrm{pos} = (d, w_{\mathrm{idx}}, o_w)$ of $P^{(u, v)}_{i, j}$ to be the single raw database bit from the **opposite copy** $d \oplus 1$ and the **shifted third group** $z = w_{(w_{\mathrm{idx}} + 1) \bmod (K - 2)} \ne w_{w_{\mathrm{idx}}}$:
  $$P^{(u, v)}_{i, j}[d, w_{\mathrm{idx}}, o_w] := X_{d \oplus 1,\; \{u, v, z\}}\big[s_{u, i},\; s_{v, j},\; (o_w + 1) \bmod a\big].$$
- For the final tile $(i, j) = \pi_{M - 1}$, define
  $$P^{(u, v)}_{\pi_{M - 1}} := \bigoplus_{t=0}^{M - 2} P^{(u, v)}_{\pi_t}.$$
- **Data-structure layout of $DS_j$:** Both servers store identical $DS_1 = DS_2 \in \{0, 1\}^{w \cdot (N_{\mathrm{tiles}} + E_{\mathrm{pairs}})}$, partitioned into $N_{\mathrm{tiles}}$ contiguous disjoint tile tables. Tile $(u, v, i, j)$ (with chunk sizes $g_1 = \min(g_{u, i}, g_{v, j})$, $g_2 = \max(g_{u, i}, g_{v, j})$, $e_1 = 2^{g_1} - 1$, $e_2 = 2^{g_2} - 1$) owns $1 + e_1 e_2$ consecutive 4 KiB blocks:
  - **Local slot $0$:** stores $P^{(u, v)}_{i, j}$;
  - **Local slots $1 + \mathrm{fx}(x) \cdot e_2 + \mathrm{gy}(y) \in [1, e_1 e_2]$** (for all $(x, y) \in (\{0, 1\}^{g_1} \setminus \{0\}) \times (\{0, 1\}^{g_2} \setminus \{0\})$, where $\mathrm{fx}(x) = 0$ if $x = e_1$ else $x$, and $\mathrm{gy}(y) = 0$ if $y = e_2$ else $y$): stores
    $$T'_{u, v, i, j}[x, y] := T_{u, v, i, j}[x, y] \oplus P^{(u, v)}_{i, j}.$$

Consequently, on **every** query $y$, reading slot $0$ whenever $x = 0$ or $y = 0$ and slot $1 + \mathrm{fx}(x) e_2 + \mathrm{gy}(y)$ otherwise returns $T_{u, v, i, j}[x, y] \oplus P^{(u, v)}_{i, j}$ unconditionally! XORing all $T_u T_v$ tiles for pair $(u, v)$ yields
$$\bigoplus_{i=0}^{T_u - 1} \bigoplus_{j=0}^{T_v - 1} \big(T_{u, v, i, j}[y_{u, i}, y_{v, j}] \oplus P^{(u, v)}_{i, j}\big) = \left(\bigoplus_{i, j} T_{u, v, i, j}[y_{u, i}, y_{v, j}]\right) \oplus \underbrace{\bigoplus_{i, j} P^{(u, v)}_{i, j}}_{=\,0^w},$$
eliminating all $N_{\mathrm{tiles}} \cdot w$ data-path masking AND gates for **every** $T_u, T_v \ge 2$ (both odd and even $T_u T_v$!) while costing only $1$ local pad block per tile ($0.010\%$ of storage) and $g_1 + g_2 \approx 13$ address-masking AND gates per tile instead of $w = 32768$!

---

## 2. Correctness ($\varepsilon_c = 0$) and Privacy ($\varepsilon_p = 0$)

**Correctness.** Fix any database $X$, any copy $d^* \in [k]$ and triple $S = \{(p, o_p), (q, o_q), (r, o_r)\}$ with indicator $v = 1_S \in \{0, 1\}^m$ (weight 3), and any coin vector $z \in \{0, 1\}^m$. Set $q_1 = z$ and $q_2 = z \oplus v$. By §1.2, for each $j \in \{1, 2\}$, server $j$ computes the exact vector of all $k \cdot m$ partial derivatives $a_{j, d, u} = \partial_u f_d(q_j)$. In $\mathsf{Reconstruct}$, for each copy $d \in [k]$,
$$\bigoplus_{u \in [m]} v_u \cdot \big(a_{1, d, u} \oplus a_{2, d, u}\big) = \bigoplus_{u \in S} \big(\partial_u f_d(z) \oplus \partial_u f_d(z \oplus 1_S)\big).$$
Testing any degree-3 monomial $g_T(y) = y_a y_b y_c$ ($|T| = 3$):
- If $T = S$: for each $u \in S$ ($S \setminus \{u\} = \{a, b\}$), $\partial_u g_S(z) \oplus \partial_u g_S(z \oplus 1_S) = z_a z_b \oplus (z_a \oplus 1)(z_b \oplus 1) = z_a \oplus z_b \oplus 1$. Summing over the 3 elements $u \in S$ gives $2(z_a \oplus z_b \oplus z_c) \oplus 3 \equiv 1 \pmod 2$.
- If $|T \cap S| = 2$ (say $T = \{a, b, e\}$ with $e \notin S$): $\partial_a g_T(z) \oplus \partial_a g_T(z \oplus 1_S) = z_e (z_b \oplus (z_b \oplus 1)) = z_e$, and identically for $b$, while $\partial_c g_T = 0$; summing gives $z_e \oplus z_e = 0$.
- If $|T \cap S| \le 1$: for every $u \in S$, $\partial_u g_T(y)$ depends on at most $0$ variables in $S$, so $\partial_u g_T(z) = \partial_u g_T(z \oplus 1_S)$ and the sum is $0$.
Hence copy $d$'s dot product equals $X_{d, S}$ identically, and `M(k, 1)` selects copy $d^*$, yielding **perfect correctness** ($\varepsilon_c = 0$).

**Privacy.** Each server $j \in \{1, 2\}$ holds deterministic $DS_j$ and receives $q_j \in \{0, 1\}^m$. Because $z$ is uniform on $\{0, 1\}^m$, both $q_1 = z$ and $q_2 = z \oplus v$ are identically uniform on $\{0, 1\}^m$ for every index $(d^*, S)$. Hence **privacy is perfect** ($\varepsilon_p = 0$).

---

## 3. Explicit circuits, exact gate counts, and no-padding verification

### 3.1 Preprocessing: $G_{P, j} = k a^2 C(K - 1, 2) \sum_u (E_u - a) + w E_{\mathrm{pairs}} + w (N_{\mathrm{tiles}} - 2 C(K, 2))$
`build_preprocess_s3frp` constructs $DS_j$ in three gate-disjoint classes:
- **Class A (Stage 1 deduplicated 1D intra-chunk XORs, `get_1d`):** For every copy $d \in [k]$, every unordered triple $\{b_1, b_2, b_3\}$, every choice of active group $b_1$ ($3$ choices), every chunk $c_i$ of $b_1$, every non-singleton mask $x \subseteq [g_{b_1, c_i}]$ ($|x| \ge 2$, $E_{b_1} - a$ masks per group), and every $(o_2, o_3) \in [a]^2$, compute the 1D XOR sum via 1 XOR gate (canonicalizing $(b_2, o_2) < (b_3, o_3)$). Count: $k a^2 C(K - 1, 2) \sum_{u=0}^{K-1} (E_u - a)$ XOR gates.
- **Class B (Diagonal-first pad accumulation):** For each pair $0 \le u < v < K$ ($M = T_u T_v$ tiles), tiles $\pi_0, \dots, \pi_{M - 2}$ use raw database bits ($0$ gates), and tile $\pi_{M - 1}$ XORs them sequentially using $M - 2$ XOR gates per bit position, totaling $w \sum_{u < v} (T_u T_v - 2) = w (N_{\mathrm{tiles}} - 2 C(K, 2))$ XOR gates.
- **Class C (Stage 2 padded 2D tile tables):** For each tile $(u, v, i, j)$ ($g_1 \le g_2$, $e_1 = 2^{g_1} - 1, e_2 = 2^{g_2} - 1$) and each bit position $\mathrm{pos} = (d, w_{\mathrm{idx}}, o_w)$:
  - When $|y_v| = 1$ ($g_2$ values) and any $x_v \in [1, e_1]$: $T'[x_v, y_v] = S_{1\mathrm{D}}(x_v, o_y) \oplus P[\mathrm{pos}]$ ($g_2 e_1$ XORs).
  - When $|y_v| \ge 2$ ($e_2 - g_2$ values): for $|x_v| = 1$, $T'[e_\alpha, y_v] = S_{1\mathrm{D}}(y_v, o_x) \oplus P[\mathrm{pos}]$ ($g_1 (e_2 - g_2)$ XORs); for $|x_v| \ge 2$ ($x_v = x'_v \oplus e_\alpha$, $x'_v \ne 0$), $T'[x_v, y_v] = T'[x'_v, y_v] \oplus S_{1\mathrm{D}}(y_v, o_x)$ ($(e_1 - g_1)(e_2 - g_2)$ XORs — zero extra pad XORs!).
  Summing gives $g_2 e_1 + g_1(e_2 - g_2) + (e_1 - g_1)(e_2 - g_2) = e_1 e_2$ XORs per bit position, totaling $w \sum_{u < v} E_u E_v = w E_{\mathrm{pairs}}$ XOR gates.

**Lemma 1 (Whole-range zero-merge & live-cone exactness of `build_preprocess_s3frp`).** For all $K \ge 4$, $b \ge 3$ ($a \ge 8$), $k = 2^c \ge 2$, and valid partitions $\{P_u\}$:
1. *Zero merges between Classes A, B, C:* Every Class A gate depends solely on copy $d$ varying within a single chunk of one group; every Class B gate depends solely on copy $d \oplus 1$ varying across **two** groups $(u, v)$ (since $\pi_0 = (0, 0)$ and $\pi_1 = (1, 1)$ lie in distinct chunks of **both** $u$ and $v$!); every Class C gate has non-empty variable support in **both** copy $d$ (triple $T_1 = \{u, v, w_{\mathrm{out}}\}$) and copy $d \oplus 1$ (triple $T_2 = \{u, v, z\}$, $z \ne w_{\mathrm{out}}$). Thus Classes A, B, and C are pairwise disjoint.
2. *Zero intra-class merges:* Within Class A, canonical keys $(d, b_1, c_i, \mathrm{mask}, (b_2, o_2) < (b_3, o_3))$ map to distinct variable supports. Within Class B, the first gate $P_{\pi_0} \oplus P_{\pi_1}$ uniquely identifies $\{u, v\}$ as the two groups whose chunk-start offsets change (and $(z, (o_w + 1) \bmod a)$ as the fixed third coordinate), and subsequent prefix XORs have strictly increasing support sizes $3, \dots, M - 1$. Within Class C, since $w_{\mathrm{out}} \ne z$, the intersection $T_1 \cap T_2 = \{u, v\}$ uniquely recovers the pair $\{u, v\}$, $w_{\mathrm{out}} \in T_1 \setminus \{u, v\}$, and $z \in T_2 \setminus \{u, v\}$; swapping copy $d$ with copy $d \oplus 1$ would require both $o'_w \equiv o_w + 1 \pmod a$ and $o_w \equiv o'_w + 1 \pmod a$, i.e. $2 \equiv 0 \pmod a$, impossible for $a = 2^b \ge 8$.
3. *Live-cone & Kind-1 compliance:* Every Class A gate feeds at least one Class C table output; every Class B gate feeds local slot $0$ (and Class C outputs) of tile $\pi_{M - 1}$; every Class C gate is an explicit output block of $DS_j$. Every local slot $0$ ($P^{(u, v)}_{i, j}$) is read whenever $y_{u, i} = 0$ or $y_{v, j} = 0$ and feeds the XOR accumulator directly to $a_j$ (flipping any bit of slot $0$ flips the corresponding output bit of $a_j$); every non-zero slot $1 + \mathrm{fx}(x) e_2 + \mathrm{gy}(y)$ is read whenever $(y_{u, i}, y_{v, j}) = (x, y)$. Thus $DS_j$ has zero padding (Kind-1 compliant) and exact size $G_{P, j}$. $\square$

### 3.2 Answer: $G_{A, j}$ and Zero-Masking Tile Addressing
1. **Per-chunk preparation (`build_x_prep`):** For every group $u \in [K]$ and chunk $i \in [T_u]$ of size $g = g_{u, i} \ge 3$, compute `x_nz` ($g - 1$ ORs), `all1` ($g - 1$ ANDs), `fx` ($g$ gates `0b0100`), `neg_fx` and `bor` ($2g - 2$ gates), and `high_sub` ($2g - 2$ gates): exactly $7g - 6$ gates per chunk, totaling $\sum_{u=0}^{K-1} (7a - 6 T_u)$ gates. Because at least $3$ groups contain $g_{\max}$, every chunk in every group serves as both smaller-operand `x` and larger-operand `y` across pairs $(u, v)$ via the tie-breaker `g_u < g_v or (g_u == g_v and ((u + v) & 1) == 0)`, making all $7g - 6$ gates live.
2. **Per-tile address (`build_tile_addr_p1` + `nz`-masking):** For each tile $(u, v, i, j)$ ($3 \le g_1 \le g_2$), compute $\mathrm{nz} = x_{\mathrm{nz}} \wedge y_{\mathrm{nz}}$ ($1$ AND), form `bx = neg_fx + [bor]*(g2 - g1) + high_sub` ($g_1 + g_2$ wires representing $\mathrm{fx}(x) \cdot (2^{g_2} - 1)$), add `bx + gy + 1` via `build_tile_addr_p1` (feeding carry-in `ONE` into bit $0$: $2$ gates at $p = 0$, $5(g_2 - 1)$ gates at $1 \le p < g_2$, $2(g_1 - 1)$ gates at $g_2 \le p < g_1 + g_2 - 1$, $1$ XOR at $p = g_1 + g_2 - 1$, totaling $2g_1 + 5g_2 - 4$ gates), and mask the $g_1 + g_2$ address bits with $\mathrm{nz}$ ($g_1 + g_2$ ANDs). Total per tile: $1 + (2g_1 + 5g_2 - 4) + (g_1 + g_2) = 3g_1 + 6g_2 - 3$ gates!
   When $x = 0$ or $y = 0$, $\mathrm{nz} = 0$ forces local address $0$ (reading $P^{(u, v)}_{i, j}$); when $x \ne 0$ and $y \ne 0$, $\mathrm{nz} = 1$ outputs $\mathrm{fx}(x) e_2 + \mathrm{gy}(y) + 1 \in [1, e_1 e_2]$ (reading $T'_{u, v, i, j}[x, y]$).
3. **Zero-masking XOR accumulation:** Read $N_{\mathrm{tiles}}$ disjoint 4 KiB blocks (`R = B = N_tiles`, `U = w * N_tiles`, Kind-4 compliant since all tile tables are disjoint). For each of the $k m$ answer bits $(d, w_{\mathrm{out}}, o_w)$, XOR all contributing tile bits directly with **zero** `nz` masking gates. Since each tile contributes $w$ bits and there are $k m$ output bits, the exact XOR count is $N_{\mathrm{tiles}} \cdot w - k m$.

Summing (1)–(3) yields exact $G_{A, j}$. `costs.small_case_test()` exhaustively verifies `0` ODC-removable gates on `build_x_prep` + `build_tile_addr_p1` + `nz`-masking across all $(g_1, g_2) \in \{(3, 3), (3, 4), (4, 4), (4, 5), (5, 5)\}$ and exact truth tables through $(6, 6)$, plus exact `GA == GA_s3frp_closed` on uniform, mixed, and odd+even-$T$ cases.

### 3.3 Query: $G_Q = Q_{\mathrm{idx}}(K, b) + m$
Identical verbatim E+M 3-simplex unranker `build_index_simplex(K, b)` from prior accepted submissions (`b54cc46c`, `211a3603`), using solely verbatim exempt reference circuits $E$ (`add_constant`) and $M(2, \cdot)$ (`build_mux_tree`), 1-hot decoders `build_onehot`, and $m$ coin-masking XOR gates $q_2 = z \oplus v$ ($q_1 = z$ by wiring). At $K = 130, b = 7$: $Q_{\mathrm{idx}}(130, 7) = 40{,}568 \implies G_Q = 40{,}568 + 16{,}640 = 57{,}208$.

### 3.4 Reconstruct: $G_R = 3 k m - k + 3(k - 1)$
Identical to `211a3603`: for each copy $d \in [k]$, compute $a_1^{(d)} \oplus a_2^{(d)}$ ($m$ XORs), mask with $v$ ($m$ ANDs), and XOR-reduce ($m - 1$ XORs), totaling $k(3m - 1)$ gates; then select copy $d^*$ via verbatim $M(k, 1)$ ($3(k - 1)$ gates). At $K = 130, b = 7, k = 2$: $G_R = 6 \cdot 16{,}640 - 2 + 3 = 99{,}841$.

---

## 4. Exact numerical evaluation at $n = 10^{12}$ (`s3frpK130b7c2`)

For `s3frpK130b7c2`: $K = 130$, $b = 7$ ($a = 128$), $k = 2$ ($k(K - 2)a = 2 \cdot 128 \cdot 128 = 32768 = w$), $m = 130 \cdot 128 = 16{,}640$:
- $K_1 = 54$ groups with $T_1 = 19$ balanced partition $P_{19} = (7^{14}, 6^5)$, $E_1 = 14 \cdot 127 + 5 \cdot 63 = 2{,}093$;
- $K_2 = 76$ groups with $T_2 = 20$ balanced partition $P_{20} = (7^8, 6^{12})$, $E_2 = 8 \cdot 127 + 12 \cdot 63 = 1{,}772$.
- $n_0 = 2 \cdot C(130, 3) \cdot 128^3 = 2 \cdot 357{,}760 \cdot 2{,}097{,}152 = 1{,}500{,}554{,}199{,}040 \ge 10^{12}$.
- $N_{\mathrm{tiles}} = C(54, 2) \cdot 19^2 + 54 \cdot 76 \cdot 19 \cdot 20 + C(76, 2) \cdot 20^2 = 516{,}591 + 1{,}559{,}520 + 1{,}140{,}000 = 3{,}216{,}111$.
- $E_{\mathrm{pairs}} = C(54, 2) \cdot 2093^2 + 54 \cdot 76 \cdot 2093 \cdot 1772 + C(76, 2) \cdot 1772^2 = 30{,}438{,}541{,}391$.
- $S_1 = S_2 = 32768 \cdot (3{,}216{,}111 + 30{,}438{,}541{,}391) = 997{,}516{,}181{,}962{,}752$ bits ($997.52\,n \le 1000n$).
- $R_1 = R_2 = B_1 = B_2 = 3{,}216{,}111$; $U_1 = U_2 = 32768 \cdot 3{,}216{,}111 = 105{,}385{,}525{,}248$.
- $G_{A, 1} = G_{A, 2} = 105{,}567{,}524{,}581 \implies W = U_1 + G_{A, 1} = 210{,}953{,}049{,}829$.
- $G_{P, 1} = G_{P, 2} = 1{,}060{,}023{,}273{,}652{,}224 \implies P = S_1 + G_{P, 1} = 2{,}057{,}539{,}455{,}614{,}976$.
- $C_q = 16{,}640$, $C_a = 33{,}280 \implies C = 49{,}920$.
- $G_Q = 57{,}208$, $G_R = 99{,}841 \implies L = 157{,}049$.
- Regime products: $W \cdot C = 1.0531 \times 10^{16}$ ($-38.45\%$ vs `s3frK66b8c2`), $W \cdot L = 3.3130 \times 10^{16}$ ($-33.41\%$ vs `s3frK66b8c2`).

---

## 5. Verification (`costs.py` `small_case_test` and ODC audits)

Running `python3 costs.py` with `{"mode": "small_case_test", "k": 12}` verifies (in $< 6\text{s}$ and $< 275\text{ MB}$ RSS):
1. **100% unrank branch coverage:** Every branch of `build_index_simplex` executed on `(130, 7)` is covered by exhaustive `EXHAUSTIVE_UNRANK_CASES` `[(4, 3), (5, 3), (6, 3)]`.
2. **Exhaustive `build_index_simplex` verification:** All inputs of `(4, 3)`, `(5, 3)`, `(6, 3)` plus 128 spot checks on `(130, 7)` match direct 3-simplex unranking bit-for-bit.
3. **Full 64-DB end-to-end PIR retrieval + exact `GP == GP_s3frp_closed` and `GA == GA_s3frp_closed` (`DIFF == 0`):** Verified on uniform `(4, 3)` and mixed-partition `(5, 3)` (including all-zero queries exercising local pad slot $0$ on every tile), plus `GA == GA_s3frp_closed` on odd+even-$T$ mixed `(5, 4)` (`3x(6,5,5) + 2x(4,4,4,4)`).
4. **Strict in-sandbox ODC audits (ALL `0` removable):**
   - `build_x_prep` + `build_tile_addr_p1` + `nz`-masking: exhaustive ODC scan across $(3, 3), (3, 4), (4, 4), (4, 5), (5, 5)$ confirms `0` removable gates.
   - `build_index_simplex(4, 3)` exhaustive ($2{,}048$ inputs) and headline `build_index_simplex(130, 7)` stratified ($6{,}400$ inputs covering all $16{,}640$ outputs and all $u, v, w$ transitions): `0` non-exempt removable gates.
   - `build_reconstruct_s3frp(4, 3, 2)`: `0` removable gates.

---

## 6. Relation to prior work

Builds directly on our accepted Aligned Multi-Copy Bilinear Four-Russians 3-Simplex PIR (`211a3603-9273-4e6d-aab2-12930cb34180`, `s3frK66b8c2`) and Power-of-2 Block 3-Simplex PIR (`b54cc46c-a4f9-4d41-aa36-a7eb6c3eae03`, `s3K72b8`). The key new contributions are: (i) eliminating all $N_{\mathrm{tiles}} \cdot w$ server data-path `nz`-masking AND gates via Unique Copy-Swapped Diagonal-First Affine Pads (cutting server work $W$ by $33\%$ immediately, with zero duplicate pad blocks and exact zero-merge preprocessing Lemma 1), and (ii) mixed-$T$ per-group chunk partitioning ($54 \times T_1 = 19$ + $76 \times T_2 = 20$ at $K = 130, b = 7$) utilizing $99.75\%$ of the $1000n$ storage budget to further cut $W$ to $210.95\text{B}$ and $C$ to $49{,}920$, improving $W \cdot C$ by $38.45\%$ and $W \cdot L$ by $33.41\%$.
