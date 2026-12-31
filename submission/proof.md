# Single-Copy Aligned-Gap Zero-Masking Affine-Pad Mixed-$T$ Bilinear Four-Russians 3-Simplex PIR with Run-Encoded Unranking (4 KiB Blocks)

Exact concrete costs under `rules.md` (revision 6.4), block size $w = 32768$ (4 KiB), for database size $n = 10^{12}$ bits.

Notation: $w = 32768 = 2^{15}$. $C(a, b) = \binom{a}{b}$ ($0$ if $b < 0$ or $b > a$). $[K] = \{0, \dots, K - 1\}$. All arithmetic on database bits is over $\mathbb{F}_2$; $\oplus$ denotes XOR.

---

## 0. Main theorem

**Theorem.** Let $K \ge 8$, $b \ge 3$ ($a = 2^b \ge 8$), and $k = 2^c \ge 1$ be integers whose payload width $w_{\mathrm{eff}} := k \cdot (K - 2) \cdot a$ satisfies $w / 2 < w_{\mathrm{eff}} \le w$ (for general block size $W_{\mathrm{blk}} \in [w_{\mathrm{eff}}, 2 w_{\mathrm{eff}})$, with $W_{\mathrm{blk}} = w = 32768$ at $n = 10^{12}$), and for each group $u \in [K]$ let $P_u = (g_{u, 0}, \dots, g_{u, T_u - 1})$ be a chunk partition of $a$ with $T_u \ge 2$, $\sum_{i=0}^{T_u - 1} g_{u, i} = a$, $g_{u, i} \ge 3$, and at least $3$ groups containing $g_{\max} := \max_{u, i} g_{u, i}$. Put $m = K \cdot a$, $n_0 = k \cdot C(K, 3) \cdot a^3$, $E_u := \sum_{i=0}^{T_u - 1} (2^{g_{u, i}} - 1)$, $N_{\mathrm{tiles}} := \sum_{0 \le u < v < K} T_u T_v$, and $E_{\mathrm{pairs}} := \sum_{0 \le u < v < K} E_u E_v$.

There is a two-server PIR protocol $(\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$ for databases of $n_0 = k \cdot C(K, 3) \cdot a^3$ bits with **perfect correctness** ($\varepsilon_c = 0$) and **perfect one-server privacy** ($\varepsilon_p = 0$) whose exact per-server quantities (identical for $j \in \{1, 2\}$) and exact client gate counts are:

| Quantity | Exact expression (both servers $j \in \{1, 2\}$) |
|---|---|
| $n_0$ | $k \cdot C(K, 3) \cdot a^3$ |
| $S_j$ | $(N_{\mathrm{tiles}} + E_{\mathrm{pairs}} - 1) \cdot w + w_{\mathrm{eff}}$ |
| $R_j$ | $N_{\mathrm{tiles}}$ |
| $B_j$ | $N_{\mathrm{tiles}}$ |
| $U_j$ | $w_{\mathrm{eff}} \cdot N_{\mathrm{tiles}}$ |
| $G_{A, j}$ | $\sum_{u=0}^{K-1} (7a - 6 T_u) + \sum_{0 \le u < v < K} \sum_{i, j} \big(3 \min(g_{u, i}, g_{v, j}) + 6 \max(g_{u, i}, g_{v, j}) - 3\big) + N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}} - k \cdot m$ |
| $G_{P, j}$ | $k a^2 C(K - 1, 2) \sum_{u=0}^{K-1} (E_u - a) + w_{\mathrm{eff}} \cdot E_{\mathrm{pairs}} + w_{\mathrm{eff}} \cdot (N_{\mathrm{tiles}} - 2 C(K, 2))$ |
| $C_{q, j}$, $C_{a, j}$ | $m$, $\; k \cdot m$ |
| $G_Q$ | $Q_{\mathrm{idx}}(K, b) + m$ (deterministic run-encoded 3-simplex unranker `build_index_simplex` + $m$ coin XORs, §3.3) |
| $G_R$ | $3 k m - k + 3(k - 1)$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

At the nominated native point `s3frpgK143b7c1` ($K = 143, b = 7, a = 128, k = 1$, $w_{\mathrm{eff}} = 18{,}048$, $125$ groups with balanced $T_1 = 20$ partition $(7^8, 6^{12})$ and $18$ groups with balanced $T_2 = 21$ partition $(7^2, 6^{19})$; $n_0 = 1{,}000{,}742{,}060{,}032 \ge 10^{12}$), under the `pad` conversion at $n = 10^{12}$ bits, the protocol achieves exact scores:
$$(W, S, C, L, P) = (209{,}205{,}423{,}923,\; 997{,}662{,}779{,}819{,}648,\; 36{,}608,\; 105{,}702,\; 1{,}584{,}768{,}499{,}938{,}944),$$
establishing a **new official overall communication record $C = 36{,}608$** ($-0.69\%$ below `s3K72b8`'s $36{,}864$ and $-16.37\%$ below `s3frpgK114b7c2`'s $43{,}776$), cutting server work $W$ by **$95.82\%$** ($23.9\times$) compared to `s3K72b8` (`5,003.6B`), and cutting $L$ by **$22.89\%$** and $P$ by **$17.53\%$** compared to `s3frpgK114b7c2` (`21a1cb3c`).

---

## 1. Protocol overview and zero-masking affine-pad layout

### 1.1 Single binary index binding, $k$-copy ($k = 2^c \ge 1$) 3-simplex indexing, and degree-3 polynomials
Partition $[m] = [K \cdot a]$ into $K$ contiguous groups of size $a = 2^b$ ($b \ge 3$). Under `rules.md §3`, the database is a single bitstring $x \in \{0, 1\}^{n_0}$ ($n_0 = k \cdot C(K, 3) \cdot a^3$, $k = 2^c \ge 1$) addressed by a single binary index $i \in [0, n_0)$ of $\lceil \log_2 n_0 \rceil = c + 3b + \lceil \log_2 C(K, 3) \rceil$ bits (with $c = 0$ bits when $k = 1$). Because $k = 2^c$ and $a = 2^b$ are exact powers of two, $i$ splits **purely by wiring ($0$ gates)** into:
- copy selector $d := i \bmod k \in [k]$ (low $c$ bits of $i$; empty / $d = 0$ when $k = 1$),
- inner index $i_{\mathrm{inner}} := \lfloor i / k \rfloor \in [0, C(K, 3) \cdot a^3)$ (remaining bits of $i$), which further splits purely by wiring ($0$ gates) into $o_3 = i_{\mathrm{inner}} \bmod a$, $o_2 = \lfloor i_{\mathrm{inner}} / a \rfloor \bmod a$, $o_1 = \lfloor i_{\mathrm{inner}} / a^2 \rfloor \bmod a$, and block rank $r_{\mathrm{blk}} = \lfloor i_{\mathrm{inner}} / a^3 \rfloor \in [0, C(K, 3))$.

The block rank $r_{\mathrm{blk}}$ uniquely identifies the ordered group triple $0 \le u < v < w < K$ in **colex order** via $r_{\mathrm{blk}} = C(w, 3) + C(v, 2) + u$. Database bit $x_i$ is bound to
$$X_{d, u, v, w}[o_1, o_2, o_3] := x_i, \qquad i = \Big(\big(((C(w, 3) + C(v, 2) + u)\, a + o_1)\, a + o_2\big)\, a + o_3\Big) k + d,$$
used identically by `build_preprocess_s3frp`, `build_index_simplex`, and `build_reconstruct_s3frp`. This defines $k$ homogeneous degree-3 multilinear polynomials $f_d(y)$ on $\{0, 1\}^m$ whose 1st-order partial derivatives decompose as bilinear sums over all $N_{\mathrm{tiles}} = \sum_{u < v} T_u T_v$ tile tables $T_{u, v, i, j}[y_{u, i}, y_{v, j}] \in \{0, 1\}^{w_{\mathrm{eff}}}$, packing all $w_{\mathrm{eff}} = k (K - 2) a \in (w / 2, w]$ target coordinates $(d \in [k], w_{\mathrm{out}} \in [K] \setminus \{u, v\}, o_w \in [a])$ into one record.

### 1.2 Shifted-Group Diagonal-First Affine Pads ($k = 2^c \ge 1$) and Aligned-Gap Layout
1. **Unique Shifted-Group Diagonal-First Affine Pads:** Assign each pair $0 \le u < v < K$ ($M = T_u T_v \ge 4$ tiles) $M$ $w_{\mathrm{eff}}$-bit affine pads $P^{(u, v)}_{i, j}$ summing to $0^{w_{\mathrm{eff}}}$:
   - Order chunk pairs in **diagonal-first order** $\pi_0 = (0, 0)$, $\pi_1 = (1, 1)$, followed by the remaining $(i, j)$ in row-major order.
   - Let $\mathrm{others}(u, v) = (w_0 < \dots < w_{K - 3})$ list $[K] \setminus \{u, v\}$, and let $s_{u, i} = \sum_{i' < i} g_{u, i'}$ be the start offset of chunk $i$ in group $u$. Set $d' := d \oplus 1$ if $k \ge 2$ and $d' := 0$ if $k = 1$.
   - For the first $M - 1$ tiles $(i, j) = \pi_t$ ($0 \le t < M - 1$), define bit position $\mathrm{pos} = (d, w_{\mathrm{idx}}, o_w) \in [w_{\mathrm{eff}}]$ of $P^{(u, v)}_{i, j}$ to be the single raw database bit from the **shifted third group** $z = w_{(w_{\mathrm{idx}} + 1) \bmod (K - 2)} \ne w_{w_{\mathrm{idx}}}$ and shifted offset $(o_w + 1) \bmod a$:
     $$P^{(u, v)}_{i, j}[d, w_{\mathrm{idx}}, o_w] := X_{d',\; \{u, v, z\}}\big[s_{u, i},\; s_{v, j},\; (o_w + 1) \bmod a\big].$$
   - For the final tile $(i, j) = \pi_{M - 1}$, define $P^{(u, v)}_{\pi_{M - 1}} := \bigoplus_{t=0}^{M - 2} P^{(u, v)}_{\pi_t}$.
2. **Block-Aligned Record Layout with Necessary Alignment Gaps (`rules.md §5` Kind-1 compliant):** There are $N_{\mathrm{rec}} := N_{\mathrm{tiles}} + E_{\mathrm{pairs}}$ logical records of payload length $w_{\mathrm{eff}}$ bits, partitioned into $N_{\mathrm{tiles}}$ contiguous disjoint tile tables. Tile $(u, v, i, j)$ owns $1 + e_1 e_2$ consecutive records: local slot $0$ holds $P^{(u, v)}_{i, j}$, and local slots $1 + \mathrm{fx}(x) e_2 + \mathrm{gy}(y) \in [1, e_1 e_2]$ hold $T'_{u, v, i, j}[x, y] := T_{u, v, i, j}[x, y] \oplus P^{(u, v)}_{i, j}$.
   Because $w / 2 < w_{\mathrm{eff}} \le w$ ($2 w_{\mathrm{eff}} > w$), **at most one record can fit inside any single $w$-bit (4 KiB) block**. Placing record $r \in [0, N_{\mathrm{rec}})$ at bit positions $[r \cdot w,\; r \cdot w + w_{\mathrm{eff}})$ leaves a $(w - w_{\mathrm{eff}})$-bit zero-gate alignment gap after every record $r < N_{\mathrm{rec}} - 1$ (keeping every later record strictly within one 4 KiB block, explicitly allowed by `rules.md §5` Kind-1) and **zero trailing gap** after record $N_{\mathrm{rec}} - 1$, giving exact $S_j = (N_{\mathrm{rec}} - 1) w + w_{\mathrm{eff}}$, $R_j = B_j = N_{\mathrm{tiles}}$, and $U_j = w_{\mathrm{eff}} \cdot N_{\mathrm{tiles}}$.

XORing all $T_u T_v$ tiles for pair $(u, v)$ cancels $\bigoplus_{i, j} P^{(u, v)}_{i, j} = 0^{w_{\mathrm{eff}}}$ identically with zero server data-path `nz`-masking AND gates.

---

## 2. Correctness ($\varepsilon_c = 0$) and Privacy ($\varepsilon_p = 0$)

**Correctness.** Fix any database $X$, index $(d^*, S)$ ($S = \{(p, o_p), (q, o_q), (r, o_r)\}$, $v = 1_S$), and coins $z \in \{0, 1\}^m$. Server $j$ computes $a_{j, d, u} = \partial_u f_d(q_j)$ on $q_1 = z, q_2 = z \oplus v$. By degree-3 finite-difference cancellation on monomials $g_T(y) = y_a y_b y_c$ ($|T| = 3$), $\bigoplus_{u \in [m]} v_u (a_{1, d, u} \oplus a_{2, d, u}) = X_{d, S}$ identically for every $d \in [k]$ (for $T = S$, $2(z_a \oplus z_b \oplus z_c) \oplus 3 \equiv 1$; for $|T \cap S| = 2$, $z_e \oplus z_e = 0$; for $|T \cap S| \le 1$, $0$). When $k = 1$, $d^* = 0$ and the single copy sum is emitted directly ($0$ MUX gates); when $k \ge 2$, verbatim `M(k, 1)` selects copy $d^*$. Thus $\varepsilon_c = 0$.

**Privacy.** Each server holds deterministic $DS_j$ and receives $q_j$, which is identically uniform on $\{0, 1\}^m$ for both $q_1 = z$ and $q_2 = z \oplus v$. Thus $\varepsilon_p = 0$.

---

## 3. Explicit circuits, exact gate counts, and no-padding verification

### 3.1 Preprocessing: $G_{P, j} = k a^2 C(K - 1, 2) \sum_u (E_u - a) + w_{\mathrm{eff}} E_{\mathrm{pairs}} + w_{\mathrm{eff}} (N_{\mathrm{tiles}} - 2 C(K, 2))$
`build_preprocess_s3frp` constructs all $N_{\mathrm{rec}}$ payloads in three gate-disjoint classes (Classes A, B, C, identical to `21a1cb3c` §3.1 and now generalized to all $k = 2^c \ge 1$):
- **Class A (`get_1d`):** $k a^2 C(K - 1, 2) \sum_{u=0}^{K-1} (E_u - a)$ XOR gates.
- **Class B (diagonal-first pad accumulation):** $w_{\mathrm{eff}} (N_{\mathrm{tiles}} - 2 C(K, 2))$ XOR gates.
- **Class C (padded 2D tile tables):** $w_{\mathrm{eff}} E_{\mathrm{pairs}}$ XOR gates.

**Lemma 1 (Whole-range zero-merge & live-cone exactness of `build_preprocess_s3frp` for all $k = 2^c \ge 1$).** For all $K \ge 4$, $b \ge 3$ ($a = 2^b \ge 8$), $k = 2^c \ge 1$, and valid partitions $\{P_u\}$:
1. *Zero merges between Classes A, B, C (holding even at $k = 1$!):*
   - Every Class A gate depends on variables from a **single** unordered group triple $\{b_1, b_2, b_3\}$, varying within a single chunk of **one** group $b_1$ (the other two groups have fixed offsets $o_2, o_3$).
   - Every Class B gate depends on variables from a **single** unordered group triple $\{u, v, z\}$, varying across **two** groups $(u, v)$ (since $\pi_0 = (0, 0)$ and $\pi_1 = (1, 1)$ occupy distinct chunks of **both** $u$ and $v$, so every prefix XOR $P_{\pi_0} \oplus \dots \oplus P_{\pi_t}$ for $t \ge 1$ has non-constant offsets in both $u$ and $v$!). Hence Class B is strictly disjoint from Class A.
   - Every Class C gate has non-empty variable support in **two distinct unordered group triples**: $T_1 = \{u, v, w_{\mathrm{out}}\}$ (from the 2D sum) and $T_2 = \{u, v, z\}$ (from $P^{(u, v)}_{i, j}$, where $z = w_{(w_{\mathrm{idx}} + 1) \bmod (K - 2)} \ne w_{\mathrm{out}}$ since $K - 2 \ge 2$). Because every Class A and Class B gate lies inside a single unordered group triple, Class C is strictly disjoint from both Class A and Class B even when $k = 1$!
2. *Zero intra-class merges:* Within Class A, canonical keys map to distinct variable supports. Within Class B, the first XOR $P_{\pi_0} \oplus P_{\pi_1}$ uniquely determines $\{u, v\}$ as the two groups whose offsets change and $(z, (o_w + 1) \bmod a)$ as the fixed third coordinate, and subsequent prefix XORs have strictly increasing support sizes $3, \dots, M - 1$. Within Class C, the two distinct triples $\{T_1, T_2\}$ determine $\{u, v\} = T_1 \cap T_2$ uniquely; swapping the roles of $T_1$ and $T_2$ would require both $(o'_w + 1) \bmod a = o_w$ and $(o_w + 1) \bmod a = o'_w$, i.e., $2 \equiv 0 \pmod a$, impossible for $a = 2^b \ge 8$ (and for $K \ge 5$, cyclic shift $+1 \bmod (K - 2)$ is not even an involution!). Hence $T_1$ (giving $w_{\mathrm{out}}, o_w$), $T_2$, and the exact 2D support $(i, j, x_v, y_v)$ are uniquely determined.
3. *Live-cone & Kind-1 compliance:* Every Class A gate feeds Class C outputs, every Class B gate feeds local slot $0$ (and Class C outputs) of tile $\pi_{M - 1}$, every Class C gate is an explicit record output, and every record slot $0 \dots e_1 e_2$ is read and feeds $a_j$ on explicit queries. Thus $G_{P, j}$ is exact and Kind-1 compliant for all $k = 2^c \ge 1$. $\square$

### 3.2 Answer: $G_{A, j}$ and Zero-Masking Tile Addressing
Identical to `21a1cb3c` §3.2 using the directed tournament tie-break $g_{u, i} < g_{v, j} \vee (g_{u, i} = g_{v, j} \wedge (u, v) \ne (s_{\mathrm{first}}, s_{\mathrm{last}}))$ (guaranteeing 100% live preparation gates across all $|S_{\max}| \ge 3$ partitions):
1. Per-chunk preparation `build_x_prep`: $\sum_{u=0}^{K-1} (7a - 6 T_u)$ gates (zero NOTs, 100% live).
2. Per-tile address `build_tile_addr_p1` + `nz`-masking: $\sum_{u < v} \sum_{i, j} (3 \min(g_{u, i}, g_{v, j}) + 6 \max(g_{u, i}, g_{v, j}) - 3)$ gates (zero NOTs, zero merges across distinct chunk pairs).
3. Zero-masking XOR accumulation: $N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}} - k m$ XOR gates across $R_j = B_j = N_{\mathrm{tiles}}$ disjoint 4 KiB block reads ($U_j = w_{\mathrm{eff}} \cdot N_{\mathrm{tiles}}$).

### 3.3 Query: $G_Q = Q_{\mathrm{idx}}(K, b) + m$ (Run-Encoded Unranking & Recursive Gated One-Hot)
Given binary database index $i \in [0, n_0)$ and uniform coins $z \in \{0, 1\}^m$, $\mathsf{Query}$ splits $i$ by wiring (§1.1) into copy selector $d \in [k]$ (empty when $k = 1$) and inner index $i_{\mathrm{inner}} = (r_{\mathrm{blk}}, o_1, o_2, o_3)$, runs the deterministic circuit `build_index_simplex(K, b)` (built and counted directly at every listed point), and outputs $q_1 = z$ (wiring), $q_2 = z \oplus v$ ($m$ XOR gates), and client state $(v, d)$:

1. **Carry-only thermometer comparisons & maximal-run constant lookup (`run_encoded_lookup`) + single ripple-borrow subtraction (`sub_vec`):**
   - For $w = 3, \dots, K - 1$, take ONLY the carry-out $\mathrm{ge}_{3, w} = [r_{\mathrm{blk}} \ge C(w, 3)]$ of `add_constant(r_blk, 2^{w_blk} - C(w, 3), w_blk)` and form exact 1-hot $f_3[2] = \neg \mathrm{ge}_{3, 3}$, $f_3[w] = \mathrm{ge}_{3, w} \wedge \neg \mathrm{ge}_{3, w + 1}$ ($3 \le w \le K - 2$), $f_3[K - 1] = \mathrm{ge}_{3, K - 1}$.
   - Assemble each bit $j \in [w_{r_2}]$ of $c_3 = C(w^*, 3) \bmod 2^{w_{r_2}}$ by partitioning $\{w : (C(w, 3) \gg j) \mathbin{\&} 1 = 1\}$ into maximal contiguous runs $[s, e]$ (encoded directly via `f_3[s]`, `~ge_{3, e+1}`, `ge_{3, s}`, or `ge_{3, s} & ~ge_{3, e+1}`) combined by a balanced OR tree `or_lits`, then compute $r_2 = (r_{\mathrm{blk}} - c_3) \bmod 2^{w_{r_2}}$ via one $w_{r_2}$-bit ripple-borrow subtractor `sub_vec`.
   - Repeat identically for $v^* \in \{1, \dots, K - 2\}$ and $u^* = r_2 - C(v^*, 2) \in [0, K - 2)$, and decode $f_1[0..K - 3]$ via the range-pruned balanced 1-hot decoder `build_onehot_pruned(c, u_vec, K - 2)`.
2. **Shared global offset differences & recursive gated 1-hot expansion:**
   Precompute $d_{12} = o_1 \oplus o_2$, $d_{13} = o_1 \oplus o_3$, $d_{23} = o_2 \oplus o_3$ once globally ($3b$ XORs). Split $b = b_H + b_L$ ($b_H = \lfloor b / 2 \rfloor$, $b_L = b - b_H \ge b_H$). For each group $t \in [K]$, select $o_t$ using disjoint 1-hot XORs (`o_1 ^ (f_2 & d_{12}) ^ (f_3 & d_{13})` on middle groups, $4b$ gates vs. $6b$ for two MUXes!), compute $L_t = \texttt{build\_onehot\_pruned}(o_t[:b_L], 2^{b_L})$ and recursive $H_{g, t} = \texttt{gated\_onehot}(\mathrm{act}_t, o_t[b_L:])$, and emit $v_{t, h s_L + \ell} = H_{g, t}[h] \wedge L_t[\ell]$.

For all $K \ge 8, b \ge 3$, `build_index_simplex(K, b)` is strictly ODC-irredundant and all-wire unique **with zero exempted gates** (verified in `costs.small_case_test()` on `(8, 3)`, `(9, 3)`, and `(8, 4)`). At headline `(143, 7)`, `costs.py` directly builds `build_index_simplex(143, 7)` and measures exact live-cone count $Q_{\mathrm{idx}}(143, 7) = 32{,}487 \implies G_Q = 32{,}487 + 18{,}304 = 50{,}791$ (saving $12{,}644$ gates over the prior `O(K)`-MUX unranker!).

### 3.4 Reconstruct: $G_R = 3 k m - k + 3(k - 1)$
For each copy $d \in [k]$, compute $\bigoplus_{p=0}^{m - 1} v_p \wedge (a_{1, d, p} \oplus a_{2, d, p})$ ($3m - 1$ gates), then select copy $d^*$ via `M(k, 1)` ($3(k - 1)$ gates; $0$ gates when $k = 1$). At `s3frpgK143b7c1`: $G_R = 3 \cdot 18{,}304 - 1 = 54{,}911$.

---

## 4. Exact numerical evaluation at $n = 10^{12}$ (`s3frpgK143b7c1`)

For `s3frpgK143b7c1`: $K = 143$, $b = 7$ ($a = 128$), $k = 1$ ($w_{\mathrm{eff}} = 141 \cdot 128 = 18{,}048 \in (16{,}384, 32{,}768]$), $m = 143 \cdot 128 = 18{,}304$:
- $K_1 = 125$ groups with $T_1 = 20$ balanced partition $P_{20} = (7^8, 6^{12})$, $E_1 = 8 \cdot 127 + 12 \cdot 63 = 1{,}772$;
- $K_2 = 18$ groups with $T_2 = 21$ balanced partition $P_{21} = (7^2, 6^{19})$, $E_2 = 2 \cdot 127 + 19 \cdot 63 = 1{,}451$.
- $n_0 = C(143, 3) \cdot 128^3 = 477{,}191 \cdot 2{,}097{,}152 = 1{,}000{,}742{,}060{,}032 \ge 10^{12}$ (`pad` to $n = 10^{12}$).
- $N_{\mathrm{tiles}} = C(125, 2) \cdot 20^2 + 125 \cdot 18 \cdot 20 \cdot 21 + C(18, 2) \cdot 21^2 = 3{,}100{,}000 + 945{,}000 + 67{,}473 = 4{,}112{,}473$.
- $E_{\mathrm{pairs}} = C(125, 2) \cdot 1772^2 + 125 \cdot 18 \cdot 1772 \cdot 1451 + C(18, 2) \cdot 1451^2 = 30{,}442{,}139{,}353$.
- $S_1 = S_2 = (4{,}112{,}473 + 30{,}442{,}139{,}353 - 1) \cdot 32768 + 18{,}048 = 997{,}662{,}779{,}819{,}648$ bits ($997.66\, n \le 1000n$).
- $R_1 = R_2 = B_1 = B_2 = 4{,}112{,}473$; $U_1 = U_2 = 18{,}048 \cdot 4{,}112{,}473 = 74{,}221{,}912{,}704$.
- $G_{A, 1} = G_{A, 2} = 110{,}860 + 225{,}903{,}399 + 74{,}221{,}894{,}400 = 74{,}447{,}908{,}659 \implies W = 32768 \cdot 4{,}112{,}473 + 74{,}447{,}908{,}659 = 209{,}205{,}423{,}923$.
- $G_{P, 1} = G_{P, 2} = 587{,}105{,}720{,}119{,}296 \implies P = S_1 + G_{P, 1} = 1{,}584{,}768{,}499{,}938{,}944$.
- $C_q = C_a = 18{,}304 \implies C = 36{,}608$ (**NEW OFFICIAL $C$ RECORD**).
- $G_Q = 32{,}487 + 18{,}304 = 50{,}791$, $G_R = 54{,}911 \implies L = 105{,}702$.

---

## 5. Verification (`costs.py` `small_case_test` and zero-exemption ODC / all-wire audits)

Running `python3 costs.py` with `{"mode": "small_case_test", "k": 12}` verifies (in `< 10 s` and `< 150 MB` RSS):
1. **100% unrank branch coverage (`18/18` branches):** Every branch of `build_index_simplex` executed on `(143, 7)` is covered by exhaustive `EXHAUSTIVE_UNRANK_CASES = [(4, 4), (5, 4), (8, 3), (9, 3), (10, 3)]`.
2. **100% exhaustive `build_index_simplex` evaluation:** All $190{,}464$ valid indices across all 5 `EXHAUSTIVE_UNRANK_CASES` plus 128 spot checks on `(143, 7)` match direct 3-simplex unranking bit-for-bit.
3. **Full 64-DB end-to-end aligned-gap PIR retrieval + exact `GP == GP_s3frp_closed` and `GA == GA_s3frp_closed` (`DIFF == 0`):** Verified on $k = 1$ uniform `(4, 3)`, $k = 1$ same-parity mixed-partition `(5, 3)` (`((5,3),(4,4),(5,3),(4,4),(5,3))`), and $k = 2$ uniform `(4, 3)` packed into a flat aligned-gap $DS$ with block width $W_{\mathrm{sim}} = w_{\mathrm{eff}} + 8$, plus exact `GA == GA_s3frp_closed` on odd+even-$T$ mixed and same-parity `(5, 4)` cases at $k = 1$.
4. **Strict zero-exemption ODC AND all-wire equivalence audits (ALL `0` removable, ALL `0` all-wire duplicates with ZERO exempted gates):**
   - `build_x_prep` + `build_tile_addr_p1` + `nz`-masking across $(3, 3), (3, 4), (4, 4), (4, 5), (5, 5)$ (exhaustive) and truth tables through $(6, 6)$;
   - `build_index_simplex` on `(8, 3)`, `(9, 3)`, and `(8, 4)`;
   - `build_reconstruct_s3frp` on `(4, 3, 1)` and `(4, 3, 2)`.

---

## 6. Relation to prior work

Builds directly on our accepted Aligned-Gap Zero-Masking Affine-Pad Mixed-$T$ Bilinear Four-Russians 3-Simplex PIR (`21a1cb3c-37d5-474a-bcef-04eba788ca6c`, `s3frpgK114b7c2`) and Power-of-2 Block 3-Simplex PIR (`b54cc46c-a4f9-4d41-aa36-a7eb6c3eae03`, `s3K72b8`). The key new contributions are: (i) extending the shifted-group diagonal-first affine-pad zero-merge theorem (Lemma 1) to single-copy $k = 1$ ($k = 2^c \ge 1$) without copy swapping, unlocking $w_{\mathrm{eff}} = 18{,}048 \in (w / 2, w]$ at $K = 143, b = 7$ (`C = 36,608` new overall communication record, `-16.37%` vs `21a1cb3c`, and `W = 209.2B` `-95.82%` vs `b54cc46c`), and (ii) replacing the `O(K)`-MUX unranker with our zero-exemption 0-ODC run-encoded unranker + recursive gated 1-hot expansion (`Q_idx(143, 7) = 32,487`, saving $12{,}644$ gates and achieving $L = 105{,}702$, $-22.89\%$ vs `21a1cb3c`).
