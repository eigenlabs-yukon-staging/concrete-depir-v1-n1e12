# Aligned-Gap Zero-Masking Affine-Pad Mixed-$T$ Bilinear Four-Russians 3-Simplex PIR (4 KiB Blocks)

Exact concrete costs under `rules.md` (revision 6.4), block size $w = 32768$ (4 KiB), for database size $n = 10^{12}$ bits.

Notation: $w = 32768 = 2^{15}$. $C(a, b) = \binom{a}{b}$ ($0$ if $b < 0$ or $b > a$). $[K] = \{0, \dots, K - 1\}$. All arithmetic on database bits is over $\mathbb{F}_2$; $\oplus$ denotes XOR.

---

## 0. Main theorem

**Theorem.** Let $K \ge 4$, $b \ge 3$ ($a = 2^b \ge 8$), and $k = 2^c \ge 2$ be integers whose payload width $w_{\mathrm{eff}} := k \cdot (K - 2) \cdot a$ satisfies $w / 2 < w_{\mathrm{eff}} \le w$ (for general block size $W_{\mathrm{blk}} \in [w_{\mathrm{eff}}, 2 w_{\mathrm{eff}})$, with $W_{\mathrm{blk}} = w = 32768$ at $n = 10^{12}$), and for each group $u \in [K]$ let $P_u = (g_{u, 0}, \dots, g_{u, T_u - 1})$ be a chunk partition of $a$ with $T_u \ge 2$, $\sum_{i=0}^{T_u - 1} g_{u, i} = a$, $g_{u, i} \ge 3$, and at least $3$ groups containing $g_{\max} := \max_{u, i} g_{u, i}$. Put $m = K \cdot a$, $n_0 = k \cdot C(K, 3) \cdot a^3$, $E_u := \sum_{i=0}^{T_u - 1} (2^{g_{u, i}} - 1)$, $N_{\mathrm{tiles}} := \sum_{0 \le u < v < K} T_u T_v$, and $E_{\mathrm{pairs}} := \sum_{0 \le u < v < K} E_u E_v$.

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
| $G_Q$ | $Q_{\mathrm{idx}}(K, b) + m$ (deterministic E+M 3-simplex unranker `build_index_simplex` + $m$ coin XORs, §3.3) |
| $G_R$ | $3 k m - k + 3(k - 1)$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

At the nominated native point `s3frpgK114b7c2` ($K = 114, b = 7, a = 128, k = 2$, $w_{\mathrm{eff}} = 28{,}672$, $21$ groups with balanced $T_1 = 18$ partition $(8^2, 7^{16})$ and $93$ groups with balanced $T_2 = 19$ partition $(7^{14}, 6^5)$; $n_0 = 1{,}008{,}579{,}117{,}056 \ge 10^{12}$), under the `pad` conversion at $n = 10^{12}$ bits, the protocol achieves exact scores:
$$(W, S, C, L, P) = (140{,}237{,}232{,}954,\; 999{,}110{,}085{,}963{,}776,\; 43{,}776,\; 137{,}071,\; 1{,}921{,}735{,}996{,}706{,}816),$$
reducing $W$ by **$58.45\%$**, $C$ by **$13.64\%$**, $L$ by **$7.01\%$**, $W \cdot C$ by **$64.12\%$** ($6.1390 \times 10^{15}$ vs $1.7108 \times 10^{16}$), and $W \cdot L$ by **$61.36\%$** ($1.9222 \times 10^{16}$ vs $4.9751 \times 10^{16}$) compared to the prior record `s3frK66b8c2` (`211a3603`).

---

## 1. Protocol overview and zero-masking affine-pad layout

### 1.1 Single binary index binding, multi-copy 3-simplex indexing, and degree-3 polynomials
Partition $[m] = [K \cdot a]$ into $K$ contiguous groups of size $a = 2^b$ ($b \ge 3$). Under `rules.md §3`, the database is a single bitstring $x \in \{0, 1\}^{n_0}$ ($n_0 = k \cdot C(K, 3) \cdot a^3$, $k = 2^c \ge 2$) addressed by a single binary index $i \in [0, n_0)$ of $\lceil \log_2 n_0 \rceil = c + 3b + \lceil \log_2 C(K, 3) \rceil$ bits. Because $k = 2^c$ and $a = 2^b$ are exact powers of two, $i$ splits **purely by wiring ($0$ gates)** into:
- copy selector $d := i \bmod k \in [k]$ (bits $0 \dots c - 1$ of $i$),
- inner index $i_{\mathrm{inner}} := \lfloor i / k \rfloor \in [0, C(K, 3) \cdot a^3)$ (remaining bits of $i$), which further splits purely by wiring ($0$ gates) into:
  - $o_3 := i_{\mathrm{inner}} \bmod a \in [a]$ (bits $0 \dots b - 1$ of $i_{\mathrm{inner}}$),
  - $o_2 := \lfloor i_{\mathrm{inner}} / a \rfloor \bmod a \in [a]$ (bits $b \dots 2b - 1$ of $i_{\mathrm{inner}}$),
  - $o_1 := \lfloor i_{\mathrm{inner}} / a^2 \rfloor \bmod a \in [a]$ (bits $2b \dots 3b - 1$ of $i_{\mathrm{inner}}$),
  - block rank $r_{\mathrm{blk}} := \lfloor i_{\mathrm{inner}} / a^3 \rfloor \in [0, C(K, 3))$ (top $w_{\mathrm{blk}} = \lceil \log_2 C(K, 3) \rceil$ bits of $i_{\mathrm{inner}}$).

The block rank $r_{\mathrm{blk}}$ uniquely identifies the ordered group triple $0 \le u < v < w < K$ in **colex order** via the exact combinatorial number system bijection $r_{\mathrm{blk}} = C(w, 3) + C(v, 2) + u$. Database bit $x_i$ is bound to the tuple-labelled coefficient
$$X_{d, u, v, w}[o_1, o_2, o_3] := x_i, \qquad i = \Big(\big(((C(w, 3) + C(v, 2) + u)\, a + o_1)\, a + o_2\big)\, a + o_3\Big) k + d,$$
used identically by `build_preprocess_s3frp`, `build_index_simplex`, and `build_reconstruct_s3frp`. This defines $k$ homogeneous degree-3 multilinear polynomials on $\{0, 1\}^m$:
$$f_d(y) = \bigoplus_{0 \le p < q < r < K} \bigoplus_{o_p, o_q, o_r \in [a]} X_{d, p, q, r}[o_p, o_q, o_r] \, y_{p, o_p} y_{q, o_q} y_{r, o_r}.$$
The 1st-order partial derivative of $f_d$ with respect to coordinate $(w_{\mathrm{out}}, o_w)$ is the bilinear sum
$$\partial_{w_{\mathrm{out}}, o_w} f_d(y) = \bigoplus_{\substack{0 \le u < v < K \\ u, v \ne w_{\mathrm{out}}}} \bigoplus_{i=0}^{T_u - 1} \bigoplus_{j=0}^{T_v - 1} T_{u, v, i, j}\big[y_{u, i},\, y_{v, j}\big]_{d, w_{\mathrm{out}}, o_w},$$
where $y_{u, i} \in \{0, 1\}^{g_{u, i}}$ is chunk $i$ of group $u$ in $y$, and for every pair $0 \le u < v < K$ and chunk pair $(i, j) \in [T_u] \times [T_v]$, $T_{u, v, i, j}[x_i, y_j] \in \{0, 1\}^{w_{\mathrm{eff}}}$ packs all $k \cdot (K - 2) \cdot a = w_{\mathrm{eff}}$ target coordinates $(d \in [k], w_{\mathrm{out}} \in [K] \setminus \{u, v\}, o_w \in [a])$ into one record of width $w_{\mathrm{eff}} \in (w / 2, w]$! Notice $T_{u, v, i, j}[x_i, y_j] = 0^{w_{\mathrm{eff}}}$ whenever $x_i = 0$ or $y_j = 0$.

### 1.2 Eliminating $N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}}$ server masking gates via Unique Copy-Swapped Diagonal-First Affine Pads and Aligned-Gap Layout
In standard bilinear Four-Russians 3-simplex PIR (`211a3603`), omitting zero chunks from each tile table saves storage, but forces the server to AND every read block with a 1-bit non-zero flag $\mathrm{nz}_{u, v, i, j} = \mathrm{nz}(y_{u, i}) \wedge \mathrm{nz}(y_{v, j})$, costing $N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}}$ extra AND gates ($33\%$ of total server work $W$!), and forcing $w_{\mathrm{eff}} = w$ wastes $50\%$ of $n_0$ ($1.50 \times 10^{12}$ vs $10^{12}$).

We simultaneously eliminate **all** $N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}}$ data-path masking gates AND tighten $n_0$ to $1.0086 \times 10^{12}$ via two exact techniques:
1. **Unique Copy-Swapped Diagonal-First Affine Pads:** Assign each pair $0 \le u < v < K$ ($M = T_u T_v \ge 4$ tiles) a sequence of $M$ $w_{\mathrm{eff}}$-bit affine pads $P^{(u, v)}_{i, j} \in \{0, 1\}^{w_{\mathrm{eff}}}$ satisfying $\bigoplus_{i, j} P^{(u, v)}_{i, j} = 0^{w_{\mathrm{eff}}}$:
   - Order the $M = T_u T_v$ chunk pairs in **diagonal-first order** $\pi_0 = (0, 0)$, $\pi_1 = (1, 1)$, followed by the remaining $(i, j)$ in row-major order.
   - Let $\mathrm{others}(u, v) = (w_0 < \dots < w_{K - 3})$ list $[K] \setminus \{u, v\}$, and let $s_{u, i} = \sum_{i' < i} g_{u, i'}$ be the start offset of chunk $i$ in group $u$.
   - For the first $M - 1$ tiles $(i, j) = \pi_t$ ($0 \le t < M - 1$), define bit position $\mathrm{pos} = (d, w_{\mathrm{idx}}, o_w) \in [w_{\mathrm{eff}}]$ of $P^{(u, v)}_{i, j}$ to be the single raw database bit from the **opposite copy** $d \oplus 1$ and the **shifted third group** $z = w_{(w_{\mathrm{idx}} + 1) \bmod (K - 2)} \ne w_{w_{\mathrm{idx}}}$:
     $$P^{(u, v)}_{i, j}[d, w_{\mathrm{idx}}, o_w] := X_{d \oplus 1,\; \{u, v, z\}}\big[s_{u, i},\; s_{v, j},\; (o_w + 1) \bmod a\big].$$
   - For the final tile $(i, j) = \pi_{M - 1}$, define
     $$P^{(u, v)}_{\pi_{M - 1}} := \bigoplus_{t=0}^{M - 2} P^{(u, v)}_{\pi_t}.$$
2. **Block-Aligned Record Layout with Necessary Alignment Gaps (`rules.md §5` Kind-1 compliant):** There are $N_{\mathrm{rec}} := N_{\mathrm{tiles}} + E_{\mathrm{pairs}}$ logical records of payload length $w_{\mathrm{eff}}$ bits, partitioned into $N_{\mathrm{tiles}}$ contiguous disjoint tile tables. Tile $(u, v, i, j)$ (with $g_1 = \min(g_{u, i}, g_{v, j})$, $g_2 = \max(g_{u, i}, g_{v, j})$, $e_1 = 2^{g_1} - 1$, $e_2 = 2^{g_2} - 1$) owns $1 + e_1 e_2$ consecutive logical records:
   - **Local slot $0$:** stores $P^{(u, v)}_{i, j} \in \{0, 1\}^{w_{\mathrm{eff}}}$;
   - **Local slots $1 + \mathrm{fx}(x) \cdot e_2 + \mathrm{gy}(y) \in [1, e_1 e_2]$** (for all $(x, y) \in (\{0, 1\}^{g_1} \setminus \{0\}) \times (\{0, 1\}^{g_2} \setminus \{0\})$, where $\mathrm{fx}(x) = 0$ if $x = e_1$ else $x$, and $\mathrm{gy}(y) = 0$ if $y = e_2$ else $y$): stores
     $$T'_{u, v, i, j}[x, y] := T_{u, v, i, j}[x, y] \oplus P^{(u, v)}_{i, j} \in \{0, 1\}^{w_{\mathrm{eff}}}.$$
   Because $w / 2 < w_{\mathrm{eff}} \le w$ ($2 w_{\mathrm{eff}} > w$), **at most one record can fit inside any single $w$-bit (4 KiB) block**. Packing records contiguously without gaps when $w_{\mathrm{eff}} < w$ would cause subsequent records to straddle two adjacent $w$-bit blocks (e.g., at $w_{\mathrm{eff}} = 28{,}672 = \frac{7}{8} w$, 7 of every 8 records would straddle two blocks, doubling server block reads from $R_j = N_{\mathrm{tiles}}$ to $2 N_{\mathrm{tiles}}$!). Therefore, we place record $r \in \{0, \dots, N_{\mathrm{rec}} - 1\}$ at bit positions $[r \cdot w,\; r \cdot w + w_{\mathrm{eff}})$ of $DS_j$:
   - For every $0 \le r < N_{\mathrm{rec}} - 1$, bit positions $[r \cdot w + w_{\mathrm{eff}},\; (r + 1) \cdot w)$ are written as constant zeros ($0$ preprocessing gates) forming a $(w - w_{\mathrm{eff}})$-bit **alignment gap** that keeps record $r + 1$ (and every subsequent record) strictly inside a single $w$-bit block. Under `rules.md §5` Kind-1 (*"Alignment gaps of copies (below) are not padding, nor are unused positions that the proof shows keep later records within their blocks"*), these gaps are explicitly **not padding**.
   - The final record $r = N_{\mathrm{rec}} - 1$ terminates at bit $S_j = (N_{\mathrm{rec}} - 1) \cdot w + w_{\mathrm{eff}}$ with **zero trailing gap**.
   - On every read of block $r$, the server read node outputs $w$ wires, of which the server uses **exactly** the $w_{\mathrm{eff}}$ payload wires $[0 \dots w_{\mathrm{eff}} - 1]$ (giving exact $U_j = w_{\mathrm{eff}} \cdot N_{\mathrm{tiles}}$ excluding alignment gaps per `rules.md §4.1`, and exact $R_j = B_j = N_{\mathrm{tiles}}$).

Consequently, on **every** query $y$, reading local block $0$ whenever $x = 0$ or $y = 0$ and local block $1 + \mathrm{fx}(x) e_2 + \mathrm{gy}(y)$ otherwise returns $T_{u, v, i, j}[x, y] \oplus P^{(u, v)}_{i, j}$ unconditionally in **one** 4 KiB block read! XORing all $T_u T_v$ tiles for pair $(u, v)$ yields
$$\bigoplus_{i=0}^{T_u - 1} \bigoplus_{j=0}^{T_v - 1} \big(T_{u, v, i, j}[y_{u, i}, y_{v, j}] \oplus P^{(u, v)}_{i, j}\big) = \left(\bigoplus_{i, j} T_{u, v, i, j}[y_{u, i}, y_{v, j}]\right) \oplus \underbrace{\bigoplus_{i, j} P^{(u, v)}_{i, j}}_{=\,0^{w_{\mathrm{eff}}}},$$
eliminating all $N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}}$ data-path masking AND gates for **every** $T_u, T_v \ge 2$ while costing only $g_1 + g_2 \approx 14$ address-masking AND gates per tile!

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

### 3.1 Preprocessing: $G_{P, j} = k a^2 C(K - 1, 2) \sum_u (E_u - a) + w_{\mathrm{eff}} E_{\mathrm{pairs}} + w_{\mathrm{eff}} (N_{\mathrm{tiles}} - 2 C(K, 2))$
`build_preprocess_s3frp` constructs the $w_{\mathrm{eff}}$-bit payloads of all $N_{\mathrm{rec}} = N_{\mathrm{tiles}} + E_{\mathrm{pairs}}$ records of $DS_j$ in three gate-disjoint classes (with $(w - w_{\mathrm{eff}})$-bit zero alignment gaps written at $0$ gate cost after every record except the last, §1.2):
- **Class A (Stage 1 deduplicated 1D intra-chunk XORs, `get_1d`):** For every copy $d \in [k]$, every unordered triple $\{b_1, b_2, b_3\}$, every choice of active group $b_1$ ($3$ choices), every chunk $c_i$ of $b_1$, every non-singleton mask $x \subseteq [g_{b_1, c_i}]$ ($|x| \ge 2$, $E_{b_1} - a$ masks per group), and every $(o_2, o_3) \in [a]^2$, compute the 1D XOR sum via 1 XOR gate (canonicalizing $(b_2, o_2) < (b_3, o_3)$). Count: $k a^2 C(K - 1, 2) \sum_{u=0}^{K-1} (E_u - a)$ XOR gates.
- **Class B (Diagonal-first pad accumulation):** For each pair $0 \le u < v < K$ ($M = T_u T_v$ tiles), tiles $\pi_0, \dots, \pi_{M - 2}$ use raw database bits ($0$ gates), and tile $\pi_{M - 1}$ XORs them sequentially using $M - 2$ XOR gates per payload bit position $\mathrm{pos} \in [w_{\mathrm{eff}}]$, totaling $w_{\mathrm{eff}} \sum_{u < v} (T_u T_v - 2) = w_{\mathrm{eff}} (N_{\mathrm{tiles}} - 2 C(K, 2))$ XOR gates.
- **Class C (Stage 2 padded 2D tile tables):** For each tile $(u, v, i, j)$ ($g_1 \le g_2$, $e_1 = 2^{g_1} - 1, e_2 = 2^{g_2} - 1$) and each payload bit position $\mathrm{pos} = (d, w_{\mathrm{idx}}, o_w) \in [w_{\mathrm{eff}}]$:
  - When $|y_v| = 1$ ($g_2$ values) and any $x_v \in [1, e_1]$: $T'[x_v, y_v] = S_{1\mathrm{D}}(x_v, o_y) \oplus P[\mathrm{pos}]$ ($g_2 e_1$ XORs).
  - When $|y_v| \ge 2$ ($e_2 - g_2$ values): for $|x_v| = 1$, $T'[e_\alpha, y_v] = S_{1\mathrm{D}}(y_v, o_x) \oplus P[\mathrm{pos}]$ ($g_1 (e_2 - g_2)$ XORs); for $|x_v| \ge 2$ ($x_v = x'_v \oplus e_\alpha$, $x'_v \ne 0$), $T'[x_v, y_v] = T'[x'_v, y_v] \oplus S_{1\mathrm{D}}(y_v, o_x)$ ($(e_1 - g_1)(e_2 - g_2)$ XORs — zero extra pad XORs!).
  Summing gives $g_2 e_1 + g_1(e_2 - g_2) + (e_1 - g_1)(e_2 - g_2) = e_1 e_2$ XORs per payload bit position, totaling $w_{\mathrm{eff}} \sum_{u < v} E_u E_v = w_{\mathrm{eff}} E_{\mathrm{pairs}}$ XOR gates.

**Lemma 1 (Whole-range zero-merge & live-cone exactness of `build_preprocess_s3frp`).** For all $K \ge 4$, $b \ge 3$ ($a \ge 8$), $k = 2^c \ge 2$, and valid partitions $\{P_u\}$:
1. *Zero merges between Classes A, B, C:* Every Class A gate depends solely on copy $d$ varying within a single chunk of one group; every Class B gate depends solely on copy $d \oplus 1$ varying across **two** groups $(u, v)$ (since $\pi_0 = (0, 0)$ and $\pi_1 = (1, 1)$ lie in distinct chunks of **both** $u$ and $v$!); every Class C gate has non-empty variable support in **both** copy $d$ (triple $T_1 = \{u, v, w_{\mathrm{out}}\}$) and copy $d \oplus 1$ (triple $T_2 = \{u, v, z\}$, $z \ne w_{\mathrm{out}}$). Thus Classes A, B, and C are pairwise disjoint.
2. *Zero intra-class merges:* Within Class A, canonical keys $(d, b_1, c_i, \mathrm{mask}, (b_2, o_2) < (b_3, o_3))$ map to distinct variable supports. Within Class B, the first gate $P_{\pi_0} \oplus P_{\pi_1}$ uniquely identifies $\{u, v\}$ as the two groups whose chunk-start offsets change (and $(z, (o_w + 1) \bmod a)$ as the fixed third coordinate), and subsequent prefix XORs have strictly increasing support sizes $3, \dots, M - 1$. Within Class C, since $w_{\mathrm{out}} \ne z$, the intersection $T_1 \cap T_2 = \{u, v\}$ uniquely recovers the pair $\{u, v\}$, $w_{\mathrm{out}} \in T_1 \setminus \{u, v\}$, and $z \in T_2 \setminus \{u, v\}$; swapping copy $d$ with copy $d \oplus 1$ would require both $o'_w \equiv o_w + 1 \pmod a$ and $o_w \equiv o'_w + 1 \pmod a$, i.e. $2 \equiv 0 \pmod a$, impossible for $a = 2^b \ge 8$.
3. *Live-cone & Kind-1 compliance:* Every Class A gate feeds at least one Class C table output; every Class B gate feeds local slot $0$ (and Class C outputs) of tile $\pi_{M - 1}$; every Class C gate is an explicit output block of $DS_j$. Every local slot $0$ ($P^{(u, v)}_{i, j}$) is read whenever $y_{u, i} = 0$ or $y_{v, j} = 0$ and feeds the XOR accumulator directly to $a_j$ (flipping any bit of slot $0$ flips the corresponding output bit of $a_j$); every non-zero slot $1 + \mathrm{fx}(x) e_2 + \mathrm{gy}(y)$ is read whenever $(y_{u, i}, y_{v, j}) = (x, y)$. Thus $DS_j$ has zero padding (Kind-1 compliant) and exact size $G_{P, j}$. $\square$

### 3.2 Answer: $G_{A, j}$ and Zero-Masking Tile Addressing
Let $g_{\max} := \max_{u, i} g_{u, i}$, and let $S_{\max} := \{u \in [K] : g_{\max} \in P_u\}$ ($|S_{\max}| \ge 3$) with $s_{\mathrm{first}} := \min S_{\max}$ and $s_{\mathrm{last}} := \max S_{\max}$. For each tile $(u, v, i, j)$ ($0 \le u < v < K$), assign chunk $(u, i)$ as the smaller-or-first operand $x$ (and $(v, j)$ as $y$) iff
$$g_{u, i} < g_{v, j} \quad\text{or}\quad \big(g_{u, i} = g_{v, j} \;\wedge\; (u, v) \ne (s_{\mathrm{first}}, s_{\mathrm{last}})\big),$$
and assign $(v, j)$ as $x$ (and $(u, i)$ as $y$) otherwise. Notice that $g_1 = \min(g_{u, i}, g_{v, j}) \le \max(g_{u, i}, g_{v, j}) = g_2$ always holds.

1. **Per-chunk preparation (`build_x_prep`):** For every group $u \in [K]$ and chunk $i \in [T_u]$ of size $g = g_{u, i} \ge 3$, compute `x_nz` ($g - 1$ ORs), `all1` ($g - 1$ ANDs), `fx` ($g$ gates `0b0100`), `neg_fx` and `bor` ($2g - 2$ gates), and `high_sub` ($2g - 2$ gates): exactly $7g - 6$ gates per chunk (all distinct, zero NOTs), totaling $\sum_{u=0}^{K-1} (7a - 6 T_u)$ gates.
   - *Whole-range liveness proof:* All $7g - 6$ gates of `build_x_prep` lie in the live cone of the $x$-role outputs `(x_nz, neg_fx, bor, high_sub)` (`all1` feeds `fx`, `fx` feeds `neg_fx`, `bor`, and `high_sub`, and `bor` feeds `high_sub[0] = fx[0] ^ bor` even when $g_1 = g_2$; the $y$-role outputs `(x_nz, fx)` are a strict subset of the $x$-role live cone). Every chunk $(u, i)$ plays the $x$-role in at least one tile:
     - if $g_{u, i} < g_{\max}$, choose any $v \in S_{\max} \setminus \{u\}$ and a chunk $j$ with $g_{v, j} = g_{\max} > g_{u, i}$; then $(u, i)$ plays $x$;
     - if $g_{u, i} = g_{\max}$ (so $u \in S_{\max}$ and $|S_{\max}| \ge 3$ guarantees some $s_{\mathrm{mid}} \in S_{\max}$ with $s_{\mathrm{first}} < s_{\mathrm{mid}} < s_{\mathrm{last}}$):
       - $u = s_{\mathrm{first}}$ plays $x$ against $v = s_{\mathrm{mid}}$ since $(s_{\mathrm{first}}, s_{\mathrm{mid}}) \ne (s_{\mathrm{first}}, s_{\mathrm{last}})$;
       - every $s_{\mathrm{first}} < u < s_{\mathrm{last}}$ plays $x$ against $v = s_{\mathrm{last}}$ since $(u, s_{\mathrm{last}}) \ne (s_{\mathrm{first}}, s_{\mathrm{last}})$;
       - $u = s_{\mathrm{last}}$ plays $x$ against $s_{\mathrm{first}}$ because the single edge $(s_{\mathrm{first}}, s_{\mathrm{last}})$ is reversed!
     Hence **100%** of all $\sum_{u=0}^{K-1} (7a - 6 T_u)$ preparation gates lie strictly inside the live cone of `read_addrs` for **every** admissible partition in the theorem range!
2. **Per-tile address (`build_tile_addr_p1` + `nz`-masking):** For each tile $(u, v, i, j)$ ($3 \le g_1 \le g_2$), compute $\mathrm{nz} = x_{\mathrm{nz}} \wedge y_{\mathrm{nz}}$ ($1$ AND), form `bx = neg_fx + [bor]*(g2 - g1) + high_sub` ($g_1 + g_2$ wires representing $\mathrm{fx}(x) \cdot (2^{g_2} - 1)$), add `bx + gy + 1` via `build_tile_addr_p1` (feeding carry-in `ONE` into bit $0$: $2$ gates at $p = 0$, $5(g_2 - 1)$ gates at $1 \le p < g_2$, $2(g_1 - 1)$ gates at $g_2 \le p < g_1 + g_2 - 1$, $1$ XOR at $p = g_1 + g_2 - 1$, totaling $2g_1 + 5g_2 - 4$ gates), and mask the $g_1 + g_2$ address bits with $\mathrm{nz}$ ($g_1 + g_2$ ANDs). Total per tile: $1 + (2g_1 + 5g_2 - 4) + (g_1 + g_2) = 3g_1 + 6g_2 - 3$ gates!
   When $x = 0$ or $y = 0$, $\mathrm{nz} = 0$ forces local address $0$ (reading $P^{(u, v)}_{i, j}$); when $x \ne 0$ and $y \ne 0$, $\mathrm{nz} = 1$ outputs $\mathrm{fx}(x) e_2 + \mathrm{gy}(y) + 1 \in [1, e_1 e_2]$ (reading $T'_{u, v, i, j}[x, y]$). Because each tile combines a distinct unordered pair of disjoint input chunks $\{(u, i), (v, j)\}$, zero structural merges occur between distinct tiles or between tiles and single-chunk preparation gates.
3. **Zero-masking XOR accumulation:** Read $N_{\mathrm{tiles}}$ disjoint 4 KiB blocks (`R = B = N_tiles`, Kind-4 compliant since all tile tables occupy disjoint block ranges), using the $w_{\mathrm{eff}}$ payload wires of each read block (`U = w_eff * N_tiles`, excluding alignment gaps per `rules.md §4.1`). For each of the $k m$ answer bits $(d, w_{\mathrm{out}}, o_w)$, XOR all contributing tile payload bits directly with **zero** `nz` masking gates (combining fresh block-read inputs disjoint from `q_w`, zero merges). Since each tile contributes $w_{\mathrm{eff}}$ bits and there are $k m$ output bits, the exact XOR count is $N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}} - k m$.

Summing (1)–(3) yields exact live-cone size $G_{A, j}$ across the entire theorem range. `costs.small_case_test()` exhaustively verifies `0` ODC-removable gates on `build_x_prep` + `build_tile_addr_p1` + `nz`-masking across all $(g_1, g_2) \in \{(3, 3), (3, 4), (4, 4), (4, 5), (5, 5)\}$ and exact truth tables through $(6, 6)$, plus exact `GA == GA_s3frp_closed` on uniform, mixed, odd+even-$T$, and same-parity $S_{\max} = \{0, 2, 4\}$ partitions.

### 3.3 Query: $G_Q = Q_{\mathrm{idx}}(K, b) + m$ (Self-Contained Procedure & Whole-Range Proof)
Given binary database index $i \in [0, n_0)$ and uniform coins $z \in \{0, 1\}^m$, $\mathsf{Query}$ splits $i$ by wiring ($0$ gates, §1.1) into copy selector $d \in [k]$ (saved in client state) and inner index $i_{\mathrm{inner}} = (r_{\mathrm{blk}}, o_1, o_2, o_3)$ ($w_{\mathrm{blk}} + 3b$ bits), runs the deterministic circuit `build_index_simplex(K, b)` to compute the weight-3 indicator $v = 1_{\{(u, o_1), (v, o_2), (w, o_3)\}} \in \{0, 1\}^m$ using solely verbatim exempt reference circuits $E$ (`add_constant`) and $M(2, \cdot)$ (`build_mux_tree`) plus elementary 1-hot decoders, and outputs $q_1 = z$ ($0$ gates, wiring), $q_2 = z \oplus v$ ($m$ XOR gates), and client state $(v, d)$:

1. **Helper `build_onehot(c, x_bits, L)` ($L \ge 2$, $2^{b' - 1} < L \le 2^{b'}$):** Recursively computes exact 1-hot literals $\ell_j = \mathbf{1}[\mathrm{int}(x) = j]$ for $0 \le j < L$: base case $L = 2$ returns $[(\neg x_0), (x_0)]$ ($0$ gates); for $L > 2$, split $b' = b_{\mathrm{lo}} + b_{\mathrm{hi}}$ with $b_{\mathrm{lo}} = \lfloor b' / 2 \rfloor$, decode the low $b_{\mathrm{lo}}$ bits into $2^{b_{\mathrm{lo}}}$ literals and the high $b_{\mathrm{hi}}$ bits into $\lceil L / 2^{b_{\mathrm{lo}}} \rceil$ literals, and output $\mathrm{hi}[h] \wedge \mathrm{lo}[\ell]$ for every $h \cdot 2^{b_{\mathrm{lo}}} + \ell < L$. Correctness for all $L \ge 2$ follows immediately by strong induction on $b'$.
2. **Decode $w \in \{2, \dots, K - 1\}$ and residual $r_2 = r_{\mathrm{blk}} - C(w, 3) \in [0, C(w, 2))$:** For every $w \in \{3, \dots, K - 1\}$, call verbatim $E(2^{w_{\mathrm{blk}}}, C(w, 3))$ (`add_constant` with $2^{w_{\mathrm{blk}}} - C(w, 3)$) on $r_{\mathrm{blk}}$ to produce $(\mathrm{diff}_3[w], \mathrm{ge}_3[w])$, where carry-out $\mathrm{ge}_3[w] = \mathbf{1}[r_{\mathrm{blk}} \ge C(w, 3)]$ and $\mathrm{diff}_3[w] = (r_{\mathrm{blk}} - C(w, 3)) \bmod 2^{w_{\mathrm{blk}}}$. Set exact 1-hot flags $f_3[2] = \neg \mathrm{ge}_3[3]$, $f_3[w] = \mathrm{ge}_3[w] \wedge \neg \mathrm{ge}_3[w + 1]$ ($3 \le w \le K - 2$), and $f_3[K - 1] = \mathrm{ge}_3[K - 1]$. Initialize $r_2 \leftarrow r_{\mathrm{blk}}[:w_{r2}]$ where $w_{r2} = \mathrm{bw}(C(K - 1, 2))$, and for $w = 3, \dots, K - 1$ sequentially update $r_2 \leftarrow M(2, w_{r2})(\mathrm{ge}_3[w];\, r_2, \mathrm{diff}_3[w][:w_{r2}])$. Because $r_{\mathrm{blk}} < C(K, 3)$ has unique colex decomposition $r_{\mathrm{blk}} = C(w^*, 3) + r_2^*$ with $2 \le w^* \le K - 1$ and $0 \le r_2^* < C(w^*, 2) \le C(K - 1, 2) \le 2^{w_{r2}}$, we have $\mathrm{ge}_3[w] = 1 \iff w \le w^*$; thus $f_3[w] = \mathbf{1}[w = w^*]$ and the final overwrite at $w = w^*$ (or no overwrite if $w^* = 2$) leaves $r_2 = r_2^*$ identically.
3. **Decode $v \in \{1, \dots, K - 2\}$ and $u = r_2 - C(v, 2) \in [0, v)$:** For every $v \in \{2, \dots, K - 2\}$, call verbatim $E(2^{w_{r2}}, C(v, 2))$ on $r_2$ to produce $(\mathrm{diff}_2[v], \mathrm{ge}_2[v])$, form exact 1-hot flags $f_2[1] = \neg \mathrm{ge}_2[2]$, $f_2[v] = \mathrm{ge}_2[v] \wedge \neg \mathrm{ge}_2[v + 1]$ ($2 \le v \le K - 3$), $f_2[K - 2] = \mathrm{ge}_2[K - 2]$, and cascade $M(2, w_u)$ ($w_u = \mathrm{bw}(K - 2)$) over $v = 2, \dots, K - 2$ to obtain $u^* = r_2^* - C(v^*, 2) \in [0, K - 2)$. Decode $u^*$ into exact 1-hot flags $f_1[0 \dots K - 3]$ via `build_onehot(c, u_vec, K - 2)` (valid for all $K \ge 4$ since $K - 2 \ge 2$).
4. **Per-group offset selection and $a$-way 1-hot expansion:** For each group $t \in [K]$:
   - $t = 0$: $o_t = o_1$, $\mathrm{act}_0 = f_1[0]$;
   - $t = 1$: $o_t = M(2, b)(f_2[1];\, o_1, o_2)$, $\mathrm{act}_1 = f_1[1] \vee f_2[1]$;
   - $2 \le t \le K - 3$: $o_{12} = M(2, b)(f_2[t];\, o_1, o_2)$, $o_t = M(2, b)(f_3[t];\, o_{12}, o_3)$, $\mathrm{act}_t = (f_1[t] \vee f_2[t]) \vee f_3[t]$;
   - $t = K - 2$: $o_t = M(2, b)(f_3[K - 2];\, o_2, o_3)$, $\mathrm{act}_{K - 2} = f_2[K - 2] \vee f_3[K - 2]$;
   - $t = K - 1$: $o_t = o_3$, $\mathrm{act}_{K - 1} = f_3[K - 1]$.
   Since $0 \le u^* < v^* < w^* < K$ are pairwise distinct, at most one of $f_1[t], f_2[t], f_3[t]$ equals $1$, so $\mathrm{act}_t = \mathbf{1}[t \in \{u^*, v^*, w^*\}]$ and whenever $\mathrm{act}_t = 1$, $o_t$ equals $o_1, o_2,$ or $o_3$ according as $t = u^*, v^*,$ or $w^*$. Splitting $b = b_L + b_H$ ($b_L = \lfloor b / 2 \rfloor \ge 1$, $b_H = b - b_L \ge 2$ since $b \ge 3$), computing $L_t = \mathrm{build\_onehot}(o_t[:b_L], 2^{b_L})$ and $H_t = \mathrm{build\_onehot}(o_t[b_L:], 2^{b_H})$, gating $H_g[h] = \mathrm{act}_t \wedge H_t[h]$, and outputting $v_{t, h \cdot 2^{b_L} + \ell} = H_g[h] \wedge L_t[\ell]$ produces the exact weight-3 indicator $v = 1_{\{(u^*, o_1), (v^*, o_2), (w^*, o_3)\}} \in \{0, 1\}^m$ for **all** $K \ge 4, b \ge 3$.

Thus `build_index_simplex(K, b)` is a completely specified deterministic circuit for all $K \ge 4, b \ge 3$ with exact live-cone gate count $Q_{\mathrm{idx}}(K, b) := \mathrm{size}(\mathrm{build\_index\_simplex}(K, b))$, giving $G_Q = Q_{\mathrm{idx}}(K, b) + m$ (since the $m$ coin-masking XORs combine fresh uniform coin inputs $z_p$ with $v_p$, zero merges). At $K = 114, b = 7$: `costs.py` directly constructs `build_index_simplex(114, 7)` and measures exact live-cone count $Q_{\mathrm{idx}}(114, 7) = 34{,}926 \implies G_Q = 34{,}926 + 14{,}592 = 49{,}518$.

### 3.4 Reconstruct: $G_R = 3 k m - k + 3(k - 1)$
For each copy $d \in [k]$, compute $a_1^{(d)} \oplus a_2^{(d)}$ ($m$ XORs), mask with $v$ ($m$ ANDs), and XOR-reduce ($m - 1$ XORs), totaling $k(3m - 1)$ gates; then select copy $d^*$ via verbatim $M(k, 1)$ ($3(k - 1)$ gates). At $K = 114, b = 7, k = 2$: $G_R = 6 \cdot 14{,}592 - 2 + 3 = 87{,}553$.

---

## 4. Exact numerical evaluation at $n = 10^{12}$ (`s3frpgK114b7c2`)

For `s3frpgK114b7c2`: $K = 114$, $b = 7$ ($a = 128$), $k = 2$ ($w_{\mathrm{eff}} = 2 \cdot 112 \cdot 128 = 28{,}672 \in (16{,}384, 32{,}768]$), $m = 114 \cdot 128 = 14{,}592$:
- $K_1 = 21$ groups with $T_1 = 18$ balanced partition $P_{18} = (8^2, 7^{16})$, $E_1 = 2 \cdot 255 + 16 \cdot 127 = 2{,}542$;
- $K_2 = 93$ groups with $T_2 = 19$ balanced partition $P_{19} = (7^{14}, 6^5)$, $E_2 = 14 \cdot 127 + 5 \cdot 63 = 2{,}093$.
- $n_0 = 2 \cdot C(114, 3) \cdot 128^3 = 2 \cdot 240{,}464 \cdot 2{,}097{,}152 = 1{,}008{,}579{,}117{,}056 \ge 10^{12}$.
- $N_{\mathrm{tiles}} = C(21, 2) \cdot 18^2 + 21 \cdot 93 \cdot 18 \cdot 19 + C(93, 2) \cdot 19^2 = 68{,}040 + 667{,}926 + 1{,}544{,}358 = 2{,}280{,}324$.
- $E_{\mathrm{pairs}} = C(21, 2) \cdot 2542^2 + 21 \cdot 93 \cdot 2542 \cdot 2093 + C(93, 2) \cdot 2093^2 = 30{,}488{,}139{,}780$.
- $S_1 = S_2 = (2{,}280{,}324 + 30{,}488{,}139{,}780 - 1) \cdot 32768 + 28{,}672 = 999{,}110{,}085{,}963{,}776$ bits ($999.11\,n \le 1000n$).
- $R_1 = R_2 = B_1 = B_2 = 2{,}280{,}324$; $U_1 = U_2 = 28{,}672 \cdot 2{,}280{,}324 = 65{,}381{,}449{,}728$.
- $G_{A, 1} = G_{A, 2} = 65{,}515{,}576{,}122 \implies W = 32768 \cdot R_1 + G_{A, 1} = 74{,}721{,}656{,}832 + 65{,}515{,}576{,}122 = 140{,}237{,}232{,}954$.
- $G_{P, 1} = G_{P, 2} = 922{,}625{,}910{,}743{,}040 \implies P = S_1 + G_{P, 1} = 1{,}921{,}735{,}996{,}706{,}816$.
- $C_q = 14{,}592$, $C_a = 29{,}184 \implies C = 43{,}776$.
- $G_Q = 49{,}518$, $G_R = 87{,}553 \implies L = 137{,}071$.
- Regime products: $W \cdot C = 6.1390 \times 10^{15}$ (**$-64.12\%$** vs `s3frK66b8c2`), $W \cdot L = 1.9222 \times 10^{16}$ (**$-61.36\%$** vs `s3frK66b8c2`).

---

## 5. Verification (`costs.py` `small_case_test` and ODC audits)

Running `python3 costs.py` with `{"mode": "small_case_test", "k": 12}` verifies (in $< 6\text{s}$ and $< 275\text{ MB}$ RSS):
1. **100% unrank branch coverage:** Every branch of `build_index_simplex` executed on `(114, 7)` is covered by exhaustive `EXHAUSTIVE_UNRANK_CASES` `[(4, 3), (5, 3), (6, 3)]`.
2. **Exhaustive `build_index_simplex` verification:** All inputs of `(4, 3)`, `(5, 3)`, `(6, 3)` plus 128 spot checks on `(114, 7)` match direct 3-simplex unranking bit-for-bit.
3. **Full 64-DB end-to-end aligned-gap PIR retrieval + exact `GP == GP_s3frp_closed` and `GA == GA_s3frp_closed` (`DIFF == 0`):** Verified on uniform `(4, 3)` and same-parity mixed-partition `(5, 3)` (`((5,3),(4,4),(5,3),(4,4),(5,3))`) packed into a flat aligned-gap $DS$ with block width $W_{\mathrm{sim}} = w_{\mathrm{eff}} + 8$ (verifying single binary index binding, alignment gaps on records $0 \dots N_{\mathrm{rec}} - 2$, zero trailing gap, and all-zero queries exercising local pad slot $0$), plus exact `GA == GA_s3frp_closed` on odd+even-$T$ mixed and same-parity `(5, 4)` cases.
4. **Strict in-sandbox ODC audits (ALL `0` removable):**
   - `build_x_prep` + `build_tile_addr_p1` + `nz`-masking: exhaustive ODC scan across $(3, 3), (3, 4), (4, 4), (4, 5), (5, 5)$ confirms `0` removable gates.
   - `build_index_simplex(4, 3)` exhaustive ($2{,}048$ inputs) and headline `build_index_simplex(114, 7)` stratified ($6{,}400$ inputs covering all $14{,}592$ outputs and all $u, v, w$ transitions): `0` non-exempt removable gates.
   - `build_reconstruct_s3frp(4, 3, 2)`: `0` removable gates.

---

## 6. Relation to prior work

Builds directly on our accepted Aligned Multi-Copy Bilinear Four-Russians 3-Simplex PIR (`211a3603-9273-4e6d-aab2-12930cb34180`, `s3frK66b8c2`) and Power-of-2 Block 3-Simplex PIR (`b54cc46c-a4f9-4d41-aa36-a7eb6c3eae03`, `s3K72b8`). The three key new contributions are: (i) eliminating all $N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}}$ server data-path `nz`-masking AND gates via Unique Copy-Swapped Diagonal-First Affine Pads with exact zero-merge preprocessing (Lemma 1), (ii) tightening $n_0$ from $1.50 \times 10^{12}$ down to $1.0086 \times 10^{12}$ ($K = 114, b = 7, w_{\mathrm{eff}} = 28{,}672$) using `rules.md §5` Kind-1 compliant alignment gaps (strictly keeping every record inside one 4 KiB block since $2 w_{\mathrm{eff}} > w$), and (iii) mixed-$T$ per-group chunk partitioning ($21 \times T_1 = 18 + 93 \times T_2 = 19$) utilizing $99.91\%$ of the $1000n$ storage budget to cut $W$ by $58.45\%$, $C$ by $13.64\%$, $L$ by $7.01\%$, $W \cdot C$ by $64.12\%$, and $W \cdot L$ by $61.36\%$.
