# Aligned-Gap Zero-Masking Affine-Pad Mixed-$T$ Bilinear Four-Russians 3-Simplex PIR with Range-Pruned Run-Encoded Unranking (4 KiB Blocks)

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
| $G_Q$ | $Q_{\mathrm{idx}}(K, b) + m$ (deterministic range-pruned run-encoded `build_index_simplex` + $m$ coin XORs, §3.3) |
| $G_R$ | $3 k m - k + 3(k - 1)$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

At the nominated native point `s3frpgK114b7c2` ($K = 114, b = 7, a = 128, k = 2$, $w_{\mathrm{eff}} = 28{,}672$, $21$ groups with balanced $T_1 = 18$ partition $(8^2, 7^{16})$ and $93$ groups with balanced $T_2 = 19$ partition $(7^{14}, 6^5)$; $n_0 = 1{,}008{,}579{,}117{,}056 \ge 10^{12}$), under the `pad` conversion at $n = 10^{12}$ bits, the protocol achieves exact scores:
$$(W, S, C, L, P) = (140{,}237{,}232{,}954,\; 999{,}110{,}085{,}963{,}776,\; 43{,}776,\; 127{,}814,\; 1{,}921{,}735{,}996{,}706{,}816),$$
strictly dominating our prior `s3frpgK114b7c2` record (`21a1cb3c-37d5-474a-bcef-04eba788ca6c`) on client work $L$ by **$6.75\%$** ($127{,}814$ vs. $137{,}071$, saving $9{,}257$ gates with identical $W, S, C, P$), and establishing a new official overall **$W \cdot L$** record of **$1.7924 \times 10^{16}$** (vs. $1.9222 \times 10^{16}$).

---

## 1. Protocol overview and zero-masking affine-pad layout

### 1.1 Single binary index binding, multi-copy 3-simplex indexing, and degree-3 polynomials
Partition $[m] = [K \cdot a]$ into $K$ contiguous groups of size $a = 2^b$ ($b \ge 3$). Under `rules.md §3`, the database is a single bitstring $x \in \{0, 1\}^{n_0}$ ($n_0 = k \cdot C(K, 3) \cdot a^3$, $k = 2^c \ge 1$) addressed by a single binary index $i \in [0, n_0)$ of $\lceil \log_2 n_0 \rceil = c + 3b + \lceil \log_2 C(K, 3) \rceil$ bits. Because $k = 2^c$ and $a = 2^b$ are exact powers of two, $i$ splits **purely by wiring ($0$ gates)** into:
- copy selector $d := i \bmod k \in [k]$ (bits $0 \dots c - 1$ of $i$; empty when $k = 1$),
- inner index $i_{\mathrm{inner}} := \lfloor i / k \rfloor \in [0, C(K, 3) \cdot a^3)$, which further splits purely by wiring ($0$ gates) into:
  - $o_3 := i_{\mathrm{inner}} \bmod a \in [a]$ (bits $0 \dots b - 1$),
  - $o_2 := \lfloor i_{\mathrm{inner}} / a \rfloor \bmod a \in [a]$ (bits $b \dots 2b - 1$),
  - $o_1 := \lfloor i_{\mathrm{inner}} / a^2 \rfloor \bmod a \in [a]$ (bits $2b \dots 3b - 1$),
  - block rank $r_{\mathrm{blk}} := \lfloor i_{\mathrm{inner}} / a^3 \rfloor \in [0, C(K, 3))$ (top $w_{\mathrm{blk}} = \lceil \log_2 C(K, 3) \rceil$ bits).

The block rank $r_{\mathrm{blk}}$ uniquely identifies the ordered group triple $0 \le u < v < w < K$ in **colex order** via $r_{\mathrm{blk}} = C(w, 3) + C(v, 2) + u$. Database bit $x_i$ is bound to
$$X_{d, u, v, w}[o_1, o_2, o_3] := x_i, \qquad i = \Big(\big(((C(w, 3) + C(v, 2) + u)\, a + o_1)\, a + o_2\big)\, a + o_3\Big) k + d,$$
defining $k$ homogeneous degree-3 multilinear polynomials $f_d(y)$ whose 1st-order partial derivatives decompose bilinearly across chunk pairs:
$$\partial_{w_{\mathrm{out}}, o_w} f_d(y) = \bigoplus_{\substack{0 \le u < v < K \\ u, v \ne w_{\mathrm{out}}}} \bigoplus_{i=0}^{T_u - 1} \bigoplus_{j=0}^{T_v - 1} T_{u, v, i, j}\big[y_{u, i},\, y_{v, j}\big]_{d, w_{\mathrm{out}}, o_w},$$
where $T_{u, v, i, j}[x_i, y_j] \in \{0, 1\}^{w_{\mathrm{eff}}}$ packs all $k \cdot (K - 2) \cdot a = w_{\mathrm{eff}}$ target coordinates into one record of width $w_{\mathrm{eff}} \in (w / 2, w]$, with $T_{u, v, i, j}[x_i, y_j] = 0^{w_{\mathrm{eff}}}$ whenever $x_i = 0$ or $y_j = 0$.

### 1.2 Eliminating $N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}}$ server masking gates via Unique Shifted-Group Diagonal-First Affine Pads and Aligned-Gap Layout
1. **Unique Shifted-Group Diagonal-First Affine Pads:** Assign each pair $0 \le u < v < K$ ($M = T_u T_v \ge 4$ tiles) a sequence of $M$ $w_{\mathrm{eff}}$-bit affine pads $P^{(u, v)}_{i, j} \in \{0, 1\}^{w_{\mathrm{eff}}}$ satisfying $\bigoplus_{i, j} P^{(u, v)}_{i, j} = 0^{w_{\mathrm{eff}}}$:
   - Order the $M$ chunk pairs in **diagonal-first order** $\pi_0 = (0, 0)$, $\pi_1 = (1, 1)$, followed by the remaining $(i, j)$ in row-major order.
   - Let $\mathrm{others}(u, v) = (w_0 < \dots < w_{K - 3})$ list $[K] \setminus \{u, v\}$, and let $s_{u, i} = \sum_{i' < i} g_{u, i'}$ be the start offset of chunk $i$ in group $u$.
   - For $0 \le t < M - 1$ ($(i, j) = \pi_t$), define position $\mathrm{pos} = (d, w_{\mathrm{idx}}, o_w) \in [w_{\mathrm{eff}}]$ of $P^{(u, v)}_{i, j}$ using copy $d' = (d \oplus 1)$ if $k > 1$ else $0$, shifted third group $z = w_{(w_{\mathrm{idx}} + 1) \bmod (K - 2)} \ne w_{w_{\mathrm{idx}}}$, and shifted offset $(o_w + 1) \bmod a$:
     $$P^{(u, v)}_{i, j}[d, w_{\mathrm{idx}}, o_w] := X_{d',\; \{u, v, z\}}\big[s_{u, i},\; s_{v, j},\; (o_w + 1) \bmod a\big].$$
   - For the final tile $\pi_{M - 1}$, define $P^{(u, v)}_{\pi_{M - 1}} := \bigoplus_{t=0}^{M - 2} P^{(u, v)}_{\pi_t}$.
2. **Block-Aligned Record Layout with Necessary Alignment Gaps (`rules.md §5` Kind-1 compliant):** There are $N_{\mathrm{rec}} := N_{\mathrm{tiles}} + E_{\mathrm{pairs}}$ logical records of payload length $w_{\mathrm{eff}}$ bits partitioned into $N_{\mathrm{tiles}}$ contiguous disjoint tile tables. Tile $(u, v, i, j)$ ($g_1 = \min(g_{u, i}, g_{v, j})$, $g_2 = \max(g_{u, i}, g_{v, j})$, $e_1 = 2^{g_1} - 1$, $e_2 = 2^{g_2} - 1$) owns $1 + e_1 e_2$ consecutive logical records: local slot $0$ stores $P^{(u, v)}_{i, j}$, and local slots $1 + \mathrm{fx}(x) e_2 + \mathrm{gy}(y) \in [1, e_1 e_2]$ store $T'_{u, v, i, j}[x, y] := T_{u, v, i, j}[x, y] \oplus P^{(u, v)}_{i, j}$.
   Because $w / 2 < w_{\mathrm{eff}} \le w$ ($2 w_{\mathrm{eff}} > w$), at most one record fits inside any single $w$-bit (4 KiB) block; placing record $r \in [N_{\mathrm{rec}}]$ at $[r \cdot w, r \cdot w + w_{\mathrm{eff}})$ with $(w - w_{\mathrm{eff}})$-bit zero alignment gaps after records $0 \dots N_{\mathrm{rec}} - 2$ and zero trailing gap after record $N_{\mathrm{rec}} - 1$ keeps every record strictly inside one 4 KiB block (`rules.md §5` Kind-1 explicitly exempts alignment gaps that keep later records within their blocks), giving $S_j = (N_{\mathrm{rec}} - 1) \cdot w + w_{\mathrm{eff}}$, $R_j = B_j = N_{\mathrm{tiles}}$, and $U_j = w_{\mathrm{eff}} \cdot N_{\mathrm{tiles}}$.

On every query $y$, reading local block $0$ when $x = 0$ or $y = 0$ and $1 + \mathrm{fx}(x) e_2 + \mathrm{gy}(y)$ otherwise returns $T_{u, v, i, j}[x, y] \oplus P^{(u, v)}_{i, j}$ unconditionally in one block read; XORing all $T_u T_v$ tiles for pair $(u, v)$ cancels $\bigoplus_{i, j} P^{(u, v)}_{i, j} = 0^{w_{\mathrm{eff}}}$ identically, eliminating all $N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}}$ data-path masking AND gates.

---

## 2. Correctness ($\varepsilon_c = 0$) and Privacy ($\varepsilon_p = 0$)

**Correctness.** Fix any database $X$, copy $d^* \in [k]$, triple $S = \{(p, o_p), (q, o_q), (r, o_r)\}$ with weight-3 indicator $v = 1_S \in \{0, 1\}^m$, and coins $z \in \{0, 1\}^m$. Set $q_1 = z$, $q_2 = z \oplus v$. By §1.2, server $j \in \{1, 2\}$ computes exact partial derivatives $a_{j, d, u} = \partial_u f_d(q_j)$. In $\mathsf{Reconstruct}$, for each copy $d \in [k]$, testing any degree-3 monomial $g_T(y)$:
- $T = S$: $\bigoplus_{u \in S} (\partial_u g_S(z) \oplus \partial_u g_S(z \oplus 1_S)) = 2(z_a \oplus z_b \oplus z_c) \oplus 3 \equiv 1 \pmod 2$;
- $|T \cap S| = 2$: the two active coordinates each contribute $z_e$, cancelling to $0$;
- $|T \cap S| \le 1$: every active derivative is invariant under $z \mapsto z \oplus 1_S$, giving $0$.
Thus copy $d$'s dot product equals $X_{d, S}$ identically, and `M(k, 1)` selects copy $d^*$, giving **perfect correctness** ($\varepsilon_c = 0$).

**Privacy.** Each server $j \in \{1, 2\}$ holds deterministic $DS_j$ and receives $q_j \in \{0, 1\}^m$, which is identically uniform on $\{0, 1\}^m$ because $z$ is uniform. Hence **privacy is perfect** ($\varepsilon_p = 0$).

---

## 3. Explicit circuits, exact gate counts, and no-padding verification

### 3.1 Preprocessing: $G_{P, j} = k a^2 C(K - 1, 2) \sum_u (E_u - a) + w_{\mathrm{eff}} E_{\mathrm{pairs}} + w_{\mathrm{eff}} (N_{\mathrm{tiles}} - 2 C(K, 2))$
`build_preprocess_s3frp` constructs all $N_{\mathrm{rec}} = N_{\mathrm{tiles}} + E_{\mathrm{pairs}}$ payloads in three gate-disjoint classes (with zero-gate alignment gaps after records $0 \dots N_{\mathrm{rec}} - 2$):
- **Class A (`get_1d`):** $k a^2 C(K - 1, 2) \sum_{u=0}^{K-1} (E_u - a)$ deduplicated 1D intra-chunk XORs.
- **Class B (diagonal-first pad accumulation):** $w_{\mathrm{eff}} (N_{\mathrm{tiles}} - 2 C(K, 2))$ XORs accumulating $P_{\pi_{M - 1}} = \bigoplus_{t=0}^{M-2} P_{\pi_t}$.
- **Class C (padded 2D tile tables):** $e_1 e_2$ XORs per tile per payload bit, totaling $w_{\mathrm{eff}} E_{\mathrm{pairs}}$ XORs.

**Lemma 1 (Whole-range zero-merge & live-cone exactness of `build_preprocess_s3frp`).** For all $K \ge 4, b \ge 3$ ($a \ge 8$), $k = 2^c \ge 1$, and valid partitions $\{P_u\}$:
1. *Zero inter-class merges:* Class A gates vary within 1 chunk of 1 group in 1 triple; Class B gates vary across **two** groups $(u, v)$ in 1 triple (since $\pi_0 = (0, 0)$ and $\pi_1 = (1, 1)$ differ in both $u$ and $v$); Class C gates have non-empty variable support in **two distinct triples** $T_1 = \{u, v, w_{\mathrm{out}}\}$ and $T_2 = \{u, v, z\}$ ($z \ne w_{\mathrm{out}}$). Thus Classes A, B, C are pairwise disjoint for all $k \ge 1$.
2. *Zero intra-class merges:* Class A keys are canonical; Class B prefix XORs uniquely recover $\{u, v\}$ and $(z, (o_w + 1) \bmod a)$ with strictly increasing support sizes $2, \dots, M - 1$; within Class C, $T_1 \cap T_2 = \{u, v\}$ uniquely recovers $\{u, v\}$, $w_{\mathrm{out}}$, and $z$, while swapping $T_1$ and $T_2$ would force $o'_w \equiv o_w + 1$ and $o_w \equiv o'_w + 1 \pmod a$, i.e. $2 \equiv 0 \pmod a$, impossible for $a = 2^b \ge 8$.
3. *Live-cone & Kind-1 compliance:* Every Class A/B/C gate feeds explicit output blocks of $DS_j$, and every slot (including local slot $0$) is read and directly XOR-accumulated into $a_j$. Thus $DS_j$ is Kind-1 compliant with exact gate count $G_{P, j}$. $\square$

### 3.2 Answer: $G_{A, j}$ and Zero-Masking Tile Addressing
Let $g_{\max} := \max_{u, i} g_{u, i}$, $S_{\max} := \{u \in [K] : g_{\max} \in P_u\}$ ($|S_{\max}| \ge 3$), $s_{\mathrm{first}} := \min S_{\max}$, $s_{\mathrm{last}} := \max S_{\max}$. Assign chunk $(u, i)$ as $x$ iff $g_{u, i} < g_{v, j}$ or ($g_{u, i} = g_{v, j}$ and $(u, v) \ne (s_{\mathrm{first}}, s_{\mathrm{last}})$), ensuring $g_1 \le g_2$ and guaranteeing every chunk plays the $x$-role in at least one tile (via tournament reversal on $(s_{\mathrm{first}}, s_{\mathrm{last}})$).
1. **Per-chunk preparation (`build_x_prep`):** $7g - 6$ gates per chunk, totaling $\sum_u (7a - 6 T_u)$ gates, all 100% live in `read_addrs`.
2. **Per-tile address (`build_tile_addr_p1` + `nz`-masking):** $1 + (2g_1 + 5g_2 - 4) + (g_1 + g_2) = 3g_1 + 6g_2 - 3$ gates per tile; zero merges across distinct tile pairs.
3. **Zero-masking XOR accumulation:** $R = B = N_{\mathrm{tiles}}$ disjoint block reads (`U = w_eff * N_tiles`), $N_{\mathrm{tiles}} \cdot w_{\mathrm{eff}} - k m$ XORs.

Total live-cone count equals $G_{A, j}$ identically.

### 3.3 Query: $G_Q = Q_{\mathrm{idx}}(K, b) + m$ (Range-Pruned Run-Encoded Unranking & Recursive Gated One-Hot)
Given binary index $i \in [0, n_0)$ and uniform coins $z \in \{0, 1\}^m$, $\mathsf{Query}$ splits $i$ by wiring ($0$ gates) into copy selector $d \in [k]$ and inner index $i_{\mathrm{inner}} = (r_{\mathrm{blk}}, o_1, o_2, o_3)$, executes the deterministic zero-exemption circuit `build_index_simplex(K, b)` (exact live-cone gate count $Q_{\mathrm{idx}}(K, b)$), and outputs $q_1 = z$ (wiring), $q_2 = z \oplus v$ ($m$ XORs), and state $(v, d)$:

1. **Part A (`cmp_ge_bounded` + `run_encoded_lookup` + `sub_vec` + `build_onehot_pruned`):**
   - **Lemma 2 (Range-pruned comparator `cmp_ge_bounded`).** For $w \ge 1$, $1 \le \mathrm{mc} \le x_{\max} < 2^w$, and $\mathrm{tz} = v_2(\mathrm{mc})$, starting from $\mathrm{ge}_{\mathrm{tz} - 1} = 1$, define for $p = \mathrm{tz}, \dots, w - 1$: $\mathrm{ge}_p = x_p \wedge \mathrm{ge}_{p - 1}$ if $\mathrm{mc}_p = 1$; $\mathrm{ge}_p = x_p \vee \mathrm{ge}_{p - 1}$ if $\mathrm{mc}_p = 0$ and $\mathrm{hi}_p + 2^p \le x_{\max}$; else $\mathrm{ge}_p = \mathrm{ge}_{p - 1}$, where $\mathrm{hi}_p = (\mathrm{mc} \gg (p + 1)) \ll (p + 1)$. By induction on $p$, whenever $(x \gg (p + 1)) = (\mathrm{mc} \gg (p + 1))$, $\mathrm{ge}_p = \mathbf{1}[(x \bmod 2^{p + 1}) \ge (\mathrm{mc} \bmod 2^{p + 1})]$ (if $\mathrm{hi}_p + 2^p > x_{\max}$, $x \le x_{\max}$ forces $x_p = 0$, so $x_p \vee \mathrm{ge}_{p - 1} = \mathrm{ge}_{p - 1}$). At $p = w - 1$, $\mathrm{ge}_{w - 1} = \mathbf{1}[x \ge \mathrm{mc}]$ for all $0 \le x \le x_{\max}$. $\square$
   - Compute $\mathrm{ge}_3[w] = \texttt{cmp\_ge\_bounded}(r_{\mathrm{blk}}, C(w, 3), C(K, 3) - 1)$ for $3 \le w < K$, exact 1-hot $f_3[2..K - 1]$, maximal-run encoded $c_3 = C(w^*, 3) \bmod 2^{w_{r_2}}$ (`run_encoded_lookup` + balanced OR tree `or_lits`), and a single $w_{r_2}$-bit ripple-borrow subtractor `sub_vec` giving $r_2 = r_{\mathrm{blk}} - C(w^*, 3) \in [0, C(K - 1, 2))$.
   - Identically compute $\mathrm{ge}_2[v] = \texttt{cmp\_ge\_bounded}(r_2, C(v, 2), C(K - 1, 2) - 1)$ for $2 \le v < K - 1$, exact 1-hot $f_2[1..K - 2]$, run-encoded $c_2 = C(v^*, 2) \bmod 2^{w_u}$, and a single $w_u$-bit ripple-borrow subtractor giving $u_{\mathrm{vec}} = u^* \in [0, K - 2)$.
   - Decode $u^* \in [0, K - 2)$ via `build_onehot_pruned(c, u_vec, K - 2)`, which splits $b' = \mathrm{lo}_b + \mathrm{hi}_b$, recursively builds `hi_lits` and `lo_lits`, reuses `lo_lits[:rem_lo]` with zero extra gates for the trailing partial block when $\mathrm{rem}_{\mathrm{lo}} \ge 2$ (using `[(ONE, 0)]` when $\mathrm{rem}_{\mathrm{lo}} = 1$, and omitting the $\neg \mathrm{hi}$ guard when $\mathrm{hi}_L = 2, \mathrm{hi} = 0, \mathrm{lo} \ge \mathrm{rem}_{\mathrm{lo}}$).
2. **Part B (Shared offset differences + disjoint 1-hot offset selection + recursive `gated_onehot`):**
   Precompute global $d_{12} = o_1 \oplus o_2$, $d_{13} = o_1 \oplus o_3$, $d_{23} = o_2 \oplus o_3$ ($3b$ XORs). Split $b = b_H + b_L$ ($b_H = \lfloor b / 2 \rfloor$, $b_L = b - b_H$). For each group $t \in [K]$, select $o_t$ and $\mathrm{act}_t$ using only the active disjoint roles ($4b$ gates per interior block vs. $6b$ for two MUXes), compute $L_t = \texttt{build\_onehot\_pruned}(o_t[:b_L], 2^{b_L})$ and recursive $H_{g, t} = \texttt{gated\_onehot}(\mathrm{act}_t, o_t[b_L:])$, and emit $v[t a + u s_L + v'] = H_{g, t}[u] \wedge L_t[v']$.

`build_index_simplex(114, 7)` creates **zero dead gates** (`total_gates == live_gates == 25,669`), uses **zero reference-circuit exemptions**, and reduces $Q_{\mathrm{idx}}(114, 7)$ from $34{,}926$ (`21a1cb3c`) to **$25{,}669$ gates** ($-9{,}257$ gates, $-26.50\%$), giving $G_Q = 25{,}669 + 14{,}592 = 40{,}261$.

### 3.4 Reconstruct: $G_R = 3 k m - k + 3(k - 1)$
For each copy $d \in [k]$, compute $a_1^{(d)} \oplus a_2^{(d)}$ ($m$ XORs), mask with $v$ ($m$ ANDs), and XOR-reduce ($m - 1$ XORs); then select copy $d^*$ via `M(k, 1)` ($3(k - 1)$ gates). At $K = 114, b = 7, k = 2$: $G_R = 6 \cdot 14{,}592 - 2 + 3 = 87{,}553$.

---

## 4. Exact numerical evaluation at $n = 10^{12}$ (`s3frpgK114b7c2`)

For `s3frpgK114b7c2`: $K = 114$, $b = 7$ ($a = 128$), $k = 2$ ($w_{\mathrm{eff}} = 2 \cdot 112 \cdot 128 = 28{,}672 \in (16{,}384, 32{,}768]$), $m = 114 \cdot 128 = 14{,}592$:
- $21$ groups with $P_{18} = (8^2, 7^{16})$ ($E_1 = 2{,}542$), $93$ groups with $P_{19} = (7^{14}, 6^5)$ ($E_2 = 2{,}093$).
- $n_0 = 2 \cdot C(114, 3) \cdot 128^3 = 1{,}008{,}579{,}117{,}056 \ge 10^{12}$ (`pad` to $n = 10^{12}$).
- $N_{\mathrm{tiles}} = 2{,}280{,}324$, $E_{\mathrm{pairs}} = 30{,}488{,}139{,}780$.
- $S_1 = S_2 = 999{,}110{,}085{,}963{,}776$ bits ($999.11\,n \le 1000n$); $R_1 = R_2 = B_1 = B_2 = 2{,}280{,}324$; $U_1 = U_2 = 65{,}381{,}449{,}728$.
- $G_{A, 1} = G_{A, 2} = 65{,}515{,}576{,}122 \implies W = 140{,}237{,}232{,}954$.
- $G_{P, 1} = G_{P, 2} = 922{,}625{,}910{,}743{,}040 \implies P = 1{,}921{,}735{,}996{,}706{,}816$.
- $C_q = 14{,}592$, $C_a = 29{,}184 \implies C = 43{,}776$.
- $Q_{\mathrm{idx}}(114, 7) = 25{,}669 \implies G_Q = 40{,}261$, $G_R = 87{,}553 \implies \mathbf{L = 127{,}814}$ (**$-6.75\%$** vs. `21a1cb3c`'s $137{,}071$).
- Regime products: $W \cdot C = 6.1390 \times 10^{15}$, **$W \cdot L = 1.7924 \times 10^{16}$** (**$-6.75\%$** vs. `21a1cb3c`, NEW OFFICIAL `$W \cdot L$` RECORD).

---

## 5. Verification (`costs.py` `small_case_test` and zero-exemption headline audit)

Running `python3 costs.py` with `{"mode": "small_case_test", "k": 12}` verifies:
1. **100% unrank branch coverage:** Every branch of `build_index_simplex` executed on headline `(114, 7)` (including `cmp_k0_skip`, `cmp_k0_or`, `cmp_k1`, `run_eq`, `run_hi`, `run_mid`, `goh_1`, `goh_split`) is exercised by exhaustive `EXHAUSTIVE_UNRANK_CASES = [(4, 4), (5, 4), (8, 3), (9, 3), (11, 3)]`.
2. **Exhaustive `build_index_simplex` verification:** All $213{,}504$ valid inputs across `EXHAUSTIVE_UNRANK_CASES` plus 128 boundary/random spot-checks on headline `(114, 7)` match direct 3-simplex unranking bit-for-bit.
3. **Full 64-DB end-to-end aligned-gap PIR retrieval + exact `GP == GP_s3frp_closed` and `GA == GA_s3frp_closed`:** Verified on uniform `(4, 3)` ($k = 1, 2$) and same-parity mixed-partition `(5, 3)` ($k = 1$), plus exact `GA == GA_s3frp_closed` on odd+even-$T$ mixed and same-parity `(5, 4)` cases.
4. **Strict zero-exemption ODC, all-wire equivalence, AND exhaustive headline `(114, 7)` ANY-WIRE ODC audits (ALL `0` hits):**
   - `build_x_prep` + `build_tile_addr_p1` + `nz`-masking: exhaustive zero-exemption ODC + all-wire scan across $(3, 3), (3, 4), (4, 4), (4, 5), (5, 5)$ and exact truth tables through $(6, 6)$ (`0` removable, `0` dups).
   - `build_index_simplex` small cases `(8, 3)`, `(9, 3)`, `(8, 4)` and `build_reconstruct_s3frp(4, 3, 1..2)`: zero-exemption ODC + all-wire scan (`0` removable, `0` dups).
   - **Sound headline `(114, 7)` Part-A + `acts` ANY-WIRE ODC proof** (`_headline_partA_anywire_audit(114, 7)`): evaluates every single one of the $3{,}616$ Part-A + `acts` gates (zero exemptions — including every `cmp_ge_bounded` gate) across a deterministic witness subset $S \subset [0, C(114, 3))$ of $8{,}192$ valid block indices (covering all $C(w, 3)$, $C(v, 2)$, and top-$u$ transitions plus PRNG blocks), confirming **`0` dead gates** (`total_gates == live_gates == 25,669`) and **`0` ANY-WIRE ODC hits** (since no replacement `0`, `1`, $h$, or $\neg h$ preserves outputs across $S$, no such replacement can preserve outputs across all $240{,}464$ valid blocks).

---

## 6. Relation to prior work

Directly builds on our accepted `s3frpgK114b7c2` (`21a1cb3c-37d5-474a-bcef-04eba788ca6c`) and single-copy run-encoded `s3frpgK143b7c1` (`258cdc59-ed00-47bf-82c0-addfea8ec4f4`). Replacing the $O(K)$-MUX `E+M` unranker of `21a1cb3c` with range-pruned carry-only thermometer comparisons (`cmp_ge_bounded`), maximal-run constant encoding, single ripple-borrow subtraction, shared offset differences, reuse-clean `build_onehot_pruned`, and recursive `gated_onehot` expansion cuts $Q_{\mathrm{idx}}(114, 7)$ from $34{,}926$ to $25{,}669$ gates ($-26.50\%$), strictly dominating `21a1cb3c` by $-6.75\%$ on $L$ ($127{,}814$ vs. $137{,}071$) and establishing a new official overall $W \cdot L$ record ($1.7924 \times 10^{16}$) with zero exemptions and sound headline ANY-WIRE ODC verification.
