# Two-Server Aligned Multi-Copy Bilinear Four-Russians 3-Simplex PIR

*(Self-contained proof for `rules.md` revision 6.4, grid size $n = 10^{12}$ bits, block width $w = 32768 = 4\text{ KiB}$.)*

Notation: $w = 32768$, $C(n, k) = \binom{n}{k}$, $[k] = \{0, \dots, k - 1\}$. All bit arithmetic is over $\mathbb{F}_2$; $\oplus$ denotes XOR.

---

## 0. Main Theorem and Exact Cost Table

**Theorem (Aligned Multi-Copy Bilinear Four-Russians 3-Simplex PIR).** Let $K \ge 4$, $b \ge 2$, and $k = 2^c \ge 1$ ($c \ge 0$) be integers satisfying $k \cdot (K - 2) \cdot 2^b = w$ (where $w = 32768$), set $a = 2^b \ge 4$ and $m = K a$, and let $P = (g_0, g_1, \dots, g_{T - 1})$ be any partition of $a$ into $T \ge 1$ chunk sizes $g_i \ge 3$ ($\sum_{i=0}^{T-1} g_i = a$). Define
$$n_0 = k \cdot C(K, 3) \cdot a^3, \qquad E_{\mathrm{sum}} = \sum_{i=0}^{T - 1} (2^{g_i} - 1), \qquad E_{\mathrm{pair}} = E_{\mathrm{sum}}^2, \qquad N_{\mathrm{tiles}} = C(K, 2) \cdot T^2.$$
There exists an explicit two-server information-theoretic PIR protocol $(\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$ for $n_0$-bit databases with **perfect correctness** ($\varepsilon_c = 0$), **perfect privacy** ($\varepsilon_p = 0$), identical per-server quantities for $j \in \{1, 2\}$, and exact client gate counts:

| Quantity | Exact expression (both servers $j \in \{1, 2\}$) |
|---|---|
| $n_0$ | $k \cdot C(K, 3) \cdot 2^{3b}$ |
| $S_j$ | $w \cdot C(K, 2) \cdot E_{\mathrm{pair}}$ |
| $R_j = B_j$ | $N_{\mathrm{tiles}} = C(K, 2) \cdot T^2$ |
| $U_j$ | $w \cdot N_{\mathrm{tiles}}$ |
| $G_{A, j}$ | $K(7 a - 6 T) + C(K, 2) \sum_{i, j \in [T]} \bigl(3 \min(g_i, g_j) + 4 \max(g_i, g_j) - 3\bigr) + 2 N_{\mathrm{tiles}} w - k m$ |
| $G_{P, j}$ | $w \cdot C(K, 2) \cdot E_{\mathrm{sum}} (E_{\mathrm{sum}} - a) = S_j - w \cdot C(K, 2) \cdot a \cdot E_{\mathrm{sum}}$ |
| $C_{q, j}$ | $m = K \cdot 2^b$ |
| $C_{a, j}$ | $k \cdot m = k K \cdot 2^b$ |
| $G_Q$ | $Q_{\mathrm{idx}}(K, b) + m$ (deterministic `build_index_simplex(K, b)` + $m$ coin XORs, §3.3) |
| $G_R$ | $3 k m - k + 3(k - 1)$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

**Headline point at $n = 10^{12}$ bits (`pad`, `s3frK66b8c2` with $K = 66, b = 8, k = 2, P = (7^{16}, 6^{24})$):**
$$(W, S, C, L, P) = (337{,}523{,}677{,}920,\; 882{,}804{,}743{,}208{,}960,\; 50{,}688,\; 147{,}401,\; 1{,}701{,}840{,}295{,}034{,}880),$$
achieving $S \approx 882.80\,n \le 1000\,n$ while slashing server work $W$ by **$14.82\times$** over unpreprocessed 3-Simplex `s3K72b8` ($W = 5{,}003{,}617{,}220{,}608$), cutting **$W \cdot C$ by $10.78\times$** (from $1.845 \times 10^{17}$ to $1.711 \times 10^{16}$) and **$W \cdot L$ by $10.64\times$** (from $5.292 \times 10^{17}$ to $4.975 \times 10^{16}$).

---

## 1. Database Layout and 4 KiB-Aligned Bilinear Four-Russians Storage

### 1.1 Multi-copy 3-Simplex index decomposition
Identify each database index $i \in [n_0] = [k \cdot C(K, 3) \cdot 2^{3b}]$ ($\ell = c + 3b + \lceil \log_2 C(K, 3) \rceil$ unsigned binary wires, LSB first, where $k = 2^c$) by pure bit slicing ($0$ gates):
$$c_{\mathrm{sel}} = i \bmod 2^c \in [k], \qquad o_3 = \lfloor i / 2^c \rfloor \bmod 2^b, \qquad o_2 = \lfloor i / 2^{b + c} \rfloor \bmod 2^b, \qquad o_1 = \lfloor i / 2^{2b + c} \rfloor \bmod 2^b, \qquad r_{\mathrm{blk}} = \lfloor i / 2^{3b + c} \rfloor \in [0, C(K, 3)).$$
Here $r_{\mathrm{blk}}$ names the unique 3-subset $\{u < v < w\} \subset [K]$ in colexicographic order ($r_{\mathrm{blk}} = C(u, 1) + C(v, 2) + C(w, 3)$). Write $X^{(d)}[u, v, w; o_1, o_2, o_3] := X[i]$ for copy $d = c_{\mathrm{sel}} \in [k]$ and $0 \le u < v < w < K, o_1, o_2, o_3 \in [a]$. Because $k = 2^c$ is a power of $2$, this mapping is an exact bijection $[0, n_0) \leftrightarrow [k] \times \binom{[K]}{3} \times [a]^3$ using $0$ gates.

### 1.2 Exact 4 KiB-aligned bilinear Four-Russians data structure (`DS_1 = DS_2 = DS`)
Partition the $a = 2^b$ coordinates of every block $t \in [K]$ identically into $T$ contiguous chunks $I_0, \dots, I_{T - 1}$ of lengths $g_0, \dots, g_{T - 1}$ ($g_i \ge 3, \sum_i g_i = a$). For every unordered pair of distinct blocks $0 \le u < v < K$ and every pair of chunks $(i, j) \in [T] \times [T]$ (total $N_{\mathrm{tiles}} = C(K, 2) T^2$ tiles):
- Let $g_1 = \min(g_i, g_j)$ and $g_2 = \max(g_i, g_j)$. Assign the chunk of size $g_1$ as the row chunk $x$ and the chunk of size $g_2$ as the column chunk $y$; when $g_i = g_j$, assign $(u, i)$ as $x$ if $(u + v) \bmod 2 = 0$, and $(v, j)$ as $x$ if $(u + v) \bmod 2 = 1$ (this parity tie-break guarantees every block $0, \dots, K - 1$ acts as $x$ on at least one pair for all $K \ge 4$).
- Define the bijection $f_g : [1, 2^g - 1] \xrightarrow{\;\sim\;} [0, 2^g - 2]$ by $f_g(2^g - 1) = 0$ and $f_g(z) = z$ for $1 \le z \le 2^g - 2$ (and extend $f_g(0) = 0$ for in-bounds safety).
- Let $e_1 = 2^{g_1} - 1, e_2 = 2^{g_2} - 1$. The tile $(u, v, i, j)$ owns a contiguous, disjoint table slice of $e_1 \cdot e_2$ blocks of $w$ bits in `DS` (total $S_j = w \cdot C(K, 2) \sum_{i, j} (2^{g_i} - 1)(2^{g_j} - 1) = w \cdot C(K, 2) E_{\mathrm{pair}}$ bits).
- Because $k \cdot (K - 2) \cdot a = w$ **exactly**, each $w$-bit block stores one bit for every $(d, w_{\mathrm{out}}, o_w) \in [k] \times ([K] \setminus \{u, v\}) \times [a]$ with $100\%$ block utilization and zero padding. At slot $\mathrm{slot}(x, y) = f_{g_1}(x) \cdot e_2 + f_{g_2}(y) \in [0, e_1 e_2)$ for $(x, y) \in [1, e_1] \times [1, e_2]$, bit $(d, w_{\mathrm{out}}, o_w)$ holds the bilinear tile sum
  $$T_{u, v, i, j}\bigl[\mathrm{slot}(x, y)\bigr](d, w_{\mathrm{out}}, o_w) = \bigoplus_{r \in [g_1]} \bigoplus_{s \in [g_2]} M_{u, v, i, j}^{(d, w_{\mathrm{out}}, o_w)}[r, s] \cdot x_r \cdot y_s,$$
  where $M_{u, v, i, j}^{(d, w_{\mathrm{out}}, o_w)}[r, s]$ is the database bit $X^{(d)}[\{u, v, w_{\mathrm{out}}\}]$ at offsets $(o_u, o_v, o_w)$ corresponding to row $r$ and column $s$ of the tile.

---

## 2. Protocol, Correctness ($\varepsilon_c = 0$), and Privacy ($\varepsilon_p = 0$)

1. **Preprocess.** Both servers compute the identical data structure `DS` from $X$ via the deduplicated 2-stage subset-XOR circuit of §3.1 ($G_{P, j} = w \cdot C(K, 2) \cdot E_{\mathrm{sum}}(E_{\mathrm{sum}} - a)$ XOR gates).
2. **Query.** On binary index $i \in [n_0]$ and uniform coins $z \in \{0, 1\}^m$:
   - Slice $i$ into $(c_{\mathrm{sel}}, o_3, o_2, o_1, r_{\mathrm{blk}})$ ($0$ gates), and invoke `build_index_simplex(K, b)` (§3.3) on $(o_3, o_2, o_1, r_{\mathrm{blk}})$ to compute the exact weight-$3$ indicator vector $v = e_{(u^*, o_1)} \oplus e_{(v^*, o_2)} \oplus e_{(w^*, o_3)} \in \{0, 1\}^m$.
   - Output $q^{(1)} = z$ ($0$ gates), $q^{(2)} = z \oplus v$ ($m$ XOR gates), and client state $\mathrm{st} = (v, c_{\mathrm{sel}})$.
   - **Perfect privacy ($\varepsilon_p = 0$):** Both $q^{(1)} = z$ and $q^{(2)} = z \oplus v$ are identically uniform on $\{0, 1\}^m$ for every fixed $v$.
3. **Answer.** Server $j \in \{1, 2\}$ receives $q = q^{(j)} \in \{0, 1\}^m$, and for every tile $(u < v, i, j)$ computes $\mathrm{nz} = \mathbf{1}[x \neq 0 \wedge y \neq 0]$ and $\mathrm{offset} = f_{g_1}(x) \cdot e_2 + f_{g_2}(y) \in [0, e_1 e_2)$ (§3.2), reads block $\mathrm{base}(u, v, i, j) + \mathrm{offset}$ from `DS`, masks all $w$ bits by $\mathrm{nz}$, and XORs each bit $(d, w_{\mathrm{out}}, o_w)$ into accumulator $A^{(j)}[d, w_{\mathrm{out}}, o_w]$. Outputs $A^{(j)} \in \{0, 1\}^{k m}$ ($C_{a, j} = k m$).
4. **Reconstruct.** Given $A^{(1)}, A^{(2)} \in \{0, 1\}^{k m}$ and $\mathrm{st} = (v, c_{\mathrm{sel}})$: for each copy $d \in [k]$ compute $s_d = \bigoplus_{p=0}^{m - 1} (v[p] \wedge (A^{(1)}[d, p] \oplus A^{(2)}[d, p]))$, and output $s_{c_{\mathrm{sel}}}$ via reference multiplexer tree $M(k, 1)$ (§3.4).

**Lemma 1 (Exact equivalence of tiled Answer and 3-Simplex partial derivatives; perfect correctness).** For every database $X$, every query $q \in \{0, 1\}^m$, every copy $d \in [k]$, and every $(w_{\mathrm{out}}, o_w) \in [K] \times [a]$, the Answer output $A^{(j)}[d, w_{\mathrm{out}}, o_w]$ equals $\partial_{(w_{\mathrm{out}}, o_w)} f^{(d)}(q)$ where
$$f^{(d)}(q) = \bigoplus_{0 \le u < v < w < K} \bigoplus_{o_1, o_2, o_3 \in [a]} X^{(d)}[u, v, w; o_1, o_2, o_3]\, q[u, o_1]\, q[v, o_2]\, q[w, o_3].$$
Consequently, for every target index $i$ naming copy $d^* = c_{\mathrm{sel}}$ and triple $\alpha = (u^*, o_1^*), \beta = (v^*, o_2^*), \gamma = (w^*, o_3^*)$: $s_{d^*} = X^{(d^*)}[u^*, v^*, w^*; o_1^*, o_2^*, o_3^*] = X[i]$, so $\mathsf{Reconstruct}$ outputs $X[i]$ identically ($\varepsilon_c = 0$).

*Proof.* Fixing $(d, w_{\mathrm{out}}, o_w)$, the partial derivative $\partial_{(w_{\mathrm{out}}, o_w)} f^{(d)}(q)$ sums $X^{(d)}[\{u, v, w_{\mathrm{out}}\}; o_u, o_v, o_w] q[u, o_u] q[v, o_v]$ over all unordered pairs $\{u < v\} \subseteq [K] \setminus \{w_{\mathrm{out}}\}$ and all $(o_u, o_v) \in [a] \times [a]$. Because $I_0, \dots, I_{T - 1}$ partition $[a]$, this double sum partitions cleanly into the $C(K - 1, 2) T^2$ tiles $(u < v, i, j)$ with $w_{\mathrm{out}} \notin \{u, v\}$. For each tile: if $x = 0$ or $y = 0$, the bilinear tile sum is $0$ and $\mathrm{nz} = 0$ masks the read bit to $0$ (while $\mathrm{offset} = f_{g_1}(x) e_2 + f_{g_2}(y) \in [0, e_1 e_2)$ stays strictly in-bounds); if $x \neq 0$ and $y \neq 0$, $\mathrm{nz} = 1$ and the read bit at $\mathrm{slot}(x, y)$ equals the exact bilinear tile sum. Thus $A^{(j)}[d, w_{\mathrm{out}}, o_w] = \partial_{(w_{\mathrm{out}}, o_w)} f^{(d)}(q)$ identically.

Now put $B[p] = A^{(1)}[d^*, p] \oplus A^{(2)}[d^*, p]$ with $q^{(1)} = z$ and $q^{(2)} = z \oplus e_\alpha \oplus e_\beta \oplus e_\gamma$. For $p = \alpha$ and any triple $\{\alpha, r, s\}$ in three distinct blocks: $q^{(1)}_r q^{(1)}_s \oplus q^{(2)}_r q^{(2)}_s$ equals $z_\beta \oplus z_\gamma \oplus 1$ when $\{r, s\} = \{\beta, \gamma\}$, $z_s$ when $r \in \{\beta, \gamma\}$ and $s \notin \{\alpha, \beta, \gamma\}$, and $0$ otherwise. Defining $L_{\alpha, \beta} = \bigoplus_{\{\alpha, \beta, s\}} X^{(d^*)}_{\{\alpha, \beta, s\}} z_s$ (and symmetrically $L_{\alpha, \gamma}, L_{\beta, \gamma}$), we have $B[\alpha] = L_{\alpha, \beta} \oplus L_{\alpha, \gamma} \oplus X^{(d^*)}_{\{\alpha, \beta, \gamma\}}$ and symmetrically for $\beta, \gamma$. XORing $s_{d^*} = B[\alpha] \oplus B[\beta] \oplus B[\gamma]$ cancels $L_{\alpha, \beta}, L_{\alpha, \gamma}, L_{\beta, \gamma}$ twice and leaves $X^{(d^*)}_{\{\alpha, \beta, \gamma\}} = X[i]$. Selecting $s_{c_{\mathrm{sel}}}$ via $M(k, 1)$ outputs $X[i]$ identically. $\square$

---

## 3. Explicit Circuits, Exact Gate Counts, and Whole-Range No-Padding Proofs

### 3.1 Deduplicated 2-stage Preprocessing: $G_{P, j} = w \cdot C(K, 2) \cdot E_{\mathrm{sum}}(E_{\mathrm{sum}} - a)$ (`build_preprocess_s3fr`)

Every 1D chunk-subset XOR along one axis of a database triple $\{u, v, w\}$ (with fixed offsets on the other two axes) is needed by **two** distinct tiles — e.g., summing along axis $u$ within chunk $I_c$ at fixed $(o_v, o_w)$ appears both in tile $(u, v)$ (at output coordinate $(w, o_w)$, single-bit $v$-mask $\{o_v\}$) and in tile $(u, w)$ (at output coordinate $(v, o_v)$, single-bit $w$-mask $\{o_w\}$). Computing all 1D subset XORs **once globally** in Stage 1 and sharing them across both tiles eliminates all cross-tile duplication and saves $w \cdot C(K, 2) \cdot a \cdot (E_{\mathrm{sum}} - a)$ XOR gates:

1. **Stage 1 (Global 1D axis-chunk subset XORs):**
   For every copy $d \in [k]$, every triple $0 \le u < v < w < K$ ($C(K, 3)$ triples), each of the 3 axes $r_{\mathrm{ax}} \in \{0, 1, 2\}$, every pair of fixed offsets $(o_a, o_b) \in [a]^2$ on the other two axes, every chunk $c_i \in [T]$ of length $g_{c_i}$, and every non-empty mask $M \in [1, 2^{g_{c_i}} - 1]$:
   - If $|M| = 1$ ($M = 2^t$), wire $L[d, u, v, w, r_{\mathrm{ax}}, c_i, M, o_a, o_b]$ directly to the corresponding database input wire $X^{(d)}[u, v, w; \dots]$ ($0$ gates).
   - If $|M| \ge 2$, compute $L[\dots, M, \dots] = L[\dots, M \oplus \mathrm{lsb}(M), \dots] \oplus X^{(d)}[\dots, \mathrm{ctz}(M), \dots]$ ($1$ XOR gate).
   - Stage 1 gate count: for each $(d, \{u, v, w\}, r_{\mathrm{ax}}, o_a, o_b)$, summing $2^{g_{c_i}} - 1 - g_{c_i}$ over $c_i \in [T]$ gives $E_{\mathrm{sum}} - a$ XOR gates. Using $w \cdot C(K, 2) = k(K - 2)a \cdot \frac{K(K - 1)}{2} = 3 k C(K, 3) a$, total Stage 1 gates are:
     $$G_{P, 1} = 3 k C(K, 3) a^2 (E_{\mathrm{sum}} - a) = w \cdot C(K, 2) \cdot a \cdot (E_{\mathrm{sum}} - a).$$

2. **Stage 2 (Disjoint 2D bilinear tile XORs, $|x| \ge 2$ and $|y| \ge 2$):**
   For every tile $(u < v, i, j)$ of sizes $(g_1, g_2)$ and every output bit $(d, w_{\mathrm{out}}, o_w)$ ($w$ bits):
   - For every $(x, y) \in [1, e_1] \times [1, e_2]$ with $|y| = 1$ ($y = 2^s$, corresponding to fixed offset $o_y$): wire slot $f_{g_1}(x) e_2 + f_{g_2}(y)$ directly to the Stage 1 wire summing axis $x$ over mask $x$ with fixed $(o_y, o_w)$ ($0$ gates).
   - For every $y \in [1, e_2]$ with $|y| \ge 2$:
     - If $|x| = 1$ ($x = 2^r$, corresponding to fixed offset $o_x$): wire $T[x, y]$ directly to the Stage 1 wire summing axis $y$ over mask $y$ with fixed $(o_x, o_w)$ ($0$ gates).
     - If $|x| \ge 2$: compute $T[x, y] = T[x \oplus \mathrm{lsb}(x), y] \oplus R_{\mathrm{ctz}(x)}[y]$ ($1$ XOR gate), where $R_r[y]$ is the Stage 1 wire summing axis $y$ over mask $y$ with fixed $(o_x(r), o_w)$, and wire $T[x, y]$ to slot $f_{g_1}(x) e_2 + f_{g_2}(y)$.
   - Stage 2 gate count: each tile bit uses $(2^{g_1} - 1 - g_1)(2^{g_2} - 1 - g_2)$ XOR gates; summing over all $(i, j) \in [T]^2$ gives $\sum_{i, j} (2^{g_i} - 1 - g_i)(2^{g_j} - 1 - g_j) = (E_{\mathrm{sum}} - a)^2$, so:
     $$G_{P, 2} = w \cdot C(K, 2) \cdot (E_{\mathrm{sum}} - a)^2.$$

Summing Stages 1 and 2 yields the exact closed form:
$$G_{P, j} = G_{P, 1} + G_{P, 2} = w \cdot C(K, 2) \cdot \bigl(a(E_{\mathrm{sum}} - a) + (E_{\mathrm{sum}} - a)^2\bigr) = w \cdot C(K, 2) \cdot E_{\mathrm{sum}}(E_{\mathrm{sum}} - a) = S_j - w \cdot C(K, 2) \cdot a \cdot E_{\mathrm{sum}}.$$

**Lemma 2 (Global wire uniqueness, zero `NOT`s, and zero-ODC irredundancy of `build_preprocess_s3fr`).** Every gate $g$ in `build_preprocess_s3fr` computes the exact $\mathbb{F}_2$-linear form $\bigoplus_{s \in \mathrm{supp}(g)} X_s$ supported on a unique rectangular subset $A \times B \times C \subseteq [a]^3$ of a single database triple $(d, \{u, v, w\})$ with $|\mathrm{supp}(g)| \ge 2$:
- Every Stage 1 gate has exactly one multi-element axis (size $\ge 2$, contained in a single chunk) and two singleton axes; distinct tuples $(d, \{u, v, w\}, r_{\mathrm{ax}}, c_i, M, o_a, o_b)$ have distinct supports.
- Every Stage 2 gate has exactly two multi-element axes (each of size $\ge 2$, each contained in a single chunk) and one singleton axis; these two multi-element axes uniquely recover $(d, \{u, v\}, w_{\mathrm{out}}, o_w, i, j, x, y)$, so distinct Stage 2 gates have distinct supports, and no Stage 2 gate can share a support with any Stage 1 gate.
Because all $n_0$ database input bits $X_s$ are independent Boolean variables, distinct non-empty supports of size $\ge 2$ yield pairwise distinct, non-negated, non-constant, non-input Boolean functions across the entire `Preprocess` circuit. Moreover, every Stage 1 gate is wired directly to two distinct `DS` output slots (and every Stage 2 gate to one `DS` output slot), so `live == allocated == G_{P, j}` with zero `NOT` gates, zero structural merges, zero duplicate/negated wires, zero ODC gates, and zero Kind-1 stored zeros. Full-database all-wire verification in `costs.py` on `(4, 2, [2, 2], 1)` (`576` gates across all tiles simultaneously) confirms `0` duplicates, negations, constants, or `NOT`s. $\square$

### 3.2 Server Answer: $G_{A, j}$ (`build_answer_s3fr`)

1. **Shared per-chunk preparation `build_x_prep(c, x)` ($K(7 a - 6 T)$ gates, zero `NOT`s):**
   For every block $u \in [K]$ and every chunk $I_i$ of length $g = g_i \ge 3$ ($x = q[u, I_i]$):
   - $\mathrm{nz} = \bigvee_{p=0}^{g-1} x_p$ ($g - 1$ ORs); $\mathrm{all1} = \bigwedge_{p=0}^{g-1} x_p$ ($g - 1$ ANDs); $f(x)_p = x_p \wedge \neg\mathrm{all1}$ (`0b0100`, $g$ gates).
   - Two's-complement low word $\mathrm{neg\_fx} = (-f(x)) \bmod 2^g$ and borrow-out $\mathrm{bor} = \bigvee_{p=0}^{g-1} f(x)_p$: $\mathrm{neg\_fx}[0] = f(x)_0, \mathrm{bor}_1 = f(x)_0$, and for $1 \le p < g$: $\mathrm{neg\_fx}[p] = f(x)_p \oplus \mathrm{bor}_p$, $\mathrm{bor}_{p+1} = f(x)_p \vee \mathrm{bor}_p$ ($2(g - 1)$ gates).
   - High word $\mathrm{high\_sub} = f(x) - \mathrm{bor}$: at $p = 0$, because $f(x)_0 \implies \mathrm{bor}$, the difference $f(x)_0 \oplus \mathrm{bor}$ and borrow-out $\neg f(x)_0 \wedge \mathrm{bor}$ are **identically equal**, so $\mathrm{high\_sub}[0] = \mathrm{hb}_1 = f(x)_0 \oplus \mathrm{bor}$ ($1$ gate, avoiding any duplicate wire!); for $1 \le p < g$: $\mathrm{high\_sub}[p] = f(x)_p \oplus \mathrm{hb}_p$, and for $p < g - 1$: $\mathrm{hb}_{p+1} = \neg f(x)_p \wedge \mathrm{hb}_p$ (`0b0010`) ($2g - 3$ gates).
   - Total per chunk of size $g$: $(3g - 2) + 2(g - 1) + (2g - 2) = 7g - 6$ gates. Summing over all $K$ blocks and $T$ chunks gives $\sum_{u \in [K]} \sum_{i \in [T]} (7 g_i - 6) = K(7 a - 6 T)$ gates.
   - **Key sharing identity:** For ANY $g_2 \ge g$, the $(g + g_2)$-bit integer $\mathrm{base}_x(g_2) := f(x) \cdot (2^{g_2} - 1) = (f(x) \ll g_2) - f(x)$ has low $g$ bits $\mathrm{neg\_fx}$, middle $g_2 - g$ bits all equal to $\mathrm{bor}$ ($0$ gates!), and high $g$ bits $\mathrm{high\_sub}$ — completely reusing the single `build_x_prep` output across all $g_2 \ge g$ with $0$ extra gates!
2. **Per-tile `nz` and offset adder `build_tile_addr(c, base_x, gy, g1)` ($C(K, 2) \sum_{i, j} (3 g_1 + 4 g_2 - 3)$ gates, zero `NOT`s):**
   For each tile $(u < v, i, j)$ with $g_1 = \min(g_i, g_j), g_2 = \max(g_i, g_j)$:
   - $\mathrm{nz} = x_{\mathrm{nz}} \wedge y_{\mathrm{nz}}$ ($1$ gate).
   - Compute $\mathrm{offset} = \mathrm{base}_x + g(y)$ ($g_1 + g_2$ bits; strictly $< e_1 e_2$ because $\mathrm{base}_x \le (e_1 - 1) e_2$ and $g(y) \le e_2 - 1$):
     - $p = 0$: half-adder ($2$ gates).
     - $1 \le p < g_1$: full-adder ($5(g_1 - 1)$ gates).
     - $g_1 \le p < g_2$: because $\mathrm{base}_x[p] = \mathrm{bor}$ and $\mathrm{carry}_p \implies (f(x) \neq 0) \implies \mathrm{bor}$, the full-adder carry simplifies identically to $c_{\mathrm{out}} = (\mathrm{bor} \wedge g(y)_p) \vee \mathrm{carry}_p$ ($4(g_2 - g_1)$ gates, eliminating the ODC gate $\mathrm{carry}_p \wedge (\mathrm{bor} \oplus g(y)_p)$!).
     - $g_2 \le p < g_1 + g_2 - 1$: half-adder ($2(g_1 - 1)$ gates).
     - $p = g_1 + g_2 - 1$: XOR only ($1$ gate; no overflow).
   - Total per tile: $1 + 2 + 5(g_1 - 1) + 4(g_2 - g_1) + 2(g_1 - 1) + 1 = 3 g_1 + 4 g_2 - 3$ gates.
3. **Masking and accumulation ($2 N_{\mathrm{tiles}} w - k m$ gates):**
   Each of the $N_{\mathrm{tiles}}$ read nodes fetches $w$ bits from its disjoint slice `[base(t), base(t) + e_1 e_2)` (guaranteeing $B_j = R_j = N_{\mathrm{tiles}}$ on every execution, Kind-4 compliant). Masking every fetched bit by $\mathrm{nz}$ takes $N_{\mathrm{tiles}} w$ AND gates; XORing all $C(K - 1, 2) T^2$ contributing tiles into each of the $k m$ answer bits takes $N_{\mathrm{tiles}} w - k m$ XOR gates (first tile needs no XOR).

**Lemma 3 (Whole-range exactness, zero `NOT`s, zero merges, and ODC-irredundancy of `build_answer_s3fr`).** Every block $u \in [K]$ acts as $x$ on at least one tile (since $K \ge 4$ guarantees every $u$ has both an even-sum and an odd-sum neighbor $v \neq u$), so every gate of `build_x_prep` is live. Distinct tiles combine distinct unordered chunk pairs $\{(u, i), (v, j)\}$, so zero structural merges occur, giving `live == allocated == GA_closed` identically. No `NOT` gates are created anywhere in `build_answer_s3fr`, and every masking AND / accumulation XOR depends on a unique independent database block wire. Exhaustive ODC scanning + all-wire equality/negation checks inside `costs.py` over all $2^{g_1 + g_2}$ chunk pairs for `(3, 3), (4, 4), (6, 6), (6, 7), (7, 7)` (all 3 headline tile sizes, $28{,}992$ pairs total) confirm **`0` removable gates**, **`0` `NOT` gates**, and **`0` duplicate/negated wires**. $\square$

### 3.3 Query: $G_Q = Q_{\mathrm{idx}}(K, b) + m$ (`build_index_simplex`)

$\mathsf{Query}$ slices the binary index $i$ ($c + 3b + \lceil \log_2 C(K, 3) \rceil$ wires) into $c_{\mathrm{sel}}$ (wired directly to client state $\mathrm{st}$ at $0$ gates) and $(o_3, o_2, o_1, r_{\mathrm{blk}})$, which feeds a deterministic procedure-defined index-to-vector subcircuit `build_index_simplex(K, b)` (exact gate count $Q_{\mathrm{idx}}(K, b)$), followed by a closed-form coin-masking layer of $m = K \cdot 2^b$ XOR gates.

- **Deterministic subcircuit `build_index_simplex(K, b)` (no coin inputs):** Built using ONLY verbatim exempt `checkers/reference_circuits.py` `Circuit`, $E$ (`add_constant`), and $M$ (`build_mux_tree`), our balanced half-split range-aware 1-hot decoder `build_onehot(c, x, a)`, and elementary 2-input gates:

1. **Part A: Thermometer block-triple unranking ($r_{\mathrm{blk}} \mapsto (f_1, f_2, f_3)$):**
   - *Largest block $w^* \in \{2, \dots, K - 1\}$ and residual $r_2 = r_{\mathrm{blk}} - C(w^*, 3) \in [0, C(K - 1, 2))$:*
     For each $w = 3, \dots, K - 1$, invoke $E(2^{w_{\mathrm{blk}}}, C(w, 3))$ on $r_{\mathrm{blk}}$ ($w_{\mathrm{blk}} = \lceil \log_2 C(K, 3) \rceil$) to obtain $(\mathrm{diff}_{3, w}, \mathrm{ge}_{3, w})$ with $\mathrm{ge}_{3, w} = [r_{\mathrm{blk}} \ge C(w, 3)]$. Because $0 = C(2, 3) < C(3, 3) < \dots < C(K - 1, 3) < C(K, 3)$, the bits $\mathrm{ge}_{3, w}$ form a monotone thermometer code: $\mathrm{ge}_{3, w} = 1$ iff $w \le w^*$. Thus the 1-hot indicators $f_3[w] = [w^* = w]$ are exact:
     $$f_3[2] = \neg \mathrm{ge}_{3, 3},\qquad f_3[w] = \mathrm{ge}_{3, w} \wedge \neg \mathrm{ge}_{3, w + 1}\;\;(3 \le w \le K - 2),\qquad f_3[K - 1] = \mathrm{ge}_{3, K - 1}.$$
     Initializing $r_2 = r_{\mathrm{blk}}[:w_{r_2}]$ ($w_{r_2} = \lceil \log_2 C(K - 1, 2) \rceil$) and sequentially applying $M(2, w_{r_2})$ with selector $\mathrm{ge}_{3, w}$ on $(r_2, \mathrm{diff}_{3, w}[:w_{r_2}])$ for $w = 3, \dots, K - 1$ overwrites $r_2$ for all $w \le w^*$ and leaves it unchanged for all $w > w^*$; hence after $w = K - 1$, $r_2 = \mathrm{diff}_{3, w^*}[:w_{r_2}] = r_{\mathrm{blk}} - C(w^*, 3) \in [0, C(w^*, 2)) \subseteq [0, C(K - 1, 2))$ identically (for $w^* = 2$, all $\mathrm{ge}_{3, w} = 0$ and $r_2 = r_{\mathrm{blk}} \in [0, C(2, 2)) = \{0\}$).
   - *Middle block $v^* \in \{1, \dots, K - 2\}$ and smallest block $u^* = r_2 - C(v^*, 2) \in [0, K - 2)$:*
     Identically, for $v = 2, \dots, K - 2$, invoke $E(2^{w_{r_2}}, C(v, 2))$ on $r_2$ to obtain $(\mathrm{diff}_{2, v}, \mathrm{ge}_{2, v})$ with $\mathrm{ge}_{2, v} = [r_2 \ge C(v, 2)] = [v \le v^*]$, forming exact 1-hot $f_2[1] = \neg \mathrm{ge}_{2, 2}$, $f_2[v] = \mathrm{ge}_{2, v} \wedge \neg \mathrm{ge}_{2, v + 1}$ ($2 \le v \le K - 3$), $f_2[K - 2] = \mathrm{ge}_{2, K - 2}$. Initializing $u_{\mathrm{vec}} = r_2[:w_u]$ ($w_u = \lceil \log_2(K - 2) \rceil$) and sequentially applying $M(2, w_u)$ with selector $\mathrm{ge}_{2, v}$ on $(u_{\mathrm{vec}}, \mathrm{diff}_{2, v}[:w_u])$ for $v = 2, \dots, K - 2$ yields $u_{\mathrm{vec}} = r_2 - C(v^*, 2) = u^* \in [0, v^*) \subseteq [0, K - 2)$ identically.
   - *Smallest block 1-hot $f_1[0..K - 3]$:* Call `build_onehot(c, u_vec, K - 2)`. For any integer $a' \ge 2$, `build_onehot(c, x, a')` handles base cases $a' \in \{2, 3, 4\}$ directly ($0, 1, 4$ gates using literals without `NOT` gates), and for $a' \ge 5$ splits $b' = \lceil \log_2 a' \rceil$ at $b_1 = \lfloor b' / 2 \rfloor$, $s_1 = 2^{b_1}$, $q = \lceil a' / s_1 \rceil$, $r = a' - (q - 1) s_1$, decodes $L = \texttt{build\_onehot}(x[:b_1], s_1)$ and $H = \texttt{build\_onehot}(x[b_1:b'], q)$, and forms $H[u] \wedge L[v']$ for $0 \le u < q - 1, v' \in [s_1]$ plus either $H[q - 1]$ (if $r = 1$) or $H[q - 1] \wedge L[v']$ for $v' \in [r]$ (if $r \ge 2$). By induction on $a'$, `build_onehot` is exact and 0-ODC on $[0, a')$ with zero `NOT` gates.

2. **Part B: Per-block offset selection, gated balanced 1-hot expansion, and coin masking:**
   Split $b = b_L + b_H$ with $b_L = \lfloor b / 2 \rfloor \ge 1$, $b_H = b - b_L \ge 1$, $s_L = 2^{b_L}$, $s_H = 2^{b_H}$. For each block $t \in [K]$:
   - Select the active offset $o_t \in \{0, 1\}^b$ and activity bit $\mathrm{act}_t = \mathbf{1}[t \in \{u^*, v^*, w^*\}]$ using only the roles possible at block $t$:
     - $t = 0$: $o_0 = o_1$, $\mathrm{act}_0 = f_1[0]$.
     - $t = 1$: $o_1' = M(2, b)(f_2[1], o_1, o_2)$, $\mathrm{act}_1 = f_1[1] \vee f_2[1]$.
     - $2 \le t \le K - 3$: $o_{12} = M(2, b)(f_2[t], o_1, o_2)$, $o_t = M(2, b)(f_3[t], o_{12}, o_3)$, $\mathrm{act}_t = (f_1[t] \vee f_2[t]) \vee f_3[t]$.
     - $t = K - 2$: $o_{K - 2} = M(2, b)(f_3[K - 2], o_2, o_3)$, $\mathrm{act}_{K - 2} = f_2[K - 2] \vee f_3[K - 2]$.
     - $t = K - 1$: $o_{K - 1} = o_3$, $\mathrm{act}_{K - 1} = f_3[K - 1]$.
     (Whenever a literal selector has polarity $\mathrm{neg} = 1$, $M(2, b)$ swaps its two vector arguments instead of emitting a `NOT` gate.)
   - Decode $L_t = \texttt{build\_onehot}(o_t[:b_L], s_L)$ and $H_t = \texttt{build\_onehot}(o_t[b_L:], s_H)$, gate $H_{g, t}[u] = \mathrm{act}_t \wedge H_t[u]$ for $u \in [s_H]$, and emit $v[t a + u s_L + v'] = H_{g, t}[u] \wedge L_t[v']$ for all $(u, v') \in [s_H] \times [s_L]$ (absorbing any $\mathrm{neg} = 1$ literal into a single 2-input gate).

- **Closed-form coin-masking layer ($+ m$ XOR gates):** Output $q^{(1)} = z$ (pure wiring, $0$ gates) and $q^{(2)}[p] = z[p] \oplus v[p]$ for each $p \in [m]$ ($m = K \cdot 2^b$ XOR gates). Because each XOR gate consumes a distinct independent coin input wire $z[p]$ that appears nowhere inside `build_index_simplex` or in any other XOR gate, all $m$ XOR gates are pairwise distinct, cannot structurally merge with `build_index_simplex`, lie in the live cone of $q^{(2)}$, and are individually irredundant (flipping $z[p]$ flips $q^{(2)}[p]$). Hence $G_Q = Q_{\mathrm{idx}}(K, b) + m$ identically. At $(K, b) = (66, 8)$, $Q_{\mathrm{idx}}(66, 8) = 29{,}128$, so $G_Q = 29{,}128 + 16{,}896 = 46{,}024$ gates.

**Lemma 4 (Whole-range correctness and Kind-3 irredundancy of `build_index_simplex`, all $K \ge 4, b \ge 2$).** Part A computes exact $(f_1, f_2, f_3)$ by the thermometer identity above; since $u^* < v^* < w^*$, at most one of $f_1[t], f_2[t], f_3[t]$ is $1$ for every block $t$, so $o_t$ equals the exact offset ($o_1, o_2,$ or $o_3$) whenever $\mathrm{act}_t = 1$, and $v[t a + s] = \mathrm{act}_t \wedge [o_t = s]$ is exact for all $t \in [K], s \in [a]$. Every non-exempt gate is irredundant: every $f_3[w] = \mathrm{ge}_{3, w} \wedge \neg \mathrm{ge}_{3, w + 1}$ ($3 \le w \le K - 2$) takes values $(0, 1, 0)$ at $w^* = 2, w, K - 1$ (and symmetrically for $f_2[v]$); `build_onehot` is inductively 0-ODC; every block $t$ has both $\mathrm{act}_t = 0$ and $\mathrm{act}_t = 1$ across valid triples (since $K \ge 4$) with $o_t$ ranging over all $[0, 2^b)$ independently when $\mathrm{act}_t = 1$. Exhaustive functional verification in `costs.py` across all $65{,}088$ valid indices of 8 small cases `[(4,2)..(12,2), (4,3), (5,4)]` (`20/20` branches covered) and exhaustive non-exempt ODC scan of `(6, 2)` ($1{,}280$ inputs) confirm **`0` removable gates**. $\square$

### 3.4 Reconstruction: $G_R = 3 k m - k + 3(k - 1)$ (`build_reconstruct_s3fr`)

For each copy $d \in [k]$: compute $A^{(1)}[d, p] \oplus A^{(2)}[d, p]$ ($m$ XORs), mask by $v[p]$ ($m$ ANDs), and XOR all $m$ terms ($m - 1$ XORs), totaling $3m - 1$ gates per copy. Select copy $c_{\mathrm{sel}}$ from $(s_0, \dots, s_{k - 1})$ via reference multiplexer tree $M(k, 1)$ ($3(k - 1)$ gates). Total: $k(3m - 1) + 3(k - 1) = 3 k m - k + 3(k - 1)$ gates (for $k = 2$: $6m + 1$ gates). Zero `NOT` gates, zero merges, zero dead gates, and zero-exemption ODC audit on `(4, 2, 2)` confirms **`0` removable gates**.

---

## 4. Exact Evaluation at $n = 10^{12}$ (Headline `s3frK66b8c2`, `pad`)

Instantiating the theorem at $K = 66, b = 8$ ($a = 256, m = 16{,}896$), $k = 2$ ($c = 1$), and $P = (7^{16}, 6^{24})$ ($T = 40$, $\sum P = 16 \cdot 7 + 24 \cdot 6 = 256$, $k(K - 2) a = 2 \cdot 64 \cdot 256 = 32{,}768 = w$):
- $C(66, 2) = 2{,}145$, $C(66, 3) = 45{,}760$, $n_0 = 2 \cdot 45{,}760 \cdot 256^3 = 1{,}535{,}450{,}808{,}320 \ge 10^{12}$ (`pad` conversion).
- $E_{\mathrm{sum}} = 16 \cdot 127 + 24 \cdot 63 = 3{,}544$, $E_{\mathrm{pair}} = 3{,}544^2 = 12{,}559{,}936$, $N_{\mathrm{blk}} = 2{,}145 \cdot 12{,}559{,}936 = 26{,}941{,}062{,}720$.
- **$S_j = 32{,}768 \cdot 26{,}941{,}062{,}720 = 882{,}804{,}743{,}208{,}960 \approx 882.80\, n \le 1000\, n$**.
- $N_{\mathrm{tiles}} = 2{,}145 \cdot 40^2 = 3{,}432{,}000 = R_j = B_j$; $U_j = 32{,}768 \cdot 3{,}432{,}000 = 112{,}459{,}776{,}000$.
- $G_{\mathrm{prep}} = 66 \cdot (7 \cdot 256 - 6 \cdot 40) = 102{,}432$; per-pair address sum $= 16^2 \cdot 46 + 2 \cdot 16 \cdot 24 \cdot 43 + 24^2 \cdot 39 = 67{,}264$, so $G_{\mathrm{addr}} = 2{,}145 \cdot 67{,}264 = 144{,}281{,}280$; $G_{\mathrm{acc}} = 2 \cdot 3{,}432{,}000 \cdot 32{,}768 - 2 \cdot 16{,}896 = 224{,}919{,}518{,}208$; total $G_{A, j} = 225{,}063{,}901{,}920$.
- **$W = 112{,}459{,}776{,}000 + 225{,}063{,}901{,}920 = 337{,}523{,}677{,}920$** ($14.82\times$ lower than `s3K72b8`).
- **$C = 16{,}896 + 33{,}792 = 50{,}688$** bits.
- **$L = 46{,}024 + 101{,}377 = 147{,}401$** gates.
- $G_{P, j} = 32{,}768 \cdot 2{,}145 \cdot 3{,}544 \cdot (3{,}544 - 256) = 819{,}035{,}551{,}825{,}920$; **$P = S_j + G_{P, j} = 1{,}701{,}840{,}295{,}034{,}880$**.
- Product records: **$W \cdot C = 1.7108 \times 10^{16}$** ($10.78\times$ better than `s3K72b8`'s $1.8445 \times 10^{17}$) and **$W \cdot L = 4.9751 \times 10^{16}$** ($10.64\times$ better than `s3K72b8`'s $5.2923 \times 10^{17}$).

---

## 5. Verification (`rules.md` §8.5)

`costs.py` (`{"mode": "small_case_test", "k": 12}`) runs in ~1.8 s (`checked = 65,394`, `passed = true`, `branches_covered = true`, `20/20` branches covered) and verifies:
1. **100% exhaustive evaluation** of `build_index_simplex(K, b)` on every valid index $i \in [0, C(K, 3) \cdot 2^{3b})$ across all 8 small cases `[(4,2), (5,2), (6,2), (7,2), (8,2), (12,2), (4,3), (5,4)]` ($65{,}088$ indices), plus 256 boundary/random spot-checks of headline `(66, 8)` and exhaustive non-exempt ODC scan of `(6, 2)` ($1{,}280$ inputs -> `0` removable).
2. **Full-database deduplicated `Preprocess` all-wire uniqueness audit** on `build_preprocess_s3fr(4, 2, [2, 2], 1)` (`576` gates across all tiles together: `live == alloc == GP_closed`, `0` `NOT`s, `0` duplicate/negated/constant wires).
3. **100% exhaustive ODC, zero-`NOT`, and zero-all-wire-duplicate/negation audit** of `build_x_prep + build_tile_addr` across all $2^{g_1 + g_2}$ inputs for `(3, 3), (4, 4), (6, 6), (6, 7), (7, 7)` (all 3 headline tile sizes, $28{,}992$ pairs total -> `0` removable).
4. **Full end-to-end PIR retrieval** on built `Preprocess + Query + Answer + Reconstruct` circuits across `(4, 3, [4, 4], 2)` and `(4, 3, [3, 5], 1)` (asserting `live == alloc == closed` for all three circuits `Preprocess`, `Answer`, and `Reconstruct` and exact retrieval against `DS` generated by evaluating the built `Preprocess` circuit), plus zero-exemption ODC scan of `build_reconstruct_s3fr(4, 2, 2)` (`0` removable).

---

## 6. Relation to Published Work

- **Prior work.** Builds on the 2-server degree-3 polynomial PIR framework (Woodruff–Yekhanin 2005; Beimel–Ishai–Kushilevitz–Orlov 2012), the Method of Four Russians (Arlazarov–Dinic–Kronrod–Faradzev 1970), and our accepted Power-of-2 Block 3-Simplex PIR construction (`b54cc46c-a4f9-4d41-aa36-a7eb6c3eae03`).
- **What is new here.** (1) **4 KiB-aligned multi-copy bilinear Four-Russians tiling** ($k(K - 2) 2^b = w = 32768$ exactly, $100\%$ block utilization, zero sub-block MUX, zero padding, disjoint tile bases giving $B_j = R_j$); (2) **deduplicated 2-stage global subset-XOR preprocessing** ($G_P = w C(K, 2) E_{\mathrm{sum}}(E_{\mathrm{sum}} - a)$, sharing every 1D axis-chunk XOR across both tiles that use it, saving $59.16 \times 10^{12}$ gates over per-tile preprocessing with globally unique wires); (3) zero-`NOT`, zero-ODC, zero-duplicate shared chunk preparation (`build_x_prep`, $7g - 6$ gates reusing $\mathrm{base}_x$ across all $g_2 \ge g$) and carry-simplified offset adder (`build_tile_addr`, $3g_1 + 4g_2 - 4$ gates); cutting **$W$ by $14.82\times$**, **$W \cdot C$ by $10.78\times$**, and **$W \cdot L$ by $10.64\times$** over `s3K72b8`.
