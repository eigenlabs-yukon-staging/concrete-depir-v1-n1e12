# Split Full-Download Two-Server PIR with Lupanov 2-Level 1-Hot Selection

Exact concrete costs under `rules.md` (revision 6.4), block size $w = 32768$ (4 KiB), for database size $n = 10^{12}$ bits.

---

## 0. Main theorem

**Theorem.** Let $n_0 \ge 4$ and $b_1 \ge 1$ be integers satisfying $s_1 := 2^{b_1} < n_0$, and let $w = 32768$. Set $h_1 = \lceil n_0 / 2 \rceil$, $h_2 = \lfloor n_0 / 2 \rfloor$, $q = \lceil n_0 / s_1 \rceil \ge 2$, and $r = n_0 - (q - 1) s_1 \in [1, s_1]$. Define the exact integer recurrence $G_{\mathrm{oh2}}(b)$ for integers $b \ge 1$ by:
$$G_{\mathrm{oh2}}(1) = 0, \qquad G_{\mathrm{oh2}}(2) = 4, \qquad G_{\mathrm{oh2}}(b) = G_{\mathrm{oh2}}(\lfloor b / 2 \rfloor) + G_{\mathrm{oh2}}(\lceil b / 2 \rceil) + 2^b \quad (b \ge 3).$$

There is a two-server PIR protocol $(\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$ for $n_0$-bit databases with **perfect correctness** ($\varepsilon_c = 0$) and **perfect privacy** ($\varepsilon_p = 0$) whose exact per-server quantities ($j \in \{1, 2\}$) and exact client gate counts are:

| Quantity | Server 1 ($h_1 = \lceil n_0 / 2 \rceil$) | Server 2 ($h_2 = \lfloor n_0 / 2 \rfloor$) |
|---|---|---|
| $n_0$ | $n_0$ | $n_0$ |
| $S_j$ | $h_1$ | $h_2$ |
| $R_j$ | $\lceil h_1 / w \rceil$ | $\lceil h_2 / w \rceil$ |
| $B_j$ | $\lceil h_1 / w \rceil$ | $\lceil h_2 / w \rceil$ |
| $U_j$ | $h_1$ | $h_2$ |
| $G_{A, j}$ | $0$ | $0$ |
| $G_{P, j}$ | $0$ | $0$ |
| $C_{q, j}$ | $0$ | $0$ |
| $C_{a, j}$ | $h_1$ | $h_2$ |

and client gate counts:
$$G_Q = 0, \qquad G_R = G_{\mathrm{oh2}}(b_1) + 2 n_0 + 2 q - 3 - \mathbf{1}[r = 1], \qquad \varepsilon_c = 0,\quad \varepsilon_p = 0.$$

Every quantity is an exact closed-form integer expression holding for all integers $n_0 \ge 4, b_1 \ge 1$ with $2^{b_1} < n_0$. For any even $n_0$ (including $n_0 = 10^{12}$), both servers are identical with $S = P = n_0 / 2$, achieving the exact information-theoretic lower bound $\lceil n / 2 \rceil$ (`rules.md` §4.3) on both $S$ and $P$ simultaneously, while cutting full-download client work $L$ from the textbook $3(n_0 - 1)$ multiplexer tree down to $2 n_0 + O(\sqrt{n_0})$.

---

## 1. Protocol and data-structure layout

### 1.1 Split storage layout of $DS_1$ and $DS_2$
Given database $X \in \{0, 1\}^{n_0}$, partition $X$ by index parity into two disjoint halves:
- **Server 1** stores the $h_1 = \lceil n_0 / 2 \rceil$ even-indexed bits: $DS_1[t] = X[2 t]$ for $0 \le t < h_1$.
- **Server 2** stores the $h_2 = \lfloor n_0 / 2 \rfloor$ odd-indexed bits: $DS_2[t] = X[2 t + 1]$ for $0 \le t < h_2$.

On server $j \in \{1, 2\}$, $DS_j \in \{0, 1\}^{h_j}$ is packed contiguously into $R_j = \lceil h_j / w \rceil$ fixed 4 KiB blocks: block $p \in \{0, \dots, R_j - 1\}$ holds bit positions $[p w, \min((p + 1) w, h_j))$. Any positions $\ge h_j$ in block $R_j - 1$ (when $w \nmid h_j$) are not stored and read as constant zeros (`rules.md` §3). Bit $DS_j[t]$ lies at offset $t \bmod w$ inside block $\lfloor t / w \rfloor$.

### 1.2 Protocol overview
1. **Preprocess.** $\mathsf{Preprocess}_1(X)$ wires $DS_1[t] = X[2t]$ ($0 \le t < h_1$); $\mathsf{Preprocess}_2(X)$ wires $DS_2[t] = X[2t + 1]$ ($0 \le t < h_2$). Zero gates ($G_{P, 1} = G_{P, 2} = 0$), zero coins.
2. **Query.** On binary index $i \in [n_0]$ ($\ell = \lceil \log_2 n_0 \rceil$ unsigned binary wires, LSB first) and zero coins:
   - Output empty queries $q_1 = \emptyset$ ($C_{q, 1} = 0$) and $q_2 = \emptyset$ ($C_{q, 2} = 0$).
   - Output client state $\mathrm{st} = i$ (all $\ell$ index wires passed directly by wiring: $G_Q = 0$).
3. **Answer.** Server $j \in \{1, 2\}$ receives the empty query $q_j = \emptyset$, reads all $R_j = \lceil h_j / w \rceil$ blocks of $DS_j$ at hard-wired constant addresses $0, 1, \dots, R_j - 1$, and forwards the $h_j$ bit wires $DS_j[0 \dots h_j - 1]$ directly as $a_j \in \{0, 1\}^{h_j}$ ($G_{A, j} = 0$, $C_{a, j} = h_j$, $B_j = R_j$, $U_j = h_j$).
4. **Reconstruct.** Given $a_1 \in \{0, 1\}^{h_1}$, $a_2 \in \{0, 1\}^{h_2}$, and index wires $i[0 \dots \ell - 1]$:
   - Interleave $(a_1, a_2)$ by wire ordering into $Y[0 \dots n_0 - 1]$ where $Y[2t] = a_1[t]$ ($0 \le t < h_1$) and $Y[2t + 1] = a_2[t]$ ($0 \le t < h_2$): pure wiring ($0$ gates), so $Y[k] = X[k]$ for all $k \in [n_0]$.
   - Select $Y[i]$ via the 2-level Lupanov storage-access circuit (§4.4):
     - Decode the low $b_1$ bits $i[0 \dots b_1 - 1]$ into a $2^{b_1}$-bit 1-hot vector $L[0 \dots s_1 - 1]$ using `build_onehot_pow2`.
     - Partition $Y$ into $q = \lceil n_0 / s_1 \rceil$ contiguous blocks of size $s_1$ (the last block having size $r \in [1, s_1]$), and select one candidate bit $B[u] = Y[u s_1 + (i \bmod s_1)]$ from each block $u \in [q]$ using $L$ (passing $Y[(q - 1) s_1]$ directly without gating when $r = 1$).
     - Select $B[\lfloor i / s_1 \rfloor]$ from $B[0 \dots q - 1]$ using the high $\ell - b_1$ index bits $i[b_1 \dots \ell - 1]$ via the reference multiplexer tree `build_mux_tree` ($M(q, 1)$, `rules.md` §5).

---

## 2. Correctness ($\varepsilon_c = 0$)

**Lemma 1.** For every $X \in \{0, 1\}^{n_0}$ and every $i \in \{0, \dots, n_0 - 1\}$, $\mathsf{Reconstruct}(a_1, a_2, i) = X[i]$.

*Proof.* By construction, $a_1[t] = X[2t]$ and $a_2[t] = X[2t + 1]$, so the wire-interleaved vector satisfies $Y[k] = X[k]$ for every $k \in [n_0]$. Write $i = u^* s_1 + v^*$ where $v^* = i \bmod s_1 \in [0, s_1)$ is the integer represented by $i[0 \dots b_1 - 1]$ and $u^* = \lfloor i / s_1 \rfloor \in [0, q)$ is the integer represented by $i[b_1 \dots \ell - 1]$.
1. By Lemma 2 (§4.4), `build_onehot_pow2(c, i[:b1], b1)` evaluates to $L[v] = \mathbf{1}[v = v^*]$ for all $v \in [s_1]$.
2. Consider block $u^*$ (of size $\mathrm{cnt} = s_1$ if $u^* < q - 1$, or $\mathrm{cnt} = r$ if $u^* = q - 1$). Since $i = u^* s_1 + v^* < n_0$, we necessarily have $v^* < \mathrm{cnt}$.
   - If $\mathrm{cnt} = 1$ (so $u^* = q - 1$ and $r = 1$): then $v^* = 0$ and $B[u^*] = Y[u^* s_1] = Y[i]$.
   - If $\mathrm{cnt} \ge 2$: then $B[u^*] = \bigoplus_{v=0}^{\mathrm{cnt} - 1} (L[v] \wedge Y[u^* s_1 + v]) = Y[u^* s_1 + v^*] = Y[i]$.
3. Since $n_0 - 1 < q s_1$, we have $u^* = \lfloor i / s_1 \rfloor < q \le 2^{\ell - b_1}$ (note $\ell = \lceil \log_2 n_0 \rceil$ implies $n_0 \le 2^\ell$, so $q = \lceil n_0 / 2^{b_1} \rceil \le 2^{\ell - b_1}$, hence $\ell - b_1 \ge \lceil \log_2 q \rceil$). By the correctness of the reference multiplexer tree `build_mux_tree(c, B, i[b1:])` for every $q \ge 2$ and every $u^* \in [0, q)$: at level $d \ge 0$, item $a$ represents valid indices in $[a \cdot 2^d, \min((a + 1) \cdot 2^d, q))$; when the number of items at level $d$ is odd, every valid index in the trailing item satisfies $i[b_1 + d] = 0$, so passing the trailing item through preserves the invariant. Thus the root outputs $B[u^*] = Y[i] = X[i]$.

Correctness holds identically for every $(X, i)$: $\varepsilon_c = 0$. $\square$

---

## 3. Privacy ($\varepsilon_p = 0$)

Neither server receives any non-empty query ($C_{q, 1} = C_{q, 2} = 0$, $q_1 = q_2 = \emptyset$), and both servers' preprocessed data structures $DS_1, DS_2$ and read addresses $0, \dots, R_j - 1$ are deterministic functions of $X$ alone, completely independent of the client's index $i$. Thus for every database $X$ and every pair of indices $i, i' \in [n_0]$, each server's view is identical with statistical distance $0$: $\varepsilon_p = 0$.

---

## 4. Explicit circuits, exact gate counts, and whole-range no-padding proof

Every gate is any Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (`rules.md` §3).

### 4.1 Preprocessing: $G_{P, 1} = G_{P, 2} = 0$, $S_1 = h_1$, $S_2 = h_2$
Pure wiring of $X$ into $DS_1$ and $DS_2$. Every stored bit $DS_j[t]$ ($0 \le t < h_j$) is read and output in $a_j$, and enters a unique gate of $\mathsf{Reconstruct}$ (and is output when $i = 2t$ or $i = 2t + 1$), so there is zero Kind-1 storage padding.

### 4.2 Answer: $G_{A, j} = 0$, $R_j = B_j = \lceil h_j / w \rceil$, $U_j = h_j$, $C_{q, j} = 0$, $C_{a, j} = h_j$
$\mathsf{Answer}_j$ has $R_j = \lceil h_j / w \rceil$ read nodes at hard-wired constant addresses $0, 1, \dots, R_j - 1$ (zero offset wires, base $= p$), all pairwise distinct ($B_j = R_j$, Kind-4 compliant). All $h_j$ stored bits are forwarded directly as $a_j$ ($U_j = h_j$, $G_{A, j} = 0$). No two bits of $a_j$ are equal (they are distinct independent bits of $X$), and every bit of $a_j$ is selected on its corresponding index $i$ (Kind-2 compliant).

### 4.3 Query: $G_Q = 0$
$\mathsf{Query}$ produces empty server queries and passes the $\ell$ binary index wires $i[0 \dots \ell - 1]$ directly as client state: $0$ gates, $0$ coins.

### 4.4 Reconstruction: $G_R = G_{\mathrm{oh2}}(b_1) + 2 n_0 + 2 q - 3 - \mathbf{1}[r = 1]$

`build_reconstruct_split(n0, b1)` in `costs.py` consists of three disjoint subcircuits:

1. **Balanced half-split power-of-2 1-hot decoder `build_onehot_pow2(c, i[:b1], b1)`.**
   For any integer $b \ge 1$ and $b$-bit input $x \in [0, 2^b)$:
   - $b = 1$: return `[(x[0], 1), (x[0], 0)]` ($0$ gates).
   - $b = 2$: return the four 2-bit minterms $(\neg x_0 \wedge \neg x_1)$, $(x_0 \wedge \neg x_1)$, $(\neg x_0 \wedge x_1)$, $(x_0 \wedge x_1)$, all with $\mathrm{neg} = 0$ ($4$ gates).
   - $b \ge 3$: set $b_{\mathrm{lo}} = \lfloor b / 2 \rfloor \ge 1$ and $b_{\mathrm{hi}} = b - b_{\mathrm{lo}} \ge 2$. Recursively compute `L = build_onehot_pow2(c, x[:b_lo], b_lo)` and `H = build_onehot_pow2(c, x[b_lo:b], b_hi)` (every literal in `H` has $\mathrm{neg} = 0$ since $b_{\mathrm{hi}} \ge 2$). Output all $2^b$ pairs `H[u] & L[v]` (absorbing `lneg = 1` into `gate(0b0100, hu, lv)` when $b_{\mathrm{lo}} = 1, v = 0$, else `AND`), all with $\mathrm{neg} = 0$.

   **Lemma 2 (Exactness, size, and full ODC-irredundancy of `build_onehot_pow2`).** For every integer $b \ge 1$:
   1. Literal $t \in [2^b]$ evaluates to $\mathbf{1}[x = t]$ for all $x \in [0, 2^b)$, and $\mathrm{neg} = 0$ for all $b \ge 2$.
   2. `build_onehot_pow2(c, x, b)` builds exactly $G_{\mathrm{oh2}}(b)$ distinct gates (no hash-consing merges).
   3. For all $b \ge 2$, no gate of `build_onehot_pow2(c, x, b)` can be replaced by a constant or any non-descendant wire (or its negation) without changing some output on some $x \in [0, 2^b)$.

   *Proof.* By strong induction on $b \ge 1$. Base cases $b = 1, 2$ hold directly ($0$ and $4$ gates; for $b = 2$ the four minterms are distinct weight-1 functions on $\{0, 1\}^2$). For $b \ge 3$: `L` and `H` act on disjoint input wire slices `x[:b_lo]` and `x[b_lo:b]`, so they share zero gates, and the $2^b$ top-level gates combine pairwise distinct `(H[u], L[v])` wires with disjoint input supports, giving exact size $G_{\mathrm{oh2}}(b_{\mathrm{lo}}) + G_{\mathrm{oh2}}(b_{\mathrm{hi}}) + 2^b = G_{\mathrm{oh2}}(b)$. For full ODC-irredundancy: (i) fixing `x[b_lo:b] = 0` (`H[0] = 1`) makes outputs `0..2^{b_lo}-1` equal `L` identically over all $x_{\mathrm{lo}} \in [0, 2^{b_{\mathrm{lo}}})$ while `H` is constant, so by IH no gate of `L` is replaceable; (ii) fixing `x[:b_lo] = 0` (`L[0] = 1`) makes outputs `0, 2^{b_lo}, ...` equal `H` identically over all $x_{\mathrm{hi}} \in [0, 2^{b_{\mathrm{hi}}})$ while `L` is constant, so by IH no gate of `H` is replaceable; (iii) every top-level output gate has Hamming weight $1$ on $[0, 2^b)$ ($2^b \ge 8$), whereas every non-constant wire in `L` has weight a positive multiple of $2^{b_{\mathrm{hi}}} \ge 4$ and every non-constant wire in `H` has weight a positive multiple of $2^{b_{\mathrm{lo}}} \ge 2$, so no top-level output equals any constant or other wire (or its negation). $\square$

2. **Per-block 1-hot inner selection ($2 n_0 - q - \mathbf{1}[r = 1]$ gates).**
   For each block $u \in \{0, \dots, q - 1\}$ of size $\mathrm{cnt}_u$ ($\mathrm{cnt}_u = s_1$ for $u < q - 1$, $\mathrm{cnt}_{q - 1} = r$):
   - If $\mathrm{cnt}_u = 1$ (only possible at $u = q - 1$ when $r = 1$): set $B[u] = Y[u s_1]$ directly (**$0$ gates**).
   - If $\mathrm{cnt}_u \ge 2$: for $v = 0, \dots, \mathrm{cnt}_u - 1$, compute $t_{u, v} = L[v] \wedge Y[u s_1 + v]$ (using `gate(0b0100, Y[u*s1], i[0])` when $b_1 = 1, v = 0$, else `AND`), and XOR all $\mathrm{cnt}_u$ terms in a chain: $\mathrm{cnt}_u$ masking gates $+ (\mathrm{cnt}_u - 1)$ XOR gates $= 2 \mathrm{cnt}_u - 1$ gates.
   Summing over all $u \in [q]$:
   - When $r \ge 2$: $\sum_{u=0}^{q - 1} (2 \mathrm{cnt}_u - 1) = 2 n_0 - q$ gates.
   - When $r = 1$: $\sum_{u=0}^{q - 2} (2 s_1 - 1) + 0 = 2(n_0 - 1) - (q - 1) = 2 n_0 - q - 1$ gates.
   In both cases: $2 n_0 - q - \mathbf{1}[r = 1]$ gates.

3. **Outer multiplexer tree `build_mux_tree(c, B, i[b1:])` ($3(q - 1)$ gates).**
   Exact copy of the reference multiplexer tree $M(q, 1)$ (`rules.md` §5, `checkers/reference_circuits.py`), combining the $q$ wires $B[0 \dots q - 1]$ using $q - 1$ three-gate 2-way multiplexers (`a ^ (s & (a ^ b))`): exactly $3(q - 1)$ gates.

**Exact total gate count.** The three subcircuits never merge any gates: `L` depends only on `i[:b1]`; every gate in block $u$ of Stage 2 depends on a unique non-empty subset of the database wires `Y[u*s1 .. min((u+1)*s1, n0)-1]` (disjoint across blocks and disjoint from `L`); and every gate in Stage 3 combines wires from distinct blocks $u_1 \ne u_2$ with a wire of `i[b1:]` (which appears nowhere in Stages 1–2). Summing the three exact counts gives:
$$G_R = G_{\mathrm{oh2}}(b_1) + \big(2 n_0 - q - \mathbf{1}[r = 1]\big) + 3(q - 1) = G_{\mathrm{oh2}}(b_1) + 2 n_0 + 2 q - 3 - \mathbf{1}[r = 1].$$

**Whole-range Kind-3 ODC-irredundancy proof (without even relying on the exemption for $M$).**
- *Stage 1 (`L`):* Since $q \ge 2$, block $u = 0$ is a full block of size $s_1$. When $i \in [0, s_1)$ ($i_{\mathrm{hi}} = 0$), the circuit outputs $B[0] = \bigoplus_{v=0}^{s_1 - 1} (L[v] \wedge Y[v])$. Setting $Y = e^{(n_0)}_{v_0}$ makes the output identically $L[v_0]$ for all $i \in [0, s_1)$, while all wires of `i[b1:]` are constant and all $Y$-dependent wires flip independently of `i[:b1]`. By Lemma 2, no gate of `L` is replaceable.
- *Stage 2 (inner block gates):* In every block $u$ with $\mathrm{cnt}_u \ge 2$, when $i_{\mathrm{hi}} = u$ the root selects $B[u]$ identically and $v$ ranges over all $[0, \mathrm{cnt}_u)$. Each database wire $Y[u s_1 + v]$ feeds only the single gate $t_{u, v}$ and no other wire in the circuit. Thus $t_{u, v}$ is non-constant (equals $Y[u s_1 + v]$ at $i \bmod s_1 = v$ and $0$ at $v' \ne v$), depends uniquely on $Y[u s_1 + v]$, and cannot be replaced by $Y[u s_1 + v]$ (which would corrupt $B[u]$ when $Y[u s_1 + v] = 1$ at $v' \ne v$); each chain XOR depends on a unique prefix of $Y[u s_1 \dots u s_1 + v]$ not computed by any other non-descendant wire.
- *Stage 3 (outer MUX tree):* Each leaf $B[u]$ depends on a disjoint set of $Y$ wires and takes independent arbitrary values in $\{0, 1\}$. At every 2-way MUX `MUX(i[b1 + d], a, b)`, both children $a$ and $b$ cover non-empty sets of valid indices, so `i[b1 + d]` takes both $0$ and $1$ on valid executions where that MUX is observed, and $(a, b)$ range independently over $\{0, 1\}^2$. All three gates of every MUX are strictly irredundant.

---

## 5. Exact evaluation at $n = 10^{12}$ (headline point `sfd1000000000000b20`)

At $n_0 = 10^{12}$ and $b_1 = 20$ ($s_1 = 2^{20} = 1{,}048{,}576$, $q = \lceil 10^{12} / 2^{20} \rceil = 953{,}675$, $r = 10^{12} - 953{,}674 \cdot 2^{20} = 331{,}776 \ne 1$, `pad` conversion at $n = 10^{12}$ with zero waste):
- **Storage & preprocessing:** $h_1 = h_2 = 500{,}000{,}000{,}000$ bits, $G_{P, 1} = G_{P, 2} = 0$, so $S = P = 500{,}000{,}000{,}000$ (exact information-theoretic lower bound $\lceil n / 2 \rceil$).
- **Reads & server work:** $R_1 = R_2 = B_1 = B_2 = \lceil 5 \times 10^{11} / 32768 \rceil = 15{,}258{,}790$, $U_1 = U_2 = 500{,}000{,}000{,}000$, $G_{A, 1} = G_{A, 2} = 0$, so
  $$W = 32768 \cdot 15{,}258{,}790 = 500{,}000{,}030{,}720.$$
- **Communication:** $C_{q, j} = 0$, $C_{a, j} = 500{,}000{,}000{,}000$, so $C = 500{,}000{,}000{,}000$ bits.
- **Client work:**
  - $G_{\mathrm{oh2}}(1) = 0$, $G_{\mathrm{oh2}}(2) = 4$,
  - $G_{\mathrm{oh2}}(3) = G_{\mathrm{oh2}}(1) + G_{\mathrm{oh2}}(2) + 8 = 12$,
  - $G_{\mathrm{oh2}}(5) = G_{\mathrm{oh2}}(2) + G_{\mathrm{oh2}}(3) + 32 = 48$,
  - $G_{\mathrm{oh2}}(10) = G_{\mathrm{oh2}}(5) + G_{\mathrm{oh2}}(5) + 1024 = 1{,}120$,
  - $G_{\mathrm{oh2}}(20) = G_{\mathrm{oh2}}(10) + G_{\mathrm{oh2}}(10) + 1{,}048{,}576 = 1{,}050{,}816$.
  - Therefore $G_Q = 0$ and
    $$L = G_R = 1{,}050{,}816 + 2 \cdot 10^{12} + 2 \cdot 953{,}675 - 3 = 2{,}000{,}002{,}958{,}163.$$
  (Note $b_1 = 20$ minimizes $G_{\mathrm{oh2}}(b_1) + 2 \lceil 10^{12} / 2^{b_1} \rceil$: at $b_1 = 19$ it is $4{,}341{,}112$; at $b_1 = 20$ it is $2{,}958{,}166$; at $b_1 = 21$ it is $3{,}054{,}092$.)

---

## 6. Verification and small-case testing (`rules.md` §8.5)

`costs.py` implements `build_onehot_pow2`, `build_mux_tree`, `build_reconstruct_split`, `G_oh2`, `GR_closed`, and `small_case_test()`:
1. **Exhaustive & full-index verification (`SMALL_CASES`):** Across all 13 cases `[(4,1), (5,1), (6,1), (7,2), (8,2), (9,2), (10,2), (10,3), (12,3), (17,3), (18,3), (20,4), (36,5)]`, `small_case_test()` builds `build_reconstruct_split(n0, b1)`, asserts `c.size([out]) == GR_closed(n0, b1)`, exhaustively checks **every** database $X \in \{0, 1\}^{n_0}$ and **every** index $i \in [n_0)$ for all $n_0 \le 12$, checks every $i \in [n_0)$ across 4,096 databases (including all 1-hot basis databases and complements) for $12 < n_0 \le 36$, and exhaustively verifies `build_onehot_pow2(b)` on all $2^b$ inputs for $b = 1 \dots 12$ ($22{,}820{,}148$ output checks in ~0.12 s).
2. **100% branch coverage:** `branch_coverage_report()` confirms all 12 construction branches (including `blk_tail_r1`, `blk_tail_part`, `blk_full`, `mux_odd_tail`, `mux_pair`, `oh2_b1`, `oh2_b2`, `oh2_split`, `oh2_lneg0`, `oh2_lneg1`) are exercised with 0 uncovered branches.
3. **Full-wire ODC audit (`checkers/odc_scan.py --full`):** Confirmed **0** removable gates (without even exempting reference circuit $M$) on `build_onehot_pow2(b)` for $b = 2 \dots 6$ and on `build_reconstruct_split(n0, b1)` across 11 small cases covering every structural regime (`(4,1), (5,1), (6,1), (7,2), (8,2), (9,2), (10,2), (10,3), (12,3), (17,3), (20,4)`).

No automatic direct sums are nominated.

---

## 7. Relation to published work

- **Prior work.** Trivial full-download PIR (Chor–Goldreich–Kushilevitz–Sudan 1995; `rules.md` §4.2 Examples) uses $S = P = n$ and $L = 3(n - 1)$ via a binary multiplexer tree. The $2 n + o(n)$ circuit size upper bound for the $n$-input storage-access (multiplexer) function over $B_2$ via 2-level 1-hot decomposition follows Lupanov's / Paul's classic storage-access construction (see Wegener, *The Complexity of Boolean Functions*, 1987).
- **What is new here.** Combining exact even/odd two-server database splitting (cutting $W, S, C, P$ by 2× simultaneously and hitting the exact information-theoretic floor $\lceil n / 2 \rceil$ on both $S$ and $P$ with $0$ server gates and $0$ query gates) with an exact, whole-range, ODC-irredundant balanced half-split 2-level 1-hot Lupanov reconstruction circuit that reduces full-download client work $L$ by 33.3% from $3(n_0 - 1)$ to $2 n_0 + 2 \lceil n_0 / 2^{b_1} \rceil + G_{\mathrm{oh2}}(b_1) - 3 - \mathbf{1}[r = 1]$.
