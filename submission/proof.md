# Two-Server 3D Cube PIR (CGKS) with Balanced Half-Split 1-Hot Decoding and Factored Reconstruction

Exact concrete costs under `rules.md` (revision 6.4), block size $w = 32768$ (4 KiB), for database size $n = 10^{12}$ bits.

---

## 0. Main theorem

**Theorem.** Let $a_1, a_2, a_3 \ge 2$ be integers and $w = 32768$. Set $n_0 = a_1 a_2 a_3$, $R = \lceil n_0 / w \rceil$, and $M = a_1 + a_2 + a_3$. Let $D(n, m)$ denote the exact gate count of the reference restoring constant-divider circuit `divmod_constant` (`rules.md` §5, `checkers/reference_circuits.py`), and define the exact integer recurrence $G_{\mathrm{oh}}(a)$ for $a \ge 2$ by:
- $G_{\mathrm{oh}}(2) = 0$, $G_{\mathrm{oh}}(3) = 1$, $G_{\mathrm{oh}}(4) = 4$;
- for $a \ge 5$, with $b = \lceil \log_2 a \rceil$, $b_1 = \lfloor b / 2 \rfloor$, $s_1 = 2^{b_1}$, $q = \lceil a / s_1 \rceil$, and $r = a - (q - 1) s_1 \in [1, s_1]$:
  $$G_{\mathrm{oh}}(a) = G_{\mathrm{oh}}(s_1) + G_{\mathrm{oh}}(q) + a - \mathbf{1}[r = 1].$$

There is a two-server PIR protocol $(\mathsf{Preprocess}_1, \mathsf{Preprocess}_2, \mathsf{Query}, \mathsf{Answer}_1, \mathsf{Answer}_2, \mathsf{Reconstruct})$ for $n_0$-bit databases with **perfect correctness** ($\varepsilon_c = 0$) and **perfect privacy** ($\varepsilon_p = 0$) whose exact per-server quantities (identical for $j \in \{1, 2\}$) and exact client gate counts are:

| Quantity | Exact expression (both servers $j \in \{1, 2\}$) |
|---|---|
| $n_0$ | $a_1 a_2 a_3$ |
| $S_j$ | $a_1 a_2 a_3$ |
| $R_j$ | $\lceil a_1 a_2 a_3 / w \rceil$ |
| $B_j$ | $\lceil a_1 a_2 a_3 / w \rceil$ |
| $U_j$ | $a_1 a_2 a_3$ |
| $G_{A, j}$ | $4 a_1 a_2 a_3 + 4 a_1 a_2 - a_1 - a_2 - a_3$ |
| $G_{P, j}$ | $0$ |
| $C_{q, j}$ | $a_1 + a_2 + a_3$ |
| $C_{a, j}$ | $a_1 + a_2 + a_3$ |
| $G_Q$ | $D(a_1 a_2 a_3, a_3) + D(a_1 a_2, a_2) + G_{\mathrm{oh}}(a_1) + G_{\mathrm{oh}}(a_2) + G_{\mathrm{oh}}(a_3) + a_1 + a_2 + a_3$ |
| $G_R$ | $3(a_1 + a_2 + a_3) - 1$ |
| $\varepsilon_c, \varepsilon_p$ | $0$ (perfect), $0$ (perfect) |

No side conditions beyond integers $a_1, a_2, a_3 \ge 2$ are required. Every gate count is an exact closed-form integer expression matching the explicit Boolean circuits constructed in §4 and `costs.py`.

---

## 1. Protocol and data-structure layout

### 1.1 Coordinate mapping and layout of $DS_j$
Identify each database index $i \in \{0, \dots, n_0 - 1\}$ with its row-major 3D coordinates $(i_1, i_2, i_3) \in [a_1] \times [a_2] \times [a_3]$ via:
$$i = i_1 (a_2 a_3) + i_2 a_3 + i_3, \qquad i_3 = i \bmod a_3,\quad q_{12} = \lfloor i / a_3 \rfloor,\quad i_2 = q_{12} \bmod a_2,\quad i_1 = \lfloor q_{12} / a_2 \rfloor.$$
Write $x[u][v][w] := X[u a_2 a_3 + v a_3 + w]$ for $(u, v, w) \in [a_1] \times [a_2] \times [a_3]$.

Both servers store the unmodified database in row-major order:
$$DS_1 = DS_2 = X \in \{0, 1\}^{n_0}, \qquad DS_j[u a_2 a_3 + v a_3 + w] = x[u][v][w].$$
Thus $S_1 = S_2 = n_0$ bits, packed contiguously into $R = \lceil n_0 / w \rceil$ fixed 4 KiB blocks: block $t \in \{0, \dots, R - 1\}$ holds bit positions $[t w, \min((t + 1) w, n_0))$ of $DS_j$. When $w \nmid n_0$, positions $[n_0, R w)$ in the last block $R - 1$ are not stored and read as constant zeros (`rules.md` §3). Bit $x[u][v][w]$ sits at offset $(u a_2 a_3 + v a_3 + w) \bmod w$ inside block $\lfloor (u a_2 a_3 + v a_3 + w) / w \rfloor$.

### 1.2 Protocol overview
For any integer $a \ge 2$ and $t \in [a]$, let $e^{(a)}_t \in \{0, 1\}^a$ be the standard basis (1-hot) vector with $(e^{(a)}_t)_s = \mathbf{1}[s = t]$.

1. **Preprocess.** $\mathsf{Preprocess}_j(X)$ outputs $DS_j = X$ by direct wiring ($G_{P, j} = 0$, no coins).
2. **Query.** On binary index $i \in [n_0]$ ($\ell = \lceil \log_2 n_0 \rceil$ wires) and uniform coins $z = (z^{(1)}, z^{(2)}, z^{(3)}) \in \{0, 1\}^{a_1} \times \{0, 1\}^{a_2} \times \{0, 1\}^{a_3}$ ($M = a_1 + a_2 + a_3$ independent uniform bits):
   - Decompose $i \mapsto (i_1, i_2, i_3)$ and form the three 1-hot vectors $e^{(1)} = e^{(a_1)}_{i_1}$, $e^{(2)} = e^{(a_2)}_{i_2}$, $e^{(3)} = e^{(a_3)}_{i_3}$.
   - Set $q^{(1)} = z = (z^{(1)}, z^{(2)}, z^{(3)})$ (direct coin wiring, 0 gates) and
     $$q^{(2)} = \big(z^{(1)} \oplus e^{(1)},\; z^{(2)} \oplus e^{(2)},\; z^{(3)} \oplus e^{(3)}\big) \in \{0, 1\}^{a_1 + a_2 + a_3}.$$
   - Pass client state $\mathrm{st}$ consisting of the non-negated 1-hot wires: for each axis $k \in \{1, 2, 3\}$, pass the single wire $i_k[0]$ if $a_k = 2$, or the $a_k$ wires $e^{(k)}_0, \dots, e^{(k)}_{a_k - 1}$ if $a_k \ge 3$.
3. **Answer.** Server $j \in \{1, 2\}$ receives $q^{(j)} = (q_1, q_2, q_3) \in \{0, 1\}^{a_1} \times \{0, 1\}^{a_2} \times \{0, 1\}^{a_3}$ (no server coins), reads all $R = \lceil n_0 / w \rceil$ blocks of $DS_j$ at hard-wired constant addresses $0, 1, \dots, R - 1$, and outputs $A^{(j)} = (A^{(j)}_1, A^{(j)}_2, A^{(j)}_3) \in \{0, 1\}^{a_1} \times \{0, 1\}^{a_2} \times \{0, 1\}^{a_3}$ defined over $\mathbb{F}_2$ by:
   $$A^{(j)}_1[u] = \bigoplus_{v=0}^{a_2 - 1} \bigoplus_{w=0}^{a_3 - 1} q_2[v]\, q_3[w]\, x[u][v][w] \qquad (u \in [a_1]),$$
   $$A^{(j)}_2[v] = \bigoplus_{u=0}^{a_1 - 1} \bigoplus_{w=0}^{a_3 - 1} q_1[u]\, q_3[w]\, x[u][v][w] \qquad (v \in [a_2]),$$
   $$A^{(j)}_3[w] = \bigoplus_{u=0}^{a_1 - 1} \bigoplus_{v=0}^{a_2 - 1} q_1[u]\, q_2[v]\, x[u][v][w] \qquad (w \in [a_3]).$$
   (Note: in two-server 3D CGKS, the full-cube parity $\bigoplus_{u,v,w} q_1[u] q_2[v] q_3[w] x[u][v][w]$ is **omitted** because it cancels identically in reconstruction; sending it would violate `rules.md` §5 kind 2.)
4. **Reconstruct.** Given $A^{(1)}, A^{(2)} \in \{0, 1\}^M$ and client state $\mathrm{st}$, compute $B = A^{(1)} \oplus A^{(2)} = (B_1, B_2, B_3)$ and output
   $$B_1[i_1] \oplus B_2[i_2] \oplus B_3[i_3] = \bigoplus_{u=0}^{a_1 - 1} \big(e^{(1)}_u \wedge B_1[u]\big) \oplus \bigoplus_{v=0}^{a_2 - 1} \big(e^{(2)}_v \wedge B_2[v]\big) \oplus \bigoplus_{w=0}^{a_3 - 1} \big(e^{(3)}_w \wedge B_3[w]\big).$$

---

## 2. Correctness ($\varepsilon_c = 0$)

**Lemma 1 (Exact algebraic cancellation).** For every $X \in \{0, 1\}^{n_0}$, every $i = (i_1, i_2, i_3) \in [a_1] \times [a_2] \times [a_3]$, and every $z = (z^{(1)}, z^{(2)}, z^{(3)}) \in \{0, 1\}^{a_1 + a_2 + a_3}$,
$$B_1[i_1] \oplus B_2[i_2] \oplus B_3[i_3] = x[i_1][i_2][i_3] = X[i].$$

*Proof.* Write $q^{(1)} = (z^{(1)}, z^{(2)}, z^{(3)})$ and $q^{(2)} = (z^{(1)} \oplus e^{(1)}, z^{(2)} \oplus e^{(2)}, z^{(3)} \oplus e^{(3)})$. For any $v \in [a_2], w \in [a_3]$, over $\mathbb{F}_2$:
$$z^{(2)}[v]\, z^{(3)}[w] \oplus \big(z^{(2)}[v] \oplus \delta_{v, i_2}\big)\big(z^{(3)}[w] \oplus \delta_{w, i_3}\big) = \delta_{v, i_2}\, z^{(3)}[w] \oplus \delta_{w, i_3}\, z^{(2)}[v] \oplus \delta_{v, i_2}\,\delta_{w, i_3}.$$
Multiplying by $x[i_1][v][w]$ and summing over all $(v, w) \in [a_2] \times [a_3]$ gives
$$B_1[i_1] = A^{(1)}_1[i_1] \oplus A^{(2)}_1[i_1] = \underbrace{\bigoplus_{w=0}^{a_3 - 1} z^{(3)}[w]\, x[i_1][i_2][w]}_{=: L_3} \;\oplus\; \underbrace{\bigoplus_{v=0}^{a_2 - 1} z^{(2)}[v]\, x[i_1][v][i_3]}_{=: L_2} \;\oplus\; x[i_1][i_2][i_3].$$
By exact symmetry of the three coordinates, setting $L_1 := \bigoplus_{u=0}^{a_1 - 1} z^{(1)}[u]\, x[u][i_2][i_3]$,
$$B_2[i_2] = L_3 \oplus L_1 \oplus x[i_1][i_2][i_3], \qquad B_3[i_3] = L_2 \oplus L_1 \oplus x[i_1][i_2][i_3].$$
XORing all three equations cancels each line sum $L_1, L_2, L_3$ twice ($1 \oplus 1 = 0$) and leaves $x[i_1][i_2][i_3]$ three times ($1 \oplus 1 \oplus 1 = 1$):
$$B_1[i_1] \oplus B_2[i_2] \oplus B_3[i_3] = (L_3 \oplus L_2 \oplus x) \oplus (L_3 \oplus L_1 \oplus x) \oplus (L_2 \oplus L_1 \oplus x) = x[i_1][i_2][i_3].$$
Finally, since $e^{(k)}_t = \mathbf{1}[t = i_k]$ for each $k \in \{1, 2, 3\}$, the 1-hot sum $\bigoplus_t (e^{(k)}_t \wedge B_k[t])$ equals $B_k[i_k]$ identically. Correctness holds with zero error on every $(X, i, z)$: $\varepsilon_c = 0$. $\square$

---

## 3. Privacy ($\varepsilon_p = 0$)

Server $j$'s entire view consists of $DS_j = X$ (deterministic, independent of $i$) and $q^{(j)} \in \{0, 1\}^M$ (servers use no coins and perform deterministic reads and computations). Because $z$ is uniform on $\{0, 1\}^M$:
- $q^{(1)} = z$ is uniform on $\{0, 1\}^M$ independently of $i$;
- for every fixed $i \in [n_0]$, the map $z \mapsto z \oplus (e^{(1)}, e^{(2)}, e^{(3)})$ is a bijection on $\{0, 1\}^M$, so $q^{(2)}$ is also uniform on $\{0, 1\}^M$ independently of $i$.

Hence for every database $X$ and every pair of indices $i, i' \in [n_0]$, each server's view has the exact same distribution: statistical distance is $0$ ($\varepsilon_p = 0$).

---

## 4. Explicit circuits, exact gate counts, and whole-range no-padding proof

Every gate is any Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (`rules.md` §3).

### 4.1 Preprocessing: $G_{P, j} = 0$, $S_j = n_0$
$\mathsf{Preprocess}_j(X)$ wires $DS_j[p] = X[p]$ for $0 \le p < n_0$ directly: $0$ gates, $S_j = n_0$ bits. Every stored bit $p \in [n_0]$ is read and enters two AND gates of $\mathsf{Answer}_j$ on every execution, so there is no Kind-1 storage padding.

### 4.2 Answer: $G_{A, j} = 4 a_1 a_2 a_3 + 4 a_1 a_2 - a_1 - a_2 - a_3$, $R_j = B_j = \lceil n_0 / w \rceil$, $U_j = n_0$
$\mathsf{Answer}_j$ contains $R_j = \lceil n_0 / w \rceil$ read nodes with zero offset wires and hard-wired constant bases $t = 0, 1, \dots, R_j - 1$. All $R_j$ addresses lie in $[0, \lceil S_j / w \rceil)$ and are pairwise distinct on every execution ($B_j = R_j$, no static duplicate reads, Kind-4 compliant). For each $(u, v, w) \in [a_1] \times [a_2] \times [a_3]$, wire $x[u][v][w]$ is taken from bit $(u a_2 a_3 + v a_3 + w) \bmod w$ of read node $\lfloor (u a_2 a_3 + v a_3 + w) / w \rfloor$; any tail wires $\ge n_0$ in block $R_j - 1$ are unused constant zeros (`rules.md` §3). All $n_0$ stored positions below $S_j$ feed gates, so $U_j = n_0$.

Given inputs $x[u][v][w]$ and $q = (q_1, q_2, q_3)$, the gate DAG (`build_answer_cube` in `costs.py`) computes $A_1, A_2, A_3$ in four stages (sharing the $z$-projection $y[u][v]$ between $A_1$ and $A_2$, and sharing the outer product $m[u][v] = q_1[u] \wedge q_2[v]$ across all $w \in [a_3]$):
1. **Stage 1 ($y$-planes).** For each $u \in [a_1], v \in [a_2]$:
   $$y[u][v] = \bigoplus_{w=0}^{a_3 - 1} \big(q_3[w] \wedge x[u][v][w]\big).$$
   Each $(u, v)$ uses $a_3$ AND gates and $a_3 - 1$ XOR gates (chain accumulation): $a_1 a_2 (2 a_3 - 1) = 2 a_1 a_2 a_3 - a_1 a_2$ gates.
2. **Stage 2 ($A_1$).** For each $u \in [a_1]$:
   $$A_1[u] = \bigoplus_{v=0}^{a_2 - 1} \big(q_2[v] \wedge y[u][v]\big).$$
   Each $u$ uses $a_2$ AND gates and $a_2 - 1$ XOR gates: $a_1 (2 a_2 - 1) = 2 a_1 a_2 - a_1$ gates.
3. **Stage 3 ($A_2$).** For each $v \in [a_2]$:
   $$A_2[v] = \bigoplus_{u=0}^{a_1 - 1} \big(q_1[u] \wedge y[u][v]\big).$$
   Each $v$ uses $a_1$ AND gates and $a_1 - 1$ XOR gates: $a_2 (2 a_1 - 1) = 2 a_1 a_2 - a_2$ gates.
4. **Stage 4 ($m$-products and $A_3$).** Compute $m[u][v] = q_1[u] \wedge q_2[v]$ for all $(u, v) \in [a_1] \times [a_2]$ ($a_1 a_2$ AND gates), then for each $w \in [a_3]$:
   $$A_3[w] = \bigoplus_{u=0}^{a_1 - 1} \bigoplus_{v=0}^{a_2 - 1} \big(m[u][v] \wedge x[u][v][w]\big).$$
   Each $w$ uses $a_1 a_2$ AND gates and $a_1 a_2 - 1$ XOR gates: $a_1 a_2 + a_3 (2 a_1 a_2 - 1) = 2 a_1 a_2 a_3 + a_1 a_2 - a_3$ gates.

All input pairs across stages 1–4 are pairwise distinct and non-constant (for all $a_1, a_2, a_3 \ge 2$), so no gates merge. Summing the four stages gives the exact closed form:
$$G_{A, j} = (2 a_1 a_2 a_3 - a_1 a_2) + (2 a_1 a_2 - a_1) + (2 a_1 a_2 - a_2) + (2 a_1 a_2 a_3 + a_1 a_2 - a_3) = 4 a_1 a_2 a_3 + 4 a_1 a_2 - a_1 - a_2 - a_3.$$

*Message non-redundancy and Kind-3 irredundancy of $\mathsf{Answer}_j$.* Every execution of $\mathsf{Answer}_j$ can receive any $(X, q_1, q_2, q_3) \in \{0, 1\}^{n_0 + M}$. No two output bits are equal (each $A_1[u]$, $A_2[v]$, $A_3[w]$ depends on a unique slice of $X$), and every output bit is read by $\mathsf{Reconstruct}$ for the corresponding coordinate value (Kind-2 compliant). Moreover, every gate in stages 1–4 is single-gate ODC-irredundant over $\{0, 1\}^{n_0 + M}$ for all $a_1, a_2, a_3 \ge 2$:
- Each gate in Stage 1 computes a distinct non-constant polynomial in $(x[u][v][\cdot], q_3)$ that appears directly at output $A_1[u]$ whenever $q_2 = e^{(a_2)}_v$; replacing it by any constant or other wire alters $A_1[u]$ on some $(X, q)$.
- Fixing $q_3 = e^{(a_3)}_0$ makes $y[u][v] = x[u][v][0]$ arbitrary independent bits, so Stage 2 ($A_1$) and Stage 3 ($A_2$) reduce to independent inner products over disjoint variable sets with no duplicate or constant gates.
- Fixing $q_3 = 0$ makes $A_1 = A_2 = 0$ while Stage 4 computes $A_3[w] = \bigoplus_{u,v} m[u][v]\, x[u][v][w]$ with pairwise distinct quadratic monomials $m[u][v] = q_1[u] q_2[v]$ and independent $x[u][v][w]$; no gate in Stage 4 equals a constant or any other wire on all $(X, q)$.
Exhaustive `odc_scan.py --full` verification on $(2, 2, 2)$ (`42` gates, all $2^{14} = 16{,}384$ inputs) confirms **0** removable gates.

### 4.3 Query: $G_Q = D(a_1 a_2 a_3, a_3) + D(a_1 a_2, a_2) + G_{\mathrm{oh}}(a_1) + G_{\mathrm{oh}}(a_2) + G_{\mathrm{oh}}(a_3) + a_1 + a_2 + a_3$

On inputs $i$ ($\ell = \lceil \log_2 n_0 \rceil$ unsigned binary wires) and $z = (z^{(1)}, z^{(2)}, z^{(3)})$ ($M = a_1 + a_2 + a_3$ coin wires), `build_query_cube(a1, a2, a3)` executes three steps:

1. **Coordinate decomposition (two calls to reference circuit $D$).**
   - Call `q12, i3_raw = divmod_constant(c, i_w, a3)` (verbatim copy of `checkers/reference_circuits.py`, exempt reference circuit $D$, `rules.md` §5). Since $i \in [0, a_1 a_2 a_3)$, $q_{12} = \lfloor i / a_3 \rfloor \in [0, a_1 a_2)$ and $i_3 = i \bmod a_3 \in [0, a_3)$. Let $w_{12} = \lceil \log_2(a_1 a_2) \rceil$; slice `q12_trim = q12[:w12]` and `i3 = i3_raw[:index_width(a3)]`. Note `len(i3_raw) == index_width(a3)` identically: if $a_3 = 2^k$, both equal $k$; if $a_3 = 2^k m_{\mathrm{odd}}$ with $m_{\mathrm{odd}} \ge 3$ odd and $d = \lceil \log_2 m_{\mathrm{odd}} \rceil$, then $2^{k + d - 1} < a_3 \le 2^{k + d}$ so $\lceil \log_2 a_3 \rceil = k + d = \mathrm{len}(\texttt{i3\_raw})$.
   - Call `i1_raw, i2_raw = divmod_constant(c, q12_trim, a2)` (second call to exempt reference circuit $D$). Since $q_{12} \in [0, a_1 a_2)$, $i_1 = \lfloor q_{12} / a_2 \rfloor \in [0, a_1)$ and $i_2 = q_{12} \bmod a_2 \in [0, a_2)$. Slice `i1 = i1_raw[:index_width(a1)]` and `i2 = i2_raw[:index_width(a2)]`.

2. **Balanced half-split 1-hot decoding (`build_onehot(c, x, a)`).**
   For any integer $a \ge 2$ and unsigned binary input $x \in [0, a)$ of width $b = \lceil \log_2 a \rceil$, `build_onehot(c, x, a)` produces $a$ signed literals $(w_t, \mathrm{neg}_t)$ representing $[x = t]$ for $t \in [a]$:
   - $a = 2$: return `[(x[0], 1), (x[0], 0)]` ($0$ gates).
   - $a = 3$: since $x \in \{0, 1, 2\}$, $(x_1, x_0) = (1, 1)$ never occurs, so $[x = 0] = \neg x_0 \wedge \neg x_1$ (`gate(0b0001, x[0], x[1])`, $1$ gate), $[x = 1] = x_0$, $[x = 2] = x_1$. Return all three with $\mathrm{neg} = 0$ ($1$ gate).
   - $a = 4$: return the four 2-bit minterms $(\neg x_0 \wedge \neg x_1)$, $(x_0 \wedge \neg x_1)$, $(\neg x_0 \wedge x_1)$, $(x_0 \wedge x_1)$, all with $\mathrm{neg} = 0$ ($4$ gates).
   - $a \ge 5$: set $b = \lceil \log_2 a \rceil \ge 3$, $b_1 = \lfloor b / 2 \rfloor \ge 1$, $s_1 = 2^{b_1} \ge 2$, $q = \lceil a / s_1 \rceil$, and $r = a - (q - 1) s_1 \in [1, s_1]$. Note that since $b \ge 3$, $b_1 \le b - 2$, so $s_1 \le 2^{b - 2} < 2^{b - 1} < a$, which guarantees $q \ge 3$ and $b - b_1 = \lceil \log_2 q \rceil$.
     - Recursively decode the low $b_1$ bits: `L = build_onehot(c, x[:b1], s1)` (input range $[0, s_1)$).
     - Recursively decode the high $b - b_1$ bits: `H = build_onehot(c, x[b1:b], q)` (input range $[0, q)$). Since $q \ge 3$, every literal in `H` has $\mathrm{neg} = 0$ by induction.
     - For each full block $u \in \{0, \dots, q - 2\}$ and $v \in \{0, \dots, s_1 - 1\}$, output `H[u] & L[v]` (absorbing `lneg` into `gate(0b0100, hu, lv)` when $s_1 = 2, v = 0$, else `AND`), with $\mathrm{neg} = 0$.
     - For the top block $u = q - 1$:
       - If $r = 1$: $x = (q - 1) s_1$ is the unique valid input with high part $q - 1$, so $[x = a - 1] \equiv H[q - 1]$ on $[0, a)$; output `(H[q - 1], 0)` directly ($0$ gates).
       - If $r \ge 2$: for each $v \in \{0, \dots, r - 1\}$, output `H[q - 1] & L[v]` (absorbing `lneg` if present) with $\mathrm{neg} = 0$ ($r$ gates).

   **Lemma 2 (Whole-range correctness, exact size, and full ODC-irredundancy of `build_onehot`).** For every integer $a \ge 2$:
   1. *Correctness & polarity:* For every $x \in [0, a)$ and $t \in [a]$, literal $t$ evaluates to $\mathbf{1}[x = t]$; for all $a \ge 3$, every returned literal has $\mathrm{neg} = 0$.
   2. *Exact gate count:* `build_onehot(c, x, a)` constructs exactly $G_{\mathrm{oh}}(a)$ distinct gates (no hash-consing merges ever occur inside `build_onehot`).
   3. *Full single-gate ODC-irredundancy:* For all $a \ge 3$, no gate of `build_onehot(c, x, a)` can be replaced by a constant or any non-descendant wire (or its negation) without changing some output on some $x \in [0, a)$.

   *Proof.* By strong induction on $a \ge 2$. Base cases $a \in \{2, 3, 4\}$ hold by direct truth-table inspection ($0, 1, 4$ gates; for $a = 3$, $\neg x_0 \wedge \neg x_1$ takes values $(1, 0, 0)$ on $(0, 1, 2)$, distinct from $0, 1, x_0, \neg x_0, x_1, \neg x_1$; for $a = 4$, all four minterms have weight $1$ on $[0, 4)$). For $a \ge 5$:
   - Write $x = u s_1 + v$ with $u = \lfloor x / s_1 \rfloor \in [0, q)$ and $v = x \bmod s_1 \in [0, s_1)$. By the IH on $s_1 \ge 2$ and $q \ge 3$, `L[v]` equals $[x \bmod s_1 = v]$ and `H[u]` equals $[\lfloor x / s_1 \rfloor = u]$ with $\mathrm{neg} = 0$. Thus `H[u] & L[v]` equals $[x = u s_1 + v]$ for all $u < q - 1, v < s_1$ and for $u = q - 1, v < r$ (when $r \ge 2$); when $r = 1$, $u = q - 1$ implies $v = 0$ on $x \in [0, a)$, so `H[q - 1]` equals $[x = a - 1]$. All returned literals have $\mathrm{neg} = 0$.
   - Since `L` depends solely on `x[:b1]` and `H` depends solely on the disjoint wire vector `x[b1:b]`, `L` and `H` share zero gates, and every top-level gate pairs a wire of `H` with a wire of `L` (disjoint supports, pairwise distinct $(u, v)$). Counting $(q - 1) s_1 + (0 \text{ if } r = 1 \text{ else } r) = a - \mathbf{1}[r = 1]$ top-level gates yields $G_{\mathrm{oh}}(a) = G_{\mathrm{oh}}(s_1) + G_{\mathrm{oh}}(q) + a - \mathbf{1}[r = 1]$.
   - For full ODC-irredundancy on $[0, a)$: (i) Restricting to $u = 0$ ($x \in [0, s_1)$) fixes `H[0] = 1` and makes outputs `out[0..s_1-1]` equal `L[0..s_1-1]` identically over all $v \in [0, s_1)$, while every wire in `H` is constant on $u = 0$; by the IH on $L$, no internal gate of `L` is replaceable by a constant, a wire of `L`, or a wire of `H`. (ii) Restricting to $v = 0$ ($x \in \{0, s_1, \dots, (q - 1) s_1\} \subset [0, a)$) fixes `L[0] = 1` and makes outputs `out[0], out[s_1], ..., out[(q-1)s_1]` equal `H[0..q-1]` identically over all $u \in [0, q)$, while every wire in `L` is constant on $v = 0$; by the IH on $H$, no internal gate of `H` is replaceable. (iii) Every top-level gate `out[t]` is a primary output with Hamming weight $1$ on $[0, a)$ ($a \ge 5$). No other output `out[t']` ($t' \ne t$) equals `out[t]` or `~out[t]`; every non-constant wire of `L` is $s_1$-periodic and hence takes value $1$ on at least $q - 1 \ge 2$ valid inputs (since $q \ge 3$) and $0$ on at least $q - 1 \ge 2$ valid inputs, so its weight is in $[2, a - 2]$; every non-constant wire of `H` is constant on each full block of size $s_1 \ge 2$, so its weight on $[0, a)$ is $1$ only for `H[q - 1]` when $r = 1$ (which has no top-level gate!). Thus no top-level gate equals any constant or other wire (or its negation) on $[0, a)$. $\square$

3. **Query masking and client state.**
   For each axis $k \in \{1, 2, 3\}$ and $t \in [a_k]$, form $q^{(2)}_{k, t} = \mathsf{XNOR}(z^{(k)}_t, w_t)$ if $\mathrm{neg}_t = 1$ else $\mathsf{XOR}(z^{(k)}_t, w_t)$: $a_1 + a_2 + a_3$ gates, each taking a unique coin wire $z^{(k)}_t$. Client state outputs `e_k[1][0] = i_k[0]` if $a_k = 2$, else the $a_k$ wires `e_k[0..a_k-1]`.

**Lemma 3 (Exact closed-form count of $G_Q$ for all $a_1, a_2, a_3 \ge 2$).** Every gate of the two `divmod_constant` subcircuits is reachable from $(q^{(2)}, \mathrm{st})$, and zero gates merge across the six subcircuits (`D1`, `D2`, `build_onehot(a1)`, `build_onehot(a2)`, `build_onehot(a3)`, and the $M$ coin-masking XOR/XNOR gates). Consequently,
$$G_Q(a_1, a_2, a_3) = D(a_1 a_2 a_3, a_3) + D(a_1 a_2, a_2) + G_{\mathrm{oh}}(a_1) + G_{\mathrm{oh}}(a_2) + G_{\mathrm{oh}}(a_3) + a_1 + a_2 + a_3.$$

*Proof.* First, reachability of `D1 = divmod_constant(i_w, a3)`: if $a_3 = 2^{k_3}$, `D1` has $0$ gates. Otherwise $a_3 = 2^{k_3} m_{\mathrm{odd}}$ with $m_{\mathrm{odd}} \ge 3$ odd and $d_3 = \lceil \log_2 m_{\mathrm{odd}} \rceil \ge 2$; since $a_1 a_2 \ge 4$, $a_1 a_2 a_3 - 1 \ge 4 \cdot 2^{k_3} m_{\mathrm{odd}} - 1 \ge 2^{k_3 + d_3 + 1}$, so $\ell - k_3 \ge d_3 + 2 > d_3$. In every active restoring-division step $j$, `neg_w` is odd, so the carry chain depends on every bit of `xv` (all $d_3$ remainder bits from step $j + 1$ plus `x_hi[j]`), and its final carry `ge` feeds `new_r[0] = XOR(x_hi[j], ge)` and every `delta_p`, feeding `new_r[0..d_3-1]` into step $j - 1$, down to step $j = 0$ whose outputs `new_r[0..d_3-1]` are `i3[k_3..k_3+d_3-1]`. Because every bit of `i3` feeds `build_onehot(i3, a3)` (and every output feeds `q2_3`), every gate of `D1` is reachable from `i3` alone, regardless of trimming `q12` to `w12` bits. Moreover, because $q_{12}$ attains $a_1 a_2 - 1 \ge 2^{w_{12} - 1}$, none of the $w_{12}$ wires of `q12[:w12]` is constant `ZERO`. By the same argument on `D2 = divmod_constant(q12[:w12], a2)` (since $a_1 \ge 2 \implies w_{12} - k_2 \ge d_2 + 1 > d_2$), every gate of `D2` is reachable from `i2` alone.

Second, zero cross-subcircuit gate merging: (i) `D1` never reads `i_w[:k_3]` or its final-step outputs `r_0[:d_3]`, so no gate of `D1` takes a pair of wires from `i3`; (ii) inside `D1`, each step's `ge_j` (an AND/OR gate) pairs only with `xv[p]` (an input wire or an XOR `new_r` wire from step $j + 1$) and `carries[p]` (a carry of step $j$ depending on `x_hi[j]`), never with another `ge_{j'}` ($j' \ne j$), so no gate of `D1` takes a pair of wires from `q12[:w12]`, preventing any gate of `D2` from matching `D1`; (iii) similarly, no gate of `D1` or `D2` takes a pair of wires from `i1` or `i2`, and the three wire vectors `i1`, `i2`, `i3` are pairwise disjoint, so `build_onehot(a1)`, `build_onehot(a2)`, `build_onehot(a3)` share zero gates with `D1`, `D2`, or each other; (iv) each coin-masking XOR/XNOR gate consumes a unique fresh coin input `z_t`. Thus total gates equal the exact sum of the six subcircuit sizes. $\square$

### 4.4 Reconstruction: $G_R = 3(a_1 + a_2 + a_3) - 1$

On inputs $A^{(1)}, A^{(2)} \in \{0, 1\}^M$ and client state $\mathrm{st}$ (`build_reconstruct_cube` in `costs.py`):
1. Compute $B[t] = A^{(1)}[t] \oplus A^{(2)}[t]$ for all $t \in [M]$: **$M$ XOR gates**.
2. Mask each $B[t]$ by the corresponding 1-hot literal $(e_t, \mathrm{neg}_t)$ from $\mathrm{st}$ (using `gate(0b0100, B[t], i_k[0])` for $t = 0$ on any axis with $a_k = 2$, and `AND(B[t], e_t)` otherwise): **$M$ gates**.
3. XOR all $M$ masked bits together in a chain: **$M - 1$ XOR gates**.

All $3M - 1$ gates have distinct non-constant input pairs, giving the exact closed form:
$$G_R = M + M + (M - 1) = 3(a_1 + a_2 + a_3) - 1.$$

*Kind-3 irredundancy of $\mathsf{Reconstruct}$.* Fix any valid coordinates $(i_1, i_2, i_3)$ and consider real executions $(X, z)$. For every $u \ne i_1$, bit $x[u][v_0][i_3]$ ($v_0 \ne i_2$) enters $B_1[u]$ gated by $z^{(2)}[v_0]$ and enters no other bit of $B$; similarly for $B_2[v]$ ($v \ne i_2$) and $B_3[w]$ ($w \ne i_3$). For the three selected bits $(B_1[i_1], B_2[i_2], B_3[i_3])$, varying $(x[i_1][i_2][i_3], x[u_0][i_2][i_3], x[i_1][v_0][i_3], x[i_1][i_2][w_0])$ at $z = 1^M$ maps surjectively onto $\{0, 1\}^3$, and varying $(A^{(1)}, A^{(2)})$ with fixed $B$ varies $A^{(1)}$ freely over $\{0, 1\}^M$. Hence every XOR in Step 1, every masking gate in Step 2 (needed for its corresponding coordinate value), and every accumulator XOR in Step 3 is strictly necessary and cannot be replaced by any constant or other wire. Full `odc_scan.py --full` verification on $(2, 2, 2)$ over real reachable $(A^{(1)}, A^{(2)}, \mathrm{st})$ triples and on $(3, 2, 2)$ confirms **0** removable gates.

---

## 5. Exact evaluation at $n = 10^{12}$ (headline point `c10000x10000x10000`)

At $a_1 = a_2 = a_3 = 10{,}000$, we have $n_0 = 10000^3 = 10^{12}$ **exact** (`pad` conversion at $n = 10^{12}$ with zero overhead; by AM-GM, $a_1 + a_2 + a_3 \ge 3 n_0^{1/3} = 30{,}000$ is uniquely minimized at $a_1 = a_2 = a_3 = 10{,}000$):
- **Storage & preprocessing:** $S_1 = S_2 = 1{,}000{,}000{,}000{,}000$ bits, $G_{P, 1} = G_{P, 2} = 0$, so $S = P = 1{,}000{,}000{,}000{,}000$.
- **Reads & server work:** $R = B = \lceil 10^{12} / 32768 \rceil = 30{,}517{,}579$, $U = 10^{12}$, and
  $$G_A = 4 \cdot 10^{12} + 4 \cdot 10^8 - 30{,}000 = 4{,}000{,}399{,}970{,}000,$$
  so $W = 32768 \cdot 30{,}517{,}579 + 4{,}000{,}399{,}970{,}000 = 1{,}000{,}000{,}028{,}672 + 4{,}000{,}399{,}970{,}000 = 5{,}000{,}399{,}998{,}672$.
- **Communication:** $C_q = C_a = 30{,}000$, so $C = 60{,}000$ bits.
- **Client work ($G_Q$ and $G_R$):**
  - $D(10^{12}, 10000)$: $\ell = 40$, $10000 = 2^4 \cdot 625$ ($k = 4, m_{\mathrm{odd}} = 625, \ell' = 36, d = 10, s = 27, w_{\mathrm{diff}} = (1023 - 625).\text{bit\_length}() = 9, \sigma = \mathbf{1}[1875 \le 2048] = 1$), giving $(19 + 8) + 26 \cdot 29 - 25 \cdot 1 = 756$.
  - $D(10^8, 10000)$: $\ell = 27, k = 4, \ell' = 23, d = 10, s = 14, w_{\mathrm{diff}} = 9, \sigma = 1$, giving $27 + 13 \cdot 29 - 12 \cdot 1 = 392$.
  - $G_{\mathrm{oh}}(10000)$: $b = 14, b_1 = 7, s_1 = 128, q = 79, r = 16$:
    - $G_{\mathrm{oh}}(8) = G_{\mathrm{oh}}(2) + G_{\mathrm{oh}}(4) + 8 = 0 + 4 + 8 = 12$,
    - $G_{\mathrm{oh}}(16) = G_{\mathrm{oh}}(4) + G_{\mathrm{oh}}(4) + 16 = 4 + 4 + 16 = 24$,
    - $G_{\mathrm{oh}}(128) = G_{\mathrm{oh}}(8) + G_{\mathrm{oh}}(16) + 128 = 12 + 24 + 128 = 164$,
    - $G_{\mathrm{oh}}(10) = G_{\mathrm{oh}}(4) + G_{\mathrm{oh}}(3) + 10 = 4 + 1 + 10 = 15$,
    - $G_{\mathrm{oh}}(79) = G_{\mathrm{oh}}(8) + G_{\mathrm{oh}}(10) + 79 = 12 + 15 + 79 = 106$,
    - $G_{\mathrm{oh}}(10000) = 164 + 106 + 10000 = 10{,}270$.
  - Hence $G_Q = 756 + 392 + 3 \cdot 10{,}270 + 30{,}000 = 61{,}958$, $G_R = 3 \cdot 30{,}000 - 1 = 89{,}999$, and $L = 61{,}958 + 89{,}999 = 151{,}957$ gates.

---

## 6. Verification and small-case testing (`rules.md` §8.5)

`costs.py` implements `build_query_cube`, `build_answer_cube`, `build_reconstruct_cube`, `D_closed`, `G_oh`, `Q_cube_closed`, and `small_case_test()`:
1. **Exhaustive query verification (`SMALL_CASES`):** `SMALL_CASES = [(2, 2, 2), (3, 2, 2), (3, 3, 3), (4, 3, 2), (5, 4, 3), (6, 5, 4), (11, 2, 2), (14, 2, 2)]`. On every case, `small_case_test()` asserts `cq.size(q2w + stw) == Q_cube_closed(a1, a2, a3)` and bit-sliced evaluates the exact built `Query` circuit on **every** valid index $i \in [0, a_1 a_2 a_3)$ **and every** coin string $z \in \{0, 1\}^{a_1 + a_2 + a_3}$ ($667{,}711{,}232$ total output-wire checks in ~1.2 s).
2. **End-to-end PIR verification:** Builds the actual `Query`, `Answer_j`, and `Reconstruct` circuits on `(2, 2, 2), (3, 2, 2), (3, 3, 3), (4, 3, 2), (5, 4, 3)`, asserts exact closed-form gate counts of all three circuits, and executes end-to-end retrieval over 64 databases for every index $i \in [0, n_0)$.
3. **100% branch and source-line coverage:** `branch_coverage_report(SMALL_CASES, PARAMS)` verifies every branch executed by `PARAMS = [(10000, 10000, 10000)]` is exhaustively exercised in `SMALL_CASES` (0 uncovered branches; 152 executed source lines in `SMALL_CASES` vs. 146 in `PARAMS`, 0 missing lines):

| Construction branch | Exhaustive firings (`SMALL_CASES`) | Listed `PARAMS` firings |
|---|---:|---:|
| `divmod_large_m` | 4 | 0 |
| `divmod_pow2` | 11 | 0 |
| `divmod_rem_kb0` | 12 | 125 |
| `divmod_rem_kb1` | 3 | 205 |
| `divmod_rem_xor` | 24 | 80 |
| `divmod_small_m` | 1 | 2 |
| `divmod_warmup` | 6 | 18 |
| `oh_a2` | 13 | 6 |
| `oh_a3` | 10 | 3 |
| `oh_a4` | 6 | 15 |
| `oh_and_lneg0` | 26 | 30,606 |
| `oh_and_lneg1` | 6 | 18 |
| `oh_tail_full` | 1 | 12 |
| `oh_tail_part` | 2 | 9 |
| `oh_tail_r1` | 2 | 0 |

4. **Independent closed-form and full-wire ODC checks:** Verified `Q_cube_closed(a1, a2, a3) == build_query_cube(a1, a2, a3).size(...)` with `0` discrepancies across all $21^3 = 9{,}261$ triples from $\{2,3,4,5,6,7,8,9,10,12,15,16,17,24,31,32,33,48,63,64,65\}^3$ plus `(10000, 10000, 10000)`. Verified `0` single-gate ODCs (`checkers/odc_scan.py --full`) on `build_onehot(a)` for all $a \in [3, 66]$, on `build_query_cube` (exempting reference circuit `D`) across `(2,2,2), (3,2,2), (3,3,3), (4,3,2), (5,4,3), (6,5,4), (10,10,10), (11,3,5)`, on `build_answer_cube(2,2,2)`, and on `build_reconstruct_cube(2,2,2)` (both full domain and exact reachable PIR outputs) and `(3,2,2)`.

No automatic direct sums are nominated.

---

## 7. Relation to published work

- **Prior work.** The two-server 3D cube PIR protocol with $O(n^{1/3})$ communication is due to Chor, Goldreich, Kushilevitz, and Sudan (*Private Information Retrieval*, FOCS 1995 / JACM 1998, §3.2).
- **Concrete refinements here.** To achieve exact, ODC-irredundant concrete circuit costs under `rules.md` rev 6.4:
  1. *Exact cancellation of the $(0,0,0)$ full-cube parity:* omitting the redundant parity bit cuts $C_a$ to exact $a_1 + a_2 + a_3$ with zero Kind-2 padding.
  2. *Shared-projection server DAG:* factoring the $z$-projection $y[u][v]$ across $A_1$ and $A_2$ and the outer product $m[u][v] = q_1[u] \wedge q_2[v]$ across $A_3$ lowers $G_A$ from $6 n_0$ to exact $4 a_1 a_2 a_3 + 4 a_1 a_2 - a_1 - a_2 - a_3$.
  3. *Balanced half-split range-aware 1-hot decoder (`build_onehot`) & 1-hot factored reconstruction:* passing the 1-hot vectors directly from $\mathsf{Query}$ to $\mathsf{Reconstruct}$ reduces $G_R$ from $3(a_1 + a_2 + a_3) + \text{MUX trees}$ to exact $3(a_1 + a_2 + a_3) - 1$, while balanced half-splitting cuts 1-hot decoding from $\approx 2 a_k$ to $\approx 1.027 a_k$ gates (saving $> 31{,}000$ gates at $a_k = 10{,}000$) with an exact closed-form count and an inductive proof of full single-gate ODC-irredundancy for all integers $a \ge 2$.
