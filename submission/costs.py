"""Cost script for Two-Server Power-of-2 Block 3-Simplex PIR with Run-Encoded Unranking & Gated One-Hot (rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the expressions of the cost theorem in
proof.md (§0, §5) and lists the native point s3K72b8 at n = 10^12 bits.

Parameters: integers K >= 8 and b >= 3 (putting a = 2^b >= 8, m = K * a), w = 32768.
    n0 = C(K, 3) * a^3
    per server (both identical):
      S  = n0
      R  = B = ceil(n0 / w)
      U  = n0
      GA = 4 * n0 + 4 * C(K - 1, 2) * a^2 - K * a
      GP = 0
      Cq = K * a
      Ca = K * a
    client:
      GQ = Q_idx(K, b) + K * a      (exact count of deterministic build_index_simplex + m coin XORs, §4.3)
      GR = 3 * K * a - 1            (exact closed form via weight-3 selection, §4.4)
    errors: perfect correctness, perfect privacy.
"""
from itertools import combinations
import math

W = 32768
ZERO, ONE = -1, -2


def C(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0


def ceil_div(a, b):
    return (a + b - 1) // b


def index_width(n):
    return max(1, (n - 1).bit_length())


def bw(n):
    return max(1, (n - 1).bit_length()) if n > 1 else 0


class Circuit:
    """Gate-level Boolean circuit builder (identical to checkers/reference_circuits.py)."""

    def __init__(self):
        self.nodes = []
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
            if a in consts:
                x = consts[a]
                g0, g1 = f(x, 0), f(x, 1)
                w = b
            else:
                y = consts[b]
                g0, g1 = f(0, y), f(1, y)
                w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:
            a, b = b, a
            table = sum(
                ((table >> (2 * y + x)) & 1) << (2 * x + y)
                for x in (0, 1)
                for y in (0, 1)
            )
        if table in (0b1100, 0b0011, 0b1010, 0b0101):
            if table == 0b1100:
                return a
            if table == 0b0011:
                return self.NOT(a)
            if table == 0b1010:
                return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b):
        return self.gate(0b1000, a, b)

    def OR(self, a, b):
        return self.gate(0b1110, a, b)

    def XOR(self, a, b):
        return self.gate(0b0110, a, b)

    def XNOR(self, a, b):
        return self.gate(0b1001, a, b)

    def size(self, outputs, clear_memo=False):
        if clear_memo:
            self.memo.clear()
        nodes = self.nodes
        reach = bytearray(len(nodes))
        stk = []
        for o in outputs:
            if o >= 0 and not reach[o]:
                reach[o] = 1
                stk.append(o)
        cnt = 0
        while stk:
            v = stk.pop()
            node = nodes[v]
            if node[0] == "g":
                cnt += 1
                a, b = node[2], node[3]
                if a >= 0 and not reach[a]:
                    reach[a] = 1
                    stk.append(a)
                if b >= 0 and not reach[b]:
                    reach[b] = 1
                    stk.append(b)
            elif node[0] == "not":
                cnt += 1
                a = node[1]
                if a >= 0 and not reach[a]:
                    reach[a] = 1
                    stk.append(a)
        return cnt


def cmp_ge_bounded(c, xw, mc, x_max, _bc=None):
    """Exact range-pruned carry-only comparator [x >= mc] for 0 <= x <= x_max (1 <= mc <= x_max < 2^len(xw)).

    Skips trailing-zero bits of mc (where x mod 2^tz >= 0 holds identically) and skips any 0-bit p of mc where
    ((mc >> (p + 1)) << (p + 1)) + 2^p > x_max forces x[p] == 0 whenever x[p+1:] == mc[p+1:].
    """
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    w = len(xw)
    assert 1 <= mc <= x_max < (1 << w)
    tz = (mc & -mc).bit_length() - 1
    ge = ONE
    for p in range(tz, w):
        if (mc >> p) & 1:
            _hit("cmp_k1")
            ge = c.AND(xw[p], ge)
        else:
            hi_prefix = (mc >> (p + 1)) << (p + 1)
            if hi_prefix + (1 << p) <= x_max:
                _hit("cmp_k0_or")
                ge = c.OR(xw[p], ge)
            else:
                _hit("cmp_k0_skip")
    return ge


def build_onehot_pruned(c, x_bits, L, _bc=None):
    """Exact, 0-ODC range-pruned balanced half-split 1-hot decoder for x in [0, L) (L >= 1).

    Reuses the already-computed lower half-decoder lo_lits[:rem_lo] for the trailing partial block whenever
    rem_lo >= 2 (zero extra gates) and uses [(ONE, 0)] when rem_lo == 1.
    """
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    assert L >= 1
    if L == 1:
        _hit("oh_L1")
        return [(ONE, 0)]
    if L == 2:
        _hit("oh_L2")
        return [(x_bits[0], 1), (x_bits[0], 0)]
    b = len(x_bits)
    assert (1 << (b - 1)) < L <= (1 << b)
    lo_b = b // 2
    lo_L = 1 << lo_b
    hi_L = (L + lo_L - 1) >> lo_b
    rem_lo = L - (hi_L - 1) * lo_L
    hi_lits = build_onehot_pruned(c, x_bits[lo_b:], hi_L, _bc)
    lo_lits = build_onehot_pruned(c, x_bits[:lo_b], lo_L, _bc)
    lo_lits_last = [(ONE, 0)] if rem_lo == 1 else lo_lits[:rem_lo]
    out = []
    for hi in range(hi_L):
        hw, hn = hi_lits[hi]
        cur_lo = lo_lits_last if hi == hi_L - 1 else lo_lits
        for lo, (lw, ln) in enumerate(cur_lo):
            if lw == ONE:
                _hit("oh_tail1")
                out.append((hw, hn))
            elif hi_L == 2 and hi == 0 and lo >= rem_lo:
                _hit("oh_skip_hi0")
                out.append((lw, ln))
            else:
                _hit("oh_and")
                tbl = 0b1000
                if hn:
                    tbl = ((tbl & 0b0011) << 2) | ((tbl & 0b1100) >> 2)
                if ln:
                    tbl = ((tbl & 0b0101) << 1) | ((tbl & 0b1010) >> 1)
                out.append((c.gate(tbl, hw, lw), 0))
    return out


# ----------------------------------------------------------------------------- Query index-to-vector, Answer, Reconstruct (§4)
def build_index_simplex(K, b, _bc=None):
    """Deterministic run-encoded index-to-vector circuit of proof.md §4.3 (K >= 4, b >= 2; theorem range K >= 8, b >= 3).
    Inputs: i (3*b + index_width(C(K, 3)) wires; no coins).
    Outputs: v (K * 2^b wires, exact weight-3 indicator vector of the triple named by i).
    """
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    if K < 4 or b < 2:
        raise ValueError("requires integers K >= 4 and b >= 2")
    n_blk = C(K, 3)
    w_blk = index_width(n_blk)
    c = Circuit()
    i_w = [c.input() for _ in range(3 * b + w_blk)]

    # Pure wiring decomposition: i = (r_blk << 3b) | (o1 << 2b) | (o2 << b) | o3
    o3 = i_w[0:b]
    o2 = i_w[b : 2 * b]
    o1 = i_w[2 * b : 3 * b]
    r_blk = i_w[3 * b :]

    def sub_vec(x_vec, y_vec, w_out):
        borrow = ZERO
        out = []
        for p in range(w_out):
            xp = x_vec[p] if p < len(x_vec) else ZERO
            yp = y_vec[p] if p < len(y_vec) else ZERO
            d0 = c.XOR(xp, yp)
            out.append(c.XOR(d0, borrow))
            if p + 1 < w_out:
                borrow = c.OR(c.gate(0b0010, xp, yp), c.gate(0b0010, d0, borrow))
        return out

    def or_lits(lits):
        if not lits:
            return ZERO
        items = list(lits)
        while len(items) > 1:
            nxt = []
            for i in range(0, len(items) - 1, 2):
                aw, an = items[i]
                bw_, bn = items[i + 1]
                tbl = 0b1110
                if an:
                    tbl = ((tbl & 0b0011) << 2) | ((tbl & 0b1100) >> 2)
                if bn:
                    tbl = ((tbl & 0b0101) << 1) | ((tbl & 0b1010) >> 1)
                nxt.append((c.gate(tbl, aw, bw_), 0))
            if len(items) % 2:
                nxt.append(items[-1])
            items = nxt
        w, n = items[0]
        return c.NOT(w) if n else w

    def run_encoded_lookup(lo_idx, hi_idx, ge_map, f_map, val_fn, width):
        out = []
        for bit in range(width):
            runs = []
            k = lo_idx
            while k <= hi_idx:
                if (val_fn(k) >> bit) & 1:
                    s = k
                    while k + 1 <= hi_idx and ((val_fn(k + 1) >> bit) & 1):
                        k += 1
                    runs.append((s, k))
                k += 1
            terms = []
            for s, e in runs:
                if s == e:
                    _hit("run_eq")
                    terms.append(f_map[s])
                elif s == lo_idx and e < hi_idx:
                    _hit("run_lo")
                    terms.append((ge_map[e + 1], 1))
                elif s > lo_idx and e == hi_idx:
                    _hit("run_hi")
                    terms.append((ge_map[s], 0))
                else:
                    _hit("run_mid")
                    terms.append((c.gate(0b0100, ge_map[s], ge_map[e + 1]), 0))
            out.append(or_lits(terms))
        return out

    # Step 1: Range-pruned thermometer ge3 + run-encoded lookup of C(w*, 3) + single ripple borrow subtraction -> r2
    r_blk_max = n_blk - 1
    ge3 = {w: cmp_ge_bounded(c, r_blk, C(w, 3), r_blk_max, _bc) for w in range(3, K)}
    f3 = {2: (ge3[3], 1), K - 1: (ge3[K - 1], 0)}
    for w in range(3, K - 1):
        f3[w] = (c.gate(0b0100, ge3[w], ge3[w + 1]), 0)
    w_r2 = bw(C(K - 1, 2))
    c3_vec = run_encoded_lookup(2, K - 1, ge3, f3, lambda w: C(w, 3), w_r2)
    r2 = sub_vec(r_blk, c3_vec, w_r2)

    # Step 2: Range-pruned thermometer ge2 + run-encoded lookup of C(v*, 2) + single ripple borrow subtraction -> u_vec
    r2_max = C(K - 1, 2) - 1
    ge2 = {v_idx: cmp_ge_bounded(c, r2, C(v_idx, 2), r2_max, _bc) for v_idx in range(2, K - 1)}
    f2 = {1: (ge2[2], 1), K - 2: (ge2[K - 2], 0)}
    for v_idx in range(2, K - 2):
        f2[v_idx] = (c.gate(0b0100, ge2[v_idx], ge2[v_idx + 1]), 0)
    w_u = bw(K - 2)
    c2_vec = run_encoded_lookup(1, K - 2, ge2, f2, lambda v_idx: C(v_idx, 2), w_u)
    u_vec = sub_vec(r2, c2_vec, w_u)

    # Step 3: Range-pruned balanced 1-hot decode of u* in [0, K - 2)
    f1_list = build_onehot_pruned(c, u_vec, K - 2, _bc)
    f1 = {t: f1_list[t] for t in range(K - 2)}

    def lit_or(l1, l2):
        aw, an = l1
        bw_, bn = l2
        tbl = 0b1110
        if an:
            tbl = ((tbl & 0b0011) << 2) | ((tbl & 0b1100) >> 2)
        if bn:
            tbl = ((tbl & 0b0101) << 1) | ((tbl & 0b1010) >> 1)
        return (c.gate(tbl, aw, bw_), 0)

    def lit_and(lit, w_in, w_neg=0):
        aw, an = lit
        tbl = 0b1000
        if an:
            tbl = ((tbl & 0b0011) << 2) | ((tbl & 0b1100) >> 2)
        if w_neg:
            tbl = ((tbl & 0b0101) << 1) | ((tbl & 0b1010) >> 1)
        return c.gate(tbl, aw, w_in)

    # Part B: Shared offset differences + disjoint 1-hot offset selection + recursive gated 1-hot expansion
    d12 = [c.XOR(o1[j], o2[j]) for j in range(b)]
    d13 = [c.XOR(o1[j], o3[j]) for j in range(b)]
    d23 = [c.XOR(o2[j], o3[j]) for j in range(b)]

    def gated_onehot(act_lit, bits):
        nb = len(bits)
        if nb == 1:
            _hit("goh_1")
            return [lit_and(act_lit, bits[0], 1), lit_and(act_lit, bits[0], 0)]
        _hit("goh_split")
        b_lo = nb // 2
        hi_g = gated_onehot(act_lit, bits[b_lo:])
        lo_l = build_onehot_pruned(c, bits[:b_lo], 1 << b_lo, _bc)
        out = []
        for hw in hi_g:
            for lw, ln in lo_l:
                out.append(c.gate(0b0100 if ln else 0b1000, hw, lw))
        return out

    bH = b // 2
    bL = b - bH
    sH = 1 << bH
    sL = 1 << bL
    v_out = []
    for t in range(K):
        if t == 0:
            _hit("blk_0")
            ot = o1
            act = f1[0]
        elif t == 1:
            _hit("blk_1")
            ot = [c.XOR(o1[j], lit_and(f2[1], d12[j])) for j in range(b)]
            act = lit_or(f1[1], f2[1])
        elif t == K - 2:
            _hit("blk_Km2")
            ot = [c.XOR(o2[j], lit_and(f3[K - 2], d23[j])) for j in range(b)]
            act = lit_or(f2[K - 2], f3[K - 2])
        elif t == K - 1:
            _hit("blk_Km1")
            ot = o3
            act = f3[K - 1]
        else:
            _hit("blk_mid")
            ot = [c.XOR(c.XOR(o1[j], lit_and(f2[t], d12[j])), lit_and(f3[t], d13[j])) for j in range(b)]
            act = lit_or(lit_or(f1[t], f2[t]), f3[t])

        Lt = build_onehot_pruned(c, ot[:bL], sL, _bc)
        Hg = gated_onehot(act, ot[bL:])
        for u_hi in range(sH):
            for v_lo in range(sL):
                lw, ln = Lt[v_lo]
                _hit("v_lneg1" if ln else "v_lneg0")
                v_out.append(c.gate(0b0100 if ln else 0b1000, Hg[u_hi], lw))

    return c, i_w, v_out


_Q = {}


def Q_idx(K, b):
    """Exact gate count of deterministic build_index_simplex(K, b) feeding v."""
    key = (K, b)
    if key not in _Q:
        c, _, vo = build_index_simplex(K, b)
        _Q[key] = c.size(vo, clear_memo=True)
    return _Q[key]


def build_answer_simplex(K, a):
    """Answer_j circuit of proof.md §4.2 (exact gate count 4*C(K,3)*a^3 + 4*C(K-1,2)*a^2 - K*a)."""
    c = Circuit()
    X = {}
    for u, v, w in combinations(range(K), 3):
        X[(u, v, w)] = [[[c.input() for _ in range(a)] for _ in range(a)] for _ in range(a)]
    q = [[c.input() for _ in range(a)] for _ in range(K)]

    Y = {}
    for u in range(K - 2):
        for v in range(u + 1, K - 1):
            Y[(u, v)] = [[None] * a for _ in range(a)]
            for o1 in range(a):
                for o2 in range(a):
                    acc = None
                    for w in range(v + 1, K):
                        for o3 in range(a):
                            t = c.AND(q[w][o3], X[(u, v, w)][o1][o2][o3])
                            acc = t if acc is None else c.XOR(acc, t)
                    Y[(u, v)][o1][o2] = acc

    m_mat = {}
    for u in range(K - 2):
        for v in range(u + 1, K - 1):
            m_mat[(u, v)] = [[c.AND(q[u][o1], q[v][o2]) for o2 in range(a)] for o1 in range(a)]

    A = [[None] * a for _ in range(K)]

    def add_term(t, s, wire):
        A[t][s] = wire if A[t][s] is None else c.XOR(A[t][s], wire)

    for u in range(K - 2):
        for o1 in range(a):
            for v in range(u + 1, K - 1):
                for o2 in range(a):
                    add_term(u, o1, c.AND(q[v][o2], Y[(u, v)][o1][o2]))
    for v in range(1, K - 1):
        for o2 in range(a):
            for u in range(v):
                for o1 in range(a):
                    add_term(v, o2, c.AND(q[u][o1], Y[(u, v)][o1][o2]))
    for w in range(2, K):
        for o3 in range(a):
            for u in range(w - 1):
                for v in range(u + 1, w):
                    for o1 in range(a):
                        for o2 in range(a):
                            add_term(w, o3, c.AND(m_mat[(u, v)][o1][o2], X[(u, v, w)][o1][o2][o3]))

    outs = [A[t][s] for t in range(K) for s in range(a)]
    return c, X, q, outs


def build_reconstruct_simplex(K, a):
    """Reconstruct circuit of proof.md §4.4 (exact gate count 3*K*a - 1)."""
    m = K * a
    c = Circuit()
    A1 = [c.input() for _ in range(m)]
    A2 = [c.input() for _ in range(m)]
    v_in = [c.input() for _ in range(m)]
    acc = None
    for p in range(m):
        term = c.AND(v_in[p], c.XOR(A1[p], A2[p]))
        acc = term if acc is None else c.XOR(acc, term)
    return c, A1, A2, v_in, acc


# ----------------------------------------------------------------------------- small-case test & zero-exemption ODC/all-wire audits (§8.5)
def _slice(table, x, y, mask):
    out = 0
    if table & 1:
        out |= ~x & ~y
    if table & 2:
        out |= ~x & y
    if table & 4:
        out |= x & ~y
    if table & 8:
        out |= x & y
    return out & mask


def evaluate_sliced(c, columns, outputs, count):
    mask = (1 << count) - 1 if count else 0
    nodes = c.nodes
    val = [0] * (len(nodes) + 2)
    val[ZERO] = 0
    val[ONE] = mask
    for wire, column in zip(c.inputs, columns):
        val[wire] = column & mask
    for i, node in enumerate(nodes):
        kind = node[0]
        if kind == "g":
            tbl = node[1]
            x, y = val[node[2]], val[node[3]]
            if tbl == 6:
                val[i] = x ^ y
            elif tbl == 8:
                val[i] = x & y
            elif tbl == 14:
                val[i] = x | y
            elif tbl == 4:
                val[i] = x & (~y & mask)
            elif tbl == 2:
                val[i] = (~x & mask) & y
            else:
                val[i] = _slice(tbl, x, y, mask)
        elif kind == "not":
            val[i] = (~val[node[1]]) & mask
    return [val[o] & mask for o in outputs], mask


def _single_gate_odc_scan(c, cols, outputs, count):
    """Strict 0-exemption single-gate ODC scan over every live gate."""
    mask = (1 << count) - 1 if count else 0
    nodes = c.nodes
    n_nodes = len(nodes)
    val0 = [0] * (n_nodes + 2)
    val0[ZERO] = 0
    val0[ONE] = mask
    for wire, col in zip(c.inputs, cols):
        val0[wire] = col & mask
    for i, nd in enumerate(nodes):
        if nd[0] == "g":
            val0[i] = _slice(nd[1], val0[nd[2]], val0[nd[3]], mask)
        elif nd[0] == "not":
            val0[i] = (~val0[nd[1]]) & mask
    live = set()
    stk = [w for w in outputs if w >= 0]
    while stk:
        u = stk.pop()
        if u in live:
            continue
        live.add(u)
        nd = nodes[u]
        if nd[0] == "g":
            if nd[2] >= 0:
                stk.append(nd[2])
            if nd[3] >= 0:
                stk.append(nd[3])
        elif nd[0] == "not" and nd[1] >= 0:
            stk.append(nd[1])
    children = [[] for _ in range(n_nodes)]
    for i in live:
        nd = nodes[i]
        if nd[0] == "g":
            if nd[2] >= 0:
                children[nd[2]].append(i)
            if nd[3] >= 0:
                children[nd[3]].append(i)
        elif nd[0] == "not" and nd[1] >= 0:
            children[nd[1]].append(i)
    out_map = {}
    for idx, w in enumerate(outputs):
        out_map.setdefault(w, []).append(idx)
    removable = []
    for g in sorted(live):
        nd = nodes[g]
        if nd[0] == "in":
            continue
        if nd[0] == "not":
            a = nd[1]
            cands = (0, mask, val0[a])
        else:
            a, b = nd[2], nd[3]
            cands = (0, mask, val0[a], (~val0[a]) & mask, val0[b], (~val0[b]) & mask)
        aff = {g}
        stack = [g]
        while stack:
            u = stack.pop()
            for ch in children[u]:
                if ch not in aff:
                    aff.add(ch)
                    stack.append(ch)
        aff_s = sorted(aff)
        aff_o = [idx for u in aff_s for idx in out_map.get(u, ())]
        for cv in cands:
            if cv == val0[g]:
                removable.append(g)
                break
            cur = {g: cv}
            for u in aff_s[1:]:
                un = nodes[u]
                if un[0] == "g":
                    cur[u] = _slice(un[1], cur.get(un[2], val0[un[2]]), cur.get(un[3], val0[un[3]]), mask)
                elif un[0] == "not":
                    cur[u] = (~cur.get(un[1], val0[un[1]])) & mask
            if all(cur[outputs[idx]] == val0[outputs[idx]] for idx in aff_o):
                removable.append(g)
                break
    return removable


def _all_wire_equiv_scan(c, cols, outputs, count):
    """Strict 0-exemption all-wire semantic equality and negation-equality scan across all live gates."""
    mask = (1 << count) - 1 if count else 0
    nodes = c.nodes
    val = [0] * (len(nodes) + 2)
    val[ZERO] = 0
    val[ONE] = mask
    for w, col in zip(c.inputs, cols):
        val[w] = col & mask
    for i, nd in enumerate(nodes):
        if nd[0] == "g":
            val[i] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[i] = (~val[nd[1]]) & mask
    live = set()
    stk = [w for w in outputs if w >= 0]
    while stk:
        u = stk.pop()
        if u in live:
            continue
        live.add(u)
        nd = nodes[u]
        if nd[0] == "g":
            if nd[2] >= 0:
                stk.append(nd[2])
            if nd[3] >= 0:
                stk.append(nd[3])
        elif nd[0] == "not" and nd[1] >= 0:
            stk.append(nd[1])
    seen = {0: (ZERO, False), mask: (ONE, False)}
    for w in c.inputs:
        v = val[w]
        if v not in seen:
            seen[v] = (w, False)
        nv = (~v) & mask
        if nv not in seen:
            seen[nv] = (w, True)
    dups = []
    for i, nd in enumerate(nodes):
        if nd[0] == "in" or i not in live:
            continue
        v = val[i]
        if v in seen:
            dups.append((i, seen[v]))
        if v not in seen:
            seen[v] = (i, False)
        nv = (~v) & mask
        if nv not in seen:
            seen[nv] = (i, True)
    return dups


def _headline_partA_anywire_audit(K, b):
    """EXHAUSTIVE over all C(K, 3) block indices: zero-exemption ANY-WIRE ODC audit of EVERY gate in Part A + acts,
    plus zero-exemption ANY-WIRE ODC audit of all 5 Part-B block templates at offset width b.
    """
    n_blk = C(K, 3)
    w_blk = index_width(n_blk)
    cq, iw, vo = build_index_simplex(K, b)
    r_blk = iw[3 * b :]
    nodes = cq.nodes
    n_nodes = len(nodes)
    # Identify every live gate in the full circuit and confirm ZERO dead gates created!
    reach_all = bytearray(n_nodes)
    stk = [o for o in vo if o >= 0]
    for o in stk:
        reach_all[o] = 1
    while stk:
        u = stk.pop()
        nd = nodes[u]
        if nd[0] == "g":
            for ch in (nd[2], nd[3]):
                if ch >= 0 and not reach_all[ch]:
                    reach_all[ch] = 1
                    stk.append(ch)
        elif nd[0] == "not" and nd[1] >= 0 and not reach_all[nd[1]]:
            reach_all[nd[1]] = 1
            stk.append(nd[1])
    total_gates = sum(1 for nd in nodes if nd[0] in ("g", "not"))
    live_gates = sum(1 for i, nd in enumerate(nodes) if reach_all[i] and nd[0] in ("g", "not"))
    assert total_gates == live_gates, ("dead_gates_in_headline", total_gates - live_gates)

    # Identify all nodes that depend ONLY on r_blk (exact Part A + acts!)
    r_only = bytearray(n_nodes)
    for w in r_blk:
        r_only[w] = 1
    for i, nd in enumerate(nodes):
        if nd[0] == "g":
            a_ok = (nd[2] < 0) or r_only[nd[2]]
            b_ok = (nd[3] < 0) or r_only[nd[3]]
            if a_ok and b_ok:
                r_only[i] = 1
        elif nd[0] == "not":
            if (nd[1] < 0) or r_only[nd[1]]:
                r_only[i] = 1
    # Boundary wires of Part A + acts: r_only wires that feed at least one non-r_only live gate!
    boundary = set()
    for i, nd in enumerate(nodes):
        if not reach_all[i] or r_only[i]:
            continue
        if nd[0] == "g":
            if nd[2] >= 0 and r_only[nd[2]]:
                boundary.add(nd[2])
            if nd[3] >= 0 and r_only[nd[3]]:
                boundary.add(nd[3])
        elif nd[0] == "not" and nd[1] >= 0 and r_only[nd[1]]:
            boundary.add(nd[1])

    partA_gates = [i for i in range(n_nodes) if r_only[i] and reach_all[i] and nodes[i][0] in ("g", "not")]
    partA_wires = list(r_blk) + partA_gates

    # Exhaustive evaluation over ALL n_blk values of r_blk in a single bit-sliced pass!
    mask = (1 << n_blk) - 1
    val = [0] * (n_nodes + 2)
    val[ZERO] = 0
    val[ONE] = mask
    for p, w in enumerate(r_blk):
        blk = ((1 << (1 << p)) - 1) << (1 << p)
        period = 1 << (p + 1)
        v = blk
        cur = period
        while cur < n_blk:
            v |= v << cur
            cur <<= 1
        val[w] = v & mask
    for i in partA_gates:
        nd = nodes[i]
        if nd[0] == "not":
            val[i] = mask ^ val[nd[1]]
        else:
            tbl = nd[1]
            x, y = val[nd[2]], val[nd[3]]
            if tbl == 6:
                val[i] = x ^ y
            elif tbl == 8:
                val[i] = x & y
            elif tbl == 14:
                val[i] = x | y
            elif tbl == 4:
                val[i] = x & (mask ^ y)
            elif tbl == 2:
                val[i] = (mask ^ x) & y
            else:
                val[i] = _slice(tbl, x, y, mask)

    # Reverse adjacency within Part A + acts
    children = [[] for _ in range(n_nodes)]
    for i in partA_gates:
        nd = nodes[i]
        if nd[0] == "g":
            if nd[2] >= 0:
                children[nd[2]].append(i)
            if nd[3] >= 0:
                children[nd[3]].append(i)
        elif nd[0] == "not" and nd[1] >= 0:
            children[nd[1]].append(i)

    # Fast 64-bit word pre-filter (100% exact: only skips pairs already differing on one nonzero word of care!)
    n_words = (n_blk + 63) // 64
    word_mask = (1 << 64) - 1
    val_words = {}
    for w in partA_wires:
        vw = val[w]
        val_words[w] = [(vw >> (64 * j)) & word_mask for j in range(n_words)]

    for g in partA_gates:
        desc = []
        vis = {g}
        q = [g]
        while q:
            u = q.pop()
            for ch in children[u]:
                if ch not in vis:
                    vis.add(ch)
                    desc.append(ch)
                    q.append(ch)
        desc.sort()
        ov = {g: mask ^ val[g]}
        for d in desc:
            dnd = nodes[d]
            if dnd[0] == "not":
                nv = mask ^ ov.get(dnd[1], val[dnd[1]])
            else:
                tbl = dnd[1]
                x = ov.get(dnd[2], val[dnd[2]])
                y = ov.get(dnd[3], val[dnd[3]])
                if tbl == 6:
                    nv = x ^ y
                elif tbl == 8:
                    nv = x & y
                elif tbl == 14:
                    nv = x | y
                elif tbl == 4:
                    nv = x & (mask ^ y)
                elif tbl == 2:
                    nv = (mask ^ x) & y
                else:
                    nv = _slice(tbl, x, y, mask)
            if nv != val[d]:
                ov[d] = nv
        care = 0
        for bnd in boundary:
            if bnd in ov:
                care |= val[bnd] ^ ov[bnd]
        vg = val[g]
        assert care != 0 and (vg & care) != 0 and ((mask ^ vg) & care) != 0, ("headline_const_odc", K, b, g)
        # Pick one 64-bit word index where care is nonzero for O(1) pre-filtering
        hi_bit = care.bit_length() - 1
        wi = hi_bit // 64
        cw = (care >> (64 * wi)) & word_mask
        vg_w = val_words[g][wi]
        for h in partA_wires:
            if h in vis:
                continue
            vh_w = val_words[h][wi]
            diff_w = (vg_w ^ vh_w) & cw
            if diff_w == 0:
                assert ((vg ^ val[h]) & care) != 0, ("headline_wire_odc", K, b, g, h)
            elif diff_w == cw:
                assert ((vg ^ (mask ^ val[h])) & care) != 0, ("headline_neg_wire_odc", K, b, g, h)

    return len(partA_gates), total_gates


SMALL_CASES = [(4, 4), (5, 4), (8, 3), (9, 3), (11, 3)]
PARAMS = [(72, 8)]


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = PARAMS
    per_exh, per_cases = {}, {}
    for K, b in cases:
        bc = {}
        build_index_simplex(K, b, _bc=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((K, b), cnt))
    per_par = {}
    for K, b in target_params:
        bc = {}
        build_index_simplex(K, b, _bc=bc)
        for name, cnt in bc.items():
            per_par[name] = per_par.get(name, 0) + cnt
    missing = sorted(set(per_par) - set(per_exh))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    return [
        {
            "branch": name,
            "exhaustive_firings": per_exh.get(name, 0),
            "params_firings": per_par.get(name, 0),
            "exhaustive_cases": per_cases.get(name, []),
        }
        for name in sorted(set(per_exh) | set(per_par))
    ]


def _direct_simplex_triple(K, b, iv):
    a = 1 << b
    o3 = iv & (a - 1)
    o2 = (iv >> b) & (a - 1)
    o1 = (iv >> (2 * b)) & (a - 1)
    rem = iv >> (3 * b)
    w_s = K - 1
    while C(w_s, 3) > rem:
        w_s -= 1
    rem -= C(w_s, 3)
    v_s = w_s - 1
    while C(v_s, 2) > rem:
        v_s -= 1
    u_s = rem - C(v_s, 2)
    return (u_s, v_s, w_s, o1, o2, o3)


def _verify_e2e_simplex(K, b):
    """Full end-to-end PIR retrieval on built Index + Coin-Mask + Answer_1 + Answer_2 + Reconstruct circuits."""
    a = 1 << b
    m = K * a
    n0 = C(K, 3) * (a ** 3)
    cq, iw, vo = build_index_simplex(K, b)
    ca, _, _, a_outs = build_answer_simplex(K, a)
    assert ca.size(a_outs) == 4 * n0 + 4 * C(K - 1, 2) * (a ** 2) - m
    cr, _, _, _, out_r = build_reconstruct_simplex(K, a)
    assert cr.size([out_r]) == 3 * m - 1

    h = 0x9E3779B97F4A7C15 ^ (K << 8) ^ b
    db_map = {}
    db_flat = []
    for u, v, w in combinations(range(K), 3):
        for o1 in range(a):
            for o2 in range(a):
                for o3 in range(a):
                    h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                    db_map[(u, v, w, o1, o2, o3)] = h
                    db_flat.append(h)

    mk64 = (1 << 64) - 1
    checked = 0
    for iv in range(n0):
        target = db_map[_direct_simplex_triple(K, b, iv)]
        i_cols = [((iv >> p) & 1) for p in range(len(iw))]
        v_bits, _ = evaluate_sliced(cq, i_cols, vo, 1)
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        for zv in (0, (1 << m) - 1, h & ((1 << m) - 1)):
            q1_bits = [((zv >> p) & 1) for p in range(m)]
            q2_bits = [q1_bits[p] ^ v_bits[p] for p in range(m)]
            ans1, _ = evaluate_sliced(ca, db_flat + [mk64 if bit else 0 for bit in q1_bits], a_outs, 64)
            ans2, _ = evaluate_sliced(ca, db_flat + [mk64 if bit else 0 for bit in q2_bits], a_outs, 64)
            got, _ = evaluate_sliced(cr, ans1 + ans2 + [mk64 if bit else 0 for bit in v_bits], [out_r], 64)
            assert got[0] == target, ("e2e_simplex_mismatch", K, b, iv, zv)
            checked += 64
    return checked


def _odc_audits():
    """Run strict 0-exemption single-gate ODC and all-wire semantic equivalence audits inside the theorem range,
    plus exhaustive Part-A+acts ANY-WIRE ODC audit at headline (72, 8).
    """
    audit = {}
    for K, b in ((8, 3), (9, 3), (8, 4)):
        c, iw, vo = build_index_simplex(K, b)
        a = 1 << b
        n_blk = C(K, 3)
        samples = []
        hh = 0x123456789ABCDEF ^ (K * 997 + b)
        for r_blk in range(n_blk):
            for _ in range(max(2, 2048 // n_blk)):
                hh = (hh * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                o1v = (hh >> 16) & (a - 1)
                o2v = (hh >> 28) & (a - 1)
                o3v = (hh >> 40) & (a - 1)
                samples.append(((r_blk * a + o1v) * a + o2v) * a + o3v)
        cols = [0] * len(iw)
        for k, sv in enumerate(samples):
            bit = 1 << k
            for j in range(len(iw)):
                if (sv >> j) & 1:
                    cols[j] |= bit
        rem = _single_gate_odc_scan(c, cols, vo, len(samples))
        dups = _all_wire_equiv_scan(c, cols, vo, len(samples))
        assert not rem, ("query_removable", K, b, rem)
        assert not dups, ("query_all_wire_dups", K, b, dups)
        audit[f"query_{K}_{b}_samples"] = len(samples)
        audit[f"query_{K}_{b}_zero_ex_removable"] = 0
        audit[f"query_{K}_{b}_zero_ex_all_wire_dups"] = 0

    partA_cnt, total_cnt = _headline_partA_anywire_audit(72, 8)
    audit["headline_72_8_partA_exhaustive_blocks"] = C(72, 3)
    audit["headline_72_8_partA_gates_audited"] = partA_cnt
    audit["headline_72_8_total_live_gates"] = total_cnt
    audit["headline_72_8_dead_gates"] = 0
    audit["headline_72_8_zero_ex_anywire_odc_hits"] = 0
    return audit


def small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, PARAMS)
        if verbose:
            for r in cov_rows:
                print(f"  {r['branch']:18s} exh={r['exhaustive_firings']:5d} params={r['params_firings']:6d}")

    checked = 0
    for K, b in cases:
        a = 1 << b
        m = K * a
        n0 = C(K, 3) * (a ** 3)
        cq, iw, vo = build_index_simplex(K, b)
        assert cq.size(vo) == Q_idx(K, b)

        chunk = 2048
        for off in range(0, n0, chunk):
            end = min(n0, off + chunk)
            cnt = end - off
            i_cols = [
                int("".join("1" if ((iv >> p) & 1) else "0" for iv in range(end - 1, off - 1, -1)), 2)
                for p in range(len(iw))
            ]
            exp_v = [0] * m
            for iv in range(end - 1, off - 1, -1):
                u_s, v_s, w_s, o1, o2, o3 = _direct_simplex_triple(K, b, iv)
                pos = (u_s * a + o1, v_s * a + o2, w_s * a + o3)
                bit_pos = iv - off
                for p in pos:
                    exp_v[p] |= 1 << bit_pos
            outs, _ = evaluate_sliced(cq, i_cols, vo, cnt)
            for p in range(m):
                assert outs[p] == exp_v[p], ("v_mismatch", K, b, off, p)
            checked += cnt

    # End-to-end PIR retrieval on (4, 2) + Answer/Reconstruct closed-form gate-count checks on (5, 2) and (6, 2)
    checked += _verify_e2e_simplex(4, 2)
    for K_t, a_t in ((5, 2), (6, 2)):
        n0_t = C(K_t, 3) * (a_t ** 3)
        ca, _, _, ao = build_answer_simplex(K_t, a_t)
        assert ca.size(ao) == 4 * n0_t + 4 * C(K_t - 1, 2) * (a_t ** 2) - K_t * a_t
        cr, _, _, _, ro = build_reconstruct_simplex(K_t, a_t)
        assert cr.size([ro]) == 3 * K_t * a_t - 1

    # Spot-check headline PARAMS
    if regime_cases is None:
        regime_cases = PARAMS if cases is SMALL_CASES else ()
    for K, b in regime_cases:
        a = 1 << b
        m = K * a
        n0 = C(K, 3) * (a ** 3)
        cq, iw, vo = build_index_simplex(K, b)
        assert cq.size(vo) == Q_idx(K, b)
        h = 0x517CC1B727220A95 ^ (K << 16) ^ b
        idxs = [0, 1, a - 1, a, a ** 3 - 1, a ** 3, n0 - 2, n0 - 1]
        while len(idxs) < 128:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            idxs.append(h % n0)
        idxs = sorted(set(idxs))
        cnt = len(idxs)
        i_cols = [
            int("".join("1" if ((iv >> p) & 1) else "0" for iv in reversed(idxs)), 2)
            for p in range(len(iw))
        ]
        outs, _ = evaluate_sliced(cq, i_cols, vo, cnt)
        for k, iv in enumerate(idxs):
            u_s, v_s, w_s, o1, o2, o3 = _direct_simplex_triple(K, b, iv)
            pos = {u_s * a + o1, v_s * a + o2, w_s * a + o3}
            for p in range(m):
                bv = 1 if p in pos else 0
                assert ((outs[p] >> k) & 1) == bv
        checked += cnt

    odc_audit = _odc_audits()
    return checked, odc_audit


# ----------------------------------------------------------------------------- the cost theorem (§0, §5)
def point(K, b, w=W):
    if K < 8 or b < 3:
        raise ValueError("requires integers K >= 8 and b >= 3")
    a = 1 << b
    m = K * a
    n0 = C(K, 3) * (a ** 3)
    R = ceil_div(n0, w)
    GA = 4 * n0 + 4 * C(K - 1, 2) * (a ** 2) - m
    srv = dict(S=n0, R=R, B=R, U=n0, GA=GA, GP=0, Cq=m, Ca=m)
    return dict(
        family="block-3-simplex",
        variant="simplex-pow2-3d-runenc",
        params=dict(K=K, b=b),
        source_stated=True,
        n0=n0,
        servers=[dict(srv), dict(srv)],
        GQ=Q_idx(K, b) + m,
        GR=3 * m - 1,
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(K, b, w) for K, b in PARAMS]


def _yukon_entrypoint():
    import json as _json
    import sys as _sys

    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            Wv = W * s["R"] + s["GA"]
            print(
                p["params"],
                "n0=%d" % p["n0"],
                "W=%d" % Wv,
                "S=%d" % s["S"],
                "C=%d" % (s["Cq"] + s["Ca"]),
                "L=%d" % (p["GQ"] + p["GR"]),
                "P=%d" % (s["S"] + s["GP"]),
            )
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked, odc_audit = small_case_test()
        rows = branch_coverage_report()
        out = {
            "mode": "small_case_test",
            "passed": True,
            "checked": checked,
            "odc_audit": odc_audit,
            "branches_covered": all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0),
            "branch_coverage": rows,
        }
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            K, b = p["params"]["K"], p["params"]["b"]
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"s3K{K}b{b}",
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
