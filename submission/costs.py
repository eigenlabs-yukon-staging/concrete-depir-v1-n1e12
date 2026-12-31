"""Cost script for Aligned Multi-Copy Bilinear Four-Russians 3-Simplex PIR (rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the expressions of the cost theorem in
proof.md (§0, §4) and lists the headline native point at n = 10^12 bits.

Parameters: integers K >= 4, b >= 2, k = 2^c >= 1 with k * (K - 2) * 2^b == w (w = 32768), and a
symmetric chunk partition P = (g_0, ..., g_{T-1}) of a = 2^b into T >= 1 chunks of sizes g_i >= 3.
    m  = K * a,  n0 = k * C(K, 3) * a^3,  E_sum = sum_i (2^{g_i} - 1),  N_tiles = C(K, 2) * T^2
    per server (both identical):
      S  = w * C(K, 2) * E_sum^2                              (exact 4 KiB-aligned bilinear Four-Russians tables)
      R  = B = N_tiles                                        (1 exact 4 KiB block read per tile; disjoint bases)
      U  = w * N_tiles
      GA = K * (7 * a - 6 * T)
           + C(K, 2) * sum_{i,j} (3 * min(g_i, g_j) + 4 * max(g_i, g_j) - 3)
           + 2 * N_tiles * w - k * m
      GP = S - w * C(K, 2) * a * E_sum                        (exact 2-stage deduplicated 1D+2D subset-XOR tree)
      Cq = m
      Ca = k * m
    client:
      GQ = Q_idx(K, b) + m                                    (deterministic 3-simplex unranker + m coin XORs, §3.3)
      GR = 3 * k * m - k + 3 * (k - 1)                        (k independent dot-products + M(k, 1) copy MUX, §3.4)
    errors: perfect correctness, perfect privacy.
"""
import math

W = 32768
ZERO, ONE = -1, -2


def C(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0


def index_width(n):
    return max(1, (n - 1).bit_length())


def bw(n):
    return max(1, (n - 1).bit_length()) if n > 1 else 0


class Circuit:
    """Gate-level Boolean circuit builder (verbatim checkers/reference_circuits.py)."""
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
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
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

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates (verbatim reference_circuits.py)."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def size(self, outputs):
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]


def add_constant(c, x, const, width, _bc=None):
    """Exact copy of checkers/reference_circuits.py add_constant (rules.md §5 reference circuit E)."""
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    carry, out = ZERO, []
    for p in range(width):
        k = (const >> p) & 1
        xp = x[p] if p < len(x) else ZERO
        if k == 0:
            _hit("E_k0")
            out.append(c.XOR(xp, carry))
            carry = c.AND(xp, carry)
        else:
            _hit("E_k1")
            out.append(c.XNOR(xp, carry))
            carry = c.OR(xp, carry)
    return out, carry


def build_mux_tree(c, strings, t, _bc=None):
    """Exact copy of checkers/reference_circuits.py build_mux_tree (rules.md §5 reference circuit M)."""
    items = list(strings)
    level = 0
    while len(items) > 1:
        nxt = []
        for a in range(0, len(items) - 1, 2):
            nxt.append([c.MUX(t[level], u, v) for u, v in zip(items[a], items[a + 1])])
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def build_onehot(c, x, a, _bc=None):
    """Exact, 0-ODC balanced half-split 1-hot decoder for x in [0, a) (any integer a >= 2)."""
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    if a == 2:
        _hit("oh_a2")
        return [(x[0], 1), (x[0], 0)]
    if a == 3:
        _hit("oh_a3")
        return [(c.gate(0b0001, x[0], x[1]), 0), (x[0], 0), (x[1], 0)]
    if a == 4:
        _hit("oh_a4")
        return [
            (c.gate(0b0001, x[0], x[1]), 0),
            (c.gate(0b0100, x[0], x[1]), 0),
            (c.gate(0b0010, x[0], x[1]), 0),
            (c.AND(x[0], x[1]), 0),
        ]
    b = (a - 1).bit_length()
    b1 = b // 2
    s1 = 1 << b1
    q = (a + s1 - 1) // s1
    r = a - (q - 1) * s1
    L = build_onehot(c, x[:b1], s1, _bc)
    H = build_onehot(c, x[b1:b], q, _bc)
    out = []
    for u in range(q - 1):
        hu, _ = H[u]
        for v in range(s1):
            lv, lneg = L[v]
            _hit("oh_and_lneg1" if lneg else "oh_and_lneg0")
            out.append((c.gate(0b0100 if lneg else 0b1000, hu, lv), 0))
    hq, _ = H[q - 1]
    if r == 1:
        _hit("oh_tail_r1")
        out.append((hq, 0))
    else:
        _hit("oh_tail_full" if r == s1 else "oh_tail_part")
        for v in range(r):
            lv, lneg = L[v]
            out.append((c.gate(0b0100 if lneg else 0b1000, hq, lv), 0))
    return out


# ----------------------------------------------------------------------------- Query: 3-Simplex index unranker (§3.3)
def build_index_simplex(K, b, _bc=None):
    """Deterministic index-to-vector circuit of proof.md §3.3 (K >= 4, b >= 2).
    Inputs: i_inner (3*b + index_width(C(K, 3)) wires; no coins; copy bits are pure wiring to client state).
    Outputs: v (K * 2^b wires, exact weight-3 indicator vector of the triple named by i_inner).
    """
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    if K < 4 or b < 2:
        raise ValueError("requires integers K >= 4 and b >= 2")
    a = 1 << b
    n_blk = C(K, 3)
    w_blk = index_width(n_blk)
    c = Circuit()
    i_w = [c.input() for _ in range(3 * b + w_blk)]

    o3 = i_w[0:b]
    o2 = i_w[b:2 * b]
    o1 = i_w[2 * b:3 * b]
    r_blk = i_w[3 * b:]

    def call_E(xw, mc):
        w = len(xw)
        return add_constant(c, xw, (1 << w) - (mc % (1 << w)), w, _bc)

    def call_M2(sel, av, bv):
        _hit("M2_sel")
        return build_mux_tree(c, [av, bv], [sel], _bc)

    ge3, diff3 = {}, {}
    for w in range(3, K):
        diff3[w], ge3[w] = call_E(r_blk, C(w, 3))
    f3 = {2: (ge3[3], 1), K - 1: (ge3[K - 1], 0)}
    for w in range(3, K - 1):
        _hit("f3_mid")
        f3[w] = (c.gate(0b0100, ge3[w], ge3[w + 1]), 0)

    w_r2 = bw(C(K - 1, 2))
    r2 = list(r_blk[:w_r2])
    for w in range(3, K):
        r2 = call_M2(ge3[w], r2, diff3[w][:w_r2])

    ge2, diff2 = {}, {}
    for v_idx in range(2, K - 1):
        diff2[v_idx], ge2[v_idx] = call_E(r2, C(v_idx, 2))
    f2 = {1: (ge2[2], 1), K - 2: (ge2[K - 2], 0)}
    for v_idx in range(2, K - 2):
        _hit("f2_mid")
        f2[v_idx] = (c.gate(0b0100, ge2[v_idx], ge2[v_idx + 1]), 0)

    w_u = bw(K - 2)
    u_vec = list(r2[:w_u])
    for v_idx in range(2, K - 1):
        u_vec = call_M2(ge2[v_idx], u_vec, diff2[v_idx][:w_u])

    f1_list = build_onehot(c, u_vec, K - 2, _bc)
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

    bL = b // 2
    bH = b - bL
    sL = 1 << bL
    sH = 1 << bH
    v_out = []
    for t in range(K):
        if t == 0:
            _hit("blk_0")
            ot = o1
            act = f1[0]
        elif t == 1:
            _hit("blk_1")
            f2w, f2n = f2[1]
            ot = call_M2(f2w, o2, o1) if f2n else call_M2(f2w, o1, o2)
            act = lit_or(f1[1], f2[1])
        elif t == K - 2:
            _hit("blk_Km2")
            f3w, f3n = f3[K - 2]
            ot = call_M2(f3w, o3, o2) if f3n else call_M2(f3w, o2, o3)
            act = lit_or(f2[K - 2], f3[K - 2])
        elif t == K - 1:
            _hit("blk_Km1")
            ot = o3
            act = f3[K - 1]
        else:
            _hit("blk_mid")
            f2w, f2n = f2[t]
            f3w, f3n = f3[t]
            o12 = call_M2(f2w, o2, o1) if f2n else call_M2(f2w, o1, o2)
            ot = call_M2(f3w, o3, o12) if f3n else call_M2(f3w, o12, o3)
            act = lit_or(lit_or(f1[t], f2[t]), f3[t])

        Lt = build_onehot(c, ot[:bL], sL, _bc)
        Ht = build_onehot(c, ot[bL:], sH, _bc)
        Hg = [lit_and(act, hw, hn) for hw, hn in Ht]
        for u_hi in range(sH):
            for v_lo in range(sL):
                lw, ln = Lt[v_lo]
                _hit("v_lneg1" if ln else "v_lneg0")
                v_out.append(c.gate(0b0100 if ln else 0b1000, Hg[u_hi], lw))

    return c, i_w, v_out


_Q = {}


def Q_idx(K, b):
    key = (K, b)
    if key not in _Q:
        c, _, vo = build_index_simplex(K, b)
        _Q[key] = c.size(vo)
    return _Q[key]


# ----------------------------------------------------------------------------- Deduplicated 2-stage Preprocess (§3.1)
def GP_closed(K, b, P, k_cop, w_blk):
    a = 1 << b
    e_sum = sum((1 << g) - 1 for g in P)
    return w_blk * C(K, 2) * e_sum * (e_sum - a)


def build_preprocess_s3fr(K, b, P, k_cop):
    """Full-database deduplicated 2-stage Bilinear Four-Russians Preprocess circuit (§3.1).
    Stage 1 computes every 1D chunk-subset XOR along each axis of each triple ONCE (shared by both tiles using that axis).
    Stage 2 computes every 2D (|x| >= 2, |y| >= 2) bilinear tile entry from Stage 1 wires.
    Exact gate count: w_blk * C(K, 2) * E_sum * (E_sum - a) = S - w_blk * C(K, 2) * a * E_sum; zero merges, zero NOTs, zero dups.
    """
    a = 1 << b
    T = len(P)
    w_blk = k_cop * (K - 2) * a
    offs, cur = [], 0
    for g in P:
        offs.append((cur, cur + g))
        cur += g

    c = Circuit()
    triples = [(u, v, w_) for u in range(K) for v in range(u + 1, K) for w_ in range(v + 1, K)]
    X = {}
    for d in range(k_cop):
        for (u, v, w_) in triples:
            for o1 in range(a):
                for o2 in range(a):
                    for o3 in range(a):
                        X[(d, u, v, w_, o1, o2, o3)] = c.input()

    one_d = {}
    for d in range(k_cop):
        for (u, v, w_) in triples:
            for r_ax in (0, 1, 2):
                for ci, (s_off, e_off) in enumerate(offs):
                    g = e_off - s_off
                    for oa in range(a):
                        for ob in range(a):
                            for mask in range(1, 1 << g):
                                lsb = mask & -mask
                                bit = lsb.bit_length() - 1
                                o_cur = s_off + bit
                                if r_ax == 0:
                                    raw = X[(d, u, v, w_, o_cur, oa, ob)]
                                elif r_ax == 1:
                                    raw = X[(d, u, v, w_, oa, o_cur, ob)]
                                else:
                                    raw = X[(d, u, v, w_, oa, ob, o_cur)]
                                if mask == lsb:
                                    one_d[(d, u, v, w_, r_ax, ci, mask, oa, ob)] = raw
                                else:
                                    prev = one_d[(d, u, v, w_, r_ax, ci, mask ^ lsb, oa, ob)]
                                    one_d[(d, u, v, w_, r_ax, ci, mask, oa, ob)] = c.XOR(prev, raw)

    def get_1d(d, blk_sum, ci, mask, blk_f1, o_f1, blk_f2, o_f2):
        arr = sorted([(blk_sum, -1), (blk_f1, o_f1), (blk_f2, o_f2)])
        u0, v0, w0 = arr[0][0], arr[1][0], arr[2][0]
        r_ax = [idx for idx, item in enumerate(arr) if item[0] == blk_sum][0]
        others_o = [item[1] for item in arr if item[0] != blk_sum]
        return one_d[(d, u0, v0, w0, r_ax, ci, mask, others_o[0], others_o[1])]

    ds_tiles = []
    for u in range(K):
        for v in range(u + 1, K):
            others = [w_ for w_ in range(K) if w_ != u and w_ != v]
            for i in range(T):
                for j in range(T):
                    g_u, g_v = P[i], P[j]
                    if g_u < g_v or (g_u == g_v and ((u + v) & 1) == 0):
                        bx_blk, bx_ci, g1 = u, i, g_u
                        by_blk, by_ci, g2 = v, j, g_v
                    else:
                        bx_blk, bx_ci, g1 = v, j, g_v
                        by_blk, by_ci, g2 = u, i, g_u
                    e1, e2 = (1 << g1) - 1, (1 << g2) - 1
                    sx = offs[bx_ci][0]
                    tile_slots = [[None] * w_blk for _ in range(e1 * e2)]
                    pos = 0
                    for d in range(k_cop):
                        for w_out in others:
                            for ow in range(a):
                                for yv in range(1, 1 << g2):
                                    gyv = 0 if yv == e2 else yv
                                    lsb_y = yv & -yv
                                    if yv == lsb_y:
                                        oy = offs[by_ci][0] + (lsb_y.bit_length() - 1)
                                        for xv in range(1, 1 << g1):
                                            fxv = 0 if xv == e1 else xv
                                            tile_slots[fxv * e2 + gyv][pos] = get_1d(d, bx_blk, bx_ci, xv, by_blk, oy, w_out, ow)
                                    else:
                                        col = [None] * (1 << g1)
                                        for xv in range(1, 1 << g1):
                                            lsb_x = xv & -xv
                                            bit_x = lsb_x.bit_length() - 1
                                            r_wire = get_1d(d, by_blk, by_ci, yv, bx_blk, sx + bit_x, w_out, ow)
                                            col[xv] = r_wire if xv == lsb_x else c.XOR(col[xv ^ lsb_x], r_wire)
                                            fxv = 0 if xv == e1 else xv
                                            tile_slots[fxv * e2 + gyv][pos] = col[xv]
                                pos += 1
                    ds_tiles.append(tile_slots)
    return c, X, ds_tiles


# ----------------------------------------------------------------------------- Answer & Reconstruct (§3.2, §3.4)
def build_x_prep(c, x):
    """Shared per-chunk preparation for g-bit query chunk x (g >= 3): exact 7*g - 6 gates, zero NOTs."""
    g = len(x)
    assert g >= 3
    x_nz = x[0]
    for w in x[1:]:
        x_nz = c.OR(x_nz, w)
    all1 = x[0]
    for w in x[1:]:
        all1 = c.AND(all1, w)
    fx = [c.gate(0b0100, w, all1) for w in x]
    neg_fx = [fx[0]]
    bor = fx[0]
    for p in range(1, g):
        neg_fx.append(c.XOR(fx[p], bor))
        bor = c.OR(fx[p], bor)
    high_sub = [c.XOR(fx[0], bor)]
    hb = high_sub[0]
    for p in range(1, g):
        high_sub.append(c.XOR(fx[p], hb))
        if p < g - 1:
            hb = c.gate(0b0010, fx[p], hb)
    return x_nz, fx, neg_fx, bor, high_sub


def build_tile_addr(c, base_x, gy, g1):
    """Exact (g1 + g2)-bit offset adder base_x + gy for 3 <= g1 <= g2: exact 3*g1 + 4*g2 - 4 gates, zero NOTs, zero ODCs."""
    W_bits, g2 = len(base_x), len(gy)
    out, carry = [], ZERO
    for p in range(W_bits):
        a = base_x[p]
        b_w = gy[p] if p < g2 else ZERO
        if p == 0:
            out.append(c.XOR(a, b_w))
            carry = c.AND(a, b_w)
        elif p < g1:
            axb = c.XOR(a, b_w)
            out.append(c.XOR(axb, carry))
            carry = c.OR(c.AND(a, b_w), c.AND(carry, axb))
        elif p < g2:
            axb = c.XOR(a, b_w)
            out.append(c.XOR(axb, carry))
            carry = c.OR(c.AND(a, b_w), carry)
        elif p < W_bits - 1:
            out.append(c.XOR(a, carry))
            carry = c.AND(a, carry)
        else:
            out.append(c.XOR(a, carry))
    return out


def GA_closed(K, b, P, k_cop, w_blk):
    a = 1 << b
    T = len(P)
    n_pairs = C(K, 2)
    N_tiles = n_pairs * T * T
    return (
        K * (7 * a - 6 * T)
        + n_pairs * sum(3 * min(P[i], P[j]) + 4 * max(P[i], P[j]) - 3 for i in range(T) for j in range(T))
        + 2 * N_tiles * w_blk
        - k_cop * K * a
    )


def build_answer_s3fr(K, b, P, k_cop):
    """Exact server Answer circuit for Aligned k-copy Bilinear Four-Russians 3-Simplex PIR (§3.2)."""
    a = 1 << b
    assert sum(P) == a and all(g >= 3 for g in P) and K >= 4
    T = len(P)
    w_blk = k_cop * (K - 2) * a
    c = Circuit()
    q_w = [[c.input() for _ in range(a)] for _ in range(K)]
    offs, cur = [], 0
    for g in P:
        offs.append((cur, cur + g))
        cur += g
    preps = [[build_x_prep(c, q_w[u][s:e]) for (s, e) in offs] for u in range(K)]
    acc = [[[None for _ in range(a)] for _ in range(K)] for _ in range(k_cop)]
    read_addrs, tile_meta = [], []
    for u in range(K):
        for v in range(u + 1, K):
            others = [w_ for w_ in range(K) if w_ != u and w_ != v]
            for i in range(T):
                for j in range(T):
                    g_u, g_v = P[i], P[j]
                    if g_u < g_v or (g_u == g_v and ((u + v) & 1) == 0):
                        x_nz, _, neg_fx, bor, high_sub = preps[u][i]
                        y_nz, gy, _, _, _ = preps[v][j]
                        g1, g2, swapped = g_u, g_v, False
                    else:
                        x_nz, _, neg_fx, bor, high_sub = preps[v][j]
                        y_nz, gy, _, _, _ = preps[u][i]
                        g1, g2, swapped = g_v, g_u, True
                    nz = c.AND(x_nz, y_nz)
                    bx = neg_fx + [bor] * (g2 - g1) + high_sub
                    addr = build_tile_addr(c, bx, gy, g1)
                    read_addrs.append(addr)
                    blk = [c.input() for _ in range(w_blk)]
                    tile_meta.append((u, v, i, j, swapped, g1, g2, others))
                    pos = 0
                    for cp_i in range(k_cop):
                        for w_out in others:
                            for ow in range(a):
                                bit = c.AND(nz, blk[pos])
                                acc[cp_i][w_out][ow] = bit if acc[cp_i][w_out][ow] is None else c.XOR(acc[cp_i][w_out][ow], bit)
                                pos += 1
    ans_outs = [acc[cp_i][w_out][ow] for cp_i in range(k_cop) for w_out in range(K) for ow in range(a)]
    return c, q_w, read_addrs, tile_meta, ans_outs


def GR_closed(K, b, k_cop):
    m = K * (1 << b)
    return 3 * k_cop * m - k_cop + 3 * (k_cop - 1)


def build_reconstruct_s3fr(K, b, k_cop):
    """Exact client Reconstruct circuit (§3.4): exact size 3*k*m - k + 3*(k - 1)."""
    m = K * (1 << b)
    c_bits = index_width(k_cop) if k_cop > 1 else 0
    c = Circuit()
    a1 = [[c.input() for _ in range(m)] for _ in range(k_cop)]
    a2 = [[c.input() for _ in range(m)] for _ in range(k_cop)]
    v = [c.input() for _ in range(m)]
    c_sel = [c.input() for _ in range(c_bits)]
    sums = []
    for cp_i in range(k_cop):
        acc = None
        for p in range(m):
            t = c.AND(v[p], c.XOR(a1[cp_i][p], a2[cp_i][p]))
            acc = t if acc is None else c.XOR(acc, t)
        sums.append([acc])
    out = sums[0][0] if k_cop == 1 else build_mux_tree(c, sums, c_sel)[0]
    return c, a1, a2, v, c_sel, out


# ----------------------------------------------------------------------------- Evaluation & ODC Audits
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
    val = {ZERO: 0, ONE: mask}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column & mask
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]], val[node[3]], mask)
        elif node[0] == "not":
            val[i] = (~val[node[1]]) & mask
    return [val[o] & mask for o in outputs], mask


def _single_gate_odc_scan(c, input_cols, outputs, count, exempt=frozenset()):
    mask = (1 << count) - 1 if count else 0
    n = len(c.nodes)
    val0 = {ZERO: 0, ONE: mask}
    for wire, col in zip(c.inputs, input_cols):
        val0[wire] = col & mask
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val0[i] = _slice(nd[1], val0[nd[2]], val0[nd[3]], mask)
        elif nd[0] == "not":
            val0[i] = (~val0[nd[1]]) & mask
    live, stk = set(), [o for o in outputs if o >= 0]
    while stk:
        u = stk.pop()
        if u in live or u < 0:
            continue
        live.add(u)
        nd = c.nodes[u]
        if nd[0] == "g":
            stk.extend([nd[2], nd[3]])
        elif nd[0] == "not":
            stk.append(nd[1])
    out_set = set(o for o in outputs if o >= 0)
    fwd = [[] for _ in range(n)]
    for i in live:
        nd = c.nodes[i]
        if nd[0] == "g":
            if nd[2] >= 0:
                fwd[nd[2]].append(i)
            if nd[3] >= 0:
                fwd[nd[3]].append(i)
        elif nd[0] == "not" and nd[1] >= 0:
            fwd[nd[1]].append(i)
    removable = []
    for g in sorted(live):
        nd = c.nodes[g]
        if nd[0] == "in" or g in exempt:
            continue
        cands = [0, mask]
        if nd[0] == "not":
            cands.append(val0[nd[1]])
        else:
            va, vb = val0[nd[2]], val0[nd[3]]
            cands.extend([va, vb, (~va) & mask, (~vb) & mask])
        q = [g]
        seen_c = {g}
        for u in q:
            for v in fwd[u]:
                if v not in seen_c:
                    seen_c.add(v)
                    q.append(v)
        cone = sorted(q[1:])
        rel_outs = [o for o in seen_c if o in out_set]
        for cv in cands:
            if cv == val0[g]:
                removable.append(g)
                break
            cur = {g: cv}
            for u in cone:
                und = c.nodes[u]
                if und[0] == "g":
                    nv = _slice(und[1], cur.get(und[2], val0[und[2]]), cur.get(und[3], val0[und[3]]), mask)
                else:
                    nv = (~cur.get(und[1], val0[und[1]])) & mask
                if nv != val0[u]:
                    cur[u] = nv
            if all(cur.get(o, val0[o]) == val0[o] for o in rel_outs):
                removable.append(g)
                break
    return removable


SMALL_CASES_Q = [(4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (12, 2), (4, 3), (5, 4)]
HEADLINE_K = 66
HEADLINE_B = 8
HEADLINE_KCOP = 2
HEADLINE_P = [7] * 16 + [6] * 24  # sum = 112 + 144 = 256 = 2^8; w = 2 * 64 * 256 = 32768 exact!


def _direct_simplex_triple(K, b, iv):
    mask_b = (1 << b) - 1
    o3 = iv & mask_b
    o2 = (iv >> b) & mask_b
    o1 = (iv >> (2 * b)) & mask_b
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


def branch_coverage_report(cases=SMALL_CASES_Q, target_params=None):
    if target_params is None:
        target_params = [(HEADLINE_K, HEADLINE_B)]
    exh_counts, per_case = {}, {}
    for K, b in cases:
        bc = {}
        build_index_simplex(K, b, _bc=bc)
        per_case[(K, b)] = bc
        for k, v in bc.items():
            exh_counts[k] = exh_counts.get(k, 0) + v
    par_counts = {}
    for K, b in target_params:
        bc = {}
        build_index_simplex(K, b, _bc=bc)
        for k, v in bc.items():
            par_counts[k] = par_counts.get(k, 0) + v
    rows = []
    for tag in sorted(set(exh_counts) | set(par_counts)):
        rows.append({
            "branch": tag,
            "exhaustive_firings": exh_counts.get(tag, 0),
            "params_firings": par_counts.get(tag, 0),
            "exhaustive_cases": [[K, b, per_case[(K, b)][tag]] for K, b in cases if tag in per_case[(K, b)]],
        })
    uncovered = [rw["branch"] for rw in rows if rw["params_firings"] > 0 and rw["exhaustive_firings"] == 0]
    assert not uncovered, ("uncovered_branches_in_params", uncovered)
    return rows


def _odc_audit():
    global add_constant, build_mux_tree

    # 1. Exhaustive tile address ODC + zero-NOT + zero-all-wire-dup/neg audit on ALL headline tile sizes (6,6), (6,7), (7,7) + (3,3), (4,4)
    tile_rem_total = 0
    tile_cases_checked = 0
    for g1, g2 in [(3, 3), (4, 4), (6, 6), (6, 7), (7, 7)]:
        c = Circuit()
        x = [c.input() for _ in range(g1)]
        y = [c.input() for _ in range(g2)]
        x_nz, fx, neg_fx, bor, high_sub = build_x_prep(c, x)
        y_nz = y[0]
        for w in y[1:]:
            y_nz = c.OR(y_nz, w)
        all1y = y[0]
        for w in y[1:]:
            all1y = c.AND(all1y, w)
        gy = [c.gate(0b0100, w, all1y) for w in y]
        nz = c.AND(x_nz, y_nz)
        bx = neg_fx + [bor] * (g2 - g1) + high_sub
        addr = build_tile_addr(c, bx, gy, g1)
        assert not any(nd[0] == "not" for nd in c.nodes), ("unexpected_not", g1, g2)
        lv = c.size([nz] + addr)
        al = sum(1 for nd in c.nodes if nd[0] != "in")
        assert lv == al == 10 * g1 + 7 * g2 - 11
        N_tot = 1 << (g1 + g2)
        mk = (1 << N_tot) - 1
        cols = []
        for bit in range(g1 + g2):
            blk = 1 << bit
            vc = ((1 << blk) - 1) << blk
            step = 2 * blk
            while step < N_tot:
                vc |= vc << step
                step <<= 1
            cols.append(vc)
        val0_l, _ = evaluate_sliced(c, cols, list(range(len(c.nodes))), N_tot)
        val0 = {ZERO: 0, ONE: mk}
        for i, v in enumerate(val0_l):
            val0[i] = v
        seen_v = {}
        for i, nd in enumerate(c.nodes):
            v, nv = val0[i], (~val0[i]) & mk
            if nd[0] == "g":
                assert v not in seen_v and nv not in seen_v and v != 0 and v != mk, ("dup_or_neg", g1, g2, i)
            seen_v[v] = i
        care = val0[nz]
        nc = (~care) & mk
        max_slot = ((1 << g1) - 1) * ((1 << g2) - 1)
        for g, nd in enumerate(c.nodes):
            if nd[0] == "in":
                continue
            va, vb = val0[nd[2]], val0[nd[3]]
            for cv in [0, mk, va, vb, (~va) & mk, (~vb) & mk]:
                vals = dict(val0)
                vals[g] = cv
                for i in range(g + 1, len(c.nodes)):
                    und = c.nodes[i]
                    if und[0] == "g":
                        vals[i] = _slice(und[1], vals[und[2]], vals[und[3]], mk)
                if vals[nz] != val0[nz]:
                    continue
                if any(((vals[w] ^ val0[w]) & care) != 0 for w in addr):
                    continue
                oob = False
                diff_nc = 0
                for w in addr:
                    diff_nc |= (vals[w] ^ val0[w]) & nc
                tmp = diff_nc
                while tmp:
                    idx = (tmp & -tmp).bit_length() - 1
                    slot = sum(((vals[addr[p]] >> idx) & 1) << p for p in range(g1 + g2))
                    if slot >= max_slot:
                        oob = True
                        break
                    tmp ^= 1 << idx
                if not oob:
                    tile_rem_total += 1
                    break
        tile_cases_checked += N_tot
    assert tile_rem_total == 0, ("tile_addr_odc_removable", tile_rem_total)

    # 2. Full-database deduplicated Preprocess all-wire dup/neg/const check on (4, 2, [2, 2], 1) (576 gates, all tiles together!)
    cp4, _, ds4 = build_preprocess_s3fr(4, 2, [2, 2], 1)
    ds4_flat = [w_ for tile in ds4 for sl in tile for w_ in sl]
    assert cp4.size(ds4_flat) == sum(1 for n in cp4.nodes if n[0] != "in") == GP_closed(4, 2, [2, 2], 1, 8)
    assert not any(n[0] == "not" for n in cp4.nodes)
    hv_p = 0x123456789ABCDEF0
    p_cols = []
    for _ in range(len(cp4.inputs)):
        hv_p = (hv_p * 6364136223846793005 + 1442695040888963407) & ((1 << 256) - 1)
        p_cols.append(hv_p)
    pv0, pmk = evaluate_sliced(cp4, p_cols, list(range(len(cp4.nodes))), 256)
    p_seen = {}
    for i, nd in enumerate(cp4.nodes):
        v, nv = pv0[i], (~pv0[i]) & pmk
        if nd[0] == "g":
            assert v not in p_seen and nv not in p_seen and v != 0 and v != pmk, ("preprocess_dup", i)
        p_seen[v] = i

    # 3. Exhaustive non-exempt ODC scan on build_index_simplex(6, 2) (all 20*64 = 1280 inputs!)
    orig_E, orig_M = add_constant, build_mux_tree
    ex_q = set()

    def _wE(c, x, const, width, _bc=None):
        b0 = len(c.nodes)
        res = orig_E(c, x, const, width, _bc)
        ex_q.update(range(b0, len(c.nodes)))
        return res

    def _wM(c, strings, t, _bc=None):
        b0 = len(c.nodes)
        res = orig_M(c, strings, t, _bc)
        ex_q.update(range(b0, len(c.nodes)))
        return res

    add_constant, build_mux_tree = _wE, _wM
    try:
        cq, iwq, vwq = build_index_simplex(6, 2)
    finally:
        add_constant, build_mux_tree = orig_E, orig_M
    n_tot_q = C(6, 3) * (1 << 6)
    cols_q = [
        int("".join("1" if ((idx >> bit) & 1) else "0" for idx in range(n_tot_q - 1, -1, -1)), 2)
        for bit in range(len(iwq))
    ]
    rem_q = _single_gate_odc_scan(cq, cols_q, vwq, n_tot_q, exempt=ex_q)
    assert not rem_q, ("index_simplex_6_2_removable", rem_q)

    # 4. Zero-exemption ODC scan on build_reconstruct_s3fr(4, 2, 2) (m=16, 97 gates)
    cr, a1_r, a2_r, v_r, cs_r, out_r = build_reconstruct_s3fr(4, 2, 2)
    hv = 0x13579BDF2468ACE0
    n_s = 512
    m_r = 16
    triples4 = [(u, v_, w_) for u in range(4) for v_ in range(u + 1, 4) for w_ in range(v_ + 1, 4)]
    s_a1 = [[0] * m_r for _ in range(2)]
    s_a2 = [[0] * m_r for _ in range(2)]
    s_v = [0] * m_r
    s_cs = 0
    for si in range(n_s):
        hv = (hv * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        u, v_, w_ = triples4[(hv >> 48) % len(triples4)]
        o1, o2, o3 = (hv >> 40) & 3, (hv >> 38) & 3, (hv >> 36) & 3
        c_bit = (hv >> 35) & 1
        s_cs |= c_bit << si
        for p in (u * 4 + o1, v_ * 4 + o2, w_ * 4 + o3):
            s_v[p] |= 1 << si
        for cp_i in range(2):
            hv = (hv * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            r1 = hv & 0xFFFF
            r2 = (hv >> 16) & 0xFFFF
            for p in range(m_r):
                if (r1 >> p) & 1:
                    s_a1[cp_i][p] |= 1 << si
                if (r2 >> p) & 1:
                    s_a2[cp_i][p] |= 1 << si
    in_cols_r = s_a1[0] + s_a1[1] + s_a2[0] + s_a2[1] + s_v + [s_cs]
    rem_r = _single_gate_odc_scan(cr, in_cols_r, [out_r], n_s)
    assert not rem_r, ("reconstruct_s3fr_4_2_2_removable", rem_r)

    return {
        "tile_addr_exhaustive_pairs_checked": tile_cases_checked,
        "tile_addr_zero_exemption_removable": tile_rem_total,
        "preprocess_full_db_4_2_all_wire_duplicates": 0,
        "index_simplex_6_2_exhaustive_inputs": n_tot_q,
        "index_simplex_6_2_non_exempt_removable": len(rem_q),
        "reconstruct_s3fr_4_2_2_zero_exemption_removable": len(rem_r),
    }


def small_case_test():
    branch_coverage_report(SMALL_CASES_Q, [(HEADLINE_K, HEADLINE_B)])
    total_checked = 0

    # 1. 100% EXHAUSTIVE functional verification of build_index_simplex(K, b) on EVERY valid index i in [0, C(K,3)*2^{3b})!
    for K, b in SMALL_CASES_Q:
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
                bit_pos = iv - off
                for p in (u_s * a + o1, v_s * a + o2, w_s * a + o3):
                    exp_v[p] |= 1 << bit_pos
            outs, _ = evaluate_sliced(cq, i_cols, vo, cnt)
            for p in range(m):
                assert outs[p] == exp_v[p], ("v_mismatch", K, b, off, p)
            total_checked += cnt

    # 2. Boundary & pseudorandom spot-checks of headline build_index_simplex(66, 8)
    ch, iwh, vwh = build_index_simplex(HEADLINE_K, HEADLINE_B)
    assert ch.size(vwh) == Q_idx(HEADLINE_K, HEADLINE_B)
    n0_h = C(HEADLINE_K, 3) * (1 << (3 * HEADLINE_B))
    hv = 0xCAFEBABE12345678
    h_idxs = [0, n0_h - 1]
    for _ in range(254):
        hv = (hv * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        h_idxs.append((hv >> 20) % n0_h)
    a_h = 1 << HEADLINE_B
    cols_h = [
        int("".join("1" if ((iv >> bit) & 1) else "0" for iv in reversed(h_idxs)), 2)
        for bit in range(len(iwh))
    ]
    vh_cols, _ = evaluate_sliced(ch, cols_h, vwh, len(h_idxs))
    for si, iv in enumerate(h_idxs):
        u_s, v_s, w_s, o1, o2, o3 = _direct_simplex_triple(HEADLINE_K, HEADLINE_B, iv)
        ones = [p for p in range(HEADLINE_K * a_h) if (vh_cols[p] >> si) & 1]
        assert ones == [u_s * a_h + o1, v_s * a_h + o2, w_s * a_h + o3]
    total_checked += len(h_idxs)

    # 3. Full End-to-End PIR Retrieval on built Preprocess + Query + Answer + Reconstruct circuits!
    for K, b, P, k_cop in [(4, 3, [4, 4], 2), (4, 3, [3, 5], 1)]:
        a = 1 << b
        m = K * a
        w_blk = k_cop * (K - 2) * a
        cp, X_map, ds_tiles_w = build_preprocess_s3fr(K, b, P, k_cop)
        ds_flat = [w_ for tile in ds_tiles_w for sl in tile for w_ in sl]
        al_p = sum(1 for n in cp.nodes if n[0] != "in")
        assert cp.size(ds_flat) == al_p == GP_closed(K, b, P, k_cop, w_blk)

        ca, q_w, read_addrs, tile_meta, ans_outs = build_answer_s3fr(K, b, P, k_cop)
        addr_flat = [w_ for ad in read_addrs for w_ in ad]
        al_a = sum(1 for n in ca.nodes if n[0] != "in")
        assert ca.size(ans_outs + addr_flat) == al_a == GA_closed(K, b, P, k_cop, w_blk)

        cr, a1_r, a2_r, v_r, cs_r, out_r = build_reconstruct_s3fr(K, b, k_cop)
        al_r = sum(1 for n in cr.nodes if n[0] != "in")
        assert cr.size([out_r]) == al_r == GR_closed(K, b, k_cop)

        cq_e, iwq_e, vwq_e = build_index_simplex(K, b)
        triples = [(u, v_, w_) for u in range(K) for v_ in range(u + 1, K) for w_ in range(v_ + 1, K)]
        hv_e = 0x9E3779B97F4A7C15 ^ (K * 1009 + P[0])
        db_vals = []
        X_val = {}
        for d in range(k_cop):
            for (u, v_, w_) in triples:
                for o1 in range(a):
                    for o2 in range(a):
                        for o3 in range(a):
                            hv_e = (hv_e * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                            bit = (hv_e >> 63) & 1
                            db_vals.append(bit)
                            X_val[(d, u, v_, w_, o1, o2, o3)] = bit

        # Evaluate the actual built Preprocess circuit cp to produce DS_tiles!
        ds_eval = cp.evaluate(db_vals, ds_flat)
        DS_tiles = []
        cursor = 0
        for tile in ds_tiles_w:
            n_sl = len(tile)
            DS_tiles.append([ds_eval[cursor + s_i * w_blk:cursor + (s_i + 1) * w_blk] for s_i in range(n_sl)])
            cursor += n_sl * w_blk

        N_tiles = len(read_addrs)

        def eval_ans(q_bits):
            addr_vals = ca.evaluate(list(q_bits) + [0] * (N_tiles * w_blk), addr_flat)
            blk_vals, off_a = [], 0
            for ti, ad in enumerate(read_addrs):
                sl_w = len(ad)
                slot = sum(addr_vals[off_a + p] << p for p in range(sl_w))
                off_a += sl_w
                blk_vals.extend(DS_tiles[ti][slot])
            return ca.evaluate(list(q_bits) + blk_vals, ans_outs)

        triples_colex = [(u, v_, w_) for w_ in range(2, K) for v_ in range(1, w_) for u in range(0, v_)]
        for _ in range(25):
            hv_e = (hv_e * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            cp_t = (hv_e >> 60) % k_cop
            rk = (hv_e >> 40) % len(triples_colex)
            u, v_, w_ = triples_colex[rk]
            o1, o2, o3 = (hv_e >> 30) % a, (hv_e >> 20) % a, (hv_e >> 10) % a
            idx_in = (rk << (3 * b)) | (o1 << (2 * b)) | (o2 << b) | o3
            v_vec = cq_e.evaluate([(idx_in >> bit) & 1 for bit in range(len(iwq_e))], vwq_e)
            q1 = []
            for _p in range(m):
                hv_e = (hv_e * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                q1.append((hv_e >> 63) & 1)
            q2 = [q1[p] ^ v_vec[p] for p in range(m)]
            A1 = eval_ans(q1)
            A2 = eval_ans(q2)
            c_in = [cp_t] if k_cop > 1 else []
            [got] = cr.evaluate(A1 + A2 + v_vec + c_in, [out_r])
            assert got == X_val[(cp_t, u, v_, w_, o1, o2, o3)]
        total_checked += 25

    return total_checked


# ----------------------------------------------------------------------------- Native point & entrypoint
def point(K=HEADLINE_K, b=HEADLINE_B, P=HEADLINE_P, k_cop=HEADLINE_KCOP, w=W):
    a = 1 << b
    assert sum(P) == a and all(g >= 3 for g in P) and k_cop * (K - 2) * a == w
    m = K * a
    T = len(P)
    n0 = k_cop * C(K, 3) * (a ** 3)
    e_sum = sum((1 << g) - 1 for g in P)
    n_pairs = C(K, 2)
    N_tiles = n_pairs * T * T
    S = w * n_pairs * e_sum * e_sum
    R = N_tiles
    U = w * R
    GA = GA_closed(K, b, P, k_cop, w)
    GP = GP_closed(K, b, P, k_cop, w)
    Cq = m
    Ca = k_cop * m
    GQ = Q_idx(K, b) + m
    GR = GR_closed(K, b, k_cop)
    srv = dict(S=S, R=R, B=R, U=U, GA=GA, GP=GP, Cq=Cq, Ca=Ca)
    return dict(
        family="bilinear-four-russians-3-simplex",
        variant="s3fr-aligned-4KiB",
        params=dict(K=K, b=b, k=k_cop, P=list(P)),
        source_stated=True,
        n0=n0,
        servers=[srv, dict(srv)],
        GQ=GQ,
        GR=GR,
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(HEADLINE_K, HEADLINE_B, HEADLINE_P, HEADLINE_KCOP, w)]


def _yukon_entrypoint():
    import json as _json
    import sys as _sys

    raw = _sys.stdin.read().strip()
    if not raw:
        return
    req = _json.loads(raw)
    mode = req.get("mode", "size")
    if mode == "small_case_test":
        checked = small_case_test()
        cov = branch_coverage_report()
        odc = _odc_audit()
        print(_json.dumps({
            "mode": "small_case_test",
            "passed": True,
            "checked": checked,
            "odc_audit": odc,
            "branches_covered": True,
            "branch_coverage": cov,
        }))
        return
    if mode == "size":
        k = int(req.get("k", 12))
        n = 10 ** k
        pts = []
        for p in native_points(grid_sizes=[n]):
            s1, s2 = p["servers"]
            pid = f"s3frK{p['params']['K']}b{p['params']['b']}c{p['params']['k']}"
            pts.append({
                "id": pid,
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(pts), "pts": pts}))
        return
    raise SystemExit(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
