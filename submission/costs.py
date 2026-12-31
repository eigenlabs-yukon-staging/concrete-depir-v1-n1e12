"""Aligned-Gap Zero-Masking Affine-Pad Mixed-T Bilinear Four-Russians 3-Simplex PIR with Run-Encoded Unranking (4 KiB blocks).

Exact concrete costs under rules.md (rev 6.4) at n = 10^12 bits (w = 32768).
Standard library only; exact integers; deterministic.
"""

import gc
import json
import sys
from math import comb as C

W = 32768  # 4 KiB block size
ZERO, ONE = -1, -2


def index_width(n):
    return (n - 1).bit_length() if n > 1 else 0


def bw(n):
    return max(1, (n - 1).bit_length()) if n > 1 else 0


# ----------------------------------------------------------------------------- verbatim reference Circuit, E, M
class Circuit:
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
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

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


def cmp_ge_bounded(c, xw, mc, x_max, _bc=None):
    """Exact range-pruned carry-only comparator [x >= mc] for 0 <= x <= x_max (1 <= mc <= x_max < 2^len(xw))."""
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


def build_mux_tree(c, strings, t, _bc=None):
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


# ----------------------------------------------------------------------------- Query: Run-Encoded 3-Simplex Unranker (§3.3)
def build_onehot_pruned(c, x_bits, L, _bc=None):
    """Exact, 0-ODC range-pruned balanced half-split 1-hot decoder for x in [0, L) (L >= 1)."""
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


def build_index_simplex(K, b, _bc=None):
    """Deterministic run-encoded 3-simplex unranker of proof.md §3.3 (zero-exemption 0-ODC for K >= 8, b >= 3)."""
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    if K < 4 or b < 3:
        raise ValueError("requires integers K >= 4 and b >= 3")
    n_blk = C(K, 3)
    w_blk = index_width(n_blk)
    c = Circuit()
    i_w = [c.input() for _ in range(3 * b + w_blk)]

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

    r_blk_max = n_blk - 1
    ge3 = {w: cmp_ge_bounded(c, r_blk, C(w, 3), r_blk_max, _bc) for w in range(3, K)}
    f3 = {2: (ge3[3], 1), K - 1: (ge3[K - 1], 0)}
    for w in range(3, K - 1):
        f3[w] = (c.gate(0b0100, ge3[w], ge3[w + 1]), 0)
    w_r2 = bw(C(K - 1, 2))
    c3_vec = run_encoded_lookup(2, K - 1, ge3, f3, lambda w: C(w, 3), w_r2)
    r2 = sub_vec(r_blk, c3_vec, w_r2)

    r2_max = C(K - 1, 2) - 1
    ge2 = {v_idx: cmp_ge_bounded(c, r2, C(v_idx, 2), r2_max, _bc) for v_idx in range(2, K - 1)}
    f2 = {1: (ge2[2], 1), K - 2: (ge2[K - 2], 0)}
    for v_idx in range(2, K - 2):
        f2[v_idx] = (c.gate(0b0100, ge2[v_idx], ge2[v_idx + 1]), 0)
    w_u = bw(K - 2)
    c2_vec = run_encoded_lookup(1, K - 2, ge2, f2, lambda v_idx: C(v_idx, 2), w_u)
    u_vec = sub_vec(r2, c2_vec, w_u)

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
    key = (K, b)
    if key not in _Q:
        c, _, vo = build_index_simplex(K, b)
        _Q[key] = c.size(vo, clear_memo=True)
    return _Q[key]


# ----------------------------------------------------------------------------- Preprocess: Zero-Masking Affine Pad (§3.1)
def _validate_parts(K, b, parts, k_cop):
    a = 1 << b
    assert K >= 4 and b >= 3 and k_cop >= 1 and (k_cop & (k_cop - 1)) == 0
    assert len(parts) == K
    assert all(sum(P) == a and len(P) >= 2 and all(g >= 3 for g in P) for P in parts)
    g_max = max(g for P in parts for g in P)
    # Require >= 3 groups containing g_max so the tournament tie-break (u, v) != (s_first, s_last) gives every chunk x-role
    assert sum(1 for P in parts if g_max in P) >= 3
    return g_max, min(u for u in range(K) if g_max in parts[u]), max(u for u in range(K) if g_max in parts[u])


def GP_s3frp_closed(K, b, parts, k_cop, w_blk=None):
    _validate_parts(K, b, parts, k_cop)
    a = 1 << b
    if w_blk is None:
        w_blk = k_cop * (K - 2) * a
    Es = [sum((1 << g) - 1 for g in P) for P in parts]
    s1 = k_cop * a * a * C(K - 1, 2) * sum(e - a for e in Es)
    E_pairs = sum(Es[u] * Es[v] for u in range(K) for v in range(u + 1, K))
    N_tiles = sum(len(parts[u]) * len(parts[v]) for u in range(K) for v in range(u + 1, K))
    return s1 + w_blk * E_pairs + w_blk * (N_tiles - 2 * C(K, 2))


def build_preprocess_s3frp(K, b, parts, k_cop):
    """Exact 2-stage deduplicated Preprocess with unique shifted-group diagonal-first Affine Pads (§3.1, k_cop = 2^c >= 1)."""
    _, s_first, s_last = _validate_parts(K, b, parts, k_cop)
    a = 1 << b
    w_blk = k_cop * (K - 2) * a
    n0 = k_cop * C(K, 3) * (a ** 3)
    c = Circuit()
    # Flat single binary index i = (((C(w,3) + C(v,2) + u)*a + o1)*a + o2)*a + o3) * k_cop + d (§1.1)
    db_in = [c.input() for _ in range(n0)]

    def db_wire(d, b1, o1, b2, o2, b3, o3):
        t = sorted([(b1, o1), (b2, o2), (b3, o3)])
        r_blk = C(t[2][0], 3) + C(t[1][0], 2) + t[0][0]
        i_inner = ((r_blk * a + t[0][1]) * a + t[1][1]) * a + t[2][1]
        return db_in[i_inner * k_cop + d]

    offs_by_u = []
    for P in parts:
        offs, cur = [], 0
        for g in P:
            offs.append((cur, cur + g))
            cur += g
        offs_by_u.append(offs)

    memo_1d = {}

    def get_1d(d, b1, ci, mask, b2, o2, b3, o3):
        if (b2, o2) > (b3, o3):
            b2, o2, b3, o3 = b3, o3, b2, o2
        key = (d, b1, ci, mask, b2, o2, b3, o3)
        if key not in memo_1d:
            lsb = mask & -mask
            o1 = offs_by_u[b1][ci][0] + (lsb.bit_length() - 1)
            if mask == lsb:
                memo_1d[key] = db_wire(d, b1, o1, b2, o2, b3, o3)
            else:
                memo_1d[key] = c.XOR(get_1d(d, b1, ci, mask ^ lsb, b2, o2, b3, o3), db_wire(d, b1, o1, b2, o2, b3, o3))
        return memo_1d[key]

    ds_tiles = []
    for u in range(K):
        for v in range(u + 1, K):
            others = [w_ for w_ in range(K) if w_ != u and w_ != v]
            Tu, Tv = len(parts[u]), len(parts[v])
            M_tiles = Tu * Tv
            order = [(0, 0), (1, 1)] + [(ti, tj) for ti in range(Tu) for tj in range(Tv) if (ti, tj) not in ((0, 0), (1, 1))]
            pads_by_ij = {}
            for idx_o, (ti, tj) in enumerate(order):
                if idx_o < M_tiles - 1:
                    ou = offs_by_u[u][ti][0]
                    ov = offs_by_u[v][tj][0]
                    pads_by_ij[(ti, tj)] = [
                        db_wire((d ^ 1) if k_cop > 1 else 0, u, ou, v, ov, others[(wi + 1) % (K - 2)], (ow + 1) % a)
                        for d in range(k_cop)
                        for wi in range(K - 2)
                        for ow in range(a)
                    ]
                else:
                    pad = []
                    prev_pads = [pads_by_ij[order[k]] for k in range(M_tiles - 1)]
                    for pos in range(w_blk):
                        acc = prev_pads[0][pos]
                        for k in range(1, M_tiles - 1):
                            acc = c.XOR(acc, prev_pads[k][pos])
                        pad.append(acc)
                    pads_by_ij[(ti, tj)] = pad

            for i in range(Tu):
                for j in range(Tv):
                    pad = pads_by_ij[(i, j)]
                    g_u, g_v = parts[u][i], parts[v][j]
                    if g_u < g_v or (g_u == g_v and not (u == s_first and v == s_last)):
                        bx_blk, bx_ci, g1 = u, i, g_u
                        by_blk, by_ci, g2 = v, j, g_v
                    else:
                        bx_blk, bx_ci, g1 = v, j, g_v
                        by_blk, by_ci, g2 = u, i, g_u
                    e1, e2 = (1 << g1) - 1, (1 << g2) - 1
                    sx = offs_by_u[bx_blk][bx_ci][0]
                    sy = offs_by_u[by_blk][by_ci][0]
                    tile_slots = [[None] * w_blk for _ in range(1 + e1 * e2)]
                    tile_slots[0] = list(pad)
                    pos = 0
                    for d in range(k_cop):
                        for w_out in others:
                            for ow in range(a):
                                pbit = pad[pos]
                                for yv in range(1, 1 << g2):
                                    gyv = 0 if yv == e2 else yv
                                    lsb_y = yv & -yv
                                    if yv == lsb_y:
                                        oy = sy + (lsb_y.bit_length() - 1)
                                        for xv in range(1, 1 << g1):
                                            fxv = 0 if xv == e1 else xv
                                            tile_slots[1 + fxv * e2 + gyv][pos] = c.XOR(
                                                get_1d(d, bx_blk, bx_ci, xv, by_blk, oy, w_out, ow), pbit
                                            )
                                    else:
                                        col = [None] * (1 << g1)
                                        for xv in range(1, 1 << g1):
                                            lsb_x = xv & -xv
                                            bit_x = lsb_x.bit_length() - 1
                                            r_wire = get_1d(d, by_blk, by_ci, yv, bx_blk, sx + bit_x, w_out, ow)
                                            col[xv] = c.XOR(r_wire, pbit) if xv == lsb_x else c.XOR(col[xv ^ lsb_x], r_wire)
                                            fxv = 0 if xv == e1 else xv
                                            tile_slots[1 + fxv * e2 + gyv][pos] = col[xv]
                                pos += 1
                    ds_tiles.append(tile_slots)
    return c, db_in, ds_tiles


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


def build_tile_addr_p1(c, base_x, gy, g1):
    """Exact (g1 + g2)-bit offset adder base_x + gy + 1 for 3 <= g1 <= g2: exact 2*g1 + 5*g2 - 4 gates, zero NOTs, zero ODCs."""
    W_bits, g2 = len(base_x), len(gy)
    out, carry = [], ONE
    for p in range(W_bits):
        a = base_x[p]
        b_w = gy[p] if p < g2 else ZERO
        if p == 0:
            out.append(c.XNOR(a, b_w))
            carry = c.OR(a, b_w)
        elif p < g2:
            axb = c.XOR(a, b_w)
            out.append(c.XOR(axb, carry))
            carry = c.OR(c.AND(a, b_w), c.AND(carry, axb))
        elif p < W_bits - 1:
            out.append(c.XOR(a, carry))
            carry = c.AND(a, carry)
        else:
            out.append(c.XOR(a, carry))
    return out


def GA_s3frp_closed(K, b, parts, k_cop, w_blk=None):
    _validate_parts(K, b, parts, k_cop)
    a = 1 << b
    if w_blk is None:
        w_blk = k_cop * (K - 2) * a
    N_tiles = sum(len(parts[u]) * len(parts[v]) for u in range(K) for v in range(u + 1, K))
    g_prep = sum(7 * a - 6 * len(P) for P in parts)
    g_addr = sum(
        3 * min(g_u, g_v) + 6 * max(g_u, g_v) - 3
        for u in range(K)
        for v in range(u + 1, K)
        for g_u in parts[u]
        for g_v in parts[v]
    )
    g_xor = N_tiles * w_blk - k_cop * K * a
    return g_prep + g_addr + g_xor


def build_answer_s3frp(K, b, parts, k_cop):
    """Exact server Answer circuit for Zero-Masking Affine-Pad Mixed-T Bilinear Four-Russians 3-Simplex PIR (§3.2)."""
    _, s_first, s_last = _validate_parts(K, b, parts, k_cop)
    a = 1 << b
    w_blk = k_cop * (K - 2) * a
    c = Circuit()
    q_w = [[c.input() for _ in range(a)] for _ in range(K)]
    preps = []
    for u in range(K):
        cur, pu = 0, []
        for g in parts[u]:
            pu.append(build_x_prep(c, q_w[u][cur : cur + g]))
            cur += g
        preps.append(pu)
    acc = [[[None for _ in range(a)] for _ in range(K)] for _ in range(k_cop)]
    read_addrs = []
    for u in range(K):
        for v in range(u + 1, K):
            others = [w_ for w_ in range(K) if w_ != u and w_ != v]
            for i in range(len(parts[u])):
                for j in range(len(parts[v])):
                    g_u, g_v = parts[u][i], parts[v][j]
                    if g_u < g_v or (g_u == g_v and not (u == s_first and v == s_last)):
                        x_nz, _, neg_fx, bor, high_sub = preps[u][i]
                        y_nz, gy, _, _, _ = preps[v][j]
                        g1, g2 = g_u, g_v
                    else:
                        x_nz, _, neg_fx, bor, high_sub = preps[v][j]
                        y_nz, gy, _, _, _ = preps[u][i]
                        g1, g2 = g_v, g_u
                    nz = c.AND(x_nz, y_nz)
                    bx = neg_fx + [bor] * (g2 - g1) + high_sub
                    addr_p1 = build_tile_addr_p1(c, bx, gy, g1)
                    addr = [c.AND(nz, w) for w in addr_p1]
                    read_addrs.append(addr)
                    blk = [c.input() for _ in range(w_blk)]
                    pos = 0
                    for cp_i in range(k_cop):
                        for w_out in others:
                            for ow in range(a):
                                acc[cp_i][w_out][ow] = (
                                    blk[pos] if acc[cp_i][w_out][ow] is None else c.XOR(acc[cp_i][w_out][ow], blk[pos])
                                )
                                pos += 1
    ans_outs = [acc[cp_i][w_out][ow] for cp_i in range(k_cop) for w_out in range(K) for ow in range(a)]
    return c, q_w, read_addrs, ans_outs


def GR_closed(K, b, k_cop):
    m = K * (1 << b)
    return 3 * k_cop * m - k_cop + 3 * (k_cop - 1)


def build_reconstruct_s3frp(K, b, k_cop):
    """Exact client Reconstruct circuit (§3.4): exact size 3*k*m - k + 3*(k - 1)."""
    m = K * (1 << b)
    c_bits = index_width(k_cop)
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
    out = build_mux_tree(c, sums, c_sel)[0]
    return c, a1, a2, v, c_sel, out


# ----------------------------------------------------------------------------- Evaluation & Zero-Exemption ODC / All-Wire Audits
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
    mask = (1 << count) - 1 if count else 0
    nodes = c.nodes
    n_nodes = len(nodes)
    val0 = [0] * (n_nodes + 2)
    val0[ZERO] = 0
    val0[ONE] = mask
    for wire, col in zip(c.inputs, cols):
        val0[wire] = col & mask
    for i, node in enumerate(nodes):
        if node[0] == "g":
            val0[i] = _slice(node[1], val0[node[2]], val0[node[3]], mask)
        elif node[0] == "not":
            val0[i] = (~val0[node[1]]) & mask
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


def _balanced_part(a, T):
    q, rem = divmod(a, T)
    return tuple([q + 1] * rem + [q] * (T - rem))


# Headline native point: K=114, b=7 (a=128), k=2 (c=1), w_eff=28672: 21 groups with T=18 + 93 groups with T=19
P_18 = _balanced_part(128, 18)  # 2*8 + 16*7
P_19 = _balanced_part(128, 19)  # 14*7 + 5*6
HEADLINE_PARTS = tuple([P_18] * 21 + [P_19] * 93)
PARAMS = [(114, 7, HEADLINE_PARTS, 2)]
EXHAUSTIVE_UNRANK_CASES = [(4, 4), (5, 4), (8, 3), (9, 3), (11, 3)]


def branch_coverage_report():
    per_exh, per_cases = {}, {}
    for K, b in EXHAUSTIVE_UNRANK_CASES:
        bc = {}
        build_index_simplex(K, b, _bc=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((K, b), cnt))
    per_par = {}
    for K, b, _, _ in PARAMS:
        bc = {}
        build_index_simplex(K, b, _bc=bc)
        for name, cnt in bc.items():
            per_par[name] = per_par.get(name, 0) + cnt
    missing = sorted(set(per_par) - set(per_exh))
    assert not missing, ("uncovered_unrank_branches", missing)
    return [
        {
            "branch": name,
            "exhaustive_firings": per_exh.get(name, 0),
            "params_firings": per_par.get(name, 0),
            "exhaustive_cases": per_cases.get(name, []),
        }
        for name in sorted(set(per_exh) | set(per_par))
    ]


def _direct_3simplex(K, b, i_inner):
    a = 1 << b
    o3 = i_inner & (a - 1)
    o2 = (i_inner >> b) & (a - 1)
    o1 = (i_inner >> (2 * b)) & (a - 1)
    rem = i_inner >> (3 * b)
    w = 2
    while C(w + 1, 3) <= rem:
        w += 1
    rem -= C(w, 3)
    v = 1
    while C(v + 1, 2) <= rem:
        v += 1
    u = rem - C(v, 2)
    out = [0] * (K * a)
    out[u * a + o1] = 1
    out[v * a + o2] = 1
    out[w * a + o3] = 1
    return out


def _verify_e2e_s3frp(K, b, parts, k_cop):
    """End-to-end 64-DB PIR retrieval across built Preprocess + Unrank + Coin-Mask + Answer + Reconstruct."""
    a = 1 << b
    m = K * a
    w_blk = k_cop * (K - 2) * a
    n_inner = C(K, 3) * (a ** 3)

    cp, _, ds_tiles = build_preprocess_s3frp(K, b, parts, k_cop)
    all_ds = [w for tile in ds_tiles for slot in tile for w in slot]
    assert cp.size(all_ds) == GP_s3frp_closed(K, b, parts, k_cop)

    ca, _, read_addrs, ans_outs = build_answer_s3frp(K, b, parts, k_cop)
    flat_addr = [w for ad in read_addrs for w in ad]
    assert ca.size(flat_addr + ans_outs) == GA_s3frp_closed(K, b, parts, k_cop)

    cq, iw_q, v_out = build_index_simplex(K, b)
    assert cq.size(v_out) == Q_idx(K, b)

    cr, _, _, _, _, r_out = build_reconstruct_s3frp(K, b, k_cop)
    assert cr.size([r_out]) == GR_closed(K, b, k_cop)

    h = 0x9E3779B97F4A7C15 ^ (K << 8) ^ (b << 4) ^ k_cop
    db_cols = []
    for _ in range(len(cp.inputs)):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        db_cols.append(h)
    ds_flat, _ = evaluate_sliced(cp, db_cols, all_ds, 64)
    W_sim = w_blk + 8
    assert W_sim // 2 < w_blk <= W_sim
    n_recs = sum(len(tile) for tile in ds_tiles)
    ds_bits = []
    tile_base_blk = []
    rec_idx = 0
    for tile in ds_tiles:
        tile_base_blk.append(rec_idx)
        for _slot in tile:
            ds_bits.extend(ds_flat[rec_idx * w_blk : (rec_idx + 1) * w_blk])
            if rec_idx < n_recs - 1:
                ds_bits.extend([0] * (W_sim - w_blk))
            rec_idx += 1
    assert len(ds_bits) == (n_recs - 1) * W_sim + w_blk

    test_inners = [0, 1, a * a * a - 1, n_inner // 2, n_inner - 1]
    while len(test_inners) < 16:
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        test_inners.append((h >> 20) % n_inner)

    checked = 0
    c_bits = index_width(k_cop)
    all1_64 = (1 << 64) - 1
    for i_in in test_inners:
        v_bits = cq.evaluate([((i_in >> j) & 1) for j in range(len(iw_q))], v_out)
        assert v_bits == _direct_3simplex(K, b, i_in)
        for d_cop in range(k_cop):
            flat_idx = (i_in << c_bits) | d_cop
            target = db_cols[flat_idx]
            z_list = [[0] * m, [1] * m, list(v_bits)]
            zr = []
            for _ in range(m):
                h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                zr.append((h >> 32) & 1)
            z_list.append(zr)
            for zv in z_list:
                q1 = zv
                q2 = [zv[u] ^ v_bits[u] for u in range(m)]
                ans_pair = []
                for qv in (q1, q2):
                    ao = ca.evaluate(qv + [0] * (len(ca.inputs) - m), flat_addr)
                    blk_in = []
                    ai = 0
                    for ti, ad in enumerate(read_addrs):
                        av = sum(ao[ai + bb] << bb for bb in range(len(ad)))
                        ai += len(ad)
                        assert 0 <= av < len(ds_tiles[ti])
                        blk_id = tile_base_blk[ti] + av
                        assert 0 <= blk_id < n_recs
                        blk_start = blk_id * W_sim
                        blk_in.extend(ds_bits[blk_start : blk_start + w_blk])
                    q_cols = [all1_64 if bit else 0 for bit in qv]
                    a_out, _ = evaluate_sliced(ca, q_cols + blk_in, ans_outs, 64)
                    ans_pair.append(a_out)
                v_cols = [all1_64 if bit else 0 for bit in v_bits]
                cs_cols = [all1_64 if ((d_cop >> j) & 1) else 0 for j in range(c_bits)]
                got, _ = evaluate_sliced(cr, ans_pair[0] + ans_pair[1] + v_cols + cs_cols, [r_out], 64)
                assert got[0] == target, ("e2e_s3frp_mismatch", K, b, i_in, d_cop)
                checked += 64
    return checked


def _headline_partA_anywire_audit(K, b):
    """Zero-exemption ANY-WIRE ODC proof for EVERY gate in Part A + acts at headline (K, b).
    Uses a sound witness subset S of valid block indices r_blk in [0, C(K, 3)): if no replacement (0, 1, h, ~h)
    preserves outputs across S, then no replacement can preserve outputs across all C(K, 3) blocks!
    """
    n_blk = C(K, 3)
    cq, iw, vo = build_index_simplex(K, b)
    r_blk = iw[3 * b :]
    nodes = cq.nodes
    n_nodes = len(nodes)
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

    r_only = bytearray(n_nodes)
    for w in r_blk:
        r_only[w] = 1
    for i, nd in enumerate(nodes):
        if nd[0] == "g":
            if ((nd[2] < 0) or r_only[nd[2]]) and ((nd[3] < 0) or r_only[nd[3]]):
                r_only[i] = 1
        elif nd[0] == "not":
            if (nd[1] < 0) or r_only[nd[1]]:
                r_only[i] = 1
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

    # Deterministic witness set S of valid r_blk in [0, n_blk) covering all powers of 2, bit-flipped comparator thresholds, and u transitions
    w_blk = index_width(n_blk)
    w_r2 = bw(C(K - 1, 2))
    sample_set = {0}
    for p in range(w_blk):
        if (1 << p) < n_blk:
            sample_set.add(1 << p)
    for w in range(2, K):
        cw = C(w, 3)
        for delta in (-2, -1, 0, 1, 2):
            r = cw + delta
            if 0 <= r < n_blk:
                sample_set.add(r)
        for p in range(w_blk):
            for r in (cw ^ (1 << p), ((cw >> (p + 1)) << (p + 1)) | (1 << p)):
                if 0 <= r < n_blk:
                    sample_set.add(r)
    for v in range(1, K - 1):
        cv = C(v, 2)
        w = max(v + 1, 2)
        cw = C(w, 3)
        for delta in (-1, 0, 1):
            r2 = cv + delta
            if 0 <= r2 < C(w, 2):
                sample_set.add(cw + r2)
        for p in range(w_r2):
            for r2 in (cv ^ (1 << p), ((cv >> (p + 1)) << (p + 1)) | (1 << p)):
                if 0 <= r2 < C(K - 1, 2):
                    w_v = max(v + 1, 2)
                    while w_v < K and r2 >= C(w_v, 2):
                        w_v += 1
                    if w_v < K:
                        sample_set.add(C(w_v, 3) + r2)
    # Include top block (w = K - 1) transitions for all u in [0, K - 2)
    cw_top = C(K - 1, 3)
    for u in range(K - 2):
        sample_set.add(cw_top + C(K - 2, 2) + u)
    hh = 0xD1B54A32D192ED03 ^ (K << 8) ^ b
    while len(sample_set) < min(n_blk, 8192):
        hh = (hh * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        sample_set.add((hh >> 16) % n_blk)
    samples = sorted(sample_set)
    n_s = len(samples)
    mask = (1 << n_s) - 1

    val = [0] * (n_nodes + 2)
    val[ZERO] = 0
    val[ONE] = mask
    for p, w in enumerate(r_blk):
        col = 0
        for idx, r in enumerate(samples):
            if (r >> p) & 1:
                col |= 1 << idx
        val[w] = col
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

    n_bytes = ((n_s + 63) // 64) * 8
    val_bytes = {w: val[w].to_bytes(n_bytes, "little") for w in partA_wires}
    from_b = int.from_bytes
    word_mask = (1 << 64) - 1
    words_cache = {}
    wire_pos = {w: idx for idx, w in enumerate(partA_wires)}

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
        off = ((care.bit_length() - 1) // 64) * 8
        cw = (care >> (off * 8)) & word_mask
        w_arr = words_cache.get(off)
        if w_arr is None:
            w_arr = [from_b(val_bytes[w][off : off + 8], "little") for w in partA_wires]
            words_cache[off] = w_arr
        vg_w = w_arr[wire_pos[g]]
        for idx_h, vh_w in enumerate(w_arr):
            diff_w = (vg_w ^ vh_w) & cw
            if diff_w == 0:
                h = partA_wires[idx_h]
                if h not in vis:
                    assert ((vg ^ val[h]) & care) != 0, ("headline_wire_odc", K, b, g, h)
            elif diff_w == cw:
                h = partA_wires[idx_h]
                if h not in vis:
                    assert ((vg ^ (mask ^ val[h])) & care) != 0, ("headline_neg_wire_odc", K, b, g, h)

    del val, val_bytes, words_cache
    gc.collect()
    return len(partA_gates), total_gates, n_s


def _odc_audits():
    # 1. Exhaustive zero-exemption ODC + all-wire audit on tile address + build_x_prep + nz-masking
    tile_odc_checked = 0
    for g1, g2 in ((3, 3), (3, 4), (4, 4), (4, 5), (5, 5), (5, 6), (6, 6)):
        c = Circuit()
        xw = [c.input() for _ in range(g1)]
        yw = [c.input() for _ in range(g2)]
        x_nz, _, neg_fx, bor, high_sub = build_x_prep(c, xw)
        y_nz, gy, _, _, _ = build_x_prep(c, yw)
        nz = c.AND(x_nz, y_nz)
        bx = neg_fx + [bor] * (g2 - g1) + high_sub
        addr = [c.AND(nz, w) for w in build_tile_addr_p1(c, bx, gy, g1)]
        N = 1 << (g1 + g2)
        cols = [int("".join("1" if ((v >> bb) & 1) else "0" for v in range(N - 1, -1, -1)), 2) for bb in range(g1 + g2)]
        if N <= 4096:
            rem = _single_gate_odc_scan(c, cols, addr, N)
            dups = _all_wire_equiv_scan(c, cols, addr, N)
            assert not rem, ("tile_addr_odc_removable", g1, g2, rem)
            assert not dups, ("tile_addr_all_wire_dups", g1, g2, dups)
            tile_odc_checked += N
        else:
            e1, e2 = (1 << g1) - 1, (1 << g2) - 1
            vo, _ = evaluate_sliced(c, cols, addr, N)
            for v in range(N):
                xv, yv = v & e1, v >> g1
                got = sum(((vo[bb] >> v) & 1) << bb for bb in range(g1 + g2))
                exp = 0 if (xv == 0 or yv == 0) else ((0 if xv == e1 else xv) * e2 + (0 if yv == e2 else yv) + 1)
                assert got == exp
            tile_odc_checked += N

    # 2. Strict zero-exemption ODC and all-wire equivalence audits on build_index_simplex(8, 3), (9, 3), (8, 4)
    q_audit = {}
    hh = 0xCAFEBABE12345678
    for K, b in ((8, 3), (9, 3), (8, 4)):
        cq, iwq, voq = build_index_simplex(K, b)
        a = 1 << b
        n_blk = C(K, 3)
        samples = []
        for r_blk in range(n_blk):
            for _ in range(max(2, 2048 // n_blk)):
                hh = (hh * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                o1v = (hh >> 16) & (a - 1)
                o2v = (hh >> 28) & (a - 1)
                o3v = (hh >> 40) & (a - 1)
                samples.append(((r_blk * a + o1v) * a + o2v) * a + o3v)
        cols = [0] * len(iwq)
        for k, sv in enumerate(samples):
            bit = 1 << k
            for j in range(len(iwq)):
                if (sv >> j) & 1:
                    cols[j] |= bit
        rem_q = _single_gate_odc_scan(cq, cols, voq, len(samples))
        dups_q = _all_wire_equiv_scan(cq, cols, voq, len(samples))
        assert not rem_q, ("unrank_removable", K, b, rem_q)
        assert not dups_q, ("unrank_all_wire_dups", K, b, dups_q)
        q_audit[f"unrank_{K}_{b}_zero_ex_removable"] = 0
        q_audit[f"unrank_{K}_{b}_zero_ex_all_wire_dups"] = 0

    # 3. Reconstruct zero-exemption ODC + all-wire audit on (4, 3, 1) and (4, 3, 2)
    for kc in (1, 2):
        cr, _, _, _, _, ro = build_reconstruct_s3frp(4, 3, kc)
        n_in_r = len(cr.inputs)
        cnt_r = 256
        r_cols = []
        for _ in range(n_in_r):
            col = 0
            for k in range(cnt_r):
                hh = (hh * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                if (hh >> 32) & 1:
                    col |= 1 << k
            r_cols.append(col)
        rem_r = _single_gate_odc_scan(cr, r_cols, [ro], cnt_r)
        dups_r = _all_wire_equiv_scan(cr, r_cols, [ro], cnt_r)
        assert not rem_r, ("reconstruct_removable", kc, rem_r)
        assert not dups_r, ("reconstruct_all_wire_dups", kc, dups_r)

    partA_cnt, total_cnt, n_s = _headline_partA_anywire_audit(114, 7)
    res = {
        "tile_addr_exhaustive_inputs": tile_odc_checked,
        "tile_addr_zero_ex_removable": 0,
        "tile_addr_zero_ex_all_wire_dups": 0,
        "reconstruct_k1_k2_zero_ex_removable": 0,
        "reconstruct_k1_k2_zero_ex_all_wire_dups": 0,
        "headline_114_7_partA_witness_blocks": n_s,
        "headline_114_7_partA_gates_audited": partA_cnt,
        "headline_114_7_total_live_gates": total_cnt,
        "headline_114_7_dead_gates": 0,
        "headline_114_7_zero_ex_anywire_odc_hits": 0,
    }
    res.update(q_audit)
    return res


def small_case_test():
    branch_coverage_report()
    checked = 0

    # 1. Exhaustive Query unrank verification across EXHAUSTIVE_UNRANK_CASES (190,464 valid indices)
    for K, b in EXHAUSTIVE_UNRANK_CASES:
        a = 1 << b
        n_in = C(K, 3) * (a ** 3)
        cq, iw, vo = build_index_simplex(K, b)
        assert cq.size(vo) == Q_idx(K, b)
        for off in range(0, n_in, 4096):
            end = min(n_in, off + 4096)
            cnt = end - off
            cols = [int("".join("1" if ((v >> j) & 1) else "0" for v in range(end - 1, off - 1, -1)), 2) for j in range(len(iw))]
            outs, _ = evaluate_sliced(cq, cols, vo, cnt)
            exp_v = [0] * (K * a)
            for v in range(end - 1, off - 1, -1):
                ve = _direct_3simplex(K, b, v)
                for p in range(K * a):
                    exp_v[p] = (exp_v[p] << 1) | ve[p]
            for p in range(K * a):
                assert outs[p] == exp_v[p], ("unrank_mismatch", K, b, off, p)
            checked += cnt

    # 2. Full E2E 64-DB aligned-gap PIR retrieval + exact GP, GA, GQ, GR verification for BOTH k=1 and k=2!
    checked += _verify_e2e_s3frp(4, 3, ((4, 4),) * 4, 1)
    checked += _verify_e2e_s3frp(5, 3, ((5, 3), (4, 4), (5, 3), (4, 4), (5, 3)), 1)
    checked += _verify_e2e_s3frp(4, 3, ((4, 4),) * 4, 2)

    # 3. Verify Answer exact GA == GA_s3frp_closed on odd-T + even-T mixed AND same-parity g_max groups
    for parts_chk in (
        ((6, 5, 5), (6, 5, 5), (6, 5, 5), (4, 4, 4, 4), (4, 4, 4, 4)),
        ((6, 5, 5), (4, 4, 4, 4), (6, 5, 5), (4, 4, 4, 4), (6, 5, 5)),
    ):
        ca_oe, _, ra_oe, ao_oe = build_answer_s3frp(5, 4, parts_chk, 1)
        assert ca_oe.size([w for ad in ra_oe for w in ad] + ao_oe, clear_memo=True) == GA_s3frp_closed(5, 4, parts_chk, 1)
        del ca_oe, ra_oe, ao_oe
        gc.collect()

    # 4. Headline unrank spot check on (114, 7)
    hK, hb = PARAMS[0][0], PARAMS[0][1]
    cqh, iwh, voh = build_index_simplex(hK, hb)
    assert cqh.size(voh) == Q_idx(hK, hb)
    ha = 1 << hb
    n_h = C(hK, 3) * (ha ** 3)
    hh = 0x517CC1B727220A95
    spot = [0, 1, (ha ** 3) - 1, ha ** 3, n_h // 2, n_h - 1]
    while len(spot) < 128:
        hh = (hh * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        spot.append((hh >> 16) % n_h)
    spot = sorted(set(spot))
    s_cols = [int("".join("1" if ((v >> j) & 1) else "0" for v in reversed(spot)), 2) for j in range(len(iwh))]
    outs_h, _ = evaluate_sliced(cqh, s_cols, voh, len(spot))
    for k, iv in enumerate(spot):
        ve = _direct_3simplex(hK, hb, iv)
        for p in range(hK * ha):
            assert ((outs_h[p] >> k) & 1) == ve[p]
    checked += len(spot)

    return checked


# ----------------------------------------------------------------------------- Cost Theorem (§0, §4)
def point(K, b, parts, k_cop, w=W):
    assert K >= 8 and b >= 3
    _validate_parts(K, b, parts, k_cop)
    a = 1 << b
    w_eff = k_cop * (K - 2) * a
    assert w // 2 < w_eff <= w
    m = K * a
    n0 = k_cop * C(K, 3) * (a ** 3)
    Es = [sum((1 << g) - 1 for g in P) for P in parts]
    E_pairs = sum(Es[u] * Es[v] for u in range(K) for v in range(u + 1, K))
    N_tiles = sum(len(parts[u]) * len(parts[v]) for u in range(K) for v in range(u + 1, K))
    S = (N_tiles + E_pairs - 1) * w + w_eff
    R = N_tiles
    B = N_tiles
    U = w_eff * N_tiles
    GA = GA_s3frp_closed(K, b, parts, k_cop, w_eff)
    GP = GP_s3frp_closed(K, b, parts, k_cop, w_eff)
    Cq = m
    Ca = k_cop * m
    GQ = Q_idx(K, b) + m
    GR = GR_closed(K, b, k_cop)
    srv = dict(S=S, R=R, B=B, U=U, GA=GA, GP=GP, Cq=Cq, Ca=Ca)
    return dict(
        family="aligned-gap-zero-masking-affine-pad-bilinear-fr-3simplex",
        variant="s3frpg-mixed-T-runenc-4KiB",
        params=dict(K=K, b=b, k_cop=k_cop, w_eff=w_eff, T_counts=sorted(set(len(P) for P in parts))),
        source_stated=True,
        n0=n0,
        servers=[dict(srv), dict(srv)],
        GQ=GQ,
        GR=GR,
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(K, b, parts, k_cop, w) for K, b, parts, k_cop in PARAMS]


def _yukon_entrypoint():
    raw = sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            print(p["params"], "n0=%d" % p["n0"], "W=%d" % (W * s["R"] + s["GA"]), "S=%d" % s["S"])
        return
    req = json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        odc = _odc_audits()
        rows = branch_coverage_report()
        print(json.dumps({
            "mode": "small_case_test",
            "passed": True,
            "checked": checked,
            "odc_audit": odc,
            "branches_covered": all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0),
            "branch_coverage": rows,
        }))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            K, b, kc = p["params"]["K"], p["params"]["b"], p["params"]["k_cop"]
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"s3frpgK{K}b{b}c{kc}",
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        print(json.dumps({
            "mode": "size",
            "k": k,
            "count": len(out),
            "pts": out,
        }))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
