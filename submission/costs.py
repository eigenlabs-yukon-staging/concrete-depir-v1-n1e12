"""Compact-Storage Binary Finite-Difference PIR with p* Euler-Parity Elimination and Pure-EM 1-Way Trie Ranker (4 KiB records).

Exact concrete costs under rules.md (rev 6.4) at n = 10^12 bits (w = 32768).
Standard library only; exact integers; deterministic.
"""

import gc
import json
import sys
from itertools import combinations
from math import comb as C

W = 32768  # 4 KiB record size
ZERO, ONE = -1, -2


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


def add_constant(c, x, const, width, _bc=None):
    carry, out = ZERO, []
    for p in range(width):
        k = (const >> p) & 1
        if _bc is not None:
            _bc["E_k1" if k else "E_k0"] = _bc.get("E_k1" if k else "E_k0", 0) + 1
        xp = x[p] if p < len(x) else ZERO
        if k == 0:
            out.append(c.XOR(xp, carry))
            carry = c.AND(xp, carry)
        else:
            out.append(c.XNOR(xp, carry))
            carry = c.OR(xp, carry)
    return out, carry


def build_mux_tree(c, strings, t, _bc=None):
    items, level = list(strings), 0
    while len(items) > 1:
        s = t[level]
        nxt = []
        for i in range(0, len(items), 2):
            if i + 1 < len(items):
                nxt.append([c.MUX(s, a, b) for a, b in zip(items[i], items[i + 1])])
            else:
                nxt.append(items[i])
        items, level = nxt, level + 1
    return items[0]


# ----------------------------------------------------------------------------- combinatorics helpers
def V(n, r):
    return sum(C(n, k) for k in range(0, min(n, r) + 1)) if r >= 0 else 0


def V_ge(n, d):
    if d <= 0:
        return 1 << n
    if d > n:
        return 0
    return sum(C(n, k) for k in range(d, n + 1))


def Z(m, d):
    return sum(
        C(m - p - 1, t - 1) * ((1 << p) - V(p, d - t))
        for p in range(m)
        for t in range(1, min(d, m - p) + 1)
    )


def index_width(n):
    return (n - 1).bit_length()


def bw(n):
    return max(1, (n - 1).bit_length())


def bw_max(v):
    return v.bit_length()


# ----------------------------------------------------------------------------- Query: Plain Colex E+M Unranker (§4.3)
def _min_other_at_pm2_plain(m, D, _bc=None):
    """Exact O(1) minimum of s[:wt] at p = m - 2 along the tau[D] == 0 branch (v_{m-1} = 1, t = D - 1)."""
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    wt = bw(C(m - 1, D))
    r1 = min(wt, bw(C(m - 1, D - 1)))
    if wt <= r1:
        _hit("pm2_plain_full_width")
        return 0
    _hit("pm2_plain_partial_width")
    lo = C(m - 1, D)
    hi = C(m, D) - 1
    mask_hi = ((1 << wt) - 1) ^ ((1 << r1) - 1)
    q_lo, q_hi = lo >> r1, hi >> r1
    wrap_q = 1 << (wt - r1)
    cands = [q_lo]
    if q_lo < wrap_q <= q_hi:
        _hit("pm2_plain_wrap_cand")
        cands.append(wrap_q)
    else:
        _hit("pm2_plain_no_wrap_cand")
    best = None
    for q in cands:
        blk = q << r1
        seg_lo = max(lo, blk)
        val = (blk & mask_hi) + (seg_lo - lo)
        if best is None or val < best:
            best = val
    return best


def build_unrank_plain(m, D, _bc=None):
    """Deterministic plain colex unranker for odd D >= 7, m >= 2*D using verbatim E and M."""
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    if D < 7 or D % 2 == 0 or m < 2 * D:
        raise ValueError("requires odd D >= 7 and m >= 2*D")

    M = C(m, D)
    b = index_width(M)
    c = Circuit()
    s_in = [c.input() for _ in range(b)]

    def call_E(x_wires, m_const):
        w = len(x_wires)
        return add_constant(c, x_wires, (1 << w) - (m_const % (1 << w)), w, _bc)

    def call_M2(sel, a_vec, b_vec):
        _hit("M2_sel")
        return build_mux_tree(c, [a_vec, b_vec], [sel], _bc)

    def lAND(lit, w):
        lw, ln = lit
        _hit("lAND_neg1" if ln else "lAND_neg0")
        return c.gate(0b0010, lw, w) if ln else c.AND(lw, w)

    def lANDNOT(lit, w):
        lw, ln = lit
        _hit("lANDNOT_neg1" if ln else "lANDNOT_neg0")
        return c.gate(0b0001, lw, w) if ln else c.gate(0b0100, lw, w)

    def lOR(l1, l2):
        aw, an = l1
        bw_, bn = l2
        tbl = 0b1110
        if an:
            tbl = ((tbl & 0b0011) << 2) | ((tbl & 0b1100) >> 2)
        if bn:
            tbl = ((tbl & 0b0101) << 1) | ((tbl & 0b1010) >> 1)
        return (c.gate(tbl, aw, bw_), 0)

    c_top = C(m - 1, D)
    diff_top, v_top = call_E(s_in, c_top)
    b_next = bw(max(c_top, C(m - 1, D - 1)))
    r_top = min(b_next, bw(C(m - 1, D - 1)))
    s = list(s_in[:b_next])
    s[:r_top] = call_M2(v_top, s[:r_top], diff_top[:r_top])

    tau = {D: (v_top, 1), D - 1: (v_top, 0)}
    v = [None] * m
    v[m - 1] = v_top

    for p in range(m - 2, -1, -1):
        active_ts = sorted(tau.keys())
        take, stay, diff_map = {}, {}, {}
        for t in active_ts:
            if t == p + 1:
                _hit("forced_take")
                take[t] = tau[t]
            else:
                wt = bw(C(p + 1, t))
                ct = C(p, t)
                diff_t, ge_t = call_E(s[:wt], ct)
                take[t] = (lAND(tau[t], ge_t), 0)
                if p > 0:
                    if p == m - 2 and t == D and _min_other_at_pm2_plain(m, D, _bc) >= ct:
                        _hit("stay_D_unguarded")
                        stay[t] = (ge_t, 1)
                    else:
                        _hit("stay_guarded")
                        stay[t] = (lANDNOT(tau[t], ge_t), 0)
                diff_map[t] = diff_t

        vp_lit = None
        for t in active_ts:
            vp_lit = take[t] if vp_lit is None else lOR(vp_lit, take[t])
        v[p] = vp_lit[0]
        if p == 0:
            break

        next_tau = {}
        for t in range(1, min(D, p) + 1):
            lits = []
            if t in stay:
                lits.append(stay[t])
            if (t + 1) in take:
                lits.append(take[t + 1])
            if lits:
                _hit("ntau_1" if len(lits) == 1 else "ntau_2")
                next_tau[t] = lits[0] if len(lits) == 1 else lOR(lits[0], lits[1])

        b_next = bw(max(C(p, t) for t in next_tau))
        s_upd = list(s[:b_next])
        for t in active_ts:
            if t in diff_map and t > 1:
                rt = min(b_next, bw(C(p, t - 1)))
                s_upd[:rt] = call_M2(take[t][0], s_upd[:rt], diff_map[t][:rt])
        s = s_upd
        tau = next_tau

    return c, s_in, v


def Q_unrank_plain(m, D):
    c, _, v = build_unrank_plain(m, D)
    return c.size(v, clear_memo=True)


# ----------------------------------------------------------------------------- Preprocess: Compact Subset Zeta (§4.1)
def build_preprocess_compact_1copy(m, D):
    """Exact pruned subset zeta transform (Z(m, D) XOR gates) emitting only the V_ge(m, D) blocks with |y| >= D
    in standard rank_ge_D(y) order [0 .. V_ge(m, D) - 1]."""
    c = Circuit()
    F = {}
    for S in combinations(range(m), D):
        F[sum(1 << p for p in S)] = c.input()
    for p in range(m):
        bit = 1 << p
        for y in sorted(list(F.keys())):
            if not (y & bit):
                y1 = y | bit
                if y1 in F:
                    F[y1] = c.XOR(F[y1], F[y])
                else:
                    F[y1] = F[y]
    outs = [F[y] for y in range(1 << m) if y.bit_count() >= D]
    assert len(outs) == V_ge(m, D)
    return c, outs


# ----------------------------------------------------------------------------- Answer: Pure-EM 1-Way Trie Ranker (§4.2)
def _make_stage0(m, D):
    r = (D - 1) // 2
    p_stop = m - r - 1
    c = Circuit()
    q = [c.input() for _ in range(m)]
    sn = [ZERO] * m
    sn[1] = q[0]
    for p in range(2, p_stop + 1):
        sn[p] = c.OR(sn[p - 1], q[p - 1])
    for p in range(p_stop + 1, m):
        sn[p] = ONE
    bl = {}
    for p in range(1, m):
        if p < p_stop:
            bl[(p, 0, 0)] = (q[p], 0)
            bl[(p, 1, 0)] = (c.gate(0b1101, q[p], sn[p]), 0)
            bl[(p, 0, 1)] = (c.XOR(q[p], sn[p]), 0)
            bl[(p, 1, 1)] = (c.gate(0b0111, q[p], sn[p]), 0)
        elif p == p_stop:
            bl[(p, 0, 0)] = (q[p], 0)
            bl[(p, 1, 0)] = (q[p], 0)
            bl[(p, 0, 1)] = (c.XOR(q[p], sn[p]), 0)
            bl[(p, 1, 1)] = (q[p], 1)
        else:
            bl[(p, 0, 0)] = (q[p], 0)
            bl[(p, 1, 0)] = (q[p], 0)
            bl[(p, 0, 1)] = (q[p], 1)
            bl[(p, 1, 1)] = (q[p], 1)
    return c, q, bl


def _get_lits(coords, Eset, q, bl):
    return tuple(
        ((ONE, 0) if 0 in Eset else (q[0], 0))
        if p == 0
        else bl[(p, 1 if p in Eset else 0, 1 if (p - 1) in Eset else 0)]
        for p in coords
    )


def _run_1way_step_node(c, acc, pop, p, step, D, W_bits, pop_w, d_list, x_set, exempt=None):
    """Execute one prefix-trie node (parent + children) exclusively via verbatim exempt E and M."""
    def _E(x, d, w):
        b0 = len(c.nodes)
        res = add_constant(c, x, d, w)
        if exempt is not None:
            exempt.update(range(b0, len(c.nodes)))
        return res

    def _M(cands, sel):
        b0 = len(c.nodes)
        res = build_mux_tree(c, cands, sel)
        if exempt is not None:
            exempt.update(range(b0, len(c.nodes)))
        return res

    need_pop = p > 0
    pw_now = min(pop_w, (step + 1).bit_length())
    if p == 0:
        acc_p1, _ = _E(acc, 1, W_bits)
        _, ge_D = _E(pop[:pop_w], (1 << pop_w) - D, pop_w)
        acc1 = _M([acc, acc_p1], [ge_D])
    else:
        d_cache = {}
        cands = []
        for d in d_list:
            if d not in d_cache:
                d_cache[d] = acc if d == 0 else _E(acc, d, W_bits)[0]
            cands.append(d_cache[d])
        acc1 = cands[0] if len(cands) == 1 else _M(cands, pop[: (len(cands) - 1).bit_length()])
    if need_pop:
        if step < D:
            pop_inc, _ = _E(pop[:pw_now], 1, pw_now)
        else:
            pop_inc_raw, _ = _E(pop[:pop_w], 1, pop_w)
            _, ge_D = _E(pop[:pop_w], (1 << pop_w) - D, pop_w)
            pop_inc = _M([pop_inc_raw, pop[:pop_w]], [ge_D])
    out = {}
    for xw, xneg in x_set:
        c.memo.clear()
        acc_new = acc1 if xw == ONE else _M([acc1, acc] if xneg else [acc, acc1], [xw])
        if need_pop:
            pn = pop_inc if xw == ONE else _M([pop_inc, pop[:pw_now]] if xneg else [pop[:pw_now], pop_inc], [xw])
            pop_new = pn + [ZERO] * (pop_w - pw_now)
        else:
            pop_new = None
        out[(xw, xneg)] = (acc_new, pop_new)
    return out


def _canon_state(c, acc, pop):
    """Canonical structural signature of (acc, pop) preserving exact wire identity, NOTs, and ZERO/ONE."""
    bmap = {}

    def enc(vec):
        res = []
        for w in vec:
            if w in (ZERO, ONE):
                res.append((w, False))
            else:
                nd = c.nodes[w]
                if nd[0] == "not":
                    base, neg = nd[1], True
                else:
                    base, neg = w, False
                if base not in bmap:
                    bmap[base] = len(bmap)
                res.append((bmap[base], neg))
        return tuple(res)

    return enc(acc), enc(pop)


def build_answer_compact(m, D, track_exempt=False):
    """Build the complete node-scoped Pure-EM 1-Way Trie Answer_compact circuit (§4.2).
    Every gate outside Stage 0 (4*p_stop - 3 gates) is constructed exclusively via verbatim exempt E and M."""
    assert D >= 7 and D % 2 == 1 and m >= 2 * D
    r = (D - 1) // 2
    V_tot = V_ge(m, D)
    W_bits = bw_max(V_tot - 1)
    pop_w = bw_max(D)
    exempt = set() if track_exempt else None

    c, q, bl = _make_stage0(m, D)
    ball_lits = [_get_lits(range(0, m), set(E), q, bl) for s in range(r + 1) for E in combinations(range(m - 1), s)]

    trie = {(): ([ZERO] * W_bits, [ZERO] * pop_w)}
    for step in range(m):
        p = m - 1 - step
        mw = min(step, D)
        d_list = [V_ge(p, D - w) for w in range(mw + 1)]
        by_par = {}
        for x in ball_lits:
            pref = x[p:]
            by_par.setdefault(pref[1:], set()).add(pref[0])
        nxt = {}
        for par_pref, x_set in by_par.items():
            c.memo.clear()
            acc, pop = trie[par_pref]
            res = _run_1way_step_node(c, acc, pop, p, step, D, W_bits, pop_w, d_list, x_set, exempt=exempt)
            for xlit, val in res.items():
                nxt[(xlit,) + par_pref] = val
        trie = nxt
    addrs = [trie[x][0] for x in ball_lits]
    return c, q, addrs, exempt


def answer_compact_gates(m, D):
    """Exact live-cone gate count of build_answer_compact(m, D) via by-construction node-scoped bijection
    (Lemma 4 of proof.md): replays Stage 0 + top r+1 steps verbatim (<= 2^(r+1)-1 leaves), then counts every
    lower step p < p_stop by canonical-signature single-node replay times exact binomial trie counts."""
    assert D >= 7 and D % 2 == 1 and m >= 2 * D
    r = (D - 1) // 2
    p_stop = m - r - 1
    V_tot = V_ge(m, D)
    W_bits = bw_max(V_tot - 1)
    pop_w = bw_max(D)

    c_top, q, bl = _make_stage0(m, D)
    s0_roots = [w for w, _ in bl.values() if w >= 0]
    top_map = {}
    for s in range(r + 1):
        for E in combinations(range(p_stop - 1, m - 1), s):
            pref = _get_lits(range(p_stop, m), set(E), q, bl)
            assert pref not in top_map
            top_map[pref] = s
    trie = {(): ([ZERO] * W_bits, [ZERO] * pop_w)}
    for step in range(r + 1):
        p = m - 1 - step
        idx_p = p - p_stop
        mw = min(step, D)
        d_list = [V_ge(p, D - w) for w in range(mw + 1)]
        by_par = {}
        for x in top_map:
            pref = x[idx_p:]
            by_par.setdefault(pref[1:], set()).add(pref[0])
        nxt = {}
        for par_pref, x_set in by_par.items():
            c_top.memo.clear()
            acc, pop = trie[par_pref]
            res = _run_1way_step_node(c_top, acc, pop, p, step, D, W_bits, pop_w, d_list, x_set)
            for xlit, val in res.items():
                nxt[(xlit,) + par_pref] = val
        trie = nxt

    step_cache = {}

    def eval_step_sig(step, sig):
        key = (step, sig)
        if key in step_cache:
            return step_cache[key]
        p = m - 1 - step
        acc_sig, pop_sig = sig
        cg = Circuit()
        in_map = {}

        def dec(vec):
            out = []
            for base, neg in vec:
                if base in (ZERO, ONE):
                    out.append(base)
                else:
                    if base not in in_map:
                        in_map[base] = cg.input()
                    out.append(cg.NOT(in_map[base]) if neg else in_map[base])
            return out

        acc_in = dec(acc_sig)
        pop_in = dec(pop_sig)
        x_in = cg.input()
        cg.memo.clear()
        b_par = len(cg.nodes)

        mw = min(step, D)
        d_list = [V_ge(p, D - w) for w in range(mw + 1)]
        need_pop = p > 0
        pw_now = min(pop_w, (step + 1).bit_length())
        if p == 0:
            acc_p1, _ = add_constant(cg, acc_in, 1, W_bits)
            _, ge_D = add_constant(cg, pop_in[:pop_w], (1 << pop_w) - D, pop_w)
            acc1 = build_mux_tree(cg, [acc_in, acc_p1], [ge_D])
        else:
            d_cache = {}
            cands = []
            for d in d_list:
                if d not in d_cache:
                    d_cache[d] = acc_in if d == 0 else add_constant(cg, acc_in, d, W_bits)[0]
                cands.append(d_cache[d])
            acc1 = cands[0] if len(cands) == 1 else build_mux_tree(cg, cands, pop_in[: (len(cands) - 1).bit_length()])
        if need_pop:
            if step < D:
                pop_inc, _ = add_constant(cg, pop_in[:pw_now], 1, pw_now)
            else:
                pop_inc_raw, _ = add_constant(cg, pop_in[:pop_w], 1, pop_w)
                _, ge_D = add_constant(cg, pop_in[:pop_w], (1 << pop_w) - D, pop_w)
                pop_inc = build_mux_tree(cg, [pop_inc_raw, pop_in[:pop_w]], [ge_D])
        b_ch = len(cg.nodes)
        cg.memo.clear()
        acc_new = build_mux_tree(cg, [acc_in, acc1], [x_in])
        if need_pop:
            pn = build_mux_tree(cg, [pop_in[:pw_now], pop_inc], [x_in])
            pop_new = pn + [ZERO] * (pop_w - pw_now)
        else:
            pop_new = [ZERO] * pop_w
        ws_new = [w for w in acc_new + pop_new if w >= 0]

        def live_set(roots):
            lv = set()
            stk = [w for w in roots if w >= 0]
            while stk:
                u = stk.pop()
                if u in lv:
                    continue
                lv.add(u)
                nd = cg.nodes[u]
                if nd[0] == "g":
                    if nd[2] >= 0:
                        stk.append(nd[2])
                    if nd[3] >= 0:
                        stk.append(nd[3])
                elif nd[0] == "not" and nd[1] >= 0:
                    stk.append(nd[1])
            return lv

        lv_non1 = live_set(ws_new)
        g_par_non1 = sum(1 for u in lv_non1 if b_par <= u < b_ch)
        g_ch_non1 = sum(1 for u in lv_non1 if u >= b_ch)
        in_live_mask = tuple(w in lv_non1 for w in acc_in + pop_in)
        if p == 0:
            lv_one = live_set(acc1)
            g_par_one = sum(1 for u in lv_one if b_par <= u < b_ch)
            nxt_sig = None
        else:
            g_par_one = 0
            nxt_sig = _canon_state(cg, acc_new, pop_new)
        res = (g_par_non1, g_ch_non1, g_par_one, nxt_sig, in_live_mask)
        step_cache[key] = res
        return res

    sig_by_pref = {pref: _canon_state(c_top, *trie[pref]) for pref in top_map}
    top_roots = list(s0_roots)
    for pref, (acc, pop) in trie.items():
        sig = sig_by_pref[pref]
        _, _, _, _, live_m = eval_step_sig(r + 1, sig)
        for w, is_lv in zip(acc + pop, live_m):
            if w >= 0 and is_lv:
                top_roots.append(w)
    tot = c_top.size(top_roots, clear_memo=True)
    del c_top, trie, top_roots

    cur_sigs = {}
    for pref, s_top in top_map.items():
        key = (sig_by_pref[pref], r - s_top)
        cur_sigs[key] = cur_sigs.get(key, 0) + 1

    for step in range(r + 1, m):
        p = m - 1 - step
        nxt_sigs = {}
        for (sig, rem_r), mult in cur_sigs.items():
            g_par_non1, g_ch_non1, g_par_one, nxt_sig, live_m = eval_step_sig(step, sig)
            if p > 0:
                if step > r + 1:
                    acc_s, pop_s = sig
                    for (b_, _), lv_ in zip(acc_s + pop_s, live_m):
                        if b_ >= 0:
                            assert lv_, ("dead_mid_wire", m, D, step)
                n_par = V(p_stop - 1 - p, rem_r)
                n_non1 = V(p_stop - p, rem_r)
                tot += mult * (n_par * g_par_non1 + n_non1 * g_ch_non1)
                nxt_sigs[(nxt_sig, rem_r)] = nxt_sigs.get((nxt_sig, rem_r), 0) + mult
            else:
                acc_s, pop_s = sig
                for (b_, _), lv_ in zip(acc_s + pop_s, live_m):
                    if b_ >= 0:
                        assert lv_, ("dead_p0_wire", m, D, step)
                n_non1 = V(p_stop - 2, rem_r)
                n_one = V(p_stop - 2, rem_r - 1)
                tot += mult * (n_non1 * (g_par_non1 + g_ch_non1) + n_one * g_par_one)
        cur_sigs = nxt_sigs
    return tot


# ----------------------------------------------------------------------------- Reconstruct: Compact Coeffs (§4.4)
def xor_tree_interleaved(c, wires):
    items = []
    lo, hi = 0, len(wires) - 1
    while lo < hi:
        items.append(c.XOR(wires[lo], wires[hi]))
        lo += 1
        hi -= 1
    if lo == hi:
        items.append(wires[lo])
    while len(items) > 1:
        nxt = [c.XOR(items[i], items[i + 1]) for i in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items = nxt
    return items[0]


def _mid_out_idx(m):
    mid = m // 2
    out = [mid]
    for d in range(1, m):
        if mid - d >= 0:
            out.append(mid - d)
        if mid + d < m:
            out.append(mid + d)
    return out


def build_popcount_thr_range(c, bits, lo_k, hi_k):
    """Exact 0-NOT threshold DP computing ge[k] = [popcount(bits) >= k] for lo_k <= k <= hi_k."""
    m = len(bits)
    dp = {0: ONE}
    for idx, x in enumerate(bits):
        rem = m - 1 - idx
        nxt = {0: ONE}
        for k in range(1, min(hi_k, idx + 1) + 1):
            if k + rem < lo_k:
                continue
            has_same = k in dp
            has_prev = (k - 1) in dp
            if has_prev:
                t1 = x if dp[k - 1] == ONE else c.AND(dp[k - 1], x)
            if has_same and has_prev:
                nxt[k] = ONE if dp[k] == ONE else c.OR(dp[k], t1)
            elif has_prev:
                nxt[k] = t1
            elif has_same:
                nxt[k] = dp[k]
        dp = nxt
    return {k: dp[k] for k in range(lo_k, hi_k + 1) if k in dp}


def popcount_thr_range_gates(m, D):
    """Exact closed-form gate count of build_popcount_thr_range on m inputs for [D - r, D + r] (§4.4)."""
    assert D >= 7 and D % 2 == 1 and m >= 2 * D
    r = (D - 1) // 2
    return (6 * r + 1) * m - 10 * r * r - 6 * r - 1


def coeff_compact_gates(m, D):
    """Exact closed-form live-cone gate count of build_reconstruct_compact_coeff(m, D) (§4.4)."""
    assert D >= 7 and D % 2 == 1 and m >= 2 * D
    r = (D - 1) // 2
    n_p = m - 1
    p_stop = m - r - 1
    p_alpha = m - r - 2
    g_shared = 4 * (m - 1)
    g_seen = p_stop - 1
    g_alpha = 3 * p_alpha - 3
    g_vt_qt_gam = 3 * p_stop + 1
    g_qge = popcount_thr_range_gates(m, D)
    g_s1 = p_stop + n_p
    g_dp = sum(
        C(n_p, s) * (2 * s + 2) + C(n_p - max(0, r - 1 - s), s)
        for s in range(2, r + 1)
    )
    g_out = 1 + sum(
        C(n_p, s) * ((2 if s <= r - 2 else (4 if s == r - 1 else 3)) + 2 * s + 1)
        for s in range(1, r + 1)
    )
    shared_tail_pi = (1 << r) - 1 - r
    shared_top_par = sum(C(r - max(0, r - 1 - s), s) for s in range(2, r + 1)) + r
    return g_shared + 2 * (g_seen + g_alpha + g_vt_qt_gam + g_qge + g_s1 + g_dp + g_out) - shared_tail_pi - shared_top_par


def build_reconstruct_compact_coeff(m, D):
    """Exact Reconstruct coefficient subcircuit computing c_eff_j(E) = c_j(E) AND [|q_j xor 1_{phi(E)}| >= D] (§4.4)."""
    assert D >= 7 and D % 2 == 1 and m >= 2 * D
    r = (D - 1) // 2
    n_p = m - 1
    p_stop = m - r - 1
    p_alpha = m - r - 2
    c = Circuit()
    v = [c.input() for _ in range(m)]
    q1 = [c.input() for _ in range(m)]
    q2 = [c.input() for _ in range(m)]
    q1_par = xor_tree_interleaved(c, q1)
    beta = xor_tree_interleaved(c, [v[0]] + [c.OR(q1[p], v[p]) for p in range(1, m)])
    dv = [c.XOR(v[t], v[t + 1]) for t in range(p_stop)]
    shared_nq = {t: c.gate(0b0010, v[t + 1], q1[t + 1]) for t in range(p_stop, n_p)}

    outs_per_server = []
    ord_q = _mid_out_idx(m)
    sig_srv1, par0_srv1 = {}, {}
    for srv_idx, q in enumerate((q1, q2)):
        seen = [ZERO] * m
        seen[1] = q[0]
        for p in range(2, p_stop + 1):
            seen[p] = c.OR(seen[p - 1], q[p - 1])
        alpha = c.AND(q[0], v[0])
        for p in range(1, p_alpha):
            if p == p_alpha - 1:
                a_t = c.gate(0b0100, v[p], seen[p])
            else:
                a_t = c.AND(c.gate(0b0100, q[p], seen[p]), v[p])
            alpha = c.OR(alpha, a_t)
        vt = [c.XOR(v[t], c.AND(seen[t + 1], dv[t])) for t in range(p_stop)] + [v[t + 1] for t in range(p_stop, n_p)]
        qt = [c.AND(seen[t + 1], q[t + 1]) for t in range(p_stop)] + [q[t + 1] for t in range(p_stop, n_p)]
        gamma = c.gate(0b1011, alpha, beta)
        qge = build_popcount_thr_range(c, [q[i] for i in ord_q], D - r, D + r)

        pi, psi_h, sig, kge = {}, {}, {}, {}
        for t in range(n_p):
            E = (t,)
            pi[E] = vt[t]
            sig[E] = qt[t]
            nq_t = shared_nq[t] if t >= p_stop else c.gate(0b0100, qt[t], vt[t])
            psi_h[E] = c.AND(alpha, nq_t)
            kge[E] = {1: qt[t]}
        for s in range(2, r + 1):
            sig_limit = n_p - max(0, r - 1 - s)
            for E in combinations(range(n_p), s):
                E0, t = E[:-1], E[-1]
                pi[E] = c.AND(pi[E0], vt[t])
                psi_h[E] = c.XOR(c.AND(psi_h[E0], vt[t]), c.AND(pi[E0], psi_h[(t,)]))
                if t < sig_limit:
                    if srv_idx == 1 and E[0] >= p_stop:
                        sig[E] = sig_srv1[E]
                    else:
                        sig[E] = c.XOR(sig[E0], qt[t])
                kge_E = {1: c.OR(kge[E0][1], qt[t])}
                for u in range(2, s):
                    kge_E[u] = c.OR(kge[E0][u], c.AND(kge[E0][u - 1], qt[t]))
                kge_E[s] = c.AND(kge[E0][s - 1], qt[t])
                kge[E] = kge_E

        def compute_geD(E):
            s = len(E)
            if s == 0:
                return qge[D]
            acc = qge[D - s]
            for u in range(1, s + 1):
                acc = c.AND(acc, c.gate(0b1011, kge[E][u], qge[D - s + 2 * u]))
            return acc

        flip_rm1 = ((r - 1) ^ srv_idx) & 1
        srv_outs = [c.AND(gamma, compute_geD(()))]
        for s in range(1, r + 1):
            for E in combinations(range(n_p), s):
                if s <= r - 2:
                    c_raw = c.XOR(c.AND(pi[E], gamma), psi_h[E])
                elif s == r - 1:
                    if srv_idx == 1 and E[0] >= p_stop:
                        inv = ((r - 1) & 1) ^ 1
                        sel = c.gate(0b0111 if inv else 0b1011, alpha, par0_srv1[E])
                    else:
                        par_e = c.XNOR(sig[E], q1_par) if flip_rm1 else c.XOR(sig[E], q1_par)
                        if srv_idx == 0 and E[0] >= p_stop:
                            par0_srv1[E] = par_e
                        sel = c.gate(0b1011, alpha, par_e)
                    c_raw = c.XOR(c.AND(pi[E], sel), psi_h[E])
                else:
                    if srv_idx == 1 and E[0] >= p_stop:
                        sel = c.gate(0b1011 if (r & 1) else 0b0111, alpha, sig[E])
                    else:
                        sel = c.gate(0b0111, alpha, sig[E])
                    c_raw = c.XOR(c.AND(pi[E], sel), psi_h[E])
                srv_outs.append(c.AND(c_raw, compute_geD(E)))
        if srv_idx == 0:
            sig_srv1 = sig
        outs_per_server.append(srv_outs)
    return c, v, q1, q2, outs_per_server


# ----------------------------------------------------------------------------- small-case test & ODC audits (§8.5)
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
    n_nodes = len(nodes)
    val = [0] * (n_nodes + 2)
    val[ZERO] = 0
    val[ONE] = mask
    for wire, column in zip(c.inputs, columns):
        val[wire] = column & mask
    for i, node in enumerate(nodes):
        kind = node[0]
        if kind == "g":
            tbl = node[1]
            x = val[node[2]]
            y = val[node[3]]
            if tbl == 6:
                val[i] = x ^ y
            elif tbl == 8:
                val[i] = x & y
            elif tbl == 14:
                val[i] = x | y
            elif tbl == 9:
                val[i] = (~(x ^ y)) & mask
            elif tbl == 4:
                val[i] = x & (~y & mask)
            elif tbl == 2:
                val[i] = (~x & mask) & y
            elif tbl == 11:
                val[i] = (~x & mask) | y
            elif tbl == 13:
                val[i] = x | (~y & mask)
            elif tbl == 7:
                val[i] = (~(x & y)) & mask
            elif tbl == 1:
                val[i] = (~(x | y)) & mask
            else:
                val[i] = _slice(tbl, x, y, mask)
        elif kind == "not":
            val[i] = (~val[node[1]]) & mask
    return [val[o] & mask for o in outputs], mask


def _direct_plain_colex(m, D, rank):
    rem, t = rank, D
    exp = [0] * m
    for p in range(m - 1, -1, -1):
        if t > 0 and rem >= C(p, t):
            exp[p] = 1
            rem -= C(p, t)
            t -= 1
    assert t == 0 and rem == 0
    return exp


def _single_gate_odc_scan(c, cols, outputs, count, exempt=()):
    nodes = c.nodes
    n_nodes = len(nodes)
    live = set()
    stk = [w for w in outputs if w >= 0]
    while stk:
        u = stk.pop()
        if u in live:
            continue
        live.add(u)
        nd = nodes[u]
        if nd[0] == "g":
            for ch in (nd[2], nd[3]):
                if ch >= 0:
                    stk.append(ch)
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

    exempt_set = set(exempt)
    targets = [g for g in sorted(live) if nodes[g][0] != "in" and g not in exempt_set]
    if not targets:
        return []

    # Chunked memory-bounded exact evaluation across all `count` inputs (keeps peak RSS < 200 MB even for 400k+ gates)
    chunk_sz = 1024 if (n_nodes * count > 32_000_000) else count
    chunks = []
    if count > 256 and chunk_sz > 256:
        chunks.append((0, 256))
        off = 256
    else:
        off = 0
    while off < count:
        cn = min(chunk_sz, count - off)
        chunks.append((off, cn))
        off += cn

    # Track surviving (g, cand_idx) pairs across chunks
    # cand_idx: 0->0, 1->1, 2->a, 3->~a, 4->b, 5->~b (for not: 0,1,2)
    surv = {}
    for g in targets:
        nd = nodes[g]
        surv[g] = [0, 1, 2] if nd[0] == "not" else [0, 1, 2, 3, 4, 5]

    aff_cache = {}
    for off, cn in chunks:
        if not surv:
            break
        cmask = (1 << cn) - 1
        val0 = [0] * (n_nodes + 2)
        val0[ZERO] = 0
        val0[ONE] = cmask
        for wire, col in zip(c.inputs, cols):
            val0[wire] = (col >> off) & cmask
        for i, node in enumerate(nodes):
            kind = node[0]
            if kind == "g":
                val0[i] = _slice(node[1], val0[node[2]], val0[node[3]], cmask)
            elif kind == "not":
                val0[i] = (~val0[node[1]]) & cmask
        for g in list(surv.keys()):
            nd = nodes[g]
            if nd[0] == "not":
                a = nd[1]
                cvals = (0, cmask, val0[a])
            else:
                a, b = nd[2], nd[3]
                cvals = (0, cmask, val0[a], (~val0[a]) & cmask, val0[b], (~val0[b]) & cmask)
            if g not in aff_cache:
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
                aff_cache[g] = (aff_s, aff_o)
            aff_s, aff_o = aff_cache[g]
            kept = []
            for ci in surv[g]:
                cv = cvals[ci]
                if cv == val0[g]:
                    kept.append(ci)
                    continue
                cur = {g: cv}
                for u in aff_s[1:]:
                    un = nodes[u]
                    if un[0] == "g":
                        cur[u] = _slice(un[1], cur.get(un[2], val0[un[2]]), cur.get(un[3], val0[un[3]]), cmask)
                    elif un[0] == "not":
                        cur[u] = (~cur.get(un[1], val0[un[1]])) & cmask
                if all(cur[outputs[idx]] == val0[outputs[idx]] for idx in aff_o):
                    kept.append(ci)
            if kept:
                surv[g] = kept
            else:
                del surv[g]
        del val0
    return sorted(surv.keys())


def _all_wire_equiv_scan(c, cols, outputs, count, exempt=()):
    """Strict all-wire semantic equality and negation-equality scan across all live non-exempt gates."""
    mask = (1 << count) - 1 if count else 0
    nodes = c.nodes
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
    ex = set(exempt)
    max_non_ex = max((i for i in live if nodes[i][0] != "in" and i not in ex), default=-1)
    if max_non_ex < 0:
        return []
    val = [0] * (max_non_ex + 3)
    val[ZERO] = 0
    val[ONE] = mask
    for w, col in zip(c.inputs, cols):
        if w <= max_non_ex:
            val[w] = col & mask
    for i in range(max_non_ex + 1):
        nd = nodes[i]
        if nd[0] == "g":
            val[i] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[i] = (~val[nd[1]]) & mask
    seen = {0: (ZERO, False), mask: (ONE, False)}
    for w in c.inputs:
        if w <= max_non_ex:
            v = val[w]
            if v not in seen:
                seen[v] = (w, False)
            nv = (~v) & mask
            if nv not in seen:
                seen[nv] = (w, True)
    dups = []
    for i in range(max_non_ex + 1):
        nd = nodes[i]
        if nd[0] == "in" or i not in live:
            continue
        v = val[i]
        if i not in ex and v in seen:
            dups.append((i, seen[v]))
        if v not in seen:
            seen[v] = (i, False)
        nv = (~v) & mask
        if nv not in seen:
            seen[nv] = (i, True)
    return dups


UNRANK_SMALL_CASES = [(14, 7), (15, 7), (16, 7), (18, 7)]
ANSWER_SMALL_CASES = [(14, 7), (15, 7), (16, 7)]
PARAMS = [(26, 13)]


def branch_coverage_report(cases=UNRANK_SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = list(PARAMS)
    per_exh, per_cases = {}, {}
    for m, D in cases:
        bc = {}
        build_unrank_plain(m, D, _bc=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((m, D), cnt))
    per_par = {}
    for m, D in target_params:
        bc = {}
        build_unrank_plain(m, D, _bc=bc)
        for name, cnt in bc.items():
            per_par[name] = per_par.get(name, 0) + cnt
    missing = sorted(set(per_par) - set(per_exh))
    assert not missing, ("uncovered_branches", missing)
    return [
        {
            "branch": name,
            "exhaustive_firings": per_exh.get(name, 0),
            "params_firings": per_par.get(name, 0),
            "exhaustive_cases": per_cases.get(name, []),
        }
        for name in sorted(set(per_exh) | set(per_par))
    ]


def _verify_e2e_compact(m, D):
    """End-to-end PIR retrieval on built Preprocess_compact + Unrank + Coin-Mask + Answer_compact + Reconstruct_compact."""
    r = (D - 1) // 2
    M = C(m, D)
    V_tot = V_ge(m, D)
    W_bits = bw_max(V_tot - 1)

    cp, ds_outs = build_preprocess_compact_1copy(m, D)
    assert cp.size(ds_outs) == Z(m, D)
    ca, _, addrs, _ = build_answer_compact(m, D)
    flat_a = [w for ad in addrs for w in ad]
    assert ca.size(flat_a) == answer_compact_gates(m, D)
    cr, _, _, _, co = build_reconstruct_compact_coeff(m, D)
    flat_c = co[0] + co[1]
    assert cr.size(flat_c) == sum(1 for n in cr.nodes if n[0] != "in") == coeff_compact_gates(m, D)

    h = 0x9E3779B97F4A7C15 ^ (m << 8) ^ D
    db = []
    for _ in range(M):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        db.append(h)
    ds_vals, _ = evaluate_sliced(cp, db, ds_outs, 64)
    assert len(ds_vals) == V_tot

    mon_idx = {S: idx for idx, S in enumerate(combinations(range(m), D))}
    cq, s_in, v_out = build_unrank_plain(m, D)
    p_stop = m - r - 1
    test_ranks = [0, 1, C(m - 1, D) - 1, C(m - 1, D), M - 1]
    for _ in range(27):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        test_ranks.append((h >> 32) % M)

    pairs = []
    for rk in test_ranks:
        v_exp = _direct_plain_colex(m, D, rk)
        S_tup = tuple(p for p in range(m) if v_exp[p] == 1)
        target_db = db[mon_idx[S_tup]]
        v_bits, _ = evaluate_sliced(cq, [((rk >> j) & 1) for j in range(len(s_in))], v_out, 1)
        assert v_bits == v_exp
        z_cases = [
            0,
            (1 << m) - 1,
            sum(v_exp[p] << p for p in range(m)),
            sum(1 << p for p in range(p_stop, m)),
            sum(1 << p for p in range(p_stop - 1, m)),
        ]
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        z_cases.append((h >> 32) & ((1 << m) - 1))
        for zv in z_cases:
            q1 = [((zv >> p) & 1) for p in range(m)]
            q2 = [q1[p] ^ v_bits[p] for p in range(m)]
            pairs.append((v_bits, q1, q2, target_db))

    np_cnt = len(pairs)
    v_cols, q1_cols, q2_cols = [0] * m, [0] * m, [0] * m
    for k, (vb, q1, q2, _) in enumerate(pairs):
        bit = 1 << k
        for p in range(m):
            if vb[p]:
                v_cols[p] |= bit
            if q1[p]:
                q1_cols[p] |= bit
            if q2[p]:
                q2_cols[p] |= bit
    ao1, _ = evaluate_sliced(ca, q1_cols, flat_a, np_cnt)
    ao2, _ = evaluate_sliced(ca, q2_cols, flat_a, np_cnt)
    c_vals, _ = evaluate_sliced(cr, v_cols + q1_cols + q2_cols, flat_c, np_cnt)

    R = len(addrs)
    for k, (_, _, _, target_db) in enumerate(pairs):
        acc = 0
        for i in range(R):
            a1 = 0
            a2 = 0
            base = i * W_bits
            for b in range(W_bits):
                if (ao1[base + b] >> k) & 1:
                    a1 |= 1 << b
                if (ao2[base + b] >> k) & 1:
                    a2 |= 1 << b
            assert 0 <= a1 < V_tot and 0 <= a2 < V_tot
            if (c_vals[i] >> k) & 1:
                acc ^= ds_vals[a1]
            if (c_vals[R + i] >> k) & 1:
                acc ^= ds_vals[a2]
        assert acc == target_db, ("e2e_compact_mismatch", m, D, k)
    return np_cnt * 64


def _odc_audits():
    """Run strict in-sandbox ODC AND all-wire equivalence audits across Query, Answer_compact, and Reconstruct_compact."""
    m, D = 14, 7
    M = C(m, D)
    global add_constant, build_mux_tree
    orig_E, orig_M = add_constant, build_mux_tree

    # 1. Exhaustive Query unrank ODC audit on (15, 7) (all M15 = 6,435 valid ranks)
    m15, D15 = 15, 7
    M15 = C(m15, D15)
    exempt_q = set()

    def _wE(c, x, const, width, _bc=None):
        b0 = len(c.nodes)
        res = orig_E(c, x, const, width, _bc)
        exempt_q.update(range(b0, len(c.nodes)))
        return res

    def _wM(c, strings, t, _bc=None):
        b0 = len(c.nodes)
        res = orig_M(c, strings, t, _bc)
        exempt_q.update(range(b0, len(c.nodes)))
        return res

    add_constant, build_mux_tree = _wE, _wM
    try:
        cq, s_in, v_out = build_unrank_plain(m15, D15)
    finally:
        add_constant, build_mux_tree = orig_E, orig_M
    step_r = (M15 // 256) | 1
    seen_r = set()
    rk_perm = []
    for k in range(256):
        rv = (k * step_r) % M15
        if rv not in seen_r:
            seen_r.add(rv)
            rk_perm.append(rv)
    for rv in range(M15):
        if rv not in seen_r:
            rk_perm.append(rv)
    s_cols = [int("".join("1" if ((rk >> j) & 1) else "0" for rk in reversed(rk_perm)), 2) for j in range(len(s_in))]
    rem_q = _single_gate_odc_scan(cq, s_cols, v_out, M15, exempt=exempt_q)
    assert not rem_q, ("unrank_15_7_removable", rem_q)

    # 2. Headline Query unrank ODC + all-wire equivalence audit on PARAMS[0] (2,048 state-stratified ranks)
    hm, hD = PARAMS[0]
    exempt_h = set()

    def _wEh(c, x, const, width, _bc=None):
        b0 = len(c.nodes)
        res = orig_E(c, x, const, width, _bc)
        exempt_h.update(range(b0, len(c.nodes)))
        return res

    def _wMh(c, strings, t, _bc=None):
        b0 = len(c.nodes)
        res = orig_M(c, strings, t, _bc)
        exempt_h.update(range(b0, len(c.nodes)))
        return res

    add_constant, build_mux_tree = _wEh, _wMh
    try:
        cqh, sh, vh = build_unrank_plain(hm, hD)
    finally:
        add_constant, build_mux_tree = orig_E, orig_M
    Mh = C(hm, hD)
    ranks_set = set()
    for p in range(hm):
        for t in range(1, min(hD, p + 1) + 1):
            hi_need = hD - t
            if hi_need > hm - 1 - p:
                continue
            hi_pool = list(range(p + 1, hm))
            lo_pool = list(range(p))
            for hi in (hi_pool[:hi_need], hi_pool[-hi_need:] if hi_need else []):
                if t - 1 <= p:
                    ranks_set.add(sum(C(u, idx + 1) for idx, u in enumerate(sorted(hi + [p] + lo_pool[: t - 1]))))
                    ranks_set.add(sum(C(u, idx + 1) for idx, u in enumerate(sorted(hi + [p] + (lo_pool[-(t - 1) :] if t > 1 else [])))))
                if t <= p:
                    ranks_set.add(sum(C(u, idx + 1) for idx, u in enumerate(sorted(hi + lo_pool[:t]))))
                    ranks_set.add(sum(C(u, idx + 1) for idx, u in enumerate(sorted(hi + lo_pool[-t:]))))
    hh = 0xCAFEBABE12345678 ^ (hm * 1009 + hD)
    while len(ranks_set) < 2048:
        hh = (hh * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        ranks_set.add((hh >> 20) % Mh)
    ranks_h = sorted(ranks_set)
    step_h = (len(ranks_h) // 256) | 1
    seen_h = set()
    rh_perm = []
    for k in range(256):
        idx = (k * step_h) % len(ranks_h)
        if idx not in seen_h:
            seen_h.add(idx)
            rh_perm.append(ranks_h[idx])
    for idx, rv in enumerate(ranks_h):
        if idx not in seen_h:
            rh_perm.append(rv)
    sh_cols = [int("".join("1" if ((rk >> j) & 1) else "0" for rk in reversed(rh_perm)), 2) for j in range(len(sh))]
    rem_qh = _single_gate_odc_scan(cqh, sh_cols, vh, len(rh_perm), exempt=exempt_h)
    assert not rem_qh, ("unrank_headline_removable", rem_qh)
    dups_qh = _all_wire_equiv_scan(cqh, sh_cols, vh, len(rh_perm), exempt=exempt_h)
    assert not dups_qh, ("unrank_headline_all_wire_dups", dups_qh)

    # 3. Exhaustive 2^14 = 16,384 query strict ODC AND all-wire equivalence audit on Answer_compact(14, 7)
    ca, _, addrs, exempt_a = build_answer_compact(m, D, track_exempt=True)
    flat_a = [w for ad in addrs for w in ad]
    non_ex_a = sum(1 for i, nd in enumerate(ca.nodes) if nd[0] != "in" and i not in exempt_a)
    assert non_ex_a == 4 * (m - (D - 1) // 2 - 1) - 3
    N_q = 1 << m
    q_perm = [(k * 40507 + 12345) & (N_q - 1) for k in range(N_q)]
    q_cols = [int("".join("1" if ((qv >> p) & 1) else "0" for qv in reversed(q_perm)), 2) for p in range(m)]
    rem_a = _single_gate_odc_scan(ca, q_cols, flat_a, N_q, exempt=exempt_a)
    assert not rem_a, ("answer_14_7_removable", rem_a)
    dups_a = _all_wire_equiv_scan(ca, q_cols, flat_a, N_q, exempt=exempt_a)
    assert not dups_a, ("answer_14_7_all_wire_dups", dups_a)
    # Also verify Stage 0 of headline (hm, hD) has 0 all-wire duplicates across pivot-stratified queries
    c0_h, _, bl0_h = _make_stage0(hm, hD)
    s0_h_roots = [w for w, _ in bl0_h.values() if w >= 0]
    q_h_samples = []
    for p_piv in range(hm + 1):
        for _ in range(32):
            hh = (hh * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            hi_bits = ((hh >> 20) & ((1 << (hm - p_piv)) - 1)) << p_piv if p_piv < hm else 0
            q_h_samples.append(hi_bits)
    n_qh = len(q_h_samples)
    q_h_cols = [0] * hm
    for k, qv in enumerate(q_h_samples):
        bit = 1 << k
        for p in range(hm):
            if (qv >> p) & 1:
                q_h_cols[p] |= bit
    dups_s0h = _all_wire_equiv_scan(c0_h, q_h_cols, s0_h_roots, n_qh)
    assert not dups_s0h, ("stage0_headline_all_wire_dups", dups_s0h)
    del exempt_a, q_cols, q_h_cols
    gc.collect()

    # 4. Strict 64-DB final-protocol-output ODC + all-wire equivalence audit on Reconstruct_compact(14, 7) using ACTUAL Answer_compact(14, 7) responses!
    cp, ds_outs = build_preprocess_compact_1copy(m, D)
    h = 0x9E3779B97F4A7C15
    db = []
    for _ in range(M):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        db.append(h)
    ds_vals, _ = evaluate_sliced(cp, db, ds_outs, 64)
    V_tot = V_ge(m, D)
    W_bits = bw_max(V_tot - 1)

    cr, _, _, _, co = build_reconstruct_compact_coeff(m, D)
    flat_c = co[0] + co[1]
    r = (D - 1) // 2
    R = V(m - 1, r)
    all_v = [sum(1 << p for p in S) for S in combinations(range(m), D)]
    ord_q = _mid_out_idx(m)
    samples = []
    for pref_len in range(1, m + 1):
        q_ones = sum(1 << ord_q[i] for i in range(pref_len))
        q_zeros = ((1 << m) - 1) ^ q_ones
        for qb in (q_ones, q_zeros):
            for flip_i in range(m):
                q2b = qb ^ (1 << ord_q[flip_i])
                h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                vv = all_v[(h >> 32) % len(all_v)]
                samples.append((vv, q2b, q2b ^ vv))
                samples.append((vv, q2b ^ vv, q2b))
    for p_piv in range(m):
        q_tail = sum(1 << u for u in range(p_piv, m))
        q_gap = (1 << p_piv) | sum(1 << u for u in range(p_piv + 2, m))
        for _ in range(20):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            vv = all_v[(h >> 32) % len(all_v)]
            for qb in (q_tail, q_gap):
                samples.append((vv, qb, qb ^ vv))
                samples.append((vv, qb ^ vv, qb))
    for _ in range(1600):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        vv = all_v[(h >> 32) % len(all_v)]
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        q1v = (h >> 32) & ((1 << m) - 1)
        samples.append((vv, q1v, q1v ^ vv))

    cnt = len(samples)
    mk_s = (1 << cnt) - 1
    v_cols, q1_cols, q2_cols = [0] * m, [0] * m, [0] * m
    for k, (vv, q1v, q2v) in enumerate(samples):
        bit = 1 << k
        for p in range(m):
            if (vv >> p) & 1:
                v_cols[p] |= bit
            if (q1v >> p) & 1:
                q1_cols[p] |= bit
            if (q2v >> p) & 1:
                q2_cols[p] |= bit
    dups_r = _all_wire_equiv_scan(cr, v_cols + q1_cols + q2_cols, flat_c, cnt)
    assert not dups_r, ("reconstruct_14_7_all_wire_dups", dups_r)
    # Evaluate ACTUAL submitted Answer_compact circuit ca in 512-sample chunks to keep RAM < 250 MB!
    ans_64 = [[0] * cnt for _ in range(2 * R)]
    for j, qc in enumerate((q1_cols, q2_cols)):
        for off in range(0, cnt, 512):
            c_n = min(512, cnt - off)
            cm = (1 << c_n) - 1
            ao, _ = evaluate_sliced(ca, [(col >> off) & cm for col in qc], flat_a, c_n)
            for ei in range(R):
                base = ei * W_bits
                col_words = ao[base : base + W_bits]
                row = ans_64[j * R + ei]
                for kk in range(c_n):
                    addr = 0
                    for b in range(W_bits):
                        if (col_words[b] >> kk) & 1:
                            addr |= 1 << b
                    row[off + kk] = ds_vals[addr]
            del ao
    del ca, addrs, flat_a
    gc.collect()

    val0 = {ZERO: 0, ONE: mk_s}
    for wire, col in zip(cr.inputs, v_cols + q1_cols + q2_cols):
        val0[wire] = col
    for i, node in enumerate(cr.nodes):
        if node[0] == "g":
            val0[i] = _slice(node[1], val0[node[2]], val0[node[3]], mk_s)
    children = [[] for _ in range(len(cr.nodes))]
    for i, node in enumerate(cr.nodes):
        if node[0] == "g":
            children[node[2]].append(i)
            children[node[3]].append(i)
    out_map = {}
    for idx, w in enumerate(flat_c):
        out_map.setdefault(w, []).append(idx)
    rem_r = []
    for g, node in enumerate(cr.nodes):
        if node[0] == "in":
            continue
        a, b = node[2], node[3]
        cands = [0, mk_s, val0[a], (~val0[a]) & mk_s, val0[b], (~val0[b]) & mk_s]
        aff = {g}
        stk = [g]
        while stk:
            u = stk.pop()
            for ch in children[u]:
                if ch not in aff:
                    aff.add(ch)
                    stk.append(ch)
        aff_s = sorted(aff)
        aff_o = [idx for u in aff_s for idx in out_map.get(u, ())]
        for cv in cands:
            if cv == val0[g]:
                rem_r.append(g)
                break
            cur = {g: cv}
            for u in aff_s[1:]:
                un = cr.nodes[u]
                cur[u] = _slice(un[1], cur.get(un[2], val0[un[2]]), cur.get(un[3], val0[un[3]]), mk_s)
            any_flip = 0
            flips = []
            for idx in aff_o:
                d = cur[flat_c[idx]] ^ val0[flat_c[idx]]
                if d:
                    any_flip |= d
                    flips.append((idx, d))
            changed = False
            tmp = any_flip
            while tmp:
                lsb = tmp & -tmp
                k = lsb.bit_length() - 1
                xor_delta = 0
                for idx, d in flips:
                    if d & lsb:
                        xor_delta ^= ans_64[idx][k]
                if xor_delta:
                    changed = True
                    break
                tmp ^= lsb
            if not changed:
                rem_r.append(g)
                break
    assert not rem_r, ("reconstruct_14_7_removable", rem_r)

    return {
        "unrank_15_7_exhaustive_ranks": M15,
        "unrank_15_7_non_exempt_removable": len(rem_q),
        f"unrank_{hm}_{hD}_stratified_ranks": len(rh_perm),
        f"unrank_{hm}_{hD}_non_exempt_removable": len(rem_qh),
        f"unrank_{hm}_{hD}_all_wire_dups": len(dups_qh),
        "answer_14_7_exhaustive_queries": N_q,
        "answer_14_7_non_exempt_gates": non_ex_a,
        "answer_14_7_non_exempt_removable": len(rem_a),
        "answer_14_7_all_wire_dups": len(dups_a),
        f"stage0_{hm}_{hD}_all_wire_dups": len(dups_s0h),
        "reconstruct_14_7_protocol_samples_x_64db": cnt,
        "reconstruct_14_7_all_wire_dups": len(dups_r),
        "reconstruct_14_7_protocol_output_removable": len(rem_r),
    }


def small_case_test():
    branch_coverage_report()
    checked = 0

    # 1. Exhaustive evaluation of build_unrank_plain across UNRANK_SMALL_CASES
    for m, D in UNRANK_SMALL_CASES:
        M = C(m, D)
        cq, s_in, v_out = build_unrank_plain(m, D)
        assert cq.size(v_out) == Q_unrank_plain(m, D)
        for off in range(0, M, 4096):
            end = min(M, off + 4096)
            cnt = end - off
            s_cols = [int("".join("1" if ((rk >> j) & 1) else "0" for rk in range(end - 1, off - 1, -1)), 2) for j in range(len(s_in))]
            exp_v = [0] * m
            for rk in range(end - 1, off - 1, -1):
                ve = _direct_plain_colex(m, D, rk)
                for p in range(m):
                    exp_v[p] = (exp_v[p] << 1) | ve[p]
            outs, _ = evaluate_sliced(cq, s_cols, v_out, cnt)
            for p in range(m):
                assert outs[p] == exp_v[p], ("unrank_mismatch", m, D, off, p)
            checked += cnt

    # 2. Exhaustive 2^m bit-sliced evaluation + monolithic == exact bijection gate count on ALL ANSWER_SMALL_CASES
    for m, D in ANSWER_SMALL_CASES:
        r = (D - 1) // 2
        V_tot = V_ge(m, D)
        W_bits = bw_max(V_tot - 1)
        N_q = 1 << m
        ca, _, addrs, _ = build_answer_compact(m, D)
        flat_a = [w for ad in addrs for w in ad]
        assert ca.size(flat_a, clear_memo=True) == answer_compact_gates(m, D)
        exact_rk = [0] * N_q
        idx_d = 0
        for y in range(N_q):
            rk_y, w_ab = 0, 0
            for p in range(m - 1, -1, -1):
                if (y >> p) & 1:
                    rk_y += V_ge(p, D - w_ab)
                    w_ab += 1
            assert 0 <= rk_y < V_tot
            if y.bit_count() >= D:
                assert rk_y == idx_d
                idx_d += 1
            exact_rk[y] = rk_y
        assert idx_d == V_tot
        rk_tt = [
            int("".join("1" if ((rk >> b) & 1) else "0" for rk in reversed(exact_rk)), 2)
            for b in range(W_bits)
        ]
        geD_tt = int("".join("1" if y.bit_count() >= D else "0" for y in range(N_q - 1, -1, -1)), 2)
        all_ones = (1 << N_q) - 1
        q_cols = []
        for p in range(m):
            blk_lo = (1 << (1 << p)) - 1
            col = blk_lo << (1 << p)
            span = 1 << (p + 1)
            while span < N_q:
                col |= col << span
                span <<= 1
            q_cols.append(col)
        lo_masks = [all_ones ^ q_cols[p] for p in range(m)]
        pstar_masks = []
        rem_q = all_ones
        for p in range(m - 1):
            pm = rem_q & q_cols[p]
            pstar_masks.append(pm)
            rem_q ^= pm
        pstar_masks.append(rem_q)

        Es = [E for s in range(r + 1) for E in combinations(range(m - 1), s)]
        if m <= 15:
            chunk = 2048
            vo = [0] * len(flat_a)
            for off in range(0, N_q, chunk):
                cnt = min(chunk, N_q - off)
                cmask = (1 << cnt) - 1
                sub_q = [(col >> off) & cmask for col in q_cols]
                sub_vo, _ = evaluate_sliced(ca, sub_q, flat_a, cnt)
                for idx_o, val_o in enumerate(sub_vo):
                    vo[idx_o] |= val_o << off
                del sub_vo
            del ca, addrs, flat_a
            gc.collect()
            for ei, E in enumerate(Es):
                lt = 0
                for b in range(W_bits):
                    gb = vo[ei * W_bits + b]
                    if (V_tot >> b) & 1:
                        lt = (~gb & all_ones) | (gb & lt)
                    else:
                        lt = (~gb & all_ones) & lt
                assert lt == all_ones, ("answer_oob", m, D, ei)
                geD_col = 0
                for ps in range(m):
                    pm = pstar_masks[ps]
                    tt = geD_tt
                    for t in E:
                        coord = t if t < ps else t + 1
                        sh = 1 << coord
                        lm = lo_masks[coord]
                        tt = ((tt & lm) << sh) | ((tt >> sh) & lm)
                    geD_col |= tt & pm
                for b in range(W_bits):
                    exp_col = 0
                    for ps in range(m):
                        pm = pstar_masks[ps]
                        tt = rk_tt[b]
                        for t in E:
                            coord = t if t < ps else t + 1
                            sh = 1 << coord
                            lm = lo_masks[coord]
                            tt = ((tt & lm) << sh) | ((tt >> sh) & lm)
                        exp_col |= tt & pm
                    assert (vo[ei * W_bits + b] & geD_col) == (exp_col & geD_col), ("answer_exh_mismatch", m, D, ei, b)
            checked += N_q
            del vo
        else:
            # Verify 4,096 stratified + random queries across all R outputs on (16, 7) after exact DIFF == 0 gate count check
            qs16 = [0, N_q - 1] + [1 << p for p in range(m)] + [((1 << m) - 1) ^ (1 << p) for p in range(m)]
            hh16 = 0x517CC1B727220A95 ^ (m << 8) ^ D
            while len(qs16) < 4096:
                hh16 = (hh16 * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                qs16.append((hh16 >> 20) & (N_q - 1))
            n16 = len(qs16)
            for off in range(0, n16, 512):
                sub_qs = qs16[off : off + 512]
                cn = len(sub_qs)
                sub_cols = [int("".join("1" if ((qv >> p) & 1) else "0" for qv in reversed(sub_qs)), 2) for p in range(m)]
                sub_vo, _ = evaluate_sliced(ca, sub_cols, flat_a, cn)
                for kk, qv in enumerate(sub_qs):
                    ps = (qv & -qv).bit_length() - 1 if qv else m - 1
                    for ei, E in enumerate(Es):
                        addr = 0
                        for b in range(W_bits):
                            if (sub_vo[ei * W_bits + b] >> kk) & 1:
                                addr |= 1 << b
                        assert 0 <= addr < V_tot, ("answer_oob_16", m, D, ei, qv)
                        yv = qv
                        for t in E:
                            yv ^= 1 << (t if t < ps else t + 1)
                        if yv.bit_count() >= D:
                            assert addr == exact_rk[yv], ("answer_16_mismatch", m, D, ei, qv)
                del sub_vo
            del ca, addrs, flat_a
            checked += n16
        del q_cols, rk_tt, lo_masks, pstar_masks
        gc.collect()

    # 3. Exhaustive 2^m functional + closed-form gate-count verification of build_popcount_thr_range (G_qge)
    for pm, pD in ((14, 7), (15, 7)):
        pr = (pD - 1) // 2
        Np = 1 << pm
        c_pop = Circuit()
        p_in = [c_pop.input() for _ in range(pm)]
        qge_p = build_popcount_thr_range(c_pop, [p_in[i] for i in _mid_out_idx(pm)], pD - pr, pD + pr)
        ks = sorted(qge_p.keys())
        assert c_pop.size([qge_p[k] for k in ks]) == popcount_thr_range_gates(pm, pD)
        p_cols = [int("".join("1" if ((v >> p) & 1) else "0" for v in range(Np - 1, -1, -1)), 2) for p in range(pm)]
        p_vo, _ = evaluate_sliced(c_pop, p_cols, [qge_p[k] for k in ks], Np)
        for ki, k in enumerate(ks):
            exp_p = int("".join("1" if v.bit_count() >= k else "0" for v in range(Np - 1, -1, -1)), 2)
            assert p_vo[ki] == exp_p, ("popcount_thr_mismatch", pm, pD, k)
        checked += Np
    for pm, pD in ((18, 9), (22, 11)) + tuple(PARAMS):
        pr = (pD - 1) // 2
        c_pop = Circuit()
        p_in = [c_pop.input() for _ in range(pm)]
        qge_p = build_popcount_thr_range(c_pop, [p_in[i] for i in _mid_out_idx(pm)], pD - pr, pD + pr)
        assert c_pop.size(list(qge_p.values())) == popcount_thr_range_gates(pm, pD)

    # 4. Full E2E PIR retrieval on (14, 7) and (15, 7) + exact Reconstruct counts on r = 3, 4, 5
    checked += _verify_e2e_compact(14, 7)
    checked += _verify_e2e_compact(15, 7)
    for m, D in ((18, 9), (22, 11)):
        cr, _, _, _, co = build_reconstruct_compact_coeff(m, D)
        flat_c = co[0] + co[1]
        assert cr.size(flat_c, clear_memo=True) == sum(1 for n in cr.nodes if n[0] != "in") == coeff_compact_gates(m, D)
        del cr, co, flat_c
        gc.collect()

    # 5. Headline unrank functional spot-check!
    for hm, hD in PARAMS:
        Mh = C(hm, hD)
        cqh, sh, vh = build_unrank_plain(hm, hD)
        assert cqh.size(vh) == Q_unrank_plain(hm, hD)
        hh = 0x517CC1B727220A95 ^ (hm << 16) ^ hD
        ranks = [0, 1, C(hm - 1, hD) - 1, C(hm - 1, hD), Mh - 2, Mh - 1]
        while len(ranks) < 128:
            hh = (hh * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            ranks.append((hh >> 20) % Mh)
        ranks = sorted(set(ranks))
        s_cols = [int("".join("1" if ((rk >> j) & 1) else "0" for rk in reversed(ranks)), 2) for j in range(len(sh))]
        outs, _ = evaluate_sliced(cqh, s_cols, vh, len(ranks))
        for k, rk in enumerate(ranks):
            ve = _direct_plain_colex(hm, hD, rk)
            for p in range(hm):
                assert ((outs[p] >> k) & 1) == ve[p]
        checked += len(ranks)

    return checked


# ----------------------------------------------------------------------------- cost theorem (§0, §5)
def point(m, D, w=W):
    r = (D - 1) // 2
    M = C(m, D)
    n0 = w * M
    S = w * V_ge(m, D)
    R = V(m - 1, r)
    U = w * R
    GA = answer_compact_gates(m, D)
    GP = w * Z(m, D)
    Cq = m
    Ca = U
    GQ = Q_unrank_plain(m, D) + m
    GR = coeff_compact_gates(m, D) + w * (4 * R - 1) + 3 * (w - 1)
    srv = dict(S=S, R=R, B=R, U=U, GA=GA, GP=GP, Cq=Cq, Ca=Ca)
    return dict(
        family="compact-binary-finite-differences",
        variant="cbfd-pstar-pure-em-1way-4KiB",
        params=dict(m=m, D=D),
        source_stated=True,
        n0=n0,
        servers=[dict(srv), dict(srv)],
        GQ=GQ,
        GR=GR,
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(m, D, w) for m, D in PARAMS]


def _yukon_entrypoint():
    raw = sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            print(p["params"], "n0=%d" % p["n0"], "W=%d" % (s["U"] + s["GA"]), "S=%d" % s["S"])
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
            m, D = p["params"]["m"], p["params"]["D"]
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"c{m}D{D}",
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
            "copies": [{"n": str(10 ** k), "X": "c26D13", "a": "3"}],
        }))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
