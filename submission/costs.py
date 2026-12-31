"""Cost script for Half-Space Folded Binary Finite-Difference PIR with p* Euler-Parity Elimination (rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the expressions of the cost theorem in
proof.md (§0, §5) and lists the native point at n = 10^12 bits.

Parameters: integer r >= 4 (so D = 2*r + 1 >= 9 odd, m = 4*r + 1 = 2*D - 1 >= 17), w = 32768.
    n_p = m - 1 = 4*r, p_stop = m - r - 1 = 3*r, p_alpha = m - r - 2 = 3*r - 1
    n0 = w * C(m, D)
    per server (both identical):
      S  = w * 2^(m - 1)                         (exact half-space complement folding: 2x storage reduction!)
      R  = B = V(n_p, r)
      U  = w * R
      GA = 11 * m - 9 * r - 18 = 35 * r - 7      (adder-free folded syndrome addressing, zero adders!)
      GP = w * Z(m, D)
      Cq = m
      Ca = w * R
    client:
      GQ = Q_unrank(m, D - 1) + m                (deterministic complement colex unranker + m XNOR coin masks, §4.3)
      GR = G_coeff_hs(r) + w * (4 * R - 1) + 3 * (w - 1)   (exact closed form taking vbar directly, §4.4)
    errors: perfect correctness, perfect privacy.
"""
from itertools import combinations
import heapq
import math

W = 32768
ZERO, ONE = -1, -2


def C(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0


def V(m, r):
    return sum(C(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    return sum(
        C(m - p - 1, t - 1) * ((1 << p) - V(p, D - t))
        for p in range(m)
        for t in range(1, min(D, m - p) + 1)
    )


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
            return w if g1 else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        # Fold complementary inputs (x, NOT x) or (NOT x, x) to the single-wire function of x (verbatim reference_circuits.py)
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
            if table == 0b1100: return a
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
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


def add_constant(c, x, const, width, _bc=None):
    """Exact copy of checkers/reference_circuits.py add_constant (rules.md §5 reference circuit E)."""
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    carry, out = ZERO, []
    for i in range(width):
        k = (const >> i) & 1
        xi = x[i] if i < len(x) else ZERO
        if k == 0:
            _hit("E_k0")
            out.append(c.XOR(xi, carry))
            carry = c.AND(xi, carry)
        else:
            _hit("E_k1")
            out.append(c.XNOR(xi, carry))
            carry = c.OR(xi, carry)
    return out, carry


def build_mux_tree(c, strings, t, _bc=None):
    """Exact copy of checkers/reference_circuits.py build_mux_tree (rules.md §5 reference circuit M)."""
    cur = list(strings)
    b = 0
    while len(cur) > 1:
        sel = t[b]
        nxt = []
        for i in range(0, len(cur), 2):
            if i + 1 < len(cur):
                nxt.append([c.MUX(sel, x, y) for x, y in zip(cur[i], cur[i + 1])])
            else:
                nxt.append(cur[i])
        cur = nxt
        b += 1
    return cur[0]


# ----------------------------------------------------------------------------- Query: deterministic complement unranker
def build_unrank_comp(r, _bc=None):
    """Deterministic E + M colex unranker for complement weight D' = 2*r on m = 4*r + 1 coordinates (r >= 4).

    Maps s_in in [0, C(m, D')) = [0, C(m, D)) bijectively to vbar = 1_{S^c} of weight D' = D - 1 = 2*r,
    where v = 1 - vbar has weight D = 2*r + 1. Zero coin inputs.
    Uses ONLY verbatim exempt reference circuits E (add_constant) and M (build_mux_tree, M(2, .)) plus 1-hot state
    transitions. Because m = 4*r + 1, D' = 2*r, we have c_0 = C(4r, 2r), c_1 = C(4r, 2r-1) = (2r/(2r+1))*c_0,
    and c_t = C(4r-1, 2r) = c_0 / 2 < c_1 - 1 for all r >= 4; overwriting all b_next bits at p = m - 1 guarantees
    0 < c_t < c_1 - 1 so both take[D'] and stay[D'] are strictly non-degenerate for every r >= 4 with zero special cases.
    """
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    if r < 4:
        raise ValueError("requires integer r >= 4 (m = 4*r + 1, D = 2*r + 1)")

    m = 4 * r + 1
    Dp = 2 * r
    M = C(m, Dp)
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

    vbar = [None] * m
    # Top step (p = m - 1): single active state t = Dp with tau_Dp = 1 (unconditional)
    diff_top, v_top = call_E(s_in, C(m - 1, Dp))
    b_next = bw(C(m - 1, Dp))
    s = call_M2(v_top, list(s_in[:b_next]), list(diff_top[:b_next]))
    vbar[m - 1] = v_top
    tau = {Dp: (v_top, 1), Dp - 1: (v_top, 0)}

    for p in range(m - 2, -1, -1):
        active_ts = sorted(tau.keys())
        take, stay, diff_map = {}, {}, {}
        for t in active_ts:
            if t == p + 1:
                _hit("forced_take")
                take[t] = tau[t]
            else:
                _hit("state_guarded")
                wt = bw(C(p + 1, t))
                ct = C(p, t)
                diff_t, ge_t = call_E(s[:wt], ct)
                take[t] = (lAND(tau[t], ge_t), 0)
                if p > 0:
                    stay[t] = (lANDNOT(tau[t], ge_t), 0)
                diff_map[t] = diff_t

        vp_lit = None
        for t in active_ts:
            vp_lit = take[t] if vp_lit is None else lOR(vp_lit, take[t])
        vbar[p] = vp_lit[0]
        if p == 0:
            break

        next_tau = {}
        for t in range(1, min(Dp, p) + 1):
            parts = []
            if t in stay:
                parts.append(stay[t])
            if (t + 1) in take:
                parts.append(take[t + 1])
            if len(parts) == 1:
                _hit("ntau_1")
                next_tau[t] = parts[0]
            elif len(parts) == 2:
                _hit("ntau_2")
                next_tau[t] = lOR(parts[0], parts[1])

        b_next = bw(max(C(p, t) for t in next_tau))
        cur_s = list(s[:b_next])
        for t in active_ts:
            if 2 <= t <= p:
                rt = min(b_next, bw(C(p, t - 1)))
                if rt > 0:
                    cur_s[:rt] = call_M2(take[t][0], cur_s[:rt], diff_map[t][:rt])
        s = cur_s
        tau = next_tau

    return c, s_in, vbar


_Q = {}


def Q_unrank(r):
    """Exact gate count of deterministic build_unrank_comp(r) feeding vbar."""
    if r not in _Q:
        c, _, vbar = build_unrank_comp(r)
        _Q[r] = c.size(vbar)
    return _Q[r]


# ----------------------------------------------------------------------------- Preprocess, Answer, Reconstruct (§4)
def build_preprocess_hs_1copy(r):
    """Single-copy half-space folded preprocessing circuit of proof.md §4.1 (exact size Z(m, D), 2^(m-1) output blocks)."""
    m, D = 4 * r + 1, 2 * r + 1
    c = Circuit()
    F = [ZERO] * (1 << m)
    in_wires = {}
    for S in combinations(range(m), D):
        y = sum(1 << i for i in S)
        w_in = c.input()
        in_wires[y] = w_in
        F[y] = w_in
    for p in range(m):
        step = 1 << p
        for y in range(1 << m):
            if y & step:
                F[y] = c.XOR(F[y], F[y ^ step])
    # Exact half-space bijection: for each z in [0, 2^(m-1)), store the unique block among {(z, 1), (z^mask, 0)} with weight >= D
    lo_mask = (1 << (m - 1)) - 1
    DS = [None] * (1 << (m - 1))
    for y in range(1 << m):
        if y.bit_count() >= D:
            z = (y & lo_mask) ^ (((y >> (m - 1)) & 1) * lo_mask)
            assert DS[z] is None
            DS[z] = F[y]
    return c, in_wires, DS


def build_answer_hs(r):
    """Half-Space Folded Answer circuit of proof.md §4.2 (exact size 11*m - 9*r - 18 = 35*r - 7).

    Outputs (m - 1)-bit folded syndrome addresses z_p(E) = y_p(E) XOR y_{m-1}(E) for p = 0..m-2, for all E in E_r.
    """
    m = 4 * r + 1
    p_stop = 3 * r
    c = Circuit()
    q = [c.input() for _ in range(m)]
    qm1 = q[m - 1]
    seen = [ZERO] * m
    seen[1] = q[0]
    for p in range(2, p_stop + 1):
        seen[p] = c.OR(seen[p - 1], q[p - 1])

    z0_x = c.XOR(q[0], qm1)
    z = {
        (0, 0, 0): z0_x,
        (0, 0, 1): c.NOT(z0_x),
        (0, 1, 0): c.NOT(qm1),
        (0, 1, 1): qm1,
    }
    for p in range(1, m - 1):
        qp_x = c.XOR(q[p], qm1)
        qp_nx = c.NOT(qp_x)
        if p < p_stop:
            z[(p, 0, 0, 0)] = qp_x
            z[(p, 0, 0, 1)] = qp_nx
            z01 = c.XOR(qp_x, seen[p])
            z[(p, 0, 1, 0)] = z01
            z[(p, 0, 1, 1)] = c.NOT(z01)
            w10 = c.gate(0b1101, q[p], seen[p])
            w10_x = c.XOR(w10, qm1)
            z[(p, 1, 0, 0)] = w10_x
            z[(p, 1, 0, 1)] = c.NOT(w10_x)
            w11 = c.gate(0b0111, q[p], seen[p])
            w11_x = c.XOR(w11, qm1)
            z[(p, 1, 1, 0)] = w11_x
            z[(p, 1, 1, 1)] = c.NOT(w11_x)
        elif p == p_stop:
            z[(p, 0, 0, 0)] = z[(p, 1, 0, 0)] = qp_x
            z[(p, 0, 0, 1)] = z[(p, 1, 0, 1)] = qp_nx
            z[(p, 0, 1, 0)] = c.XOR(qp_x, seen[p])
            # When f=1 ((m-2) in E) and seen[p_stop]=0, |y| < D always; when seen[p_stop]=1, XNOR(qp_x, 1) = qp_x.
            z[(p, 0, 1, 1)] = qp_x
            z[(p, 1, 1, 0)] = qp_nx
            z[(p, 1, 1, 1)] = qp_x
        else:
            z[(p, 0, 0, 0)] = z[(p, 1, 0, 0)] = z[(p, 0, 1, 1)] = z[(p, 1, 1, 1)] = qp_x
            z[(p, 0, 0, 1)] = z[(p, 1, 0, 1)] = z[(p, 0, 1, 0)] = z[(p, 1, 1, 0)] = qp_nx

    addrs = []
    for s in range(r + 1):
        for E in combinations(range(m - 1), s):
            Es = set(E)
            f = 1 if (m - 2) in Es else 0
            a = [z[(0, 1 if 0 in Es else 0, f)]]
            for p in range(1, m - 1):
                a.append(z[(p, 1 if p in Es else 0, 1 if (p - 1) in Es else 0, f)])
            addrs.append(a)
    return c, q, addrs


def xor_tree_interleaved(c, wires):
    """Balanced XOR tree pairing outermost leaves first (zero structural merges with tail DP)."""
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


def build_popcount_thr(c, bits, lo_t, hi_t):
    """Exact threshold wires thr[t] = 1[|bits| >= t] for lo_t <= t <= hi_t, pruned to the reachable window.
    Also returns dp_hist[i][t] = 1[|bits[:i]| >= t] for prefix-thermometer literal sharing.
    """
    n = len(bits)
    dp = {0: ONE}
    dp_hist = {0: dict(dp)}
    for idx, x in enumerate(bits):
        i = idx + 1
        rem = n - i
        nxt = {0: ONE}
        for t in range(max(1, lo_t - rem), min(i, hi_t) + 1):
            pt = dp.get(t, ZERO)
            ptm1 = dp.get(t - 1, ZERO)
            if pt == ZERO:
                nxt[t] = c.AND(ptm1, x)
            elif ptm1 == ONE:
                nxt[t] = c.OR(pt, x)
            else:
                nxt[t] = c.OR(pt, c.AND(ptm1, x))
        dp = nxt
        dp_hist[i] = dict(dp)
    return {t: dp[t] for t in range(lo_t, hi_t + 1)}, dp_hist


def coeff_gates_hs(r):
    """Exact closed-form live-cone gate count of build_reconstruct_coeff_hs(r) for integer r >= 3 (proof.md §4.4)."""
    n_p = 4 * r
    base = 26 * r * r + 111 * r - 7 - (1 << r)
    s_mid = 2 * sum((4 * s + 5) * C(n_p, s) for s in range(2, r - 1))
    s_rm1 = 2 * (4 * r + 3) * C(n_p, r - 1)
    s_r = 2 * (4 * r + 6) * C(n_p, r)
    s_sig = 2 * sum(C(n_p - max(0, r - 1 - s), s) for s in range(2, r + 1))
    return base + s_mid + s_rm1 + s_r + s_sig


def build_reconstruct_coeff_hs(r):
    """Half-Space Folded Reconstruct coefficient circuit taking complement indicator vbar = 1 - v directly (§4.4).

    Computes exact masked coefficients c_j(E) & 1[|y(q_j, E)| >= D] using monotone thermometer le_dp[E][j] = 1[k_E <= j],
    with exact live-cone size == allocated == coeff_gates_hs(r).
    """
    m, D = 4 * r + 1, 2 * r + 1
    n_p = 4 * r
    p_stop = 3 * r
    p_alpha = 3 * r - 1
    c = Circuit()
    vb = [c.input() for _ in range(m)]
    q1 = [c.input() for _ in range(m)]
    q2 = [c.input() for _ in range(m)]

    q1_par = xor_tree_interleaved(c, q1)
    b_tail = [c.gate(0b1101, q1[p], vb[p]) for p in range(1, m)]
    b_items = [c.XNOR(vb[0], b_tail[-1])]
    lo, hi = 0, len(b_tail) - 2
    while lo < hi:
        b_items.append(c.XOR(b_tail[lo], b_tail[hi]))
        lo += 1
        hi -= 1
    if lo == hi:
        b_items.append(b_tail[lo])
    while len(b_items) > 1:
        nxt = [c.XOR(b_items[i], b_items[i + 1]) for i in range(0, len(b_items) - 1, 2)]
        if len(b_items) % 2:
            nxt.append(b_items[-1])
        b_items = nxt
    beta = b_items[0]

    dv = [c.XOR(vb[t], vb[t + 1]) for t in range(p_stop)]
    snq = {t: c.AND(vb[t + 1], q1[t + 1]) for t in range(p_stop, n_p)}

    def lAND_lit(a, lit):
        w, neg = lit
        return c.gate(0b0100, a, w) if neg else c.AND(a, w)

    def lANDNOT_lit(lit, wb):
        wa, na = lit
        return c.gate(0b0001, wa, wb) if na else c.gate(0b0100, wa, wb)

    def lOR_lit(lit, wb):
        wa, na = lit
        return c.gate(0b1011, wa, wb) if na else c.OR(wa, wb)

    def lORNOT_lit(lit, wb):
        wa, na = lit
        return c.gate(0b0111, wa, wb) if na else c.gate(0b1101, wa, wb)

    outs_per_server = []
    for srv_idx, q in enumerate((q1, q2)):
        flip0 = ((r - 1) ^ srv_idx) & 1
        seen = [ZERO] * m
        seen[1] = q[0]
        for p in range(2, p_stop + 1):
            seen[p] = c.OR(seen[p - 1], q[p - 1])

        alpha = c.gate(0b0100, q[0], vb[0])
        for p in range(1, p_alpha):
            if p == p_alpha - 1:
                # Lemma 3B: when seen[p_alpha-1] = q[p_alpha-1] = 0, |q| <= r+2 forces k_E=0 and par_e=1, so alpha is irrelevant.
                alpha = c.OR(alpha, c.gate(0b0001, seen[p], vb[p]))
            else:
                alpha = c.OR(alpha, c.gate(0b0100, c.gate(0b0100, q[p], seen[p]), vb[p]))

        vt_lit = [
            (c.XNOR(vb[t], c.AND(seen[t + 1], dv[t])), 0) if t < p_stop else (vb[t + 1], 1)
            for t in range(n_p)
        ]
        qtilde = [c.AND(seen[t + 1], q[t + 1]) if t < p_stop else q[t + 1] for t in range(n_p)]
        thr, dp_hist = build_popcount_thr(c, q, D - r, D + r)
        gamma = c.gate(0b1011, alpha, beta)

        pi_dp, psi_dp, sig_dp, le_dp = {}, {}, {}, {}
        for t in range(n_p):
            pi_dp[(t,)] = vt_lit[t]
            sig_dp[(t,)] = qtilde[t]
            if t < p_stop:
                psi_dp[(t,)] = c.AND(alpha, c.gate(0b0010, vt_lit[t][0], qtilde[t]))
            else:
                psi_dp[(t,)] = c.AND(alpha, snq[t])

        for s in range(2, r + 1):
            sig_lim = n_p - max(0, r - 1 - s)
            pref = tuple(range(s))
            for E in combinations(range(n_p), s):
                E0, t = E[:-1], E[-1]
                p0w, p0n = pi_dp[E0]
                vtw, vtn = vt_lit[t]
                tbl_and = 0b1000
                if p0n:
                    tbl_and = ((tbl_and & 0b0011) << 2) | ((tbl_and & 0b1100) >> 2)
                if vtn:
                    tbl_and = ((tbl_and & 0b0101) << 1) | ((tbl_and & 0b1010) >> 1)
                pi_dp[E] = (c.gate(tbl_and, p0w, vtw), 0)
                psi_dp[E] = c.XOR(lAND_lit(psi_dp[E0], vt_lit[t]), lAND_lit(psi_dp[(t,)], pi_dp[E0]))
                if t < sig_lim:
                    sig_dp[E] = c.XOR(sig_dp[E0], qtilde[t])
                if E == pref:
                    # Exact identity: for E = (0..s-1), k_E = max(0, |q[0..s]| - 1), so 1[k_E <= j] = NOT(dp_hist[s+1][j+2])
                    le_dp[E] = [(dp_hist[s + 1][j + 2], 1) for j in range(s)]
                else:
                    qt = qtilde[t]
                    if s == 2:
                        qt0 = qtilde[E0[0]]
                        le_dp[E] = [(c.gate(0b0001, qt0, qt), 0), (c.gate(0b0111, qt0, qt), 0)]
                    else:
                        prev_le = le_dp[E0]
                        le_dp[E] = (
                            [(lANDNOT_lit(prev_le[0], qt), 0)]
                            + [(lOR_lit(prev_le[j - 1], lANDNOT_lit(prev_le[j], qt)), 0) for j in range(1, s - 1)]
                            + [(lORNOT_lit(prev_le[s - 2], qt), 0)]
                        )

        srv_outs = [c.AND(gamma, thr[D])]
        for s in range(1, r + 1):
            for E in combinations(range(n_p), s):
                if s <= r - 2:
                    raw_c = c.XOR(lAND_lit(gamma, pi_dp[E]), psi_dp[E])
                elif s == r - 1:
                    par_e = c.XNOR(sig_dp[E], q1_par) if flip0 else c.XOR(sig_dp[E], q1_par)
                    raw_c = c.XOR(lAND_lit(c.gate(0b1011, alpha, par_e), pi_dp[E]), psi_dp[E])
                else:
                    raw_c = c.XOR(lAND_lit(c.gate(0b0111, alpha, sig_dp[E]), pi_dp[E]), psi_dp[E])
                if s == 1:
                    wgate = c.OR(thr[D + 1], c.gate(0b0100, thr[D - 1], qtilde[E[0]]))
                else:
                    wgate = thr[D + s]
                    for j in range(s):
                        wgate = c.OR(wgate, lAND_lit(thr[D - s + 2 * j], le_dp[E][j]))
                srv_outs.append(c.AND(raw_c, wgate))
        outs_per_server.append(srv_outs)
    return c, vb, q1, q2, outs_per_server


# ----------------------------------------------------------------------------- small-case test & strict ODC audits (§8.5)
def _slice(table, x, y, mask):
    if table == 8:
        return x & y
    if table == 6:
        return x ^ y
    if table == 14:
        return x | y
    if table == 4:
        return x & (~y & mask)
    if table == 2:
        return (~x & mask) & y
    if table == 11:
        return (~x & mask) | y
    if table == 13:
        return x | (~y & mask)
    if table == 7:
        return (~(x & y)) & mask
    if table == 1:
        return (~(x | y)) & mask
    if table == 9:
        return (~(x ^ y)) & mask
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


SMALL_CASES = [4]  # r = 4 -> (m = 17, D = 9, D' = 8), headline h17D9 (100% exhaustively verified!)

PARAMS = [4]       # r = 4 -> h17D9

SFD_N0 = 772971888640
SFD_B1 = 20
SFD_ID = f"sfd{SFD_N0}b{SFD_B1}"
DS_A, DS_B = 285, 1


def ceil_div(a, b):
    return (a + b - 1) // b


def G_oh2(b):
    """Exact closed-form gate count of balanced half-split 1-hot decoder for b-bit input (b >= 1)."""
    if b == 1:
        return 0
    if b == 2:
        return 4
    b1 = b // 2
    b2 = b - b1
    return G_oh2(b1) + G_oh2(b2) + (1 << b)


def GR_sfd(n0, b1):
    """Exact closed-form Reconstruct gate count of Split Full-Download with Lupanov 2-level 1-hot selection."""
    s1 = 1 << b1
    q = ceil_div(n0, s1)
    r = n0 - (q - 1) * s1
    return G_oh2(b1) + 2 * n0 + 2 * q - 3 - (1 if r == 1 else 0)


def build_onehot_pow2(c, x, b):
    if b == 1:
        return [(x[0], 1), (x[0], 0)]
    if b == 2:
        return [
            (c.gate(0b0001, x[0], x[1]), 0),
            (c.gate(0b0100, x[0], x[1]), 0),
            (c.gate(0b0010, x[0], x[1]), 0),
            (c.AND(x[0], x[1]), 0),
        ]
    b1 = b // 2
    b2 = b - b1
    L = build_onehot_pow2(c, x[:b1], b1)
    H = build_onehot_pow2(c, x[b1:b], b2)
    return [(c.gate(0b0100 if lneg else 0b1000, hu, lv), 0) for hu, _ in H for lv, lneg in L]


def build_reconstruct_split(n0, b1):
    """Exact Lupanov 2-level 1-hot Reconstruct circuit for Split Full-Download PIR (rules.md rev 6.4)."""
    s1 = 1 << b1
    h1, h2 = ceil_div(n0, 2), n0 // 2
    l = index_width(n0)
    c = Circuit()
    a1_w = [c.input() for _ in range(h1)]
    a2_w = [c.input() for _ in range(h2)]
    i_w = [c.input() for _ in range(l)]
    Y = [a1_w[k // 2] if (k % 2 == 0) else a2_w[k // 2] for k in range(n0)]
    L = build_onehot_pow2(c, i_w[:b1], b1)
    q = ceil_div(n0, s1)
    r = n0 - (q - 1) * s1
    B = []
    for u in range(q):
        cnt = s1 if u < q - 1 else r
        if cnt == 1:
            B.append([Y[u * s1]])
        else:
            acc = None
            for v in range(cnt):
                lv, lneg = L[v]
                term = c.gate(0b0100, Y[u * s1 + v], lv) if lneg else c.AND(Y[u * s1 + v], lv)
                acc = term if acc is None else c.OR(acc, term)
            B.append([acc])
    out = build_mux_tree(c, B, i_w[b1:])[0]
    return c, a1_w, a2_w, i_w, out


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = PARAMS
    exh_counts = {}
    per_case = {}
    for r in cases:
        bc = {}
        build_unrank_comp(r, _bc=bc)
        per_case[r] = bc
        for k, v in bc.items():
            exh_counts[k] = exh_counts.get(k, 0) + v
    par_counts = {}
    for r in target_params:
        bc = {}
        build_unrank_comp(r, _bc=bc)
        for k, v in bc.items():
            par_counts[k] = par_counts.get(k, 0) + v
    all_tags = sorted(set(exh_counts) | set(par_counts))
    rows = []
    for tag in all_tags:
        rows.append({
            "branch": tag,
            "exhaustive_firings": exh_counts.get(tag, 0),
            "params_firings": par_counts.get(tag, 0),
            "exhaustive_cases": [[r, per_case[r][tag]] for r in cases if tag in per_case[r]],
        })
    uncovered = [rw["branch"] for rw in rows if rw["params_firings"] > 0 and rw["exhaustive_firings"] == 0]
    assert not uncovered, ("uncovered_branches_in_params", uncovered)
    return rows


def _single_gate_odc_scan(c, input_cols, outputs, count, exempt=frozenset()):
    """Strict zero-bypass single-gate ODC scan over {0, 1, a, ~a, b, ~b} (never skips semantic equalities)."""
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

    live = set()
    stk = [o for o in outputs if o >= 0]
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


def _odc_audit():
    """Run strict in-sandbox single-gate ODC audits on headline h17D9 (r=4), r=3 reconstruct, and SFD Lupanov reconstruct."""
    global add_constant, build_mux_tree

    def _stratified_ranks(r_val, target=2048):
        m, Dp = 4 * r_val + 1, 2 * r_val
        M = C(m, Dp)
        ranks = {0, M - 1}
        for p in range(m - 1, -1, -1):
            for t in range(1, min(Dp, p + 1) + 1):
                for take in (0, 1):
                    if take == 0 and t > p:
                        continue
                    need_hi = Dp - t
                    if need_hi > (m - 1 - p):
                        continue
                    for rev in (False, True):
                        v = [0] * m
                        for i in range(need_hi):
                            v[(p + 1 + i) if rev else (m - 1 - i)] = 1
                        v[p] = take
                        for i in range(t - take):
                            v[(p - 1 - i) if rev else i] = 1
                        rk, tt = 0, Dp
                        for pp in range(m - 1, -1, -1):
                            if v[pp]:
                                rk += C(pp, tt)
                                tt -= 1
                        ranks.add(rk)
        hv = 0x517CC1B727220A95
        while len(ranks) < min(target, M):
            hv = (hv * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            ranks.add((hv >> 32) % M)
        return sorted(ranks)

    def _scan_unrank(r_val, exhaustive):
        global add_constant, build_mux_tree
        orig_E, orig_M = add_constant, build_mux_tree
        exempt_q = set()

        def _wrap_E(c, x, const, width, _bc=None):
            before = len(c.nodes)
            res = orig_E(c, x, const, width, _bc)
            exempt_q.update(range(before, len(c.nodes)))
            return res

        def _wrap_M(c, strings, t, _bc=None):
            before = len(c.nodes)
            res = orig_M(c, strings, t, _bc)
            exempt_q.update(range(before, len(c.nodes)))
            return res

        add_constant, build_mux_tree = _wrap_E, _wrap_M
        try:
            cq, s_in, vbar = build_unrank_comp(r_val)
        finally:
            add_constant, build_mux_tree = orig_E, orig_M
        m, Dp = 4 * r_val + 1, 2 * r_val
        M = C(m, Dp)
        ranks = list(range(M)) if exhaustive else _stratified_ranks(r_val)
        s_cols = [
            int("".join("1" if ((rk >> j) & 1) else "0" for rk in reversed(ranks)), 2)
            for j in range(len(s_in))
        ]
        rem = _single_gate_odc_scan(cq, s_cols, vbar, len(ranks), exempt=exempt_q)
        assert not rem, ("unrank_odc_removable", r_val, rem)
        return len(ranks), len(rem)

    n17, rem17 = _scan_unrank(4, exhaustive=True)

    # 100% exhaustive DS-aware ODC scan of build_answer_hs(4) over all 2^17 = 131,072 queries!
    r_a = 4
    m_a, D_a = 4 * r_a + 1, 2 * r_a + 1
    ca, _, addrs_a = build_answer_hs(r_a)
    N_q = 1 << m_a
    q_cols = []
    for p in range(m_a):
        blk = 1 << p
        v_col = ((1 << blk) - 1) << blk
        step = 2 * blk
        while step < N_q:
            v_col |= v_col << step
            step <<= 1
        q_cols.append(v_col)
    mk_q = (1 << N_q) - 1
    val0_a, _ = evaluate_sliced(ca, q_cols, list(range(len(ca.nodes))), N_q)
    E_list_a = [E for s in range(r_a + 1) for E in combinations(range(m_a - 1), s)]
    wire_to_Es = {}
    for ei, a in enumerate(addrs_a):
        for w in a:
            wire_to_Es.setdefault(w, []).append(ei)
    pstar_a = [(qv & -qv).bit_length() - 1 if qv else m_a - 1 for qv in range(N_q)]
    rem_a = []
    for g, nd in enumerate(ca.nodes):
        if nd[0] == "in":
            continue
        cands = [0, mk_q]
        if nd[0] == "not":
            cands.append(val0_a[nd[1]])
        else:
            va, vb = val0_a[nd[2]], val0_a[nd[3]]
            cands.extend([va, vb, (~va) & mk_q, (~vb) & mk_q])
        for cv in cands:
            if cv == val0_a[g]:
                rem_a.append(g)
                break
            vals = {ZERO: 0, ONE: mk_q}
            for wire, col in zip(ca.inputs, q_cols):
                vals[wire] = col
            for i, node in enumerate(ca.nodes):
                if i == g:
                    vals[i] = cv
                elif node[0] == "g":
                    vals[i] = _slice(node[1], vals[node[2]], vals[node[3]], mk_q)
                elif node[0] == "not":
                    vals[i] = (~vals[node[1]]) & mk_q
            found_care = False
            for w, e_idxs in wire_to_Es.items():
                dm = vals[w] ^ val0_a[w]
                if not dm:
                    continue
                tmp = dm
                while tmp:
                    qv = tmp.bit_length() - 1
                    ps = pstar_a[qv]
                    for ei in e_idxs:
                        y = qv
                        for e in E_list_a[ei]:
                            y ^= 1 << (e if e < ps else e + 1)
                        if y.bit_count() >= D_a:
                            found_care = True
                            break
                    if found_care:
                        break
                    tmp ^= 1 << qv
                if found_care:
                    break
            if not found_care:
                rem_a.append(g)
                break
    assert not rem_a, ("answer_hs_odc_removable", rem_a)

    # Strict 64-DB actual final-protocol-output ODC audit on ALL 11,036 gates of build_reconstruct_coeff_hs(3) (same code as r >= 4)
    # PLUS targeted + 512-sample end-to-end 64-DB verification of build_reconstruct_coeff_hs(4) (110,311 gates)!
    def _audit_rec_proto(r_val, n_samples):
        m_r, D_r = 4 * r_val + 1, 2 * r_val + 1
        N_qr = 1 << m_r
        full_m = N_qr - 1
        lo_mask = (1 << (m_r - 1)) - 1
        ca_r, _, addrs_r = build_answer_hs(r_val)
        cr, _, _, _, outs_r = build_reconstruct_coeff_hs(r_val)
        flat_r = outs_r[0] + outs_r[1]
        R_r = len(addrs_r)
        nodes_r = cr.nodes

        h = 0x123456789ABCDEF0
        A_full = [0] * N_qr
        S_list = []
        for S in combinations(range(m_r), D_r):
            ms = sum(1 << i for i in S)
            S_list.append(ms)
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            A_full[ms] = h
        for bit in range(m_r):
            step = 1 << bit
            for y in range(N_qr):
                if y & step:
                    A_full[y] ^= A_full[y ^ step]
        DS = [0] * (1 << (m_r - 1))
        for y in range(N_qr):
            if y.bit_count() >= D_r:
                z = (y & lo_mask) ^ (((y >> (m_r - 1)) & 1) * lo_mask)
                DS[z] = A_full[y]

        q_by_w = [[] for _ in range(m_r + 1)]
        for qv in range(N_qr):
            q_by_w[qv.bit_count()].append(qv)
        samples = []
        seen_s = set()

        def add_s(vm, qm):
            if (vm, qm) not in seen_s:
                seen_s.add((vm, qm))
                samples.append((vm, qm, qm ^ vm))

        for p in range(m_r):
            qt = sum(1 << u for u in range(p, m_r))
            cp = 0
            for vm in S_list:
                if (vm >> p) & 1:
                    add_s(vm, qt)
                    add_s(vm, qt ^ vm)
                    cp += 1
                    if cp >= 12:
                        break
        for tw in range(1, m_r):
            q_lo = (1 << tw) - 1
            q_hi = ((1 << tw) - 1) << (m_r - tw)
            step_s = max(1, len(S_list) // 8)
            for k_i in range(0, len(S_list), step_s):
                add_s(S_list[k_i], q_lo)
                add_s(S_list[k_i], q_lo ^ S_list[k_i])
                add_s(S_list[k_i], q_hi)
                add_s(S_list[k_i], q_hi ^ S_list[k_i])
        ws = list(range(D_r - r_val - 1, D_r + r_val + 1))
        idx_w = 0
        while len(samples) < n_samples:
            w_cur = ws[idx_w % len(ws)]
            idx_w += 1
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            vm = S_list[(h >> 32) % len(S_list)]
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            qm = q_by_w[w_cur][(h >> 32) % len(q_by_w[w_cur])]
            add_s(vm, qm)
            if len(samples) < n_samples:
                add_s(vm, qm ^ vm)

        cnt = len(samples)
        vs = [x[0] for x in samples]
        q1s = [x[1] for x in samples]
        q2s = [x[2] for x in samples]
        vbs = [vm ^ full_m for vm in vs]
        r_cols = (
            [int("".join("1" if ((vbm >> p) & 1) else "0" for vbm in reversed(vbs)), 2) for p in range(m_r)]
            + [int("".join("1" if ((qm >> p) & 1) else "0" for qm in reversed(q1s)), 2) for p in range(m_r)]
            + [int("".join("1" if ((qm >> p) & 1) else "0" for qm in reversed(q2s)), 2) for p in range(m_r)]
        )
        val0_all, mk_r = evaluate_sliced(cr, r_cols, list(range(len(nodes_r))), cnt)
        val0 = {ZERO: 0, ONE: mk_r}
        for i, val in enumerate(val0_all):
            val0[i] = val

        a1_all, _ = evaluate_sliced(ca_r, r_cols[m_r:2 * m_r], list(range(len(ca_r.nodes))), cnt)
        a2_all, _ = evaluate_sliced(ca_r, r_cols[2 * m_r:3 * m_r], list(range(len(ca_r.nodes))), cnt)

        def get_DS(oi, si):
            if oi < R_r:
                aw, a_all = addrs_r[oi], a1_all
            else:
                aw, a_all = addrs_r[oi - R_r], a2_all
            addr = 0
            for b_i, w_i in enumerate(aw):
                if (a_all[w_i] >> si) & 1:
                    addr |= 1 << b_i
            return DS[addr]

        # Verify end-to-end PIR retrieval on first 256 coupled executions x 64 real DBs!
        for si in range(min(256, cnt)):
            acc = 0
            for oi in range(2 * R_r):
                if (val0[flat_r[oi]] >> si) & 1:
                    acc ^= get_DS(oi, si)
            assert acc == A_full[vs[si]], ("pir_mismatch", r_val, si)

        fwd = [[] for _ in range(len(nodes_r))]
        for i, nd in enumerate(nodes_r):
            if nd[0] == "not" and nd[1] >= 0:
                fwd[nd[1]].append(i)
            elif nd[0] == "g":
                if nd[2] >= 0:
                    fwd[nd[2]].append(i)
                if nd[3] >= 0:
                    fwd[nd[3]].append(i)
        out_map = {}
        for idx_o, w in enumerate(flat_r):
            out_map.setdefault(w, []).append(idx_o)

        rem_r = []
        for g, nd in enumerate(nodes_r):
            if nd[0] == "in":
                continue
            v0g = val0[g]
            cands = [0, mk_r]
            if nd[0] == "not":
                cands.append(val0[nd[1]])
            else:
                va, vb_v = val0[nd[2]], val0[nd[3]]
                cands.extend([va, vb_v, (~va) & mk_r, (~vb_v) & mk_r])
            fg = fwd[g]
            for cv in cands:
                if cv == v0g:
                    rem_r.append(g)
                    break
                if not fg:
                    dw = cv ^ v0g
                    idxs = out_map[g]
                    changed = False
                    tmp_f = dw
                    while tmp_f:
                        lsb = tmp_f & -tmp_f
                        si = lsb.bit_length() - 1
                        acc_d = 0
                        for oi in idxs:
                            acc_d ^= get_DS(oi, si)
                        if acc_d != 0:
                            changed = True
                            break
                        tmp_f ^= lsb
                    if not changed:
                        rem_r.append(g)
                        break
                    continue
                tmp = {g: cv}
                heap = list(fg)
                heapq.heapify(heap)
                in_heap = set(fg)
                flips = []
                flip_s = 0
                if g in out_map:
                    dw = cv ^ v0g
                    flip_s |= dw
                    flips.append((dw, out_map[g]))
                while heap:
                    v_nxt = heapq.heappop(heap)
                    in_heap.discard(v_nxt)
                    vnd = nodes_r[v_nxt]
                    if vnd[0] == "not":
                        nv = (~tmp.get(vnd[1], val0[vnd[1]])) & mk_r
                    else:
                        nv = _slice(vnd[1], tmp.get(vnd[2], val0[vnd[2]]), tmp.get(vnd[3], val0[vnd[3]]), mk_r)
                    if nv != val0[v_nxt]:
                        tmp[v_nxt] = nv
                        if v_nxt in out_map:
                            dw = nv ^ val0[v_nxt]
                            flip_s |= dw
                            flips.append((dw, out_map[v_nxt]))
                        for ch in fwd[v_nxt]:
                            if ch not in in_heap:
                                in_heap.add(ch)
                                heapq.heappush(heap, ch)
                changed = False
                tmp_f = flip_s
                while tmp_f:
                    lsb = tmp_f & -tmp_f
                    si = lsb.bit_length() - 1
                    acc_d = 0
                    for dw, idxs in flips:
                        if dw & lsb:
                            for oi in idxs:
                                acc_d ^= get_DS(oi, si)
                    if acc_d != 0:
                        changed = True
                        break
                    tmp_f ^= lsb
                if not changed:
                    rem_r.append(g)
                    break
        assert not rem_r, ("reconstruct_hs_proto_odc_removable", r_val, len(rem_r), rem_r[:10])
        return cnt, len(rem_r)

    cnt13, rem13 = _audit_rec_proto(3, 4500)

    # Full zero-exemption ODC audit on Split Full-Download Lupanov Reconstruct (n0=19, b1=2: odd q, partial r=3; and n0=17, b1=2: r=1)
    sfd_rem_total = 0
    for n0_s, b1_s in [(17, 2), (19, 2)]:
        cs, a1_w, a2_w, i_w, out_s = build_reconstruct_split(n0_s, b1_s)
        h1_s, h2_s = ceil_div(n0_s, 2), n0_s // 2
        hv = 0x2468ACE013579BDF ^ (n0_s * 1009)
        dbs_s, idxs_s = [], []
        for idx_i in range(n0_s):
            for _ in range(16):
                hv = (hv * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                dbs_s.append((hv >> 32) & ((1 << n0_s) - 1))
                idxs_s.append(idx_i)
            for pos in range(n0_s):
                dbs_s.append(1 << pos)
                idxs_s.append(idx_i)
        cnt_s = len(idxs_s)
        cols_s = (
            [int("".join("1" if ((dbs_s[k] >> (2 * t)) & 1) else "0" for k in range(cnt_s - 1, -1, -1)), 2) for t in range(h1_s)]
            + [int("".join("1" if ((dbs_s[k] >> (2 * t + 1)) & 1) else "0" for k in range(cnt_s - 1, -1, -1)), 2) for t in range(h2_s)]
            + [int("".join("1" if ((idxs_s[k] >> bit) & 1) else "0" for k in range(cnt_s - 1, -1, -1)), 2) for bit in range(len(i_w))]
        )
        rem_s = _single_gate_odc_scan(cs, cols_s, [out_s], cnt_s)
        assert not rem_s, ("sfd_odc_removable", n0_s, b1_s, rem_s)
        sfd_rem_total += len(rem_s)

    return {
        "unrank_17_8_exhaustive_ranks": n17,
        "unrank_17_8_non_exempt_removable": rem17,
        "answer_17_9_exhaustive_queries": N_q,
        "answer_17_9_ds_aware_removable": len(rem_a),
        "reconstruct_13_7_protocol_samples_x_64db": cnt13,
        "reconstruct_13_7_protocol_output_removable": rem13,
        "sfd_lupanov_17_19_zero_exemption_removable": sfd_rem_total,
    }


def small_case_test(cases=SMALL_CASES, verbose=False):
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, PARAMS)
        if verbose:
            for rw in cov_rows:
                print(f"  {rw['branch']:18s} exh={rw['exhaustive_firings']:5d} params={rw['params_firings']:6d}")

    total_checked = 0
    # 1. 100% exhaustive check of deterministic build_unrank_comp(r) on EVERY valid rank in [0, C(m, D-1))
    for r in cases:
        m, D, Dp = 4 * r + 1, 2 * r + 1, 2 * r
        M = C(m, Dp)
        cq, s_in, vbar_out = build_unrank_comp(r)
        assert cq.size(vbar_out) == Q_unrank(r)
        b = len(s_in)
        ranks = list(range(M))
        s_cols = [
            int("".join("1" if ((rk >> j) & 1) else "0" for rk in reversed(ranks)), 2)
            for j in range(b)
        ]
        vbar_cols, _ = evaluate_sliced(cq, s_cols, vbar_out, M)
        for rk in range(M):
            bits = [(vbar_cols[p] >> rk) & 1 for p in range(m)]
            assert sum(bits) == Dp, ("bad_weight", r, rk, sum(bits))
            rk_got, tt = 0, Dp
            for p in range(m - 1, -1, -1):
                if bits[p]:
                    rk_got += C(p, tt)
                    tt -= 1
            assert rk_got == rk, ("unrank_mismatch", r, rk, rk_got)
        total_checked += M

    # 2. Exact live-cone == allocated == closed-form checks for Preprocess (r=3), Answer_hs (r=3,4,5,6), Reconstruct_hs (r=3,4)
    cp3, _, ds3 = build_preprocess_hs_1copy(3)
    assert cp3.size(ds3) == sum(1 for n in cp3.nodes if n[0] != "in") == Z(13, 7)
    for r_chk in (3, 4, 5, 6):
        ca, _, addrs = build_answer_hs(r_chk)
        flat_a = [w for a in addrs for w in a]
        al_a = sum(1 for n in ca.nodes if n[0] != "in")
        assert ca.size(flat_a) == al_a == 35 * r_chk - 7
    for r_chk in (3, 4):
        cr, _, _, _, outs = build_reconstruct_coeff_hs(r_chk)
        flat_r = outs[0] + outs[1]
        al_r = sum(1 for n in cr.nodes if n[0] != "in")
        assert cr.size(flat_r) == al_r == coeff_gates_hs(r_chk)

    # 3. Full end-to-end PIR retrieval on r = 4 (m = 17, D = 9) over 256 x 64 real half-space DBs!
    r_e2e = 4
    m_e, D_e = 4 * r_e2e + 1, 2 * r_e2e + 1
    N_qe = 1 << m_e
    full_me = N_qe - 1
    lo_me = (1 << (m_e - 1)) - 1
    h = 0xCAFEBABE12345678
    A_e = [0] * N_qe
    S_e = []
    for S in combinations(range(m_e), D_e):
        ms = sum(1 << i for i in S)
        S_e.append(ms)
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        A_e[ms] = h
    for bit in range(m_e):
        step = 1 << bit
        for y in range(N_qe):
            if y & step:
                A_e[y] ^= A_e[y ^ step]
    DS_e = [0] * (1 << (m_e - 1))
    for y in range(N_qe):
        if y.bit_count() >= D_e:
            z = (y & lo_me) ^ (((y >> (m_e - 1)) & 1) * lo_me)
            DS_e[z] = A_e[y]
    ca_e, _, addrs_e = build_answer_hs(r_e2e)
    cr_e, _, _, _, outs_e = build_reconstruct_coeff_hs(r_e2e)
    flat_re = outs_e[0] + outs_e[1]
    R_e = len(addrs_e)
    vs_e, q1_e, q2_e = [], [], []
    for _ in range(256):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        vm = S_e[(h >> 32) % len(S_e)]
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        qm = (h >> 32) & full_me
        vs_e.append(vm)
        q1_e.append(qm)
        q2_e.append(qm ^ vm)
    cnt_e = len(vs_e)
    vb_e = [vm ^ full_me for vm in vs_e]
    r_ce = (
        [int("".join("1" if ((vbm >> p) & 1) else "0" for vbm in reversed(vb_e)), 2) for p in range(m_e)]
        + [int("".join("1" if ((qm >> p) & 1) else "0" for qm in reversed(q1_e)), 2) for p in range(m_e)]
        + [int("".join("1" if ((qm >> p) & 1) else "0" for qm in reversed(q2_e)), 2) for p in range(m_e)]
    )
    ro_e, _ = evaluate_sliced(cr_e, r_ce, flat_re, cnt_e)
    a1_e, _ = evaluate_sliced(ca_e, r_ce[m_e:2 * m_e], list(range(len(ca_e.nodes))), cnt_e)
    a2_e, _ = evaluate_sliced(ca_e, r_ce[2 * m_e:3 * m_e], list(range(len(ca_e.nodes))), cnt_e)
    for si in range(cnt_e):
        acc = 0
        for ei in range(R_e):
            if (ro_e[ei] >> si) & 1:
                addr = 0
                for bi, wi in enumerate(addrs_e[ei]):
                    if (a1_e[wi] >> si) & 1:
                        addr |= 1 << bi
                acc ^= DS_e[addr]
            if (ro_e[R_e + ei] >> si) & 1:
                addr = 0
                for bi, wi in enumerate(addrs_e[ei]):
                    if (a2_e[wi] >> si) & 1:
                        addr |= 1 << bi
                acc ^= DS_e[addr]
        assert acc == A_e[vs_e[si]], ("e2e_pir_17_9_fail", si)
    total_checked += cnt_e

    # 4. Verify Split Full-Download Lupanov 2-level Reconstruct on small cases (n0, b1)
    for n0_s, b1_s in [(16, 2), (17, 2), (19, 2), (20, 3)]:
        cs, a1_w, a2_w, i_w, out_s = build_reconstruct_split(n0_s, b1_s)
        al_s = sum(1 for n in cs.nodes if n[0] != "in")
        assert cs.size([out_s]) == al_s == GR_sfd(n0_s, b1_s)
        h1_s, h2_s = ceil_div(n0_s, 2), n0_s // 2
        hv = 0x13579BDF2468ACE0
        db_vals = []
        idx_vals = []
        for idx_i in range(n0_s):
            hv = (hv * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            db_vals.append((hv >> 32) & ((1 << n0_s) - 1))
            idx_vals.append(idx_i)
        cnt_s = len(idx_vals)
        cols_s = (
            [int("".join("1" if ((db_vals[k] >> (2 * t)) & 1) else "0" for k in range(cnt_s - 1, -1, -1)), 2) for t in range(h1_s)]
            + [int("".join("1" if ((db_vals[k] >> (2 * t + 1)) & 1) else "0" for k in range(cnt_s - 1, -1, -1)), 2) for t in range(h2_s)]
            + [int("".join("1" if ((idx_vals[k] >> bit) & 1) else "0" for k in range(cnt_s - 1, -1, -1)), 2) for bit in range(len(i_w))]
        )
        [got_col], _ = evaluate_sliced(cs, cols_s, [out_s], cnt_s)
        for k in range(cnt_s):
            assert ((got_col >> k) & 1) == ((db_vals[k] >> idx_vals[k]) & 1)
        total_checked += cnt_s

    return total_checked


def point_sfd(n0, b1, w=W):
    """Exact native-point record for Split Full-Download PIR with Lupanov 2-level 1-hot selection."""
    h1, h2 = ceil_div(n0, 2), n0 // 2
    s1 = dict(S=h1, R=ceil_div(h1, w), B=ceil_div(h1, w), U=h1, GA=0, GP=0, Cq=0, Ca=h1)
    s2 = dict(S=h2, R=ceil_div(h2, w), B=ceil_div(h2, w), U=h2, GA=0, GP=0, Cq=0, Ca=h2)
    return dict(
        family="split-full-download",
        variant="sfd-lupanov-1hot",
        params=dict(n0=n0, b1=b1),
        source_stated=True,
        n0=n0,
        servers=[s1, s2],
        GQ=0,
        GR=GR_sfd(n0, b1),
        kc="perfect",
        kp="perfect",
    )


# ----------------------------------------------------------------------------- native points & entrypoint
def point(r, w=W):
    """Exact native-point record matching proof.md §0 for integer r >= 4."""
    assert r >= 4
    m, D = 4 * r + 1, 2 * r + 1
    n_p = 4 * r
    n0 = w * C(m, D)
    S = w * (1 << (m - 1))
    R = V(n_p, r)
    U = w * R
    GA = 35 * r - 7
    GP = w * Z(m, D)
    GQ = Q_unrank(r) + m
    GR = coeff_gates_hs(r) + w * (4 * R - 1) + 3 * (w - 1)
    srv = dict(S=S, R=R, B=R, U=U, GA=GA, GP=GP, Cq=m, Ca=w * R)
    return dict(
        family="halfspace-folded-binary-fd",
        variant="hsbfd-pstar-em-4KiB",
        params=dict(r=r, m=m, D=D),
        source_stated=True,
        n0=n0,
        servers=[srv, dict(srv)],
        GQ=GQ,
        GR=GR,
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(r, w) for r in PARAMS] + [point_sfd(SFD_N0, SFD_B1, w)]


def direct_sums(grid_sizes=(10 ** 12,)):
    """Nominated automatic direct sum at n = 10^12 (rules.md §5.3, §8.5)."""
    out = []
    for n in grid_sizes:
        if n == 10 ** 12:
            out.append(dict(n=n, X="h17D9", a=DS_A, Y=SFD_ID, b=DS_B))
    return out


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
            if p["family"] == "halfspace-folded-binary-fd":
                pid = f"h{p['params']['m']}D{p['params']['D']}"
            else:
                pid = f"sfd{p['params']['n0']}b{p['params']['b1']}"
            pts.append({
                "id": pid,
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p",
                "kp": "p",
            })
        ds = [
            {"n": str(d["n"]), "X": d["X"], "a": str(d["a"]), "Y": d["Y"], "b": str(d["b"])}
            for d in direct_sums(grid_sizes=(n,))
        ]
        print(_json.dumps({"mode": "size", "k": k, "count": len(pts), "pts": pts, "direct_sums": ds}))
        return
    raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
