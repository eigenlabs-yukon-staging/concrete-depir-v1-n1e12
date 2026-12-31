"""Cost script for Plain + Weighted Binary Finite-Difference Direct Sum 1*b30D9 + 1*w30D9 (rules.md rev 6.4).

Standard library only, exact integers, deterministic.
Combines Theorem A (Plain Binary FD with p* Euler-parity elimination, b30D9) and
Theorem B (Weighted Binary FD with p* Euler-parity elimination, w30D9) via direct_sum 1*b30D9 + 1*w30D9
for a new S <= 128n regime record (W = 1,838,874,835, -25.28% below S <= 64n) at n = 10^12 bits.
"""
from itertools import combinations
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


# ----------------------------------------------------------------------------- Query unranking circuit (§4.3)

def _min_other_at_pm2_plain(m, D):
    """Exact O(1) lower bound on s[:wt] at p = m - 2 whenever v_{m-1} == 1 (plain unranker)."""
    wt = bw(C(m - 1, D))
    rt = min(wt, bw(C(m - 1, D - 1)))
    if wt <= rt:
        return 0
    lo, hi = C(m - 1, D), C(m, D) - 1
    mask_hi = ((1 << wt) - 1) ^ ((1 << rt) - 1)
    q_lo, q_hi = lo >> rt, hi >> rt
    wrap_q = 1 << (wt - rt)
    vals = [(q_lo << rt) & mask_hi]
    if q_lo < wrap_q <= q_hi:
        vals.append((wrap_q << rt) - lo)
    return min(vals)


def build_unrank_plain(m, D, _bc=None):
    """Deterministic binary colex unranker for odd D with 7 <= D <= (m - 1) / 2.

    Uses ONLY verbatim reference circuits E (add_constant) and M (build_mux_tree) for arithmetic and
    residual selection, plus exact 1-hot state transitions (with the single proved top-D guard omission
    when C(m - 1, D - 1) <= C(m - 2, D)). Zero Rule-4b shifts, zero interval hulls.
    Inputs: rank s (index_width(C(m, D)) wires; no coin inputs).
    Outputs: membership vector v = 1_S (m wires).
    """
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    if D < 7 or D % 2 == 0 or m < 2 * D + 1:
        raise ValueError("requires odd D with 7 <= D <= (m - 1) / 2")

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

    v = [None] * m
    # Top step (p = m - 1): single active state t = D with tau_D = 1 (unconditional!)
    diff_top, v_top = call_E(s_in, C(m - 1, D))
    b_next = bw(max(C(m - 1, D), C(m - 1, D - 1)))
    r_top = min(b_next, bw(C(m - 1, D - 1)))
    s = list(s_in[:b_next])
    s[:r_top] = call_M2(v_top, s[:r_top], diff_top[:r_top])
    v[m - 1] = v_top
    tau = {D: (v_top, 1), D - 1: (v_top, 0)}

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
                if p == m - 2 and t == D and bw(C(m - 1, D - 1)) == bw(C(m - 1, D)) and C(m - 1, D - 1) <= C(m - 2, D):
                    _hit("top_D_unguarded")
                    take[t] = (ge_t, 0)
                else:
                    _hit("state_guarded")
                    take[t] = (lAND(tau[t], ge_t), 0)
                if p > 0:
                    if p == m - 2 and t == D and _min_other_at_pm2_plain(m, D) >= ct:
                        _hit("stay_D_unguarded")
                        stay[t] = (ge_t, 1)
                    else:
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

    return c, s_in, v


_Q_PLAIN = {}


def Q_unrank_plain(m, D):
    """Exact gate count of deterministic build_unrank_plain(m, D) feeding v."""
    key = (m, D)
    if key not in _Q_PLAIN:
        c, _, v = build_unrank_plain(m, D)
        _Q_PLAIN[key] = c.size(v)
    return _Q_PLAIN[key]


# ----------------------------------------------------------------------------- Preprocess, Answer, Reconstruct (§4)
def build_preprocess_plain(m, D):
    """Single-copy preprocessing circuit of proof.md §4.1 (exact size Z(m, D))."""
    c = Circuit()
    F = [ZERO] * (1 << m)
    for S in combinations(range(m), D):
        F[sum(1 << p for p in S)] = c.input()
    for p in range(m):
        bit = 1 << p
        for y in range(1 << m):
            if y & bit:
                F[y] = c.XOR(F[y], F[y ^ bit])
    return c, F


def build_answer_plain(m, D):
    """DS-aware ODC-irredundant Answer_j circuit of proof.md §4.2 (exact gate count 4*m - 3*r - 6 for r >= 3)."""
    r = (D - 1) // 2
    p_stop = m - r - 1
    c = Circuit()
    q = [c.input() for _ in range(m)]
    seen = [ZERO] * m
    seen[1] = q[0]
    for p in range(2, p_stop + 1):
        seen[p] = c.OR(seen[p - 1], q[p - 1])
    for p in range(p_stop + 1, m):
        seen[p] = ONE

    bit_wire = {}
    for p in range(1, m):
        if p < p_stop:
            bit_wire[(p, 0, 0)] = q[p]
            bit_wire[(p, 1, 0)] = c.gate(0b1101, q[p], seen[p])
            bit_wire[(p, 0, 1)] = c.XOR(q[p], seen[p])
            bit_wire[(p, 1, 1)] = c.gate(0b0111, q[p], seen[p])
        elif p == p_stop:
            bit_wire[(p, 0, 0)] = q[p]
            bit_wire[(p, 1, 0)] = q[p]
            bit_wire[(p, 0, 1)] = c.XOR(q[p], seen[p])
            bit_wire[(p, 1, 1)] = c.NOT(q[p])
        else:
            bit_wire[(p, 0, 0)] = q[p]
            bit_wire[(p, 1, 0)] = q[p]
            bit_wire[(p, 0, 1)] = c.NOT(q[p])
            bit_wire[(p, 1, 1)] = c.NOT(q[p])

    addrs = []
    for s in range(r + 1):
        for E in combinations(range(m - 1), s):
            Eset = set(E)
            addr = [ONE if 0 in Eset else q[0]]
            for p in range(1, m):
                addr.append(bit_wire[(p, 1 if p in Eset else 0, 1 if (p - 1) in Eset else 0)])
            addrs.append(addr)
    return c, q, addrs


def coeff_gates_plain(m, D):
    """Exact closed-form live-cone gate count of build_reconstruct_coeff(m, D) for odd D >= 7, m >= 2*D (§4.4)."""
    r = (D - 1) // 2
    n_p = m - 1
    p_stop = m - r - 1
    p_alpha = m - r - 2
    t_qt = m - r - 3
    shared = 4 * m - 4
    lin = (p_stop - 1) + (3 * p_alpha - 2) + 2 * p_stop + t_qt + 1 + (n_p + p_stop)
    dp_pi_psi = 4 * sum(C(n_p, s) for s in range(2, r + 1))
    dp_sig = sum(C(n_p - max(0, r - 1 - s), s) for s in range(2, r + 1))
    sl0 = 2 * sum(C(n_p, s) for s in range(1, r - 1)) + 4 * C(n_p, r - 1) + 3 * C(n_p, r)
    shared_tail_pi = (1 << r) - 1 - r
    return shared + 2 * (lin + dp_pi_psi + dp_sig + sl0) - shared_tail_pi


def build_reconstruct_coeff_plain(m, D):
    """DS-aware ODC-irredundant coefficient subcircuit of proof.md §4.4 (exact size coeff_gates(m, D))."""
    r = (D - 1) // 2
    n_p = m - 1
    p_stop = m - r - 1
    p_alpha = m - r - 2
    t_qt = m - r - 3
    c = Circuit()
    v = [c.input() for _ in range(m)]
    q1 = [c.input() for _ in range(m)]
    q2 = [c.input() for _ in range(m)]

    q1_par = xor_tree_interleaved(c, q1)
    beta = xor_tree_interleaved(c, [v[0]] + [c.OR(q1[p], v[p]) for p in range(1, m)])
    dv = [c.XOR(v[t], v[t + 1]) for t in range(p_stop)]
    shared_nq = {t: c.gate(0b0010, v[t + 1], q1[t + 1]) for t in range(p_stop, n_p)}

    outs_per_server = []
    for j, q in ((1, q1), (2, q2)):
        seen = [ZERO] * m
        seen[1] = q[0]
        for p in range(2, p_stop + 1):
            seen[p] = c.OR(seen[p - 1], q[p - 1])
        for p in range(p_stop + 1, m):
            seen[p] = ONE

        alpha_terms = [c.AND(q[0], v[0])]
        for p in range(1, p_alpha):
            alpha_terms.append(c.AND(c.gate(0b0100, q[p], seen[p]), v[p]))
        alpha = alpha_terms[0]
        for term in alpha_terms[1:]:
            alpha = c.OR(alpha, term)

        vt, qt = [], []
        for t in range(n_p):
            vt.append(c.XOR(v[t], c.AND(seen[t + 1], dv[t])) if t < p_stop else v[t + 1])
            qt.append(c.AND(seen[t + 1], q[t + 1]) if t < t_qt else q[t + 1])

        gamma = c.gate(0b1011, alpha, beta)
        pi = {(): ONE}
        psi = {(): ZERO}
        sig = {(): ZERO}
        for t in range(n_p):
            pi[(t,)] = vt[t]
            sig[(t,)] = qt[t]
            nq_t = shared_nq[t] if t >= p_stop else c.gate(0b0100, qt[t], vt[t])
            psi[(t,)] = c.AND(alpha, nq_t)
        for s in range(2, r + 1):
            sig_limit = n_p - max(0, r - 1 - s)
            for E in combinations(range(n_p), s):
                E0, t = E[:-1], E[-1]
                pi[E] = c.AND(pi[E0], vt[t])
                psi[E] = c.XOR(c.AND(psi[E0], vt[t]), c.AND(pi[E0], psi[(t,)]))
                if t < sig_limit:
                    sig[E] = c.XOR(sig[E0], qt[t])

        s0 = {(): gamma}
        for s in range(1, r - 1):
            for E in combinations(range(n_p), s):
                s0[E] = c.XOR(c.AND(pi[E], gamma), psi[E])
        flip0 = ((r - 1) ^ (1 if j == 2 else 0)) & 1
        for E in combinations(range(n_p), r - 1):
            par_e = c.XNOR(sig[E], q1_par) if flip0 else c.XOR(sig[E], q1_par)
            s0[E] = c.XOR(c.AND(pi[E], c.gate(0b1011, alpha, par_e)), psi[E])
        for E in combinations(range(n_p), r):
            s0[E] = c.XOR(c.AND(pi[E], c.gate(0b0111, alpha, sig[E])), psi[E])

        outs_per_server.append([s0[E] for s in range(r + 1) for E in combinations(range(n_p), s)])
    return c, v, q1, q2, outs_per_server


# ----------------------------------------------------------------------------- small-case test (rules §8.5)

def _max_partial_update(lo, hi, wt, rt):
    """Exact O(1) max of ((s_old & mask_hi) | (s_old - lo)) over s_old in [lo, hi],
    where s_old - lo < 2^rt, hi < 2^(wt+1), and mask_hi = ((1 << wt) - 1) ^ ((1 << rt) - 1).
    """
    if wt <= rt:
        return hi - lo
    mask_hi = ((1 << wt) - 1) ^ ((1 << rt) - 1)
    q_lo, q_hi = lo >> rt, hi >> rt
    wrap_q = 1 << (wt - rt)
    cands = [q_hi]
    if q_lo < wrap_q <= q_hi:
        cands.append(wrap_q - 1)
    best = -1
    for q in cands:
        blk = q << rt
        seg_hi = min(hi, blk + (1 << rt) - 1)
        val = (blk & mask_hi) + (seg_hi - lo)
        if val > best:
            best = val
    return best


def _max_other_at_pm2(m1, D):
    """Exact O(1) upper bound on s[:wt] at p = m1 - 2 across ALL three tau[D] == 0 transitions:
    (1) Type-1 stay (s < C(m1 - 1, D - 2)),
    (2) Type-1 take (t = D - 2 -> D - 3, low rt1 bits overwritten),
    (3) Type-0 take (t = D -> D - 1, low rt0 bits overwritten).
    """
    wt = bw(C(m1 - 1, D))
    b1 = C(m1 - 1, D - 2) - 1
    rt1 = min(wt, bw(C(m1 - 1, D - 3)))
    b2 = _max_partial_update(C(m1 - 1, D - 2), C(m1, D - 2) - 1, wt, rt1)
    rt0 = min(wt, bw(C(m1 - 1, D - 1)))
    b3 = _max_partial_update(C(m1 - 1, D), C(m1, D) - 1, wt, rt0)
    return max(b1, b2, b3)


def build_unrank_weighted(m1, D, _bc=None):
    """Deterministic weighted colex unranker for odd D with 7 <= D <= m1 / 2.

    Uses ONLY verbatim reference circuits E (add_constant) and M (build_mux_tree) for arithmetic and
    residual selection, plus exact 1-hot state transitions. Zero Rule-4b shifts, zero interval hulls.
    Inputs: rank s (index_width(C(m1, D) + C(m1, D - 2)) wires; no coin inputs).
    Outputs: membership vector v = 1_S (m1 + 1 wires).
    """
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    if D < 7 or D % 2 == 0 or m1 < 2 * D:
        raise ValueError("requires odd D with 7 <= D <= m1 / 2")

    M = C(m1, D) + C(m1, D - 2)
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

    # Top step (p = m1, weight-2 coordinate): compare s_in >= C(m1, D) via E, select residual via M(2, b_next)
    c_top = C(m1, D)
    diff_top, v_m1 = call_E(s_in, c_top)
    b_next = bw(c_top)
    s = call_M2(v_m1, s_in[:b_next], diff_top[:b_next])

    # Exact 1-hot state flags on reachable t in {1..D}
    tau = {D: (v_m1, 1), D - 2: (v_m1, 0)}
    v = [None] * (m1 + 1)
    v[m1] = v_m1

    for p in range(m1 - 1, -1, -1):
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
                if p == m1 - 1 and t == D and C(m1, D - 2) <= C(m1 - 1, D):
                    _hit("top_D_unguarded")
                    take[t] = (ge_t, 0)
                elif p == m1 - 2 and t == D and _max_other_at_pm2(m1, D) < ct:
                    _hit("top_D_pm2_unguarded")
                    take[t] = (ge_t, 0)
                else:
                    _hit("state_guarded")
                    take[t] = (lAND(tau[t], ge_t), 0)
                if p > 0:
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

    return c, s_in, v


_Q_WT = {}


def Q_unrank_weighted(m1, D):
    """Exact gate count of deterministic build_unrank_weighted(m1, D) feeding v."""
    key = (m1, D)
    if key not in _Q_WT:
        c, _, v = build_unrank_weighted(m1, D)
        _Q_WT[key] = c.size(v)
    return _Q_WT[key]


# ----------------------------------------------------------------------------- Preprocess, Answer, Reconstruct (§4.1, §4.2, §4.4)
def build_preprocess_weighted(m1, D):
    """Single-copy preprocessing circuit of proof.md §4.1 (exact size Z(m1, D) + Z(m1, D-2) + 2^m1 - V(m1, D-1))."""
    c = Circuit()
    F0 = [ZERO] * (1 << m1)
    F1 = [ZERO] * (1 << m1)
    for S in combinations(range(m1), D):
        F0[sum(1 << p for p in S)] = c.input()
    for S in combinations(range(m1), D - 2):
        F1[sum(1 << p for p in S)] = c.input()
    for p in range(m1):
        bit = 1 << p
        for y in range(1 << m1):
            if y & bit:
                F0[y] = c.XOR(F0[y], F0[y ^ bit])
                F1[y] = c.XOR(F1[y], F1[y ^ bit])
    sl0 = list(F0)
    sl1 = [c.XOR(F0[y], F1[y]) for y in range(1 << m1)]
    return c, sl0 + sl1


def build_answer_weighted(m1, D):
    """DS-aware ODC-irredundant Answer_j circuit of proof.md §4.2 (exact gate count 4*m1 - 3*r + 1 for r >= 3)."""
    r = (D - 1) // 2
    p_stop = m1 - r + 1
    c = Circuit()
    q = [c.input() for _ in range(m1 + 1)]
    seen = [ZERO] * m1
    seen[1] = q[0]
    for p in range(2, p_stop + 1):
        seen[p] = c.OR(seen[p - 1], q[p - 1])
    for p in range(p_stop + 1, m1):
        seen[p] = ONE

    bit_wire = {}
    for p in range(1, m1):
        if p < p_stop:
            bit_wire[(p, 0, 0)] = q[p]
            bit_wire[(p, 1, 0)] = c.gate(0b1101, q[p], seen[p])
            bit_wire[(p, 0, 1)] = c.XOR(q[p], seen[p])
            bit_wire[(p, 1, 1)] = c.gate(0b0111, q[p], seen[p])
        elif p == p_stop:
            bit_wire[(p, 0, 0)] = q[p]
            bit_wire[(p, 1, 0)] = q[p]
            bit_wire[(p, 0, 1)] = c.XOR(q[p], seen[p])
            bit_wire[(p, 1, 1)] = c.NOT(q[p])
        else:
            bit_wire[(p, 0, 0)] = q[p]
            bit_wire[(p, 1, 0)] = q[p]
            bit_wire[(p, 0, 1)] = c.NOT(q[p])
            bit_wire[(p, 1, 1)] = c.NOT(q[p])

    addrs = []
    for b_last, rad in ((0, r), (1, r - 2)):
        last_w = q[m1] if b_last == 0 else c.NOT(q[m1])
        for s in range(rad + 1):
            for E in combinations(range(m1 - 1), s):
                Eset = set(E)
                addr = [ONE if 0 in Eset else q[0]]
                for p in range(1, m1):
                    addr.append(bit_wire[(p, 1 if p in Eset else 0, 1 if (p - 1) in Eset else 0)])
                addr.append(last_w)
                addrs.append(addr)
    return c, q, addrs


def xor_tree_interleaved(c, wires):
    """Balanced binary XOR tree pairing (0, m-1), (1, m-2), ... at level 0."""
    m = len(wires)
    items = []
    lo, hi = 0, m - 1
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


def coeff_gates_weighted(m1, D):
    """Exact closed-form live-cone gate count of build_reconstruct_coeff(m1, D) for odd D >= 7, m1 >= 2*D (§4.4)."""
    r = (D - 1) // 2
    n_p = m1 - 1
    p_stop = m1 - r + 1
    p_alpha = m1 - r
    t_qt = m1 - r - 1
    shared = 4 * m1 - 4
    lin = (p_stop - 1) + (3 * p_alpha - 2) + 2 * p_stop + t_qt + 1 + (n_p + p_stop)
    dp_pi_psi = 4 * sum(C(n_p, s) for s in range(2, r + 1))
    dp_sig = sum(C(n_p - max(0, r - 3 - s), s) for s in range(2, r + 1))
    sl0 = 2 * sum(C(n_p, s) for s in range(1, r - 1)) + 4 * C(n_p, r - 1) + 3 * C(n_p, r)
    if r == 3:
        sl1 = 2 + 3 * n_p
    else:
        sl1 = 1 + sum(C(n_p, s) for s in range(1, r - 3)) + 5 * C(n_p, r - 3) + 4 * C(n_p, r - 2)
    shared_tail_pi = (1 << (r - 2)) - 1 - (r - 2)
    return shared + 2 * (lin + dp_pi_psi + dp_sig + sl0 + sl1) - shared_tail_pi


def build_reconstruct_coeff_weighted(m1, D):
    """DS-aware ODC-irredundant coefficient subcircuit of proof.md §4.4 (exact size coeff_gates(m1, D))."""
    r = (D - 1) // 2
    n_p = m1 - 1
    p_stop = m1 - r + 1
    p_alpha = m1 - r
    t_qt = m1 - r - 1
    c = Circuit()
    v = [c.input() for _ in range(m1 + 1)]
    q1 = [c.input() for _ in range(m1)]
    q2 = [c.input() for _ in range(m1)]

    q1_par = xor_tree_interleaved(c, q1)
    beta = xor_tree_interleaved(c, [v[0]] + [c.OR(q1[p], v[p]) for p in range(1, m1)])
    dv = [c.XOR(v[t], v[t + 1]) for t in range(p_stop)]
    shared_nq = {t: c.gate(0b0010, v[t + 1], q1[t + 1]) for t in range(p_stop, n_p)}

    vm1 = v[m1]
    outs_per_server = []
    for j, q in ((1, q1), (2, q2)):
        seen = [ZERO] * m1
        seen[1] = q[0]
        for p in range(2, p_stop + 1):
            seen[p] = c.OR(seen[p - 1], q[p - 1])
        for p in range(p_stop + 1, m1):
            seen[p] = ONE

        alpha_terms = [c.AND(q[0], v[0])]
        for p in range(1, p_alpha):
            alpha_terms.append(c.AND(c.gate(0b0100, q[p], seen[p]), v[p]))
        alpha = alpha_terms[0]
        for term in alpha_terms[1:]:
            alpha = c.OR(alpha, term)

        vt, qt = [], []
        for t in range(n_p):
            vt.append(c.XOR(v[t], c.AND(seen[t + 1], dv[t])) if t < p_stop else v[t + 1])
            qt.append(c.AND(seen[t + 1], q[t + 1]) if t < t_qt else q[t + 1])

        gamma = c.gate(0b1011, alpha, beta)
        pi = {(): ONE}
        psi = {(): ZERO}
        sig = {(): ZERO}
        for t in range(n_p):
            pi[(t,)] = vt[t]
            sig[(t,)] = qt[t]
            nq_t = shared_nq[t] if t >= p_stop else c.gate(0b0100, qt[t], vt[t])
            psi[(t,)] = c.AND(alpha, nq_t)
        for s in range(2, r + 1):
            sig_limit = n_p - max(0, r - 3 - s)
            for E in combinations(range(n_p), s):
                E0, t = E[:-1], E[-1]
                pi[E] = c.AND(pi[E0], vt[t])
                psi[E] = c.XOR(c.AND(psi[E0], vt[t]), c.AND(pi[E0], psi[(t,)]))
                if t < sig_limit:
                    sig[E] = c.XOR(sig[E0], qt[t])

        s0 = {(): gamma}
        for s in range(1, r - 1):
            for E in combinations(range(n_p), s):
                s0[E] = c.XOR(c.AND(pi[E], gamma), psi[E])
        flip0 = ((r - 1) ^ (1 if j == 2 else 0)) & 1
        for E in combinations(range(n_p), r - 1):
            par_e = c.XNOR(sig[E], q1_par) if flip0 else c.XOR(sig[E], q1_par)
            s0[E] = c.XOR(c.AND(pi[E], c.gate(0b1011, alpha, par_e)), psi[E])
        for E in combinations(range(n_p), r):
            s0[E] = c.XOR(c.AND(pi[E], c.gate(0b0111, alpha, sig[E])), psi[E])

        s1 = {}
        if r == 3:
            s1[()] = c.AND(vm1, c.gate(0b1011 if j == 1 else 0b0111, alpha, q1_par))
            for t in range(n_p):
                s1[(t,)] = c.AND(vm1, c.XOR(vt[t], c.AND(alpha, qt[t])))
        else:
            s1[()] = c.AND(vm1, gamma)
            for s in range(1, r - 3):
                for E in combinations(range(n_p), s):
                    s1[E] = c.AND(vm1, s0[E])
            flip1 = ((r - 3) ^ (1 if j == 2 else 0)) & 1
            for E in combinations(range(n_p), r - 3):
                par_e = c.XNOR(sig[E], q1_par) if flip1 else c.XOR(sig[E], q1_par)
                s1[E] = c.AND(vm1, c.XOR(c.AND(pi[E], c.gate(0b1011, alpha, par_e)), psi[E]))
            for E in combinations(range(n_p), r - 2):
                s1[E] = c.AND(vm1, c.XOR(c.AND(pi[E], c.gate(0b0111, alpha, sig[E])), psi[E]))

        srv_outs = []
        for s in range(r + 1):
            for E in combinations(range(n_p), s):
                srv_outs.append(s0[E])
        for s in range(r - 1):
            for E in combinations(range(n_p), s):
                srv_outs.append(s1[E])
        outs_per_server.append(srv_outs)
    return c, v, q1, q2, outs_per_server


# ----------------------------------------------------------------------------- small-case test (rules §8.5)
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


SMALL_CASES = [(14, 7), (15, 7), (16, 7), (19, 7)]


def _single_gate_odc_scan(c, cols, outputs, count, out_masks=None, exempt=()):
    """Exact single-gate output-level replacement scan over {0, 1, a, ~a, b, ~b} (and NOT absorption)."""
    mask = (1 << count) - 1 if count else 0
    val0 = {ZERO: 0, ONE: mask}
    for wire, col in zip(c.inputs, cols):
        val0[wire] = col & mask
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val0[i] = _slice(node[1], val0[node[2]], val0[node[3]], mask)
        elif node[0] == "not":
            val0[i] = (~val0[node[1]]) & mask

    seen_live = set()
    st_live = [w for w in outputs if w >= 0]
    while st_live:
        u = st_live.pop()
        if u in seen_live:
            continue
        seen_live.add(u)
        nd = c.nodes[u]
        if nd[0] == "g":
            st_live += [w for w in nd[2:] if w >= 0]
        elif nd[0] == "not" and nd[1] >= 0:
            st_live.append(nd[1])

    children = [[] for _ in range(len(c.nodes))]
    for i in seen_live:
        node = c.nodes[i]
        if node[0] == "g":
            children[node[2]].append(i)
            children[node[3]].append(i)
        elif node[0] == "not":
            children[node[1]].append(i)

    out_idx_map = {}
    for idx, w in enumerate(outputs):
        out_idx_map.setdefault(w, []).append(idx)
    base_sig = [val0[w] & (out_masks[idx] if out_masks is not None else mask) for idx, w in enumerate(outputs)]

    exempt_set = set(exempt)
    removable = []
    for g in sorted(seen_live):
        node = c.nodes[g]
        if node[0] == "in" or g in exempt_set:
            continue
        if node[0] == "not":
            a = node[1]
            cands = [0, mask, val0[a]]
        else:
            a, b = node[2], node[3]
            cands = [0, mask, val0[a], (~val0[a]) & mask, val0[b], (~val0[b]) & mask]
        aff = {g}
        stack = [g]
        while stack:
            u = stack.pop()
            for ch in children[u]:
                if ch not in aff:
                    aff.add(ch)
                    stack.append(ch)
        aff_sorted = sorted(aff)
        aff_outs = [idx for u in aff_sorted for idx in out_idx_map.get(u, ())]
        for cv in cands:
            if cv == val0[g]:
                removable.append(g)
                break
            cur = {g: cv}
            for u in aff_sorted[1:]:
                nd = c.nodes[u]
                if nd[0] == "g":
                    cur[u] = _slice(nd[1], cur.get(nd[2], val0[nd[2]]), cur.get(nd[3], val0[nd[3]]), mask)
                elif nd[0] == "not":
                    cur[u] = (~cur.get(nd[1], val0[nd[1]])) & mask
            ok = True
            for idx in aff_outs:
                w = outputs[idx]
                om = out_masks[idx] if out_masks is not None else mask
                if (cur[w] & om) != base_sig[idx]:
                    ok = False
                    break
            if ok:
                removable.append(g)
                break
    return removable




SMALL_CASES_PLAIN = [(15, 7), (16, 7), (18, 7)]
PARAMS_PLAIN = [(30, 9)]
SMALL_CASES_WT = [(14, 7), (15, 7), (16, 7)]
PARAMS_WT = [(30, 9)]


def branch_coverage_report():
    rows = []
    for prefix, fn, cases, target in [
        ("plain:", build_unrank_plain, SMALL_CASES_PLAIN, PARAMS_PLAIN),
        ("wt:", build_unrank_weighted, SMALL_CASES_WT, PARAMS_WT),
    ]:
        per_exh, per_cases, per_par = {}, {}, {}
        for m, D in cases:
            bc = {}
            fn(m, D, _bc=bc)
            for name, cnt in bc.items():
                per_exh[name] = per_exh.get(name, 0) + cnt
                per_cases.setdefault(name, []).append(((m, D), cnt))
        for m, D in target:
            bc = {}
            fn(m, D, _bc=bc)
            for name, cnt in bc.items():
                per_par[name] = per_par.get(name, 0) + cnt
        missing = sorted(set(per_par) - set(per_exh))
        assert not missing, ("uncovered_branches", prefix, missing)
        for name in sorted(set(per_exh) | set(per_par)):
            rows.append({
                "branch": prefix + name,
                "exhaustive_firings": per_exh.get(name, 0),
                "params_firings": per_par.get(name, 0),
                "exhaustive_cases": per_cases.get(name, []),
            })
    return rows


def _direct_colex_plain(m, D, rank):
    rem, t, exp = rank, D, [0] * m
    for p in range(m - 1, -1, -1):
        if t > 0 and rem >= C(p, t):
            exp[p] = 1
            rem -= C(p, t)
            t -= 1
    assert t == 0 and rem == 0
    return exp


def _direct_colex_wt(m1, D, rank):
    rem, exp = rank, [0] * (m1 + 1)
    if rem >= C(m1, D):
        exp[m1] = 1
        rem -= C(m1, D)
        t = D - 2
    else:
        t = D
    for p in range(m1 - 1, -1, -1):
        if t > 0 and rem >= C(p, t):
            exp[p] = 1
            rem -= C(p, t)
            t -= 1
    assert t == 0 and rem == 0
    return exp


def _verify_e2e_plain(m, D):
    r = (D - 1) // 2
    M = C(m, D)
    cp, ds_outs = build_preprocess_plain(m, D)
    assert cp.size(ds_outs) == Z(m, D)
    ca, _, addrs = build_answer_plain(m, D)
    flat_a = [w for a in addrs for w in a]
    assert ca.size(flat_a) == sum(1 for n in ca.nodes if n[0] != "in") == 4 * m - 3 * r - 6
    cr, _, _, _, co = build_reconstruct_coeff_plain(m, D)
    flat_c = co[0] + co[1]
    assert cr.size(flat_c) == sum(1 for n in cr.nodes if n[0] != "in") == coeff_gates_plain(m, D)
    h = 0x9E3779B97F4A7C15 ^ (m << 8) ^ D
    db = []
    for _ in range(M):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        db.append(h)
    ds_vals, _ = evaluate_sliced(cp, db, ds_outs, 64)
    mon_idx = {S: idx for idx, S in enumerate(combinations(range(m), D))}
    cq, s_in, v_out = build_unrank_plain(m, D)
    p_stop = m - r - 1
    test_ranks = [0, 1, C(m - 1, D) - 1, C(m - 1, D), M - 1]
    for _ in range(15):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        test_ranks.append(h % M)
    checked = 0
    for rk in test_ranks:
        v_exp = _direct_colex_plain(m, D, rk)
        S_tup = tuple(p for p in range(m) if v_exp[p] == 1)
        target_db = db[mon_idx[S_tup]]
        v_bits, _ = evaluate_sliced(cq, [((rk >> j) & 1) for j in range(len(s_in))], v_out, 1)
        assert v_bits == v_exp
        z_cases = [0, (1 << m) - 1, sum(1 << p for p in range(p_stop, m)), sum(1 << p for p in range(p_stop - 1, m))]
        for _ in range(4):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_cases.append((h >> 20) & ((1 << m) - 1))
        for zv in z_cases:
            q1 = [(zv >> p) & 1 for p in range(m)]
            q2 = [q1[p] ^ v_bits[p] for p in range(m)]
            a1, _ = evaluate_sliced(ca, q1, flat_a, 1)
            a2, _ = evaluate_sliced(ca, q2, flat_a, 1)
            c_all, _ = evaluate_sliced(cr, v_bits + q1 + q2, flat_c, 1)
            R = len(addrs)
            acc = 0
            for j, ao in enumerate((a1, a2)):
                for i in range(R):
                    if c_all[j * R + i]:
                        addr = sum(ao[i * m + p] << p for p in range(m))
                        acc ^= ds_vals[addr]
            assert acc == target_db
            checked += 1
    return checked


def _verify_e2e_wt(m1, D):
    r = (D - 1) // 2
    M = C(m1, D) + C(m1, D - 2)
    cp, ds_outs = build_preprocess_weighted(m1, D)
    assert cp.size(ds_outs) == Z(m1, D) + Z(m1, D - 2) + (1 << m1) - V(m1, D - 1)
    ca, _, addrs = build_answer_weighted(m1, D)
    flat_a = [w for a in addrs for w in a]
    assert ca.size(flat_a) == sum(1 for n in ca.nodes if n[0] != "in") == 4 * m1 - 3 * r + 1
    cr, _, _, _, co = build_reconstruct_coeff_weighted(m1, D)
    flat_c = co[0] + co[1]
    assert cr.size(flat_c) == sum(1 for n in cr.nodes if n[0] != "in") == coeff_gates_weighted(m1, D)
    h = 0x517CC1B727220A95 ^ (m1 << 8) ^ D
    db = []
    for _ in range(M):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        db.append(h)
    ds_vals, _ = evaluate_sliced(cp, db, ds_outs, 64)
    mon_idx, idx_k = {}, 0
    for S in combinations(range(m1), D):
        mon_idx[(S, 0)] = idx_k; idx_k += 1
    for S in combinations(range(m1), D - 2):
        mon_idx[(S, 1)] = idx_k; idx_k += 1
    cq, s_in, v_out = build_unrank_weighted(m1, D)
    p_stop = m1 - r + 1
    test_ranks = [0, 1, C(m1, D) - 1, C(m1, D), M - 1]
    for _ in range(15):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        test_ranks.append(h % M)
    checked = 0
    for rk in test_ranks:
        v_exp = _direct_colex_wt(m1, D, rk)
        S_tup = tuple(p for p in range(m1) if v_exp[p] == 1)
        target_db = db[mon_idx[(S_tup, v_exp[m1])]]
        v_bits, _ = evaluate_sliced(cq, [((rk >> j) & 1) for j in range(len(s_in))], v_out, 1)
        assert v_bits == v_exp
        z_cases = [0, (1 << (m1 + 1)) - 1, sum(1 << p for p in range(p_stop, m1 + 1)), sum(1 << p for p in range(p_stop - 1, m1 + 1))]
        for _ in range(4):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_cases.append((h >> 20) & ((1 << (m1 + 1)) - 1))
        for zv in z_cases:
            q1 = [(zv >> p) & 1 for p in range(m1 + 1)]
            q2 = [q1[p] ^ v_bits[p] for p in range(m1 + 1)]
            a1, _ = evaluate_sliced(ca, q1, flat_a, 1)
            a2, _ = evaluate_sliced(ca, q2, flat_a, 1)
            c_all, _ = evaluate_sliced(cr, v_bits + q1[:m1] + q2[:m1], flat_c, 1)
            R = len(addrs)
            acc = 0
            for j, ao in enumerate((a1, a2)):
                for i in range(R):
                    if c_all[j * R + i]:
                        addr = sum(ao[i * (m1 + 1) + p] << p for p in range(m1 + 1))
                        acc ^= ds_vals[addr]
            assert acc == target_db
            checked += 1
    return checked


def _odc_audit():
    global add_constant, build_mux_tree
    orig_E, orig_M = add_constant, build_mux_tree

    def _colex_rk(S_list):
        return sum(C(u, idx + 1) for idx, u in enumerate(sorted(S_list)))

    def _scan_unrank(fn, m_val, D_val, is_wt, exhaustive=False):
        ex = set()
        def _wE(c, x, const, width, _bc=None):
            b0 = len(c.nodes); r = orig_E(c, x, const, width, _bc); ex.update(range(b0, len(c.nodes))); return r
        def _wM(c, strings, t, _bc=None):
            b0 = len(c.nodes); r = orig_M(c, strings, t, _bc); ex.update(range(b0, len(c.nodes))); return r
        globals()["add_constant"], globals()["build_mux_tree"] = _wE, _wM
        try:
            cq, sq, vq = fn(m_val, D_val)
        finally:
            globals()["add_constant"], globals()["build_mux_tree"] = orig_E, orig_M
        M_tot = C(m_val, D_val) + (C(m_val, D_val - 2) if is_wt else 0)
        if exhaustive:
            rks = list(range(M_tot))
        else:
            rks_set = set()
            slices = ((D_val, 0), (D_val - 2, C(m_val, D_val))) if is_wt else ((D_val, 0),)
            for d_sz, base_off in slices:
                for p in range(m_val):
                    for t in range(1, min(d_sz, p + 1) + 1):
                        hi_need = d_sz - t
                        if hi_need > m_val - 1 - p:
                            continue
                        hi_pool, lo_pool = list(range(p + 1, m_val)), list(range(p))
                        for hi in (hi_pool[:hi_need], hi_pool[-hi_need:] if hi_need else []):
                            if t - 1 <= p:
                                rks_set.add(base_off + _colex_rk(hi + [p] + lo_pool[:t - 1]))
                                rks_set.add(base_off + _colex_rk(hi + [p] + (lo_pool[-(t - 1):] if t > 1 else [])))
                            if t <= p:
                                rks_set.add(base_off + _colex_rk(hi + lo_pool[:t]))
                                rks_set.add(base_off + _colex_rk(hi + lo_pool[-t:]))
            hh = 0xCAFEBABE12345678 ^ (m_val * 1009 + D_val)
            while len(rks_set) < 2048:
                hh = (hh * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                rks_set.add(hh % M_tot)
            rks = sorted(rks_set)
        cols = [int("".join("1" if ((rk >> j) & 1) else "0" for rk in reversed(rks)), 2) for j in range(len(sq))]
        rem = _single_gate_odc_scan(cq, cols, vq, len(rks), exempt=ex)
        assert not rem, ("unrank_odc_removable", m_val, D_val, is_wt, rem)
        return len(rks), len(rem)

    n_p15, r_p15 = _scan_unrank(build_unrank_plain, 15, 7, False, exhaustive=True)
    n_w14, r_w14 = _scan_unrank(build_unrank_weighted, 14, 7, True, exhaustive=True)
    n_p30, r_p30 = _scan_unrank(build_unrank_plain, 30, 9, False, exhaustive=False)
    n_w30, r_w30 = _scan_unrank(build_unrank_weighted, 30, 9, True, exhaustive=False)

    # Exhaustive DS-aware Answer ODC scans on plain (15, 7) and weighted (14, 7)
    def _scan_answer(fn, m_bits, D_val, is_wt):
        ca, _, addrs = fn(m_bits - (1 if is_wt else 0), D_val)
        flat_a = [w for a in addrs for w in a]
        N_q = 1 << m_bits
        q_cols = []
        for bit in range(m_bits):
            blk = 1 << bit
            v = ((1 << blk) - 1) << blk
            step = 2 * blk
            while step < N_q:
                v |= v << step
                step <<= 1
            q_cols.append(v)
        a_out, mk = evaluate_sliced(ca, q_cols, flat_a, N_q)
        out_masks = []
        for i in range(len(addrs)):
            bits = a_out[i * m_bits : (i + 1) * m_bits]
            if is_wt:
                m1 = m_bits - 1
                dp = [mk] + [0] * D_val
                for p in range(m1):
                    bp = bits[p]
                    for t in range(min(D_val, p + 1), 0, -1):
                        dp[t] |= dp[t - 1] & bp
                nz = dp[D_val] | (bits[m1] & dp[D_val - 2])
            else:
                dp = [mk] + [0] * D_val
                for p in range(m_bits):
                    bp = bits[p]
                    for t in range(min(D_val, p + 1), 0, -1):
                        dp[t] |= dp[t - 1] & bp
                nz = dp[D_val]
            out_masks.extend([nz] * m_bits)
        rem = _single_gate_odc_scan(ca, q_cols, flat_a, N_q, out_masks=out_masks)
        assert not rem, ("answer_odc_removable", m_bits, D_val, is_wt, rem)
        return N_q, len(rem)

    nq_p, ra_p = _scan_answer(build_answer_plain, 15, 7, False)
    nq_w, ra_w = _scan_answer(build_answer_weighted, 15, 7, True)

    return {
        "unrank_plain_15_7_exhaustive_ranks": n_p15,
        "unrank_plain_15_7_non_exempt_removable": r_p15,
        "unrank_wt_14_7_exhaustive_ranks": n_w14,
        "unrank_wt_14_7_non_exempt_removable": r_w14,
        "unrank_plain_30_9_stratified_ranks": n_p30,
        "unrank_plain_30_9_non_exempt_removable": r_p30,
        "unrank_wt_30_9_stratified_ranks": n_w30,
        "unrank_wt_30_9_non_exempt_removable": r_w30,
        "answer_plain_15_7_exhaustive_queries": nq_p,
        "answer_plain_15_7_ds_aware_removable": ra_p,
        "answer_wt_14_7_exhaustive_queries": nq_w,
        "answer_wt_14_7_ds_aware_removable": ra_w,
    }


def small_case_test():
    branch_coverage_report()
    checked = 0
    for m, D in SMALL_CASES_PLAIN:
        M = C(m, D)
        cq, s_in, v_out = build_unrank_plain(m, D)
        assert cq.size(v_out) == Q_unrank_plain(m, D)
        for off in range(0, M, 4096):
            end = min(M, off + 4096)
            cnt = end - off
            s_cols = [int("".join("1" if ((rk >> j) & 1) else "0" for rk in range(end - 1, off - 1, -1)), 2) for j in range(len(s_in))]
            exp_v = [0] * m
            for rk in range(end - 1, off - 1, -1):
                ve = _direct_colex_plain(m, D, rk)
                for p in range(m):
                    exp_v[p] = (exp_v[p] << 1) | ve[p]
            outs, _ = evaluate_sliced(cq, s_cols, v_out, cnt)
            for p in range(m):
                assert outs[p] == exp_v[p]
            checked += cnt

    for m1, D in SMALL_CASES_WT:
        M = C(m1, D) + C(m1, D - 2)
        cq, s_in, v_out = build_unrank_weighted(m1, D)
        assert cq.size(v_out) == Q_unrank_weighted(m1, D)
        for off in range(0, M, 4096):
            end = min(M, off + 4096)
            cnt = end - off
            s_cols = [int("".join("1" if ((rk >> j) & 1) else "0" for rk in range(end - 1, off - 1, -1)), 2) for j in range(len(s_in))]
            exp_v = [0] * (m1 + 1)
            for rk in range(end - 1, off - 1, -1):
                ve = _direct_colex_wt(m1, D, rk)
                for p in range(m1 + 1):
                    exp_v[p] = (exp_v[p] << 1) | ve[p]
            outs, _ = evaluate_sliced(cq, s_cols, v_out, cnt)
            for p in range(m1 + 1):
                assert outs[p] == exp_v[p]
            checked += cnt

    checked += _verify_e2e_plain(15, 7)
    checked += _verify_e2e_wt(14, 7)

    # Exact live == alloc == closed checks at r = 4 for both plain (19, 9) and weighted (18, 9)
    for fn_a, fn_r, fn_c, ga_exp, m_val, D_val in [
        (build_answer_plain, build_reconstruct_coeff_plain, coeff_gates_plain, 4 * 19 - 3 * 4 - 6, 19, 9),
        (build_answer_weighted, build_reconstruct_coeff_weighted, coeff_gates_weighted, 4 * 18 - 3 * 4 + 1, 18, 9),
    ]:
        ca, _, addrs = fn_a(m_val, D_val)
        flat_a = [w for a in addrs for w in a]
        assert ca.size(flat_a) == sum(1 for n in ca.nodes if n[0] != "in") == ga_exp
        cr, _, _, _, co = fn_r(m_val, D_val)
        flat_c = co[0] + co[1]
        assert cr.size(flat_c) == sum(1 for n in cr.nodes if n[0] != "in") == fn_c(m_val, D_val)

    # Spot-check both headline unrankers b30D9 and w30D9
    for is_wt, fn, dir_fn, m_val, D_val in [
        (False, build_unrank_plain, _direct_colex_plain, 30, 9),
        (True, build_unrank_weighted, _direct_colex_wt, 30, 9),
    ]:
        M = C(m_val, D_val) + (C(m_val, D_val - 2) if is_wt else 0)
        cq, s_in, v_out = fn(m_val, D_val)
        h = 0x517CC1B727220A95 ^ (m_val << 16) ^ D_val ^ (1 if is_wt else 0)
        ranks = [0, 1, C(m_val - 1, D_val) - 1, C(m_val - 1, D_val), M - 2, M - 1]
        if is_wt:
            ranks += [C(m_val, D_val) - 1, C(m_val, D_val)]
        while len(ranks) < 128:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            ranks.append(h % M)
        ranks = sorted(set(ranks))
        s_cols = [int("".join("1" if ((rk >> j) & 1) else "0" for rk in reversed(ranks)), 2) for j in range(len(s_in))]
        outs, _ = evaluate_sliced(cq, s_cols, v_out, len(ranks))
        for k, rk in enumerate(ranks):
            ve = dir_fn(m_val, D_val, rk)
            for p in range(len(ve)):
                assert ((outs[p] >> k) & 1) == ve[p]
        checked += len(ranks)
    return checked


def point_plain(m, D, w=W):
    r = (D - 1) // 2
    n_p = m - 1
    n0 = w * C(m, D)
    S = w * (1 << m)
    R = V(n_p, r)
    GA = 4 * m - 3 * r - 6
    GP = w * Z(m, D)
    GR = coeff_gates_plain(m, D) + w * (4 * R - 1) + 3 * (w - 1)
    srv = dict(S=S, R=R, B=R, U=w * R, GA=GA, GP=GP, Cq=m, Ca=w * R)
    return dict(id=f"b{m}D{D}", n0=n0, servers=[srv, dict(srv)], GQ=Q_unrank_plain(m, D) + m, GR=GR, kc="perfect", kp="perfect")


def point_weighted(m1, D, w=W):
    r = (D - 1) // 2
    n_p = m1 - 1
    n0 = w * (C(m1, D) + C(m1, D - 2))
    S = w * (1 << (m1 + 1))
    R = V(n_p, r) + V(n_p, r - 2)
    GA = 4 * m1 - 3 * r + 1
    GP = w * (Z(m1, D) + Z(m1, D - 2) + (1 << m1) - V(m1, D - 1))
    GR = coeff_gates_weighted(m1, D) + w * (4 * R - 1) + 3 * (w - 1)
    srv = dict(S=S, R=R, B=R, U=w * R, GA=GA, GP=GP, Cq=m1 + 1, Ca=w * R)
    return dict(id=f"w{m1}D{D}", n0=n0, servers=[srv, dict(srv)], GQ=Q_unrank_weighted(m1, D) + (m1 + 1), GR=GR, kc="perfect", kp="perfect")


def native_points(grid_sizes=None, cap=None, w=W):
    return [point_plain(30, 9, w), point_weighted(30, 9, w)]


def _yukon_entrypoint():
    import json as _json
    import sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        odc = _odc_audit()
        rows = branch_coverage_report()
        print(_json.dumps({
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
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": p["id"],
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p",
                "kp": "p",
            })
        print(_json.dumps({
            "mode": "size",
            "k": k,
            "count": len(out),
            "pts": out,
            "direct_sums": [{"n": str(10 ** k), "X": "b30D9", "a": "1", "Y": "w30D9", "b": "1"}],
        }))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
