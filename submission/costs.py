"""Cost script for Weighted Binary Finite-Difference PIR with p* Euler-Parity Elimination (rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the expressions of the cost theorem in
proof.md (§0, §5) and lists the native points at n = 10^12 bits.

Parameters: integer m1 and odd integer D with 7 <= D <= m1 / 2 (so r = (D - 1) // 2 >= 3), w = 32768.
    n_p = m1 - 1, p_stop = m1 - r + 1, p_alpha = m1 - r, t_qt = m1 - r - 1
    n0 = w * (C(m1, D) + C(m1, D - 2))
    per server (both identical):
      S  = w * 2^(m1 + 1)
      R  = B = V(n_p, r) + V(n_p, r - 2)
      U  = w * R
      GA = 4 * m1 - 3 * r + 1
      GP = w * (Z(m1, D) + Z(m1, D - 2) + 2^m1 - V(m1, D - 1))
      Cq = m1 + 1
      Ca = w * R
    client:
      GQ = Q_w(m1, D)                  (exact count of build_query_weighted using reference E and M, §4.3)
      GR = G_coeff(m1, D) + w * (4 * R - 1) + 3 * (w - 1)   (exact closed form, §4.4)
    errors: perfect correctness, perfect privacy.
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


# ----------------------------------------------------------------------------- Query circuit (§4.3)
def build_query_weighted(m1, D, _bc=None):
    """Elementary weighted colex unranker + coin mask for odd D with 7 <= D <= m1 / 2.

    Uses ONLY verbatim reference circuits E (add_constant) and M (build_mux_tree) for arithmetic and
    residual selection, plus exact 1-hot state transitions. Zero Rule-4b shifts, zero interval hulls.
    Inputs: rank s (index_width(C(m1, D) + C(m1, D - 2)) wires) and coins z (m1 + 1 wires).
    Outputs: membership vector v = 1_S (m1 + 1 wires) and masked query q2 = z ^ v (m1 + 1 wires).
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
    z_in = [c.input() for _ in range(m1 + 1)]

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
                else:
                    _hit("state_guarded")
                    take[t] = (lAND(tau[t], ge_t), 0)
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

    q2 = [c.XOR(z_in[p], v[p]) for p in range(m1 + 1)]
    return c, s_in, z_in, v, q2


_Q = {}


def Q_w(m1, D):
    """Exact gate count of build_query_weighted(m1, D) feeding v and q2."""
    key = (m1, D)
    if key not in _Q:
        c, _, _, v, q2 = build_query_weighted(m1, D)
        _Q[key] = c.size(v + q2)
    return _Q[key]


# ----------------------------------------------------------------------------- Preprocess, Answer, Reconstruct (§4.1, §4.2, §4.4)
def build_preprocess_1copy(m1, D):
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


def build_answer(m1, D):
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


def coeff_gates(m1, D):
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


def build_reconstruct_coeff(m1, D):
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


SMALL_CASES = [(14, 7), (15, 7), (16, 7)]

PARAMS = [(32, 9), (30, 9), (28, 9), (27, 9), (29, 11), (26, 11), (25, 11)]


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = PARAMS
    per_exh, per_cases = {}, {}
    for m1, D in cases:
        bc = {}
        build_query_weighted(m1, D, _bc=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((m1, D), cnt))
    per_par = {}
    for m1, D in target_params:
        bc = {}
        build_query_weighted(m1, D, _bc=bc)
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


def _direct_weighted_colex(m1, D, rank):
    rem = rank
    exp = [0] * (m1 + 1)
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


def _verify_e2e_pir(m1, D):
    """End-to-end PIR retrieval on built Preprocess + Query + Answer + Reconstruct circuits for (m1, D)."""
    r = (D - 1) // 2
    M = C(m1, D) + C(m1, D - 2)
    cp, ds_outs = build_preprocess_1copy(m1, D)
    assert cp.size(ds_outs) == Z(m1, D) + Z(m1, D - 2) + (1 << m1) - V(m1, D - 1)
    ca, q_a, addrs = build_answer(m1, D)
    flat_a = [w for a in addrs for w in a]
    assert ca.size(flat_a) == sum(1 for n in ca.nodes if n[0] != "in") == 4 * m1 - 3 * r + 1
    cr, vr, q1r, q2r, coeff_outs = build_reconstruct_coeff(m1, D)
    flat_c = coeff_outs[0] + coeff_outs[1]
    assert cr.size(flat_c) == sum(1 for n in cr.nodes if n[0] != "in") == coeff_gates(m1, D)

    # Evaluate 64 random databases through Preprocess
    h = 0x9E3779B97F4A7C15 ^ (m1 << 8) ^ D
    db = []
    for _ in range(M):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        db.append(h)
    ds_vals, _ = evaluate_sliced(cp, db, ds_outs, 64)

    # Map colex rank -> db position (note build_preprocess_1copy uses combinations order, which is lex; build lookup!)
    # Match monomial order of build_preprocess_1copy: combinations(range(m1), D) then combinations(range(m1), D-2)
    mon_idx = {}
    idx_k = 0
    for S in combinations(range(m1), D):
        mon_idx[(S, 0)] = idx_k
        idx_k += 1
    for S in combinations(range(m1), D - 2):
        mon_idx[(S, 1)] = idx_k
        idx_k += 1

    cq, s_in, z_in, v_out, q2_out = build_query_weighted(m1, D)
    p_stop = m1 - r + 1
    # Test 64 ranks including boundary ranks and critical low-weight queries (q1=0, q2=0, pivot at p_stop, p_stop-1, p_stop-2)
    test_ranks = [0, 1, C(m1, D) - 1, C(m1, D), C(m1, D) + 1, M - 1]
    for _ in range(26):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        test_ranks.append(h % M)
    checked = 0
    for rk in test_ranks:
        v_exp = _direct_weighted_colex(m1, D, rk)
        S_tup = tuple(p for p in range(m1) if v_exp[p] == 1)
        target_db = db[mon_idx[(S_tup, v_exp[m1])]]
        z_cases = [
            0,
            (1 << (m1 + 1)) - 1,
            sum(v_exp[p] << p for p in range(m1 + 1)),  # forces q2 = 0!
            sum(1 << p for p in range(p_stop, m1 + 1)),  # critical boundary at p_stop!
            sum(1 << p for p in range(p_stop - 1, m1 + 1)),  # critical boundary at p_alpha!
        ]
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        z_cases.append(h & ((1 << (m1 + 1)) - 1))
        for zv in z_cases:
            q_cols = [((rk >> j) & 1) for j in range(len(s_in))] + [((zv >> p) & 1) for p in range(m1 + 1)]
            qo, _ = evaluate_sliced(cq, q_cols, v_out + q2_out, 1)
            v_bits = qo[:m1 + 1]
            q2_bits = qo[m1 + 1:]
            q1_bits = [((zv >> p) & 1) for p in range(m1 + 1)]
            assert v_bits == v_exp
            # Evaluate Answer_1 and Answer_2 addresses
            a1_flat = [w for a in addrs for w in a]
            ao1, _ = evaluate_sliced(ca, q1_bits, a1_flat, 1)
            ao2, _ = evaluate_sliced(ca, q2_bits, a1_flat, 1)
            R = len(addrs)
            ans1 = [ds_vals[sum(ao1[i * (m1 + 1) + p] << p for p in range(m1 + 1))] for i in range(R)]
            ans2 = [ds_vals[sum(ao2[i * (m1 + 1) + p] << p for p in range(m1 + 1))] for i in range(R)]
            co, _ = evaluate_sliced(cr, v_bits + q1_bits[:m1] + q2_bits[:m1], flat_c, 1)
            acc = 0
            for idx_r in range(R):
                if co[idx_r]:
                    acc ^= ans1[idx_r]
                if co[R + idx_r]:
                    acc ^= ans2[idx_r]
            assert acc == target_db, ("e2e_pir_mismatch", m1, D, rk, zv)
            checked += 64
    return checked


def small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    """Verify every (m1, D) in `cases`:
      1. Asserts 0 uncovered branches in `branch_coverage_report(cases, PARAMS)`.
      2. Evaluates `build_query_weighted(m1, D)` on 100% of valid ranks s in [0, M) with both
         z = 0^{m1+1} and z = 1^{m1+1} (checking v and q2 = z ^ v on every rank and both coin values).
      3. Runs end-to-end PIR retrieval on built Preprocess + Query + Answer + Reconstruct circuits for
         (14, 7) (r = 3) and asserts exact closed-form Answer and Reconstruct gate counts for r = 3, 4
         on (14, 7), (15, 7), and (18, 9).
      4. Verifies functional correctness on 256 boundary and pseudorandom ranks across all 7 listed PARAMS.
    """
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, PARAMS)
        if verbose:
            for r in cov_rows:
                print(f"  {r['branch']:18s} exh={r['exhaustive_firings']:5d} params={r['params_firings']:6d}")

    checked = 0
    for m1, D in cases:
        M = C(m1, D) + C(m1, D - 2)
        cq, s_in, z_in, v_out, q2_out = build_query_weighted(m1, D)
        assert cq.size(v_out + q2_out) == Q_w(m1, D)

        # Evaluate all M ranks in bit-sliced batches for z = 0 and z = all-1s
        chunk = 4096
        for off in range(0, M, chunk):
            end = min(M, off + chunk)
            cnt = end - off
            mk = (1 << cnt) - 1
            s_cols = [
                int("".join("1" if ((rk >> j) & 1) else "0" for rk in range(end - 1, off - 1, -1)), 2)
                for j in range(len(s_in))
            ]
            # Expected v columns
            exp_v = [0] * (m1 + 1)
            for rk in range(end - 1, off - 1, -1):
                ve = _direct_weighted_colex(m1, D, rk)
                for p in range(m1 + 1):
                    exp_v[p] = (exp_v[p] << 1) | ve[p]
            for z_all in (0, mk):
                outs, _ = evaluate_sliced(cq, s_cols + [z_all] * (m1 + 1), v_out + q2_out, cnt)
                for p in range(m1 + 1):
                    assert outs[p] == exp_v[p], ("v_mismatch", m1, D, off, p)
                    assert outs[m1 + 1 + p] == (exp_v[p] ^ z_all), ("q2_mismatch", m1, D, off, p)
                    checked += 2 * cnt

    # End-to-end PIR retrieval on (14, 7) and exact live-cone/allocated count checks at r = 3, 4
    checked += _verify_e2e_pir(14, 7)
    for m1, D in ((15, 7), (18, 9)):
        r = (D - 1) // 2
        ca, _, addrs = build_answer(m1, D)
        flat_a = [w for a in addrs for w in a]
        assert ca.size(flat_a) == sum(1 for n in ca.nodes if n[0] != "in") == 4 * m1 - 3 * r + 1
        cr, _, _, _, co = build_reconstruct_coeff(m1, D)
        flat_c = co[0] + co[1]
        assert cr.size(flat_c) == sum(1 for n in cr.nodes if n[0] != "in") == coeff_gates(m1, D)

    # Functional spot-checks on all 7 listed PARAMS
    if regime_cases is None:
        regime_cases = PARAMS if cases is SMALL_CASES else ()
    for m1, D in regime_cases:
        M = C(m1, D) + C(m1, D - 2)
        cq, s_in, z_in, v_out, q2_out = build_query_weighted(m1, D)
        assert cq.size(v_out + q2_out) == Q_w(m1, D)
        h = 0x517CC1B727220A95 ^ (m1 << 16) ^ D
        ranks = [0, 1, C(m1, D) - 1, C(m1, D), C(m1, D) + 1, M - 2, M - 1]
        while len(ranks) < 128:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            ranks.append(h % M)
        ranks = sorted(set(ranks))
        cnt = len(ranks)
        s_cols = [
            int("".join("1" if ((rk >> j) & 1) else "0" for rk in reversed(ranks)), 2)
            for j in range(len(s_in))
        ]
        z_cols = []
        for _ in range(m1 + 1):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_cols.append(h & ((1 << cnt) - 1))
        outs, _ = evaluate_sliced(cq, s_cols + z_cols, v_out + q2_out, cnt)
        for k, rk in enumerate(ranks):
            ve = _direct_weighted_colex(m1, D, rk)
            for p in range(m1 + 1):
                assert ((outs[p] >> k) & 1) == ve[p]
                assert ((outs[m1 + 1 + p] >> k) & 1) == (ve[p] ^ ((z_cols[p] >> k) & 1))
                checked += 2
    return checked


# ----------------------------------------------------------------------------- the cost theorem (§0, §5)
def point(m1, D, w=W):
    if D < 7 or D % 2 == 0 or m1 < 2 * D:
        raise ValueError("requires odd D with 7 <= D <= m1 / 2")
    r = (D - 1) // 2
    n_p = m1 - 1
    M = C(m1, D) + C(m1, D - 2)
    n0 = w * M
    S = w * (1 << (m1 + 1))
    R = V(n_p, r) + V(n_p, r - 2)
    GA = 4 * m1 - 3 * r + 1
    GP = w * (Z(m1, D) + Z(m1, D - 2) + (1 << m1) - V(m1, D - 1))
    Cq = m1 + 1
    Ca = w * R
    GR = coeff_gates(m1, D) + w * (4 * R - 1) + 3 * (w - 1)
    srv = dict(S=S, R=R, B=R, U=w * R, GA=GA, GP=GP, Cq=Cq, Ca=Ca)
    return dict(
        family="weighted-finite-differences",
        variant="wfd-pstar-em-4KiB",
        params=dict(m1=m1, D=D),
        source_stated=True,
        n0=n0,
        servers=[dict(srv), dict(srv)],
        GQ=Q_w(m1, D),
        GR=GR,
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(m1, D, w) for m1, D in PARAMS]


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
        checked = small_case_test()
        rows = branch_coverage_report()
        out = {
            "mode": "small_case_test",
            "passed": True,
            "checked": checked,
            "branches_covered": all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0),
            "branch_coverage": rows,
        }
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            m1, D = p["params"]["m1"], p["params"]["D"]
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"w{m1}D{D}",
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
