"""Cost script for Plain Binary Finite-Difference PIR with p* Euler-Parity Elimination (rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the expressions of the cost theorem in
proof.md (§0, §5) and lists the native points at n = 10^12 bits.

Parameters: integer m and odd integer D with 7 <= D <= (m - 1) / 2 (so r = (D - 1) // 2 >= 3, m >= 2D + 1), w = 32768.
    n_p = m - 1, p_stop = m - r - 1, p_alpha = m - r - 2, t_qt = m - r - 3
    n0 = w * C(m, D)
    per server (both identical):
      S  = w * 2^m
      R  = B = V(n_p, r)
      U  = w * R
      GA = 4 * m - 3 * r - 6
      GP = w * Z(m, D)
      Cq = m
      Ca = w * R
    client:
      GQ = Q_unrank(m, D) + m          (exact count of deterministic build_unrank_plain + m coin XORs, §4.3)
      GR = G_coeff(m, D) + w * (4 * R - 1) + 3 * (w - 1)   (exact closed form, §4.4)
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


# ----------------------------------------------------------------------------- Query unranking circuit (§4.3)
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

    def _top_s_range_v1():
        c0, c1 = C(m - 1, D), C(m - 1, D - 1)
        wt = bw(c0)
        rt = min(wt, bw(c1))
        if rt == wt:
            _hit("top_range_eq")
            return 0, c1 - 1
        _hit("top_range_split")
        hi_mask = ((1 << (wt - rt)) - 1) << rt
        lo_min, hi_max = M, -1
        cur = c0
        while cur < M:
            nxt = min(M, ((cur >> rt) + 1) << rt)
            hi_val = cur & hi_mask
            lo_min = min(lo_min, hi_val + (cur - c0))
            hi_max = max(hi_max, hi_val + (nxt - 1 - c0))
            cur = nxt
        return lo_min, hi_max

    lo_v1, hi_v1 = _top_s_range_v1()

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
                if p == m - 2 and t == D and hi_v1 < ct:
                    _hit("top_D_take_unguarded")
                    take[t] = (ge_t, 0)
                else:
                    _hit("state_guarded")
                    take[t] = (lAND(tau[t], ge_t), 0)
                if p > 0:
                    if p == m - 2 and t == D and lo_v1 >= ct:
                        _hit("top_D_stay_unguarded")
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


_Q = {}


def Q_unrank(m, D):
    """Exact gate count of deterministic build_unrank_plain(m, D) feeding v."""
    key = (m, D)
    if key not in _Q:
        c, _, v = build_unrank_plain(m, D)
        _Q[key] = c.size(v)
    return _Q[key]


# ----------------------------------------------------------------------------- Preprocess, Answer, Reconstruct (§4)
def build_preprocess_1copy(m, D):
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


def build_answer(m, D):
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


def coeff_gates(m, D):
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


def build_reconstruct_coeff(m, D):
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


SMALL_CASES = [(15, 7), (16, 7), (18, 7), (19, 7)]

PARAMS = [(23, 9), (25, 11)]


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = PARAMS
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


def _direct_colex(m, D, rank):
    rem = rank
    exp = [0] * m
    t = D
    for p in range(m - 1, -1, -1):
        if t > 0 and rem >= C(p, t):
            exp[p] = 1
            rem -= C(p, t)
            t -= 1
    assert t == 0 and rem == 0
    return exp


def _verify_e2e_pir(m, D):
    """End-to-end PIR retrieval on built Preprocess + Unrank + Coin-Mask + Answer + Reconstruct circuits."""
    r = (D - 1) // 2
    M = C(m, D)
    cp, ds_outs = build_preprocess_1copy(m, D)
    assert cp.size(ds_outs) == sum(1 for n in cp.nodes if n[0] != "in") == Z(m, D)
    ca, q_a, addrs = build_answer(m, D)
    flat_a = [w for a in addrs for w in a]
    assert ca.size(flat_a) == sum(1 for n in ca.nodes if n[0] != "in") == 4 * m - 3 * r - 6
    cr, vr, q1r, q2r, coeff_outs = build_reconstruct_coeff(m, D)
    flat_c = coeff_outs[0] + coeff_outs[1]
    assert cr.size(flat_c) == sum(1 for n in cr.nodes if n[0] != "in") == coeff_gates(m, D)

    h = 0x9E3779B97F4A7C15 ^ (m << 8) ^ D
    db = []
    for _ in range(M):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        db.append(h)
    ds_vals, _ = evaluate_sliced(cp, db, ds_outs, 64)

    mon_idx = {S: idx for idx, S in enumerate(combinations(range(m), D))}
    cq, s_in, v_out = build_unrank_plain(m, D)
    p_stop = m - r - 1
    test_ranks = [0, 1, M // 2, M - 2, M - 1]
    for _ in range(27):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        test_ranks.append(h % M)
    checked = 0
    for rk in test_ranks:
        v_exp = _direct_colex(m, D, rk)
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
            (1 << (p_stop - 1)) | sum(1 << p for p in range(p_stop + 1, m)),
        ]
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        z_cases.append(h & ((1 << m) - 1))
        for zv in z_cases:
            q1_bits = [((zv >> p) & 1) for p in range(m)]
            q2_bits = [q1_bits[p] ^ v_bits[p] for p in range(m)]
            ao1, _ = evaluate_sliced(ca, q1_bits, flat_a, 1)
            ao2, _ = evaluate_sliced(ca, q2_bits, flat_a, 1)
            R = len(addrs)
            ans1 = [ds_vals[sum(ao1[i * m + p] << p for p in range(m))] for i in range(R)]
            ans2 = [ds_vals[sum(ao2[i * m + p] << p for p in range(m))] for i in range(R)]
            co, _ = evaluate_sliced(cr, v_bits + q1_bits + q2_bits, flat_c, 1)
            acc = 0
            for idx_r in range(R):
                if co[idx_r]:
                    acc ^= ans1[idx_r]
                if co[R + idx_r]:
                    acc ^= ans2[idx_r]
            assert acc == target_db, ("e2e_pir_mismatch", m, D, rk, zv)
            checked += 64
    return checked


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


def _odc_audit():
    """Run in-sandbox single-gate non-removability audits on (15, 7) and both headline unrankers (23, 9), (25, 11)."""
    global add_constant, build_mux_tree
    orig_E, orig_M = add_constant, build_mux_tree

    def _colex_rank(S_list):
        return sum(C(u, idx + 1) for idx, u in enumerate(sorted(S_list)))

    def _stratified_ranks(m_u, D_u):
        ranks_s = set()
        for p in range(m_u):
            for t in range(1, min(D_u, p + 1) + 1):
                hi_need = D_u - t
                if hi_need > m_u - 1 - p:
                    continue
                hi_pool = list(range(p + 1, m_u))
                hi_choices = [hi_pool[:hi_need], hi_pool[-hi_need:] if hi_need else []]
                lo_pool = list(range(p))
                for hi in hi_choices:
                    if t - 1 <= p:
                        ranks_s.add(_colex_rank(hi + [p] + lo_pool[: t - 1]))
                        ranks_s.add(_colex_rank(hi + [p] + (lo_pool[-(t - 1) :] if t > 1 else [])))
                    if t <= p:
                        ranks_s.add(_colex_rank(hi + lo_pool[:t]))
                        ranks_s.add(_colex_rank(hi + lo_pool[-t:]))
        M_u = C(m_u, D_u)
        hv = 0xCAFEBABE12345678 ^ (m_u << 8) ^ D_u
        while len(ranks_s) < 2048:
            hv = (hv * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            ranks_s.add(hv % M_u)
        return sorted(ranks_s)

    def _scan_unrank(m, D, exhaustive=False):
        global add_constant, build_mux_tree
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
            cq, s_in, v_out = build_unrank_plain(m, D)
        finally:
            add_constant, build_mux_tree = orig_E, orig_M
        M = C(m, D)
        ranks = list(range(M)) if exhaustive else _stratified_ranks(m, D)
        s_cols = [
            int("".join("1" if ((rk >> j) & 1) else "0" for rk in reversed(ranks)), 2)
            for j in range(len(s_in))
        ]
        rem = _single_gate_odc_scan(cq, s_cols, v_out, len(ranks), exempt=exempt_q)
        assert not rem, ("unrank_odc_removable", m, D, rem)
        return len(ranks), len(rem)

    n15, rem15 = _scan_unrank(15, 7, exhaustive=True)
    n23, rem23 = _scan_unrank(23, 9, exhaustive=False)
    n25, rem25 = _scan_unrank(25, 11, exhaustive=False)

    # Exhaustive DS-aware ODC scan of build_answer(15, 7) over all 2^15 = 32,768 queries
    m, D = 15, 7
    ca, _, addrs = build_answer(m, D)
    N_q = 1 << m
    q_cols = [
        int("".join("1" if ((qv >> p) & 1) else "0" for qv in range(N_q - 1, -1, -1)), 2)
        for p in range(m)
    ]
    flat_a = [w for a in addrs for w in a]
    ao_base, mk_q = evaluate_sliced(ca, q_cols, flat_a, N_q)
    addr_masks = []
    for i in range(len(addrs)):
        bits = ao_base[i * m : (i + 1) * m]
        dp = [mk_q] + [0] * D
        for b in bits:
            for k in range(D, 0, -1):
                dp[k] |= dp[k - 1] & b
        addr_masks.extend([dp[D]] * m)
    rem_a = _single_gate_odc_scan(ca, q_cols, flat_a, N_q, out_masks=addr_masks)
    assert not rem_a, ("answer_odc_removable", rem_a)

    # Strict final-protocol-output ODC scan of build_reconstruct_coeff(15, 7) over 64 real preprocessed databases
    cp, ds_outs = build_preprocess_1copy(m, D)
    M15 = C(m, D)
    h = 0x9E3779B97F4A7C15
    db = []
    for _ in range(M15):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        db.append(h)
    ds_vals, _ = evaluate_sliced(cp, db, ds_outs, 64)

    cr, _, _, _, co = build_reconstruct_coeff(m, D)
    flat_c = co[0] + co[1]
    R = len(addrs)
    all_v = [sum(1 << p for p in S) for S in combinations(range(m), D)]
    samples = []
    for p_piv in range(m):
        q_tail = sum(1 << u for u in range(p_piv, m))
        q_gap = (1 << p_piv) | sum(1 << u for u in range(p_piv + 2, m))
        for _ in range(15):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            vv = all_v[h % len(all_v)]
            for qb in (q_tail, q_gap):
                samples.append((vv, qb, qb ^ vv))
                samples.append((vv, qb ^ vv, qb))
    for _ in range(2400):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        vv = all_v[h % len(all_v)]
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        q1v = h & ((1 << m) - 1)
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

    ao1, _ = evaluate_sliced(ca, q1_cols, flat_a, cnt)
    ao2, _ = evaluate_sliced(ca, q2_cols, flat_a, cnt)
    ans_64 = []
    for ao in (ao1, ao2):
        for i in range(R):
            bits = ao[i * m : (i + 1) * m]
            row = [0] * cnt
            for p in range(m):
                bp = bits[p]
                while bp:
                    lsb = bp & -bp
                    row[lsb.bit_length() - 1] |= 1 << p
                    bp ^= lsb
            ans_64.append([ds_vals[a] for a in row])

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
    assert not rem_r, ("reconstruct_proto_odc_removable", rem_r)
    return {
        "unrank_15_7_exhaustive_ranks": n15,
        "unrank_15_7_non_exempt_removable": rem15,
        "unrank_23_9_stratified_ranks": n23,
        "unrank_23_9_non_exempt_removable": rem23,
        "unrank_25_11_stratified_ranks": n25,
        "unrank_25_11_non_exempt_removable": rem25,
        "answer_15_7_exhaustive_queries": N_q,
        "answer_15_7_ds_aware_removable": len(rem_a),
        "reconstruct_15_7_protocol_samples_x_64db": cnt,
        "reconstruct_15_7_protocol_output_removable": len(rem_r),
    }


def small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, PARAMS)
        if verbose:
            for r in cov_rows:
                print(f"  {r['branch']:18s} exh={r['exhaustive_firings']:5d} params={r['params_firings']:6d}")

    checked = 0
    for m, D in cases:
        M = C(m, D)
        cq, s_in, v_out = build_unrank_plain(m, D)
        assert cq.size(v_out) == Q_unrank(m, D)

        chunk = 4096
        for off in range(0, M, chunk):
            end = min(M, off + chunk)
            cnt = end - off
            s_cols = [
                int("".join("1" if ((rk >> j) & 1) else "0" for rk in range(end - 1, off - 1, -1)), 2)
                for j in range(len(s_in))
            ]
            exp_v = [0] * m
            for rk in range(end - 1, off - 1, -1):
                ve = _direct_colex(m, D, rk)
                for p in range(m):
                    exp_v[p] = (exp_v[p] << 1) | ve[p]
            outs, _ = evaluate_sliced(cq, s_cols, v_out, cnt)
            for p in range(m):
                assert outs[p] == exp_v[p], ("v_mismatch", m, D, off, p)
            checked += cnt

    checked += _verify_e2e_pir(15, 7)
    for m, D in ((16, 7), (19, 9)):
        r = (D - 1) // 2
        ca, _, addrs = build_answer(m, D)
        flat_a = [w for a in addrs for w in a]
        assert ca.size(flat_a) == sum(1 for n in ca.nodes if n[0] != "in") == 4 * m - 3 * r - 6
        cr, _, _, _, co = build_reconstruct_coeff(m, D)
        flat_c = co[0] + co[1]
        assert cr.size(flat_c) == sum(1 for n in cr.nodes if n[0] != "in") == coeff_gates(m, D)

    if regime_cases is None:
        regime_cases = PARAMS if cases is SMALL_CASES else ()
    for m, D in regime_cases:
        M = C(m, D)
        cq, s_in, v_out = build_unrank_plain(m, D)
        assert cq.size(v_out) == Q_unrank(m, D)
        h = 0x517CC1B727220A95 ^ (m << 16) ^ D
        ranks = [0, 1, M // 2, M - 2, M - 1]
        while len(ranks) < 128:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            ranks.append(h % M)
        ranks = sorted(set(ranks))
        cnt = len(ranks)
        s_cols = [
            int("".join("1" if ((rk >> j) & 1) else "0" for rk in reversed(ranks)), 2)
            for j in range(len(s_in))
        ]
        outs, _ = evaluate_sliced(cq, s_cols, v_out, cnt)
        for k, rk in enumerate(ranks):
            ve = _direct_colex(m, D, rk)
            for p in range(m):
                assert ((outs[p] >> k) & 1) == ve[p]
        checked += cnt
    return checked


# ----------------------------------------------------------------------------- the cost theorem (§0, §5)
def point(m, D, w=W):
    if D < 7 or D % 2 == 0 or m < 2 * D + 1:
        raise ValueError("requires odd D with 7 <= D <= (m - 1) / 2")
    r = (D - 1) // 2
    n_p = m - 1
    M = C(m, D)
    n0 = w * M
    S = w * (1 << m)
    R = V(n_p, r)
    GA = 4 * m - 3 * r - 6
    GP = w * Z(m, D)
    Cq = m
    Ca = w * R
    GR = coeff_gates(m, D) + w * (4 * R - 1) + 3 * (w - 1)
    srv = dict(S=S, R=R, B=R, U=w * R, GA=GA, GP=GP, Cq=Cq, Ca=Ca)
    return dict(
        family="binary-finite-differences",
        variant="bfd-pstar-em-4KiB",
        params=dict(m=m, D=D),
        source_stated=True,
        n0=n0,
        servers=[dict(srv), dict(srv)],
        GQ=Q_unrank(m, D) + m,
        GR=GR,
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(m, D, w) for m, D in PARAMS]


def direct_sums(grid_sizes=(10 ** 12,)):
    """Nominated automatic direct sum at n = 10^12 (rules.md §5.3, §8.5)."""
    out = []
    for n in grid_sizes:
        if n == 10 ** 12:
            out.append(dict(n=n, X="b23D9", a=5, Y="b25D11", b=6))
    return out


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
        odc = _odc_audit()
        rows = branch_coverage_report()
        out = {
            "mode": "small_case_test",
            "passed": True,
            "checked": checked,
            "odc_audit": odc,
            "branches_covered": all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0),
            "branch_coverage": rows,
        }
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            m, D = p["params"]["m"], p["params"]["D"]
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"b{m}D{D}",
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]),
                "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        ds_list = [
            {"n": str(d["n"]), "X": d["X"], "a": str(d["a"]), "Y": d["Y"], "b": str(d["b"])}
            for d in direct_sums((10 ** k,))
        ]
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "direct_sums": ds_list}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
