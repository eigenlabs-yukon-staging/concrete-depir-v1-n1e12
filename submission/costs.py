"""Cost script for Two-Server Power-of-2 Block 3-Simplex PIR (rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the expressions of the cost theorem in
proof.md (§0, §5) and lists the native point at n = 10^12 bits.

Parameters: integers K >= 4 and b >= 2 (putting a = 2^b >= 4, m = K * a), w = 32768.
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
      GQ = Q_simplex(K, b)          (exact count of build_query_simplex using reference E, M and 1-hot, §4.3)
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


# ----------------------------------------------------------------------------- Query, Answer, Reconstruct (§4)
def build_query_simplex(K, b, _bc=None):
    """Query circuit of proof.md §4.3 for Power-of-2 Block 3-Simplex PIR (integers K >= 4, b >= 2).
    Inputs: i (3*b + index_width(C(K, 3)) wires) and z (K * 2^b coin wires).
    Outputs: v (K * 2^b wires, weight 3, client state) and q2 = z ^ v (K * 2^b wires).
    """
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    if K < 4 or b < 2:
        raise ValueError("requires integers K >= 4 and b >= 2")
    a = 1 << b
    m = K * a
    n_blk = C(K, 3)
    w_blk = index_width(n_blk)
    c = Circuit()
    i_w = [c.input() for _ in range(3 * b + w_blk)]
    z_w = [c.input() for _ in range(m)]

    # Pure wiring decomposition: i = (r_blk << 3b) | (o1 << 2b) | (o2 << b) | o3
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

    # Step 1: Thermometer unranking of w* in {2..K-1} and r2 = r_blk - C(w*, 3) in [0, C(K-1, 2))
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

    # Step 2: Thermometer unranking of v* in {1..K-2} and u* = r2 - C(v*, 2) in [0, K-2)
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

    # Step 3: Balanced 1-hot decode of u* in [0, K-2)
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

    # Part B: Per-block offset selection and gated balanced 1-hot expansion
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

    q2_out = [c.XOR(z_w[p], v_out[p]) for p in range(m)]
    return c, i_w, z_w, v_out, q2_out


_Q = {}


def Q_simplex(K, b):
    """Exact gate count of build_query_simplex(K, b) feeding v and q2."""
    key = (K, b)
    if key not in _Q:
        c, _, _, vo, q2o = build_query_simplex(K, b)
        _Q[key] = c.size(vo + q2o)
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


SMALL_CASES = [(4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (12, 2), (4, 3), (5, 4)]

PARAMS = [(72, 8)]


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = PARAMS
    per_exh, per_cases = {}, {}
    for K, b in cases:
        bc = {}
        build_query_simplex(K, b, _bc=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((K, b), cnt))
    per_par = {}
    for K, b in target_params:
        bc = {}
        build_query_simplex(K, b, _bc=bc)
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
    """Full end-to-end PIR retrieval on built Query + Answer_1 + Answer_2 + Reconstruct circuits."""
    a = 1 << b
    m = K * a
    n0 = C(K, 3) * (a ** 3)
    cq, iw, zw, vo, q2o = build_query_simplex(K, b)
    ca, X_in, q_in, a_outs = build_answer_simplex(K, a)
    assert ca.size(a_outs) == 4 * n0 + 4 * C(K - 1, 2) * (a ** 2) - m
    cr, A1_in, A2_in, v_in, out_r = build_reconstruct_simplex(K, a)
    assert cr.size([out_r]) == 3 * m - 1

    # 64 deterministic databases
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
    # Test every index iv in [0, n0) with z=0, z=all-1s, and a pseudorandom z!
    for iv in range(n0):
        target = db_map[_direct_simplex_triple(K, b, iv)]
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        for zv in (0, (1 << m) - 1, h & ((1 << m) - 1)):
            q_cols = [((iv >> p) & 1) for p in range(len(iw))] + [((zv >> p) & 1) for p in range(m)]
            qo, _ = evaluate_sliced(cq, q_cols, vo + q2o, 1)
            v_bits = qo[:m]
            q2_bits = qo[m:]
            ans1, _ = evaluate_sliced(ca, db_flat + [mk64 if ((zv >> p) & 1) else 0 for p in range(m)], a_outs, 64)
            ans2, _ = evaluate_sliced(ca, db_flat + [mk64 if bit else 0 for bit in q2_bits], a_outs, 64)
            got, _ = evaluate_sliced(cr, ans1 + ans2 + [mk64 if bit else 0 for bit in v_bits], [out_r], 64)
            assert got[0] == target, ("e2e_simplex_mismatch", K, b, iv, zv)
            checked += 64
    return checked


def small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    """Verify every (K, b) in `cases`:
      1. Asserts 0 uncovered branches in `branch_coverage_report(cases, PARAMS)`.
      2. Evaluates `build_query_simplex(K, b)` on 100% of valid indices i in [0, C(K,3)*2^{3b})
         with both z = 0^m and z = 1^m (exhaustively checking v and q2 = z ^ v on every index).
      3. Runs full end-to-end PIR retrieval on built Query + Answer + Reconstruct circuits for
         (4, 2) (all 256 indices over 64 databases each), and verifies closed-form Answer and
         Reconstruct gate counts on (4, 2), (5, 2), and (6, 2).
      4. Runs boundary and pseudorandom functional spot-checks on headline PARAMS = [(72, 8)].
    """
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
        cq, iw, zw, vo, q2o = build_query_simplex(K, b)
        assert cq.size(vo + q2o) == Q_simplex(K, b)

        chunk = 2048
        for off in range(0, n0, chunk):
            end = min(n0, off + chunk)
            cnt = end - off
            mk = (1 << cnt) - 1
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
            for z_all in (0, mk):
                outs, _ = evaluate_sliced(cq, i_cols + [z_all] * m, vo + q2o, cnt)
                for p in range(m):
                    assert outs[p] == exp_v[p], ("v_mismatch", K, b, off, p)
                    assert outs[m + p] == (exp_v[p] ^ z_all), ("q2_mismatch", K, b, off, p)
                    checked += 2 * cnt

    # End-to-end PIR retrieval on (4, 2) + Answer/Reconstruct gate-count checks on (5, 2) and (6, 2)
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
        cq, iw, zw, vo, q2o = build_query_simplex(K, b)
        assert cq.size(vo + q2o) == Q_simplex(K, b)
        h = 0x517CC1B727220A95 ^ (K << 16) ^ b
        idxs = [0, 1, a - 1, a, a ** 3 - 1, a ** 3, n0 - 2, n0 - 1]
        while len(idxs) < 64:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            idxs.append(h % n0)
        idxs = sorted(set(idxs))
        cnt = len(idxs)
        i_cols = [
            int("".join("1" if ((iv >> p) & 1) else "0" for iv in reversed(idxs)), 2)
            for p in range(len(iw))
        ]
        z_cols = []
        for _ in range(m):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_cols.append(h & ((1 << cnt) - 1))
        outs, _ = evaluate_sliced(cq, i_cols + z_cols, vo + q2o, cnt)
        for k, iv in enumerate(idxs):
            u_s, v_s, w_s, o1, o2, o3 = _direct_simplex_triple(K, b, iv)
            pos = {u_s * a + o1, v_s * a + o2, w_s * a + o3}
            for p in range(m):
                bv = 1 if p in pos else 0
                assert ((outs[p] >> k) & 1) == bv
                assert ((outs[m + p] >> k) & 1) == (bv ^ ((z_cols[p] >> k) & 1))
                checked += 2
    return checked


# ----------------------------------------------------------------------------- the cost theorem (§0, §5)
def point(K, b, w=W):
    if K < 4 or b < 2:
        raise ValueError("requires integers K >= 4 and b >= 2")
    a = 1 << b
    m = K * a
    n0 = C(K, 3) * (a ** 3)
    R = ceil_div(n0, w)
    GA = 4 * n0 + 4 * C(K - 1, 2) * (a ** 2) - m
    srv = dict(S=n0, R=R, B=R, U=n0, GA=GA, GP=0, Cq=m, Ca=m)
    return dict(
        family="block-3-simplex",
        variant="simplex-pow2-3d",
        params=dict(K=K, b=b),
        source_stated=True,
        n0=n0,
        servers=[dict(srv), dict(srv)],
        GQ=Q_simplex(K, b),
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
