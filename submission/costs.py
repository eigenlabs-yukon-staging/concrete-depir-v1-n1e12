"""Cost script for Two-Server 3D Cube PIR (CGKS) with Exact Range-Aware 1-Hot Decoding (rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the expressions of the cost theorem in
proof.md (§0, §5) and lists the native points at n = 10^12 bits.

Parameters: integers a1, a2, a3 >= 2, w = 32768.
    n0 = a1 * a2 * a3
    per server (both identical):
      S  = n0
      R  = B = ceil(n0 / w)
      U  = n0
      GA = 4 * a1 * a2 * a3 + 4 * a1 * a2 - a1 - a2 - a3
      GP = 0
      Cq = a1 + a2 + a3
      Ca = a1 + a2 + a3
    client:
      GQ = D(a1*a2*a3, a3) + D(a1*a2, a2) + G_oh(a1) + G_oh(a2) + G_oh(a3) + a1 + a2 + a3
                                       (exact closed form matching build_query_cube, §4.3)
      GR = 3 * (a1 + a2 + a3) - 1      (exact closed form via 1-hot selection, §4.4)
    errors: perfect correctness, perfect privacy.
"""

W = 32768
ZERO, ONE = -1, -2


def ceil_div(a, b):
    return (a + b - 1) // b


def index_width(n):
    return max(1, (n - 1).bit_length())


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


def divmod_constant(c, x, m, _bc=None):
    """Exact copy of checkers/reference_circuits.py divmod_constant (rules.md §5 reference circuit D)."""
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    l = len(x)
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    if m_odd == 1:
        _hit("divmod_pow2")
        return x[k:] + [ZERO] * k, x[:k]
    if l <= k:
        _hit("divmod_short")
        return [ZERO] * l, x + [ZERO] * (k - l)
    x_hi = x[k:]
    lh = len(x_hi)
    d = (m_odd - 1).bit_length()
    small_m = 3 * m_odd <= (1 << (d + 1))
    _hit("divmod_small_m" if small_m else "divmod_large_m")
    r, rmax = [], 0
    q_hi = [ZERO] * lh
    for j in range(lh - 1, -1, -1):
        xv = [x_hi[j]] + r
        xmax = 2 * rmax + 1
        if xmax < m_odd:
            _hit("divmod_warmup")
            r, rmax = xv, xmax
            continue
        w_diff = (xmax - m_odd).bit_length()
        w_xv = len(xv)
        neg_w = (1 << w_xv) - m_odd
        carry = ZERO
        carries = [ZERO] * w_xv
        for p in range(w_xv):
            carries[p] = carry
            kb = (neg_w >> p) & 1
            xp = xv[p]
            carry = c.AND(xp, carry) if kb == 0 else c.OR(xp, carry)
        ge = carry
        q_hi[j] = ge
        new_r = []
        for p in range(d):
            if p == 0 or p >= w_diff or (j > 0 and p == d - 1 and small_m):
                _hit("divmod_rem_xor")
                new_r.append(c.XOR(xv[p], ge))
            else:
                kb = (neg_w >> p) & 1
                cp = carries[p]
                _hit("divmod_rem_kb1" if kb else "divmod_rem_kb0")
                delta = c.gate(0b0100 if kb else 0b1000, ge, cp)
                new_r.append(c.XOR(xv[p], delta))
        r = new_r
        rmax = m_odd - 1
    r = r + [ZERO] * (d - len(r))
    return q_hi + [ZERO] * k, x[:k] + r[:d]


def D_closed(n, m):
    """Exact closed-form gate count of divmod_constant(x, m) for ell = index_width(n) (rules.md §5)."""
    ell = index_width(n)
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    ell_p = ell - k
    if m_odd == 1:
        return 0
    d = (m_odd - 1).bit_length()
    if ell_p < d:
        return 0
    s = ell_p - d + 1
    w_diff = ((1 << d) - 1 - m_odd).bit_length()
    sigma = 1 if 3 * m_odd <= (1 << (d + 1)) else 0
    return (2 * d - 1 + max(0, w_diff - 1)) + (s - 1) * (3 * d - 1) - max(0, s - 2) * sigma


def G_oh(a):
    """Exact closed-form gate count of build_onehot(c, x, a) for any integer a >= 2."""
    if a <= 2:
        return 0
    if a == 3:
        return 1
    if a == 4:
        return 4
    b = (a - 1).bit_length()
    b1 = b // 2
    s1 = 1 << b1
    q = (a + s1 - 1) // s1
    r = a - (q - 1) * s1
    return G_oh(s1) + G_oh(q) + a - (1 if r == 1 else 0)


def Q_cube_closed(a1, a2, a3):
    """Exact closed-form gate count of build_query_cube(a1, a2, a3) for all a1, a2, a3 >= 2."""
    return (
        D_closed(a1 * a2 * a3, a3)
        + D_closed(a1 * a2, a2)
        + G_oh(a1)
        + G_oh(a2)
        + G_oh(a3)
        + a1
        + a2
        + a3
    )


def build_onehot(c, x, a, _bc=None):
    """Exact, 0-ODC balanced half-split 1-hot decoder for x in [0, a) (any integer a >= 2).
    Returns a list of `a` signed literals (wire, neg) representing [x == t] for t = 0..a-1.
    For a >= 3 every returned literal has neg == 0; for a == 2 returns [(x[0], 1), (x[0], 0)].
    """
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


def build_query_cube(a1, a2, a3, _bc=None):
    """Query circuit of proof.md §4.3 for CGKS 3D cube (a1, a2, a3 >= 2).
    Inputs: index i (index_width(a1*a2*a3) wires) and coins z = (z1, z2, z3) (a1 + a2 + a3 wires).
    Outputs: q2 = (q2_1, q2_2, q2_3) and client state wires (non-negated wires of e1, e2, e3).
    """
    n0 = a1 * a2 * a3
    c = Circuit()
    l = index_width(n0)
    i_w = [c.input() for _ in range(l)]
    z1 = [c.input() for _ in range(a1)]
    z2 = [c.input() for _ in range(a2)]
    z3 = [c.input() for _ in range(a3)]

    q12, i3_raw = divmod_constant(c, i_w, a3, _bc)
    w12 = index_width(a1 * a2)
    q12_trim = q12[:w12]
    i1_raw, i2_raw = divmod_constant(c, q12_trim, a2, _bc)

    i1 = i1_raw[:index_width(a1)]
    i2 = i2_raw[:index_width(a2)]
    i3 = i3_raw[:index_width(a3)]

    e1 = build_onehot(c, i1, a1, _bc)
    e2 = build_onehot(c, i2, a2, _bc)
    e3 = build_onehot(c, i3, a3, _bc)

    q2_1 = [c.XNOR(zt, w) if neg else c.XOR(zt, w) for zt, (w, neg) in zip(z1, e1)]
    q2_2 = [c.XNOR(zt, w) if neg else c.XOR(zt, w) for zt, (w, neg) in zip(z2, e2)]
    q2_3 = [c.XNOR(zt, w) if neg else c.XOR(zt, w) for zt, (w, neg) in zip(z3, e3)]

    # Client state passes each axis's 1-hot wires (for a_k == 2, just the single bit i_k[0])
    state = []
    for ak, ek in ((a1, e1), (a2, e2), (a3, e3)):
        if ak == 2:
            state.append(ek[1][0])
        else:
            state.extend(w for w, _ in ek)

    return c, i_w, z1 + z2 + z3, q2_1 + q2_2 + q2_3, state, (e1, e2, e3)


_Q = {}


def Q_cube(a1, a2, a3):
    """Exact gate count of build_query_cube(a1, a2, a3) feeding q2 and client state."""
    key = (a1, a2, a3)
    if key not in _Q:
        c, _, _, q2, state, _ = build_query_cube(a1, a2, a3)
        _Q[key] = c.size(q2 + state)
    return _Q[key]


def build_answer_cube(a1, a2, a3):
    """Answer_j circuit of proof.md §4.2 (exact gate count 4*a1*a2*a3 + 4*a1*a2 - a1 - a2 - a3)."""
    c = Circuit()
    x = [[[c.input() for _ in range(a3)] for _ in range(a2)] for _ in range(a1)]
    q1 = [c.input() for _ in range(a1)]
    q2 = [c.input() for _ in range(a2)]
    q3 = [c.input() for _ in range(a3)]

    y = [[None] * a2 for _ in range(a1)]
    for u in range(a1):
        for v in range(a2):
            acc = c.AND(q3[0], x[u][v][0])
            for w in range(1, a3):
                acc = c.XOR(acc, c.AND(q3[w], x[u][v][w]))
            y[u][v] = acc

    A1 = []
    for u in range(a1):
        acc = c.AND(q2[0], y[u][0])
        for v in range(1, a2):
            acc = c.XOR(acc, c.AND(q2[v], y[u][v]))
        A1.append(acc)

    A2 = []
    for v in range(a2):
        acc = c.AND(q1[0], y[0][v])
        for u in range(1, a1):
            acc = c.XOR(acc, c.AND(q1[u], y[u][v]))
        A2.append(acc)

    m = [[c.AND(q1[u], q2[v]) for v in range(a2)] for u in range(a1)]
    A3 = []
    for w in range(a3):
        acc = None
        for u in range(a1):
            for v in range(a2):
                t = c.AND(m[u][v], x[u][v][w])
                acc = t if acc is None else c.XOR(acc, t)
        A3.append(acc)

    return c, x, q1, q2, q3, A1 + A2 + A3


def build_reconstruct_cube(a1, a2, a3):
    """Reconstruct circuit of proof.md §4.4 (exact gate count 3*(a1 + a2 + a3) - 1)."""
    c = Circuit()
    tot = a1 + a2 + a3
    A1 = [c.input() for _ in range(tot)]
    A2 = [c.input() for _ in range(tot)]
    e_lits = []
    state_in = []
    for ak in (a1, a2, a3):
        if ak == 2:
            w = c.input()
            state_in.append(w)
            e_lits.extend([(w, 1), (w, 0)])
        else:
            ws = [c.input() for _ in range(ak)]
            state_in.extend(ws)
            e_lits.extend([(w, 0) for w in ws])
    B = [c.XOR(u, v) for u, v in zip(A1, A2)]
    acc = None
    for bt, (ew, neg) in zip(B, e_lits):
        term = c.gate(0b0100, bt, ew) if neg else c.AND(bt, ew)
        acc = term if acc is None else c.XOR(acc, term)
    return c, A1, A2, state_in, acc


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


def _rep_bits(val, width, times):
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1:
            res = (res << cur_w) | cur
        n >>= 1
        if n:
            cur = (cur << cur_w) | cur
            cur_w <<= 1
    return res


# Exhaustive small cases (every valid index i < a1*a2*a3 AND every coin string z in {0,1}^{a1+a2+a3} checked):
# covers 100% of construction branches and lines of build_query_cube used by PARAMS.
SMALL_CASES = [(2, 2, 2), (3, 2, 2), (3, 3, 3), (4, 3, 2), (5, 4, 3), (6, 5, 4), (11, 2, 2), (14, 2, 2)]

# Native point for n = 10^12 bits (unique AM-GM optimum: (10000, 10000, 10000) with S = P = 10^12 exact!).
PARAMS = [(10000, 10000, 10000)]


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = PARAMS
    per_exh, per_cases = {}, {}
    for a1, a2, a3 in cases:
        bc = {}
        build_query_cube(a1, a2, a3, _bc=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((a1, a2, a3), cnt))
    per_par = {}
    for a1, a2, a3 in target_params:
        bc = {}
        build_query_cube(a1, a2, a3, _bc=bc)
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


def _verify_e2e_cube(a1, a2, a3, n_trials=64):
    """Full end-to-end PIR check of Query + Answer_1 + Answer_2 + Reconstruct on 64 databases."""
    n0 = a1 * a2 * a3
    tot = a1 + a2 + a3
    cq, iw, zw, q2w, stw, _ = build_query_cube(a1, a2, a3)
    ca, x_in, q1_in, q2_in, q3_in, a_outs = build_answer_cube(a1, a2, a3)
    assert ca.size(a_outs) == 4 * a1 * a2 * a3 + 4 * a1 * a2 - a1 - a2 - a3
    cr, A1_in, A2_in, sr_in, out_r = build_reconstruct_cube(a1, a2, a3)
    assert cr.size([out_r]) == 3 * tot - 1

    # Generate 64 deterministic databases
    h = 0x9E3779B97F4A7C15 ^ (a1 << 16) ^ (a2 << 8) ^ a3
    db = []
    for _ in range(n0):
        h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        db.append(h)

    # Test every index i in [0, n0) with deterministic masks z (plus z=0 and z=all-1s)
    checked = 0
    for iv in range(n0):
        z_list = [0, (1 << tot) - 1]
        for _ in range(max(1, n_trials // n0)):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_list.append(h & ((1 << tot) - 1))
        for zv in z_list:
            q_cols = [((iv >> bi) & 1) for bi in range(len(iw))] + [((zv >> p) & 1) for p in range(tot)]
            qo, _ = evaluate_sliced(cq, q_cols, q2w + stw, count=1)
            q2_bits = qo[:tot]
            st_bits = qo[tot:]
            # Evaluate Answer_1 and Answer_2 over all 64 databases at once (broadcast q bits to 64-bit masks)
            mk64 = (1 << 64) - 1
            a1_cols = db + [mk64 if ((zv >> p) & 1) else 0 for p in range(tot)]
            a2_cols = db + [mk64 if b else 0 for b in q2_bits]
            ans1, _ = evaluate_sliced(ca, a1_cols, a_outs, count=64)
            ans2, _ = evaluate_sliced(ca, a2_cols, a_outs, count=64)
            rec_cols = ans1 + ans2 + [mk64 if b else 0 for b in st_bits]
            got, _ = evaluate_sliced(cr, rec_cols, [out_r], count=64)
            assert got[0] == db[iv], ("e2e_cube_mismatch", a1, a2, a3, iv, zv)
            checked += 64
    return checked


def small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    """Exhaustively verify every (a1, a2, a3) in `cases`:
      1. Asserts 0 uncovered branches in `branch_coverage_report(cases, PARAMS)`.
      2. Builds the exact counted query circuit `build_query_cube(a1, a2, a3)` and evaluates it
         exhaustively on EVERY valid index i in [0, a1*a2*a3) AND EVERY coin mask z in {0, 1}^{a1+a2+a3}
         via chunked bit-slicing, comparing q2 and state against direct coordinate decomposition.
      3. Verifies exact closed-form gate counts of `Answer_j` and `Reconstruct` and full end-to-end
         PIR retrieval on `(2,2,2)`, `(3,2,2)`, `(3,3,3)`, `(4,3,2)`, and `(5,4,3)`.
      4. Runs supplementary deterministic checks on all listed `PARAMS` (including headline `(10000,10000,10000)`).
    """
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, PARAMS)
        if verbose:
            for r in cov_rows:
                print(f"  {r['branch']:22s} exh={r['exhaustive_firings']:5d} params={r['params_firings']:6d}")

    checked = 0
    for a1, a2, a3 in cases:
        n0 = a1 * a2 * a3
        tot = a1 + a2 + a3
        cq, iw, zw, q2w, stw, _ = build_query_cube(a1, a2, a3)
        assert cq.size(q2w + stw) == Q_cube(a1, a2, a3) == Q_cube_closed(a1, a2, a3)

        # Exhaustive evaluation over ALL i in [0, n0) and ALL z in {0, 1}^tot!
        block = 1 << tot
        ones_blk = (1 << block) - 1
        z_cols = [
            int("".join("1" if (zv >> p) & 1 else "0" for zv in range(block - 1, -1, -1)), 2)
            for p in range(tot)
        ]
        z_flip = [ones_blk ^ zc for zc in z_cols]
        chunk = max(1, min(n0, (1 << 18) // block))
        for off in range(0, n0, chunk):
            end = min(n0, off + chunk)
            cnt = end - off
            columns = []
            for bi in range(len(iw)):
                col = 0
                for iv in range(end - 1, off - 1, -1):
                    col = (col << block) | (ones_blk if ((iv >> bi) & 1) else 0)
                columns.append(col)
            for p in range(tot):
                columns.append(_rep_bits(z_cols[p], block, cnt))
            outs, _ = evaluate_sliced(cq, columns, q2w + stw, count=cnt * block)
            # Check all q2 wires and state wires
            q2_outs = outs[:tot]
            st_outs = outs[tot:]
            for p in range(tot):
                want_q2 = 0
                for iv in range(end - 1, off - 1, -1):
                    i3 = iv % a3
                    q12 = iv // a3
                    i2 = q12 % a2
                    i1 = q12 // a2
                    if p < a1:
                        hit = (p == i1)
                    elif p < a1 + a2:
                        hit = (p - a1 == i2)
                    else:
                        hit = (p - a1 - a2 == i3)
                    want_q2 = (want_q2 << block) | (z_flip[p] if hit else z_cols[p])
                assert q2_outs[p] == want_q2, ("q2", a1, a2, a3, p, off)
                checked += cnt * block
            # Check state wires
            st_idx = 0
            for ax_i, ak in enumerate((a1, a2, a3)):
                if ak == 2:
                    want_st = 0
                    for iv in range(end - 1, off - 1, -1):
                        coords = (iv // (a2 * a3), (iv // a3) % a2, iv % a3)
                        want_st = (want_st << block) | (ones_blk if coords[ax_i] == 1 else 0)
                    assert st_outs[st_idx] == want_st, ("st2", a1, a2, a3, ax_i, off)
                    st_idx += 1
                    checked += cnt * block
                else:
                    for t in range(ak):
                        want_st = 0
                        for iv in range(end - 1, off - 1, -1):
                            coords = (iv // (a2 * a3), (iv // a3) % a2, iv % a3)
                            want_st = (want_st << block) | (ones_blk if coords[ax_i] == t else 0)
                        assert st_outs[st_idx] == want_st, ("st", a1, a2, a3, ax_i, t, off)
                        st_idx += 1
                        checked += cnt * block

    # Full end-to-end PIR verification on small cubes
    for dims in ((2, 2, 2), (3, 2, 2), (3, 3, 3), (4, 3, 2), (5, 4, 3)):
        checked += _verify_e2e_cube(*dims)

    # Supplementary functional checks on all listed PARAMS (including headline (10000, 10000, 10000))
    if regime_cases is None:
        regime_cases = PARAMS if cases is SMALL_CASES else ()
    for a1, a2, a3 in regime_cases:
        n0 = a1 * a2 * a3
        tot = a1 + a2 + a3
        cq, iw, zw, q2w, stw, _ = build_query_cube(a1, a2, a3)
        assert cq.size(q2w + stw) == Q_cube(a1, a2, a3) == Q_cube_closed(a1, a2, a3)
        h = 0x517CC1B727220A95 ^ a1 ^ (a2 << 16) ^ (a3 << 32)
        i_vals = [0, 1, a3 - 1, a3, a2 * a3 - 1, a2 * a3, n0 - 2, n0 - 1]
        while len(i_vals) < 64:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            i_vals.append(h % n0)
        i_vals = sorted(set(i_vals))[:64]
        cnt = len(i_vals)
        z_cols_r = []
        for p in range(tot):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_cols_r.append(h & ((1 << cnt) - 1))
        cols = [int("".join("1" if (iv >> bi) & 1 else "0" for iv in reversed(i_vals)), 2) for bi in range(len(iw))]
        cols += z_cols_r
        outs, _ = evaluate_sliced(cq, cols, q2w + stw, count=cnt)
        q2_o, st_o = outs[:tot], outs[tot:]
        for k, iv in enumerate(i_vals):
            i3 = iv % a3
            q12 = iv // a3
            i2 = q12 % a2
            i1 = q12 // a2
            # Verify state (1-hot) and q2 == z ^ e
            for t in range(a1):
                bit_e = 1 if t == i1 else 0
                assert ((st_o[t] >> k) & 1) == bit_e
                assert ((q2_o[t] >> k) & 1) == (((z_cols_r[t] >> k) & 1) ^ bit_e)
            for t in range(a2):
                bit_e = 1 if t == i2 else 0
                assert ((st_o[a1 + t] >> k) & 1) == bit_e
                assert ((q2_o[a1 + t] >> k) & 1) == (((z_cols_r[a1 + t] >> k) & 1) ^ bit_e)
            for t in range(a3):
                bit_e = 1 if t == i3 else 0
                assert ((st_o[a1 + a2 + t] >> k) & 1) == bit_e
                assert ((q2_o[a1 + a2 + t] >> k) & 1) == (((z_cols_r[a1 + a2 + t] >> k) & 1) ^ bit_e)
            checked += 2 * tot
    return checked


# ----------------------------------------------------------------------------- the cost theorem (§0, §5)
def point(a1, a2, a3, w=W):
    if a1 < 2 or a2 < 2 or a3 < 2:
        raise ValueError("needs integers a1, a2, a3 >= 2")
    n0 = a1 * a2 * a3
    R = ceil_div(n0, w)
    GA = 4 * a1 * a2 * a3 + 4 * a1 * a2 - a1 - a2 - a3
    C_msg = a1 + a2 + a3
    server = dict(
        S=n0,
        R=R,
        B=R,
        U=n0,
        GA=GA,
        GP=0,
        Cq=C_msg,
        Ca=C_msg,
    )
    return dict(
        family="cgks-3d-cube",
        variant="cube-3d-onehot",
        params=dict(a1=a1, a2=a2, a3=a3),
        source_stated=True,
        n0=n0,
        servers=[dict(server), dict(server)],
        GQ=Q_cube(a1, a2, a3),
        GR=3 * C_msg - 1,
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(a1, a2, a3, w) for a1, a2, a3 in PARAMS]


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
            a1, a2, a3 = p["params"]["a1"], p["params"]["a2"], p["params"]["a3"]
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"c{a1}x{a2}x{a3}",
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
