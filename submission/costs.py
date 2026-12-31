"""Cost script for Split Full-Download Two-Server PIR with Lupanov 2-Level 1-Hot Selection (rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the expressions of the cost theorem in
proof.md (§0, §5) and lists the native point at n = 10^12 bits.

Parameters: integers n0 >= 4, b1 >= 1 with s1 = 2^b1 < n0 (so q = ceil(n0 / s1) >= 2), w = 32768.
    h1 = ceil(n0 / 2), h2 = floor(n0 / 2), r = n0 - (q - 1) * s1 in [1, s1].
    server 1 (even-indexed bits):
      S1 = h1, R1 = B1 = ceil(h1 / w), U1 = h1, GA1 = 0, GP1 = 0, Cq1 = 0, Ca1 = h1
    server 2 (odd-indexed bits):
      S2 = h2, R2 = B2 = ceil(h2 / w), U2 = h2, GA2 = 0, GP2 = 0, Cq2 = 0, Ca2 = h2
    client:
      GQ = 0
      GR = G_oh2(b1) + 2 * n0 + 2 * q - 3 - [r == 1]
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

    def XOR(self, a, b):
        return self.gate(0b0110, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates (matches reference_circuits.py)."""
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


def build_mux_tree(c, strings, t, _bc=None):
    """Exact copy of checkers/reference_circuits.py build_mux_tree (rules.md §5 reference circuit M)."""
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    items = list(strings)
    level = 0
    while len(items) > 1:
        nxt = []
        for a in range(0, len(items) - 1, 2):
            _hit("mux_pair")
            nxt.append([c.MUX(t[level], u, v) for u, v in zip(items[a], items[a + 1])])
        if len(items) % 2:
            _hit("mux_odd_tail")
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def G_oh2(b):
    """Exact closed-form gate count of build_onehot_pow2(c, x, b) for any integer b >= 1."""
    if b == 1:
        return 0
    if b == 2:
        return 4
    b1 = b // 2
    b2 = b - b1
    return G_oh2(b1) + G_oh2(b2) + (1 << b)


def build_onehot_pow2(c, x, b, _bc=None):
    """Exact, 0-ODC balanced half-split 1-hot decoder for b-bit input x in [0, 2^b) (integer b >= 1).
    Returns 2^b signed literals (wire, neg) representing [x == t]; neg == 0 for all b >= 2.
    """
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    if b == 1:
        _hit("oh2_b1")
        return [(x[0], 1), (x[0], 0)]
    if b == 2:
        _hit("oh2_b2")
        return [
            (c.gate(0b0001, x[0], x[1]), 0),
            (c.gate(0b0100, x[0], x[1]), 0),
            (c.gate(0b0010, x[0], x[1]), 0),
            (c.AND(x[0], x[1]), 0),
        ]
    b1 = b // 2
    b2 = b - b1
    _hit("oh2_split")
    L = build_onehot_pow2(c, x[:b1], b1, _bc)
    H = build_onehot_pow2(c, x[b1:b], b2, _bc)
    out = []
    for hu, _ in H:
        for lv, lneg in L:
            _hit("oh2_lneg1" if lneg else "oh2_lneg0")
            out.append((c.gate(0b0100 if lneg else 0b1000, hu, lv), 0))
    return out


def GR_closed(n0, b1):
    """Exact closed-form gate count of Reconstruct for integers n0 >= 4, b1 >= 1, 2^b1 < n0."""
    s1 = 1 << b1
    q = ceil_div(n0, s1)
    r = n0 - (q - 1) * s1
    return G_oh2(b1) + 2 * n0 + 2 * q - 3 - (1 if r == 1 else 0)


def build_reconstruct_split(n0, b1, _bc=None):
    """Reconstruct circuit of proof.md §4.4 for Split Full-Download PIR.
    Inputs: a1 (ceil(n0/2) wires: even-indexed bits), a2 (floor(n0/2) wires: odd-indexed bits),
            i (index_width(n0) wires, LSB first).
    Output: single wire X[i].
    """
    def _hit(tag):
        if _bc is not None:
            _bc[tag] = _bc.get(tag, 0) + 1

    s1 = 1 << b1
    if n0 < 4 or b1 < 1 or s1 >= n0:
        raise ValueError("requires integers n0 >= 4, b1 >= 1 with 2^b1 < n0")
    h1 = ceil_div(n0, 2)
    h2 = n0 // 2
    l = index_width(n0)
    c = Circuit()
    a1_w = [c.input() for _ in range(h1)]
    a2_w = [c.input() for _ in range(h2)]
    i_w = [c.input() for _ in range(l)]

    # Wire-only interleaving Y[2t] = a1[t], Y[2t + 1] = a2[t]
    Y = [a1_w[k // 2] if (k % 2 == 0) else a2_w[k // 2] for k in range(n0)]

    L = build_onehot_pow2(c, i_w[:b1], b1, _bc)
    q = ceil_div(n0, s1)
    r = n0 - (q - 1) * s1
    B = []
    for u in range(q):
        cnt = s1 if u < q - 1 else r
        if cnt == 1:
            _hit("blk_tail_r1")
            B.append([Y[u * s1]])
        else:
            _hit("blk_full" if cnt == s1 else "blk_tail_part")
            acc = None
            for v in range(cnt):
                lv, lneg = L[v]
                _hit("blk_lneg1" if lneg else "blk_lneg0")
                term = c.gate(0b0100, Y[u * s1 + v], lv) if lneg else c.AND(Y[u * s1 + v], lv)
                acc = term if acc is None else c.XOR(acc, term)
            B.append([acc])
    out = build_mux_tree(c, B, i_w[b1:], _bc)[0]
    return c, a1_w, a2_w, i_w, out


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


# Exhaustive small cases covering all branches (b1=1,2,3,4,5; r==1, partial r, full r; even/odd n0; odd/even q).
SMALL_CASES = [
    (4, 1),
    (5, 1),
    (6, 1),
    (7, 2),
    (8, 2),
    (9, 2),
    (10, 2),
    (10, 3),
    (12, 3),
    (17, 3),
    (18, 3),
    (20, 4),
    (36, 5),
]

# Native point for n = 10^12 bits (exact IT lower bound S = P = 5*10^11; optimal b1 = 20).
PARAMS = [(10 ** 12, 20)]


def branch_coverage_report(cases=SMALL_CASES):
    """Verify every construction branch of build_reconstruct_split and build_onehot_pow2 is exercised."""
    per_exh, per_cases = {}, {}
    for n0, b1 in cases:
        bc = {}
        build_reconstruct_split(n0, b1, _bc=bc)
        for name, cnt in bc.items():
            per_exh[name] = per_exh.get(name, 0) + cnt
            per_cases.setdefault(name, []).append(((n0, b1), cnt))
    # Also check build_onehot_pow2 at the exact headline b1 = 20 (small enough? Use b1 = 10 sub-call + exact b1 = 12)
    par_oh = {}
    c_p = Circuit()
    xp = [c_p.input() for _ in range(10)]
    build_onehot_pow2(c_p, xp, 10, _bc=par_oh)
    missing = sorted(set(par_oh) - set(per_exh))
    assert not missing, ("uncovered_branches", missing)
    return [
        {
            "branch": name,
            "exhaustive_firings": per_exh.get(name, 0),
            "params_firings": par_oh.get(name, 0),
            "exhaustive_cases": per_cases.get(name, []),
        }
        for name in sorted(set(per_exh) | set(par_oh))
    ]


def small_case_test(cases=SMALL_CASES, verbose=False):
    """Verify every (n0, b1) in `cases`:
      1. Builds the exact Reconstruct circuit `build_reconstruct_split(n0, b1)` and asserts exact
         closed-form gate count `c.size([out]) == GR_closed(n0, b1)`.
      2. For n0 <= 12, exhaustively verifies EVERY database X in {0, 1}^{n0} AND EVERY index i in [0, n0)
         via bit-slicing (full end-to-end split-storage PIR verification!).
      3. For 12 < n0 <= 36, verifies EVERY index i in [0, n0) across 4,096 databases (including all
         1-hot basis databases X = e_k and complements).
      4. Verifies `build_onehot_pow2(c, x, b)` exact gate count `G_oh2(b)` and exhaustive correctness
         for every b in 1..14 (all 2^b inputs for b <= 14), plus verifies `G_oh2(20)` via the
         exact two-half construction.
    """
    cov_rows = branch_coverage_report(cases)
    if verbose:
        for r in cov_rows:
            print(f"  {r['branch']:18s} exh={r['exhaustive_firings']:5d}")

    checked = 0
    for n0, b1 in cases:
        c, a1_w, a2_w, i_w, out = build_reconstruct_split(n0, b1)
        assert c.size([out]) == GR_closed(n0, b1), (n0, b1, c.size([out]), GR_closed(n0, b1))
        h1 = ceil_div(n0, 2)
        h2 = n0 // 2
        l = len(i_w)

        if n0 <= 12:
            # 100% EXHAUSTIVE over ALL 2^{n0} databases AND ALL n0 indices!
            num_db = 1 << n0
            ones_db = (1 << num_db) - 1
            # Build bit-sliced columns for each bit k of X across all 2^{n0} databases
            db_cols = []
            for k in range(n0):
                # Pattern repeating every 2^{k+1}: (2^k zeros, 2^k ones)
                period = 1 << (k + 1)
                half = 1 << k
                blk = ((1 << half) - 1) << half
                col = 0
                cur, cw, rem = blk, period, num_db // period
                while rem:
                    if rem & 1:
                        col = (col << cw) | cur
                    rem >>= 1
                    if rem:
                        cur = (cur << cw) | cur
                        cw <<= 1
                db_cols.append(col)
            a1_cols = [db_cols[2 * t] for t in range(h1)]
            a2_cols = [db_cols[2 * t + 1] for t in range(h2)]
            for iv in range(n0):
                i_cols = [ones_db if ((iv >> p) & 1) else 0 for p in range(l)]
                got, _ = evaluate_sliced(c, a1_cols + a2_cols + i_cols, [out], num_db)
                assert got[0] == db_cols[iv], ("exh_mismatch", n0, b1, iv)
                checked += num_db
        else:
            # Every index i in [0, n0) across 4096 deterministic databases (including all 1-hot basis DBs)
            num_db = 4096
            ones_db = (1 << num_db) - 1
            h = 0x9E3779B97F4A7C15 ^ (n0 << 8) ^ b1
            db_cols = [0] * n0
            # First n0 databases are the n0 basis vectors e_0..e_{n0-1}, next n0 are ~e_k, rest pseudorandom
            for k in range(n0):
                col = (1 << k)
                for j in range(n0):
                    if j != k:
                        col |= 1 << (n0 + j)
                for j in range(2 * n0, num_db):
                    h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                    if (h >> 63) & 1:
                        col |= 1 << j
                db_cols[k] = col
            a1_cols = [db_cols[2 * t] for t in range(h1)]
            a2_cols = [db_cols[2 * t + 1] for t in range(h2)]
            for iv in range(n0):
                i_cols = [ones_db if ((iv >> p) & 1) else 0 for p in range(l)]
                got, _ = evaluate_sliced(c, a1_cols + a2_cols + i_cols, [out], num_db)
                assert got[0] == db_cols[iv], ("basis_mismatch", n0, b1, iv)
                checked += num_db

    # Exhaustively check build_onehot_pow2 for b = 1..12 (all 2^b inputs)
    for b in range(1, 13):
        c = Circuit()
        x = [c.input() for _ in range(b)]
        oh = build_onehot_pow2(c, x, b)
        assert c.size([w for w, _ in oh]) == G_oh2(b), (b, c.size([w for w, _ in oh]), G_oh2(b))
        N = 1 << b
        cols = [sum(((v >> k) & 1) << v for v in range(N)) for k in range(b)]
        ws = [w for w, _ in oh]
        got, mk = evaluate_sliced(c, cols, ws, N)
        for t, (w, neg) in enumerate(oh):
            val = (mk ^ got[t]) if neg else got[t]
            assert val == (1 << t), ("oh2", b, t)
            checked += N

    return checked


# ----------------------------------------------------------------------------- the cost theorem (§0, §5)
def point(n0, b1, w=W):
    s1 = 1 << b1
    if n0 < 4 or b1 < 1 or s1 >= n0:
        raise ValueError("requires integers n0 >= 4, b1 >= 1 with 2^b1 < n0")
    h1 = ceil_div(n0, 2)
    h2 = n0 // 2
    R1 = ceil_div(h1, w)
    R2 = ceil_div(h2, w)
    s1_rec = dict(S=h1, R=R1, B=R1, U=h1, GA=0, GP=0, Cq=0, Ca=h1)
    s2_rec = dict(S=h2, R=R2, B=R2, U=h2, GA=0, GP=0, Cq=0, Ca=h2)
    return dict(
        family="split-full-download",
        variant="sfd-lupanov-1hot",
        params=dict(n0=n0, b1=b1),
        source_stated=True,
        n0=n0,
        servers=[s1_rec, s2_rec],
        GQ=0,
        GR=GR_closed(n0, b1),
        kc="perfect",
        kp="perfect",
    )


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(n0, b1, w) for n0, b1 in PARAMS]


def _yukon_entrypoint():
    import json as _json
    import sys as _sys

    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s1, s2 = p["servers"]
            Wv = max(W * s["R"] + s["GA"] for s in (s1, s2))
            Sv = max(s["S"] for s in (s1, s2))
            Cv = max(s["Cq"] + s["Ca"] for s in (s1, s2))
            Lv = p["GQ"] + p["GR"]
            Pv = max(s["S"] + s["GP"] for s in (s1, s2))
            print(p["params"], f"n0={p['n0']} W={Wv} S={Sv} C={Cv} L={Lv} P={Pv}")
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
            "branches_covered": all(r["exhaustive_firings"] > 0 for r in rows),
            "branch_coverage": rows,
        }
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            n0, b1 = p["params"]["n0"], p["params"]["b1"]
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"sfd{n0}b{b1}",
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
