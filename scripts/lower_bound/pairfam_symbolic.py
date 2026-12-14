"""Exact (sympy) value of the refined pairing family for any c >= 1 (self classes: 1 if c odd, 2 if even), in the continuum functional of continuum.py.
Classes: self (j = 0), J+ (c-1)/2 classes, J- (c-1)/2 classes. Parameters B0, A0, T0, A1, T1, T2 (see pairfam_c3.py).
Free sums (omega > 1) red. Branch ordering read off a numeric point; then J is an exact quadratic there.
ratio = 8 lam^2 c^3 J / (s(2c - s)), s = 1."""
import sympy as sp

om = sp.symbols('omega')

def overlap_int(I, K, u, v, num):
    (ai, bi), (ak, bk) = I, K
    N = lambda e: float(sp.sympify(e).subs(num))
    pts = sorted(set([u, v, ai + ak, ai + bk, bi + ak, bi + bk]), key=N)
    pts = [p for p in pts if N(u) - 1e-13 <= N(p) <= N(v) + 1e-13]
    tot = 0
    for s_, t_ in zip(pts, pts[1:]):
        if N(t_) - N(s_) <= 1e-13: continue
        m = (N(s_) + N(t_)) / 2
        hi = bi if N(bi) < m - N(ak) else om - ak
        lo = ai if N(ai) > m - N(bk) else om - bk
        if min(N(bi), m - N(ak)) - max(N(ai), m - N(bk)) <= 0: continue
        tot += sp.integrate(hi - lo, (om, s_, t_))
    return sp.expand(tot)

def conv_int(P, Q, u, v, num):
    tot = 0
    for I, vi in P:
        for K, vk in Q:
            if vi == 0 or vk == 0: continue
            tot += vi * vk * overlap_int(I, K, u, v, num)
    return tot

def J_family(c, lam, w, prm, num):
    B0, A0, T0, A1, T1, T2 = prm
    one = sp.Integer(1); z = sp.Integer(0)
    # r pieces (red density) on [0, lam]
    def rpieces(kind):
        if kind == 'self':
            pts = [(z, A0, w + (1 - w)), (A0, B0, 1 - w), (B0, lam - T0, z), (lam - T0, lam, w)]
            mu = [(z, A0), (1 - T0 / lam, one)]
        elif kind == 'plus':
            pts = [(z, A1, one), (A1, lam - T1, 1 - w), (lam - T1, lam, one)]
            mu = [(z, A1 / lam), (1 - T1 / lam, one)]
        else:
            pts = [(z, lam - T2, z), (lam - T2, lam, w)]
            mu = [(1 - T2 / lam, one)]
        return [((p0, p1), v) for p0, p1, v in pts], mu
    ns = 2 if c % 2 == 0 else 1
    kinds = ['self'] * ns + ['plus'] * ((c - ns) // 2) + ['minus'] * ((c - ns) // 2)
    data = {k: rpieces(k) for k in set(kinds)}
    for k in data:  # self mu in omega coords
        if k == 'self': data[k] = (data[k][0], [(z, A0 / lam), (1 - T0 / lam, one)])
    R = {k: data[k][0] for k in data}
    Bp = {k: [(I, 1 - v) for I, v in R[k]] for k in R}
    pairs = [('self', 'self')] * ns + [('plus', 'minus'), ('minus', 'plus')] * ((c - ns) // 2)
    def RRint(u, v): return sum(conv_int(R[x], R[y], u, v, num) for x, y in pairs) / c
    def BBint(u, v): return sum(conv_int(Bp[x], Bp[y], u, v, num) for x, y in pairs) / c
    N = lambda e: float(sp.sympify(e).subs(num))
    tot = 0
    for k in kinds:
        reds = data[k][1]
        # complement in [0,1]
        cuts = sorted([z, one] + [e for I in reds for e in I], key=N)
        segs = [(cuts[i], cuts[i + 1]) for i in range(len(cuts) - 1) if N(cuts[i + 1]) - N(cuts[i]) > 1e-13]
        for (u, v) in segs:
            m = (N(u) + N(v)) / 2
            red = any(N(I[0]) <= m <= N(I[1]) for I in reds)
            tot += (RRint(u, v) if red else BBint(u, v)) / c
    tot += RRint(one, lam)
    return sp.expand(tot / c)

if __name__ == "__main__":
    import sys
    c = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    a = sp.symbols('a', positive=True)
    B0, A0, T0, A1, T1, T2 = P = sp.symbols('B0 A0 T0 A1 T1 T2')
    a0 = int(sys.argv[2]) if len(sys.argv) > 2 else 11
    guess = dict(zip(P, [0.49204, 0.43834, 0.02968, 0.86562, 0.17596, 0.03152]))
    lam = a / c; w = 1 / a
    num = {a: a0, **guess}
    J = J_family(c, lam, w, P, num)
    ratio = sp.expand(8 * lam ** 2 * c ** 3 * J)
    # theta pairing check
    th = sp.symbols('th')
    sub = {B0: sp.Rational(1, 2), A0: th / 2, T0: 0, A1: th, T1: 0, T2: 0}
    print("ratio at refined numeric point:", float(ratio.subs(num)))
    sol = sp.solve([sp.diff(ratio, x) for x in P], P, dict=True)
    print("stationary:", sol)
    if sol:
        S = sol[0]; r = sp.factor(sp.simplify(ratio.subs(S)))
        print("ratio* =", r); print("at a0:", float(r.subs(a, a0)))
        for x in P: print(x, "=", sp.factor(S[x]), float(S[x].subs(a, a0)))
