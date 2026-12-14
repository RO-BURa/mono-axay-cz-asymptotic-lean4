"""Exact rational value of the continuum functional (continuum.py) on the refined pairing family at
given rational breakpoints, with no branch assumptions: every convolution of step functions is
integrated piece by piece in Fractions.  Compares with the closed form ratio* of pairfam_formula.py.
ratio = 8 lam^2 c^3 J / (s(2c - s)).  Usage: pairfam_exact.py cmax amax_factor"""
import sys
from fractions import Fraction as F
sys.path.insert(0, __import__('os').path.dirname(__file__))
from pairfam_formula import family

def overlap_int(a1, b1, a2, b2, u, v):
    # int_u^v |[a1,b1] ∩ [w-b2, w-a2]| dw, exact
    L = lambda w: max(F(0), min(b1, w - a2) - max(a1, w - b2))
    pts = sorted(set([u, v] + [p for p in (a1 + a2, a1 + b2, b1 + a2, b1 + b2) if u < p < v]))
    return sum((t - s) * (L(s) + L(t)) / 2 for s, t in zip(pts, pts[1:]))

def conv_int(P, Q, u, v):
    return sum(vi * vk * overlap_int(I[0], I[1], K[0], K[1], u, v) for I, vi in P for K, vk in Q if vi and vk)

def J_exact(a, c, prm):
    a, c = F(a), F(c)
    B0, A0, T0, A1, T1, T2 = prm
    lam, w = a / c, 1 / a; ns = 2 if c % 2 == 0 else 1; m = (c - ns) / 2
    def clean(P): return [(I, v) for I, v in P if I[1] > I[0]]
    R = {'self': clean([((F(0), A0), F(1)), ((A0, B0), 1 - w), ((B0, lam - T0), F(0)), ((lam - T0, lam), w)]),
         'plus': clean([((F(0), A1), F(1)), ((A1, lam - T1), 1 - w), ((lam - T1, lam), F(1))]),
         'minus': clean([((F(0), lam - T2), F(0)), ((lam - T2, lam), w)])}
    assert A0 <= B0 <= lam - T0 and A1 <= lam - T1 and T2 <= lam
    Bp = {k: [(I, 1 - v) for I, v in R[k]] for k in R}
    mu = {'self': [(F(0), A0 / lam), (1 - T0 / lam, F(1))], 'plus': [(F(0), A1 / lam), (1 - T1 / lam, F(1))],
          'minus': [(1 - T2 / lam, F(1))]}
    wt = {'self': ns, 'plus': m, 'minus': m}
    def RRint(u, v, D):
        return (ns * conv_int(D['self'], D['self'], u, v) + m * (conv_int(D['plus'], D['minus'], u, v) + conv_int(D['minus'], D['plus'], u, v))) / c
    tot = F(0)
    for k in R:
        reds = [(max(F(0), x), min(F(1), y)) for x, y in mu[k] if min(F(1), y) > max(F(0), x)]
        cuts = sorted(set([F(0), F(1)] + [e for I in reds for e in I]))
        for u, v in zip(cuts, cuts[1:]):
            mid = (u + v) / 2
            red = any(x <= mid <= y for x, y in reds)
            tot += wt[k] * (RRint(u, v, R) if red else RRint(u, v, Bp)) / c
    tot += RRint(F(1), lam, R)
    J = tot / c
    s = ns
    return 8 * lam ** 2 * c ** 3 * J / (s * (2 * c - s))

if __name__ == "__main__":
    cmax = int(sys.argv[1]); fac = int(sys.argv[2])
    bad = 0; tot = 0
    for c in range(1, cmax + 1):
        for a in list(range(2 * c + 1, fac * c + 1)) + [100 * c + 1, 1000 * c + 7]:
            prm, r = family(a, c)
            if c == 1: prm = prm[:3] + (F(0), F(0), F(0))  # no pair classes
            v = J_exact(a, c, prm); tot += 1
            if v != r:
                bad += 1; print("MISMATCH", a, c, float(v), float(r), flush=True)
    print(f"checked {tot} (a, c) pairs, mismatches: {bad}")
