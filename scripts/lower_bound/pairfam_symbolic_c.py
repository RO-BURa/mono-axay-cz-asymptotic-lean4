"""Same family as pairfam_symbolic.py, but with c symbolic: the class multiplicities (ns self classes,
m = (c - ns)/2 classes in each of J+ and J-) enter only as weights. The branch ordering of all
breakpoints is read off one numeric point (a0, c0); the stationary point is then solved in (a, c).
Usage: pairfam_symbolic_c.py ns a0 c0 g1,...,g6"""
import sys, sympy as sp
sys.path.insert(0, __import__('os').path.dirname(__file__))
from pairfam_symbolic import conv_int

a, c = sp.symbols('a c', positive=True)
P = sp.symbols('B0 A0 T0 A1 T1 T2'); B0, A0, T0, A1, T1, T2 = P

def J_sym(ns, num):
    lam = a / c; w = 1 / a; z = sp.Integer(0); one = sp.Integer(1); m = (c - ns) / 2
    R = {'self': [((z, A0), one), ((A0, B0), 1 - w), ((B0, lam - T0), z), ((lam - T0, lam), w)],
         'plus': [((z, A1), one), ((A1, lam - T1), 1 - w), ((lam - T1, lam), one)],
         'minus': [((z, lam - T2), z), ((lam - T2, lam), w)]}
    mu = {'self': [(z, A0 / lam), (1 - T0 / lam, one)], 'plus': [(z, A1 / lam), (1 - T1 / lam, one)],
          'minus': [(1 - T2 / lam, one)]}
    Bp = {k: [(I, 1 - v) for I, v in R[k]] for k in R}
    wt = {'self': ns, 'plus': m, 'minus': m}
    def RRint(u, v, D):
        return (ns * conv_int(D['self'], D['self'], u, v, num) + m * (conv_int(D['plus'], D['minus'], u, v, num) + conv_int(D['minus'], D['plus'], u, v, num))) / c
    N = lambda e: float(sp.sympify(e).subs(num))
    tot = 0
    for k in ('self', 'plus', 'minus'):
        reds = mu[k]
        cuts = sorted([z, one] + [e for I in reds for e in I], key=N)
        segs = [(cuts[i], cuts[i + 1]) for i in range(len(cuts) - 1) if N(cuts[i + 1]) - N(cuts[i]) > 1e-13]
        for u, v in segs:
            mid = (N(u) + N(v)) / 2
            red = any(N(I[0]) <= mid <= N(I[1]) for I in reds)
            tot += wt[k] * (RRint(u, v, R) if red else RRint(u, v, Bp)) / c
    tot += RRint(one, lam, R)
    return tot / c

if __name__ == "__main__":
    ns = int(sys.argv[1]); a0, c0 = int(sys.argv[2]), int(sys.argv[3])
    g = [float(x) for x in sys.argv[4].split(",")]
    num = {a: a0, c: c0, **dict(zip(P, g))}
    s = ns
    J = J_sym(ns, num)
    R = sp.expand(8 * (a / c) ** 2 * c ** 3 * J / (s * (2 * c - s)))
    S = sp.solve([sp.diff(R, x) for x in P], P, dict=True)[0]
    r = sp.factor(sp.simplify(R.subs(S)))
    print("ratio*(a,c) =", r)
    for x in P: print(x, "=", sp.factor(S[x]))
    print("check at (a0,c0):", float(r.subs({a: a0, c: c0})), [round(float(S[x].subs({a: a0, c: c0})), 5) for x in P])
