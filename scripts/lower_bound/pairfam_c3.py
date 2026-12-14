"""Six-parameter refined pairing family for odd c (classes: self 0, J+ red-ish, J- blue-ish), continuum.
self: q red [0,B0); mu red [0,A0) u [lam-T0, lam]
J+  : q red everywhere; mu red [0,A1) u [lam-T1, lam]
J-  : q blue everywhere; mu red [lam-T2, lam]
Free sums use the optimal colour (Model default). Prints J/base-ratio = a^4/(c^4 J) / (n^2/base).
Usage: pairfam_c3.py a c [N]"""
import sys, numpy as np
sys.path.insert(0, __import__('os').path.dirname(__file__))
from continuum import Model
from scipy.optimize import minimize

def col(m, p):
    B0, A0, T0, A1, T1, T2 = p
    c, x, L = m.c, m.xi, m.lam
    mu = np.zeros((c, m.N)); q = np.zeros((c, m.N))
    for j in range(c):
        if (2 * j) % c == 0:
            q[j] = x < B0; mu[j] = (x < A0) | (x >= L - T0)
        elif j < c - j:
            q[j] = 1; mu[j] = (x < A1) | (x >= L - T1)
        else:
            q[j] = 0; mu[j] = x >= L - T2
    return mu, q

def ratio(m, J):
    a, c = m.a, m.c; s = 2 if c % 2 == 0 else 1
    base_inv = 8 * a ** 6 / (s * (2 * c - s) * c ** 3)   # n^2/base
    return base_inv / (a ** 4 / (J * c ** 4))

if __name__ == "__main__":
    a, c = int(sys.argv[1]), int(sys.argv[2]); N = int(sys.argv[3]) if len(sys.argv) > 3 else 6000
    m = Model(a, c, N); s = 1; th = 2 * a / (2 * a + s * c)
    f = lambda p: m.J(*col(m, p))
    p0 = [0.5, th / 2, 0.0, th, 0.0, 0.0]
    print("theta-pairing:", ratio(m, f(p0)))
    best = None
    for st in [p0, [0.49, 0.43, 0.03, 0.86, 0.18, 0.03]]:
        r = minimize(f, st, method="Nelder-Mead", options=dict(xatol=1e-8, fatol=1e-15, maxiter=20000, maxfev=20000))
        if best is None or r.fun < best.fun: best = r
    print("refined:", ratio(m, best.fun), "params B0 A0 T0 A1 T1 T2 =", np.round(best.x, 5))
    mu, q = col(m, best.x)
    v, gmu, gq, rho = m.J(mu, q, grad=True)
    fr = rho[~m.coupled]; print("free sums red fraction:", fr.mean())
