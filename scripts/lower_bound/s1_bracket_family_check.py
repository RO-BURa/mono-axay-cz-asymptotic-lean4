"""(S1) step, Lean form (AxayCZ/CleanS1B.lean): turning J- multiples blue on [0, x_max] does not raise
the cost if Brk(x) = int_0^{Lam-x} (1 - s) - int_x^Lam nu' <= -beta there and G = RRall - BBall >= -C on
[0, 1], with 0 <= C <= 2 beta (disc_s1C; disc_s1B takes C = c).  Here s = J+ density, nu' = z colour.
At the family: nu' = cc on [0, 1] (multiples), nu' = 1[G < 0] on the free part (1, Lam] (optimal free z).
G is exact (Fractions) at points; on each kink interval it is quadratic, signs from its roots (float).
Prints, per (a, c): Lam, measure of {G < 0} in [1, Lam], min G on [0, 1], Brk at x = 0, and the largest
x (grid 1/100) with Brk(x) <= -c/2 (disc_s1B) and with Brk(x) <= -C/2, C = max(0, -min_[0,1] G) (disc_s1C).
Usage: a c [a c ...]"""
import sys, math; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import rsteps, family_cols
from pairfam_formula import family

def run(a, c):
    prm, _ = family(a, c); lam = F(a, c); w = F(1, a); cols = family_cols(a, c, prm)
    neg = [(-j) % c for j in range(c)]
    R = [rsteps(mu, q, w, lam) for mu, q in cols]; B = [[(I, 1 - v) for I, v in r] for r in R]
    def cv(D, x):
        s = F(0)
        for j in range(c):
            for I, v1 in D[j]:
                for K, v2 in D[neg[j]]:
                    L = min(I[1], x - K[0]) - max(I[0], x - K[1])
                    if L > 0: s += v1 * v2 * L
        return s
    G = lambda x: cv(R, x) - cv(B, x)
    bp = sorted(set(x for r in R for I, _ in r for x in I))
    ks = sorted(set([F(0), F(1), lam] + [x + y for x in bp for y in bp if 0 < x + y < lam]))
    negset = []; gmin01 = None
    for u, v in zip(ks, ks[1:]):
        m = (u + v) / 2; d = [G(t) for t in (u, m, v)]; h = v - u
        A = 2 * (d[0] - 2 * d[1] + d[2]) / h**2; Bc = (d[2] - d[0]) / h - A * (u + v); C0 = d[0] - A * u * u - Bc * u
        if v <= 1:
            cand = list(d)
            if A > 0:
                t = -Bc / (2 * A)
                if u < t < v: cand.append(A * t * t + Bc * t + C0)
            mn = min(cand); gmin01 = mn if gmin01 is None else min(gmin01, mn)
        if u >= 1:
            roots = []
            if A != 0:
                disc = Bc * Bc - 4 * A * C0
                if disc >= 0:
                    sq = math.sqrt(float(disc))
                    for rt in ((-float(Bc) - sq) / (2 * float(A)), (-float(Bc) + sq) / (2 * float(A))):
                        if float(u) < rt < float(v): roots.append(F(rt))
            elif Bc != 0:
                rt = -C0 / Bc
                if u < rt < v: roots.append(rt)
            sub = sorted(set([u, v] + roots))
            for s0, t0 in zip(sub, sub[1:]):
                if G((s0 + t0) / 2) < 0: negset.append((s0, t0))
    # J+ partner of a J- class j (2j > c): class c - j
    jm = next(j for j in range(c) if 2 * j > c); sp = R[(c - jm) % c]
    def blueplus(L):  # int_0^L (1 - s)
        return sum((1 - v) * max(F(0), min(I[1], L) - I[0]) for I, v in sp)
    def cc(om):
        return sum(next((x[2] for x in mu if x[0] <= lam * om < x[1]), 0) for mu, q in cols) / F(c)
    def red_z(x):  # int_x^Lam nu'
        tot = sum(max(F(0), t0 - max(s0, x)) for s0, t0 in negset)
        if x < 1:
            n = 400; hh = (1 - x) / n
            tot += sum(cc(x + (k + F(1, 2)) * hh) for k in range(n)) * hh
        return tot
    brk = lambda x: blueplus(lam - x) - red_z(x)
    C = max(F(0), -gmin01)
    xs = [F(k, 100) for k in range(int(lam * 100) + 1)]
    lastB = max([x for x in xs if brk(x) <= -F(c, 2)], default=None)
    lastC = max([x for x in xs if brk(x) <= -C / 2], default=None)
    meas = sum(t0 - s0 for s0, t0 in negset)
    print('(%d,%d) Lam=%.4f  |{G<0} in [1,Lam]|=%.4f  min_[0,1] G=%.5f  Brk(0)=%.4f  x_max(-c/2)=%s (Lam-x=%.3f)  x_max(-C/2)=%s (Lam-x=%.3f)'
          % (a, c, float(lam), float(meas), float(gmin01), float(brk(F(0))), float(lastB), float(lam - lastB), float(lastC), float(lam - lastC)))

args = list(map(int, sys.argv[1:]))
for i in range(0, len(args), 2): run(args[i], args[i + 1])
