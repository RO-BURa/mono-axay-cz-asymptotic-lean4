"""Degenerate direction of the (S1) bracket.  Family colouring, but every J+ class has its non-multiples
blue on [t, Lam] (q = 0 there) instead of red.  For t >= 1 the J+ bracket Brk(nu, r_-) is 0 on [t, Lam], so
the continuum cost should not change (exact formula clean_tot_cross_exact); for t < 1 it should rise.
Prints the cost ratio (cont_step_exact.ratio, exact free part) and the (S1) bracket
Brk(x) = int_0^{Lam-x} (1 - s) - int_x^Lam nu', s = J+ partner density, nu' = cc on [0,1], 1[G<0] on (1,Lam].
Usage: a c t1 t2 ...   (t as a fraction p/q or decimal)
Prepared with an AI Assistant."""
import sys, math; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import rsteps, family_cols, ratio
from pairfam_formula import family

def variant(a, c, prm, t):
    lam = F(a, c); cols = family_cols(a, c, prm); out = []
    for j, (mu, q) in enumerate(cols):
        if 2 * j < c and (2 * j) % c != 0 and t < lam:
            q = [s for s in [(F(0), t, 1), (t, lam, 0)] if s[1] > s[0]]
        out.append((mu, q))
    return out

def brk_table(a, c, cols, xs):
    lam = F(a, c); w = F(1, a)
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
    ks = sorted(set([F(1), lam] + [x + y for x in bp for y in bp if 1 < x + y < lam]))
    negset = []
    for u, v in zip(ks, ks[1:]):
        m = (u + v) / 2; d = [G(t) for t in (u, m, v)]; h = v - u
        A = 2 * (d[0] - 2 * d[1] + d[2]) / h**2; Bc = (d[2] - d[0]) / h - A * (u + v); C0 = d[0] - A * u * u - Bc * u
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
    jm = next(j for j in range(c) if 2 * j > c); sp = R[(c - jm) % c]
    def blueplus(L): return sum((1 - v) * max(F(0), min(I[1], L) - I[0]) for I, v in sp)
    def cc(om): return sum(next((x[2] for x in mu if x[0] <= lam * om < x[1]), 0) for mu, q in cols) / F(c)
    def red_z(x):
        tot = sum(max(F(0), t0 - max(s0, x)) for s0, t0 in negset)
        if x < 1:
            n = 400; hh = (1 - x) / n
            tot += sum(cc(x + (k + F(1, 2)) * hh) for k in range(n)) * hh
        return tot
    zfree_blue = (lam - 1) - sum(t0 - s0 for s0, t0 in negset)
    return [float(blueplus(lam - x) - red_z(x)) for x in xs], float(zfree_blue), float(red_z(F(0)) - red_z(F(1)))

args = sys.argv[1:]
a, c = int(args[0]), int(args[1]); prm, _ = family(a, c); lam = F(a, c)
base = ratio(a, c, family_cols(a, c, prm))
xs = [F(0), F(1, 4), F(1, 2), F(1)]
for ts in args[2:]:
    t = F(ts) if '/' in ts else F(ts)
    cols = variant(a, c, prm, t)
    r = ratio(a, c, cols); br, zb, cc01 = brk_table(a, c, cols, xs)
    print('(%d,%d) t=%.3f  ratio=%.6f (family %.6f, diff %.2e)  blue free z=%.4f  int_0^1 cc=%.4f  Brk(0,1/4,1/2,1)=%s'
          % (a, c, float(t), float(r), float(base), float(r - base), zb, cc01, ', '.join('%.4f' % b for b in br)))
