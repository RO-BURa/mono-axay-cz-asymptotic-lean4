"""Family numbers for CleanJPMult (exact fractions).
disc_jp_rise: turning red the J+ partner class s = r_{c-j0} of the J- class j0 (multiples included) at a
class position x does not raise the cost wherever (c/Lam) x <= 2 Brk(nu, r_{j0}, Lam, x), where
    Brk(nu, r, Lam, x) = int_x^Lam (1 - nu) - Q r(Lam - x)        (brk_eq_blue).
In the family nu = 1 on [1, Lam] (no blue free z), so Brk = (1 - x) - int_x^1 nu - Q r(Lam - x).
This script prints x1 = sup{x in [0, 1] : (c/Lam) x <= 2 Brk(x)} (bisection, exact arithmetic), checks
that the condition holds at 200 grid points of [0, x1], and compares x1 with the family's own red
stretch A1 of the J+ classes: optimality of the family forces x1 <= A1.
Usage: a c [a c ...]   (default: the seven pairs of section 49)
Prepared with an AI Assistant."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import family_cols
from pairfam_formula import family

def seg(st, u, v):
    return sum(F(val) * max(F(0), min(x1, v) - max(x0, u)) for x0, x1, val in st)

def run(a, c):
    prm, _ = family(a, c); A1 = prm[3]
    lam = F(a, c); w = F(1, a); cols = family_cols(a, c, prm)
    nu = lambda u, v: sum(seg(mu, lam * u, lam * v) for mu, q in cols) / (c * lam)
    jm = next(j for j in range(c) if 2 * j > c)
    Q = lambda j, u, v: w * seg(cols[j][0], u, v) + (1 - w) * seg(cols[j][1], u, v)
    brk = lambda x: (1 - x) - nu(x, F(1)) - Q(jm, F(0), lam - x)
    ok = lambda x: F(c) / lam * x <= 2 * brk(x)
    lo, hi = F(0), F(1)
    for _ in range(40):
        mid = (lo + hi) / 2
        if ok(mid): lo = mid
        else: hi = mid
    grid = all(ok(lo * k / 200) for k in range(201))
    print('(%d,%d)  A1=%.5f  x1=%.5f  cond on [0,x1]: %s  x1<=A1: %s' % (a, c, float(A1), float(lo), grid, lo <= A1))
    return grid and lo <= A1

if __name__ == '__main__':
    args = list(map(int, sys.argv[1:]))
    pairs = list(zip(args[::2], args[1::2])) or [(31, 3), (61, 3), (41, 4), (43, 5), (43, 6), (61, 7), (201, 3)]
    print('all ok', all([run(a, c) for a, c in pairs]))
