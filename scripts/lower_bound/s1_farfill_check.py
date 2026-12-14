"""Family numbers for CleanFarFill (exact fractions).
After the far fill (CleanFarFill.brk_after_fill) the (S1) bracket of the J- class r at front x in [0, 1] is
    Brk(nu, s, Lam, x) <= eps' - x - int_x^1 nu + R(x),
    eps' = int_0^1 (1 - s) + Q r(Lam)            (partner blue mass on [0, 1] + red mass of r),
    R(x) = int_1^{y0} (1 - s - nu)  (+ the blue z-mass on [Lam - x, Lam] when the fill reaches Lam - x),
so (S1) holds at x whenever 2(eps' + R(x) - x - int_x^1 nu) + (c/Lam) x <= 0.  This script prints, for the
family (where the fill is empty and y0 = 1 is admissible, so R = 0):
    eps', the front margin  m* = min_{0<=x<=1} [ x (1 - c/(2 Lam)) + int_x^1 nu ]  (exact, breakpoints),
    and the old eps of CleanS1W for comparison (partner blue on [0, 1] + blue free z = same first term, B_z = 0).
The (S1) step is then safe on the whole front [0, 1] iff eps' < m*.
Usage: a c [a c ...]
Prepared with an AI Assistant."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import family_cols
from pairfam_formula import family

def seg(st, u, v):
    return sum(F(val) * max(F(0), min(x1, v) - max(x0, u)) for x0, x1, val in st)

def run(a, c):
    prm, _ = family(a, c); lam = F(a, c); w = F(1, a); cols = family_cols(a, c, prm)
    nu = lambda u, v: sum(seg(mu, lam * u, lam * v) for mu, q in cols) / (c * lam)   # int_u^v nu
    jm = next(j for j in range(c) if 2 * j > c); jp = c - jm
    rD = lambda j, u, v: w * seg(cols[j][0], u, v) + (1 - w) * seg(cols[j][1], u, v)
    blue_s01 = 1 - rD(jp, F(0), F(1)); Qr = rD(jm, F(0), lam)
    eps = blue_s01 + Qr
    pts = {F(0), F(1)}
    for mu, q in cols:
        for x0, x1, v in mu:
            for b in (x0 / lam, x1 / lam):
                if 0 <= b <= 1: pts.add(b)
    k = 1 - F(c) / (2 * lam)
    mx = min((x * k + nu(x, F(1)), x) for x in pts)
    print('(%d,%d) Lam=%.3f  eps\'=%.5f (partner blue on [0,1] %.5f, red mass of J- %.2e)  front margin m*=%.5f at x=%.4f  int_0^1 nu=%.5f  ok %s  ratio eps\'/m*=%.3f'
          % (a, c, float(lam), float(eps), float(blue_s01), float(Qr), float(mx[0]), float(mx[1]),
             float(nu(F(0), F(1))), eps < mx[0], float(eps / mx[0])))

args = list(map(int, sys.argv[1:]))
for i in range(0, len(args), 2): run(args[i], args[i + 1])
