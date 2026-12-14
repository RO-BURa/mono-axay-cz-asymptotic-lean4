# Prepared with an AI Assistant.
# Family check of the hypotheses of AxayCZ/ThetaCoef.prop128_core (odd c, s = 1, self class 0):
# balance point gamma (Q(2 gamma) = gamma), beta = gamma - Q(gamma) against s c gamma/(2a(2+s)),
# hY, hg, and the size conditions a >= max(24, 12c, 2s(c+4)).  Exact rationals, bisection to 1e-30.
import sys; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as F
from cont_step_exact import family_cols
from pairfam_formula import family
def seg(st, u, v): return sum(F(val) * max(F(0), min(x1, v) - max(x0, u)) for x0, x1, val in st)
for a, c in [(31,3),(61,3),(201,3),(43,5),(401,5),(61,7),(1001,3)]:
    s = 1
    prm, _ = family(a, c); w = F(1, a); L = F(a, c); cols = family_cols(a, c, prm)
    mu, q = cols[0]
    Q = lambda v: w*seg(mu, 0, v) + (1-w)*seg(q, 0, v)
    lo, hi = F(2, 5), F(3, 5)
    flo = Q(2*lo) - lo
    for _ in range(100):
        mid = (lo + hi) / 2
        if (Q(2*mid) - mid > 0) == (flo > 0): lo = mid
        else: hi = mid
    g = lo
    beta = g - Q(g)
    bnd = F(s*c)*g / (2*a*(2+s))
    hY = 4*g + 2*(Q(L/2) - g) <= L/2
    hg = (1-w)*seg(q, 2*g, L/2) <= g/8
    size = a >= max(24, 12*c, 2*s*(c+4))
    print('(%d,%d) gamma=%.6f beta=%.3e bound=%.3e beta_ok=%s hY=%s hg=%s size=%s  head const sc g^2/(2a^2+sc(a-1))=%.4e' % (
        a, c, float(g), float(beta), float(bnd), beta <= bnd, hY, hg, size,
        float(s*c*g*g/(2*a*a + s*c*(a-1)))))
