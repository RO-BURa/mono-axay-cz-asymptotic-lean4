# Prepared with an AI Assistant.
# Family check for the (S1) step with a pointwise weight (AxayCZ/CleanGSelf.disc_s1Gf).
# g(w) = min(g1*w, kap) with g1 = sup(-G/w), kap = sup(-G) over [0,1] (exact, G piecewise linear);
# the step is safe where 2*Brk(x) + g(x/Lam) <= 0.  Reports the first failing x, the end window
# Lam - x_fail against kap/2, and the J- red mass that lies in that end window.
import sys; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as F
from cont_step_exact import family_cols
from pairfam_formula import family
def seg(st, u, v): return sum(F(val) * max(F(0), min(x1, v) - max(x0, u)) for x0, x1, val in st)
ok_all = True
for a, c in [(31,3),(61,3),(41,4),(43,5),(43,6),(61,7),(201,3),(401,5)]:
    prm, _ = family(a, c); lam = F(a, c); w = F(1, a); cols = family_cols(a, c, prm)
    Q = lambda j, v: w*seg(cols[j][0], 0, v) + (1-w)*seg(cols[j][1], 0, v)
    nu = lambda u, v: sum(seg(mu, lam*u, lam*v) for mu, q in cols) / (c*lam)
    G = lambda om: sum(2*Q(i, om) - om for i in range(c))
    bps = sorted({F(0), F(1)} | {p for st in cols for part in st for (x0, x1, _) in part for p in (F(x0), F(x1)) if 0 <= p <= 1})
    kap = max(F(0), max(-G(p) for p in bps))
    g1 = max(F(0), max(-G(p) / p for p in bps if p > 0))
    g = lambda om: min(g1 * om, kap)
    # check G >= -g at breakpoints and midpoints (G, g piecewise linear between breakpoints of both)
    extra = [kap / g1] if g1 > 0 else []
    pts = sorted(set(bps + [e for e in extra if 0 <= e <= 1]))
    chk = all(G(p) >= -g(p) for p in pts) and all(G((p+q)/2) >= -g((p+q)/2) for p, q in zip(pts, pts[1:]))
    jm = next(j for j in range(c) if 2*j > c); jp = c - jm
    def brk(x):
        zb = (1 - x) - nu(x, F(1)) if x < 1 else F(0)
        return zb - Q(jp, lam - x)
    N = 400
    bad = [F(k, N)*lam for k in range(0, N+1) if 2*brk(F(k, N)*lam) + g(F(k, N)) > 0]
    xf = min(bad) if bad else lam
    win = lam - xf
    redwin = w*seg(cols[jm][0], xf, lam) + (1-w)*seg(cols[jm][1], xf, lam)
    # end window exactly: for x >= 1, 2Brk + g = -2Q(J+, Lam - x) + g(x/Lam); J+ red on
    # [0, kap/2] means Q(J+, t) = t there; Q is increasing, so the condition holds on [1, Lam - kap/2].
    jpred = Q(jp, kap/2) == kap/2
    redend = w*seg(cols[jm][0], lam - kap/2, lam) + (1-w)*seg(cols[jm][1], lam - kap/2, lam)
    ok = chk and jpred and win <= kap / 2 + lam / N
    ok_all &= ok
    print('(%d,%d) Lam=%.2f g1=%.3f kap=%.4f  G>=-g %s  first fail x=%.3f  window=%.4f  kap/2=%.4f  J- red in window=%.2e  (c/a^2=%.2e) J+ red %s, J- red in [Lam-kap/2,Lam] %.2e  ok=%s' % (
        a, c, float(lam), float(g1), float(kap), chk, float(xf), float(win), float(kap/2), float(redwin), c/a**2, jpred, float(redend), ok))
print('all ok', ok_all)
