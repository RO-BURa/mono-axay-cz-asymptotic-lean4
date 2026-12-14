# Prepared with an AI Assistant.
# Family check of the hypotheses of AxayCZ/ThetaAsm.prop128_two (odd c, s = 1, self class 0,
# mu0 = mu1, q0 = q1): the Case-A bound delta = 1/2 - gamma <= c gamma/(4a), and the outer-pair
# condition RRe(r, Y, w) <= BBe(r, Y, w) for w in [2 L gamma, L], Y = L/2, sampled at 400 points
# (exact rationals at each point; a sample, not a proof).  RRe(r, Y, w) = int_0^{w-Y} r(x) r(w-x) dx.
import sys; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as F
from cont_step_exact import family_cols
from pairfam_formula import family

def seg(st, u, v): return sum(F(val) * max(F(0), min(x1, v) - max(x0, u)) for x0, x1, val in st)

def stepval(st, x):
    for x0, x1, val in st:
        if x0 <= x < x1: return F(val)
    return F(0)

def conv_head(rfun, bps, w, Y):
    # int_0^{w-Y} r(x) r(w-x) dx for a step function r with breakpoints bps
    top = w - Y
    if top <= 0: return F(0)
    pts = {F(0), top}
    for b in bps:
        if 0 < b < top: pts.add(b)
        if 0 < w - b < top: pts.add(w - b)
    pts = sorted(pts)
    tot = F(0)
    for u, v in zip(pts, pts[1:]):
        m = (u + v) / 2
        tot += rfun(m) * rfun(w - m) * (v - u)
    return tot

allok = True
for a, c in [(31, 3), (61, 3), (201, 3), (43, 5), (401, 5), (61, 7)]:
    s = 1
    prm, _ = family(a, c); w_ = F(1, a); L = F(a, c); cols = family_cols(a, c, prm)
    mu, q = cols[0]
    Q = lambda v: w_ * seg(mu, 0, v) + (1 - w_) * seg(q, 0, v)
    lo, hi = F(2, 5), F(3, 5)
    flo = Q(2 * lo) - lo
    for _ in range(100):
        mid = (lo + hi) / 2
        if (Q(2 * mid) - mid > 0) == (flo > 0): lo = mid
        else: hi = mid
    g = lo
    dok = (F(1, 2) - g) <= F(c) * g / (4 * a)
    r = lambda x: w_ * stepval(mu, x) + (1 - w_) * stepval(q, x)
    b = lambda x: 1 - r(x)
    bps = sorted({F(x0) for x0, _, _ in mu} | {F(x1) for _, x1, _ in mu}
                 | {F(x0) for x0, _, _ in q} | {F(x1) for _, x1, _ in q})
    Y = L / 2; lo_w = 2 * L * g; n = 400
    worst = None; extok = True
    for k in range(n + 1):
        wv = lo_w + (L - lo_w) * k / n
        rr = conv_head(r, bps, wv, Y); bb = conv_head(b, bps, wv, Y)
        if rr > bb: extok = False
        d = bb - rr
        if worst is None or d < worst: worst = d
    allok &= dok and extok
    print('(%d,%d) gamma=%.6f delta=%.3e c*gamma/(4a)=%.3e delta_ok=%s ext_ok(400 pts)=%s min(BBe-RRe)=%.3e' % (
        a, c, float(g), float(F(1, 2) - g), float(F(c) * g / (4 * a)), dok, extok, float(worst)))
print('ok', allok)
