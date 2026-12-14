"""Wide perturbations (windows up to 0.08, 30% at random places). (Even c version: gamma = balance point of the AVERAGE of the two self classes 0 and c/2.)
Random tests of the conjectured case-A inequality (for even c):
   ratio(colouring) >= F(gamma),  gamma = balance point of the averaged self classes,
F = the reduced family value of reduced_gamma.py (ratio units, Fg_even.pkl).  Step colourings are evaluated
exactly on [0, 1] (Fractions) and on the free part by exact piecewise-quadratic integration (cont_step_exact.py).
Perturbations: windows of width up to 0.08 near every breakpoint (shifted up to 0.05) or anywhere, value 0, 1/4, 1/2, 3/4 or 1, up to three at once,
on multiples (mu) or other numbers (q) of any class.  Usage: case_a_test.py a c trials seed"""
import sys, os, random, pickle
sys.path.insert(0, os.path.dirname(__file__))
from fractions import Fraction as F
import sympy as sp
from cont_step_exact import ratio, family_cols, rsteps
from pairfam_formula import family
Fg = pickle.load(open(os.path.join(os.path.dirname(__file__), 'Fg_even.pkl'), 'rb'))[0]
a_, c_ = sp.symbols('a c', positive=True); g_ = sp.Symbol('gamma')
def Fval(a, c, g): return Fg.subs({a_: a, c_: c, g_: sp.Rational(g.numerator, g.denominator)})
def gamma_self(a, c, cols):
    lam = F(a, c); r0 = rsteps(*cols[0], F(1, a), lam); r1 = rsteps(*cols[c // 2], F(1, a), lam)
    Q = lambda x: sum(v * (min(I[1], x) - I[0]) for I, v in r0 + r1 if x > I[0]) / 2
    lo, hi = F(0), lam / 2
    for _ in range(80):
        m = (lo + hi) / 2
        if Q(2 * m) - m > 0: lo = m
        else: hi = m
    return (lo + hi) / 2
def paint(st, x0, x1, v):
    new = []
    for s0, s1, val in st:
        if s1 <= x0 or s0 >= x1: new.append((s0, s1, val)); continue
        if s0 < x0: new.append((s0, x0, val))
        if s1 > x1: new.append((x1, s1, val))
    new.append((x0, x1, v)); return sorted(new)
if __name__ == "__main__":
    a, c, N, seed = map(int, sys.argv[1:5]); random.seed(seed)
    prm, r = family(a, c); lam = F(a, c); base = family_cols(a, c, prm)
    B0, A0, T0, A1, T1, T2 = prm
    keys = [B0, A0, A1, lam - T0, lam - T1, lam - T2, F(1), F(1, 2), 2 * B0, lam / 2]
    worst = None; nlow = 0
    for t in range(N):
        cols = [(list(m), list(q)) for m, q in base]; desc = []
        for _ in range(random.choice([1, 2, 3])):
            j = random.randrange(c); which = random.randrange(2)
            eps = F(random.randint(1, 800), 10000)
            x0 = max(F(0), min(lam - eps, (random.choice(keys) + F(random.randint(-500, 500), 10000) if random.random() < 0.7 else F(random.randint(0, int(10000*lam)), 10000))))
            v = random.choice([0, 1, F(1, 2), F(1, 4), F(3, 4)])
            if which == 0: cols[j] = (paint(cols[j][0], x0, x0 + eps, v), cols[j][1])
            else: cols[j] = (cols[j][0], paint(cols[j][1], x0, x0 + eps, v))
            desc.append(f'{"mq"[which]}{j}[{float(x0):.4f}+{float(eps):.4f}]={v}')
        g = gamma_self(a, c, cols)
        if g >= F(1, 2): continue
        nlow += 1
        d = float(ratio(a, c, cols) - Fval(a, c, g))
        if worst is None or d < worst[0]: worst = (d, desc, float(g))
    print(f'(a, c) = ({a}, {c}): {nlow} colourings with gamma < 1/2, min of ratio - F(gamma) = {worst[0]:.3e} at {worst[1]}')
