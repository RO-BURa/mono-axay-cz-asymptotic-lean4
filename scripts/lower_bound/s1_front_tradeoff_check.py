"""Is the thin (S1) front [0, 2 eps) ever a way to beat the family?  Ten-parameter step colourings:
self class mu red on [0, A0] and [Lam-T0, Lam], q red on [0, B0];  J+ classes mu red on [0, A1] and
[Lam-T1, Lam], q red on [0, t] and [Lam-U, Lam];  J- classes mu red on [0, W] and [Lam-T2, Lam], q red on
[0, V].  The family is t = Lam, U = V = W = 0.  Cost ratio from cont_step_exact.ratio (exact fractions,
free-part branch roots in floating point).
 grid:    J+ blue on [1 - delta, Lam] (the degenerate direction pushed past 1) together with J- multiples
          red on [0, W] (the (S1) front), difference to the family ratio;
 descent: coordinate descent in all ten parameters from the degenerate point t = t0, steps 1e-2 .. 1e-5.
Usage: grid a c [a c ...] | descent a c t0 [a c t0 ...]
Prepared with an AI Assistant."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from pairfam_formula import family
from cont_step_exact import ratio

def cols_of(a, c, p):
    lam = F(a, c); B0, A0, T0, A1, T1, T2, t, U, V, W = p; out = []
    for j in range(c):
        if (2 * j) % c == 0: mu = [(F(0), A0, 1), (A0, lam - T0, 0), (lam - T0, lam, 1)]; q = [(F(0), B0, 1), (B0, lam, 0)]
        elif 2 * j < c: mu = [(F(0), A1, 1), (A1, lam - T1, 0), (lam - T1, lam, 1)]; q = [(F(0), t, 1), (t, lam - U, 0), (lam - U, lam, 1)]
        else: mu = [(F(0), W, 1), (W, lam - T2, 0), (lam - T2, lam, 1)]; q = [(F(0), V, 1), (V, lam, 0)]
        out.append(([s for s in mu if s[1] > s[0]], [s for s in q if s[1] > s[0]]))
    return out

def ok(a, c, p):
    lam = F(a, c); B0, A0, T0, A1, T1, T2, t, U, V, W = p
    return all(0 <= x for x in p) and A0 + T0 <= lam and A1 + T1 <= lam and W + T2 <= lam and B0 <= lam and t + U <= lam and V <= lam

def fam_ratio(a, c):
    prm, _ = family(a, c)
    return prm, ratio(a, c, cols_of(a, c, list(prm) + [F(a, c), F(0), F(0), F(0)]))

def grid(a, c):
    prm, fam = fam_ratio(a, c); best = None
    Ws = ['0', '0.001', '0.003', '0.01', '0.03', '0.1']
    print('(%d,%d) rows delta, columns W =' % (a, c), ' '.join(Ws))
    for d in ['0', '0.001', '0.003', '0.01', '0.03']:
        row = []
        for W in Ws:
            v = ratio(a, c, cols_of(a, c, list(prm) + [1 - F(d), F(0), F(0), F(W)])) - fam
            row.append('%.2e' % float(v))
            if best is None or v < best[0]: best = (v, d, W)
        print('  delta %-6s' % d, ' '.join(row))
    print('  min difference %.3e at delta=%s, W=%s' % (float(best[0]), best[1], best[2]))

def descent(a, c, t0):
    prm, fam = fam_ratio(a, c)
    p = list(prm) + [F(t0), F(0), F(0), F(0)]; cur = ratio(a, c, cols_of(a, c, p))
    for step in [F(1, 100), F(1, 1000), F(1, 10000), F(1, 100000)]:
        imp = True
        while imp:
            imp = False
            for i in range(10):
                for sg in (1, -1):
                    q = p[:]; q[i] = q[i] + sg * step
                    if not ok(a, c, q): continue
                    v = ratio(a, c, cols_of(a, c, q))
                    if v < cur - F(1, 10**12): p, cur, imp = q, v, True
    print('(%d,%d) start t=%s  end ratio %.10f  family %.10f  difference %.3e' % (a, c, t0, float(cur), float(fam), float(cur - fam)))

if __name__ == '__main__':
    mode, args = sys.argv[1], sys.argv[2:]
    if mode == 'grid':
        for i in range(0, len(args), 2): grid(int(args[i]), int(args[i + 1]))
    else:
        for i in range(0, len(args), 3): descent(int(args[i]), int(args[i + 1]), F(args[i + 2]))
