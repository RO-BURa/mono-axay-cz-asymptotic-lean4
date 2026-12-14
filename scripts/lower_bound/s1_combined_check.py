"""Family numbers for the combined (S1) condition of CleanJPFront (exact fractions).
Two free fills of the J+ partner s of the J- class r = r_{j0} on the front [0, 1]:
  * multiples included, on [0, X], X = (1 - tau0)/(1 + c/(2 Lam)), tau0 = Q r(Lam) + int_0^1 nu
    (CleanJPFront.disc_jp_front);
  * non-multiples on [4/5, 1 - tau], tau = Q r(Lam) + int_{4/5}^1 nu, where Brk >= (1 - x) - tau >= 0
    (CleanJPQuad.brk_ge_front, CleanFarFill.disc_far_fill); [0, 4/5] is red already (section 39).
Afterwards the partner's blue mass on [0, 1] is at most w (1 - X) + (1 - w) tau, so
    eps' <= eps_bound = w (1 - X) + (1 - w) tau + Q r(Lam),
while the front margin is at least X/a (CleanJPFront.disc_front_margin, continuum form).
The (S1) step is then safe on the whole front [0, 1] when eps_bound + R <= X/a (s1_win_of_margin);
in the family R = 0.  Prints eps_bound, X/a and their ratio.
Usage: a c [a c ...]   (default: eight pairs)
Prepared with an AI Assistant."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import family_cols
from pairfam_formula import family

def seg(st, u, v):
    return sum(F(val) * max(F(0), min(x1, v) - max(x0, u)) for x0, x1, val in st)

def run(a, c):
    prm, _ = family(a, c); lam = F(a, c); w = F(1, a); cols = family_cols(a, c, prm)
    nu = lambda u, v: sum(seg(mu, lam * u, lam * v) for mu, q in cols) / (c * lam)
    jm = next(j for j in range(c) if 2 * j > c)
    Qr = w * seg(cols[jm][0], 0, lam) + (1 - w) * seg(cols[jm][1], 0, lam)
    t0 = Qr + nu(F(0), F(1)); X = (1 - t0) / (1 + F(c) / (2 * lam))
    t = Qr + nu(F(4, 5), F(1))
    eps = w * (1 - X) + (1 - w) * t + Qr
    marg = X / a
    print('(%d,%d)  Qr=%.2e  int_{4/5}^1 nu=%.5f  X=%.4f  eps_bound=%.5f  X/a=%.5f  ratio=%.3f'
          % (a, c, float(Qr), float(nu(F(4, 5), F(1))), float(X), float(eps), float(marg), float(eps / marg)))
    return eps < marg

if __name__ == '__main__':
    args = list(map(int, sys.argv[1:]))
    pairs = list(zip(args[::2], args[1::2])) or [(31, 3), (61, 3), (41, 4), (43, 5), (43, 6), (61, 7), (201, 3), (401, 5)]
    print('all ok', all([run(a, c) for a, c in pairs]))
