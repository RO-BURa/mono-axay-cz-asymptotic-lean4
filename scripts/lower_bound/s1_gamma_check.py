"""Family numbers for CleanGPair (exact fractions).
G(omega) = RRall - BBall = sum_i (2 Q r_i(omega) - omega).  CleanGPair.disc_s1G is the (S1) step with the
z-colour weight gamma/Lam for any gamma >= 0 with G >= -gamma*omega on [0, 1]; CleanS1W used gamma = c,
and GallF_ge_unif gives gamma = 1 + (c - 1) b when every class pair (j, c - j) loses at most b*omega
(Q r_j + Q r_{c-j} >= omega - b*omega).  This script prints, for the family:
    gamma_fam = max_{omega in (0,1]} (-G(omega)/omega)  (100 grid points),
    b_pair    = max over pairs and grid points of (omega - Q r_j - Q r_{c-j})/omega,
    the first class position x (grid of 201 points on [0, Lam]) where the (S1) window
        2 Brk(nu, r_{c-j0}, Lam, x) + (gamma/Lam) x <= 0
    fails for the J- class j0, with gamma = c, 1 and gamma_fam (nu = family z-colour, = 1 on [1, Lam]),
    and the red mass of the J- class (multiples, non-multiples).
Usage: a c [a c ...]   (default: seven pairs)
Prepared with an AI Assistant."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import family_cols
from pairfam_formula import family

def seg(st, u, v):
    return sum(F(val) * max(F(0), min(x1, v) - max(x0, u)) for x0, x1, val in st)

def run(a, c):
    prm, _ = family(a, c); lam = F(a, c); w = F(1, a); cols = family_cols(a, c, prm)
    Q = lambda j, v: w * seg(cols[j][0], 0, v) + (1 - w) * seg(cols[j][1], 0, v)
    nu = lambda u, v: sum(seg(mu, lam * u, lam * v) for mu, q in cols) / (c * lam)
    jm = next(j for j in range(c) if 2 * j > c); jp = c - jm
    N = 100
    gam = max(-sum(2 * Q(i, F(k, N)) - F(k, N) for i in range(c)) / F(k, N) for k in range(1, N + 1))
    bp = max((F(k, N) - Q(j, F(k, N)) - Q((c - j) % c, F(k, N))) / F(k, N)
             for k in range(1, N + 1) for j in range(1, c))
    def brk(x):
        zb = (1 - x) - nu(x, F(1)) if x < 1 else F(0)
        return zb - Q(jp, lam - x)
    def first_fail(kap):
        bad = [F(k, 200) * lam for k in range(201) if 2 * brk(F(k, 200) * lam) + kap / lam * F(k, 200) * lam > 0]
        return float(min(bad)) if bad else None
    mr = w * seg(cols[jm][0], 0, lam); nr = (1 - w) * seg(cols[jm][1], 0, lam)
    print('(%d,%d) Lam=%.2f  gamma_fam=%.4f  b_pair=%.4f  first fail: gamma=c %.2f, gamma=1 %.2f, gamma_fam %.2f'
          '  2Lam/c=%.2f  J- red mass: multiples %.2e, others %.2e'
          % (a, c, float(lam), float(gam), float(bp), first_fail(F(c)), first_fail(F(1)), first_fail(gam),
             float(2 * lam / c), float(mr), float(nr)))

if __name__ == '__main__':
    args = list(map(int, sys.argv[1:]))
    pairs = list(zip(args[::2], args[1::2])) or [(31, 3), (61, 3), (41, 4), (43, 5), (43, 6), (61, 7), (201, 3)]
    for a, c in pairs:
        run(a, c)
