"""Family numbers for CleanJPQuad / CleanS1W (exact fractions).
 cc(omega) = (1/c) sum_i mu_i(Lam omega)  (z colour on [0, 1]),  r_- = w mu_- + (1 - w) q_- (J- density).
Prints  M0 = int_0^1 cc (the (S1) margin at x = 0),  int_0^y cc and int_y^1 cc for y = 4/5,
Qm = int_0^Lam r_- (J- red mass), tau_y = Qm + int_y^1 cc (jp_front_quad), w = 1/a, and the check
int_0^y cc > int_y^1 cc + 2 Qm + w  (then J+ front blue mass in [y, 1] that would open the (S1) front
already exceeds 2 tau_y, and is paid quadratically).
Usage: a c [a c ...]
Prepared with an AI Assistant."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import family_cols
from pairfam_formula import family

def seg(st, u, v):
    return sum(F(val) * max(F(0), min(x1, v) - max(x0, u)) for x0, x1, val in st)

def run(a, c, y=F(4, 5)):
    prm, _ = family(a, c); lam = F(a, c); w = F(1, a); cols = family_cols(a, c, prm)
    cc = lambda u, v: sum(seg(mu, lam * u, lam * v) for mu, q in cols) / (c * lam)
    jm = next(j for j in range(c) if 2 * j > c); mu, q = cols[jm]
    Qm = w * seg(mu, F(0), lam) + (1 - w) * seg(q, F(0), lam)
    M0, Mf, Me = cc(F(0), F(1)), cc(F(0), y), cc(y, F(1)); tau = Qm + Me
    print('(%d,%d) Lam=%.3f  int_0^1 cc=%.5f (1/(2Lam)=%.5f)  int_0^y cc=%.5f  int_y^1 cc=%.5f  Qm=%.2e  tau_y=%.5f  w=%.4f  check %s (%.5f > %.5f)'
          % (a, c, float(lam), float(M0), float(1 / (2 * lam)), float(Mf), float(Me), float(Qm), float(tau), float(w),
             Mf > Me + 2 * Qm + w, float(Mf), float(Me + 2 * Qm + w)))

args = list(map(int, sys.argv[1:]))
for i in range(0, len(args), 2): run(args[i], args[i + 1])
