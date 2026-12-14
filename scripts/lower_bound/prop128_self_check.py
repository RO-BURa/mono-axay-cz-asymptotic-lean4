# Prepared with an AI Assistant.
# Family check of the conclusion of AxayCZ/ThetaSelf.prop128_self (same setting as
# self_theta_bound_check.py, part 2): J_self(theta mu_self) on the z region against
#   S_K(gamma) = (s/c^2) [ s c gamma^2/(2 a^2 + s c (a - 1)) + theta K (1 - 2 gamma)^2/(2 (K + theta)) ],
# K = 2a/c^2 (the Lean-certified blue term), beside the earlier S with lam = a/c.  Exact rationals.
import sys; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as F
from cont_step_exact import rsteps, conv_int, family_cols
from pairfam_formula import family
ok = True
for a0, c0 in [(41, 3), (61, 3), (41, 5), (41, 4), (81, 4)]:
    prm, r = family(a0, c0); cols = family_cols(a0, c0, prm)
    a, c = F(a0), F(c0); ci = c0; lam, w = a / c, 1 / a; neg = [(-j) % ci for j in range(ci)]
    R = [rsteps(mu, q, w, lam) for mu, q in cols]; B = [[(I, 1 - v) for I, v in rr] for rr in R]
    Sc = [j for j in range(ci) if neg[j] == j]; s = len(Sc)
    def tot(D, u, v): return sum(conv_int(D[j], D[j], u, v) for j in Sc) / c
    part = F(0)
    for k in range(ci):
        mu = cols[k][0] if k in Sc else [(F(0), lam, 0)]
        cuts = sorted(set([F(0), F(1)] + [min(F(1), x / lam) for s_ in mu for x in s_[:2]]))
        for u, v in zip(cuts, cuts[1:]):
            if v <= u: continue
            mid = (u + v) / 2 * lam; red = F([s_[2] for s_ in mu if s_[0] <= mid < s_[1]][0])
            part += red * tot(R, u, v) / c / c + (1 - red) * tot(B, u, v) / c / c
    B0, A0 = prm[0], prm[1]; g = B0 - (B0 - A0) / a
    th = F(s) / c; K = 2 * a / c ** 2
    head = s * c * g ** 2 / (2 * a ** 2 + s * c * (a - 1))
    S_lam = F(s) / c ** 2 * (head + th * lam * (1 - 2 * g) ** 2 / (2 * (lam + 1)))
    S_K = F(s) / c ** 2 * (head + th * K * (1 - 2 * g) ** 2 / (2 * (K + th)))
    ok &= S_K <= part
    print(a0, c0, 's=%d J_self(theta mu)=%.5e  S_lam=%.5e  S_K=%.5e  S_K/J=%.4f' % (
        s, float(part), float(S_lam), float(S_K), float(S_K / part)))
print('ok', ok)
