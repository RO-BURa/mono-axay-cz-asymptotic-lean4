# Prepared with an AI Assistant.
# Family check of AxayCZ/ThetaEta.prop128_self_eta (same setting as prop128_self_check.py):
# the z functional with the actual pair-class colours,
#   J_all = J_self(theta mu_self + (1 - theta) eta),
# against S_K + C(eta) + G, where C(eta) is the exact coupling sum_k int_0^1 red_k(lam w) Pbar(w)
# (k over the pair classes) and G is the front gain sum_k int_0^{gamma/8} red_k(lam w) 2 beta(w)
# (Pbar replaced by w on the front, beta = w - Q).  Also checks the exact split
#   J_all = J_self(theta mu_self) + C(eta).  Exact rationals.
import sys; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as F
from cont_step_exact import rsteps, conv_int, family_cols
from pairfam_formula import family

def Qf(st, x):  # int_0^x of a step function
    return sum(v * (min(x, I[1]) - I[0]) for I, v in st if I[0] < x)

def int_beta(st, u, v):  # int_u^v (w - Q(w)) dw, exact (Q piecewise linear)
    pts = sorted(set([u, v] + [x for I, _ in st for x in I if u < x < v]))
    tot = F(0)
    for p, q in zip(pts, pts[1:]):
        fp, fq = p - Qf(st, p), q - Qf(st, q)
        tot += (fp + fq) * (q - p) / 2
    return tot

ok = True
for a0, c0 in [(41, 3), (61, 3), (41, 5), (41, 4), (81, 4)]:
    prm, r = family(a0, c0); cols = family_cols(a0, c0, prm)
    a, c = F(a0), F(c0); ci = c0; lam, w = a / c, 1 / a; neg = [(-j) % ci for j in range(ci)]
    R = [rsteps(mu, q, w, lam) for mu, q in cols]; B = [[(I, 1 - v) for I, v in rr] for rr in R]
    Sc = [j for j in range(ci) if neg[j] == j]; s = len(Sc)
    def tot(D, u, v): return sum(conv_int(D[j], D[j], u, v) for j in Sc) / c
    def J_for(mus):
        out = F(0)
        for mu in mus:
            cuts = sorted(set([F(0), F(1)] + [min(F(1), x / lam) for s_ in mu for x in s_[:2]]))
            for u, v in zip(cuts, cuts[1:]):
                if v <= u: continue
                mid = (u + v) / 2 * lam; red = F([s_[2] for s_ in mu if s_[0] <= mid < s_[1]][0])
                out += red * tot(R, u, v) / c / c + (1 - red) * tot(B, u, v) / c / c
        return out
    blue = [(F(0), lam, 0)]
    J_self = J_for([cols[k][0] if k in Sc else blue for k in range(ci)])
    J_all = J_for([cols[k][0] for k in range(ci)])
    B0, A0 = prm[0], prm[1]; g = B0 - (B0 - A0) / a
    th = F(s) / c; K = 2 * a / c ** 2
    head = s * c * g ** 2 / (2 * a ** 2 + s * c * (a - 1))
    S_K = F(s) / c ** 2 * (head + th * K * (1 - 2 * g) ** 2 / (2 * (K + th)))
    # coupling and front gain over the pair classes
    Cc, G = F(0), F(0)
    x0 = g / 8
    for k in range(ci):
        if k in Sc: continue
        mu = cols[k][0]
        cuts = sorted(set([F(0), F(1), x0] + [min(F(1), x / lam) for s_ in mu for x in s_[:2]]))
        for u, v in zip(cuts, cuts[1:]):
            if v <= u: continue
            mid = (u + v) / 2 * lam; red = F([s_[2] for s_ in mu if s_[0] <= mid < s_[1]][0])
            if red == 0: continue
            Cc += red * (tot(R, u, v) - tot(B, u, v)) / c / c
            if v <= x0:
                G += red * sum(2 * int_beta(R[j], u, v) for j in Sc) / c / c / c
    split_ok = (J_all == J_self + Cc)
    bound = S_K + Cc + G
    ok &= split_ok and bound <= J_all
    print(a0, c0, 's=%d split=%s J_all=%.5e S_K+C+G=%.5e ratio=%.4f  C=%.3e G=%.3e' % (
        s, split_ok, float(J_all), float(bound), float(bound / J_all), float(Cc), float(G)))
print('ok', ok)
