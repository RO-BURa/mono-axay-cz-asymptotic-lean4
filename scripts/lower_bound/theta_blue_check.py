# Prepared with an AI Assistant.
# Exact-arithmetic comparison of the blue term of Proposition 12.8'' (section 23.2, with
# lambda = a/c) against the Lean-certified blue term of ThetaBlue.H5θ (K = 2L^2/a, L = a/c).
# Case A: delta = 1/2 - gamma <= s*c*gamma/(2a); we take the largest such delta.
from fractions import Fraction as F

def row(a, c, s):
    a, c, s = F(a), F(c), F(s)
    th = s / c
    lam = a / c
    K = 2 * lam ** 2 / a          # = 2a/c^2
    gam = F(1, 2) / (1 + s * c / (2 * a))   # solves delta = s c gamma/(2a)
    d = 1 - 2 * gam
    head = s * c * gam ** 2 / (2 * a ** 2 + s * c * (a - 1))
    bl_lam = th * lam * d ** 2 / (2 * (lam + 1))
    bl_K = th * K * d ** 2 / (2 * (K + th))
    return K, gam, head, bl_lam, bl_K

# Exact identity: blue(K) = blue(lambda) * (1 + c/a) / (1 + s c/(2a)).
# So blue(K) >= blue(lambda) when s <= 2, and blue(K) >= blue(lambda) * (1 - (s-2)c/(2a)) otherwise:
# a relative O(s c/a) change of an O(1/a^2) term, i.e. third order.
print("a c s | K | head | blue(lambda) | blue(K) | (blue(lambda)-blue(K))/head")
ok = True
for a, c, s in [(61, 3, 1), (201, 3, 1), (1001, 3, 1), (401, 5, 1), (401, 5, 2),
                (2001, 7, 3), (60, 2, 2), (10**6, 3, 1)]:
    K, gam, head, bl, bk = row(a, c, s)
    rel = (bl - bk) / head
    print(a, c, s, "|", float(K), "|", f"{float(head):.6e}", "|", f"{float(bl):.6e}", "|",
          f"{float(bk):.6e}", "|", f"{float(rel):.3e}")
    A, C, S = F(a), F(c), F(s)
    ok &= (bk == bl * (1 + C / A) / (1 + S * C / (2 * A)))
    if s <= 2:
        ok &= (bk >= bl)
    else:
        ok &= (bk >= bl * (1 - (S - 2) * C / (2 * A)))
    if c == 2 and s == 2:
        ok &= (bl == bk)          # c = 2: K = lambda, theta = 1, identical
print("ok", ok)
