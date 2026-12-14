"""Continuum functional for a x + a y = c z (gcd(a,c)=1) in the regime lam = a/c > 1.

Positions: summand x at xi = lam^2 x / n in [0, lam]; a sum omega = xi + eta in [0, lam];
the sum's z = a(x+y)/c sits at position lam*omega, so it is itself a summand (coupled) iff omega <= 1.
Colour data: for each residue class j mod c, mu_j = red density of the multiples of a, q_j = that of
the other numbers; r_j = w mu_j + (1 - w) q_j with w = 1/a.  rho = red density of free sums (omega > 1).
    RR(omega) = (1/c) sum_j (r_j * r_{-j})(omega),  BB likewise with 1 - r,
    cc(omega) = mean_j mu_j(lam*omega) (omega <= 1),  rho(omega) (omega > 1),
    J = (1/c) int_0^lam [cc RR + (1 - cc) BB] d omega,
and the number of monochromatic ordered solutions is about (n/lam^2)^2 * J = n^2 J c^4 / a^4.
For c = 1 this is the paper's J with real a.  We minimise J numerically on a grid by projected
gradient descent with restarts (a guess, not a proof)."""
import numpy as np
from scipy.signal import fftconvolve

class Model:
    def __init__(self, a, c, N=1500):
        self.a, self.c, self.lam, self.w = a, c, a / c, 1.0 / a
        self.N = N; self.h = self.lam / N
        self.xi = (np.arange(N) + 0.5) * self.h
        self.neg = [(-j) % c for j in range(c)]
        self.coupled = self.xi <= 1.0           # omega grid = same grid
        # index of lam*omega for coupled omegas (position of z in the summand grid)
        self.zidx = np.minimum((self.lam * self.xi / self.h).astype(int), N - 1)

    def conv(self, f, g):
        return fftconvolve(f, g)[:self.N] * self.h

    def J(self, mu, q, rho=None, grad=False):
        c, w, h, N = self.c, self.w, self.h, self.N
        r = w * mu + (1 - w) * q
        b = 1 - r
        RR = sum(self.conv(r[j], r[self.neg[j]]) for j in range(c)) / c
        BB = sum(self.conv(b[j], b[self.neg[j]]) for j in range(c)) / c
        D = RR - BB
        ccz = mu.mean(axis=0)[self.zidx]
        cc = np.where(self.coupled, ccz, 0.0)
        if rho is None:
            rho = (D < BB * 0 + 0).astype(float)   # free sums: red iff RR < BB
            rho = (D < 0).astype(float)
        cc = np.where(self.coupled, ccz, rho)
        cost = BB + cc * D
        val = cost.sum() * h / c
        if not grad: return val
        # gradients
        cumcc_rev = np.cumsum(cc[::-1])[::-1] * h          # int_xi^lam cc
        Bc = np.cumsum(b, axis=1) * h                      # B_i(t)
        gr = np.zeros_like(r)
        for j in range(c):
            Bm = Bc[self.neg[j]]
            Brev = Bm[::-1]                                # B_{-j}(lam - xi)
            gr[j] = (-2.0 / c) * Brev + (2.0 / c) * cumcc_rev
        gr /= c
        gmu = w * gr
        gq = (1 - w) * gr
        # coupling term through cc: d/dmu_j(zeta) = (1/c) * (1/c) * (1/lam) * D(zeta/lam)
        Dz = np.interp(self.xi / self.lam, self.xi, D)
        gmu += (1.0 / c) * (1.0 / c) * (1.0 / self.lam) * Dz[None, :] / 1.0
        return val, gmu * h, gq * h, rho

def optimise(m, mu, q, iters=3000, step=None, seed=0):
    rng = np.random.default_rng(seed)
    best = (np.inf, None, None)
    st = step if step else 50.0 / m.h
    for it in range(iters):
        val, gmu, gq, rho = m.J(mu, q, grad=True)
        if val < best[0]: best = (val, mu.copy(), q.copy())
        nm, nq = np.clip(mu - st * gmu, 0, 1), np.clip(q - st * gq, 0, 1)
        if m.J(nm, nq) <= val: mu, q = nm, nq; st *= 1.1
        else: st *= 0.5
        if st < 1e-9: break
    return best

def threshold_start(m, B=0.5, A=0.5):
    mu = np.tile((m.xi < A).astype(float), (m.c, 1))
    q = np.tile((m.xi < B).astype(float), (m.c, 1))
    return mu, q

if __name__ == "__main__":
    import sys
    a, c = int(sys.argv[1]), int(sys.argv[2])
    m = Model(a, c, N=int(sys.argv[3]) if len(sys.argv) > 3 else 1500)
    mu, q = threshold_start(m)
    v0 = m.J(mu, q)
    print("threshold start: 8 lam^2 J * c =", 8 * m.lam ** 2 * v0 * c)
    val, mu, q = optimise(m, mu, q)
    print("optimised: 8 lam^2 J * c =", 8 * m.lam ** 2 * val * c, " n^2/M =", a ** 4 / (val * c ** 4))
