"""Six-threshold family (pairfam_symbolic_c) minimised over all thresholds at a fixed balance point
gamma of the self class (Q_0(2 gamma) = gamma, i.e. B0 - (B0 - A0)/a = gamma).
Result (J units, J = (1/c) int [cc RR + (1 - cc) BB]):  J(gamma) = X gamma^2 + Y (1 - 2 gamma)^2 + Z gamma (1 - 2 gamma),
with Z proportional to (c - s)(c + s) (zero for c = 1, 2).  Prints X, Y, Z, the thresholds and checks min = ratio*.
Usage: reduced_gamma.py odd|even   (odd: from the family value at (41, 3); even: at (41, 4))."""
import sys, os, sympy as sp
sys.path.insert(0, os.path.dirname(__file__))
import pairfam_symbolic_c as M
from pairfam_formula import family
a, c = M.a, M.c; P = M.P; B0, A0 = P[0], P[1]; g, L = sp.symbols('gamma L')
par = sys.argv[1] if len(sys.argv) > 1 else 'odd'
ns, (a0, c0) = (1, (41, 3)) if par == 'odd' else (2, (41, 4))
prm, _ = family(a0, c0)
R = sp.expand(8 * (a / c) ** 2 * c ** 3 * M.J_sym(ns, {a: a0, c: c0, **dict(zip(P, [float(x) for x in prm]))}) / (ns * (2 * c - ns)))
con = B0 - (B0 - A0) / a - g
S = sp.solve([sp.diff(R - L * con, x) for x in P] + [con], list(P) + [L], dict=True)[0]
Fr = sp.factor(sp.simplify(R.subs(S)))
Jg = sp.expand(ns * (2 * c - ns) / (8 * a ** 2 * c) * Fr)
q2, q1, q0 = [sp.factor(x) for x in sp.Poly(Jg, g).all_coeffs()]
Y = q0; Z = sp.factor(q1 + 4 * Y); X = sp.factor(q2 - 4 * Y + 2 * Z)
print('X =', X); print('Y =', Y); print('Z =', Z)
for k in P: print(k, '=', sp.factor(S[k]))
gs = sp.solve(sp.diff(Fr, g), g)[0]; mn = sp.factor(sp.simplify(Fr.subs(g, gs)))
for A, C in ([(41, 3), (43, 5), (101, 7)] if par == 'odd' else [(41, 4), (43, 6), (101, 8)]):
    print((A, C), 'min over gamma == ratio*:', sp.nsimplify(mn.subs({a: A, c: C})) == family(A, C)[1])
