"""(H1) by the ledger: compare the Lean lower bound (AxayPair.H1_integral) for a coloring that breaks (H1)
with the family value J_family (exact, cont_step_exact.J).  If (H1) fails at x0 >= 2 lam gamma and the self
classes carry red mass <= M up to x0, then with h = s(x0-2M)/(2c+s) the free-region cost gives
   J >= s^2 (x0 - 2M)^2 / (c (2c+s)^2)        (window [x0-h, x0] inside [1, lam]).
Printed: the bound at x0 = 2 lam gamma for M = 1 and for M = lam/4, the ratio to J_family, and x0 - h.
Usage: h1_cost_bound_check.py a c [a c ...]   Prepared with an AI Assistant."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from pairfam_formula import family
from cont_step_exact import J, family_cols
args=list(map(int,sys.argv[1:]))
for a0,c0 in zip(args[0::2],args[1::2]):
    prm,_=family(a0,c0); prm=[F(x) for x in prm]
    Jf=J(a0,c0,family_cols(a0,c0,prm))
    a,c=F(a0),F(c0); s=F(2 if c0%2==0 else 1); lam=a/c
    B0,A0=prm[0],prm[1]; g=B0-(B0-A0)/a; x0=2*lam*g
    out=[]
    for M in (F(1),lam/4):
        h=s*(x0-2*M)/(2*c+s); bound=s*s*(x0-2*M)**2/(c*(2*c+s)**2)
        if not (x0-2*M>0 and x0-h>=1): out.append(f"M={float(M):.3f}: not applicable (lam too small)"); continue
        out.append(f"M={float(M):.3f}: bound {float(bound):.4e} = {float(bound/Jf):.1f} x J_family (x0-h={float(x0-h):.2f})")
    print(f"(a,c)=({a0},{c0}) lam={float(lam):.3f} gamma={float(g):.5f} J_family={float(Jf):.4e} | "+" | ".join(out),flush=True)
