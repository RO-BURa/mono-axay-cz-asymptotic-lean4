"""First-order (KKT) check of the six-threshold family minimised at a fixed self-class balance point gamma.
For every class and both arrays (mu: multiples, q: other numbers) the exact first variation h(xi) of J is measured
(Richardson) on a grid of cells avoiding breakpoints; the gamma constraint enters through its multiplier L
(for even c it is shared by the two self classes, L/2 each). Margin = -h where the value is 1, h where it is 0 (should be >= 0).
Usage: kkt_fixed_gamma.py a c g1,g2,... ncell [p] [xmax]"""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
import sympy as sp
from fractions import Fraction as F
import pairfam_symbolic_c as M
from pairfam_formula import family
from cont_step_exact import J, family_cols
from case_a_test import paint
a0,c0=int(sys.argv[1]),int(sys.argv[2]); gams=[F(x) for x in sys.argv[3].split(',')]; ncell=int(sys.argv[4]) if len(sys.argv)>4 else 40; prof=len(sys.argv)>5 and sys.argv[5]=='p'; XMAX=F(sys.argv[6]) if len(sys.argv)>6 else F(10**6)
ns=2 if c0%2==0 else 1
prm,rs=family(a0,c0)
P=M.P; B0,A0=P[0],P[1]
Jn=sp.expand(M.J_sym(ns,{M.a:a0,M.c:c0,**dict(zip(P,[float(x) for x in prm]))}).subs({M.a:a0,M.c:c0}))
g,L=sp.symbols('g L')
con=B0-(B0-A0)/a0-g
S=sp.solve([sp.diff(Jn-L*con,x) for x in P]+[con],list(P)+[L],dict=True)[0]
lam=F(a0,c0); w=F(1,a0)
def val(st,x): return [s[2] for s in st if s[0]<=x<s[1]][0]
for gam in gams:
    th=[F(str(sp.Rational(S[x].subs(g,sp.Rational(gam.numerator,gam.denominator))))) for x in P]
    Lval=F(str(sp.Rational(S[L].subs(g,sp.Rational(gam.numerator,gam.denominator)))))
    cols=family_cols(a0,c0,th); J0=J(a0,c0,cols)
    bps=set([F(0),lam]+[x for m,q in cols for s in m+q for x in s[:2]])
    print(f'gamma={float(gam)} thresholds',[round(float(x),4) for x in th],'J',float(J0),'L',float(Lval),flush=True)
    for k in range(c0):
        for which in (0,1):
            st=cols[k][which]; worst=None
            for i in range(ncell):
                x0=lam*i/ncell; x1=lam*(i+1)/ncell
                if any(x0<b<x1 for b in bps) or x0>XMAX: continue
                xi=(x0+x1)/2; cur=val(st,xi); d=F(1,2) if cur<=F(1,2) else F(-1,2)
                vs=[]
                for e in (F(1,4000),F(1,8000)):
                    c2=list(cols); arr=paint(st,xi,xi+e,cur+d)
                    c2[k]=(arr,cols[k][1]) if which==0 else (cols[k][0],arr)
                    vs.append((J(a0,c0,c2)-J0)/(d*e))
                h=2*vs[1]-vs[0]
                # constraint: class 0, xi < 2 gamma: subtract L * d(con)/d(r)... con = gamma(r0) - g with mass sensitivity
                if (2*k)%c0==0 and xi<2*gam: h-= Lval*(w if which==0 else 1-w)/(2 if c0%2==0 else 1)
                marg=-h if cur==1 else h   # should be >= 0
                if worst is None or marg<worst[0]: worst=(marg,xi,cur)
                if prof: print(f'      xi={float(xi):.3f} v={cur} h*ac2={float(h)*a0*c0*c0:+.5f}')
            print(f'  class {k} {"mu" if which==0 else "q "}: min KKT margin {float(worst[0])*a0*c0*c0:+.5f} at xi={float(worst[1]):.3f} (value {worst[2]})',flush=True)
