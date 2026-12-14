"""First-variation prediction for self_front_slope_check.py on a fine grid (continuum.py gradient).
Prepared with an AI Assistant."""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import numpy as np
from fractions import Fraction as F
from continuum import Model
from cont_step_exact import family_cols
from case_a_test import paint
from pairfam_formula import family
a,c=int(sys.argv[1]),int(sys.argv[2]); ell=F(sys.argv[3]); x0=float(F(sys.argv[4])); random.seed(int(sys.argv[5])); N=int(sys.argv[6])
prm,r=family(a,c); p=[x*(1+F(random.randint(-200,200),1000)) for x in prm]
fam=family_cols(a,c,p); selfs=[j for j in range(c) if (2*j)%c==0]
m=Model(a,c,N)
def arr(steps):
    out=np.zeros(N)
    for s0,s1,v in steps: out[(m.xi>=float(s0))&(m.xi<float(s1))]=float(v)
    return out
mu=np.array([arr(mm) for mm,q in fam]); q=np.array([arr(qq) for mm,qq in fam])
for j in selfs: q[j][m.xi<float(ell)]=0
val,gmu,gq,rho=m.J(mu,q,grad=True)
i=np.argmin(abs(m.xi-x0-m.h/2))
print('grid slope dJ/eps (raising self q at x0) =',sum(gq[j][i] for j in selfs)/m.h)
