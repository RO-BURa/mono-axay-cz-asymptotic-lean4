"""Exact check of the self 'cleaning' slope.  In a jittered family with the self classes' other numbers made blue on
[0, l], recolour them red on [x0, x0 + eps] and compare the exact change of J with the first-variation formula at
fixed free-sum colour rho:  dJ/eps ~ -(2(1 - w)/c^2) * sum_self [ B_{-j}(lam - x0) - int_{x0}^{lam} cc ],
where B_{-j}(t) is the blue mass of class -j on [0, t] and cc is the z colour (mean multiples' red density at lam*omega
for omega <= 1, rho for omega > 1).  Usage: self_front_slope_check.py a c l x0 eps seed
Prepared with an AI Assistant."""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as F
from cont_step_exact import J, family_cols
from case_a_test import paint
from pairfam_formula import family
a,c=int(sys.argv[1]),int(sys.argv[2]); ell=F(sys.argv[3]); x0=F(sys.argv[4]); eps=F(sys.argv[5]); random.seed(int(sys.argv[6]))
prm,r=family(a,c); lam=F(a,c); w=F(1,a)
selfs=[j for j in range(c) if (2*j)%c==0]
p=[x*(1+F(random.randint(-200,200),1000)) for x in prm]
fam=family_cols(a,c,p)
def setq(cols,x1,x2,v):
    return [((mu,[s for s in paint(q,x1,x2,v) if s[1]>s[0]]) if j in selfs else (mu,q)) for j,(mu,q) in enumerate(cols)]
br=setq(fam,F(0),ell,0) if ell>0 else fam
J0=J(a,c,br); J1=J(a,c,setq(br,x0,x0+eps,1))
print(a,c,'l',float(ell),'x0',float(x0),'eps',float(eps),'exact dJ/eps =',float((J1-J0)/eps))
