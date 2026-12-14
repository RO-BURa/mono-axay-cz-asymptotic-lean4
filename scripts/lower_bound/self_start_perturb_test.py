"""The coupling C(eta) between the J+ red multiples near 0 and the self classes' red sums could be lowered by making the
self classes blue near 0.  Checks, exactly, that this never pays at the family: J(family with the self classes' numbers
(q) or multiples (mu) blue on [x0, x0 + eps]) - J(family) > 0.  Usage: self_start_perturb_test.py a c"""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import J, family_cols
from case_a_test import paint
from pairfam_formula import family
a,c=int(sys.argv[1]),int(sys.argv[2]); prm,r=family(a,c); lam=F(a,c); base=family_cols(a,c,prm); J0=J(a,c,base)
selfc=[j for j in range(c) if (2*j)%c==0]
worst=None
for which in ('q','mu'):
    for x0 in [F(0),F(1,50),F(1,20),F(1,10),F(1,4)]:
        for eps in [F(1,1000),F(1,100),F(1,20),F(1,10)]:
            cols=[]
            for j,(mu,q) in enumerate(base):
                if j in selfc:
                    if which=='q': q=[s for s in paint(q,x0,x0+eps,0) if s[1]>s[0]]
                    else: mu=[s for s in paint(mu,x0,x0+eps,0) if s[1]>s[0]]
                cols.append((mu,q))
            d=J(a,c,cols)-J0; worst=d if worst is None else min(worst,d)
            print(which,'x0=%.3f eps=%.3f  dJ/eps = %.4e'%(float(x0),float(eps),float(d/eps)))
print(a,c,'min dJ =',float(worst))
