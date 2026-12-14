"""Family values of the end margin lam/2 - Q(lam) and of rho(1), the quantities behind (H1), (H2) of the end bathtub."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import family_cols, rsteps
from pairfam_formula import family
for a,c in [(31,3),(43,5),(41,4),(43,6),(61,7),(101,3),(101,4)]:
    prm,r=family(a,c); lam=F(a,c); w=F(1,a); cols=family_cols(a,c,prm); R=[rsteps(m,q,w,lam) for m,q in cols]
    Q=lambda t: sum(sum(v*max(0,min(I1,t)-I0) for (I0,I1),v in rr) for rr in R)/c
    rho1=sum(sum(v for (I0,I1),v in rr if I0<=1<I1) for rr in R)/c
    print(a,c,'lam %.3f'%float(lam),'margin lam/2-Q(lam) = %.4f'%float(lam/2-Q(lam)),' 2*margin/lam = %.4f'%float((lam-2*Q(lam))/lam),' s/c=%.4f'%((1 if c%2 else 2)/c),' rho(1)=%.4f'%float(rho1))
