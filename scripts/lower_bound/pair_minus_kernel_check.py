"""First variation of J in the red multiples of the J- classes (2j > c, other numbers blue) at the family:
K-(x) = dJ per unit of red multiple mass added at x in every J- class.  Expected: K- > 0 on [0, lam - T2) (blue start
optimal) and K- = 0 at the end window.  Hand formula compared:
    K-(x) ~ (2 m w (1 - w) / c^2) [ int_x^1 cc + (lam - max(x, 1)) ]  +  (m / (c^2 lam)) (2 Qbar(x / lam) - x / lam):
the pair RR cost in the z region (weight cc) and in the free region (where min(RR, BB) = RR),
plus the z cost of the multiple at x.  Usage: a c"""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import J, family_cols
from case_a_test import paint
from pairfam_formula import family
a,c=int(sys.argv[1]),int(sys.argv[2]); prm,r=family(a,c); lam=F(a,c); base=family_cols(a,c,prm); w=F(1,a)
s=2 if c%2==0 else 1; m=(c-s)//2; T2=prm[5]
minus=[j for j in range(c) if 2*j>c]; d=F(1,4000); J0=J(a,c,base)
def val(st,x): return next((v for x0,x1,v in st if x0<=x<x1),0)
def cc(om): return sum(val(mu,lam*om) for mu,q in base)/F(c)
def rho(om): return sum(w*val(mu,om)+(1-w)*val(q,om) for mu,q in base)/F(c)
def integ(f,x0,x1,n):
    if x1<=x0: return F(0)
    h=(x1-x0)/n; return sum(f(x0+(k+F(1,2))*h) for k in range(n))*h
def Kex(x):
    cols=[((paint(mu,x,x+d,1),q) if j in minus else (mu,q)) for j,(mu,q) in enumerate(base)]
    return (J(a,c,cols)-J0)/d
def Kf(x):
    Q=integ(rho,F(0),x/lam,400)
    return 2*m*w*(1-w)/c**2*(integ(cc,x,F(1),600)+lam-max(x,F(1)))+F(m,c**2)/lam*(2*Q-x/lam)
print(a,c,'lam - T2 =',float(lam-T2))
for x in [F(0),F(1,4),F(1,2),F(1),F(2),lam/2,lam-T2-1,lam-T2-F(1,10)]:
    print('x = %.4f  exact K- = %.6e  formula = %.6e'%(float(x),float(Kex(x)),float(Kf(x))))
