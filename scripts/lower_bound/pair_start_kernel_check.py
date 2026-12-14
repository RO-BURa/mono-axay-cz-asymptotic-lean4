"""First variation of J in the red multiples of the J+ classes (the classes j with 0 < 2j < c) at the family.
K(x) = dJ per unit of red multiple mass added at x in every J+ class (removed, sign flipped, where already red).
Hand formula for its derivative:
    K'(x) = (2 m w / c^2) (1 - cc(x)) [x < 1]  +  (m / (c^2 lam^2)) (2 rho(x / lam) - 1),
with m = (c - s)/2, cc(x) = mean of the multiples' colours at lam x, rho = mean summand red density.
The first term is the pair BB bathtub (z region), the second the z cost of the multiple at x (RR - BB = 2 Qbar - omega).
Prints the exact finite-difference K next to K(0) + integral of the formula.  Usage: pair_start_kernel_check.py a c"""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import J, family_cols
from case_a_test import paint
from pairfam_formula import family
a,c=int(sys.argv[1]),int(sys.argv[2]); prm,r=family(a,c); lam=F(a,c); base=family_cols(a,c,prm); w=F(1,a)
s=2 if c%2==0 else 1; m=(c-s)//2
A1=prm[3]; T1=prm[4]; plus=[j for j in range(c) if 0<2*j<c]; d=F(1,4000); J0=J(a,c,base)
def val(st,x): return next((v for x0,x1,v in st if x0<=x<x1),0)
def cc(om): return sum(val(mu,lam*om) for mu,q in base)/F(c)
def rho(om): return sum(w*val(mu,om)+(1-w)*val(q,om) for mu,q in base)/F(c)
def Kex(x):
    v=0 if x<A1 else 1
    cols=[((paint(mu,x,x+d,v),q) if j in plus else (mu,q)) for j,(mu,q) in enumerate(base)]
    return (J(a,c,cols)-J0)/d*(1 if v==1 else -1)
def Kp(x):
    t=(2*m*w/c**2)*(1-cc(x)) if x<1 else 0
    return t+F(m,c**2)/lam**2*(2*rho(x/lam)-1)
def integ(x0,x1,n):
    h=(x1-x0)/n; return sum(Kp(x0+(k+F(1,2))*h) for k in range(n))*h
K0=Kex(F(0)); print(a,c,'A1 =',float(A1),'lam - T1 =',float(lam-T1))
for x in [F(1,2),A1,F(1),F(2),lam/2,lam-T1-1]:
    print('x = %.4f  exact K = %.7e  formula = %.7e'%(float(x),float(Kex(x)),float(K0+integ(F(0),x,int(6000*min(x,1))+int(50*x)))))
