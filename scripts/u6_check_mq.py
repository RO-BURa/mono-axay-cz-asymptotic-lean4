import sympy as sp
from u6_gen import *
def Iq(p,q,l,mu): return l*(q**2-p**2)/2+mu*(q-p)
def MQ(a,c,D,kB,kA0,kA1,kT1,kT0,sS,sP,sM):
    a1=sM*a; a3=sS*a+sP+sM*a; b3=sS*(a-1)*kB+sS*kA0+sP*kA1
    a4b=(sS+sM)*a; b4b=sS*(a-1)*kB+sS*kA0-sP*(kT1-kA1)
    a4c=(sS+sM)*(a-1); b4c=sS*(a-1)*kB-sS*(kT0-kA0)-sP*(kT1-kA1)-sM*kT0
    lam=lambda al: c-2*al/a
    return (sS*((a-1)**2*(D-2*kB)**2/2+(a-1)*(D-kB-kA0)**2+(D-2*kA0)**2/2)
      +(sP+sM)*a*((D-kA1)**2-(D-kT1)**2)/2
      +sS/c*Iq(0,c*kA0,lam(a1),0)+sP/c*Iq(0,c*kA1,lam(a1),0)
      +sP/c*Iq(c*kT1,c*kT0,lam(a3),2*b3)+Iq(c*kT0,a*kT1,lam(a3),2*b3)
      +Iq(a*kT1,a*kT0,lam(a4b),2*b4b)+Iq(a*kT0,a*D,lam(a4c),2*b4c))
for par in ['odd','even']:
    out,wit,cs,asub,Den,Q,NT0,NT1=forms(par)
    if par=='odd':
        s=1; h=(c-1)/2; r=4*a**3*(c+1)*(a+c-1)*Q/((2*c-1)*Den)
    else:
        s=2; h=(c-2)/2; r=a**3*(c+2)*(2*a+c-2)*Q/((c-1)*Den)
    NB=forms.__globals__  # dummy
    o,_,_,_,_,_,_,_=forms(par)
    # rebuild in a,c
    D=a*Den*m
    import u6_gen as gen
    # recompute N's in a,c
    if par=='odd':
        NBv=a**3*(2*a + c)**2*(c + 1)*(a + c - 1); NA0=2*a**4*(2*a + c)*(c + 1)*(a + c - 1); NA1=2*a**3*(c + 1)*(a + c - 1)*(4*a**2 + 2*a*c - c)
    else:
        NBv=a**3*(a + c)**2*(c + 2)*(2*a + c - 2); NA0=a**4*(a + c)*(c + 2)*(2*a + c - 2); NA1=a**3*(c + 2)*(2*a + c - 2)*(2*a**2 + 2*a*c - c)
    kB=c*m*NBv; kA0=c*m*NA0; kA1=c*m*NA1; kT1=m*(a*Den-c*NT1); kT0=m*(a*Den-c*NT0)
    val=MQ(a,c,D,kB,kA0,kA1,kT1,kT0,s,h,h)
    base=s*(2*c-s)*c**3/(8*a**6)
    diff=sp.simplify(sp.together(val-base*r*(a*a*D)**2))
    print(par,diff)
