"""Pair (1, 0) structure on case-A colourings near the family.
For each pair class j (0 < 2j < c, partner -j) the exact 1D formula of the route notes (section 6.4) gives
    min over the pair's q of P = P_(1,0) + 2 m,  m = min over monotone Upsilon (dynamic programme on a grid) <= 0.
m = 0 means the pair's best q is (1, 0): numbers red in J+, blue in J-.  The z colour cc is the multiples' mean colour
for sums omega <= 1 and the free colour 1[RR < BB] (of the whole colouring) above 1.  Families are jittered by up to
JIT/10 % (default 20%; B0 by -0.6% to +0.2%).  Prints m relative to J.  Usage: pair_10_structure_jitter.py a c trials seed N [jitter per mille, default 200]"""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__file__))
import numpy as np
from fractions import Fraction as F
from scipy.signal import fftconvolve
from cont_step_exact import J as Jex, family_cols
from pairfam_formula import family
a,c,trials,seed,N=map(int,sys.argv[1:6]); JIT=int(sys.argv[6]) if len(sys.argv)>6 else 200; random.seed(seed)
lam=a/c; w=1/a; v=1-w; h=lam/N; xi=(np.arange(N)+.5)*h
def grid(st): return np.array([float(next((s[2] for s in st if s[0]<=x<s[1]),0)) for x in xi])
def m1d(alpha,betap):
    INF=1e18; dp=np.full(N+1,INF); dp[0]=0.0; ups=np.arange(N+1)*h
    for i in range(N):
        dp=np.minimum(dp,np.concatenate([[INF],dp[:-1]+alpha[i]*h]))+h*np.minimum(0.0,betap[i]-v*v*ups)
    return dp.min()
prm0,_=family(a,c); worst=0.0; Jfam=float(Jex(a,c,family_cols(a,c,prm0))); low=float('inf')
for t in range(trials):
    prm=list(prm0) if t==0 else [x*(1+F(random.randint(-JIT,JIT),1000)) for x in prm0]
    if t: prm[0]=prm0[0]*(1+F(random.randint(-6,2),1000))
    cols=family_cols(a,c,prm); Jv=float(Jex(a,c,cols))
    mu=np.array([grid(m_) for m_,q_ in cols]); q=np.array([grid(q_) for m_,q_ in cols])
    r=w*mu+v*q; neg=[(-j)%c for j in range(c)]
    conv=lambda f,g: fftconvolve(f,g)[:N]*h
    D=sum(conv(r[j],r[neg[j]])-conv(1-r[j],1-r[neg[j]]) for j in range(c))/c
    zidx=np.minimum((lam*xi/h).astype(int),N-1)
    cc=np.where(xi<=1,mu.mean(axis=0)[zidx],(D<0).astype(float))
    for j in range(c):
        if not 0<2*j<c: continue
        mup,mun=mu[j],mu[neg[j]]
        alpha=np.array([v*h*((1-cc[k:]).sum()*h-w*mun[:N-k].sum()*h)/h for k in range(N)])
        beta=np.array([v*h*(cc[l:].sum()*h-w*(1-mup[:N-l]).sum()*h)/h for l in range(N)])
        m=m1d(alpha,beta[::-1])
        worst=min(worst,m/(c*c)/Jv); Jlow=Jv+2*m/(c*c); low=min(low,Jlow/Jfam)
        print('trial %d class %d  m/(c^2 J) = %.3e   J/J_family = %.3f   (J + 2m/c^2)/J_family = %.3f'%(t,j,m/(c*c)/Jv,Jv/Jfam,Jlow/Jfam))
print(a,c,'worst m/(c^2 J) =',worst,'  smallest (J + 2m/c^2)/J_family =',low)
