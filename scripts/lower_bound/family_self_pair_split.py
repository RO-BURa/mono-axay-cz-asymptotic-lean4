"""Splits the family value J into the self-class part and the pair part (z region exactly, free region on a grid with the
branch of the total). Shows that the pair part is a few per cent of J and the free region contributes nothing."""
import sys, math; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import rsteps, conv_int, family_cols
from pairfam_formula import family
def Jsplit(a,c,cols,N=4000):
    a,c=F(a),F(c); ci=int(c); lam,w=a/c,1/a; neg=[(-j)%ci for j in range(ci)]
    R=[rsteps(mu,q,w,lam) for mu,q in cols]; B=[[(I,1-v) for I,v in r] for r in R]
    S=[j for j in range(ci) if neg[j]==j]; P=[j for j in range(ci) if neg[j]!=j]
    def tot(D,u,v,JS): return sum(conv_int(D[j],D[neg[j]],u,v) for j in JS)/c
    out={'self':F(0),'pair':F(0)}
    for k in range(ci):
        mu=cols[k][0]
        cuts=sorted(set([F(0),F(1)]+[min(F(1),x/lam) for s in mu for x in s[:2]]))
        for u,v in zip(cuts,cuts[1:]):
            if v<=u: continue
            mid=(u+v)/2*lam; red=F([s[2] for s in mu if s[0]<=mid<s[1]][0])
            for nm,JS in (('self',S),('pair',P)):
                out[nm]+=red*tot(R,u,v,JS)/c+(1-red)*tot(B,u,v,JS)/c
    # free part: midpoint grid with branch from total
    def val(D,x,JS):
        s=0.0
        for j in JS:
            for I,v1 in D[j]:
                for K,v2 in D[neg[j]]:
                    L=min(I[1],x-K[0])-max(I[0],x-K[1])
                    if L>0: s+=float(v1*v2*L)
        return s/float(c)
    fs=fp=0.0; h=(float(lam)-1)/N
    for i in range(N):
        x=F(1)+(lam-1)*F(2*i+1,2*N)
        rs,rp,bs,bp=val(R,x,S),val(R,x,P),val(B,x,S),val(B,x,P)
        if rs+rp<=bs+bp: fs+=rs*h; fp+=rp*h
        else: fs+=bs*h; fp+=bp*h
    return float(out['self']), float(out['pair']), fs/float(c), fp/float(c)
if __name__=='__main__':
    for a,c in [(31,3),(61,3),(41,4),(81,4)]:
        prm,r=family(a,c); cols=family_cols(a,c,prm)
        zs,zp,fs,fp=Jsplit(a,c,cols,800)
        print(a,c,'z-region self %.3e pair %.3e | free self %.3e pair %.3e'%(zs,zp,fs,fp))
