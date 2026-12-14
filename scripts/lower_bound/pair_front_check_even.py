# Prepared with an AI Assistant.
# Check of ThetaPairE.cost_ge_even_front_keep's pair front on the fixed families (even c = 2h).
# For each (a, c) it computes, on the family, the pair terms of the classes j not in {0, h} on
# [0, 1] plus the front coupling 2(1 - 2/c) * int_0^{1/Lam} eta(Lam w) P(w) dw (P of the average
# of the two self classes), and the Lean bound
#   (h - 1) * int_0^1 min(2(1 - eps)/a * W(x), kappa x) dx,  W(x) = int_x^1 (1 - nu),
#   kappa = 2(1 - 2/c)/(2(h - 1) Lam^2),
# with eps the largest partner density r_{c-j} on [0, 1] (j = 1..h-1), and prints their ratio.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from pairfam_formula import family
from cont_step_exact import rsteps, conv_int, family_cols
def val(st,x):
    for I,v in st:
        if I[0]<=x<I[1]: return v
    return st[-1][1]
for a0,c0 in [(41,4),(61,4),(101,4),(61,6),(101,6)]:
    prm,_=family(a0,c0); cols=family_cols(a0,c0,prm)
    a,c=F(a0),F(c0); ci=c0; lam,w=a/c,1/a; h=ci//2
    R=[rsteps(mu,q,w,lam) for mu,q in cols]; B=[[(I,1-v) for I,v in rr] for rr in R]
    neg=[(-j)%ci for j in range(ci)]
    eps=max(float(v) for j in range(1,h) for I,v in R[ci-j] if I[0]<1)
    def mus(k,x): return val([((s_[0],s_[1]),s_[2]) for s_ in cols[k][0]],x)
    def nu(om):
        x=om*lam; return sum(mus(k,x) for k in range(ci))/c
    cuts=sorted(set([F(0),F(1)]+[min(F(1),x/lam) for mu,q in cols for s_ in mu for x in s_[:2]]))
    pz=F(0)
    for u,v in zip(cuts,cuts[1:]):
        if v<=u: continue
        n=nu((u+v)/2)
        for j in range(1,ci):
            if j==h: continue
            pz+=n*conv_int(R[j],R[neg[j]],u,v)+(1-n)*conv_int(B[j],B[neg[j]],u,v)
    def Qa(x): return sum(v*(min(x,I[1])-I[0]) for k in (0,h) for I,v in R[k] if I[0]<x)/2
    N=4000; fc=0.0
    for i in range(N):
        om=(i+0.5)/N/float(lam)
        eta=sum(float(mus(j,F(om)*lam)) for j in range(1,ci) if j!=h)/(ci-2)
        fc+=2*(1-2/c0)*eta*(2*float(Qa(F(om)))-om)/N/float(lam)
    A=2*(1-eps)/a0; kap=2*(1-2/c0)/(2*(h-1)*float(lam)**2)
    M=20000; G=2000
    nus=[float(nu(F(i+0.5)/G)) for i in range(G)]
    cum=[0.0]
    for v in reversed(nus): cum.append(cum[-1]+(1-v)/G)
    def Wh(x):
        k=int((1-x)*G); return cum[min(k,G)]
    bd=(h-1)*sum(min(A*Wh((i+0.5)/M),kap*(i+0.5)/M) for i in range(M))/M
    print(a0,c0,'eps=%.2e pair_z=%.6e front_coupling=%.6e sum=%.6e bound=%.6e ratio=%.5f'%(eps,float(pz),fc,float(pz)+fc,bd,bd/(float(pz)+fc)))
