# Prepared with an AI Assistant.
# Check of PairFront.pair_front / ThetaPair.TotF_ge_odd_front on the fixed families (odd c).
# For each (a, c) it computes, on the family, the pair terms on [0, 1] plus the front coupling
# (1 - 1/c) * int_0^{1/Lam} eta(Lam w) Pf(w) dw, and the Lean bound
#   h * int_0^1 min(2/a * W(x), x/(c Lam^2)) dx,  W(x) = int_x^1 (1 - nu)   (eps = 0),
# and prints their ratio.  A ratio near 1 means the bound is tight on the family.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from pairfam_formula import family
from cont_step_exact import rsteps, conv_int, family_cols
def val(st,x):
    for I,v in st:
        if I[0]<=x<I[1]: return v
    return st[-1][1]
for a0,c0 in [(41,3),(61,3),(41,5),(101,3),(101,5)]:
    prm,_=family(a0,c0); cols=family_cols(a0,c0,prm)
    a,c=F(a0),F(c0); ci=c0; lam,w=a/c,1/a; h=(ci-1)//2
    R=[rsteps(mu,q,w,lam) for mu,q in cols]; B=[[(I,1-v) for I,v in rr] for rr in R]
    neg=[(-j)%ci for j in range(ci)]
    def nu(om):  # z colour at om in [0,1]
        x=om*lam; return sum(val([((s_[0],s_[1]),s_[2]) for s_ in mu],x) for mu,q in cols)/c
    cuts=sorted(set([F(0),F(1)]+[min(F(1),x/lam) for mu,q in cols for s_ in mu for x in s_[:2]]))
    pz=F(0)
    for u,v in zip(cuts,cuts[1:]):
        if v<=u: continue
        n=nu((u+v)/2)
        for j in range(1,ci):
            pz+=n*conv_int(R[j],R[neg[j]],u,v)+(1-n)*conv_int(B[j],B[neg[j]],u,v)
    # front coupling (1-th) int_0^{1/lam} eta(lam w) Pf_c(w) ; Pf = 2Q-w, self class 0
    th=F(1)/c
    def Q0(x): return sum(v*(min(x,I[1])-I[0]) for I,v in R[0] if I[0]<x)
    N=4000; fc=0.0
    for i in range(N):
        om=(i+0.5)/N/float(lam)
        eta=sum(val([((s_[0],s_[1]),s_[2]) for s_ in cols[j][0]],F(om)*lam) for j in range(1,ci))/(ci-1)
        fc+=float(1-th)*float(eta)*(2*float(Q0(F(om)))-om)/N/float(lam)
    # bound
    A=2/float(a); kap=1/(float(c)*float(lam)**2)
    M=20000; xs=[(i+0.5)/M for i in range(M)]
    nus=[float(nu(F(x))) for x in [ (i+0.5)/2000 for i in range(2000)]]
    # Wh(x)=int_x^1 (1-nu)
    import bisect
    cum=[0.0]
    for v in reversed(nus): cum.append(cum[-1]+(1-v)/2000)
    def Wh(x):
        k=int((1-x)*2000); return cum[min(k,2000)]
    bd=h*sum(min(A*Wh(x),kap*x) for x in xs)/M
    print(a0,c0,'pair_z=%.6e front_coupling=%.6e sum=%.6e bound=%.6e ratio=%.5f'%(float(pz),fc,float(pz)+fc,bd,bd/(float(pz)+fc)))
