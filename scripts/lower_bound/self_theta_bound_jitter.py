"""Jittered families (all parameters by up to 20%, B0 by -0.6% to +0.2% so that the balance point stays in case A):
J_self(theta mu_self) with its free region (grid, self classes only) against S(gamma) of the theta-version 12.8''.
Prints gamma, delta a/(s c gamma) and the ratio S/J, which must be at most 1."""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import rsteps, conv_int, family_cols
from pairfam_formula import family
random.seed(3)
for a0,c0 in [(41,3),(41,4),(61,5)]:
    prm0,r=family(a0,c0); worst=0
    for t in range(8):
        prm=[x*(1+F(random.randint(-200,200),1000)) for x in prm0]; prm[0]=prm0[0]*(1+F(random.randint(-6,2),1000)); cols=family_cols(a0,c0,prm)
        a,c=F(a0),F(c0); ci=c0; lam,w=a/c,1/a; neg=[(-j)%ci for j in range(ci)]
        R=[rsteps(mu,q,w,lam) for mu,q in cols]; B=[[(I,1-v) for I,v in rr] for rr in R]
        Sc=[j for j in range(ci) if neg[j]==j]; s=len(Sc)
        def tot(D,u,v): return sum(conv_int(D[j],D[j],u,v) for j in Sc)/c
        part=F(0)
        for k in range(ci):
            mu=cols[k][0] if k in Sc else [(F(0),lam,0)]
            cuts=sorted(set([F(0),F(1)]+[min(F(1),x/lam) for s_ in mu for x in s_[:2]]))
            for u,v in zip(cuts,cuts[1:]):
                if v<=u: continue
                mid=(u+v)/2*lam; red=F([s_[2] for s_ in mu if s_[0]<=mid<s_[1]][0])
                part+=red*tot(R,u,v)/c/c+(1-red)*tot(B,u,v)/c/c
        def val(D,x):
            tot_=0.0
            for j in Sc:
                for I,v1 in D[j]:
                    for K,v2 in D[j]:
                        L=min(I[1],x-K[0])-max(I[0],x-K[1])
                        if L>0: tot_+=float(v1*v2*L)
            return tot_/float(c)
        N=300; h=(float(lam)-1)/N; free=0.0
        for i in range(N):
            x=F(1)+(lam-1)*F(2*i+1,2*N); free+=min(val(R,x),val(B,x))*h
        part=part+F(free)/c
        # balance point gamma of the self classes: Qbar_self(1) ... use the family formula B0 - (B0-A0)/a
        B0,A0=prm[0],prm[1]; g=B0-(B0-A0)/a
        Sg=F(s)/c**2*(s*c*g**2/(2*a**2+s*c*(a-1))+F(s)/c*lam*(1-2*g)**2/(2*(lam+1)))
        worst=max(worst,Sg/part); print('   gamma=%.4f delta*a/(s c gamma)=%.3f ratio=%.4f'%(float(g),float((F(1,2)-g)*a/(s*c*g)),float(Sg/part)))
    print(a0,c0,'max S/J_self(theta mu) over 8 jittered families = %.4f'%float(worst))
