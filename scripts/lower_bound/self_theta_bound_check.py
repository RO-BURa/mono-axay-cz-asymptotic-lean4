"""Checks the theta-version of the c = 2 case-A bound on the self part at the family.
Part 1: J_self (z region) split by the class of z: the z classes of the pair (J+ multiples red on [0, A1]) carry most of it.
Part 2: J_self(theta mu_self), i.e. the pair z classes counted blue, against
    S(gamma) = (s/c^2) [ s c gamma^2/(2 a^2 + s c (a - 1))  +  theta lam (1 - 2 gamma)^2 / (2 (lam + 1)) ],  theta = s/c,
the head lemma value plus theta times the c = 2 blue term with lam = a/c.  The ratio S/J_self must be at most 1."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import rsteps, conv_int, family_cols
from pairfam_formula import family
for a0,c0 in [(41,3),(41,4)]:
    prm,r=family(a0,c0); cols=family_cols(a0,c0,prm)
    a,c=F(a0),F(c0); ci=c0; lam,w=a/c,1/a; neg=[(-j)%ci for j in range(ci)]
    R=[rsteps(mu,q,w,lam) for mu,q in cols]; B=[[(I,1-v) for I,v in rr] for rr in R]
    S=[j for j in range(ci) if neg[j]==j]
    def tot(D,u,v): return sum(conv_int(D[j],D[j],u,v) for j in S)/c
    red_part=F(0); blue_part=F(0); bycls={}
    for k in range(ci):
        mu=cols[k][0]
        cuts=sorted(set([F(0),F(1)]+[min(F(1),x/lam) for s in mu for x in s[:2]]))
        for u,v in zip(cuts,cuts[1:]):
            if v<=u: continue
            mid=(u+v)/2*lam; red=F([s[2] for s in mu if s[0]<=mid<s[1]][0])
            rp=red*tot(R,u,v)/c/c; bp=(1-red)*tot(B,u,v)/c/c
            red_part+=rp; blue_part+=bp; bycls[k]=bycls.get(k,F(0))+rp+bp
    print(a0,c0,'J_self z: red part %.3e blue part %.3e  by z-class'%(float(red_part),float(blue_part)),{k:'%.2e'%float(v) for k,v in bycls.items()}, 'B0=%.4f A0=%.4f'%(float(prm[0]),float(prm[1])))

print('--- class-0 (theta mu_self) part vs S(gamma)')
for a0,c0 in [(41,3),(61,3),(41,5),(41,4),(81,4)]:
    prm,r=family(a0,c0); cols=family_cols(a0,c0,prm)
    a,c=F(a0),F(c0); ci=c0; lam,w=a/c,1/a; neg=[(-j)%ci for j in range(ci)]
    R=[rsteps(mu,q,w,lam) for mu,q in cols]; B=[[(I,1-v) for I,v in rr] for rr in R]
    Sc=[j for j in range(ci) if neg[j]==j]; s=len(Sc)
    def tot(D,u,v): return sum(conv_int(D[j],D[j],u,v) for j in Sc)/c
    part=F(0)
    for k in range(ci):
        mu=cols[k][0] if k in Sc else [(F(0),lam,0)]   # theta*mu_self: pair z classes counted blue
        cuts=sorted(set([F(0),F(1)]+[min(F(1),x/lam) for s_ in mu for x in s_[:2]]))
        for u,v in zip(cuts,cuts[1:]):
            if v<=u: continue
            mid=(u+v)/2*lam; red=F([s_[2] for s_ in mu if s_[0]<=mid<s_[1]][0])
            part+=red*tot(R,u,v)/c/c+(1-red)*tot(B,u,v)/c/c
    B0,A0=prm[0],prm[1]; g=B0-(B0-A0)/a
    Sg=F(s)/c**2*(s*c*g**2/(2*a**2+s*c*(a-1))+F(s)/c*lam*(1-2*g)**2/(2*(lam+1)))
    print(a0,c0,'J_self(theta mu) z-region = %.5e   S(gamma) = %.5e   ratio %.4f'%(float(part),float(Sg),float(Sg/part)))
