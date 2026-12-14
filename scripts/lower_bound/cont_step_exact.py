"""Exact-ish continuum J for arbitrary step colourings (per class mu, q step lists on [0, lam]).
[0,1] part exact (Fractions); free part (1,lam] = int min(RR,BB) by exact piecewise-quadratic
integration: RR-BB is piecewise quadratic between kink points; we split at kinks and at roots."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from pairfam_exact import conv_int, overlap_int
import math

def rsteps(mu,q,w,lam):
    pts=sorted(set([F(0),lam]+[x for s in mu+q for x in s[:2]]))
    def val(st,y):
        for x0,x1,v in st:
            if x0<=y<x1 or (y==x1==lam): return F(v)
        raise ValueError
    return [((x0,x1), w*val(mu,(x0+x1)/2)+(1-w)*val(q,(x0+x1)/2)) for x0,x1 in zip(pts,pts[1:]) if x1>x0]

def J(a,c,cols):
    a,c=F(a),F(c); ci=int(c); lam,w=a/c,1/a
    neg=[(-j)%ci for j in range(ci)]
    R=[rsteps(mu,q,w,lam) for mu,q in cols]
    B=[[(I,1-v) for I,v in r] for r in R]
    def tot(D,u,v): return sum(conv_int(D[j],D[neg[j]],u,v) for j in range(ci))/c
    out=F(0)
    for k in range(ci):
        mu=cols[k][0]
        cuts=sorted(set([F(0),F(1)]+[min(F(1),x/lam) for s in mu for x in s[:2]]))
        for u,v in zip(cuts,cuts[1:]):
            if v<=u: continue
            mid=(u+v)/2*lam
            red=F([s[2] for s in mu if s[0]<=mid<s[1]][0])
            if red: out+=red*tot(R,u,v)/c
            if red!=1: out+=(1-red)*tot(B,u,v)/c
    # free part: piecewise; kinks at sums of breakpoints
    bp=sorted(set(x for r in R for I,_ in r for x in I))
    ks=sorted(set([F(1),lam]+[x+y for x in bp for y in bp if F(1)<x+y<lam]))
    def val(D,x):  # point value of total conv at x
        s=F(0)
        for j in range(ci):
            for I,v1 in D[j]:
                for K,v2 in D[neg[j]]:
                    L=min(I[1],x-K[0])-max(I[0],x-K[1])
                    if L>0: s+=v1*v2*L
        return s/c
    free=F(0)
    for u,v in zip(ks,ks[1:]):
        # D=RR-BB quadratic on [u,v]: fit by 3 points
        m=(u+v)/2
        d=[val(R,t)-val(B,t) for t in (u,m,v)]
        # quadratic through points -> roots
        h=v-u
        A=2*(d[0]-2*d[1]+d[2])/h**2; Bc=(d[2]-d[0])/h - A*(u+v); C0=d[0]-A*u*u-Bc*u
        roots=[]
        if A!=0:
            disc=Bc*Bc-4*A*C0
            if disc>=0:
                sq=math.sqrt(float(disc))
                for rt in ((-float(Bc)-sq)/(2*float(A)),(-float(Bc)+sq)/(2*float(A))):
                    if float(u)<rt<float(v): roots.append(F(rt))
        elif Bc!=0:
            rt=-C0/Bc
            if u<rt<v: roots.append(rt)
        sub=sorted(set([u,v]+roots))
        for s,t in zip(sub,sub[1:]):
            mm=(s+t)/2
            D=R if val(R,mm)<=val(B,mm) else B
            free+=tot(D,s,t)
    out+=free
    return out/c

def ratio(a,c,cols):
    s=2 if c%2==0 else 1; lam=F(a,c)
    return 8*lam**2*c**3*J(a,c,cols)/(s*(2*c-s))

def family_cols(a,c,prm):
    B0,A0,T0,A1,T1,T2=prm; lam=F(a,c); cols=[]
    for j in range(c):
        if (2*j)%c==0: cols.append(([(F(0),A0,1),(A0,lam-T0,0),(lam-T0,lam,1)],[(F(0),B0,1),(B0,lam,0)]))
        elif 2*j<c: cols.append(([(F(0),A1,1),(A1,lam-T1,0),(lam-T1,lam,1)],[(F(0),lam,1)]))
        else: cols.append(([(F(0),lam-T2,0),(lam-T2,lam,1)],[(F(0),lam,0)]))
    return [([s for s in m if s[1]>s[0]],[s for s in q if s[1]>s[0]]) for m,q in cols]

if __name__=='__main__':
    from pairfam_formula import family
    for a,c in [(11,3),(13,4)]:
        prm,r=family(a,c); print(a,c,float(r),float(ratio(a,c,family_cols(a,c,prm))))
