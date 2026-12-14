# Prepared with an AI Assistant.
# Check of PairEnd.cost_ge_odd_front_end / PairEndE.cost_ge_even_front_end on the fixed families.
# Exact rational arithmetic throughout.
#  * odd c: the Lean bound of ThetaPairK.cost_ge_odd_front_keep (LB) and LB + E, where
#    E = sum_{j=1}^{c-1} int_1^Lambda min(RRx_j, BBx_j) is the new free pair term, against TotF;
#  * every c: RRx_j - BBx_j = Q_j + Q_{c-j} - w <= 0 on [1, Lambda] (so min = RRx there), and
#    E / TotF for the even families.
# compared with the family's exact value (pairfam_formula).
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from pairfam_formula import family
from cont_step_exact import rsteps, family_cols
def simpson(f,u,v):
    if v<=u: return F(0)
    d=(v-u)/4; return (v-u)*(2*f(u+d)-f(u+2*d)+2*f(u+3*d))/3
def pw_int(f,pts,u,v):
    """integral of f, polynomial of degree <= 3 between consecutive pts, on [u,v]"""
    cs=sorted(set([u,v]+[p for p in pts if u<p<v]))
    return sum(simpson(f,s,t) for s,t in zip(cs,cs[1:]))
def lb(a0,c0):
    prm,r=family(a0,c0); cols=family_cols(a0,c0,prm)
    a,c=F(a0),F(c0); ci=c0; lam,w=a/c,1/a; h=(ci-1)//2; s=1
    R=[rsteps(mu,q,w,lam) for mu,q in cols]
    bR0=[x for I,_ in R[0] for x in I]
    def Q0(x): return sum(v*(min(x,I[1])-I[0]) for I,v in R[0] if I[0]<x)
    def P(om): return 2*Q0(om)-om
    # gamma: Q0(2g)=g, Q0 linear on pieces
    g=None
    for I,v in R[0]:
        # on 2g in I: Q0(I0)+v(2g-I0)=g -> g(2v-1)=v I0 - Q0(I0)
        if 2*v-1!=0:
            gg=(v*I[0]-Q0(I[0]))/(2*v-1)
            if I[0]<=2*gg<=I[1] and F(2,5)<=gg<F(1,2): g=gg
    assert g is not None
    def stepval(st,x):
        for s_ in st:
            if s_[0]<=x<s_[1]: return F(s_[2])
        return F(st[-1][2])
    def mus(k,om): return stepval(cols[k][0],om*lam)
    def eta(om): return sum(mus(j,om) for j in range(1,ci))/(ci-1)
    def nu(om): return sum(mus(k,om) for k in range(ci))/c
    bmu=sorted(set(x/lam for m,q in cols for s_ in m for x in s_[:2] if x/lam<=1))
    # P roots
    pts=sorted(set(bmu+[x for x in bR0 if x<=1]+[F(0),F(1)]))
    roots=[]
    for u,v in zip(pts,pts[1:]):
        pu,pv=P(u),P(v)
        if pu*pv<0: roots.append(u+(v-u)*pu/(pu-pv))
    pts=sorted(set(pts+roots))
    x0=max(g/8,1/lam)  # Lean needs X0 = Lambda*x0 >= 1
    allp=pts+[x0,2*g,1/lam]
    cp=pw_int(lambda om: eta(om)*om,allp,1/lam,x0)+pw_int(lambda om: eta(om)*P(om),allp,x0,2*g)\
      +pw_int(lambda om: eta(om)*max(P(om),0)+(1-eta(om))*max(-P(om),0),allp,2*g,F(1))
    # eta is a step: integrand piecewise linear between allp (eta breaks in bmu, P breaks in pts)
    cp*=(1-1/c)
    head=s*c*g*g/(2*a*a+s*c*(a-1)); K=2*lam*lam/a; blue=(s/c)*K*(1-2*g)**2/(2*(K+s/c))
    # W(x)=int_x^1 (1-nu), piecewise linear with breaks at bmu
    def W(x): return pw_int(lambda om: 1-nu(om),bmu,x,F(1))
    A=2/a; kap=(1-1/c)/(2*h*lam*lam)
    # crossings of A W(x) and kap x on each piece
    wp=sorted(set(bmu+[F(0),F(1)])); cr=[]
    for u,v in zip(wp,wp[1:]):
        du=A*W(u)-kap*u; dv=A*W(v)-kap*v
        if du*dv<0: cr.append(u+(v-u)*du/(du-dv))
    pf=h*pw_int(lambda x: min(A*W(x),kap*x),wp+cr,F(0),F(1))
    LB=head+blue+cp+pf
    Jex=r*s*(2*c-s)/(8*lam**2*c**3)
    T=Jex*c*c
    return g,head,blue,cp,pf,LB,T
from cont_step_exact import conv_int
def Qf(Rj,x): return sum(v*(min(x,I[1])-I[0]) for I,v in Rj if I[0]<x)
def free_pair(a0,c0):
    prm,r=family(a0,c0); cols=family_cols(a0,c0,prm); a,c=F(a0),F(c0); lam=a/c
    R=[rsteps(mu,q,1/a,lam) for mu,q in cols]; ci=c0
    selfs={0} | ({ci//2} if ci%2==0 else set())
    worst=None; E=F(0)
    for j in range(1,ci):
        if j in selfs: continue
        k=(-j)%ci
        pts=sorted(set([F(1),lam]+[x for I,_ in R[j]+R[k] for x in I if F(1)<x<lam]))
        m=max(Qf(R[j],t)+Qf(R[k],t)-t for t in pts)
        worst=m if worst is None else max(worst,m)
        E+=conv_int(R[j],R[k],F(1),lam)
    s=2 if ci%2==0 else 1
    T=r*s*(2*c-s)/(8*lam**2*c**3)*c*c
    return worst,E,T
print('odd c: exact 1 - LB/TotF and 1 - (LB + E)/TotF')
for a0,c0 in [(41,3),(61,3),(101,3),(201,3),(61,5),(101,5),(101,7)]:
    g,head,blue,cp,pf,LB,T=lb(a0,c0)
    worst,E,T2=free_pair(a0,c0); assert T2==T and worst<=0
    print(a0,c0,'1-LB/T=%.4e   1-(LB+E)/T=%.4e   E/T=%.4e   max(RRx-BBx) on [1,L]=%.2e'%(
        float(1-LB/T),float(1-(LB+E)/T),float(E/T),float(worst)),flush=True)
print('even c: E/TotF and the sign of RRx-BBx on [1, Lambda]')
for a0,c0 in [(41,4),(61,4),(101,4),(61,6),(101,6)]:
    worst,E,T=free_pair(a0,c0)
    print(a0,c0,'E/T=%.4e   max(RRx-BBx) on [1,L]=%.2e %s'%(float(E/T),float(worst),'OK' if worst<=0 else 'FAIL'),flush=True)
