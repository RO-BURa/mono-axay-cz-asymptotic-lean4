# Prepared with an AI Assistant.
# Check of ThetaBlueLin / PairEndL.cost_ge_odd_front_endL / PairEndEL.cost_ge_even_front_endL.
# Exact rational arithmetic throughout (epsilon = 0 on the families).
#  * LBold: the v49 bound (blue constant theta K (1-2g)^2/(2(K+theta)));
#  * LB:    the v50 bound, with blueLin = int_{2g}^1 (theta(1-mu(L w))(w-2g) + K mu(L w)(1-w)) dw;
#  * true:  the exact cost of the colouring (cont_step_exact.J * c^2).
# On the fixed families LB equals the true cost exactly; along the self end window T0 the new
# bound is smallest at the family value.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from pairfam_formula import family
from cont_step_exact import rsteps, family_cols, conv_int
import cont_step_exact as cse
def simpson(f,u,v):
    if v<=u: return F(0)
    d=(v-u)/4; return (v-u)*(2*f(u+d)-f(u+2*d)+2*f(u+3*d))/3
def pw_int(f,pts,u,v):
    """integral of f, polynomial of degree <= 3 between consecutive pts, on [u,v]"""
    cs=sorted(set([u,v]+[p for p in pts if u<p<v]))
    return sum(simpson(f,s,t) for s,t in zip(cs,cs[1:]))
def lb_odd(a0,c0,prm=None):
    prm0,r=family(a0,c0)
    if prm is None: prm=prm0
    cols=family_cols(a0,c0,prm)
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
    Blin=pw_int(lambda om:(s/c)*(1-mus(0,om))*(om-2*g)+mus(0,om)*K*(1-om),allp+bmu,2*g,F(1))
    E=F(0)
    for j in range(1,ci):
        E+=conv_int(R[j],R[(-j)%ci],F(1),lam)
    LBold=head+blue+cp+pf+E
    LB=head+Blin+cp+pf+E
    true=cse.J(a0,c0,cols)*c0*c0
    return LBold,LB,true
def _unused_simpson(f,u,v):
    if v<=u: return F(0)
    d=(v-u)/4; return (v-u)*(2*f(u+d)-f(u+2*d)+2*f(u+3*d))/3
def _unused_pw_int(f,pts,u,v):
    cs=sorted(set([u,v]+[p for p in pts if u<p<v]))
    return sum(simpson(f,s,t) for s,t in zip(cs,cs[1:]))
def Qf(Rj,x): return sum(v*(min(x,I[1])-I[0]) for I,v in Rj if I[0]<x)
def lb_even(a0,c0,prm=None):
    prm0,r=family(a0,c0)
    if prm is None: prm=prm0
    cols=family_cols(a0,c0,prm)
    a,c=F(a0),F(c0); ci=c0; h=ci//2; lam,w=a/c,1/a; s=2
    R=[rsteps(mu,q,w,lam) for mu,q in cols]
    def Q0(x): return (Qf(R[0],x)+Qf(R[h],x))/2
    def P(om): return 2*Q0(om)-om
    bR=sorted(set(x for k in (0,h) for I,_ in R[k] for x in I))
    g=None
    for u,v in zip(bR,bR[1:]):
        # Q0 linear on [u,v]: Q0(2g)=g
        qu,qv=Q0(u),Q0(v); sl=(qv-qu)/(v-u)
        if 2*sl-1!=0:
            gg=(sl*u-qu)/(2*sl-1)
            if u<=2*gg<=v and F(2,5)<=gg<F(1,2): g=gg
    assert g is not None
    def stepval(st,x):
        for s_ in st:
            if s_[0]<=x<s_[1]: return F(s_[2])
        return F(st[-1][2])
    def mus(k,om): return stepval(cols[k][0],om*lam)
    J=[j for j in range(1,ci) if j!=h]
    def eta(om): return sum(mus(j,om) for j in J)/len(J)
    def nu(om): return sum(mus(k,om) for k in range(ci))/c
    bmu=sorted(set(x/lam for m,q in cols for s_ in m for x in s_[:2] if x/lam<=1))
    pts=sorted(set(bmu+[x for x in bR if x<=1]+[F(0),F(1)]))
    roots=[]
    for u,v in zip(pts,pts[1:]):
        pu,pv=P(u),P(v)
        if pu*pv<0: roots.append(u+(v-u)*pu/(pu-pv))
    pts=sorted(set(pts+roots))
    x0=max(g/8,1/lam); allp=pts+[x0,2*g,1/lam]
    cp=pw_int(lambda om: eta(om)*om,allp,1/lam,x0)+pw_int(lambda om: eta(om)*P(om),allp,x0,2*g)\
      +pw_int(lambda om: eta(om)*max(P(om),0)+(1-eta(om))*max(-P(om),0),allp,2*g,F(1))
    th=s/c; K=2*lam*lam/a
    head=s*c*g*g/(2*a*a+s*c*(a-1))
    mbar=lambda om:(mus(0,om)+mus(h,om))/2
    Blin=pw_int(lambda om: th*(1-mbar(om))*(om-2*g)+mbar(om)*K*(1-om),allp,2*g,F(1))
    blue=th*K*(1-2*g)**2/(2*(K+th))
    def W(x): return pw_int(lambda om: 1-nu(om),bmu,x,F(1))
    A=2/a; kap=2*(1-2/c)/(2*(h-1)*lam*lam)
    wp=sorted(set(bmu+[F(0),F(1)])); cr=[]
    for u,v in zip(wp,wp[1:]):
        du=A*W(u)-kap*u; dv=A*W(v)-kap*v
        if du*dv<0: cr.append(u+(v-u)*du/(du-dv))
    pf=(h-1)*pw_int(lambda x: min(A*W(x),kap*x),wp+cr,F(0),F(1))
    E=F(0)
    for j in range(1,h):
        for jj in (j,ci-j):
            k=(-jj)%ci
            E+=conv_int(R[jj],R[k],F(1),lam)
    LBold=2*(head+blue+(1-2/c)*cp)+pf+E
    LB=2*(head+Blin+(1-2/c)*cp)+pf+E
    true=cse.J(a0,c0,cols)*c0*c0
    return LBold,LB,true

def show(a0,c0,fn,tag=''):
    try: LBold,LB,T=fn(a0,c0)
    except AssertionError: print(a0,c0,'gamma outside [2/5,1/2)'); return
    print(a0,c0,tag,'v49: 1-LB/T=%.4e   v50: 1-LB/T=%.4e'%(float(1-LBold/T),float(1-LB/T)),flush=True)
print('odd c (families)')
for a0,c0 in [(41,3),(61,3),(101,3),(201,3),(61,5),(101,5),(101,7),(201,5)]: show(a0,c0,lb_odd)
print('even c (families)')
for a0,c0 in [(61,4),(101,4),(201,4),(101,6),(201,6),(201,8)]: show(a0,c0,lb_even)
print('self end window T0 at (61,3): v50 bound and true cost')
prm0,_=family(61,3)
for f in [0,F(1,2),1,2,4,10]:
    p=list(prm0); p[2]=prm0[2]*F(f)
    LBold,LB,T=lb_odd(61,3,tuple(p))
    print('T0 x%-4s'%str(f),'v49 bound=%.10e  v50 bound=%.10e  true=%.10e'%(float(LBold),float(LB),float(T)),flush=True)
