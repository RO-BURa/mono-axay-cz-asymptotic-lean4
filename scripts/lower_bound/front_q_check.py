# Prepared with an AI Assistant.
# Check of PairEndQ.cost_ge_odd_front_endQ / PairEndEQ.cost_ge_even_front_endQ (the v52 bound).
# Exact rational arithmetic.
#  * lbL / lbE  : the v51 bound (pair front with the partner sup eps and the pointwise min);
#  * lbLQ2/lbEQ2: the v52 bound, pair front frontQ = (2/a) int (1-mu_j) What + kappa int mu_j x
#                 - (2/a) int_0^1 (1 - nu) Q(r_{c-j})  (no eps, no min);
#  * extra_odd / extra_even: the outer-pair charge extU of v51 (added to both).
# Part 1: on the fixed families both bounds equal the true cost exactly.
# Part 2: first variation.  Change one class (mu or q) on [x, x + 1e-6] at grid points x;
#   the v51 bound drops by an amount that does not vanish with the change (partner q on [0, 1]),
#   the v52 bound never decreases.
# Part 3: random local and wide changes: the v52 bound never falls below the family value.
# usage: python3 front_q_check.py [G N seed]
import os, sys, random; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from pairfam_formula import family
from cont_step_exact import rsteps, family_cols, conv_int
import cont_step_exact as cse
def simpson(f,u,v):
    if v<=u: return F(0)
    d=(v-u)/4; return (v-u)*(2*f(u+d)-f(u+2*d)+2*f(u+3*d))/3
def pw_int(f,pts,u,v):
    cs=sorted(set([u,v]+[p for p in pts if u<p<v]))
    return sum(simpson(f,s,t) for s,t in zip(cs,cs[1:]))
def Qf(Rj,x): return sum(v*(min(x,I[1])-I[0]) for I,v in Rj if I[0]<x)
def pl_pos_int(f,pts,u,v):
    """int_u^v max(f,0) for f piecewise linear with breaks in pts"""
    cs=sorted(set([u,v]+[p for p in pts if u<p<v])); tot=F(0)
    for s,t in zip(cs,cs[1:]):
        fs,ft=f(s),f(t)
        if fs>=0 and ft>=0: tot+=(fs+ft)*(t-s)/2
        elif fs>0: r=s+(t-s)*fs/(fs-ft); tot+=fs*(r-s)/2
        elif ft>0: r=s+(t-s)*fs/(fs-ft); tot+=ft*(t-r)/2
    return tot
def lbL(a0,c0,cols):
    a,c=F(a0),F(c0); ci=c0; lam,w=a/c,1/a; h=(ci-1)//2; s=1
    R=[rsteps(mu,q,w,lam) for mu,q in cols]
    bR0=[x for I,_ in R[0] for x in I]
    def Q0(x): return Qf(R[0],x)
    def P(om): return 2*Q0(om)-om
    g=None
    for I,v in R[0]:
        if 2*v-1!=0:
            gg=(v*I[0]-Q0(I[0]))/(2*v-1)
            if I[0]<=2*gg<=I[1] and F(2,5)<=gg<F(1,2): g=gg
    if g is None: return None
    def stepval(st,x):
        for s_ in st:
            if s_[0]<=x<s_[1]: return F(s_[2])
        return F(st[-1][2])
    def mus(k,om): return stepval(cols[k][0],om*lam)
    def eta(om): return sum(mus(j,om) for j in range(1,ci))/(ci-1)
    def nu(om): return sum(mus(k,om) for k in range(ci))/c
    bmu=sorted(set(x/lam for m,q in cols for s_ in m for x in s_[:2] if x/lam<=1))
    pts=sorted(set(bmu+[x for x in bR0 if x<=1]+[F(0),F(1)]))
    roots=[]
    for u,v in zip(pts,pts[1:]):
        pu,pv=P(u),P(v)
        if pu*pv<0: roots.append(u+(v-u)*pu/(pu-pv))
    pts=sorted(set(pts+roots))
    x0=max(g/8,1/lam); allp=pts+[x0,2*g,1/lam]
    cp=pw_int(lambda om: eta(om)*om,allp,1/lam,x0)+pw_int(lambda om: eta(om)*P(om),allp,x0,2*g)\
      +pw_int(lambda om: eta(om)*max(P(om),0)+(1-eta(om))*max(-P(om),0),allp,2*g,F(1))
    cp*=(1-1/c)
    head=s*c*g*g/(2*a*a+s*c*(a-1)); K=2*lam*lam/a
    Blin=pw_int(lambda om:(s/c)*(1-mus(0,om))*(om-2*g)+mus(0,om)*K*(1-om),allp+bmu,2*g,F(1))
    # eps: max of r_{c-j} on [0,1] for j=1..h
    eps=max(max([v for I,v in R[ci-j] if I[0]<1]+[F(0)]) for j in range(1,h+1))
    def W(x): return pw_int(lambda om: 1-nu(om),bmu,x,F(1))
    A=2*(1-eps)/a; kap=(1-1/c)/(2*h*lam*lam)
    wp=sorted(set(bmu+[F(0),F(1)])); cr=[]
    for u,v in zip(wp,wp[1:]):
        du=A*W(u)-kap*u; dv=A*W(v)-kap*v
        if du*dv<0: cr.append(u+(v-u)*du/(du-dv))
    pf=h*pw_int(lambda x: min(A*W(x),kap*x),wp+cr,F(0),F(1))
    E=F(0)
    for j in range(1,ci):
        k=(-j)%ci
        bp=[x for I,_ in R[j]+R[k] for x in I]
        E+=conv_int(R[j],R[k],F(1),lam)-pl_pos_int(lambda t: Qf(R[j],t)+Qf(R[k],t)-t,bp,F(1),lam)
    return head+Blin+cp+pf+E, g
def flip(st,x,y):
    """toggle the 0/1 step function st on [x,y)"""
    pts=sorted(set([s for s,_,_ in st]+[t for _,t,_ in st]+[x,y]))
    out=[]
    for s,t in zip(pts,pts[1:]):
        v=None
        for s_ in st:
            if s_[0]<=s<s_[1]: v=s_[2]
        if x<=s<y: v=1-v
        if out and out[-1][2]==v: out[-1]=(out[-1][0],t,v)
        else: out.append((s,t,v))
    return out

def extra_odd(a0,c0,cols,g):
    a,c=F(a0),F(c0); L=a/c; Y=L/2
    R0=rsteps(cols[0][0],cols[0][1],1/a,L)
    Q=lambda x: Qf(R0,x)
    br=sorted(set(x for I,_ in R0 for x in I))
    pts=sorted(set([Y,L]+[b for b in br if Y<b<L]+[b+Y for b in br if Y<b+Y<L]+[L-b for b in br if Y<L-b<L]))
    f=lambda w: (w-Y)-Q(w-Y)-(Q(w)-Q(Y))
    bad=[w for w in pts if f(w)<0]
    if bad and max(bad)>=L: return None,F(1)
    L1=min([w for w in pts if w>max(bad)]) if bad else Y   # f is linear between pts, f>=0 from here on
    # check the old hypothesis range [2Lg, L]
    if L1>2*L*g: return None,L1/L
    m=cols[0][0]
    def mu(p):
        for s_ in m:
            if s_[0]<=p<s_[1]: return F(s_[2])
        return F(m[-1][2])
    # integrand mu(p) Q(L-p): piecewise quadratic (Q(L-p) linear between breaks): Simpson exact
    bp=[s_[0] for s_ in m]+[s_[1] for s_ in m]+[L-b for b in br]
    ex=(2/a)*pw_int(lambda p: mu(p)*Q(L-p),bp,L1,2*L*g)
    return ex,L1/L

def lbE(a0,c0,cols):
    a,c=F(a0),F(c0); ci=c0; h=ci//2; lam,w=a/c,1/a; s=2
    R=[rsteps(mu,q,w,lam) for mu,q in cols]
    def Q0(x): return (Qf(R[0],x)+Qf(R[h],x))/2
    def P(om): return 2*Q0(om)-om
    bR=sorted(set(x for k in (0,h) for I,_ in R[k] for x in I))
    g=None
    for u,v in zip(bR,bR[1:]):
        qu,qv=Q0(u),Q0(v); sl=(qv-qu)/(v-u)
        if 2*sl-1!=0:
            gg=(sl*u-qu)/(2*sl-1)
            if u<=2*gg<=v and F(2,5)<=gg<F(1,2): g=gg
    if g is None: return None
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
    eps=max(max([v for I,v in R[ci-j] if I[0]<1]+[F(0)]) for j in range(1,h))
    def W(x): return pw_int(lambda om: 1-nu(om),bmu,x,F(1))
    A=2*(1-eps)/a; kap=2*(1-2/c)/(2*(h-1)*lam*lam)
    wp=sorted(set(bmu+[F(0),F(1)])); cr=[]
    for u,v in zip(wp,wp[1:]):
        du=A*W(u)-kap*u; dv=A*W(v)-kap*v
        if du*dv<0: cr.append(u+(v-u)*du/(du-dv))
    pf=(h-1)*pw_int(lambda x: min(A*W(x),kap*x),wp+cr,F(0),F(1))
    E=F(0)
    for j in range(1,h):
        for jj in (j,ci-j):
            k=(-jj)%ci
            bp=[x for I,_ in R[jj]+R[k] for x in I]
            E+=conv_int(R[jj],R[k],F(1),lam)-pl_pos_int(lambda t: Qf(R[jj],t)+Qf(R[k],t)-t,bp,F(1),lam)
    return 2*(head+Blin+(1-2/c)*cp)+pf+E, g
def extra_even(a0,c0,cols,g):
    a,c=F(a0),F(c0); L=a/c; Y=L/2; h=c0//2
    Rs=[rsteps(cols[k][0],cols[k][1],1/a,L) for k in (0,h)]
    br=sorted(set(x for R0 in Rs for I,_ in R0 for x in I))
    pts=sorted(set([Y,L]+[b for b in br if Y<b<L]+[b+Y for b in br if Y<b+Y<L]+[L-b for b in br if Y<L-b<L]))
    def f(wv):
        return sum((wv-Y)-Qf(R0,wv-Y)-(Qf(R0,wv)-Qf(R0,Y)) for R0 in Rs)/2
    bad=[x for x in pts if f(x)<0]
    if bad and max(bad)>=L: return None,F(1)
    L1=min([x for x in pts if x>max(bad)]) if bad else Y
    if L1>2*L*g: return None,L1/L
    ms=[cols[k][0] for k in (0,h)]
    def mu(m,p):
        for s_ in m:
            if s_[0]<=p<s_[1]: return F(s_[2])
        return F(m[-1][2])
    bp=[s_[0] for m in ms for s_ in m]+[s_[1] for m in ms for s_ in m]+[L-b for b in br]
    ex=(2/a)*pw_int(lambda p: (mu(ms[0],p)*Qf(Rs[0],L-p)+mu(ms[1],p)*Qf(Rs[1],L-p))/2,bp,L1,2*L*g)
    return ex,L1/L

def lbLQ2(a0,c0,cols):
    a,c=F(a0),F(c0); ci=c0; lam,w=a/c,1/a; h=(ci-1)//2; s=1
    R=[rsteps(mu,q,w,lam) for mu,q in cols]
    bR0=[x for I,_ in R[0] for x in I]
    def Q0(x): return Qf(R[0],x)
    def P(om): return 2*Q0(om)-om
    g=None
    for I,v in R[0]:
        if 2*v-1!=0:
            gg=(v*I[0]-Q0(I[0]))/(2*v-1)
            if I[0]<=2*gg<=I[1] and F(2,5)<=gg<F(1,2): g=gg
    if g is None: return None
    def stepval(st,x):
        for s_ in st:
            if s_[0]<=x<s_[1]: return F(s_[2])
        return F(st[-1][2])
    def mus(k,om): return stepval(cols[k][0],om*lam)
    def eta(om): return sum(mus(j,om) for j in range(1,ci))/(ci-1)
    def nu(om): return sum(mus(k,om) for k in range(ci))/c
    bmu=sorted(set(x/lam for m,q in cols for s_ in m for x in s_[:2] if x/lam<=1))
    pts=sorted(set(bmu+[x for x in bR0 if x<=1]+[F(0),F(1)]))
    roots=[]
    for u,v in zip(pts,pts[1:]):
        pu,pv=P(u),P(v)
        if pu*pv<0: roots.append(u+(v-u)*pu/(pu-pv))
    pts=sorted(set(pts+roots))
    x0=max(g/8,1/lam); allp=pts+[x0,2*g,1/lam]
    cp=pw_int(lambda om: eta(om)*om,allp,1/lam,x0)+pw_int(lambda om: eta(om)*P(om),allp,x0,2*g)\
      +pw_int(lambda om: eta(om)*max(P(om),0)+(1-eta(om))*max(-P(om),0),allp,2*g,F(1))
    cp*=(1-1/c)
    head=s*c*g*g/(2*a*a+s*c*(a-1)); K=2*lam*lam/a
    Blin=pw_int(lambda om:(s/c)*(1-mus(0,om))*(om-2*g)+mus(0,om)*K*(1-om),allp+bmu,2*g,F(1))
    # eps: max of r_{c-j} on [0,1] for j=1..h
    eps=F(0)
    def pen(k):
        bq=[x for I,_ in R[k] for x in I if x<1]
        return (2/a)*pw_int(lambda om:(1-nu(om))*Qf(R[k],om),bmu+bq,F(0),F(1))
    def W(x): return pw_int(lambda om: 1-nu(om),bmu,x,F(1))
    A=2*(1-eps)/a; kap=(1-1/c)/(2*h*lam*lam)
    wp=sorted(set(bmu+[F(0),F(1)])); cr=[]
    for u,v in zip(wp,wp[1:]):
        du=A*W(u)-kap*u; dv=A*W(v)-kap*v
        if du*dv<0: cr.append(u+(v-u)*du/(du-dv))
    def stv(st,x):
        for s_ in st:
            if s_[0]<=x<s_[1]: return F(s_[2])
        return F(st[-1][2])
    def linj(j):
        bj=[x for s_ in cols[j][0] for x in s_[:2] if x<1]
        return pw_int(lambda x: A*(1-stv(cols[j][0],x))*W(x)+kap*stv(cols[j][0],x)*x,wp+bj,F(0),F(1))
    pf=sum(linj(j) for j in range(1,h+1))-sum(pen(ci-j) for j in range(1,h+1))
    E=F(0)
    for j in range(1,ci):
        k=(-j)%ci
        bp=[x for I,_ in R[j]+R[k] for x in I]
        E+=conv_int(R[j],R[k],F(1),lam)-pl_pos_int(lambda t: Qf(R[j],t)+Qf(R[k],t)-t,bp,F(1),lam)
    return head+Blin+cp+pf+E, g

def lbEQ2(a0,c0,cols):
    a,c=F(a0),F(c0); ci=c0; h=ci//2; lam,w=a/c,1/a; s=2
    R=[rsteps(mu,q,w,lam) for mu,q in cols]
    def Q0(x): return (Qf(R[0],x)+Qf(R[h],x))/2
    def P(om): return 2*Q0(om)-om
    bR=sorted(set(x for k in (0,h) for I,_ in R[k] for x in I))
    g=None
    for u,v in zip(bR,bR[1:]):
        qu,qv=Q0(u),Q0(v); sl=(qv-qu)/(v-u)
        if 2*sl-1!=0:
            gg=(sl*u-qu)/(2*sl-1)
            if u<=2*gg<=v and F(2,5)<=gg<F(1,2): g=gg
    if g is None: return None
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
    eps=F(0)
    def pen(k):
        bq=[x for I,_ in R[k] for x in I if x<1]
        return (2/a)*pw_int(lambda om:(1-nu(om))*Qf(R[k],om),bmu+bq,F(0),F(1))
    def W(x): return pw_int(lambda om: 1-nu(om),bmu,x,F(1))
    A=2*(1-eps)/a; kap=2*(1-2/c)/(2*(h-1)*lam*lam)
    wp=sorted(set(bmu+[F(0),F(1)])); cr=[]
    for u,v in zip(wp,wp[1:]):
        du=A*W(u)-kap*u; dv=A*W(v)-kap*v
        if du*dv<0: cr.append(u+(v-u)*du/(du-dv))
    def stv(st,x):
        for s_ in st:
            if s_[0]<=x<s_[1]: return F(s_[2])
        return F(st[-1][2])
    def linj(j):
        bj=[x for s_ in cols[j][0] for x in s_[:2] if x<1]
        return pw_int(lambda x: A*(1-stv(cols[j][0],x))*W(x)+kap*stv(cols[j][0],x)*x,wp+bj,F(0),F(1))
    pf=sum(linj(j) for j in range(1,h))-sum(pen(ci-j) for j in range(1,h))
    E=F(0)
    for j in range(1,h):
        for jj in (j,ci-j):
            k=(-jj)%ci
            bp=[x for I,_ in R[jj]+R[k] for x in I]
            E+=conv_int(R[jj],R[k],F(1),lam)-pl_pos_int(lambda t: Qf(R[jj],t)+Qf(R[k],t)-t,bp,F(1),lam)
    return 2*(head+Blin+(1-2/c)*cp)+pf+E, g


def _trial(a0,c0,base,lam,wide):
    cols=[(list(m),list(q)) for m,q in base]
    for _ in range(random.randint(1,6) if wide else random.choice([1,1,2,3])):
        k=random.randrange(c0); which=random.choice([0,1])
        if wide:
            ln=F(random.choice([5,20,100,300,700,1000,2000,3000]),1000); x=lam*F(random.randint(0,999),1000)
        else:
            ln=F(random.choice([1,2,5,10,20,50,100,300]),1000)
            pos=random.choice(['front','one','end','any'])
            if pos=='front': x=F(random.randint(0,1500),1000)
            elif pos=='one': x=lam*F(random.randint(800,1100),1000)
            elif pos=='end': x=lam-F(random.randint(0,400),1000)
            else: x=lam*F(random.randint(0,999),1000)
        x=max(F(0),min(x,lam-ln)); y=x+ln
        cols[k]=(flip(cols[k][0],x,y),cols[k][1]) if which==0 else (cols[k][0],flip(cols[k][1],x,y))
    return cols
def _bound(f,ex,a0,c0,cols):
    r=f(a0,c0,cols)
    if r is None: return None
    e,u=ex(a0,c0,cols,r[1])
    return None if e is None else r[0]+e
if __name__=='__main__':
    G=int(sys.argv[1]) if len(sys.argv)>1 else 40
    N=int(sys.argv[2]) if len(sys.argv)>2 else 60
    seed=int(sys.argv[3]) if len(sys.argv)>3 else 1
    cases=[(61,3),(61,4),(61,5),(101,3),(101,6)]
    print('Part 1: fixed families, 1 - bound/true')
    for a0,c0 in cases:
        prm,_=family(a0,c0); base=family_cols(a0,c0,prm); T=cse.J(a0,c0,base)*c0*c0
        o,n=((lbL,lbLQ2),extra_odd) if c0%2 else ((lbE,lbEQ2),extra_even), None
        f51,f52=o[0]; ex=o[1]
        print('  a=%d c=%d  v51: %s  v52: %s'%(a0,c0,1-_bound(f51,ex,a0,c0,base)/T,1-_bound(f52,ex,a0,c0,base)/T),flush=True)
    print('Part 2: first variation, d = 1e-6, %d grid points on [0, Lambda] plus 24 on [0, 1.2]'%G)
    d=F(1,10**6)
    for a0,c0 in cases[:3]:
        prm,_=family(a0,c0); base=family_cols(a0,c0,prm); lam=F(a0,c0); T=cse.J(a0,c0,base)*c0*c0
        (f51,f52),ex=((lbL,lbLQ2),extra_odd) if c0%2 else ((lbE,lbEQ2),extra_even)
        B51=_bound(f51,ex,a0,c0,base); B52=_bound(f52,ex,a0,c0,base)
        n=neg51=neg52=0; w51=w52=None
        for k in range(c0):
            for wh in (0,1):
                for x in [lam*F(2*i+1,2*G) for i in range(G)]+[F(2*i+1,40) for i in range(24)]:
                    cols=[(list(m),list(q)) for m,q in base]
                    cols[k]=(flip(cols[k][0],x,x+d),cols[k][1]) if wh==0 else (cols[k][0],flip(cols[k][1],x,x+d))
                    b51=_bound(f51,ex,a0,c0,cols); b52=_bound(f52,ex,a0,c0,cols)
                    if b51 is None or b52 is None: continue
                    m51=float((b51-B51)/d/T); m52=float((b52-B52)/d/T); n+=1
                    neg51+=m51<0; neg52+=m52<0
                    w51=m51 if w51 is None else min(w51,m51); w52=m52 if w52 is None else min(w52,m52)
        print('  a=%d c=%d: %d changes; negative rate v51 %d (min %.3e), v52 %d (min %.3e)'%(a0,c0,n,neg51,w51,neg52,w52),flush=True)
    print('Part 3: random changes, N=%d local + %d wide per case, seed=%d'%(N,N,seed))
    for a0,c0 in cases:
        random.seed(seed)
        prm,_=family(a0,c0); base=family_cols(a0,c0,prm); lam=F(a0,c0); T=cse.J(a0,c0,base)*c0*c0
        f52,ex=(lbLQ2,extra_odd) if c0%2 else (lbEQ2,extra_even)
        n=0; w=None
        for it in range(2*N):
            b=_bound(f52,ex,a0,c0,_trial(a0,c0,base,lam,it%2==1))
            if b is None: continue
            n+=1; v=float(b/T-1); w=v if w is None else min(w,v)
        print('  a=%d c=%d: %d changes, min v52/Tfam - 1 = %.3e'%(a0,c0,n,w),flush=True)
