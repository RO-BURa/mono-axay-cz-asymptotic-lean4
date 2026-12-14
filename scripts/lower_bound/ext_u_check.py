# Prepared with an AI Assistant.
# Check of ExtSplit / ThetaBlueU / PairEndU.cost_ge_odd_front_endU (the v51 bound), odd c.
# Exact rational arithmetic.
#  * LB50: the v50 bound (blueLin), eps from the colouring;
#  * extU: (2/a) int_{L u}^{2 L g} mu0(p) Q(r0)(L - p) dp, where u >= 1/2 is the smallest point
#          with RRe <= BBe on [L u, L] (the hypothesis hext of H5thetaU);
#  * LB51 = LB50 + extU.
# Part 1: on the fixed families u = 1/2, extU = 0 and LB51 equals the true cost exactly.
# Part 2: random local changes of the family (flips of mu / q steps); the v50 bound alone can drop
#         below the family value (self colour flipped just below 2 L g), the v51 bound never does.
# usage: python3 ext_u_check.py [N seed]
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

def trial(a0,c0,base,lam):
    cols=[(list(m),list(q)) for m,q in base]; desc=[]
    for _ in range(random.choice([1,1,2,3])):
        k=random.randrange(c0); which=random.choice([0,1])
        ln=F(random.choice([1,2,5,10,20,50,100,300]),1000)
        pos=random.choice(['front','one','end','any'])
        if pos=='front': x=F(random.randint(0,1500),1000)
        elif pos=='one': x=lam*F(random.randint(800,1100),1000)
        elif pos=='end': x=lam-F(random.randint(0,400),1000)
        else: x=lam*F(random.randint(0,999),1000)
        x=max(F(0),min(x,lam-ln)); y=x+ln
        cols[k]=(flip(cols[k][0],x,y),cols[k][1]) if which==0 else (cols[k][0],flip(cols[k][1],x,y))
        desc.append((k,'mq'[which],float(x),float(ln)))
    return cols,desc
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 60
    seed=int(sys.argv[2]) if len(sys.argv)>2 else 1
    print('Part 1: fixed families')
    for a0,c0 in [(41,3),(61,3),(101,3),(201,3),(61,5),(101,5),(201,5),(101,7)]:
        prm,_=family(a0,c0); base=family_cols(a0,c0,prm)
        T=cse.J(a0,c0,base)*c0*c0
        LB,g=lbL(a0,c0,base); ex,u=extra_odd(a0,c0,base,g)
        print('  a=%d c=%d  u=%s  extU=%s  1-LB51/T=%s'%(a0,c0,u,ex,1-(LB+ex)/T))
    print('Part 2: random changes, N=%d per case, seed=%d'%(N,seed))
    for a0,c0 in [(61,3),(61,5),(101,3)]:
        random.seed(seed)
        prm,_=family(a0,c0); base=family_cols(a0,c0,prm); lam=F(a0,c0)
        T=cse.J(a0,c0,base)*c0*c0
        n=neg50=bigu=0; w50=w51=None
        for it in range(N):
            cols,desc=trial(a0,c0,base,lam)
            try: res=lbL(a0,c0,cols)
            except Exception: continue
            if res is None: continue
            LB,g=res; ex,u=extra_odd(a0,c0,cols,g)
            if ex is None: print('  hext fails',desc); continue
            n+=1; d50=float(LB/T-1); d51=float((LB+ex)/T-1)
            neg50+=d50<0; bigu+=u>F(1,2)
            w50=d50 if w50 is None else min(w50,d50); w51=d51 if w51 is None else min(w51,d51)
        print('  a=%d c=%d: %d trials, v50 below family in %d, u>1/2 in %d; min LB50/Tfam-1=%.3e, min LB51/Tfam-1=%.3e'%(a0,c0,n,neg50,bigu,w50,w51),flush=True)
