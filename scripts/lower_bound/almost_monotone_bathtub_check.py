"""Random check of Lemma 27.1 (almost monotone bathtub), exact rational arithmetic.
h' >= 0 off a set of length l, h' >= -e on it; mass-M colouring vs front-loaded one.
Checks  sum h (mu - mu*) >= -2 M e l  on a grid.  Prepared with an AI Assistant."""
import random, sys
from fractions import Fraction as F
def trial(rng,N=60):
    W=F(1); dx=W/N
    e=F(rng.randint(1,50),100); bad=set(rng.sample(range(N),rng.randint(0,N//4)))
    hp=[(-e*F(rng.randint(0,100),100) if i in bad else F(rng.randint(0,100),100)) for i in range(N)]
    h=[];v=F(0)
    for i in range(N): v+=hp[i]*dx; h.append(v)
    l=len(bad)*dx
    mu=[F(rng.randint(0,10),10) for _ in range(N)]; M=sum(mu)*dx
    ms=[];rem=M
    for i in range(N):
        t=min(F(1),rem/dx); ms.append(t); rem-=t*dx
    lhs=sum(h[i]*(mu[i]-ms[i]) for i in range(N))*dx
    return lhs+2*M*e*l, lhs, M*e*l
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
worst=None
for k in range(int(sys.argv[2]) if len(sys.argv)>2 else 300):
    s,l,b=trial(rng)
    assert s>=0,(s,l,b)
    r=(l/b) if b>0 else None
    if r is not None and (worst is None or r<worst): worst=r
print("all passed; worst lhs/(M e l) =",float(worst))
# adversarial: h falls by e*l on [0,l], flat after; mu sits just after the drop
def adv(N=100,L=30,Mi=20):
    dx=F(1,N); e=F(1); h=[];v=F(0)
    for i in range(N):
        v+=(-e if i<L else 0)*dx; h.append(v)
    mu=[F(1) if L<=i<L+Mi else F(0) for i in range(N)]; ms=[F(1) if i<Mi else F(0) for i in range(N)]
    M=Mi*dx; l=L*dx
    lhs=sum(h[i]*(mu[i]-ms[i]) for i in range(N))*dx
    return lhs/(M*e*l)
print("adversarial lhs/(M e l) =",float(adv()),"(bound -2)")
