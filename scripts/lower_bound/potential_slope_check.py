"""Checks Lemma P: the slope of the potential h of a J+ class, measured by exact first variations of J (Richardson),
against the closed formula a*[(2 rho - 1)/lam^2 + (2/a)(beta - r_{-j}(lam - xi))].  Usage: potential_slope_check.py a c seed"""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import J, family_cols, rsteps
from case_a_test import paint
from pairfam_formula import family
a,c,seed=map(int,sys.argv[1:4]); random.seed(seed)
prm,r=family(a,c); lam=F(a,c); w=F(1,a)
plus=[j for j in range(c) if (2*j)%c and 2*j<c]
p=[x*(1+F(random.randint(-150,150),1000)) for x in prm]; cols=family_cols(a,c,p)
for _ in range(3):
    j=random.randrange(c); wd=F(random.randint(1,150),1000); x0=F(random.randint(0,2200),1000)
    if random.random()<.6: cols[j]=(paint(cols[j][0],x0,min(lam,x0+wd),F(1,2)),cols[j][1])
    else: cols[j]=(cols[j][0],paint(cols[j][1],x0,min(lam,x0+wd),F(1,2)))
J0=J(a,c,cols); j=plus[0]; mu,q=cols[j]; nj=(-j)%c
R=[rsteps(m,qq,w,lam) for m,qq in cols]
def pv(st,y):
    for (x0,x1),v in st:
        if x0<=y<x1: return float(v)
    return 0.0
def conv(D1,D2,x):
    s=0.0
    for (I0,I1),v1 in D1:
        for (K0,K1),v2 in D2:
            L=min(I1,x-K0)-max(I0,x-K1)
            if L>0: s+=float(v1*v2*L)
    return s
B=[[(I,1-v) for I,v in rr] for rr in R]
def RRBB(t):
    t=F(t)
    return (sum(conv(R[k],R[(-k)%c],t) for k in range(c))/c, sum(conv(B[k],B[(-k)%c],t) for k in range(c))/c)
lamf=float(lam); wf=1/a
def hprime(x):  # predicted d/dxi of (dJ/d(delta eps)) * a c^2
    tau=x/lamf; rho=sum(pv(R[k],tau) for k in range(c))/c
    if x<1:
        cc=sum(pv([((m0,m1),v) for m0,m1,v in cols[k][0]],lamf*x) for k in range(c))/c; oneB=1-cc
    else:
        rr,bb=RRBB(x); oneB=1.0 if bb<=rr else 0.0
    return (a*c*c)*(1/c**2)*((2*rho-1)/lamf**2 + 2*wf*(oneB - pv(R[nj],lamf-x)))
def lin(xi):
    vals=[]
    for e in (F(1,1000),F(1,2000)):
        cur=[t[2] for t in mu if t[0]<=xi+e/2<t[1]][0]; d=F(1,2) if cur<=F(1,2) else F(-1,2)
        c2=list(cols); c2[j]=(paint(mu,xi,xi+e,cur+d),q); vals.append((J(a,c,c2)-J0)/(d*e))
    return 2*vals[1]-vals[0]
for x1,x2 in [(F(1,10),F(7,10)),(F(3,10),F(9,10)),(F(12,10),F(18,10))]:
    n=400; pred=sum(hprime(float(x1)+(k+.5)*float(x2-x1)/n) for k in range(n))/n
    print(a,c,'measured',float((lin(x2)-lin(x1))/(x2-x1)*a*c*c),'predicted',pred)
