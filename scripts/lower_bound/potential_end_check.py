"""Lemma P at the end: for a multiple of class j at position lam - xi, checks the slope of the first variation h
(exact, Richardson) against a c^2 h'(xi) = 2 (r_{-j}(xi) - 1[BB <= RR](lam - xi)) + c^2 (1 - 2 rho(1 - xi/lam)) / a,
rho = mean red density.  Usage: potential_end_check.py a c seed"""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import J, family_cols, rsteps
from case_a_test import paint
from pairfam_formula import family
a,c,seed=map(int,sys.argv[1:4]); random.seed(seed)
prm,r=family(a,c); lam=F(a,c); w=F(1,a)
p=[x*(1+F(random.randint(-150,150),1000)) for x in prm]; cols=family_cols(a,c,p)
for _ in range(3):
    j=random.randrange(c); wd=F(random.randint(1,150),1000); x0=F(random.randint(0,2200),1000)
    if random.random()<.6: cols[j]=(paint(cols[j][0],x0,min(lam,x0+wd),F(1,2)),cols[j][1])
    else: cols[j]=(cols[j][0],paint(cols[j][1],x0,min(lam,x0+wd),F(1,2)))
J0=J(a,c,cols); R=[rsteps(m,qq,w,lam) for m,qq in cols]; B=[[(I,1-v) for I,v in rr] for rr in R]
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
def RRBB(t):
    t=F(t); return (sum(conv(R[k],R[(-k)%c],t) for k in range(c))/c, sum(conv(B[k],B[(-k)%c],t) for k in range(c))/c)
lamf=float(lam)
def hprime(j,xi):
    rho=sum(pv(R[k],1-xi/lamf) for k in range(c))/c; rr,bb=RRBB(lamf-xi)
    return 2*(pv(R[(-j)%c],xi)-(1.0 if bb<=rr else 0.0))+c*c*(1-2*rho)/a
def h(j,x):
    vals=[]
    for e in (F(1,1000),F(1,2000)):
        mu,q=cols[j]; cur=[t[2] for t in mu if t[0]<=x+e/2<t[1]][0]; d=F(1,2) if cur<=F(1,2) else F(-1,2)
        c2=list(cols); c2[j]=(paint(mu,x,x+e,cur+d),q); vals.append((J(a,c,c2)-J0)/(d*e))
    return 2*vals[1]-vals[0]
for j in range(c):
    for x1,x2 in [(F(1,10),F(6,10)),(F(7,10),F(13,10)),(F(14,10),F(19,10))]:
        n=200; pred=sum(hprime(j,float(x1)+(k+.5)*float(x2-x1)/n) for k in range(n))/n
        meas=float((h(j,lam-x2)-h(j,lam-x1))/(x2-x1)*a*c*c)
        print(a,c,'class',j,'xi in [%s,%s]'%(x1,x2),'measured %.6f predicted %.6f'%(meas,pred))
