"""Splits the family J at fixed gamma into head (A0 terms), tail (T0, A1, T1, T2 terms) and rest; minimises each block
exactly and writes head+rest and tail_min in the basis gamma^2, (1 - 2 gamma)^2, gamma (1 - 2 gamma)."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
import sympy as sp
import pairfam_symbolic_c as M
from pairfam_formula import family
a,c=M.a,M.c; g=sp.Symbol('g')
for a0,c0,ns in [(41,3,1),(41,4,2)]:
    prm,_=family(a0,c0); P=M.P; B0,A0,T0,A1,T1,T2=P
    Js=sp.expand(M.J_sym(ns,{a:a0,c:c0,**dict(zip(P,[float(x) for x in prm]))}))
    Jg=sp.expand(Js.subs(B0,sp.solve(B0-(B0-A0)/a-g,B0)[0]))
    pol=sp.Poly(Jg,A0,T0,A1,T1,T2,g)
    head=0; tail=0; rest=0
    for mon,co in pol.terms():
        co=sp.factor(co)
        if co==0: continue
        t=co*sp.Mul(*[v**e for v,e in zip((A0,T0,A1,T1,T2,g),mon)])
        if mon[0]>0:
            assert sum(mon[1:5])==0, mon
            head+=t
        elif sum(mon[1:5])>0: tail+=t
        else: rest+=t
    assert not rest.has(A0) and not any(rest.has(x) for x in (T0,T1,T2,A1))
    hs=sp.solve(sp.diff(head,A0),A0)[0]; Hm=sp.factor(head.subs(A0,hs))
    TV=[T0,A1,T1,T2]; ts=sp.solve([sp.diff(tail,x) for x in TV],TV,dict=True)[0]; Tm=sp.factor(sp.simplify(tail.subs(ts)))
    HG=sp.factor(sp.expand(Hm+rest))
    print('parity',ns); print('  head+rest(g) =',HG); print('  tail_min(g) =',Tm)
    print('  tail_min at g=1/2:',sp.factor(Tm.subs(g,sp.Rational(1,2))))
    for x in TV: print('  ',x,'=',sp.factor(ts[x]))
    def basis(e):
        q2,q1,q0=[sp.factor(x) for x in sp.Poly(sp.expand(e),g).all_coeffs()]
        Y=q0; Z=sp.factor(q1+4*Y); X=sp.factor(q2-4*Y+2*Z); return X,Y,Z
    for name,e in (('head+rest',HG),('tail_min',Tm)):
        X,Y,Z=basis(e); print('  ',name,': X =',X,'| Y =',Y,'| Z =',Z)
