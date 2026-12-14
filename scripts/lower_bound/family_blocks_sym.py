"""Exact second derivatives of the six-threshold family J after eliminating B0 by the balance point g (gamma):
shows that A0 couples only with g (head block) and T0, A1, T1, T2 only among themselves and with g (tail block).
Branch taken at (41, 3) (odd) and (41, 4) (even)."""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
import sympy as sp
import pairfam_symbolic_c as M
from pairfam_formula import family
for a0,c0,ns in [(41,3,1),(41,4,2)]:
    prm,_=family(a0,c0); P=M.P; B0,A0,T0,A1,T1,T2=P
    Js=sp.expand(M.J_sym(ns,{M.a:a0,M.c:c0,**dict(zip(P,[float(x) for x in prm]))}))
    g=sp.Symbol('g'); a,c=M.a,M.c
    Jg=sp.expand(Js.subs(B0,sp.solve(B0-(B0-A0)/a-g,B0)[0]))
    V=[A0,T0,A1,T1,T2,g]
    print('parity',ns)
    for i,u in enumerate(V):
        for v in V[i:]:
            e=sp.factor(sp.diff(Jg,u,v))
            if e!=0: print('  d2/d',u,v,'=',e)
    for u in V: print('  d/d',u,'at 0 =',sp.factor(sp.diff(Jg,u).subs({x:0 for x in V})))
