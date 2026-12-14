"""Tail block of the fixed-gamma family (variables T0, A1, T1, T2): exact Hessian (from family_blocks_sym.py),
positive definiteness for all a >= 2c+1, c >= 3 (odd) / c >= 4 (even) by leading minors whose numerators,
after a = 2c+1+u and c = c_min+v, have only nonnegative coefficients; and the exact tail minimiser."""
import sympy as sp
a,c,g,u,v=sp.symbols('a c g u v')
def blocks(s):
    k=c-1 if s==1 else c-2
    if s==1:
        H=[[(2*a**2+a*c+c**2-c)/(a**3*c**2),k/(a**2*c**2),0,0],
           [k/(a**2*c**2),(2*a+c)*k/(2*a**2*c**2),k**2/(2*a**2*c**2),k**2/(2*a**2*c**2)],
           [0,k**2/(2*a**2*c**2),k*(a+c-1)/(2*a**3*c),0],
           [0,k**2/(2*a**2*c**2),0,k*(2*a**2+a*c+c**2-c)/(2*a**3*c**2)]]
        L=[-(a+c-1)/(a**2*c**2)+2*g/(a*c**2),-k/(a*c**2),-k*(a+c-1)/(2*a**2*c**2)+k*g/(a*c**2),-k*(a+c-1)/(2*a**2*c**2)+k*g/(a*c**2)]
    else:
        H=[[2*(2*a**2+2*a*c+c**2-2*c)/(a**3*c**2),2*k/(a**2*c**2),0,0],
           [2*k/(a**2*c**2),(a+c)*k/(a**2*c**2),k**2/(2*a**2*c**2),k**2/(2*a**2*c**2)],
           [0,k**2/(2*a**2*c**2),k*(2*a+c-2)/(2*a**3*c),0],
           [0,k**2/(2*a**2*c**2),0,k*(2*a**2+2*a*c+c**2-2*c)/(2*a**3*c**2)]]
        L=[-2*(2*a+c-2)/(a**2*c**2)+8*g/(a*c**2),-k/(a*c**2),-k*(2*a+c-2)/(2*a**2*c**2)+2*k*g/(a*c**2),-k*(2*a+c-2)/(2*a**2*c**2)+2*k*g/(a*c**2)]
    return sp.Matrix(H),sp.Matrix(L)
for s,cmin in ((1,3),(2,4)):
    H,L=blocks(s); ok=True
    for i in range(1,5):
        d=sp.factor(H[:i,:i].det(method='berkowitz'))
        num,den=sp.fraction(sp.together(d))
        P=sp.Poly(sp.expand(num.subs(a,2*c+1+u).subs(c,cmin+v)),u,v)
        Dn=sp.Poly(sp.expand(den.subs(a,2*c+1+u).subs(c,cmin+v)),u,v)
        ok&=all(x>=0 for x in P.coeffs()) and P.as_expr()!=0 and all(x>=0 for x in Dn.coeffs())
        print('s=%d minor %d:'%(s,i),d)
    print('s=%d leading minors positive for a >= 2c+1, c >= %d:'%(s,cmin),ok)
    x=-H.LUsolve(L); m=sp.factor((L.T*x)[0]/2)
    print('s=%d tail_min(g) = %s'%(s,m))
