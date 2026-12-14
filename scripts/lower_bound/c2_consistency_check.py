"""Checks that, at c = s = 2, remaining'(gamma) + kappa_c gamma^2 + min over T0 of the tail equals the case-A bound of the
exact c = 2 proof, (1/2)(2 g^2/(a^2 + 2a - 2) + a (1 - 2g)^2/(2(a + 2))), identically in a and g."""
import sympy as sp
a,g=sp.symbols('a g',positive=True)
c=2; s=2; w=1/a; B0=g/(1-w)
restp=(2*s*g**2/(a-1)**2+s*(2*w*B0*(1-2*B0)+(1-2*B0)**2/2))/c**2
kap=sp.Integer(s**2)/(c*(2*a**2+s*c*(a-1)))
H00=2*(2*a**2+2*a*c+c**2-2*c)/(a**3*c**2); L0=-2*(2*a+c-2)/(a**2*c**2)+8*g/(a*c**2)
F=restp+kap*g**2-L0**2/(2*H00)
target=(2*g**2/(a**2+2*a-2)+a*(1-2*g)**2/(2*(a+2)))/2
print('difference:',sp.simplify(F-target))
