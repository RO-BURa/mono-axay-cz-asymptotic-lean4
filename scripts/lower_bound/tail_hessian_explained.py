"""Explains every diagonal entry of the tail Hessian (family_blocks_sym.py) by the hand formulas:
end entries from Lemma P at the end, a c^2 h' = 2 r_{-j}(0) + c^2 (1 - 2 rho(1)) / a, times the number of classes;
A1A1 from the pair BB saving (1/c)(2m/c) w plus the z cost m s/(c^3 lam^2). Checks odd and even c."""
import sympy as sp
a,c=sp.symbols('a c',positive=True)
for s,ent in ((1,{'T0T0':(2*a**2+a*c+c**2-c)/(a**3*c**2),'T1T1':(c-1)*(a+c-1)/(2*a**3*c),
                  'T2T2':(c-1)*(2*a**2+a*c+c**2-c)/(2*a**3*c**2),'A1A1':(2*a+c)*(c-1)/(2*a**2*c**2)}),
              (2,{'T0T0':2*(2*a**2+2*a*c+c**2-2*c)/(a**3*c**2),'T1T1':(c-2)*(2*a+c-2)/(2*a**3*c),
                  'T2T2':(c-2)*(2*a**2+2*a*c+c**2-2*c)/(2*a**3*c**2),'A1A1':(a+c)*(c-2)/(a**2*c**2)})):
    m=(c-s)/2; w=1/a; lam=a/c
    rho1=m*(1-w)/c                      # mean red density at position 1: only the J+ non-multiples are red
    slope=lambda r: (2*r+c**2*(1-2*rho1)/a)/(a*c**2)
    pred={'T0T0':s*slope(1),'T1T1':m*slope(0),'T2T2':m*slope(1),'A1A1':(1/c)*(2*m/c)*w+m*s/(c**3*lam**2)}
    for k in ent: print('s=%d %s'%(s,k),'difference:',sp.simplify(ent[k]-pred[k]))

# Off-diagonal entries: every coupling between an end window and a start-side variable is
# (number of end classes) * E * dP(1), with E = 1/(a c) the z cost of unit end mass per unit of P(1),
# and dP(1) = (2/c) * (rise of the summed red mass Q_j(1) over the classes, per unit of the start variable).
# gamma raises Q of the s self classes by 1 each (balance point), A1 raises Q of the m J+ classes by w each.
print('off-diagonal entries:')
for s,ent in ((1,{'T0A1':(c-1)/(a**2*c**2),'A1T1':(c-1)**2/(2*a**2*c**2),'A1T2':(c-1)**2/(2*a**2*c**2),
                  'T0g':2/(a*c**2),'T1g':(c-1)/(a*c**2),'T2g':(c-1)/(a*c**2)}),
              (2,{'T0A1':2*(c-2)/(a**2*c**2),'A1T1':(c-2)**2/(2*a**2*c**2),'A1T2':(c-2)**2/(2*a**2*c**2),
                  'T0g':8/(a*c**2),'T1g':2*(c-2)/(a*c**2),'T2g':2*(c-2)/(a*c**2)})):
    m=(c-s)/2; w=1/a; E=1/(a*c)
    dPA=2*m*w/c; dPg=2*s/c
    pred={'T0A1':s*E*dPA,'A1T1':m*E*dPA,'A1T2':m*E*dPA,'T0g':s*E*dPg,'T1g':m*E*dPg,'T2g':m*E*dPg}
    for k in ent: print('s=%d %s'%(s,k),'difference:',sp.simplify(ent[k]-pred[k]))
