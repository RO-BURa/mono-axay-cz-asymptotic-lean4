"""Closed forms (from pairfam_symbolic_c.py) of the refined pairing family's optimal breakpoints and
value ratio* = (min family J)/(leading term), for odd c (one self class) and even c (two self classes)."""
from fractions import Fraction as F

def odd(a, c):
    a, c = F(a), F(c)
    D = (8*a**6*c + 8*a**6 + 16*a**5*c**2 + 8*a**5*c - 8*a**5 + 14*a**4*c**3 - 6*a**4*c**2 - 8*a**4*c
         + 8*a**3*c**4 - 8*a**3*c**3 - 2*a**3*c**2 + 2*a**3*c + 6*a**2*c**5 - 9*a**2*c**4 + 4*a**2*c**3
         + 2*a*c**6 - 4*a*c**5 + 2*a*c**4 - c**6 + 2*c**5 - c**4)
    Q = 4*a**2*c - 2*a**2 + 2*a*c**2 - a*c - c**2 + c
    B0 = a**3*(2*a + c)**2*(c + 1)*(a + c - 1)/D
    A0 = 2*a**4*(2*a + c)*(c + 1)*(a + c - 1)/D
    T0 = a*c**2*(a + c - 1)*Q/D
    A1 = 2*a**3*(c + 1)*(a + c - 1)*(4*a**2 + 2*a*c - c)/D
    T1 = a*c*(2*a**2 + a*c + c**2 - c)*Q/D
    r = 4*a**3*(c + 1)*(a + c - 1)*Q/((2*c - 1)*D)
    return (B0, A0, T0, A1, T1, T0), r

def even(a, c):
    a, c = F(a), F(c)
    D = (4*a**6*c + 8*a**6 + 10*a**5*c**2 + 16*a**5*c - 8*a**5 + 10*a**4*c**3 - 16*a**4*c + 8*a**3*c**4
         - 13*a**3*c**3 - 8*a**3*c**2 + 4*a**3*c + 6*a**2*c**5 - 12*a**2*c**4 + 8*a**2*c**3 + 2*a*c**6
         - 8*a*c**5 + 8*a*c**4 - c**6 + 4*c**5 - 4*c**4)
    Q = 2*a**2*c - 2*a**2 + 2*a*c**2 - 2*a*c - c**2 + 2*c
    B0 = a**3*(a + c)**2*(c + 2)*(2*a + c - 2)/D
    A0 = a**4*(a + c)*(c + 2)*(2*a + c - 2)/D
    T0 = a*c**2*(2*a + c - 2)*Q/D
    A1 = a**3*(c + 2)*(2*a + c - 2)*(2*a**2 + 2*a*c - c)/D
    T1 = a*c*(2*a**2 + 2*a*c + c**2 - 2*c)*Q/D
    r = a**3*(c + 2)*(2*a + c - 2)*Q/((c - 1)*D)
    return (B0, A0, T0, A1, T1, T0), r

def family(a, c):
    return odd(a, c) if c % 2 else even(a, c)
