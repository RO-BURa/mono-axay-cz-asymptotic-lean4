import sympy as sp
a,c,e,g,m=sp.symbols('a c e g m')
def forms(par):
    if par=='odd':
        Den=(8*a**6*c + 8*a**6 + 16*a**5*c**2 + 8*a**5*c - 8*a**5 + 14*a**4*c**3 - 6*a**4*c**2 - 8*a**4*c
         + 8*a**3*c**4 - 8*a**3*c**3 - 2*a**3*c**2 + 2*a**3*c + 6*a**2*c**5 - 9*a**2*c**4 + 4*a**2*c**3
         + 2*a*c**6 - 4*a*c**5 + 2*a*c**4 - c**6 + 2*c**5 - c**4)
        Q=4*a**2*c - 2*a**2 + 2*a*c**2 - a*c - c**2 + c
        NB=a**3*(2*a + c)**2*(c + 1)*(a + c - 1); NA0=2*a**4*(2*a + c)*(c + 1)*(a + c - 1)
        NT0=a*c**2*(a + c - 1)*Q; NA1=2*a**3*(c + 1)*(a + c - 1)*(4*a**2 + 2*a*c - c); NT1=a*c*(2*a**2 + a*c + c**2 - c)*Q
        cs=2*g+1
    else:
        Den=(4*a**6*c + 8*a**6 + 10*a**5*c**2 + 16*a**5*c - 8*a**5 + 10*a**4*c**3 - 16*a**4*c + 8*a**3*c**4
         - 13*a**3*c**3 - 8*a**3*c**2 + 4*a**3*c + 6*a**2*c**5 - 12*a**2*c**4 + 8*a**2*c**3 + 2*a*c**6
         - 8*a*c**5 + 8*a*c**4 - c**6 + 4*c**5 - 4*c**4)
        Q=2*a**2*c - 2*a**2 + 2*a*c**2 - 2*a*c - c**2 + 2*c
        NB=a**3*(a + c)**2*(c + 2)*(2*a + c - 2); NA0=a**4*(a + c)*(c + 2)*(2*a + c - 2)
        NT0=a*c**2*(2*a + c - 2)*Q; NA1=a**3*(c + 2)*(2*a + c - 2)*(2*a**2 + 2*a*c - c); NT1=a*c*(2*a**2 + 2*a*c + c**2 - 2*c)*Q
        cs=2*g+2
    asub=2*cs+1+e
    L=a*Den; LT1=L-c*NT1; LT0=L-c*NT0
    defs=dict(Den=Den,NB=NB,NA0=NA0,NA1=NA1,LT1=LT1,LT0=LT0)
    S=lambda x: sp.expand(x.subs(c,cs).subs(a,asub))
    out={}
    for k,v in defs.items():
        p=sp.Poly(S(v),e,g)
        assert all(cf>=0 for cf in p.coeffs()),(par,k)
        out[k]=p
    facts={'F1':(1,L),'F2':(2*c*NB,L),'F3':(c*NB+c*NA0,L),'F4':(2*c*NA0,L),'F5':(c*NA0,LT0),
      'F6':(c*NA1,LT1),'F7':(LT1,LT0),'F8':(LT0,L),'F9':(1,LT1),'F10':(L+1,c*NA0+LT0),
      'F11':(L+1,LT1+LT0),'F12':(c*c*NA1,a*c*NA0),'F13':(c*LT0,a*LT1)}
    wit={}
    for k,(lo,hi) in facts.items():
        p=sp.Poly(S(hi-lo),e,g)
        neg=[cf for cf in p.coeffs() if cf<0]
        assert not neg,(par,k)
        wit[k]=p
    return out,wit,cs,asub,Den,Q,NT0,NT1
def lean(p):
    terms=[]
    for (i,j),cf in zip(p.monoms(),p.coeffs()):
        t=str(cf)
        if i: t+='*e'+('^%d'%i if i>1 else '')
        if j: t+='*g'+('^%d'%j if j>1 else '')
        terms.append(t)
    return ' + '.join(terms) if terms else '0'
if __name__=='__main__':
    for par in ['odd','even']:
        out,wit,*_=forms(par)
        for k,p in out.items(): print(par,k,len(p.coeffs()),p.total_degree())
        for k,p in wit.items(): print(par,k,len(p.coeffs()), 'const',p.coeff_monomial(1))
