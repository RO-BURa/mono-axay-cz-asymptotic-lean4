"""Minimum of the relaxed continuum ratio when the non-multiples of the minus class are forced red on a window of
width theta (tailend: [lam - theta, lam]; tailstart: [lam - 2, lam - 2 + theta]; head: [0, theta]), from the family start.
Usage: structure_forced_cost.py a c N tailend|tailstart|head"""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
import numpy as np
from continuum import Model
from pairfam_c3 import col, ratio
from pairfam_formula import family
a,c,N=map(int,sys.argv[1:4]); where=sys.argv[4]
m=Model(a,c,N); lam=m.lam; xs=m.xi
prm=[float(x) for x in family(a,c)[0]]; mu0,q0=col(m,prm); base=ratio(m,m.J(mu0,q0))
# identify a minus class: q red-free near 0
minus=[j for j in range(c) if (2*j)%c and q0[j][xs<1].mean()<0.5][0]
def opt(mu,q,mask_q,vals,iters=3000):
    st=50.0/m.h; best=(np.inf,None,None)
    mu,q=mu.copy(),q.copy(); q[mask_q]=vals
    for it in range(iters):
        val,gmu,gq,rho=m.J(mu,q,grad=True)
        if val<best[0]: best=(val,mu.copy(),q.copy())
        nm,nq=np.clip(mu-st*gmu,0,1),np.clip(q-st*gq,0,1); nq[mask_q]=vals
        if m.J(nm,nq)<=val: mu,q=nm,nq; st*=1.1
        else: st*=0.5
        if st<1e-9: break
    return best
print(f'({a},{c}) family on grid {base:.5f}; minus class {minus}; forcing q_minus = 1 on {where}')
for th in [0.0,0.05,0.1,0.2,0.4]:
    mask=np.zeros((c,N),bool)
    if where=='tailstart': mask[minus]=(xs>=lam-2)&(xs<lam-2+th)
    elif where=='tailend': mask[minus]=(xs>=lam-th)
    elif where=='head': mask[minus]=(xs<th)
    val,mu,q=opt(mu0,q0,mask,1.0)
    print(f'  theta={th}: min ratio {ratio(m,val):.5f}  (increase {ratio(m,val)-base:+.5f})',flush=True)
