"""Projected-gradient local minima of the relaxed continuum functional (continuum.py) from random starts; prints the
ratio and the structure of each pair (orientation, red non-multiples on the tail of the minus class, 2 rho - 1).
Usage: structure_local_minima.py a c N starts seed"""
import sys; sys.path.insert(0, __import__('os').path.dirname(__file__))
import numpy as np, time
from continuum import Model, optimise
from pairfam_c3 import ratio
a,c,N,K,seed=map(int,sys.argv[1:6])
m=Model(a,c,N); rng=np.random.default_rng(seed); lam=m.lam; w=1/a; xs=m.xi; h=m.h
for k in range(K):
    t0=time.time()
    if k%2==0: mu,q=rng.random((c,N)),rng.random((c,N))
    else:
        mu=np.zeros((c,N)); q=np.zeros((c,N))
        for j in range(c):
            for arr in (mu,q):
                cuts=np.sort(rng.random(3)*lam); v=rng.random()<0.5
                arr[j]=np.where((xs<cuts[0])|((xs>=cuts[1])&(xs<cuts[2])),v,1-v)
    val,mu,q=optimise(m,mu,q,iters=2500); r=ratio(m,val)
    rr=w*mu+(1-w)*q
    info=[]
    for j in range(1,c):
        nj=(-j)%c
        if 2*j%c==0 or j>nj: continue
        n1=int(1/h)
        p,mm=(j,nj) if q[j][:n1].mean()>=q[nj][:n1].mean() else (nj,j)
        tail=q[mm][xs>=lam-2].max()
        k2=max(1,int(2/lam/h)); rho=rr[:,:k2].mean(axis=0).min()
        info.append(f"pair{(p,mm)} q+0={q[p][:n1].mean():.2f} q-0={q[mm][:n1].mean():.2f} max q- on tail={tail:.3f} min(2rho-1)={2*rho-1:.3f}(need {2/c**2:.3f})")
    print(f"start {k}: ratio {r:.4f} [{time.time()-t0:.0f}s]", '; '.join(info), flush=True)
