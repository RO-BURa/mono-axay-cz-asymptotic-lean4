import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
N=20
shifts=[10,11,12,13,14,16,17]
cs={10:Fr(1,20),11:Fr(1,20),12:Fr(1,20),13:Fr(1,20),14:Fr(1,20),16:Fr(1,20),17:Fr(1,60)}
M=[min(Fr(j+1,N)-Fr(1,2),Fr(1,4)) for j in range(N)]
vars_=[(s,k) for s in shifts for k in range(N-s)]
nv=len(vars_)
A=[];b=[]
for j in range(N):
    row=np.zeros(nv)
    for v,(s,k) in enumerate(vars_):
        if k+s==j: row[v]-=1
        if k==j: row[v]+=1
    A.append(row); b.append(-float(M[j]))
# minimize total psi (sparsity), psi<=c_s
res=linprog(np.ones(nv),A_ub=np.array(A),b_ub=np.array(b),bounds=[(0,float(cs[s])) for (s,k) in vars_],method='highs')
print(res.status)
psi={}
for v,(s,k) in enumerate(vars_):
    x=res.x[v]
    if x>1e-12: psi[(s,k)]=Fr(x).limit_denominator(240)
# exact check
ok=True
for j in range(N):
    net=sum(p for (s,k),p in psi.items() if k+s==j)-sum(p for (s,k),p in psi.items() if k==j)
    if net< M[j]: ok=False; print("fail cell",j,net,M[j])
for (s,k),p in psi.items():
    if p>cs[s] or p<0: ok=False; print("cap fail",s,k,p)
print("ok",ok)
for (s,k),p in sorted(psi.items()): print(s,k,p)
phi={}
for s in shifts:
    d=Fr(s,N); A_=Fr(4,3)*(1-d)
    phi[s]= d*d/2 if A_>=d else A_*d-A_*A_/2
obj=sum(cs[s]*(1-Fr(s,N))/phi[s] for s in shifts)
print("phi",phi,"obj",obj,float(obj))
