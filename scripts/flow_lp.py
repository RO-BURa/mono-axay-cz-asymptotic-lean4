import numpy as np, sys
from scipy.optimize import linprog
from fractions import Fraction as Fr
N=int(sys.argv[1]) if len(sys.argv)>1 else 20
def phi(d):
    A=4*(1-d)/3
    return d*d/2 if A>=d else A*d-A*A/2
M=[min((j+1)/N-0.5,0.25) for j in range(N)]
shifts=list(range(1,N))  # s cells, delta=s/N
cost=[(1-s/N)/phi(s/N) for s in shifts]
# variables: c_s (len S), psi_{s,k} for k in 0..N-1-s
S=len(shifts)
idx={}
nv=S
for si,s in enumerate(shifts):
    for k in range(N-s):
        idx[(si,k)]=nv; nv+=1
obj=np.zeros(nv); obj[:S]=cost
A=[];b=[]
# psi <= c_s
for (si,k),v in idx.items():
    row=np.zeros(nv); row[v]=1; row[si]=-1; A.append(row); b.append(0)
# for each cell j: M_j <= sum psi(in at j) - sum psi(out at j)  ->  -(in-out) <= -M_j
for j in range(N):
    row=np.zeros(nv)
    for (si,k),v in idx.items():
        s=shifts[si]
        if k+s==j: row[v]-=1
        if k==j: row[v]+=1
    A.append(row); b.append(-M[j])
res=linprog(obj,A_ub=np.array(A),b_ub=np.array(b),bounds=[(0,None)]*nv,method='highs')
print(N,res.status,res.fun,"lambda=",1/res.fun)
cs=res.x[:S]
for si,s in enumerate(shifts):
    if cs[si]>1e-9: print("  delta",s,"/",N,"c=",round(cs[si],6),"cost",round(cost[si],4))
