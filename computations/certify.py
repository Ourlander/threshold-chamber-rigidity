from itertools import permutations, combinations
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

def monotone(n):
    if not n:return [0,1]
    a=monotone(n-1);m=1<<(n-1)
    return [x|(y<<m) for x in a for y in a if x&~y==0]
def reps(d):
    N=1<<d;M=N//2;fs=set()
    for a in monotone(d-1):
        if any(a>>i&1 and a>>(M-1-i)&1 for i in range(M)):continue
        f=a|sum((1-(a>>(M-1-i)&1))<<(M+i) for i in range(M))
        if all(any((f>>i^f>>(i^(1<<j)))&1 for i in range(N)) for j in range(d)):fs.add(f)
    maps=[[sum((s>>i&1)<<p[i] for i in range(d)) for s in range(N)] for p in permutations(range(d))]
    while fs:
        f=min(fs);wins=[i for i in range(N) if f>>i&1]
        fs-={sum(1<<p[i] for i in wins) for p in maps};yield f

def rows(f,d):return [tuple(2*(s>>i&1)-1 for i in range(d)) for s in range(1<<d) if f>>s&1]
def reach(R):
    # Delete inessential columns, then project a legal pair; every step checked exactly.
    d=len(R[0]);S=set(R)
    for j in range(d):
        if all(tuple(-v if i==j else v for i,v in enumerate(r)) in S for r in R):
            return [('delete',j)]+reach(sorted({r[:j]+r[j+1:] for r in R}))
    if d==1:return [('dictator',)]
    # All effective coordinates nonnegative, after orientation by monotonicity.
    # For a mixed projection, orient by checking inclusion of winning sets.
    for i,j in combinations(range(d),2):
        if all(r[i]+r[j]>=0 for r in R):
            T=sorted({tuple(r[k] for k in range(d) if k not in (i,j))+(r[i],) for r in R if r[i]!=r[j]})
            U=set(T)
            if any(r[-1]==-1 and r[:-1]+(1,) not in U for r in T):
                T=sorted(r[:-1]+(-r[-1],) for r in T);i,j=j,i
            return [('merge',i,j)]+reach(T)
    # Exact blocking witnesses for every nonnegative move: singleton or pair.
    witnesses=[]
    for i in range(d):
        witnesses.append((i,next(r for r in R if r[i]<0)))
    for i,j in combinations(range(d),2):
        witnesses.append(((i,j),next(r for r in R if r[i]+r[j]<0)))
    return [('blocked',d,witnesses)]

def ints(v):
    q=[Fraction(float(x)).limit_denominator(100000) for x in v];D=lcm(*(x.denominator for x in q));return [int(x*D) for x in q]

if __name__=='__main__':
    for d in range(3,7):
        counts=[0,0,0]
        for f in reps(d):
            R=rows(f,d);A=np.array(R,dtype=np.int64);m=len(R)
            lp=linprog(np.ones(d),A_ub=-A,b_ub=-np.ones(m),bounds=(0,None),method='highs')
            if not lp.success:
                dual=linprog(np.zeros(m),A_eq=np.vstack([A.T,np.ones(m)]),b_eq=[0]*d+[1],bounds=(0,None),method='highs')
                assert dual.success
                y=ints(dual.x);assert min(y)>=0 and sum(y)>0 and all(sum(y[t]*R[t][j] for t in range(m))==0 for j in range(d))
                print(d,hex(f),'NONTHRESHOLD',[(r,a) for r,a in zip(R,y) if a]);counts[0]+=1;continue
            w=ints(lp.x);assert min(w)>=0 and all(sum(a*b for a,b in zip(r,w))>0 for r in R)
            tr=reach(R)
            if tr[-1][0]=='blocked':
                counts[1]+=1;print(d,hex(f),'UNREACHABLE','weights',w,'trace',tr)
            else:counts[2]+=1
        print('SUMMARY',d,counts)
