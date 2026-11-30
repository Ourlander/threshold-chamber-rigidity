from itertools import permutations,combinations
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

def monotone(n):
 if not n:return [0,1]
 a=monotone(n-1);m=1<<(n-1)
 return [x|(y<<m) for x in a for y in a if x&~y==0]
def comps(t,d):
 if d==1:yield (t,);return
 for i in range(t+1):
  for x in comps(t-i,d-1):yield (i,)+x
for d in range(3,7):
 N=1<<d;M=N//2;fs=set()
 for a in monotone(d-1):
  if any(a>>i&1 and a>>(M-1-i)&1 for i in range(M)):continue
  f=a|sum((1-(a>>(M-1-i)&1))<<(M+i) for i in range(M))
  if all(any((f>>i^f>>(i^(1<<j)))&1 for i in range(N)) for j in range(d)):fs.add(f)
 maps=[[sum((s>>i&1)<<p[i] for i in range(d)) for s in range(N)] for p in permutations(range(d))]
 unseen=fs.copy();reps=[]
 while unseen:
  f=min(unseen);wins=[i for i in range(N) if f>>i&1];unseen-={sum(1<<p[i] for i in wins) for p in maps};reps.append(f)
 rows=np.array([[2*(s>>i&1)-1 for i in range(d)] for s in range(N)],dtype=np.int64)
 pts=[np.array(list(comps(t,d))) for t in range(24)]
 steps=[np.array(v) for v in comps(2,d)]+[np.array(v) for v in comps(1,d)]
 # Add all signed moves (including cancellation).
 steps=list({tuple(int(a)*s for a,s in zip(v,sign)) for v in steps for sign in __import__('itertools').product((-1,1),repeat=d)})
 reachable=[];fail=0;nt=0
 for f in reps:
  R=rows[[i for i in range(N) if f>>i&1]]
  lp=linprog(np.ones(d),A_ub=-R,b_ub=-np.ones(M),bounds=(0,None),method='highs')
  if not lp.success:assert lp.status==2;nt+=1;continue
  q=[Fraction(float(x)).limit_denominator(100000) for x in lp.x];den=lcm(*(x.denominator for x in q));assert np.all(R@np.array([int(x*den) for x in q])>0)
  H=[];L=None
  for t,P in enumerate(pts):
   ev=P@R.T;H.append(int(np.all(ev>=0,axis=1).sum()))
   if L is None and np.any(np.all(ev>0,axis=1)):L=t
  seen={(0,)*d};front=seen.copy();depth=0;found=False
  while front and not found:
   nxt=set();depth+=1
   for x in front:
    for v in steps:
     y=tuple(a+b for a,b in zip(x,v))
     if min(y)<0 or sum(y)>23 or y in seen or y in nxt:continue
     ev=R@np.array(y)
     if min(ev)<0:continue
     if min(ev)>0:found=True;break
     nxt.add(y)
    if found:break
   seen|=nxt;front=nxt
  if found:
   assert L is not None and depth==(L+1)//2
   reachable.append((f,L,depth,tuple(H)))
  else:fail+=1
 assert len({x[3] for x in reachable})==len(reachable)
 print('dimension',d,'labelled essential monotone selfdual',len(fs),'orbits',len(reps),'LP feasible',len(reachable)+fail,'LP infeasible',nt,'BFS reachable',len(reachable),'not reached within norm 23',fail,flush=True)
 for f,L,t,H in reachable:print(hex(f),'L',L,'tau',t,'H',H,flush=True)
