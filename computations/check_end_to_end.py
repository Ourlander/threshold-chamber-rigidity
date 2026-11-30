"""Forward counts and path witnesses directly from winning rows, no split generation."""
from itertools import product, combinations_with_replacement, combinations
from functools import lru_cache
from collections import Counter
import json
import numpy as np
from inverse_from_prefix import decode
@lru_cache(None)
def signs(d): return tuple(product((-1,1),repeat=d))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def wins(a):
    vals=[dot(a,r) for r in signs(len(a))]
    if 0 in vals: return None
    return tuple(r for r,v in zip(signs(len(a)),vals) if v>0)
def essential(W):
    S=set(W);return [i for i in range(len(W[0])) if any(r[:i]+(-r[i],)+r[i+1:] not in S for r in W)]
@lru_cache(None)
def compositions(n,d):
    if d==1:return ((n,),)
    return tuple((i,)+x for i in range(n+1) for x in compositions(n-i,d-1))
def direct_level(W,n,ess):
    d=len(W[0]); dummy=set(range(d))-set(ess)
    X=[]
    for absx in compositions(n,d):
        js=[j for j in dummy if absx[j]]
        for ss in product((-1,1),repeat=len(js)):
            x=list(absx)
            for j,t in zip(js,ss):x[j]*=t
            X.append(x)
    X=np.array(X,dtype=np.int64); R=np.array(W,dtype=np.int64)
    return [tuple(map(int,x)) for x in X[(X@R.T>=0).all(axis=1)]]
def direct_path(W,c):
    d=len(c); zero=(0,)*d; parent={zero:None}; stack=[zero]
    steps=[tuple(int(i in ij) for i in range(d)) for ij in combinations(range(d),2)]
    steps += [tuple(int(i==j) for i in range(d)) for j in range(d)]
    while stack:
        x=stack.pop()
        if x==c:
            path=[]
            while x is not None: path.append(x);x=parent[x]
            return path[::-1]
        for u in steps:
            y=tuple(a+b for a,b in zip(x,u))
            if y not in parent and all(a<=b for a,b in zip(y,c)) and all(dot(r,y)>=0 for r in W):
                parent[y]=x;stack.append(y)
    return None

def forward(W,cap=19):
    E=essential(W);H=[];c=None
    for n in range(cap+1):
        xs=direct_level(W,n,E);H.append(len(xs))
        if n%2 and xs:
            if len(xs)!=1:return None,'nonunique minimum odd point'
            c=xs[0];assert all(dot(r,c)>0 for r in W);break
    if c is None:return None,'no odd point in bound'
    path=direct_path(W,c)
    if path is None:return None,'no direct monotone path witness'
    assert all(all(dot(r,x)>=0 for r in W) for x in path)
    assert all(0<sum(abs(a-b) for a,b in zip(x,y))<=2 for x,y in zip(path,path[1:]))
    H.append(len(direct_level(W,len(H),E)))
    return (H,c,path),None

def compare(W,tag):
    data,reason=forward(W)
    if data is None:return False,reason
    H,c,path=data;out=decode(H);a=out['weights'];d=len(c)
    assert len(a)==d and sorted(a)==sorted(c)
    i=sorted(range(d),key=lambda j:c[j]); j=sorted(range(d),key=lambda j:a[j]);perm=dict(zip(i,j))
    aa=tuple(a[perm[k]] for k in range(d));assert wins(aa)==W
    assert out['L']==sum(map(abs,c))
    assert len(path)-1==(out['L']+1)//2
    print(json.dumps({'case':tag,'input_coefficients':H,'direct_c':c,'witness_path':path,'decoded':out},ensure_ascii=False),flush=True)
    return True,None

def main():
    seen=set();C=Counter();accepted=[]
    for d in range(1,7):
        for a in combinations_with_replacement(range(1,7),d):
            W=wins(a)
            if W is None or W in seen or len(essential(W))!=d:continue
            seen.add(W); C['distinct essential truth tables']+=1
            ok,reason=compare(W,f'essential d={d}, witness weights={a}')
            if ok: C[f'passed essential d={d}']+=1;accepted.append(a)
            else:C[reason]+=1;print('SKIP',d,a,reason,flush=True)
    for a in accepted:
        for k in range(1,3):
            if len(a)+k>6:continue
            W=wins(a+(0,)*k);ok,reason=compare(W,f'dummy k={k}, core witness={a}')
            assert ok,reason;C['passed dummy']+=1
    a=(1,1,1,2,2,4,4)
    ok,reason=compare(wins(a),'explicit two-pair test d=7'); assert ok,reason
    C['passed explicit d=7']+=1
    print('SUMMARY',dict(C),flush=True)
if __name__=='__main__':main()
