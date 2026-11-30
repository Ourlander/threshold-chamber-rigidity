"""Exact decoder for promised normalized accessible chambers. Input: coefficient list only."""
from itertools import combinations, product
from math import gcd, lcm
from functools import reduce
from collections import Counter
import sympy as s

def euler_prefix(coeff):
    r=list(coeff); assert r[0]==1
    eta={}
    for j in range(1,len(r)):
        a=r[j]; eta[j]=a
        for _ in range(abs(a)):
            if a>0:
                for k in range(len(r)-1,j-1,-1): r[k]-=r[k-j]
            elif a<0:
                for k in range(j,len(r)): r[k]+=r[k-j]
        assert r[j]==0
    return eta

def primitive(v):
    m=lcm(*(int(y.q) for y in v)); v=[int(x*m) for x in v]
    g=reduce(gcd,map(abs,v)); assert g
    return tuple(x//g for x in v)

def decode(H):
    assert H[0]==1
    L=next(j for j in range(1,len(H),2) if H[j]); t=(L+1)//2; assert len(H)>2*t
    eta=euler_prefix(H[:2*t+1:2])
    if L==1:
        k,rem=divmod(eta[1]-1,2); assert rem==0 and k>=0
        return {'weights':[1]+[0]*k,'L':L,'dummy':k,'dimension':k+1,'case':'dictator'}
    k=(eta[t]+1)//2; assert k>=0; eta[t]-=2*k
    atoms=sorted((j for j,m in eta.items() for _ in range(max(0,m))),reverse=True)
    choices=[z for z in range(len(atoms)//2+1) if sum(atoms[2*z:])==L]
    assert len(choices)==1; z=choices[0]
    pairs=list(reversed([atoms[i:i+2] for i in range(0,2*z,2)])); free=atoms[2*z:]
    n=len(free); d=n+z; assert n>=3
    pref=[sum(free[:i]) for i in range(1,n+1)]; cuts=[pref.index(p+q)+1 for p,q in pairs]
    assert all(3<=i<n for i in cuts) and cuts==sorted(set(cuts))
    predicted=Counter(atoms); predicted.subtract(sum(p) for p in pairs)
    assert all(predicted[j]==eta[j] for j in eta)
    # Genuine Z-basis: g_1,...,g_(n-1),p_1,...,p_z,c.
    I=s.eye(d); c=I[:,d-1]; g=[I[:,i] for i in range(n-1)]
    g.append(2*c-sum(g,s.zeros(d,1)))
    p=[I[:,n-1+i] for i in range(z)]
    q=[sum(g[:ell],s.zeros(d,1))-v for ell,v in zip(cuts,p)]
    rays=g+p+q+[c]
    D=s.Matrix([2*a for a in free[:-1]]+[2*a[0] for a in pairs]+[L])
    assert [D.dot(v) for v in g]==[2*a for a in free]
    assert [D.dot(v) for v in q]==[2*a[1] for a in pairs]
    # Enumerate supporting hyperplanes exactly, without known sign rows.
    normals=set()
    for cols in combinations(rays,d-1):
        ns=s.Matrix.hstack(*cols).T.nullspace()
        if len(ns)!=1: continue
        v=ns[0]; val=[v.dot(a) for a in rays]
        if all(x<=0 for x in val): v=-v; val=[-x for x in val]
        if all(x>=0 for x in val): normals.add(primitive(v))
    F=s.Matrix(sorted(normals)); assert F.cols==d and F.rank()==d
    assert all(x==1 for x in F*c)
    idx=F.T.rref()[1]; inv=F[list(idx),:].inv(); axes=[]
    for v in product((-1,1),repeat=d):
        x=inv*s.Matrix(v)
        if D.dot(x)==1 and all(abs(y)==1 for y in F*x): axes.append(x)
    assert len(axes)==d; U=s.Matrix.hstack(*axes)
    assert all(x.is_Integer for x in U) and abs(U.det())==1
    weights=U.inv()*c; assert all(x.is_Integer and x>0 for x in weights)
    out_facets=F*U; assert all(abs(x)==1 for x in out_facets)
    assert set(map(tuple,out_facets.tolist()))=={v for v in product((-1,1),repeat=d) if sum(a*b for a,b in zip(v,weights))==1}
    return {'weights':list(map(int,weights))+[0]*k,'L':L,'dummy':k,'dimension':d+k,'cuts':cuts,'free':free,'pairs':pairs,'facet_count':F.rows,'unimodular_det':int(U.det())}

if __name__=='__main__':
    import json,sys
    print(json.dumps(decode(json.load(sys.stdin)),ensure_ascii=False,indent=2))
