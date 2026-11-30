"""Bounded direct sign-row count + rational Euler extraction + graded lattice recovery.
Forward cutoff uses the paper's proved atom/relation degree bound. Not a general proof.
The decoder accepts only rational P,Q coefficient lists, not weights, dimension or cutoff.
"""
from itertools import combinations, product, islice
from collections import Counter
from math import gcd, lcm
from functools import reduce
import json
import numpy as np
import sympy as s


def euler_prefix(h):
    r=list(h); out={}
    assert r[0]==1
    for k in range(1,len(r)):
        a=r[k]
        if a: out[k]=a
        for _ in range(abs(a)):
            if a>0:
                for j in range(len(r)-1,k-1,-1): r[j]-=r[j-k]
            else:
                for j in range(k,len(r)): r[j]+=r[j-k]
        assert r[k]==0
    return out


def poly_mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:r[i+j]+=x*y
    return r


def rational_from_signature(eta):
    p,q=[1],[1]
    for k,a in eta.items():
        for _ in range(abs(a)):
            if a>0:q=poly_mul(q,[1]+[0]*(k-1)+[-1])
            else:p=poly_mul(p,[1]+[0]*(k-1)+[-1])
    u=s.Symbol('u'); P=s.Poly.from_list(p[::-1],u); Q=s.Poly.from_list(q[::-1],u)
    g=s.gcd(P,Q); P=P.exquo(g); Q=Q.exquo(g)
    assert P.nth(0)==Q.nth(0)!=0
    if P.nth(0)==-1:P=-P; Q=-Q
    assert P.nth(0)==Q.nth(0)==1
    return [int(x) for x in P.all_coeffs()[::-1]], [int(x) for x in Q.all_coeffs()[::-1]]


def rational_signature(p,q):
    # Degree bound is valid for any reduced rational presentation with finite Euler support.
    assert p[0]==q[0]==1
    B=max(len(p),len(q))-1; N=2*B*B
    den=poly_mul(p,q)
    a=poly_mul([i*x for i,x in enumerate(p)],q)
    b=poly_mul(p,[i*x for i,x in enumerate(q)])
    num=[x-y for x,y in zip(a,b)]
    nz=[(i,x) for i,x in enumerate(den) if i and x]
    logs=[0]*(N+1); divsum=[0]*(N+1); eta={}
    for n in range(1,N+1):
        logs[n]=(num[n] if n<len(num) else 0)-sum(x*logs[n-i] for i,x in nz if i<=n)
        z,rem=divmod(logs[n]-divsum[n],n); assert rem==0
        if z:
            eta[n]=z
            for j in range(2*n,N+1,n):divsum[j]+=n*z
    # Exact rational equality check, not merely a finite coefficient match.
    pp,qq=rational_from_signature(eta)
    assert poly_mul(p,qq)==poly_mul(q,pp)
    return eta,N


def primitive(v):
    m=lcm(*(int(y.q) for y in v)); v=[int(x*m) for x in v]
    g=reduce(gcd,map(abs,v)); assert g
    return tuple(x//g for x in v)


def decode(pnum,qden):
    eta,cutoff=rational_signature(pnum,qden)
    rel=sorted(k for k,a in eta.items() if a<0); assert all(eta[k]==-1 for k in rel)
    z=len(rel); atoms=sorted((k for k,a in eta.items() for _ in range(max(0,a))),reverse=True)
    pairs=list(reversed([atoms[i:i+2] for i in range(0,2*z,2)])); free=atoms[2*z:]
    assert [sum(pair) for pair in pairs]==rel
    n=len(free); d=n+z; assert n>=3
    pref=[sum(free[:i]) for i in range(1,n+1)]; cuts=[pref.index(j)+1 for j in rel]
    assert all(3<=i<n for i in cuts)
    I=s.eye(d); c=I[:,d-1]; g=[I[:,i] for i in range(n-1)]
    g.append(2*c-sum(g,s.zeros(d,1)))
    p=[I[:,n-1+i] for i in range(z)]; q=[sum(g[:ell],s.zeros(d,1))-v for ell,v in zip(cuts,p)]
    rays=g+p+q+[c]; assert sum(free)%2==0
    G=s.Matrix([*free[:-1],*[pair[0] for pair in pairs],sum(free)//2])
    assert [G.dot(v) for v in g]==free and [G.dot(v) for v in q]==[pair[1] for pair in pairs]
    normals=set()
    for cols in combinations(rays,d-1):
        ns=s.Matrix.hstack(*cols).T.nullspace()
        if len(ns)!=1:continue
        v=ns[0]; val=[v.dot(a) for a in rays]
        if all(x<=0 for x in val):v=-v; val=[-x for x in val]
        if all(x>=0 for x in val):normals.add(primitive(v))
    F=s.Matrix(sorted(normals)); assert F.rank()==d and all(x==1 for x in F*c)
    idx=F.T.rref()[1]; inv=F[list(idx),:].inv(); axes=[]
    # One representative per opposite pair; no assumptions about signs of unit degrees.
    for v in product((-1,1),repeat=d):
        if v[0]!=1:continue
        x=inv*s.Matrix(v)
        if all(abs(y)==1 for y in F*x):axes.append(x)
    axes.sort(key=lambda x:abs(G.dot(x)))
    assert len(axes)>=d
    if len(axes)>d:assert abs(G.dot(axes[d-1]))<abs(G.dot(axes[d]))
    U=s.Matrix.hstack(*axes[:d]); assert all(x.is_Integer for x in U) and abs(U.det())==1
    cc=U.inv()*c; assert all(x!=0 for x in cc)
    U=U*s.diag(*(1 if x>0 else -1 for x in cc)); c=U.inv()*c
    grad=list(G.T*U); assert all(x.is_Integer for x in grad)
    out_facets=F*U; assert all(abs(x)==1 for x in out_facets)
    assert set(map(tuple,out_facets.tolist()))=={v for v in product((-1,1),repeat=d) if sum(a*b for a,b in zip(v,c))==1}
    return dict(weights=list(map(int,c)),grading=list(map(int,grad)),degree_bound=cutoff,signature=eta,cuts=cuts,facets=F.rows,det=int(U.det()))


def comps(n,d):
    if d==1:yield (n,);return
    for i in range(n+1):
        for tail in comps(n-i,d-1):yield (i,)+tail


def forward(c,v,holdout=2):
    # c is a known accessible canonical seed; direct counting uses ALL winning rows.
    d=len(c); L=sum(c); m=max(v); delta=sum(v)-(d-2)*m; assert delta>0
    B=2*m*L; N=B+holdout; lim=2*N//delta
    W=np.array([r for r in product((-1,1),repeat=d) if sum(a*b for a,b in zip(r,c))>0],dtype=np.int64)
    h=np.zeros(N+1,dtype=np.int64); tested=0; feasible=0; grad=np.array(v,dtype=np.int64)
    for norm in range(0,lim+1,2):
        it=comps(norm,d)
        while True:
            rows=list(islice(it,8192))
            if not rows:break
            X=np.array(rows,dtype=np.int64); tested+=len(X); deg=X@grad
            mask=(deg>=0)&(deg<=N)&(2*X<=norm).all(axis=1)
            X=X[mask]; deg=deg[mask]; mask=(X@W.T>=0).all(axis=1); deg=deg[mask]
            feasible+=len(deg); h+=np.bincount(deg,minlength=N+1)
    H=list(map(int,h)); eta=euler_prefix(H[:B+1]); p,q=rational_from_signature(eta)
    assert euler_prefix(H)==eta
    return p,q,dict(forward_cutoff=B,holdout=holdout,norm_limit=lim,enumerated=tested,feasible=feasible,coeffs=H)


def main():
    # The seed vectors have direct recursive certificates (majority3 then ordinary/zero splits).
    cases=[((1,1,1),(-1,2,2)),((1,1,1),(0,1,1)),((1,1,1),(2,2,3)),
           ((1,1,1,2),(-1,2,2,2)),((1,1,1,2),(2,2,2,0)),
           ((1,1,2,2,3),(1,2,2,2,2)),((1,1,1,1,3),(2,2,2,2,1)),
           ((1,1,1,2,2),(1,2,2,2,2)),((1,1,1,2,2),(2,2,2,2,1)),
           ((1,1,1,2,2),(0,1,1,1,1))]
    for c,v in cases:
        p,q,stats=forward(c,v); got=decode(p,q)
        assert sorted(zip(c,v))==sorted(zip(got['weights'],got['grading']))
        print(json.dumps(dict(c=c,v=v,P=p,Q=q,stats=stats,decoded=got)),flush=True)
    print('PASS',len(cases),'weighted exact rational decodes with direct counts and holdout degrees',flush=True)

if __name__=='__main__':main()
