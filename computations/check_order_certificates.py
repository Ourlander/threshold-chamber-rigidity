"""Exact vector certificates for the inequalities in version 6.
Checks all admissible linear forms simultaneously on each enumerated class,
by checking membership in the balance regions B and U, not by sampling forms.
The recursion is shared with the main verifier; this is not a separate
exhaustive enumeration of arbitrary threshold functions.
"""
from itertools import product
from collections import Counter
from pathlib import Path
# Import only the definitions of the companion verifier, without its search.
source = Path(__file__).with_name('verify_reconstruction.py').read_text()
exec(source.split('base=((1,1,1)')[0])

def diff(x,y): return tuple(a-b for a,b in zip(x,y))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def B(x): return sum(x)>0 and min(x)>=0 and 2*max(x)<=sum(x)
def U(x): return sum(x)>0 and 2*max(x)<=sum(x)
def signed_U(x): return U(x) or U(tuple(-v for v in x))

base=((1,1,1),((0,1,1),(1,0,1),(1,1,0)),())
D={3:{base[0]:base}}
counts=Counter()
for d in range(3,10):
    if d>3:
        D[d]={}
        for c,a,p in D[d-1].values():
            for j in range(len(c)):
                if j and c[j]==c[j-1]: continue
                x=split(c,a,p,j); D[d][x[0]]=x
        for c,a,p in D.get(d-2,{}).values():
            x=split(c,a,p); D[d][x[0]]=x
    for c,a,p in D[d].values():
        counts['classes']+=1
        F=[r for r in product((-1,1),repeat=d) if sum(x*y for x,y in zip(r,c))==1]
        paired={i for pair in p for i in pair}
        free=[i for i in range(len(a)) if i not in paired]
        for h in a:
            assert all(0<=x<=y for x,y in zip(h,c)),(c,h)
            assert all(sum(x*y for x,y in zip(r,h)) in (0,2) for r in F),(c,h)
            counts['atom_bounds']+=1
        for i in paired:
            for j in free:
                assert B(diff(a[i],a[j])),(c,i,j)
                counts['pair_over_free']+=1
        for k,pair in enumerate(p):
            for earlier in p[:k]:
                for i in pair:
                    for j in earlier:
                        assert B(diff(a[i],a[j])),(c,i,j)
                        counts['pair_stage']+=1
        for pair in p:
            R=add(a[pair[0]],a[pair[1]])
            for h in a:
                assert signed_U(diff(R,h)),(c,R,h)
                counts['noncancellation']+=1
        stage=lambda i:sum(pair[0]<i for pair in p)
        for i in free:
            for j in free:
                if stage(i)<stage(j):
                    assert B(diff(a[i],a[j])),(c,i,j)
                    counts['free_stage']+=1
    print('dimension',d,'classes',len(D[d]),'passed')
    if d>=5: del D[d-2]
for k,v in sorted(counts.items()):print(k,v)
