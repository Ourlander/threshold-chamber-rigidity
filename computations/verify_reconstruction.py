"""Exact check of Hilbert-series reconstruction using existing recursive model.
No reliance on stored atom labels when decoding the signed degree signature.
"""
from collections import Counter
from random import Random

def canon(c,atoms,pairs):
    ix=sorted(range(len(c)),key=lambda i:c[i])
    return tuple(c[i] for i in ix), tuple(tuple(a[i] for i in ix) for a in atoms),pairs

def split(c,atoms,pairs,j=None):
    t=(sum(c)+1)//2
    if j is None:
        a=[x+(sum(x)//2,)*2 for x in atoms]
        pairs=pairs+((len(a),len(a)+1),)
        a.extend([c+(t,t-1),c+(t-1,t)])
        a.append((0,)*len(c)+(1,1))
        return canon(c+(t,t),a,pairs)
    def lift(x):
        u=sum(x)//2
        return x[:j]+x[j+1:]+(u,u-x[j])
    a=[lift(x) for x in atoms]+[(0,)*(len(c)-1)+(1,1)]
    return canon(c[:j]+c[j+1:]+(t,t-c[j]),a,pairs)

def check(atoms,pairs,weights):
    w=[sum(x*y for x,y in zip(h,weights)) for h in atoms]
    R=[w[i]+w[j] for i,j in pairs]
    assert all(x>0 for x in w)
    assert not set(w)&set(R), (w,R)
    sig=Counter(w);sig.subtract(R)
    z=-sum(v for v in sig.values() if v<0)
    assert z==len(pairs)
    rels=sorted(k for k,v in sig.items() for _ in range(max(0,-v)))
    pos=sorted((k for k,v in sig.items() for _ in range(max(0,v))),reverse=True)
    pairs_dec=[tuple(sorted(pos[i:i+2])) for i in range(0,2*z,2)][::-1]
    free_dec=pos[2*z:]
    assert pairs_dec==[tuple(sorted((w[i],w[j]))) for i,j in pairs]
    assert rels==R
    idx={i for p in pairs for i in p}
    free=[w[i] for i in range(len(w)) if i not in idx]
    assert sorted(free,reverse=True)==free_dec
    pref=[0]
    for v in free_dec:pref.append(pref[-1]+v)
    decoded=[pref.index(r) for r in rels]
    actual=[sum(i not in idx for i in range(p[0])) for p in pairs]
    assert decoded==actual,(decoded,actual,w,R)
    # Verify that degree multisets agree epoch by epoch.
    start=0
    for end in decoded+[len(free)]:
        assert sorted(free[start:end],reverse=True)==free_dec[start:end]
        start=end

base=((1,1,1),((0,1,1),(1,0,1),(1,1,0)),())
D={3:{base[0]:base}}
rng=Random(1729)
natural=marked=0
for d in range(3,12):
    if d>3:
        D[d]={}
        for c,a,p in D[d-1].values():
            for j in range(len(c)):
                if j and c[j]==c[j-1]:continue
                x=split(c,a,p,j);D[d][x[0]]=x
        for c,a,p in D.get(d-2,{}).values():
            x=split(c,a,p);D[d][x[0]]=x
    for c,a,p in D[d].values():
        check(a,p,[1]*d);natural+=1
        for _ in range(3):
            alpha=rng.randint(1,10); beta=[0]*d
            for _ in range(rng.randrange(2*alpha)):
                beta[rng.randrange(d)]+=1
            check(a,p,[alpha-b for b in beta]);marked+=1
    print(d,len(D[d]),'passed',flush=True)
    if d>=5:del D[d-2]
print('natural',natural,'random admissible weighted',marked,flush=True)
