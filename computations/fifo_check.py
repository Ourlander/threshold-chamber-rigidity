from collections import Counter
from itertools import product

def split(x,j=0,odd=False):
    w=(sum(x)+int(odd))//2
    return x[:j]+x[j+1:]+(w,w-x[j])

def seed(target):
    states={ (1,1,1): ((0,1,1),(1,0,1),(1,1,0)) }
    for d in (4,5):
        nxt={}
        for c,atoms in states.items():
            for j in range(len(c)):
                v=split(c,j,True); order=sorted(range(d),key=lambda i:v[i]); perm=lambda x:tuple(x[i] for i in order)
                nxt[perm(v)]=tuple(perm(split(a,j)) for a in atoms)+(perm((0,)*(d-2)+(1,1)),)
        states=nxt
    return states[target]

def direct(c,N):
    rows=[s for s in product((-1,1),repeat=len(c)) if sum(a*b for a,b in zip(s,c))>0]
    def comp(n,d):
        if d==1: yield (n,); return
        for i in range(n+1):
            for x in comp(n-i,d-1): yield (i,)+x
    return [sum(all(sum(a*b for a,b in zip(s,x))>=0 for s in rows) for x in comp(n,len(c))) for n in range(N+1)]

def series(c,a,N):
    h=[1]+[0]*N
    for x in a:
        w=sum(x)
        for i in range(w,N+1):h[i]+=h[i-w]
    L=sum(c)
    return [v+(h[i-L] if i>=L else 0) for i,v in enumerate(h)]
A=(1,1,2,2,3); B=(1,1,1,1,3)
a=seed(A); b=seed(B)
for c,x in [(A,a),(B,b)]:
    print('seed',c,'atoms',x,'half degrees',sorted(sum(y)//2 for y in x))
    assert direct(c,10)==series(c,x,10)
for r in range(101):
    assert sum(A)>sum(B)
    assert a[5:]==b[5:]
    for c,atoms in [(A,a),(B,b)]:
        assert all(min(x)>=0 and 2*max(x)<=sum(x) for x in atoms)
        if r>=5: assert all(32*(sum(x)//2)>=5*2**r for x in atoms[:5])
    p=Counter(sum(x) for x in a); q=Counter(sum(x) for x in b)
    delta=min([sum(B)]+[k for k in p.keys()|q.keys() if p[k]!=q[k]])
    if r>=5: assert 512*delta>=5*2**(r+5)
    if r in (0,1,2,5,10,20,50,100):print('d',r+5,'delta',delta,'L',sum(A),sum(B))
    A=split(A,odd=True); B=split(B,odd=True)
    a=tuple(split(x) for x in a)+((0,)*(len(A)-2)+(1,1),)
    b=tuple(split(x) for x in b)+((0,)*(len(B)-2)+(1,1),)
print('PASS: 101 FIFO pairs; independent direct seed counts through degree 10')
