from itertools import product, combinations, combinations_with_replacement
from collections import deque
from functools import lru_cache

def dot(a,b): return sum(x*y for x,y in zip(a,b))
@lru_cache(None)
def signs(d): return tuple(product((-1,1), repeat=d))
def win(a):
    vals=[dot(a,r) for r in signs(len(a))]
    if 0 in vals: return None
    return tuple(r for r,v in zip(signs(len(a)),vals) if v>0)
def essential(W,i):
    return any(r[:i]+(-r[i],)+r[i+1:] not in W for r in W)
def legal(W,x,strict=False): return all(dot(r,x)>=int(strict) for r in W)
@lru_cache(None)
def moves(d):
    units=[tuple(s*int(i==j) for i in range(d)) for j in range(d) for s in (-1,1)]
    return tuple(set(units+[tuple(a+b for a,b in zip(x,y)) for x in units for y in units])-{(0,)*d})
@lru_cache(None)
def bfs(W,cap=23):
    d=len(W[0]); zero=(0,)*d; prev={zero:None}; Q=deque([zero])
    while Q:
        x=Q.popleft()
        if legal(W,x,True):
            path=[]
            while x is not None: path.append(x); x=prev[x]
            return tuple(reversed(path))
        for m in moves(d):
            y=tuple(a+b for a,b in zip(x,m))
            if y not in prev and sum(map(abs,y))<=cap and legal(W,y): prev[y]=x; Q.append(y)
    return None

def lift(path):
    d=len(path[0])+1; U=sum(sum(abs(a-b) for a,b in zip(x,y)) for x,y in zip(path,path[1:])); B=U//2+1
    out=[(0,)*(d-2)+(i,i) for i in range(B+1)]
    for x,y in zip(path,path[1:]):
        delta=tuple(b-a for a,b in zip(x,y)); v=delta[:-1]+(delta[-1],0)
        out.append(tuple(a+b for a,b in zip(out[-1],v)))
    return out

def proj(x): return x[:-2]+(x[-2]-x[-1],)
def h(x): return x[-2]+x[-1]-sum(x[:-2])

def main():
    counts=dict(classes=0,winning_pairs=0,geometric_points=0,buffer_paths=0,projected_paths=0,lower_bfs_not_found=0,upper_bfs_not_found=0)
    for d in range(3,7):
        seen=set()
        for a in combinations_with_replacement(range(1,7),d):
            W=win(a)
            if W is None or W in seen or not all(essential(W,i) for i in range(d)): continue
            seen.add(W); counts['classes']+=1
            for i,j in combinations(range(d),2):
                iswin=2*(a[i]+a[j])>sum(a)
                e=tuple(int(k in (i,j)) for k in range(d))
                assert iswin==legal(W,e)
                if not iswin: continue
                counts['winning_pairs']+=1
                u=tuple(a[k] for k in range(d) if k not in (i,j))+(a[j],a[i]); V=win(u); R=win(u[:-2]+(u[-2]-u[-1],)); assert R is not None
                for x in product(range(-1,3),repeat=d):
                    assert legal(V,x)==(legal(R,proj(x)) and h(x)>=0)
                    assert legal(V,x,True)==(legal(R,proj(x),True) and h(x)>0)
                    counts['geometric_points']+=1
                P=bfs(R)
                if P is None: counts['lower_bfs_not_found']+=1
                else:
                    L=lift(P); assert all(legal(V,x) for x in L) and legal(V,L[-1],True)
                    assert all(sum(abs(a-b) for a,b in zip(x,y))<=2 for x,y in zip(L,L[1:]))
                    assert proj(L[-1])==P[-1]; counts['buffer_paths']+=1
                P=bfs(V)
                if P is None: counts['upper_bfs_not_found']+=1
                else:
                    L=list(map(proj,P)); assert all(legal(R,x) for x in L) and legal(R,L[-1],True)
                    assert all(sum(abs(a-b) for a,b in zip(x,y))<=2 for x,y in zip(L,L[1:]))
                    counts['projected_paths']+=1
    for k,v in counts.items(): print(k,v)
    print('PASS: bounded checks; BFS failure is not a nonaccessibility certificate.')
if __name__=='__main__': main()
