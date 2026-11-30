"""Direct lattice point counts for the new dummy-variable formula."""
from itertools import product
from collections import Counter
from math import comb


def compositions(n, d):
    if d == 1:
        yield (n,)
        return
    for j in range(n + 1):
        for rest in compositions(n-j, d-1):
            yield (j,) + rest


def counts(a, k, N):
    # Enumerate nonnegative essential coordinates and absolute values of dummy
    # coordinates; multiply by the number of sign choices on nonzero dummies.
    # Test every winning row of the full system, not the translation formula.
    rows = [r for r in product((-1, 1), repeat=len(a)+k)
            if sum(x*y for x,y in zip(r,a)) > 0]
    out = []
    for n in range(N+1):
        total = 0
        for x in compositions(n, len(a)+k):
            if all(sum(t*v for t,v in zip(r,x)) >= 0 for r in rows):
                total += 2**sum(v>0 for v in x[len(a):])
        out.append(total)
    return out


def multiply_dummy(core, L, k):
    out = core[:]
    for _ in range(k):
        out = [out[n] + 2*sum(out[n-j] for j in range(L+1,n+1,L+1))
               for n in range(len(out))]
    return out


def signature_prefix(series):
    # Peel off (1-u^j)^(-eta_j) successively in the truncated formal ring.
    a = series[:]
    eta = {}
    for j in range(1,len(a)):
        e = a[j]
        eta[j] = e
        if e > 0:
            for _ in range(e):
                a = [v - (a[i-j] if i>=j else 0) for i,v in enumerate(a)]
        elif e < 0:
            for _ in range(-e):
                for i in range(j,len(a)):
                    a[i] += a[i-j]
    assert a == [1]+[0]*(len(a)-1)
    return eta


if __name__ == '__main__':
    tests = 0
    for a in [(1,), (1,1,1), (1,1,1,2), (1,1,1,2,2)]:
        L=sum(a)
        N=2*(L+1)
        core=counts(a,0,N)
        for k in range(3):
            actual=counts(a,k,N)
            assert actual==multiply_dummy(core,L,k), (a,k)
            first_odd=next(i for i in range(1,N+1,2) if actual[i])
            assert first_odd==L
            eta=signature_prefix(actual[::2])
            assert -eta[L+1]==k
            print(f'core={a}, dummy={k}, degrees=0..{N}: direct counts, first odd, recovered k PASS',flush=True)
            tests += 1
    print(f'{tests} cases passed (exact integer arithmetic).')
