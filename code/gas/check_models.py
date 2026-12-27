"""Exact checks for the two partition models, Python 3.10+, no dependencies."""
from itertools import product, combinations, combinations_with_replacement
from functools import cache
from math import comb, prod, factorial
from fractions import Fraction as Q
import sys

def partitions(a,k):
    if not a:
        yield ()
    else:
        for b in combinations(a[1:],k-1):
            c=(a[0],)+b
            for d in partitions(tuple(x for x in a if x not in c),k):
                yield (c,)+d

def tree(d,k,m):
    # q**m times the negative-activity root occupancy coefficient.
    if m==0:return 0
    a=sum((h+1)*(k-1)**(m-1-h)*comb(m*d,m-1-h) for h in range(m))
    assert a%m==0
    return a//m

def conv(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]

def inv1(x):
    """Reciprocal of 1-x, in the power-series ring modulo w**len(x)."""
    y=[1]+[0]*(len(x)-1)
    for j in range(1,len(x)):
        y[j]=sum(x[i]*y[j-i] for i in range(1,j+1))
    return y

def fixed_point(d,k,m):
    # x=w/(1-(k-1)x)**(d-1); generate by iterated tree truncation.
    x=[0]*(m+1)
    for _ in range(m):
        a=inv1([(k-1)*z for z in x])
        y=[1]+[0]*m
        j=d-1
        while j:
            if j%2:y=conv(a,y)
            j//=2
            if j:a=conv(a,a)
        x=[0]+y[:-1]
    z=conv(x,inv1([k*t for t in x]))
    for j in range(1,m+1):
        assert z[j]==tree(d,k,j)
        if j==1:continue
        q=1+d*(k-1)
        lhs=Q(z[j]*factorial(j-1),q**(j-1)*j**(j-2))
        base=Q(q-1,q)**(j-1)*prod(1-Q(i,j*d) for i in range(j-1))
        assert base<=lhs
        if (k-1)*(d-1)>1:assert lhs*(1-Q(1,(k-1)*(d-1)))**2<=base

def systems(n,d,k,order):
    # Counts of ALL independent sets per fixed small graph. Fix one
    # partition by symmetry. Allow repeated layers and parallel edges.
    a=tuple(range(n))
    parts=list(partitions(a,k))
    bound=[n*tree(d,k,j) for j in range(order+1)]
    def independent(s,p):
        return all(sum(x in s for x in b)<=1 for b in p)
    sets=[s for size in range(n//k+1) for s in combinations(a,size) if independent(s,parts[0])]
    eligible=[{s for s in sets if independent(s,p)} for p in parts]
    count=0
    caps=set()
    for idx in combinations_with_replacement(range(len(parts)),d-1):
        ok=eligible[0].intersection(*(eligible[i] for i in idx))
        c=[0]*(order+1)
        for s in ok:c[len(s)]+=(-1)**len(s)
        caps.add(max(map(len,ok)))
        # a_m=[w^m] -w Z'(-w in the formal variable)/Z, i.e.
        # -w*(d/dw)log(sum c_j*w**j), with raw unscaled activity.
        coef=[0]*(order+1)
        for m in range(1,order+1):
            coef[m]=-m*c[m]-sum(c[i]*coef[m-i] for i in range(1,m))
            assert 0<=coef[m]<=bound[m]
        assert coef[1]==n
        count+=1
    print("N,d,k,systems,capacities",n,d,k,count,sorted(caps))
    return count

if __name__=='__main__':
    if sys.flags.optimize:raise RuntimeError("Assertions must be enabled")
    for d,k in [(2,2),(2,4),(3,3),(5,7),(9,101),(100,300),(2**47,2**51)]:
        fixed_point(d,k,35)
    print("Tree identities passed for 7 parameter pairs through order 35")
    print("Partition models through order 20",sum(systems(n,d,k,20)
          for n,d,k in [(6,3,2),(6,5,3),(8,3,2),(8,3,4),(9,3,3)]))
    print("All exact checks passed")
