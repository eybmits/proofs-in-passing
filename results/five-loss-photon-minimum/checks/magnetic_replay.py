"""Recompute the sparse Farkas proof directly in the magnetic basis.

The 6j expressions can be bypassed throughout: ordinary spin coupling, index
permutation, and partial transposition suffice. gmpy2 is optional.
"""
import gzip
import json
import sys
import time
from functools import cache
from math import factorial
from pathlib import Path
try:
    from gmpy2 import mpq as Q, isqrt
except ImportError:
    from fractions import Fraction as Q
    from math import isqrt
from verify_small import verify, triangle

def signed_root(square, scale):
    if not square: return 0
    x=abs(square)*scale
    p,q=isqrt(x.numerator),isqrt(x.denominator)
    assert p*p==x.numerator and q*q==x.denominator
    return Q(p if square>0 else -p,q)

@cache
def cg(a,b,c,ma,mb):
    """Signed square of an SU(2) coupling coefficient; all labels doubled."""
    if abs(ma)>a or abs(mb)>b or abs(ma+mb)>c or not triangle(a,b,c):
        return 0
    assert (a-ma)%2==(b-mb)%2==(c-ma-mb)%2==0
    M=ma+mb; F=lambda t:factorial(t//2)
    pref=Q(triangle(a,b,c))*(c+1)*F(c+M)*F(c-M)*F(a+ma)*F(a-ma)*F(b+mb)*F(b-mb)
    u,v,w=(a+b-c)//2,(a-ma)//2,(b+mb)//2
    r,s=(c-b+ma)//2,(c-a-mb)//2
    alt=Q(0)
    for k in range(max(0,-r,-s),min(u,v,w)+1):
        den=factorial(k)*factorial(u-k)*factorial(v-k)*factorial(w-k)*factorial(r+k)*factorial(s+k)
        alt+=Q((-1)**k,den)
    return pref*alt*abs(alt)

def swap(n,J,a,b,sq):
    # F13 on the highest magnetic subspace of spin J.
    ratio=Q(sq[J,b]/sq[J,a]); total=Q(0)
    for m in range(-n,n+1,2):
        for t in range(-n,n+1,2):
            u=J-m-t
            if abs(u)<=n:
                v=cg(n,n,2*a,m,t)*cg(2*a,n,J,m+t,u)*cg(n,n,2*b,u,t)*cg(2*b,n,J,u+t,m)
                total+=signed_root(v,ratio)
    return total

def detection(n,J,a,b,l,sq):
    # Trace the two q=0 irreducible tensor operators against the coupled
    # (a,b) matrix unit. The nonzero factor kappa is independent of J.
    kap2=(2*a+1)*(2*b+1)*triangle(n,n,2*a)*triangle(n,n,2*b)*triangle(2*a,2*b,2*l)*triangle(n,n,2*l)
    ratio=Q(sq[J,a]*sq[J,b]/kap2);total=Q(0)
    for u in range(-min(a,b),min(a,b)+1):
        p=(-1)**(b-u)*cg(2*a,2*b,2*l,2*u,-2*u)
        if not p:continue
        for t in range(-n,n+1,2):
            if abs(2*u+t)>J:continue
            v=p*(-1)**((n-t)//2)*cg(n,n,2*l,t,-t)*cg(2*a,n,J,2*u,t)*cg(2*b,n,J,2*u,t)
            total+=signed_root(v,ratio)
    return total

def transpose(n,J,p,a,b,sq):
    # Sandwich the time-reversed (p,a,b) matrix unit between the two
    # matrix-unit vectors of angular momentum J and magnetic index M=J.
    ratio=Q(sq[p,a]*sq[p,b]/(sq[J,a]*sq[J,b]));total=Q(0)
    for s in range(-n,n+1,2):
        u=J-s; q1=cg(2*a,n,J,u,s)
        if q1:
            for t in range(-n,n+1,2):
                v=J-t
                z=q1*cg(2*b,n,J,v,t)*cg(2*a,n,p,u,-t)*cg(2*b,n,p,v,-s)*(-1)**((2*n-s-t)//2)
                total+=signed_root(z,ratio)
    return total

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    for s in sys.argv[1:]:
        start=time.monotonic()
        with gzip.open(s,'rt') as f: verify(json.load(f),sys.modules[__name__])
        print('independent magnetic replay elapsed',round(time.monotonic()-start,2),flush=True)
