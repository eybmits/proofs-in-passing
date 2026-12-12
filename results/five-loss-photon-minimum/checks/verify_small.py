"""Exact lower bound using lifted detection and Rains's three-copy positivity.

All spin arguments to triangle and Racah are doubled. A "pair" spin a is
integral, so that its doubled argument is 2*a. Matrices use row-major order.
"""
from fractions import Fraction as Q
from functools import cache
from math import factorial
from pathlib import Path
import gzip
import json
import sys

@cache
def triangle(a,b,c):
    ds=[a+b-c,a-b+c,-a+b+c]
    if min(ds)<0 or (a+b+c)%2: return Q(0)
    return Q(factorial(ds[0]//2)*factorial(ds[1]//2)*factorial(ds[2]//2),factorial((a+b+c)//2+1))

@cache
def racah(a,b,c,d,e,f):
    """6j coefficient without the four triangle square roots."""
    triads=[(a,b,c),(a,e,f),(d,b,f),(d,e,c)]
    if not all(triangle(*t) for t in triads): return 0
    lower=[sum(t)//2 for t in triads]
    upper=[(a+b+d+e)//2,(a+c+d+f)//2,(b+c+e+f)//2]
    result=Q(0)
    for k in range(max(lower), min(upper)+1):
        m=1
        for t in lower:m*=factorial(k-t)
        for t in upper:m*=factorial(t-k)
        result+=Q((-1)**k*factorial(k+1),m)
    return result

def weights(n,J,a):
    square=(2*a+1)*triangle(n,n,2*a)*triangle(n,J,2*a)
    power=Q(1)
    while square<1: square*=4;power*=2
    while square>=4: square/=4;power/=2
    return square,power

def zeros(m,k=None):
    return [[Q(0)]*(m if k is None else k) for _ in range(m)]

def tr(m):return list(zip(*m))
def product(a,b):
    return [[sum((x*y for x,y in zip(row,col) if x and y), Q(0)) for col in tr(b)] for row in a]

def pd(matrix):
    """Exact Schur complements; return every leading positive pivot."""
    assert all(not isinstance(entry, float) for row in matrix for entry in row)
    m=[[Q(entry) for entry in row] for row in matrix]; piv=[]
    assert all(m[i][j]==m[j][i] for i in range(len(m)) for j in range(i))
    for k in range(len(m)):
        pivot=m[k][k];assert pivot>0,('nonpositive pivot',k,pivot);piv.append(pivot)
        for i in range(k+1,len(m)):
            f=m[i][k]/pivot
            for j in range(i,len(m)):
                m[j][i]-=f*m[j][k]
    return piv

def verify(data, magnetic=None):
    n=data['n']; assert (n,data['depth']) in [(26,5),(27,5)]
    Js=range(n%2,3*n+1,2)
    pairs={J:list(range(abs(J-n)//2,min(n,(J+n)//2)+1)) for J in Js}
    sq={};q={}
    for J,aa in pairs.items():
        for a in aa:sq[J,a],q[J,a]=weights(n,J,a)
    R={};seeds={};S={}
    for J,aa in pairs.items():
        dim=len(aa); d=[(-1)**(n-a) for a in aa]
        if magnetic is None:
            r=[[(-1)**n*racah(n,n,2*a,n,J,2*b)*sq[J,b]/(q[J,a]*q[J,b]) for b in aa] for a in aa]
        else:
            r=[[magnetic.swap(n,J,a,b,sq) for b in aa] for a in aa]
        R[J]=r
        inds=[i for i in range(dim) if d[i]>0]
        # The six permutations on the + first-swap columns reduce to
        # I,I,R,DR,R,DR. No square-root normalization is necessary.
        ident=[[Q(i==k) for k in inds] for i in range(dim)]
        ri=[[row[k] for k in inds] for row in r]
        dri=[[d[i]*x for x in row] for i,row in enumerate(ri)]
        seeds[J]=(ident,ri,dri)
        S[J]=zeros(dim)
        for i,a in enumerate(aa):S[J][i][i]=Q(data['trace_multiplier'])*(J+1)*sq[J,a]
    for ell,a,b,w in data['detection']:
        assert 0<=ell<=5 and 0<=a<=n and 0<=b<=n and abs(a-b)<=ell<=a+b
        for J,aa in pairs.items():
            if a not in aa or b not in aa:continue
            i,k=aa.index(a),aa.index(b)
            if magnetic is None:
                h=((-1)**(b+(n+J)//2)*(J+1)*q[J,a]*q[J,b]*triangle(n,J,2*a)*triangle(n,J,2*b)*racah(2*a,n,J,n,2*b,2*ell))
            else:
                h=magnetic.detection(n,J,a,b,ell,sq)
            v=Q(w)*h
            for m,rm in enumerate(R[J][i]): S[J][k][m]+=v*rm
            S[J][k][i]-=v/2
    # Compute the adjoint of the transfer by its single-6j magnetic-index
    # expression. The transfer is over all spectator spins of both parities.
    dual={}; qp=[]
    for J,payload in data['grams']:
        assert J in pairs and J not in dual
        aa=pairs[J]; m=len(aa); assert len(payload)==m*(m+1)//2 and data['den']>0
        it=iter(payload); g=zeros(m)
        for i in range(m):
            for j in range(i,m):g[i][j]=g[j][i]=Q(next(it),data['den'])
        qp.extend(pd(g));dual[J]=g
    for p,aa in pairs.items():
        adj=zeros(len(aa))
        for i,a in enumerate(aa):
            for k,b in enumerate(aa[:i+1]):
                value=Q(0)
                for J,g in dual.items():
                    aaJ=pairs[J]
                    if a in aaJ and b in aaJ:
                        if magnetic is None:
                            coefficient=((-1)**n*(p+1)*q[p,a]*q[p,b]*triangle(n,p,2*a)*triangle(n,p,2*b)
                                         *racah(2*a,n,J,2*b,n,p)/(q[J,a]*q[J,b]))
                        else:
                            coefficient=magnetic.transpose(n,J,p,a,b,sq)
                        value+=coefficient*g[aaJ.index(a)][aaJ.index(b)]
                adj[i][k]=adj[k][i]=value
        moved=product(tr(R[p]),adj)
        form=[[S[p][i][j]-moved[i][j] for j in range(len(aa))] for i in range(len(aa))]
        S[p]=[[(form[i][j]+form[j][i])/2 for j in range(len(aa))] for i in range(len(aa))]
    sp=[]
    for J,ws in seeds.items():
        if not ws[0] or not ws[0][0]:continue
        summands=[product(tr(w),product(S[J],w)) for w in ws]
        slack=[[sum(v,Q(0))/3 for v in zip(*rows)] for rows in zip(*summands)]
        sp.extend(pd(slack))
    rhs=8*Q(data['trace_multiplier']);assert rhs<0
    print(n,'exact contradiction',rhs,'detection rows',len(data['detection']),'swap Gram blocks',len(dual),'positive pivots',len(qp),len(sp),'minimum seed pivot',float(min(sp)))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    for s in sys.argv[1:]:
        with gzip.open(s,'rt') as f: verify(json.load(f))
