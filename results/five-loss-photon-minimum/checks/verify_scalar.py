"""Rational two-copy certificates and the two feasible boundary enumerators."""
import json
from fractions import Fraction
from pathlib import Path
from verify_small import triangle, racah
from sys import argv

def rows(n):
    k=min(5,n)
    identity=[[Fraction(i==a) for a in range(n+1)] for i in range(n+1)]
    mac=[[(-1)**(n+l+a)*(2*l+1)*triangle(n,n,2*a)*triangle(n,n,2*l)*
          racah(n,n,2*a,n,n,2*l) for a in range(n+1)] for l in range(n+1)]
    diff=[[v-e/2 for v,e in zip(r,s)] for r,s in zip(mac,identity)]
    shadows=[[(-1)**a*v for a,v in enumerate(r)] for r in mac]
    eq=[identity[0],[Fraction(1)]*(n+1),*diff[1:k+1]]
    rhs=[Fraction(4,n+1),Fraction(2),*[Fraction(0)]*k]
    return eq,rhs,[*identity,*diff[k+1:],*shadows]

def dot(a,b):
    if len(a)!=len(b):raise ValueError('vector dimension mismatch')
    return sum((x*y for x,y in zip(a,b)),Fraction(0))

def exclude(n,cert):
    eq,rhs,ineq=rows(n)
    y=list(map(Fraction,cert['y']));lam=[Fraction(0)]*len(ineq)
    for i,v in cert['lambda'].items():
        pos=int(i);assert 0<=pos<len(lam);lam[pos]=Fraction(v)
    assert min(lam)>=0 and dot(rhs,y)<0
    assert all(dot(y,list(col))==dot(lam,list(other)) for col,other in zip(zip(*eq),zip(*ineq)))

def permit(n,cert):
    eq,rhs,ineq=rows(n)
    assert cert['n']==n and cert['distance']==6
    v=list(map(Fraction,cert['A']))
    assert [dot(r,v) for r in eq]==rhs and min(dot(r,v) for r in ineq)>=0

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    here=Path(__file__).resolve().parent
    lower={}
    for name in ['small-n-scalar.json','two-copy-lower-d6.json']:
        data=json.loads((here/name).read_text()); assert not set(lower).intersection(data);lower.update(data)
    assert set(map(int,lower))==set(range(1,26))
    for n in range(1,26): exclude(n,lower[str(n)])
    for n in (26,27):
        permit(n,json.loads((here/f'two-copy-n{n}-d6.json').read_text()))
    print('Exact two-copy checks passed. Infeasible at 1 through 25, feasible at 26 and 27.')
