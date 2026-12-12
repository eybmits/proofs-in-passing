"""Independent exact positive control for the published (28,2,6) code.

Uses binary monomials, the paper's three multiplicity coefficients and the
36 enveloping-algebra moment operators of degree at most five.
"""
from fractions import Fraction
from math import comb, factorial
from sympy import Poly, symbols
from sympy.polys.domains import QQ

n=28
A=152035001902
B=3976367230
x=symbols('x')
K=QQ.alg_field_from_poly(Poly((x**2-A)**2-B**2*5217,x),alias='t')
t=K.unit                          # i times sqrt(-A + B*sqrt(5217))
s=(A-t*t)/B                        # sqrt(5217) in this embedding
assert s*s==K.convert(5217) and t*t==A-B*s
one=K.one
I=[2,6,10]


def basis():
    z=lambda j: Fraction(2*(-1)**(j//2)*comb(14,j//2),2**14)+int(j==14)
    V=[]; W=[]
    for j in I:
        v=[Fraction(0)]*29
        v[14]=1
        v[j]=v[28-j]=-Fraction(comb(28,j),2*comb(28,14))*z(14)/z(j)
        hv=h(v)
        w=[-a-2*b for a,b in zip(v,hv)]
        assert h(w)==[(b-3*a)/2 for a,b in zip(v,w)]
        assert all(not a or j%4==2 for j,a in enumerate(v))
        assert all(not b or j%4==0 for j,b in enumerate(w))
        V.append(v);W.append(w)
    return V,W


def h(v):
    out=[Fraction(0)]*29
    for j,a in enumerate(v):
        if a:
            for k in range(29):
                value=sum((-1)**b*comb(j,b)*comb(28-j,k-b)
                          for b in range(max(0,k-28+j),min(j,k)+1))
                out[k]+=a*value/Fraction(2**14)
    return out


def coefficients(t):
    # b_j=c_j*a_j/(c_2*a_2), so the source states are the combinations
    # of v_j/c_j and w_j/c_j. w here additionally carries sqrt(3).
    zz=16*t/26890795
    return [one,-88006*one/324415-68*s/64883+(63745*one/29666-513*s/59332)*zz,
            1522097*one/5378159-188144*s/26890795+zz]


def run():
    V,W=basis(); mats=[V,W]
    vectors=[[sum((a*K.convert(v[j]) for a,v in zip(coefficients(u),M)),K.zero)
             for j in range(29)] for u in [-t,t] for M in mats]
    covectors=[[x/comb(28,i) for i,x in enumerate(v)] for v in vectors[:2]]
    vectors=vectors[2:]
    assert all(v==v[::-1] for v in vectors)  # quaternion x half-turn
    assert all(not v[j] for v in vectors for j in range(1,29,2)) # z half-turn
    def compress(q,r):
        out=[[K.zero,K.zero],[K.zero,K.zero]]
        for j in range(max(0,q),min(28,28+q)+1):
            v=(factorial(j)//factorial(j-q) if q>=0 else factorial(28-j)//factorial(28-j+q))*(28-2*j)**r
            for a in range(2):
                for b in range(2):
                    out[a][b]+=covectors[a][j-q]*v*vectors[b][j]
        return out
    for q in range(-5,6):
        for r in range(6-abs(q)):
            y=compress(q,r)
            assert not y[0][1] and not y[1][0] and 3*y[0][0]==y[1][1]
    assert compress(0,0)[0][0]
    assert compress(6,0)[0][1]
    print('n=28 source code: 36/36 exact scalar moment compressions through rank 5, nonscalar J_+^6, octahedral generator identities verified.')


if __name__=='__main__':
    run()
