"""Regenerate the integer amplitudes in Quartic28.lean from the known published code."""
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'primal'))
from control28 import K,A,B,t,basis,coefficients


def four(z):
    p=[Fraction(x.numerator,x.denominator) for x in reversed(z.to_list())]
    p+=[Fraction(0)]*(4-len(p))
    return [p[0]+A*p[2],-B*p[2],p[1]+A*p[3],-B*p[3]]


def table():
    out=[]
    for C in basis():
        out.append([four(sum((a*K.convert(v[j]) for a,v in zip(coefficients(t),C)),K.zero)) for j in range(29)])
    D=lcm(*(c.denominator for v in out for z in v for c in z))
    N=[[[int(c*D) for c in z] for z in v] for v in out]
    d=gcd(*(c for v in N for z in v for c in z))
    return [[[c//d for c in z] for z in v] for v in N]


if __name__=='__main__':
    for name,v in zip(['u','v'],table()):
        print(f'def {name} : ℕ → Q4')
        for k,z in enumerate(v):
            if any(z):
                print(f'  | {k} => ⟨{", ".join(map(str,z))}⟩')
        print('  | _ => ⟨0, 0, 0, 0⟩\n')
