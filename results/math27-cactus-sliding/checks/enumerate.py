"""Generate unlabeled connected cacti and compare exact sliding classes."""
from collections import defaultdict
from functools import reduce
from itertools import chain
from operator import or_
import sys

def bits(x):
    while x:
        b=x&-x
        x^=b
        yield b

def canon(n, blocks):
    loc=[[] for _ in range(n)]
    for b in blocks:
        for i,v in enumerate(b):
            loc[v].append((b,b[i+1:]+b[:i]))
    def vertex(v,p):
        def branch(seq,b):
            a=tuple(vertex(u,b) for u in seq)
            return min(a,a[::-1])
        return tuple(sorted(branch(seq,b) for b,seq in loc[v] if b!=p))
    return min(vertex(v,None) for v in range(n))

def graphs(bound):
    small={1:[()]}
    yield 1,()
    for n in range(2,bound+1):
        this={}
        for m in range(1,n):
            for old in small[m]:
                for v in range(m):
                    new=old+((v,*range(m,n)),)
                    key=canon(n,new)
                    if key not in this:
                        this[key]=new
                        yield n,new
        small[n]=list(this.values())

def adj(n,blocks):
    a={1<<i:0 for i in range(n)}
    for b in blocks:
        for i,u in enumerate(b):
            v=b[i-1]
            a[1<<u]|=1<<v
            a[1<<v]|=1<<u
    return a

def independent(a):
    st=[(0,sum(a))]
    while st:
        s,t=st.pop()
        yield s
        while t:
            b=t&-t
            t^=b
            st.append((s|b,t&~a[b]))

def moves(a,s):
    for u in bits(s):
        for v in bits(a[u]):
            if a[v]&s==u:
                yield s^u^v

def classes(a):
    left=set(independent(a))
    while left:
        s=left.pop()
        cls=[s]
        for t in cls:
            for z in moves(a,t):
                if z in left:
                    cls.append(z)
                    left.remove(z)
        yield cls

def parts(a,S):
    while S:
        comp=S&-S
        todo=comp
        while todo:
            u=todo&-todo
            new=a[u]&S&~comp
            comp|=new
            todo=(todo^u)|new
        S^=comp
        yield comp

def signature(a,cls):
    S=reduce(or_,cls)
    return (S,tuple((c&cls[0]).bit_count() for c in parts(a,S)))

def check(a,blocks):
    seen={}
    k=c=0
    for cls in classes(a):
        k+=len(cls)
        c+=1
        sig=signature(a,cls)
        if sig in seen:
            print("COLLISION",blocks,seen[sig],cls,sig)
            raise SystemExit(1)
        seen[sig]=cls
    return k,c

if __name__=="__main__":
    for n,b in graphs(int(sys.argv[1])):
        if not b or m!=n:
            if b: print(m,G,K,C,flush=True)
            G=K=C=0
            m=n
        k,c=check(adj(n,b),b)
        G+=1; K+=k; C+=c
    print(m,G,K,C)
