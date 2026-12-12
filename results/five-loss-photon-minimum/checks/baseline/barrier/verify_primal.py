"""Exact primal check of the baseline three-copy system and a violated swap-PPT test.

Uses Python's standard library. The angular-momentum factorial coefficients
come from the adjacent MIT-licensed Xiang checker adapted in verify_depth.py.
"""
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as F
import gzip,json,sys,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_depth import _d2,_srac,_dyadic_qd,_check_ldlt_pos

def transpose(a):return list(zip(*a))

def matmul(a,b):
    bt=transpose(b)
    return [[sum(x*y for x,y in zip(row,col) if x and y) for col in bt] for row in a]

def zeros(m):return [[0]*m for _ in range(m)]

def positive(mat,den):
    m=len(mat); scale=2**52; small=zeros(m)
    for r in range(m):
        for c in range(m):
            v=mat[r][c]
            assert v==mat[c][r]
            # After rounding down, the residual has all entries in [0,1).
            small[r][c]=F((v.numerator*scale)//(v.denominator*den) - (m if r==c else 0))
    # scale*mat/den = small + (m I + residual). The second summand is
    # strictly diagonally dominant with positive diagonal, hence positive.
    return _check_ldlt_pos(small)

def verify(path):
    cert=json.loads(gzip.decompress(path.read_bytes()));n=cert['n'];dep=cert['depth'];K=cert['K'];assert (n,dep,K)==(27,5,2)
    den=int(cert['common_denominator_hex'],16);base=cert['dyadic_denominator'];assert isinstance(base,int) and den>0 and base>0 and den%base==0;mul=den//base
    nums=[v*mul if type(v) is int else int(v,16) for v in cert['seed_entries']];assert len(nums)==1575
    js=list(range(n%2,3*n+1,2));spins={j:list(range(abs(n-j)//2,min(n,(n+j)//2)+1)) for j in js};ix={j:{a:i for i,a in enumerate(spins[j])} for j in js}
    q={}; d={}; z={}; swapped={}; wp=cert['swap_witness']; jstar=wp['twiceJ']; assert wp['pair_spins']==spins[jstar];vtest=wp['vector_numerators'];vden=wp['vector_denominator'];assert len(vtest)==len(spins[jstar]) and vden>0 and all(type(v) is int for v in vtest)
    start=0;seed_count=0;ptr_count=0
    for j in js:
        aa=spins[j]; m=len(aa);keep=[r for r,a in enumerate(aa) if (n-a)%2==0]; p=len(keep); h=zeros(p);hfull=zeros(m)
        for r in range(p):
            for c in range(r,p):
                h[r][c]=h[c][r]=hfull[keep[r]][keep[c]]=hfull[keep[c]][keep[r]]=nums[start];start+=1
        seed_count+=len(positive(h,den))
        for a in aa:q[j,a],d[j,a]=_dyadic_qd((2*a+1)*_d2(n,n,2*a)*_d2(n,j,2*a))
        R=[[(-1)**n*_srac(n,n,2*a,n,j,2*b)*q[j,b]/q[j,a]*(2*b+1)*_d2(n,n,2*b)*_d2(n,j,2*b) for b in aa] for a in aa]
        # In the group average, I and D give the same embedded seed, R and
        # RD give the same second term, and DR and DRD give its D-conjugate.
        rq=[[row[c] for c in keep] for row in R]; rot=matmul(matmul(rq,h),transpose(rq))
        z[j]=[[(hfull[r][c]+(2 if (a-b)%2==0 else 0)*rot[r][c])*F(1,3) for c,b in enumerate(aa)] for r,a in enumerate(aa)]
        swapped[j]=matmul(R,z[j]); assert all(swapped[j][r][c]==swapped[j][c][r] for r in range(m) for c in range(m))
    assert start==len(nums)
    trace=sum((j+1)*d[j,a]*z[j][r][r] for j in js for r,a in enumerate(spins[j]));assert trace==K**3*den

    @lru_cache(None)
    def h(j,a,b,l):
        return (-1)**(b+(n+j)//2)*(j+1)*q[j,a]*q[j,b]*_d2(n,j,2*a)*_d2(n,j,2*b)*_srac(2*a,n,j,n,2*b,2*l)
    def support(a,b):return [j for j in js if a in ix[j] and b in ix[j]]
    eq_count=1
    for l in range(dep+1):
        for a in range(n+1):
            for b in range(abs(l-a),min(n,l+a)+1):
                residual=0
                for j in support(a,b):
                    r,c=ix[j][a],ix[j][b]; residual+=h(j,a,b,l)*(swapped[j][r][c]-z[j][c][r]/K)
                assert residual==0,(l,a,b);eq_count+=1
    assert eq_count==904
    diag=[sum((j+1)*d[j,a]*z[j][ix[j][a]][ix[j][a]] for j in support(a,a)) for a in range(n+1)]
    f=[[(-1)**(n+a)*(2*l+1)*_d2(n,n,2*a)*_d2(n,n,2*l)*_srac(n,n,2*a,n,n,2*l) for a in range(n+1)] for l in range(n+1)]
    A=[sum(c*x for c,x in zip(row,diag))/K for row in f];B=[sum((-1)**l*c*x for c,x in zip(row,A)) for l,row in enumerate(f)];S=[sum((-1)**(l+a)*c*x for a,(c,x) in enumerate(zip(row,A))) for l,row in enumerate(f)];g=A+[b-a/K for b,a in zip(B,A)]+S;assert min(g)>=0
    zeros_g=[i for i,v in enumerate(g) if v==0];assert zeros_g==list(range(n+1,n+dep+2))

    pt={j:zeros(len(spins[j])) for j in js};test_value=0
    for a in range(n+1):
        for b in range(a,n+1):
            ss=support(a,b);need_pt=(b-a)%2==0;need_sw=(jstar in ss)
            if not (need_pt or need_sw):continue
            ell=range(abs(a-b),min(a+b,n)+1)
            C=[[h(j,a,b,l) for l in ell] for j in ss]
            weights=[(-1)**l*(2*l+1)*(2*a+1)*(2*b+1)*_d2(n,n,2*a)*_d2(n,n,2*b)*_d2(2*a,2*b,2*l)*_d2(n,n,2*l) for l in ell]
            def apply(mats,targets):
                u=[mats[j][ix[j][a]][ix[j][b]] for j in ss]; angles=[w*sum(row[k]*v for row,v in zip(C,u)) for k,w in enumerate(weights)]
                return [sum(c*t for c,t in zip(C[i],angles))/((ss[i]+1)*d[ss[i],a]*d[ss[i],b]) for i in targets]
            if need_pt:
                for j,w in zip(ss,apply(z,range(len(ss)))):
                    r,c=ix[j][a],ix[j][b];pt[j][r][c]=pt[j][c][r]=w
            if need_sw:
                v=apply(swapped,[ss.index(jstar)])[0];r,c=ix[jstar][a],ix[jstar][b];test_value+=v*vtest[r]*vtest[c]*(2 if r!=c else 1)
    for j in js:
        for par in [0,1]:
            ind=[r for r,a in enumerate(spins[j]) if a%2==par];block=[[pt[j][r][c] for c in ind] for r in ind];ptr_count+=len(positive(block,den))
    test_value/=den*vden**2;assert test_value < -F(1,2000)
    return dict(n=n,depth=dep,feasible=True,seed_coordinates=len(nums),equalities=eq_count,nonnegative_scalar_rows=len(g),zero_scalar_rows=zeros_g,seed_pivots=seed_count,ordinary_PPT_pivots=ptr_count,swap_test_twiceJ=jstar,swap_test_strict_upper_bound='-1/2000',swap_test_display=float(test_value))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    t=time.time();result=verify(Path(sys.argv[1]));result['elapsed_seconds']=time.time()-t;print(json.dumps(result,indent=2))
