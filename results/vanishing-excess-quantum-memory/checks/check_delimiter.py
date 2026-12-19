"""Finite checks of the binary marker construction in Theorem 1.

The sizes in the state graph tests are intentionally tiny. They test abort
and timeout boundaries at sizes where the full state graph fits in memory.
Only the final diagnostic entropy evaluations use floating point arithmetic.
Run unoptimized under Python 3.10+ without third-party packages.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import log2
from typing import NamedTuple


def words(count):
    return [format(i, f'0{count}b') for i in range(2**count)]


def solve(a, b):
    """Solve a small square linear system in exact rationals."""
    rows = [[Q(x) for x in line]+[Q(y)] for line, y in zip(a, b)]
    for k in range(len(rows)):
        j = next(i for i in range(k, len(rows)) if rows[i][k])
        rows[k], rows[j] = rows[j], rows[k]
        rows[k] = [x/rows[k][k] for x in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][k]:
                rows[i] = [x-rows[i][k]*z for x, z in zip(rows[i], rows[k])]
    return [line[-1] for line in rows]


class State(NamedTuple):
    c: int        # capped trailing zeros
    phase: str    # W waiting, Q query, Z answer, C capture
    k: int = 0    # bits into phase
    x: str = ''   # word in waiting/query, target in answer, prefix in capture
    u: str = ''   # rolling window while querying, prefix while answering
    acc: int = 0  # running xor


def check(m, h, b, W):
    ell, q, marker = m+h-1, 2**h, '0'*b+'1'
    L, expiry = ell+h+m, 3*W
    assert b % 2 == 0 and h <= b and W >= L+b+1
    xs, ys, zs = words(m), words(ell), words(h)

    def f(x, y):
        return ''.join(str(sum(int(x[i])*int(y[i+a]) for i in range(m))%2)
                       for a in range(h))

    def proposal(x, y, z):
        if not x:
            return Q(1, q)
        # Uniform with one value deleted, mixed with weight 1/q of fair.
        return Q(q-1, q)*Q(int(z != f(x, y)), q-1) + Q(1, q*q)

    def prefix_mass(target, prefix):
        c = 1 << (h-len(prefix))
        return c if not target else (q+1)*c - q*target.startswith(prefix)

    def step(s, d):
        c = min(s.c+1, b) if d == '0' else 0
        prob = Q(1, 2)
        if s.phase == 'Z':
            prob = Q(prefix_mass(s.x, s.u+d), prefix_mass(s.x, s.u))
        if s.c == b and d == '1':
            return State(0, 'Q', x=s.x if s.phase == 'W' else ''), prob
        k = s.k+1
        if s.phase == 'W':
            if not s.x or k == expiry:
                return State(c, 'W'), prob
            return State(c, 'W', k, s.x), prob
        if s.phase == 'Q':
            window = (s.u+d)[-h:]
            acc = s.acc
            if s.x and k >= h and s.x[k-h] == '1':
                acc ^= int(window, 2)
            if k == ell:
                return State(c, 'Z', x=zs[acc] if s.x else ''), prob
            return State(c, 'Q', k, s.x, window, acc), prob
        if s.phase == 'Z':
            if k == h:
                return State(c, 'C'), prob
            return State(c, 'Z', k, s.x, s.u+d), prob
        assert s.phase == 'C'
        if k == m:
            return State(c, 'W', x=s.x+d), prob
        return State(c, 'C', k, s.x+d), prob

    def is_start(s):
        return s.phase == 'Q' and not s.k

    def a_label(s):
        return s.x if (s.phase == 'W' and s.c < b//2 and
                       s.k <= W-L-b-1) else ''

    def propagate(s, w):
        mass = Q(1)
        for d in w:
            s, p = step(s, d)
            mass *= p
        return s, mass

    # Every state reachable from empty waiting and every bit transition.
    graph, queue = {}, [State(0, 'W')]
    while queue:
        s = queue.pop()
        if s not in graph:
            graph[s] = [step(s, d) for d in '01']
            assert sum(p for _, p in graph[s]) == 1
            for t, p in graph[s]:
                assert p > 0
                queue.append(t)
    D = len(graph)
    bound = 2*(expiry+L)+b+2
    # Refinement from identity. Equal signatures mean that all continuations
    # of the given length lead to equal states, regardless of earlier bits.
    labels = dict(zip(graph, range(D)))
    for depth in range(1, bound+1):
        ids = {}
        labels = {s: ids.setdefault(tuple(labels[t] for t, _ in branches), len(ids))
                  for s, branches in graph.items()}
        if len(set(labels.values())) == 1:
            break
    assert len(set(labels.values())) == 1
    assert all(propagate(s, '1'*(expiry+L+b+2))[0] == State(0, 'W') for s in graph)
    # Check every word through length b+1 using maximum-likelihood recursion.
    best = {s: Q(1) for s in graph}
    for d in range(1, b+2):
        best = {s: max(best[t]*p for t, p in branches) for s, branches in graph.items()}
        assert max(best.values()) <= Q(4, 2**d)
    # A and its label must depend only on the last W bits. First verify
    # independence of the starting state, then compare to direct parsing.
    labels = {s: a_label(s) for s in graph}
    for _ in range(W):
        ids = {}
        labels = {s: ids.setdefault(tuple(labels[t] for t, _ in branches), len(ids))
                  for s, branches in graph.items()}
    assert len(set(labels.values())) == 1
    for w in words(W):
        s = State(0, 'W')
        for d in w:
            s = graph[s][int(d)][0]
        j = w.rfind(marker)
        i = j+len(marker)
        visible = j >= 0 and W-i >= L and '1' in w[-b//2:]
        assert a_label(s) == (w[i+ell+h:i+L] if visible else '')

    # Every completed hypothetical proposal, including its answer probability.
    # Given an interruption the next procedure must have no stored word.
    for x, y, z in product(['']+xs, ys, zs):
        s = State(0, 'Q', x=x)
        mass = Q(1)
        for k, d in enumerate(y+z):
            s, v = step(s, d)
            mass *= v
            if is_start(s):
                assert marker in (y+z)[:k+1] and s.x == ''
                break
        else:
            assert marker not in y+z and s.phase == 'C'
            assert mass == proposal(x, y, z)/len(ys)

    # Regenerative calculation of the exact stationary law. Embed at all
    # marker ends. After expiry only the detector changes until the next reset.
    wait = [State(i, 'W') for i in range(b+1)]
    a = [[int(s == t)-sum(v for r, v in graph[t] if r == s)
          for t in wait] for s in wait]
    visits = {u: solve(a, [int(s == u) for s in wait]) for u in wait}
    starts = [s for s in graph if is_start(s)]
    empty = State(0, 'Q')
    kernel, occ = {}, {}
    for u in starts:
        dist = {u: Q(1)}
        kernel[u], occ[u] = defaultdict(Q), defaultdict(Q)
        for _ in range(L+expiry+1):
            nxt = defaultdict(Q)
            for s, w in dist.items():
                if s in visits:
                    kernel[u][empty] += w
                    for t, v in zip(wait, visits[s]):
                        occ[u][t] += w*v
                else:
                    occ[u][s] += w
                    for t, v in graph[s]:
                        (kernel[u] if is_start(t) else nxt)[t] += w*v
            dist = nxt
        assert not dist and sum(kernel[u].values()) == 1
    a = [[int(s == t)-kernel[t][s] for t in starts] for s in starts]
    a[-1] = [1]*len(starts)
    mu = solve(a, [0]*(len(starts)-1)+[1])
    pi = {s: sum(w*occ[t][s] for t, w in zip(starts, mu)) for s in graph}
    tot = sum(pi.values())
    pi = {s: w/tot for s, w in pi.items()}
    test = defaultdict(Q)
    for s, w in pi.items():
        for t, p in graph[s]:
            test[t] += w*p
    assert min(pi.values()) > 0 and sum(pi.values()) == 1 and test == pi
    gamma = sum(pi[s] for s in starts)
    assert gamma <= Q(4, 2**(b+1))
    assert sum(w for s, w in pi.items() if s.phase != 'W') <= L*gamma

    # Detect B with a clean detector in parallel with the actual one.
    # Include any cross-cut reset without declaring it internal.
    joint = defaultdict(Q)
    a_marg = defaultdict(Q)
    b_marg = defaultdict(Q)
    dist = defaultdict(Q)
    for s, w in pi.items():
        x = a_label(s)
        a_marg[x] += w
        dist[s, 0, x] += w
    seen = defaultdict(Q)
    for k in range(1, W-ell-h+1):
        nxt = defaultdict(Q)
        for (s, c, x), w in dist.items():
            for d, (t, p) in enumerate(graph[s]):
                if d == 1 and c == b:
                    assert is_start(t)
                    if x:
                        assert t.x == x
                    seen[x, t] += p*w
                else:
                    v = 0 if d else min(b, c+1)
                    if k != b//2 or v < b//2:
                        nxt[t, v, x] += p*w
        dist = nxt
    for (x, t), w in seen.items():
        for y, z in product(ys, zs):
            if marker not in y+z:
                v = w*propagate(t, y+z)[1]
                b_marg[y, z] += v
                if x:
                    joint[x, y, z] += v
    exceptional = sum(w for (x,y,z), w in joint.items() if z == f(x,y))
    assert 0 < sum(joint.values()) <= min(1-a_marg[''], sum(b_marg.values())) <= 1
    assert 0 <= exceptional <= Q(1, q*q)*sum(w for (x, _),w in seen.items() if x)
    assert all(a_marg[x] <= Q(W, len(xs)) for x in xs)
    assert all(v <= Q(W, len(ys)*(q-1)) for v in b_marg.values())

    # Compute information about future bits from single-step information gains
    # over posterior states. Finite synchronisation gives an exact stopping rule.
    def hb(p):
        return -sum(float(x)*log2(float(x)) for x in [p, 1-p] if x)

    @cache
    def information(prior, depth_left):
        if len(prior) == 1 or depth_left == 0:
            return 0.
        paths = [defaultdict(Q), defaultdict(Q)]
        value = 0.
        for s,w in prior:
            value -= float(w)*hb(graph[s][1][1])
            for d,(t,p) in enumerate(graph[s]):
                paths[d][t] += w*p
        value += hb(sum(paths[1].values()))
        for path in paths:
            u = sum(path.values())
            value += float(u)*information(tuple(sorted((s,w/u) for s,w in path.items())), depth_left-1)
        return value

    horizon = depth if m == 1 else b+1
    E = information(tuple(sorted(pi.items())), horizon)
    bad = a_marg['']
    bad_fair = Q(1, 2**(b//2))+(1-Q(1, 2**(b+1)))**(W//(b+1))
    assert 0 < E < hb(bad)+(bad+bad_fair)*log2(D)+h-log2(q-1)
    print(f'm={m}, h={h}, b={b}, W={W}, states={D}, sync={depth}≤{bound}, '
          f'I(state;{horizon} future bits)={E:.8f}, Pr(A∩B)={float(sum(joint.values())):.6f}, '
          f'Pr(A∩B∩exception)={float(exceptional):.6f}, '
          f'posterior laws={information.cache_info().currsize}')
    information.cache_clear()


def orthogonality(m,h):
    """Direct column Gram identity for the centered binary mask."""
    ell, q = m+h-1, 2**h
    rows = []
    for x in range(2**m):
        row = tuple(sum((((x & (y>>a)).bit_count())%2)<<a
                        for a in range(h)) for y in range(2**ell))
        for old in rows:
            assert sum(z == zp for z, zp in zip(row, old))*q == 2**ell
        rows.append(row)
    print(f'Centered mask checked for all {len(rows)} columns at h={h}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check(1, 1, 2, 7)
    check(2, 1, 2, 10)
    check(2, 2, 4, 14)
    for m_,h_ in [(3,1), (6,3), (7,4)]:
        orthogonality(m_,h_)
