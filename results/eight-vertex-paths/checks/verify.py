"""Finite checks for Eight-vertex paths in graphs without a nine-vertex path.

Python 3.9+ with no third-party packages. The structural reduction and the
bounds for unbounded order are given in the paper. All comparisons below
use integer or rational arithmetic.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial

if not __debug__:
    raise SystemExit("Run without -O so that the checks are enabled.")


def falling3(n):
    return n*(n-1)*(n-2)


@lru_cache(None)
def F(m):
    if m < 8:
        return 0
    b = (m-4)//4
    result = 6*b*falling3(m-4-b)
    assert result == max(6*(m-4-i)*falling3(i) for i in range(1, m-4))
    return result


def H(m):
    return 24*falling3(m-5)


def A(m):
    s = m-6
    return max(F(m), 72*s*(s-1)+6*falling3(s),
               Fraction((m-4)**4, 4))


def p(t):
    return 2*t**3 - 24*t**2 + 190*t - 588


def numbers():
    assert (F(39), H(39), F(40), H(40)) == (842400, 861696, 947700, 942480)
    for t in range(7, 30):
        s = t - 6
        assert (H(t+2)-H(t))//2 - p(t) == 2*s*s*(30-s)+26*s-48 > 0
    for m in range(8, 201):
        M = m - 4
        maximizers = [a for a in range(1, M) if 6*(M-a)*falling3(a) == F(m)]
        assert maximizers == [a for a in range(1, M) if 3*M-1 <= 4*a <= 3*M+3]
        assert F(m+1)*m**4 > F(m)*(m+1)**4
        assert (F(m) > H(m)) == (m >= 40)
        if m < 40:
            assert A(m) <= H(m)
            assert m == 8 or A(m) < H(m)
        if m >= 30:
            assert A(m) == F(m)
            assert 4*F(m) > m**4
            assert F(m) > 72*m*m + 6*m**3
        if m == 8:
            continue
        B = max(H(m), 720*(m-7), F(m))
        assert (m-2)**3 < H(m) and m**4 < 6*B
        for t in range(6, m-1):
            residual = A(t) if t >= 8 else 0
            assert residual+(m-t)*p(t) < B
        for r in range(m-7):
            k = m-7-r
            assert 72*r*(r+1)+k*(240+96*r) < H(m)
        s = m-7
        assert 168*s + 72*s*(s-1) < H(m)
    # Both sides of the comparison identity are cubics in x.
    for x in range(4):
        t = 30+x
        assert 32*(6*falling3(Fraction(3*(t-4), 4))-p(t)) == (
            17*x**3+1002*x**2+14908*x+11736)
    print("Crossovers, all splits and component inequalities through order 200 checked.")


def path_counts(weights, edges, lengths=(8,9)):
    """Count unoriented paths directly in a blow-up, using multiplicities.
    Each class of twins is independent. A listed edge joins all vertices
    in the corresponding two classes. Singleton classes allow arbitrary cores.
    """
    adj = [set() for _ in weights]
    for i, j in edges:
        assert i != j
        adj[i].add(j)
        adj[j].add(i)

    @lru_cache(None)
    def extend(tail, available, remaining):
        if remaining == 0:
            return 1
        total = 0
        for j in adj[tail]:
            k = available[j]
            if k:
                nxt = available[:j] + (k-1,) + available[j+1:]
                total += k * extend(j, nxt, remaining-1)
        return total

    answer = []
    for order in lengths:
        assert order >= 2
        total = sum(k * extend(i, weights[:i] + (k-1,) + weights[i+1:], order-1)
                    for i,k in enumerate(weights) if k)
        assert total%2 == 0
        answer.append(total//2)
    extend.cache_clear()
    return tuple(answer)


def constructions():
    """Split off a single vertex of each large class for edge deletions."""
    optional = list(combinations(range(3), 2))
    for n in (8, 9, 10, 11, 15, 16, 17, 18, 19, 38, 39, 40, 41, 42, 43, 44, 55, 167):
        A = n - 5
        pair = [(i,j) for i in range(3) for j in (3,4,5,6)] + [(3,4)]
        weights = (1,1,1,1,1,A-1,1)
        for mask in range(8):
            tri = [e for i,e in enumerate(optional) if mask >> i & 1]
            assert path_counts(weights, pair+tri) == (H(n), 0)
        for edge in [(0,3),(0,4),(3,4),(0,6)]:
            v,w = path_counts(weights, [e for e in pair+optional if e != edge])
            assert v < H(n) and w == 0
        M = n-4
        for a in range((3*M+2)//4, (3*M+3)//4+1):
            b = M-a
            edges = [(i,j) for i in range(3) for j in (3,4,5)] + [(3,6),(3,7)]
            weights = (1,1,1,1,a-1,1,b-1,1)
            for mask in range(8):
                tri = [e for i,e in enumerate(optional) if mask >> i & 1]
                assert path_counts(weights, edges+tri) == (F(n), 0)
            for edge in [(0,3),(0,5),(3,7)]:
                v,w = path_counts(weights, [e for e in edges+optional if e != edge])
                assert w == 0 and v < F(n)
    print("Construction counts, optional edges and single-edge deletions at selected orders checked.")


def interpolations():
    # Path counts are polynomials in the sizes of twin classes. Each
    # order of class labels contributes falling factorials of degree at
    # most eight in each variable. Nine values per variable suffice.
    clique = list(combinations(range(4), 2))
    pairs = clique + [(0,4),(1,4),(2,5),(3,5)]
    rays = clique + [(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)]
    star = list(combinations(range(6),2)) + [(0,6),(1,6),(6,7),(0,8),(1,8)]
    for a,b in product(range(9), repeat=2):
        got, = path_counts((1,)*4+(a,b), pairs, (8,))
        assert got == 4*a*(a-1)*b*(b-1)
        got, = path_counts((1,)*7+(a,b), star, (8,))
        assert got == 72*b*(b+1)+a*(240+96*b)
        for c in range(9):
            got, = path_counts((1,)*4+(a,b,c), rays, (8,))
            assert got == 2*a*b*c*(a+b+c-3)
    print("Exact counts for disjoint pairs, three rays and the two-contact star checked.")


def rooted_slots():
    # Different exterior positions of one footprint denote distinct vertices.
    # Once their ordered list is chosen, their identifiers are immaterial.
    footprints = {'E': {0, 2, 4}, 'F': {0, 3}}
    counts = Counter()
    for suffix in product((1, 2, 3, 4, 5, 'E', 'F'), repeat=5):
        core = [x for x in suffix if isinstance(x, int)]
        if len(set(core)) < len(core):
            continue
        w = (0,) + suffix
        if any((u in footprints and v not in footprints[u]) or
               (v in footprints and u not in footprints[v])
               for u, v in zip(w, suffix)):
            continue
        types = ''.join(v for v in suffix if v in footprints)
        positions = ''.join(str(i) for i, v in enumerate(w) if v in footprints)
        counts[types, positions] += 1
    assert counts['', ''] == 120
    for word, row in [('E', (48, 12, 12, 12, 48)), ('F', (24, 0, 0, 0, 24))]:
        assert tuple(counts[word, t] for t in '12345') == row
    for word, row in [('EE', (6, 0, 6, 0, 0, 6)), ('EF', (0, 0, 6, 0, 2, 0)),
                      ('FE', (0, 2, 6, 0, 0, 0)), ('FF', (0,)*6)]:
        assert tuple(counts[word, t] for t in ('13', '14', '15', '24', '25', '35')) == row
    assert {k: v for k, v in counts.items() if len(k[0]) >= 3} == {('EEE', '135'): 2}
    print("All five-slot rooted suffix types agree.")


def edges(words):
    return {frozenset(e) for e in words}


def q_models():
    fixtures = [
        ('ab ac ad bc bd cd', 24, (0, 24, 0, 0, 24, 0)),
        ('ab ac bc de', 0, (0, 0, 12, 12, 0, 0)),
        ('ab ac bc ad ae', 8, (0, 8, 4, 4, 8, 0)),
        ('ab ac bc ad de', 8, (4, 8, 16, 16, 8, 4)),
        ('ab ac bc ad be', 10, (2, 10, 8, 8, 10, 2)),
    ]
    models = set()
    for text, paths, split in fixtures:
        e = edges(text.split())
        def good(seq):
            return edges(zip(seq, seq[1:])) <= e
        ordered = tuple(sum(good(w[:i]) and good(w[i:]) for w in permutations("abcde"))
                        for i in range(6))
        assert ordered == split
        assert sum(good(w) for w in permutations("abcde", 4)) == paths
        for labels in permutations(range(5)):
            move = dict(zip("abcde", labels))
            models.add(frozenset(frozenset(move[x] for x in pair) for pair in e))
    # All labelled seven-cycle cores including every choice of chords.
    cycle = edges((i, (i+1) % 7) for i in range(7))
    chords = sorted(edges(combinations(range(7), 2)) - cycle,
                    key=lambda edge: sorted(edge))
    bits = {edge: 1 << j for j, edge in enumerate(chords)}
    for end in (2, 3):
        remaining = [i for i in range(7) if i not in (0, end)]
        blockers = set()
        for inner in permutations(remaining):
            seq = (0, *inner, end)
            blockers.add(sum(bits.get(e, 0) for e in edges(zip(seq, seq[1:]))))
        total = 0
        for mask in range(1 << len(bits)):
            if any(not (block & ~mask) for block in blockers):
                continue
            present = cycle | {e for e, bit in bits.items() if mask & bit}
            induced = {frozenset((i, j)) for i, j in combinations(range(5), 2)
                       if frozenset((remaining[i], remaining[j])) in present}
            assert any(induced <= model for model in models)
            total += 1
        print("No spanning path at rim distance", end,
              "in", total, "labelled cores. All five-vertex models checked.")


def count_required(core, footprints):
    """Direct labelled vertex paths containing every requested exterior vertex."""
    n = core+len(footprints)
    adj = [set(range(core))-{i} for i in range(core)]
    for i, fp in enumerate(footprints, core):
        adj.append(set(fp))
        for v in fp:
            adj[v].add(i)
    required = sum(1 << i for i in range(core, n))
    states = Counter((i, 1 << i) for i in range(n))
    for _ in range(7):
        new = Counter()
        for (u, used), count in states.items():
            for v in adj[u]:
                if not used & (1 << v):
                    new[v, used | (1 << v)] += count
        states = new
    ordered = sum(value for (_, mask), value in states.items() if mask & required == required)
    assert ordered % 2 == 0
    return ordered//2


def six_relaxations():
    # A clique on the six anchors, exterior singleton contacts or one marked pair.
    # The two ends of the mark are 0 and 1 here. Rim adjacency is deliberately
    # dropped, since these are relaxed counts in a clique.
    kinds = [(i,) for i in range(6)] + [(0, 1)]
    for r, bound in [(2, 144), (3, 36), (4, 0)]:
        found = max(count_required(6, fp) for fp in combinations_with_replacement(kinds, r))
        assert found <= bound
        print("Single marked pair,", r, "fixed nonanchors, maximum", found,
              "against", bound)
    for types in combinations_with_replacement(((0, 1), (0, 2)), 3):
        assert count_required(4, [*types, (0, 2, 3)]) <= 36
    print("Exceptional fourth anchor checked.")


def components():
    def connected(m):
        if m < 8:
            return 0
        if m == 8:
            return factorial(8)//2
        return max(H(m), 720*(m-7), F(m))

    def target(n):
        if n < 18:
            return 20160*(n//8)
        return H(n) if n < 40 else F(n)

    # Track all optimal multisets of component orders, ignoring those
    # too small to contain any eight-vertex path.
    dp = [(0, {()})]
    for n in range(1, 201):
        counts = [connected(m)+dp[n-m][0] for m in range(1,n+1)]
        opt = max(counts)
        types = {tuple(sorted(prev+((m,) if m >= 8 else ())))
                 for m,v in enumerate(counts,1) if v == opt for prev in dp[n-m][1]}
        pred = (8,)*(n//8) if n < 18 else (n,)
        assert opt == target(n) and types == {pred}, (n, opt, types)
        dp.append((opt, types))
    print("Component optimization and equality types through order 200 checked.")


if __name__ == "__main__":
    constructions()
    interpolations()
    q_models()
    rooted_slots()
    six_relaxations()
    numbers()
    components()
