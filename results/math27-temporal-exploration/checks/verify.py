"""Small independent checks. Run with Python 3.10+ and no dependencies."""
from collections import Counter, deque
from itertools import combinations, permutations, product


def add(bucket, value):
    """Keep up to three distinct elements."""
    if len(bucket) < 3 and value not in bucket:
        bucket.append(value)


def explore(n, graphs, s):
    """Decision algorithm. graphs[t][v] lists v's neighbors at slot t."""
    L = len(graphs)
    if n == 1:
        return True
    if L < n - 1:
        return False
    if L > n:
        distance = [-1] * n
        distance[s] = 0
        q = deque([s])
        while q:
            x = q.popleft()
            for y in graphs[0][x]:
                if distance[y] < 0:
                    distance[y] = distance[x] + 1
                    q.append(y)
        return L >= 2 * (n - 1) - max(distance)
    slack = L + 1 - n
    states = [[[[] for _ in range(n)] for _ in range(2)] for _ in range(4)]
    states[0][0][s].append(-1)  # no previous vertex yet
    marked = [-1] * n
    for j in range(L):
        cur, nxt = states[j % 4], states[(j + 1) % 4]
        for x in range(n):
            for b in range(slack + 1):
                prev = cur[b][x]
                for r in graphs[j][x]:
                    if any(p != r for p in prev):
                        add(nxt[b][r], x)
            if not slack or not cur[0][x]:
                continue
            prev = cur[0][x]
            for p in prev:
                add(nxt[1][x], p)
            if j + 2 > L:
                continue
            stamp = j * n + x
            for y in graphs[j][x]:
                marked[y] = stamp
            common = []
            for y in graphs[j + 1][x]:
                if marked[y] == stamp:
                    add(common, y)
            if j + 2 == L:
                if any(p != y for p in prev for y in common):
                    return True
            else:
                jump = states[(j + 3) % 4][1]
                for r in graphs[j + 2][x]:
                    if any(p != y and p != r and y != r
                           for p in prev for y in common):
                        add(jump[r], x)
        for row in cur:
            for prev in row:
                prev.clear()
    return any(states[L % 4][slack])


def brute(n, graphs, s):
    """Full visited-set recurrence, with waits allowed in each round."""
    states = {(s, 1 << s)}
    for g in graphs:
        states |= {(y, mask | (1 << y)) for x, mask in states for y in g[x]}
    return any(mask == (1 << n) - 1 for _, mask in states)


def adjacency(n, edges):
    g = [[] for _ in range(n)]
    for x, y in edges:
        g[x].append(y)
        g[y].append(x)
    return tuple(tuple(sorted(neighbors)) for neighbors in g)


def connected_graphs(n):
    edges = list(combinations(range(n), 2))
    for k in range(n - 1, len(edges) + 1):
        for chosen in combinations(edges, k):
            g = adjacency(n, chosen)
            reach = {0}
            for _ in range(n - 1):
                reach |= {y for x in reach for y in g[x]}
            if len(reach) == n:
                yield g


def cycle_words(n):
    """All oriented simple cycles, at all possible starting vertices."""
    for k in range(3, n + 1):
        for v in permutations(range(n), k):
            yield tuple(zip(v, v[1:] + v[:1]))


def step(g, words, state):
    """Greedy earliest available times independently for each cycle."""
    out = []
    for c, k in zip(words, state):
        x, y = c[k]
        k += int(y in g[x])
        if k == len(c):
            return None
        out.append(k)
    return out


def check(n, graphs):
    L = len(graphs)
    if L >= n:
        assert all(sum(map(len, g)) == 2 * (n - 1) for g in graphs)
    if L >= n+1:
        assert all(g == graphs[0] for g in graphs)
    for s in range(n):
        actual = explore(n, graphs, s)
        expected = brute(n, graphs, s)
        if actual != expected:
            raise AssertionError((n, graphs, s, actual, expected))


def exhaustive(n):
    """All connected labelled inputs to horizon n+1, pruning cyclic prefixes."""
    choices = list(connected_graphs(n))
    words = list(cycle_words(n))
    counts = Counter()

    def visit(graphs, state):
        counts[len(graphs)] += 1
        check(n, graphs)
        if len(graphs) == n + 1:
            return
        for g in choices:
            ns = step(g, words, state)
            if ns is not None:
                visit(graphs + [g], ns)

    visit([], [0] * len(words))
    print("n =", n, "connected snapshots =", len(choices),
          "accepted promises by L =", [counts[i] for i in range(n + 2)])
    return n * sum(counts.values())


def sharp(n):
    edges = [(i, (i + 1) % n) for i in range(n)]
    omitted = [(3 * t) % n if n % 2 else 2 * (t % 2) for t in range(n)]
    assert len(set(omitted)) > 1
    assert all(len({(e + sign * t) % n for t, e in enumerate(omitted)}) == n
               for sign in (-1, 1))
    graphs = [adjacency(n, edges[:i] + edges[i + 1:]) for i in omitted]
    if n <= 12:
        check(n, graphs)


def representatives():
    """Test local replacements, including every possible retained triple."""
    for n in range(1, 6):
        base = tuple(range(n))
        def subsets(items):
            for k in range(len(items) + 1):
                yield from combinations(items, k)
        for P in subsets((-1,) + base):
            for C in subsets(base):
                for r in base + (None,):
                    def possible(p_set, c_set):
                        return any(p != y and p != r and y != r
                                   for p in p_set for y in c_set)
                    expected = possible(P, C)
                    for Q in combinations(P, min(3, len(P))):
                        for D in combinations(C, min(3, len(C))):
                            assert expected == possible(Q, D)
    print("All local truncations checked through 5 ordinary labels plus sentinel.")


if __name__ == "__main__":
    total = sum(exhaustive(n) for n in range(1, 5))
    print("Start-specific comparisons on exhaustive inputs =", total)
    for n in range(4, 101):
        sharp(n)
    print("Sharpness schedules checked through n = 100, with exploration through n = 12.")
    representatives()

    # Static trees test longer deadlines and all start-specific distances.
    more = 0
    for g in connected_graphs(5):
        if sum(map(len, g)) == 8:
            for L in range(4, 9):
                check(5, [g] * L)
                more += 5
    print("Additional comparisons on labelled five-vertex static trees =", more)
