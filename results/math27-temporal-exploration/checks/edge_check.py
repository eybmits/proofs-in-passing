"""Independent bit-parallel audit of the edgewise statement for n=4.

Each bit represents a suffix of L-1 connected snapshots. Enumerate the
first snapshot separately. The distinguished pair is 01, sufficient by
vertex permutation symmetry. Strict cycles are tested directly by all
ordered simple vertex words and strictly increasing subsets of slots.
"""
from itertools import combinations, product
from verify import connected_graphs, cycle_words


def audit(L):
    n = 4
    pair = (0, 1)
    graphs = list(connected_graphs(n))
    choices = len(graphs)
    width = choices ** (L - 1)
    all_bits = (1 << width) - 1
    edges = list(combinations(range(n), 2))
    suffix = []
    for t in range(L - 1):
        block = choices ** t
        ones = (1 << block) - 1
        table = {}
        for u, v in edges:
            word = sum(ones << (block * i) for i, g in enumerate(graphs)
                       if v in g[u])
            filled = word
            shift = choices * block
            while shift < width:
                filled |= filled << shift
                shift *= 2
            table[(u, v)] = filled & all_bits
        suffix.append(table)
    cycles = [tuple(tuple(sorted(e)) for e in c) for c in cycle_words(n)]
    cycles = [c for c in cycles if pair in c]
    static_cycles = set(tuple(sorted(c)) for c in cycles)
    # With and without using slot zero. Reuse these masks across its choices.
    rest = 0
    start = {e: 0 for e in edges}
    for c in cycles:
        for clocks in combinations(range(L), len(c)):
            matches = all_bits
            for t, e in zip(clocks, c):
                if t:
                    matches &= suffix[t - 1][e]
            if clocks[0]:
                rest |= matches
            else:
                start[c[0]] |= matches
    union = {e: 0 for e in edges}
    for row in suffix:
        for e in edges:
            union[e] |= row[e]
    miss = total_static = total_temporal = 0
    for g in graphs:
        timed = rest
        active = union.copy()
        for u, v in edges:
            if v in g[u]:
                timed |= start[(u, v)]
                active[(u, v)] = all_bits
        static = 0
        for c in static_cycles:
            matches = all_bits
            for e in c:
                matches &= active[e]
            static |= matches
        assert not timed & ~static
        total_temporal += timed.bit_count()
        total_static += static.bit_count()
        miss += (static ^ timed).bit_count()
    print("n=4 L=", L, "sequences", choices ** L, "01 on static cycle", total_static,
          "01 on strict cycle", total_temporal, "difference", miss)
    assert (miss == 0) == (L >= n + 1)
    # Cross-check the static count independently. If 01 is present but
    # a bridge in the union, every snapshot contains it with the same cut.
    # Of the four possible cuts separating 0 and 1, two have side sizes
    # 1+3 (four choices per slot) and two have sizes 2+2 (one choice).
    absent = sum(1 not in g[0] for g in graphs)
    bridges = 2 * 4**L + 2
    assert choices**L - total_static == absent**L + bridges
    print("Schedules with 01 present but on no strict cycle",
          choices**L - total_temporal - absent**L)


def component(g, pair):
    """Component of vertex 0 after deleting the distinguished edge."""
    reached = {0}
    queue = [0]
    while queue:
        x = queue.pop()
        for y in g[x]:
            if y not in reached and tuple(sorted((x, y))) != pair:
                reached.add(y)
                queue.append(y)
    return frozenset(reached)


def replacements(n, m):
    """Check all legal alternatives for the last slot of a fixed prefix.

    A bit marks a connected last snapshot. Eliminate each bit completing
    a strict cycle through 01. If any remaining snapshot includes 01, all
    must include it, as a bridge with the same cut, whenever m >= n.
    """
    S = list(connected_graphs(n))
    pair = 0, 1
    E = tuple(combinations(range(n), 2))
    loc = [{e for e in E if e[1] in g[e[0]]} for g in S]
    mask = {e: sum(1 << i for i, G in enumerate(loc) if e in G) for e in E}
    label = []
    for i, g in enumerate(S):
        if pair not in loc[i]:
            label.append(None)
        else:
            label.append(component(g, pair))
    words = []
    for word in cycle_words(n):
        undirected = [tuple(sorted(e)) for e in word]
        if pair not in undirected:
            continue
        for times in combinations(range(m), len(word)):
            # Variable slot is last by cyclic invariance.
            fixed = tuple((t, e) for t, e in zip(times, undirected) if t < m - 1)
            blocked = mask[undirected[-1]] if times[-1] == m - 1 else (1 << len(S)) - 1
            words.append((fixed, blocked))
    viable = with_edge = many = violations = total = 0
    for pre in product(loc, repeat=m - 1):
        possible = (1 << len(S)) - 1
        for fixed, blocked in words:
            if all(e in pre[t] for t, e in fixed):
                possible &= ~blocked
                if possible == 0:
                    break
        if not possible:
            continue
        viable += 1
        total += possible.bit_count()
        if possible & mask[pair]:
            with_edge += 1
            many += int(possible.bit_count() > 1)
            labels = {q for i, q in enumerate(label) if possible >> i & 1}
            if len(labels) != 1 or None in labels or any(1 in q for q in labels):
                violations += 1
    print(f"n={n} L={m} replacement test with {total} admissible schedules",
          f"in {viable} groups, {with_edge} groups with 01 in a last slot,",
          f"{many} of these with multiple choices, {violations} violations")
    assert (violations == 0) == (m >= n)


if __name__ == "__main__":
    audit(4)
    audit(5)
    replacements(3, 3)
    replacements(4, 3)
    replacements(4, 4)
