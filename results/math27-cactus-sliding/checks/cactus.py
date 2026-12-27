"""Token sliding on cacti, with the input assumed to be a cactus.

The graph is a dictionary. Keys are single-bit vertex names 1 << i, and
values are adjacency masks. A placement is the bitwise OR of its vertex
names. Call reachable(graph, start, target) for the decision procedure.
"""
from functools import lru_cache


def bits(mask):
    while mask:
        vertex = mask & -mask
        mask ^= vertex
        yield vertex


def components(graph, mask):
    while mask:
        seen = todo = mask & -mask
        while todo:
            u = todo & -todo
            new = graph[u] & mask & ~seen
            todo = (todo ^ u) | new
            seen |= new
        mask ^= seen
        yield seen


def induced(graph, mask):
    return {u: graph[u] & mask for u in bits(mask)}


def tree(graph):
    # All callers know their input to be nonempty and connected.
    return sum(a.bit_count() for a in graph.values()) == 2 * (len(graph) - 1)


def capacity(graph, forbidden):
    """Maximum size of a matched independent set missing forbidden."""
    # Status 0 unused, 1 token, 2 matched vacancy. Each used vertex
    # requires exactly one incident matching edge to its opposite type.
    order = [next(iter(graph))]
    parent = {order[0]: 0}
    for v in order:
        for w in bits(graph[v] & ~parent[v]):
            if w in parent:
                raise ValueError("expected a tree")
            parent[w] = v
            order.append(w)
    dp = {}
    for v in reversed(order):
        # (status, matched to parent) -> optimum in this subtree
        table = {}
        for status in range(3):
            if status == 1 and v & forbidden:
                continue
            best = {0: int(status == 1)}
            for w in bits(graph[v] & ~parent[v]):
                update = {}
                for used, old in best.items():
                    for (child, link), add in dp[w].items():
                        if status == child == 1:
                            continue
                        if link and (used or status + child != 3):
                            continue
                        count = used + link
                        update[count] = max(update.get(count, -1), old + add)
                best = update
            for used, value in best.items():
                table[status, int(status != 0) - used] = value
        dp[v] = table
    return max(a for (_, link), a in dp[order[0]].items() if not link)


def peel(graph, keep):
    """Replace a cyclic branch disjoint from the marked bridge path."""
    for p in graph:
        for h in components(graph, sum(graph) ^ p):
            boundary = graph[p] & h
            if h & keep or boundary.bit_count() != 2:
                continue
            branch = induced(graph, h)
            if not tree(branch):
                continue
            a = capacity(branch, boundary)
            flag = any(capacity(branch, boundary | branch[b]) == a
                       for b in bits(boundary))
            length = 2 * a + int(flag)
            assert 0 < length <= len(branch)
            # Reuse discarded names for vertices on the replacement path.
            reduced = induced(graph, sum(graph) ^ h)
            last = p
            for w in list(branch)[:length]:
                reduced[w] = last
                reduced[last] |= w
                last = w
            return reduced
    raise ValueError("no removable cycle")


def avoidance_threshold(graph, marked):
    """Threshold for a connected component with a promised full class.

    The markers are either one vertex or two joined by a path of bridges.
    For token counts admitting a full class, the marked vertices can all
    be emptied exactly when the count is at most the returned threshold.
    """
    if len(graph) == 1:
        return 0
    if marked.bit_count() == 1:
        return len(graph)  # a neighbor is occupiable
    assert marked.bit_count() == 2
    while not tree(graph):
        graph = peel(graph, marked)
    return capacity(graph, marked)


def classifier(graph):
    """Reuse branch computations across calls on the same input graph."""
    @lru_cache(maxsize=8192)
    def threshold(region, boundary):
        return avoidance_threshold(induced(graph, region), boundary)

    def signature(start):
        if start & ~sum(graph) or any(start & graph[u] for u in bits(start)):
            raise ValueError("expected an independent set")
        support = start
        while True:
            parts = list(components(graph, support))
            for v in bits(sum(graph) ^ support):
                if not graph[v] & support:
                    continue
                required = 0
                for c in parts:
                    boundary = graph[v] & c
                    if boundary and (start & c).bit_count() > threshold(c, boundary):
                        required += 1
                        if required > 1:
                            break
                if required <= 1:
                    support |= v
                    break
            else:
                return support, tuple((start & c).bit_count() for c in parts)
    return signature


def reachable(graph, start, target):
    signature = classifier(graph)
    return start.bit_count() == target.bit_count() and signature(start) == signature(target)
