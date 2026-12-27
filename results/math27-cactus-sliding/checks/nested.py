"""Reproducible stress tests on larger cacti with adversarial vertex orders.

The independent checker works on ordinary frozensets of vertex numbers
and constructs legal successors explicitly. It does not import the small
unlabeled-graph generator or its token-move routine.
"""
import random
from collections import Counter
import cactus


def generate(rng, n, family):
    g = [set() for _ in range(n)]
    m, tip = 1, 0
    while m < n:
        if family == "chain":
            p = tip
        elif family == "flower":
            p = 0
        else:
            p = rng.randrange(m)
        t = min(n - m, rng.choice([1, 1, 2, 3, 3, 4, 5, 6]))
        block = [p, *range(m, m+t)]
        for x, y in zip(block, block[1:]+[p]):
            g[x].add(y)
            g[y].add(x)
        tip = rng.randrange(m, m+t)
        m += t
    return g


def reference(g, start):
    todo = [start]
    seen = {start}
    occupied = set(start)
    for state in todo:
        for x in state:
            rest = state - {x}
            for y in g[x]:
                if y not in state and not rest.intersection(g[y]):
                    new = rest | {y}
                    if new not in seen:
                        occupied.add(y)
                        seen.add(new)
                        todo.append(new)
    return occupied, seen


def bridge_pairs(g):
    """Pairs connected by a bridge-only path, by path counts."""
    for x in range(len(g)):
        visits = Counter()
        pending = [(x,{x})]
        while pending:
            u, passed = pending.pop()
            visits[u] += 1
            for y in g[u]-passed:
                pending.append((y,passed|{y}))
        for y in range(x):
            if visits[y] == 1:
                yield x,y


def check(g, rng, stats):
    n = len(g)
    order = list(range(n))
    rng.shuffle(order)
    start = set()
    for x in order:
        if rng.random() < 0.8 and not start.intersection(g[x]):
            start.add(x)
    occ, states = reference(g, frozenset(start))
    stats['instances'] += 1
    stats['states'] += len(states)
    stats['full'] += len(occ) == n
    for _ in range(2):
        rng.shuffle(order)
        labels = {v: 1 << i for i,v in enumerate(order)}
        mask = lambda s: sum(labels[i] for i in s)
        a = {labels[i]: mask(g[i]) for i in order}
        sig = cactus.classifier(a)
        base = sig(mask(start))
        assert base[0] == mask(occ), (g, start, occ, order, base)
        for t in rng.sample(list(states), min(4,len(states))):
            assert sig(mask(t)) == base
        if len(occ)==n:
            for x,y in bridge_pairs(g):
                can = any(x not in t and y not in t for t in states)
                lim = cactus.avoidance_threshold(a, labels[x]|labels[y])
                assert can == (len(start) <= lim), (g,x,y,start,lim)
                stats['vacancy'] += 1


if __name__ == "__main__":
    rng = random.Random(935762)
    stats = Counter()
    for family in ("chain","flower","random"):
        for n in range(13,23):
            for _ in range(12):
                check(generate(rng,n,family),rng,stats)
            print(family,n,stats,flush=True)
