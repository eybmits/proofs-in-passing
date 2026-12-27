"""Audit the replacement lemma against all eligible branches on small cacti."""
from collections import Counter
import sys
import cactus
import enumerate as oracle


def full(g):
    classes = {}
    for c in oracle.classes(g):
        if oracle.signature(g, c)[0] == sum(g):
            k = c[0].bit_count()
            assert k not in classes
            classes[k] = c
    return classes


def profile(c, g, p, exterior):
    outside = {s & exterior for s in c}
    off = {s & exterior for s in c if not s & p}
    crossings = {(s & exterior, t & exterior) for s in c if s & p
                 for t in oracle.moves(g, s) if not t & p and (s ^ t) & exterior}
    return outside, off, crossings


def audit(g, stats):
    initial = full(g)
    v = sum(g)
    for p in g:
        for h in cactus.components(g, v ^ p):
            boundary = h & g[p]
            exterior = v ^ h ^ p
            if boundary.bit_count() != 2 or not exterior:
                continue
            tree = cactus.induced(g, h)
            if not cactus.tree(tree):
                continue
            a = cactus.capacity(tree, boundary)
            flag = any(cactus.capacity(tree, boundary | tree[b]) == a
                       for b in cactus.bits(boundary))
            path = list(tree)[:2*a + int(flag)]
            reduced = cactus.induced(g, v ^ h)
            last = p
            for w in path:
                reduced[w] = last
                reduced[last] |= w
                last = w
            final = full(reduced)
            stats["branches"] += 1
            for k, c in initial.items():
                before = profile(c, g, p, exterior)
                after = profile(final[k], reduced, p, exterior)
                # Retain exact exterior restrictions. Every witness for
                # simultaneous exterior vacancy and p-off must survive.
                assert before == after, (g, k, p, h, before, after)
                stats["classes"] += 1
                stats["flag" + str(int(flag))] += 1
                if before[2]:
                    stats["crossing"] += 1
                else:
                    stats["no_crossing"] += 1
                    assert flag and all((s & (p|h)).bit_count() == a+1 for s in c)
    return stats


if __name__ == "__main__":
    stats = Counter()
    prev = 0
    for n, b in oracle.graphs(int(sys.argv[1])):
        if n > prev:
            if prev:
                print(prev, stats, flush=True)
            prev = n
        audit(oracle.adj(n, b), stats)
    print(prev, stats)
