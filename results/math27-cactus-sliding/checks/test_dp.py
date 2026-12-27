"""Brute-force the tree dynamic program for all forbidden subsets."""
import sys
import cactus
import enumerate as oracle


def matched_states(n, blocks):
    vertices = set(range(n))
    edge = list(blocks)
    def visit(i, used, occupied):
        if i == len(edge):
            yield sum(1 << x for x in occupied)
            return
        a, b = edge[i]
        yield from visit(i+1, used, occupied)
        if a in used or b in used:
            return
        for x in (a,b):
            if all(not ({u,v} <= occupied|{x}) for u,v in edge):
                yield from visit(i+1, used|{a,b}, occupied|{x})
    yield from visit(0, set(), set())


if __name__ == "__main__":
    trees = cases = 0
    for n, blocks in oracle.graphs(int(sys.argv[1])):
        if len(blocks) != n-1:
            continue
        trees += 1
        g = oracle.adj(n,blocks)
        valid = set(matched_states(n,blocks))
        for forbidden in range(1<<n):
            expected = max(x.bit_count() for x in valid if not x & forbidden)
            actual = cactus.capacity(g, forbidden)
            assert expected == actual, (blocks,forbidden,expected,actual)
            cases += 1
    print(trees,"trees",cases,"forbidden-set comparisons")
