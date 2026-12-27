"""Compare the decision signature with explicit reconfiguration classes."""
from enumerate import adj, classes, graphs, signature
from cactus import classifier, reachable
import sys


def check(n, blocks):
    graph = adj(n, blocks)
    algorithm = classifier(graph)
    seen = set()
    states = 0
    for cls in classes(graph):
        target = signature(graph, cls)
        assert target not in seen, (blocks, target)
        seen.add(target)
        states += len(cls)
        for start in cls:
            got = algorithm(start)
            assert got == target, (blocks, start, got, target)
    return states, len(seen)


def regression():
    # Hoang's correction, numbered 1 to 6 in the paper.
    g = adj(6, ((0, 1), (1, 2), (2, 3), (3, 5), (2, 4)))
    assert reachable(g, 1 | 16, 4 | 32)
    assert classifier(g)(1 | 16) == (63, (2,))
    for n in range(4, 41, 2):
        g = adj(n, (tuple(range(n)),))
        s = sum(1 << i for i in range(0, n, 2))
        assert not reachable(g, s, sum(g) ^ s)
        assert classifier(g)(s)[0] == s
    assert reachable({}, 0, 0)
    assert not reachable({1: 0, 2: 0}, 1, 2)
    print("regressions passed")


if __name__ == "__main__":
    regression()
    print("vertices graphs independent_sets classes")
    latest = 0
    for n, b in graphs(int(sys.argv[1])):
        if latest != n:
            if latest:
                print(latest, count, states, groups, flush=True)
            count = states = groups = 0
            latest = n
        k, c = check(n, b)
        count += 1
        states += k
        groups += c
    print(latest, count, states, groups)
