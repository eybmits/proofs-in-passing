"""Compare the implementation to exact classes on unions of cacti."""
from enumerate import graphs
from replay import check
import sys


def disjoint(bound):
    components = list(graphs(bound - 1))

    def extend(start, size, blocks, count):
        for i in range(start, len(components)):
            n, part = components[i]
            if size + n > bound:
                break
            extra = tuple(tuple(a + size for a in b) for b in part)
            new = blocks + extra
            if count:
                yield size + n, new
            yield from extend(i, size + n, new, count + 1)

    yield from extend(0, 0, (), 0)


if __name__ == "__main__":
    total = states = classes = 0
    for n, b in disjoint(int(sys.argv[1])):
        x, y = check(n, b)
        total += 1
        states += x
        classes += y
    print("graphs independent_sets classes")
    print(total, states, classes)
