"""Finite dimension cuts for a putative 14-by-4 zero-hole witness.

Rows and columns are zero based. The first six rows contain the lexicographically
ordered pairs of base columns. The eight other rows each contain one base cell.
"""
from itertools import combinations, combinations_with_replacement, product
import argparse
import json


COLUMN_PAIRS = tuple(combinations(range(4), 2))
COLUMN_TYPES = tuple(combinations_with_replacement(range(4), 2))


def column_profiles(counts):
    """Integer column-pair counts respecting endpoint degrees and binary SOS cuts."""
    allowed = []
    for h in product(*(range((11 - a) // 2 + 1) for a in counts)):
        if sum(h) > 6:
            continue
        deg = [11 - a - 2 * t for a, t in zip(counts, h)]
        for p01 in range(min(deg[0], deg[1]) + 1):
            for p02 in range(min(deg[0] - p01, deg[2]) + 1):
                p03 = deg[0] - p01 - p02
                twice12 = deg[1] + deg[2] - deg[3] + p03 - p01 - p02
                if twice12 < 0 or twice12 % 2:
                    continue
                p12 = twice12 // 2
                p13 = deg[1] - p01 - p12
                p23 = deg[2] - p02 - p12
                if min(p13, p23) < 0:
                    continue
                cross = dict(zip(COLUMN_PAIRS, [p01, p02, p03, p12, p13, p23]))
                if any(h[i] + h[j] + v > 9 - counts[i] - counts[j]
                       for (i, j), v in cross.items()):
                    continue
                allowed.append([h[i] if i == j else cross[i, j] for i, j in COLUMN_TYPES])
    return sorted(allowed)


def column_quotients():
    """Rank-two maps F2^4 -> F2^2 modulo postcomposition with GL(2,2)."""
    patterns = set()
    for words in product(range(4), repeat=4):
        if len(set(words) - {0}) < 2:
            continue
        labels = {0: 0}
        for v in words:
            if v not in labels:
                labels[v] = len(labels)
        patterns.add(tuple(labels[v] for v in words))
    assert len(patterns) == 35
    return sorted(patterns)


def product_obstructions(pairs, nrows=14):
    """List nonzero decomposable real Gram perturbations on a complete board.

    Each nonzero color stands for a distinct projective direction in R^2.
    Equal colors use the identical representative, e.g. (1,0),(0,1),(1,1).
    Rows identified by a matching are unioned, anchored roots map to zero.
    Two surviving components permit a surjection to R^2 and hence a nonzero
    alternating row form. The tensor with the alternating column form is a
    symmetric real perturbation of rectangle data.
    """
    failures = []
    for colors in column_quotients():
        parent = list(range(nrows + 1))
        anchor = nrows

        def root(p):
            while parent[p] != p:
                p = parent[p]
            return p

        def join(i, j):
            i, j = root(i), root(j)
            parent[i] = j

        for p, q in pairs:
            i, c = divmod(p, 4)
            j, d = divmod(q, 4)
            if colors[c] == colors[d]:
                if colors[c]:
                    join(i, j)
            else:
                if colors[c]:
                    join(i, anchor)
                if colors[d]:
                    join(j, anchor)
        classes = {}
        for r in range(nrows):
            k = root(r)
            if k != root(anchor):
                classes.setdefault(k, []).append(r)
        if len(classes) >= 2:
            failures.append({'column_colors': colors, 'unanchored': list(classes.values())})
    return failures


def folded_binary_obstructions(pairs, nrows=14):
    """Bound the SOS dimension after identifying column coefficients within blocks."""
    result = []
    for colors in column_quotients():
        if 3 in colors:
            continue
        variables = 2 * nrows
        parent = list(range(variables + 1))
        anchor = variables

        def root(p):
            while parent[p] != p:
                p = parent[p]
            return p

        def node(p):
            i, c = divmod(p, 4)
            return anchor if not colors[c] else 2*i + colors[c] - 1

        for p, q in pairs:
            parent[root(node(p))] = root(node(q))
        active = {root(i) for i in range(variables)} - {root(anchor)}
        if len(active) > nrows + 1:
            result.append({'column_colors': colors, 'dimension': len(active),
                           'binary_sos_cap': nrows + 1})
    return result


def flat_census():
    result = []
    for counts in combinations_with_replacement(range(9), 4):
        if sum(counts) != 8:
            continue
        plist = column_profiles(counts)
        max_vertical = max(sum(p[COLUMN_TYPES.index((i, i))] for i in range(4)) for p in plist)
        record = {'skeleton': counts, 'profiles': len(plist), 'max_same_column': max_vertical}
        if max(counts) >= 6:
            record['admissible_column_counts'] = plist
        result.append(record)
    assert len(result) == 15
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', help='JSON list of pairs of zero-based cell indices')
    options = parser.parse_args()
    if options.pairs:
        with open(options.pairs) as file:
            pairs = json.load(file)
        if len(pairs) != 18 or len(set(p for e in pairs for p in e)) != 36:
            parser.error('expected 18 disjoint pairs')
        print(json.dumps({'product_perturbations': product_obstructions(pairs),
                          'binary_projection_caps': folded_binary_obstructions(pairs)}, indent=2))
    else:
        print(json.dumps({'column_types': COLUMN_TYPES, 'quotient_count': len(column_quotients()),
                          'skeletons': flat_census()}, indent=2))
