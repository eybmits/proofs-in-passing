"""Withdrawal test after Francis and Prabhakaran (FSTTCS 2025, Fig. 1).

Replace Z by an initially empty path of length t in vertices attached
to x_k. Put y_2 at vertex 0, y_1 at vertex 1, and arrange the k modules
(v_i,x_i,u_i,w_i) from left to right with tokens on u_i,w_i.
"""
from cactus import classifier
from enumerate import adj, moves


def instance(k, t):
    blocks = [(0, 1)]
    s = 0
    prev = 1
    for i in range(k):
        v = 2 + 4*i
        x, u, w = v+1, v+2, v+3
        blocks.extend([(prev, v), (v, x, w), (v, u)])
        s |= (1 << u) | (1 << w)
        prev = x
    for z in range(2+4*k, 2+4*k+t):
        blocks.append((prev, z))
        prev = z
    return adj(2+4*k+t, blocks), s


def brute(g, s):
    todo = [s]
    done = {s}
    for t in todo:
        for u in moves(g, t):
            if u not in done:
                done.add(u)
                todo.append(u)
    return any(t & 1 for t in done), len(done)


if __name__ == "__main__":
    print("k, exterior vertices, reachable y_2, BFS class size if enumerated")
    for k in (1, 2, 3, 4, 5, 6, 8, 12, 16, 20, 32):
        for t in (2*k-2, 2*k-1):
            g, s = instance(k, t)
            yes = bool(classifier(g)(s)[0] & 1)
            assert yes == (t >= 2*k-1)
            size = "-"
            if k <= 5:
                exact, size = brute(g, s)
                assert exact == yes
            print(k, t, yes, size, flush=True)
