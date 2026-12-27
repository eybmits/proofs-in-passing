# Token sliding on cactus graphs

[Proof (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [Algorithm and checks](checks/) · [Lean lemmas](lean/Cactus.lean)

A slide moves one token along an edge to an empty vertex while keeping all occupied vertices pairwise nonadjacent. On a cactus, every edge belongs to at most one simple cycle. The graph may be disconnected, the tokens are indistinguishable and their number is part of the input.

**Reachability is decidable in polynomial time.** For a placement $I$, let $U(I)$ consist of all vertices that can be occupied in some placement reachable from $I$. Two placements are connected by slides exactly when

1. they have the same support $U(I)=U(J)=U$, and
2. every connected component of the induced graph $G[U]$ holds the same number of tokens in $I$ as in $J$.

The proof gives a polynomial procedure for computing the support. It establishes no length bound for a witnessing sequence.

## How to compute the support

Start with the occupied vertices. Add an outside vertex if a placement reachable inside the current set can leave exactly one of its neighbors occupied. In that case a slide adds the vertex to the support. If no such vertex exists, a first slide leaving the current set would contradict the stopping condition.

By construction, within the current set every vertex can already be occupied. This is the key hypothesis for a reduction used in the test. An outside vertex has at most two neighbors in each current component. To decide whether both can be left vacant, replace cycles away from their connecting path by paths whose orders come from matchings in trees. The proof treats separately the case when every vertex can be occupied but no token can pass across the attachment to the exterior.

[Banerjee and Hoang, Section 6, Open Problem 1](https://arxiv.org/pdf/2612.35252v1#page=53) ask for the complexity of this decision problem. [Hoang's correction](https://hoanganhduc.github.io/events/ISAAC2016/note.pdf) records a counterexample by Francis and Prabhakaran to the confinement test in a [previous cactus algorithm](https://doi.org/10.4230/LIPIcs.ISAAC.2016.37). The support criterion is related to the characterization for [block graphs](https://doi.org/10.4230/LIPIcs.FSTTCS.2025.31).

## Using the algorithm

Use Python 3.10 or later with the standard library. In `checks/`, import `cactus.py`. The graph must be a cactus. Each key is a distinct power of two, and its value is the bitwise union of the keys of its neighbors. A state is the bitwise union of its occupied vertex keys.

```python
from cactus import classifier, reachable

# A triangle on 1, 2, 4 followed by edges 1--8 and 8--16.
graph = {1: 2 | 4 | 8, 2: 1 | 4, 4: 1 | 2, 8: 1 | 16, 16: 8}
assert reachable(graph, 1 | 16, 2 | 8)
assert classifier(graph)(1 | 16) == (31, (2,))

# The two alternating placements on a four-cycle are frozen.
square = {1: 2 | 8, 2: 1 | 4, 4: 2 | 8, 8: 1 | 4}
assert not reachable(square, 1 | 4, 2 | 8)
```

`classifier(graph)` returns a function yielding the support mask and a tuple of component counts in order of least vertex key. Keep the graph fixed while reusing that function. The word-operation estimate in the proof is for the adjacency-matrix algorithm. The example implementation uses arbitrary-precision integer masks.

## Finite checks

Run these commands from `checks/` with assertions enabled. Use a smaller upper bound, such as 8, for a short run of the exhaustive scripts.

| Command | Comparison |
| --- | --- |
| `python3 -B replay.py 12` | Compares the implementation with exact reachability on 33,788 generated connected cacti through 12 vertices, covering 11,396,915 independent sets in 1,022,464 sliding classes. Also runs the six-vertex counterexample and alternating even cycles. |
| `python3 -B disconnected.py 9` | Repeats the comparison on 857 disjoint unions with at least two components, covering 85,094 sets in 23,212 classes. |
| `python3 -B test_peel.py 12` | Checks 70,295 eligible branch choices and 289,683 pairs of a branch and a full class. Compares exterior placements, exterior placements with the attachment empty, and crossings. There are 9,223 pairs without crossings. |
| `python3 -B test_dp.py 11` | Compares tree capacities with direct enumeration of matchings and independent endpoint choices in 621,710 forbidden-set cases on 436 trees. |
| `python3 -B nested.py` | Generates 360 instances on 13 to 22 vertices. A separate set-based search computes the class of a sampled placement. The script tests two vertex orders and checks vacancy queries in full classes. |
| `python3 -B cascade.py` | Tests a family based on [Francis and Prabhakaran, Figure 1](https://doi.org/10.4230/LIPIcs.FSTTCS.2025.31), with an empty exterior path of order $2k-2$ or $2k-1$. The independent search runs only for $k\leq 5$. |

`enumerate.py` builds connected cacti by adjoining bridges and cycles at single vertices. It removes duplicates with a rooted block encoding, allowing reflection of each cycle and minimizing over roots. The reference search explicitly enumerates slides. These comparisons test the implementation at finite sizes. The general argument is in the paper.

## Formalized scope

[The Lean source](lean/Cactus.lean) imports only `Std`. With Lean 4.35.0 selected by [the toolchain pin](lean/lean-toolchain), run

```sh
cd lean
lean -DwarningAsError=true Cactus.lean
```

The file prints the axiom dependencies of all 145 theorems. They use only the standard axioms of propositional extensionality, choice and quotient soundness, or subsets of these.

- `saturation_correct` proves exact support growth with a mathematical test for a legal extension. `expansion_test` reduces the test to marked components under explicit component hypotheses. `criterion` reduces the reachability criterion to uniqueness of full classes within components.
- `clear_of_full` proves the matching obstruction for an embedded branch. `line_group` and `line_facts` establish connectivity and the required coverage on paths. `line_cap`, `line_space` and `length_bound` verify the path parameters.
- `crossing_substitution` proves two-sided preservation of exterior observations and connectivity of represented crossings in a model of the branch, attachment and exterior. It assumes the matched-state tree facts and an attained matching optimum for the removed branch, together with the stated interior and support hypotheses.
- `no_crossing_top` derives the top count and the extra space condition under explicit smaller-graph and exterior-arrival assumptions. `top_substitution` treats the resulting replacement, including absence of crossings and preservation of exterior observations. `vacancy_test` verifies the final tree comparison under its stated tree hypotheses.

The formalization is partial. The paper supplies the general tree connectivity and coverage argument, the translation between graph slides and the branch model, the cactus decomposition and induction, and the dynamic program and complexity analysis. The Python implementation is checked separately.
