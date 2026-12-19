# Crossing pairs on a sphere with three holes

Two edges may cross several times. In a drawing, one can charge for every crossing point or charge each pair of edges just once. Gutowski, Jilg, Rutter and Wolff asked whether minimizing these two costs always gives the same answer when a graph is drawn between three boundary circles with prescribed vertex orders. [Original question, §6](https://arxiv.org/html/2612.05732v1#S6)

**The two minima agree whenever every edge joins one common circle to one of the other two.** The result allows arbitrarily many edges, arbitrary cyclic orders, shared boundary vertices and positive integer weights. Each crossing of edges of weights $w_e$ and $w_f$ has cost $w_e w_f$. The source paper's polynomial-time algorithm for counting crossing points therefore also computes the minimum cost of crossing pairs throughout this family. The case with edges between all three pairs of circles remains open. [Proof (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [Source paper, Theorem 4](https://arxiv.org/html/2612.05732v1#Thmtheorem4)

## What forces the extra cost?

Color the edges red or blue according to their destination. Imagine that the ends at the common circle alternate red, blue, red, blue, and all four edges have weight one. Either color on its own can be drawn without a crossing. Together they force a red edge to cross a blue one, and one crossing suffices.

The theorem gives the exact cost of that interaction. For distinct endpoints, first compute the two one-color optima using the annulus theorem. Read the common circle in order and mark each blue end by the cumulative red weight passed. These marks lie on a circle whose circumference is the total red weight. Choose a point minimizing the sum of the shorter-arc distances to the blue marks, weighted by their blue edge weights. **Adding this minimum to the two annulus optima gives the optimum for the whole drawing.** A parity argument forces at least that much mixed cost, and the proof constructs a drawing that attains all three terms at once.

For shared vertices, split each vertex into a consecutive block of edge ends. Minimize the entire formula over compatible orders inside those blocks. For a fixed splitting the median takes a quadratic scan after the annulus computations. For unrestricted shared vertices the polynomial-time conclusion follows from the equality and the source paper's Theorem 4.

The source establishes the annulus equality and gives a three-hole untangling theorem for unweighted matchings under a bound on crossings per pair. Earlier work of Camacho and coauthors bounds crossing points for complete tripartite graphs. A literature check on 4 December 2026 found neither the two-color formula nor an earlier equality theorem for this weighted family with prescribed orders. [Annulus equality](https://arxiv.org/html/2612.05732v1#Thmtheorem2) · [Three-hole untangling theorem](https://arxiv.org/html/2612.05732v1#Thmtheorem17) · [Camacho et al.](https://arxiv.org/abs/1910.06963)

## Verification

The proof in the PDF covers the full stated family. Lean verifies the simultaneous parity bound for the mixed term, including arbitrary integer weights represented by repeated units. The reduction from drawings to shifts, the construction attaining the bound, and the merging of split vertices are written arguments. With `elan` installed, run the following in the result directory. The pinned Lean toolchain uses only its standard library. [Lean theorem](lean/CircularParity.lean)

```sh
(cd lean && lean CircularParity.lean)
python3 checks/check_two_tubes.py
```

The Python program compares the formula with exact optimizations of both crossing objectives on 47 small matching instances. These computations also exercise instances with a single occupied edge class. This note was developed in an AI-assisted research session. [Integer checker](checks/check_two_tubes.py) · [Theorems and Proofs](../../README.md)
