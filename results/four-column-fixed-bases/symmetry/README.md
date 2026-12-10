# The symmetric maximum on the 14 × 4 board

**Theorem.** Among unsigned recursive-line admissible configurations on maximum singleton bases of the 14 × 4 board, the largest size attained with a nonidentity row/column symmetry is 37. Consequently, any size-38 witness has trivial row/column automorphism group.

A configuration consists of singleton cells and unordered pairs of cells with disjoint supports. A symmetry is a pair of permutations of the rows and columns that preserves both collections. Either permutation may be the identity. Pair labels may be permuted. Admissibility below means the strengthened unsigned rule `RW3+`, including the complementary-pair rule. [Chen and Chen, §2](https://arxiv.org/html/2609.11093v2#S2)

## Proof of the upper bound

Every maximum singleton base has 20 cells. Six rows contain the six possible pairs of singleton columns, once each, and every other row contains a single singleton. A board of size 38 must pair all 36 remaining cells. [Chen and Chen, Lemma 4.1](https://arxiv.org/html/2609.11093v2#S4.SS1)

Suppose an automorphism fixes the columns. It fixes the six double-singleton rows. If it moves any rows, the number of fixed rows is some $k$ between 6 and 12. Each fixed cell with a mate has a fixed mate. Thus the fixed rows retain a hole-free configuration. Deleting the other complete edges and then the empty rows preserves admissibility. The retained singleton base has $k+6$ cells, which is maximum. For odd $k$ its $3k-6$ free cells cannot be perfectly matched. For $k=6,8,10,12$ the hole-free sizes would be 18, 23, 28, 33, respectively, whereas the known maxima are 16, 21, 27, 32. The column action is therefore faithful. [Chen and Chen, Lemma 2.4 and Table 1](https://arxiv.org/html/2609.11093v2#S3)

Every nontrivial subgroup of the column permutation group contains a transposition, a double transposition or a three-cycle. A four-cycle has a double transposition as its square. Faithfulness ensures that each column action lifts to an automorphism of the same order. For the following enumeration, columns and rows are numbered from zero. The six double-singleton rows are ordered by column pair. The other rows are grouped by their singleton column.

| Column action | Singleton-row multiplicities | Additional choices for the row action |
|---|---|---|
| $(01)$ | $(a,a,b,d)$, $b\le d$, $2a+b+d=8$ | Choose the number of row transpositions within each fixed column's group of singleton rows. |
| $(01)(23)$ | $(a,a,4-a,4-a)$, $0\le a\le 2$ | None. The two exchanged column pairs can be interchanged. |
| $(012)$ | $(a,a,a,8-3a)$, $0\le a\le 2$ | Choose $t$ three-cycles in the fixed column's group of singleton rows, with $3t\le 8-3a$. |

In each case the images of the six double-singleton rows are forced. Within groups of singleton rows over a moving orbit of columns, choose the row labels successively along the orbit. On returning to the first group the permutation is the identity because the lift has prime order. In a fixed group only the cycle type matters. The first line tests 62 parameter tuples. Five repeat a conjugate case when $b=d$. The second and third lines give three and six choices, respectively.

For a transposition, let $s$ be the number of fixed singleton rows. The pointwise fixed cells form an $(s+2)\times2$ board, with rows consisting of those $s$ rows and the two invariant double-singleton rows. This board contains $s+2$ singletons and is closed under the matching. For odd $s$ the fixed free cells have odd cardinality. For positive even $s$, complete-edge deletion would give an admissible display of length $3(s+2)/2$. Its SOS rank would equal that length, exceeding the binary bound $\mathrm{BSR}(s+2,2)=s+3$. Thus $s=0$. This removes 53 of the 62 tuples. The program also checks the fixed-block matching directly. [Chen and Chen, Proposition 2.3 and Lemma 2.4](https://arxiv.org/html/2609.11093v2#S2) · [Löfberg and Qi, proof of Theorem 3.5](https://arxiv.org/html/2608.30555v3#S3.SS2)

For either involution $g$, matching $p$ to $q$ also matches $g(p)$ to $g(q)$. The search lists all such orbits of unordered pairs that have disjoint endpoints, including orbits consisting of one pair. It branches on every compatible choice meeting an uncovered cell orbit. It can discard a partial matching that fails unsigned closure when all unassigned cells are treated as holes. Otherwise deletion of the future pairs from an admissible completion would contradict Lemma 2.4. The same argument applies when precomputing compatibility of two choices. The two implementations of unsigned closure gave the following exhaustive results. Roots count as search nodes. [Involution search](src/involutions.cpp) · [Transposition receipts](expected/single.txt) · [Double-transposition receipts](expected/double.txt)

| Action | Tuples past the fixed-block test | Search nodes | Accepted perfect matchings |
|---|---:|---:|---:|
| Transposition | 9 | 3,287,687 | 0 |
| Double transposition | 3 | 14,883,961 | 0 |

For a three-cycle, a fixed free cell would have to be in the fixed column and a fixed row. Every fixed row has its singleton in that column. The free cells therefore form twelve cycles of length three. A commuting perfect matching pairs these cycles in six pairs, with three possible phase shifts per pair. Its restriction to one three-cycle cannot be a fixed-point-free involution on that cycle. Each row action consequently has $11!!\,3^6=7{,}577{,}955$ equivariant matchings. All six searches returned zero accepted. One implementation generates unordered-pair orbits and the other pairs the cycles explicitly. [Orbit search](src/classify.cpp) · [Cycle search](src/replay3.cpp) · [Orbit receipts](expected/order-three-orbits.txt) · [Cycle receipts](expected/order-three-cycles.txt)

Both native closure algorithms represent certification of the two diagonals of a rectangle by one Boolean fact, since either diagonal transfers its prescribed value to the other. Lines, holes and complementary selected diagonals supply initial facts. Whenever the relation identifying two matched cells is known, their relations to a third cell can be transported between them. Iteration to closure certifies a board exactly when every selected pair is identified and all distinct labels have certified orthogonality. One implementation uses row bit masks. The other uses union-find on rectangle variables. The involution replays share the branching code. The order-three replays use distinct branching code and closure implementations. [Bit-mask closure](src/knowledge.hpp) · [Union-find closure](src/verifier.hpp)

## Attainment at 37

The displayed mate array uses row-major indices from 0 to 55. A singleton is encoded by −1 and a hole by −2. The board contains 20 singletons and 17 pairs. The column permutation $(01)(23)$ preserves it with row permutation $(1\;4)(2\;3)(6\;8)(7\;9)(10\;12)(11\;13)$. The independent Löfberg–Qi checker identified all 17 pairs and certified all 666 distinct-label orthogonality obligations in nine rounds. This yields the matching lower bound of 37. [Mate array](symmetric37.txt) · [Upstream literal checker](https://github.com/johanlofberg/biquadratics/blob/d194651d7cec36aff84ac7dbbbe6e01431071256/second_order_zarankiewicz_numbers/sodn/reference.py)

Lean checks a derivation of the prescribed value for every pair of cells on this explicit board, together with the label counts and concrete permutation. The replay compares the Lean labels and permutation with the mate array and row/column action above. The upper bound uses the native enumerations. [Lean certificate](Symmetric37.lean) · [Expected Lean output](expected/lean.txt)

## Reproduction

From this directory, run the following command using Python 3, a GCC- or Clang-compatible C++17 compiler and Lean 4.35.0 with its standard library.

```sh
python3 verify.py
```

The replay builds the three native executables in a temporary directory, runs both involution back ends and the two order-three enumerators, and compares the output with the deposited counts. For a slower machine, increase the involution time limit using `--seconds-per-case 7200`. An interrupted case fails the comparison. The two parts can also run independently.

```sh
python3 verify.py --part witness --lean lean
python3 verify.py --part upper --cxx c++
```

[Replay script](verify.py)
