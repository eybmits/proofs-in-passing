# Eight-vertex paths in graphs without a nine-vertex path

**The conjectured construction first wins at 40 vertices.** At 39 vertices a different graph wins by 19,296 paths. The proof determines the maximum at every order and describes every graph attaining it.

[Read the proof (PDF)](proof.pdf) · [Lean proofs and scope](lean/) · [Executable checks](checks/verify.py)

## What changes at 40?

Choose three vertices as anchors. In the first construction, join every remaining vertex to all three anchors and add a single edge among those remaining vertices. In the second, give one vertex its own group of leaves. It and all the ordinary vertices see all three anchors. The leaves see only that one vertex. Either construction allows any edges among the anchors.

| Vertices | One extra edge | Private leaves, best split |
| ---: | ---: | ---: |
| 39 | **861,696** | 842,400 |
| 40 | 942,480 | **947,700** |

The first graph gives three freely chosen ordinary vertices on a longest path. The second gains a fourth choice, the starting leaf. On 40 vertices the best split has 27 ordinary vertices and nine leaves. Starting at a leaf fixes the next vertex. Then choose an order of the three anchors and interleave three distinct ordinary vertices. This gives $9\cdot 6\cdot 27\cdot 26\cdot 25=947{,}700$ paths.

## The exact answer

Here $P_j$ has $j$ vertices. Paths are simple, need not be induced and are identified with their reversals. Write $(x)_3=x(x-1)(x-2)$. The table gives $\mathrm{ex}(n,P_8,P_9)$ for finite simple undirected graphs.

| Order | Maximum | All extremizers |
| --- | ---: | --- |
| $0\le n\le7$ | 0 | Every graph |
| $8\le n\le15$ | 20,160 | One eight-clique and any graph on the remaining vertices |
| $16\le n\le17$ | 40,320 | Two eight-cliques and at most one isolated vertex |
| $18\le n\le39$ | $24(n-5)_3$ | The one-extra-edge construction |
| $n\ge40$ | $6b(a)_3$ | The private-leaf construction with any optimal split |

The small-order unions have no edges between their parts. In the last row put $M=n-4$, with $a$ ordinary vertices and $b=M-a$ leaves. An optimal choice is $a=\lceil 3M/4\rceil$. All optimal choices satisfy $3M-1\le 4a\le 3M+3$, and every integer in that interval for $a$ works. There are two choices exactly when $n\equiv3\pmod4$.

## Which conjecture does this resolve?

Győri, Salia, Tompkins and Zamora proposed the private-leaf graph and computed its path count. They also observed that edges inside the anchor triple are optional. Their paper counts **edges** in a path, so this is their $k=8$ case. [Conjecture 1, Remarks 4–5 and Theorem 20](https://arxiv.org/pdf/1803.03240v5#page=18)

The published survey by Gerbner and Palmer uses **vertices** and starts the remaining conjecture at $k=9$. This proves that first parameter for sufficiently large orders, gives the sharp cutoff and explains why an unrestricted claim in $n$ fails. The higher odd parameters remain open. [Survey, Conjecture 6.6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds27/pdf#page=48)

The advance is the matching upper bound, including the leading constant $81/128$, and the equality classification. The construction alone supplies only a lower bound. Even two disjoint pairs of anchors can produce quartically many paths. The [six-cycle analysis](proof.pdf#page=6) shows why those competing paths cannot win. Adding one universal vertex would turn this into a question about nine-cycles, but the [Zhao–Wang theorem](https://arxiv.org/pdf/2607.10779v2#page=2) leaves out the required odd boundary case.

## Verification

The [written proof](proof.pdf) gives the structural argument. The [eight Lean files](lean/) check the constructions, route estimates, local obstructions and numerical optimization under stated assumptions. They cover parts of the proof. The result was developed and independently checked by AI agents. It has not undergone human peer review.

Run the following from this directory with Python 3.9 or later. The checks use the standard library and take no inputs.

```sh
python3 checks/verify.py
```

The script counts paths directly in the constructions, reproduces the tables on pages 5 and 9, checks three polynomial identities by exact interpolation, and optimizes over component sizes through order 200. The proof for unbounded order is in the PDF.

To rebuild the PDF, run `python3 orders.py` with ReportLab installed, then run `pdflatex proof.tex` twice with a full TeX Live installation. [LaTeX source](proof.tex) · [Vector diagrams](orders.py)
