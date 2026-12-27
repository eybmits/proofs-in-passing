# Strict temporal cycles and exploration in connected snapshots

Can a walk from a specified start visit every vertex by a given deadline? The walker may wait or traverse one edge of the current snapshot per round and may finish anywhere. For connected simple undirected snapshots without a strict temporal cycle, this decision takes **linear time in the explicit input size**. This answers the question in [Section 6 of Komusiewicz, Majumdar, Morawietz and Sommer](https://arxiv.org/pdf/2612.39701v1#page=36).

[Read the proof](proof.pdf) · [LaTeX source](proof.tex) · [Lean proof](lean/Attempt.lean) · [Executable checks](checks/)

## Why the deadline matters

A strict temporal cycle traverses a simple cycle of length at least three at strictly increasing times. The footprint is the union of all snapshots.

* With more rounds than vertices, each footprint edge on a static cycle lies on some strict temporal cycle. This holds even when other strict cycles exist. A specified occurrence or a prescribed static cycle can still be unusable.
* Consequently, if strict cycles are forbidden, all snapshots in this range are the same tree. A breadth-first search gives the exact time needed to visit it from the chosen start.
* At equality the tree conclusion can fail for every vertex count of at least four. A successful walk padded to this deadline then visits exactly one vertex twice. Keeping three possible predecessors per state suffices to handle a wait or an immediate return. With one fewer round every position must be new.

The algorithm uses indexed adjacency lists on numbered vertices. It counts word operations and uses linear auxiliary space in the number of vertices. It assumes the stated promise. The time bound excludes testing the promise. An [earlier public report by AlyciaBHZ](https://github.com/the-omega-institute/trureturing-research/issues/313) covers the short deadlines even without connectivity and gives the four-vertex example. The paper includes a self-contained algorithm and the argument for arbitrary lifetimes.

## Verification

Run the following commands from this directory. The Lean file uses only the standard library with the [pinned Lean 4.35.0 toolchain](lean/lean-toolchain). The checks use Python 3.10 or later with assertions enabled and no external packages.

~~~sh
(cd lean && lean -DwarningAsError=true Attempt.lean)
python3 -B checks/verify.py
python3 -B checks/edge_check.py
~~~

In the Lean namespace `Temporal`, `edge_bridge`, `replace_one`, `common_bridge` and `edgewise` prove the individual-edge results using bridge cuts and cyclically ordered paths starting at the distinguished edge. The paper explains how rotation preserves the selected edges. For the global promise, `cycle_iff` equates this cycle convention with increasing chronological times. The theorems `chronological_rigidity`, `Sharp.sharp` and `chronological_decision` cover the constant snapshots, the general sharpness construction and the mathematical decision rule. The recurrence and distance test are specified relationally. Lean checks the three-entry compression using classical choices of representatives. The implementation and running time are outside the formalization.

The Python checks give finite comparisons. The function `explore` in [verify.py](checks/verify.py) is a reference implementation. The script compares it with a visited-set search for every start on all promised labelled inputs with one to four vertices and lifetimes from zero through one more than the vertex count. It also checks static trees, the sharpness examples and local choices of representatives. The [edge check](checks/edge_check.py) enumerates increasing slot choices for simple cycles through a fixed pair. It compares all 79,235,168 five-round schedules of connected graphs on four labelled vertices with their unions, checks the boundary at four rounds, and tests the one-slot replacement lemma.
