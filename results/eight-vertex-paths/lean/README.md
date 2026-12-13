# Lean verification of the path bounds

These eight modules are independent. They verify specific parts of the [written proof](../proof.pdf). There is no single Lean theorem taking an arbitrary graph without a nine-vertex path through the entire argument.

## Replay

The [toolchain](lean-toolchain) pins Lean 4.35.0. The [Lake package](lakefile.toml) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. From this directory with Elan installed, run

```sh
set -e
lake update
lake exe cache get
for file in BlockRoutes Central FiveRoutes Models Obstructions Optimize Rim SixRoutes
do
  lake env lean -DwarningAsError=true "$file.lean"
done
```

Only `Central.lean` and `Optimize.lean` import Mathlib. The other six can also be checked individually with `lean -DwarningAsError=true FILE.lean` on the pinned toolchain. The finite reductions can take a few minutes. The dependency reports use only standard Lean axioms, drawn from `propext`, `Classical.choice` and `Quot.sound`. The certificates are checked by kernel reduction without `native_decide`.

## What is proved

| File | Statement and interface to the paper |
| --- | --- |
| [Models](Models.lean) | `PathModels.mem_paths` and `distinct_paths` relate enumeration to distinct simple vertex lists. `construction_counts` proves the ordered path counts for the two large families for arbitrary permitted anchor edges, and rules out nine vertices. `mandatory` forces the required adjacencies at equality. `examples` constructs explicit examples. Divide the ordered counts by two for the paper's convention. |
| [Central](Central.lean) | `Central.middle_height` bounds exterior arms when each half of a fixed path meets the connected block. `central_block` bounds the actual path count by $m^4/6$ given an attachment partition, attained lengths, the local height and route bounds, absence of a six-cycle in the block and the global length constraint. `central_small_block` derives the route and cycle estimates for block orders two through five. |
| [BlockRoutes](BlockRoutes.lean) | `BlockRoutes.estimate` bounds internal order counts in the two large-block completions by enumerating the possible internal labels. Each independent class can occur at most once internally since it would need the same two neighbors each time. The variables count available class members after fixing the endpoints. |
| [FiveRoutes](FiveRoutes.lean) | `FiveRoutes.limits` checks all 1,024 graphs on the five remaining rim vertices. The required rim edges and absence of an allowed spanning order give at most 24 oriented four-vertex paths and 56 ordered splits. |
| [SixRoutes](SixRoutes.lean) | `rooted_counts` proves the five-position extension table. The other lemmas check orders for one marked pair, two disjoint pairs, three pairs sharing a vertex and the case with a single exceptional neighbor. Exterior vertices are specified in order by their neighborhood masks. |
| [Obstructions](Obstructions.lean) | `excluded` turns any of the checked local witnesses into a contradiction in an undirected relation on labels. The witnesses include two-edge arms, opposite contacts and all five extra chords for three contacts on a seven-cycle. |
| [Rim](Rim.lean) | `RimCheck.six_layout` and `seven_layout` certify a second finite reduction for independent exteriors. The representation and its limits are described below. |
| [Optimize](Optimize.lean) | `PathEight.numerical_maximum` proves the bound, numerical attainment and equality criteria over lists of components satisfying the case estimates. Further results include `score_eq_F_iff`, `sharp_switch`, `one_anchor_strict` and `envelope_cubic_error`. |

## Reading the rim certificates

A mask describes extra chords on the labelled rim, the presence of exterior neighborhood types, and a few flags for the presence of a second distinct representative. A repeat flag enables both representatives. The exterior is independent. A forbidden path or cycle witnessed on the selected representatives is also present in the full graph.

- On a six-cycle the 29 bits encode nine chords, 17 nonempty sets of pairwise nonconsecutive positions, and repeat flags for 03, 14 and 25.
- On a seven-cycle the contact positions can be placed inside 024 by a rotation or reflection. The 22 bits encode 14 chords, the seven nonempty subsets of 024, and a repeat flag for 04.

Chords are ordered lexicographically. Neighborhoods are ordered first by size, then lexicographically. The explicit boards list every bit. The verified trees cover each mask by a profile or exhibit a forbidden simple order. Each of the 58 six-cycle and 17 seven-cycle profiles is then checked against an explicit layout. A layout restricts the allowed neighborhoods irrespective of how many times a type occurs. No limit on the graph order is imposed by the bit width.

The remaining paper arguments include passing from arbitrary graphs to the labelled cases, obtaining the block partition and its large-block structure, mapping real paths to the counted order patterns, and identifying the extremal graphs from the numerical equality conditions. A successful replay certifies the individual interfaces above.
