# What every 14 × 4 base can attain

Every maximum starting board in Chen and Chen’s four-column problem can be extended to **37 edges**. Two starting patterns provably stop there. A construction reaching 38 would have to use one of the other thirteen patterns and break every nonidentity row-and-column symmetry. [Two-page proof](proof.pdf) · [Original open problem](https://arxiv.org/html/2609.11093v2#S5.SS1)

## Why fixing the starting board matters

Start with 20 marked cells in a 14 × 4 grid, chosen so that no rectangle has all four corners marked. This is the maximum possible starting set. Add disjoint pairs of unmarked cells. A pair counts as one edge. The *recursive-line* rules certify that the squares represented by the singletons and pairs form an irreducible sum of squares. Eighteen pairs would fill all 36 remaining cells and bring the total to 38. [Definitions and irreducibility theorem](https://arxiv.org/html/2609.11093v2#S2)

Previous work exhibited a starting board that reaches 37. Here, even if someone else chooses the starting board, 37 edges are always attainable. Six rows of a maximum base contain two marks, one row for each pair of columns. The eight other rows each contain one mark. Counting where those eight marks lie gives 15 possible base types up to permutations. We supply a checked construction with 17 added pairs for every type. In Lebedev’s notation, the exact worst-base optimum is $\min_F R(F)=17$ added pairs. [All 15 constructions](lean/all-bases-37.json) · [Fixed-base notation](https://arxiv.org/html/2610.05442v1#S1)

## Where a 38-edge example could still lie

Chen and Chen excluded 38 when all eight singleton rows are based in one column. We also exclude it when seven are based in one column and one in another. Every candidate for 38 must therefore have **at most six singleton rows based in any one column**. A separate computation rules out 38 for every symmetric display, and an explicit symmetric 37-edge display makes this bound sharp. Symmetry here means a row and column relabeling preserves both the singleton cells and the set of unordered pairs. [Exclusion of the seven-plus-one case](exclusion/) · [Symmetry proof and checks](symmetry/)

The unrestricted maximum remains **37 or 38**. Determining it would decide whether the four-column formula holds for all row counts starting at 13 or only starting at 15. [Chen and Chen, §5.1](https://arxiv.org/html/2609.11093v2#S5.SS1)

## Verification

- **Positive constructions.** Lean 4.35.0 checks the exact base, label counts and all cell-pair derivations for each of the 15 boards. With Lean on the path, run `python3 lean/verify.py` from this directory. The deposited representative is the seven-plus-one case. Each board also passed the authors’ literal reference checker, including all 666 required orthogonality relations among the 37 labels. [Representative Lean source](lean/Base0017.lean) · [Upstream verifier](https://github.com/johanlofberg/biquadratics/tree/d194651d7cec36aff84ac7dbbbe6e01431071256/second_order_zarankiewicz_numbers)
- **Upper bounds.** The seven-plus-one and symmetry exclusions use mathematical reductions and exhaustive native C++ searches. The archive includes the sources, branch coverage, verification commands and exact scope. A second traversal using a different closure implementation independently exhausted one complete seven-plus-one profile. The native upper bounds are separate from the Lean proofs of the lower witnesses. [Seven-plus-one audit](exclusion/README.md) · [Symmetry archive](symmetry/)

[Typeset proof](proof.pdf) · [LaTeX source](proof.tex)
