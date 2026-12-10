# Necessary conditions for a hole-free 14 × 4 display

All program indices start at zero. The six pair-rows are indexed by their two one-edge columns in lexicographic order. The remaining eight rows each have one one-edge, with column multiplicities $a_0,\ldots,a_3$. A hole-free candidate pairs all 36 other cells.

**Computer-assisted exclusion.** There is no hole-free admissible display with singleton multiplicities $(0,0,1,7)$ up to permutation of the columns. The exhaustive receipts below cover all seven labeled column-multiplicity profiles. The source paper already excluded $(0,0,0,8)$. Consequently a 38-label witness to Problem 5.1 would have at most six singleton rows based in any column. Thirteen one-edge skeletons remain after these two exclusions. [Chen and Chen, §5.1](https://arxiv.org/html/2609.11093v2#S5.SS1)

## Binary restrictions and the column census

An admissible display remains admissible after removing complete selected edges. Its displayed number of squares equals its SOS rank. These facts are Proposition 2.3 and Lemma 2.4 of [Chen and Chen](https://arxiv.org/html/2609.11093v2#S2). In particular, any subfamily supported on $r$ rows and two columns contains at most $r+1$ edges. One proof uses the Segre embedding of $\mathbb P^{r-1}\times\mathbb P^1$. Its dimension is $r$, degree $r$ and codimension $r-1$. The low-rank theorem for real varieties of minimal degree gives at most $r+1$ squares of linear forms on the embedded variety. Pullback makes these bilinear forms in the original coordinates. The one-row case follows directly from binary quadratic forms. [Blekherman, Plaumann, Sinn and Vinzant](https://doi.org/10.1093/imrn/rnx113)

For completeness, this uniform binary bound is sharp. The vector space of bidegree $(2,2)$ forms in $r$ row variables and two column variables has dimension $3r(r+1)/2$. The Gram map is surjective because every monomial is a product of two bilinear monomials, hence the image of the positive definite matrices contains an open set. The positive semidefinite $2r$-by-$2r$ matrices of rank at most $r$ have dimension $r(3r+1)/2$, by choosing an $r$-plane and a positive definite form on it, with lower-rank strata of smaller dimensions. Their linear image cannot cover that open set. Consequently some SOS has length at least $r+1$, proving $\mathrm{BSR}(r,2)=r+1$.

Fix a column pair $S=\{c,d\}$. A row is eligible if both cells in $S$ lie outside the one-edge skeleton. Let $\mathcal E_S$ be the set of selected two-edges lying in $S$. Each edge in $\mathcal E_S$ must be assignable a different eligible row containing one of its endpoints. To prove this, take any subfamily $I$ and retain only the rows containing its endpoints and the pair-row $R_{cd}$. Include the one-edges in $S$ in all retained rows. If $r$ rows were retained and $b$ are eligible, there are $r-b+1$ one-edges. The binary restriction bound implies $|I|+r-b+1\le r+1$, or $|I|\le b$. Hall's theorem supplies the assignment. The entire skeleton contains $9-a_c-a_d$ eligible rows.

Write $h_c$ for the number of two-edges entirely in column $c$ and $p_{cd}$ for the number crossing between columns $c,d$. It follows that

$$
h_c+h_d+p_{cd}\le 9-a_c-a_d,\qquad
2h_c+\sum_{d\ne c}p_{cd}=11-a_c.
$$

For a bipartition $S,S^c$ into column pairs, the number of pairs crossing the bipartition is at least $8+|\sum_{c\in S}a_c-4|$. Summing over the three bipartitions counts every cross-column edge twice. In particular $\sum_c h_c\le6$, and the bound improves on imbalanced skeletons.

[The census](column_profiles.json) enumerates all nonnegative integer column-multiplicity profiles satisfying these necessary conditions. It allows labeled columns even when two singleton counts agree. For $(0,0,1,7)$ only seven profiles survive and at most one edge can lie entirely within one column. For $(0,0,0,8)$ the unique profile has no same-column pair. Each light column sends one edge to the heavy column and each pair of light columns supports five edges. A profile passing the inequalities can still fail the full recursion.

## Ternary restrictions and row cuts

For a three-column set $S$, discard all rows with no one-edge in $S$. The three pair-rows $D$ with both one-edges in $S$ remain. Every other retained row has exactly one one-edge in $S$. For any subfamily $I$ of two-edges on the retained rows and columns, retain just $D$ and the rows meeting $I$. The one-edge skeleton on these $r$ rows has $r+3$ one-edges and is extremal. The exact three-column upper bound $z_{\rm RL}(r,3)\le2r$ implies $|I|\le r-3$. Hall's theorem now assigns distinct incident rows with precisely one one-edge in $S$ to the members of $I$. [Löfberg and Qi, Theorem 3.5](https://arxiv.org/html/2608.30555v3#S3.SS2)

If $t$ of the eight singleton rows are deleted, the number of two-edges joining a deleted row to a retained row is the number of holes left after erasing all complete edges meeting those rows. The remaining one-edge set is extremal on $14-t$ rows. For $t=1,\ldots,8$, the published finite values therefore require at least $1,2,3,2,3,4,3,4$ crossing edges, respectively. [Chen and Chen, Table 1](https://arxiv.org/html/2609.11093v2#S3)

## Reproduction

Run **python3 structural_bounds.py** for the whole column census. The optional **--pairs** argument accepts a JSON array of 18 disjoint pairs, with zero-based row-major cell indices, and returns all failed rank-two product tests.

The complete-tree program **type_search.cpp** uses partial admissibility under complete-edge deletion, binary Hall cuts, two-edge compatibility tables, column-multiplicity quotas and interchangeability of untouched rows. The **extra** switch adds the ternary Hall cuts. The optional **tips** switch follows paths from two immutable singleton labels through rectangle transfers and the already fixed mates of their companions. A path with singleton leaves at both ends has no incident line or branch, so it remains ungrounded even if all chosen mates have already been identified. Two unassigned endpoints opposite the same singleton in such paths must not be matched to each other. Every reported excluded branch is conditional on the specified first pair, with untouched identical rows identified by symmetry.

## Exhausted profiles for the (0,0,1,7) skeleton

The ten multiplicities are ordered lexicographically by the unordered column pair, including equal columns, as $00,01,02,03,11,12,13,22,23,33$.

* Profile 5 is $(0,5,5,1,0,5,1,0,0,1)$. This is the unique column profile with any same-column pair in heavy column 3. It has no admissible completion. The complete search visited 35,524,642 canonical prefixes and made 113,789,630 closure evaluations. See **type_0017_profile5.out** and **type_0017_profile5.log**.
* Profile 2 is $(0,5,4,2,0,4,2,1,0,0)$. This is the unique column profile with any same-column pair in column 2, the base column of the exceptional singleton row. It has no admissible completion. The search visited 5,674,943 canonical prefixes and made 17,481,964 closure evaluations. See **type_0017_profile2.out** and **type_0017_profile2.log**.
* Profile 0 is $(0,4,5,2,0,5,2,0,0,0)$. This is the unique profile with no same-column edge that sends two edges from column 3 into each of columns 0 and 1. It has no admissible completion. The search visited 10,724,046 canonical prefixes and made 36,617,038 closure evaluations. See **type_0017_profile0.out** and **type_0017_profile0.log**.

To reproduce these results with a two-hour ceiling per job, compile **type_search.cpp** with a C++17 compiler and optimization level O3. Run the resulting executable with arguments **0017 7200 tips extra residual profile=5**, **0017 7200 tips extra residual swap profile=2** and **0017 7200 tips extra residual swap profile=0**. A completed exclusion ends with **status=excluded**. A time-limited run reports **status=incomplete**.

The swap option uses the transposition of columns 0 and 1, which stabilizes profiles 0 and 2 and their specified one-edge counts. Once all four matches involving column 3 are assigned, record their partners in order of the four free column-3 cells. Relabel touched heavy singleton rows in their order of first occurrence. Compare this word to its similarly normalized reflection, and retain the lexicographically smaller word, including ties. Any full candidate has a representative in the retained set. The classifier checks the two-column, three-column, and exact strengthened closure tests also on every retained search branch.

Profile 1 is $(0,4,5,2,1,4,1,0,1,0)$. Its unique same-column edge lies in column 1. Its endpoint rows must have disjoint sets of one-edge columns. Indeed, if they both contain a one-edge in some column $d$, neither endpoint is eligible for the coordinate Hall test on columns 1 and $d$. Among rows with a free cell in column 1, the possible base sets are $02,03,23,2,3$, where the first three denote pair-rows and the last two denote singleton rows. Each pair-row type occurs once. The exceptional singleton type $2$ occurs once and the singleton type $3$ occurs seven times. The disjoint pairs of these sets are exactly $(03,2),(02,3),(2,3)$. Therefore, up to permuting heavy singleton rows, all possible choices for the vertical edge in zero-based row-major cell indices are $(9,25),(5,29),(25,29)$. The column interchange $0\leftrightarrow1$ takes profile 1 to profile 6.

The profile-1 search commands have arguments **0017 7200 tips extra residual profile=1** followed by **force=9,25**, **force=5,29** or **force=25,29**. The three orbits all ended in exclusion. Their respective canonical node counts are 9,280,542, 17,733,443 and 40,294,904, and their closure evaluation counts are 34,071,078, 57,181,251 and 138,838,069. See the **type_0017_profile1_vertical0**, **type_0017_profile1_vertical1** and **type_0017_profile1_root25-29** output and log pairs.

Profile 3 is $(0,5,4,2,0,5,1,0,1,0)$. Its reflection under interchange of columns 0 and 1 is profile 4. In the exact search with **tips extra residual profile=3**, the first edge starts at cell 3, with eight root representatives ending at cells $2,5,10,12,18,24,25,30$ in that order. The **start=** and **stop=** options select inclusive zero-based intervals of these eight choices. A job that enters its next root has exhausted all earlier roots it entered.

The final root has 30 three-edge prefixes after all pruning at smaller depths. The first two roots in the job with **start=5 stop=7** contain six such prefixes in total. When that job has reported its 23rd entry at depth three, its last root's prefixes numbered 0 through 15 have all returned. An additional job restricted by **start=7 stop=7 split=3,16,22** searches just prefixes numbered 16 through 22. Replace the final option with **split=3,23,29** for the last seven. These interval options retain identical prefix order, as verified by replaying the complete shallow tree. Run **python3 audit_0017.py ./replay-plan/type_search** to reproduce the three-edge partitions and reconcile the log evidence. It counts only completed subtrees.

The [completed coverage audit](type_0017_audit.json) records all eight roots of profile 3. Within its last root the baseline search completed three-edge prefixes 0 through 23. The split covering 23 through 29 entered prefix 29, certifying 23 through 28. The separate 27–28 and 29–29 jobs finished and certified the final two prefixes independently of the overlapping workers. The last job visited 14,656,860 canonical prefixes and made 56,336,349 closure calls. Profiles 0, 1, 2, 3 and 5 were thus exhausted, and the column interchange supplies profiles 4 and 6.

### Historical attribution and clean reproduction

[The source provenance manifest](history/source_provenance.json) associates the historical builds with their source and executable hashes, compiler arguments and original job arguments. Full source snapshots are retained for the historical reader5 and reader9 builds. The only change from reader9 to the current source, reader10, adds the optional depth-prefix interval. Rebuilding each historical version on the host produced an executable byte-for-byte identical to the one used. The controller set the time limits for the first two profile-1 jobs by the remaining wall budget. The manifest distinguishes the directly observed first limit from the second limit reconstructed from recorded wall times.

For an independent clean run, use the following command from this directory. The output directory must be new. It rebuilds from the current source, writes its own compiler, hashes and argument vectors to a manifest, and searches the entire third profile as a single tree. The seven jobs cover the five inequivalent profiles, using three jobs for the vertical-edge partition in profile 1. A timeout, witness, missing status or failed process stops the run before the manifest can record exclusion.

~~~sh
python3 reproduce_0017.py --out replay
~~~

The runner's build and planned argument vectors have been tested. The archived receipts come from the historical runs above.
