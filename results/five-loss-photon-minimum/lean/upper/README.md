# A kernel-checked 28-photon upper bound

`FiveLoss.Upper28.rankTwo_correctsFive` proves that an explicit complex linear encoder from two logical coordinates to the 29 coordinates of the fixed-28-photon sector has rank two. Its logical basis columns are orthonormal. Every pair of ordered products of at most five of the two mode-annihilation operators has scalar compression on those columns. This is the Knill–Laflamme condition for correcting up to five losses. [Lean statement](Encoding28.lean)

The code is the published construction of Argyris Giannisis Manes, Mahadevan Subramanian and Liang Jiang. The formalization independently translates their multiplicity coefficients into integer coordinates and verifies the loss operators directly. [Supplement VII.3](https://arxiv.org/html/2610.00561v1#A7.SS3), [authors’ coefficients](https://github.com/argy-gm-code/optimal-two-mode-bosonic-loss-codes/blob/20cfba3901ac37f898161c76152cb67ad92fb8ea/n28_symbolic_2O_code/n28_symbolic_2O_code.json)

## Model and proof

- A coefficient at index $j$ multiplies the creation-operator monomial $(a_x^\dagger)^{28-j}(a_y^\dagger)^j$ applied to the vacuum. At total degree $N$ its squared norm is $(N-j)!j!$. Distinct monomials are orthogonal. The two single-mode annihilators differentiate in $x$ and $y$. The definitions `lower`, `applyWord` and `wordGram` implement those operations, fixed-degree inner products and orthogonality of different photon-number sectors. The theorem covers all 63 ordered words, including the identity, and all their pairings. [Ordered operators](OrderedLoss.lean)
- The raw amplitudes are integer combinations of $1,s,t,st$, where $s=\sqrt{5217}$ and $t=i\sqrt{3976367230s-152035001902}$. `exact91` checks the two off-diagonals and the ratio of the two raw diagonal contractions for every pair of equal-length loss patterns, since $1^2+2^2+\cdots+6^2=91$. `exactNorm` verifies the first column's explicit nonzero normalization polynomial. The latter is positive at the stated complex embedding. The integer amplitude table and all exact contractions use kernel reduction. [Arithmetic](Quartic28.lean)
- `lossPatterns` proves the complex scalar-compression identities after normalization. The proof verifies that evaluation in the stated complex embedding respects the integer arithmetic and conjugation. `code_orthonormal` verifies unit norm and orthogonality at zero losses. [Complex verification](Upper28.lean)
- `encoder` takes values in `Fin 29 → ℂ`. `decoder_encoder` supplies a left inverse, and `encoder_rank` proves the code has complex dimension two. This linear left inverse identifies the rank of the encoder. The loss-correction conclusion uses the Knill–Laflamme criterion. [Encoder and final theorem](Encoding28.lean)

The optional `amplitudes.py` script regenerates the embedded integer table from the published coefficients as expressed in the [independent positive-control reconstruction](../primal/control28.py). The Lean proof reads its amplitudes directly from `Quartic28.lean` and has no Python dependency. The optional regeneration uses SymPy. Run `python3 amplitudes.py` from this directory to print the definitions `u` and `v` from `Quartic28.lean`.

## Replay

The package pins Lean 4.35.0 and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the pinned toolchain and dependencies installed, run the following in this directory.

```sh
lake build
lake env leanexport Encoding28 -- FiveLoss.Upper28.rankTwo_correctsFive > upper28.ndjson
lake env leanchecker --from-export upper28.ndjson
lake env lean4lean --import upper28.ndjson
```

The final declaration reports the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The arithmetic statements `exact91` and `exactNorm` report `[propext, Quot.sound]` and the empty list, respectively. All finite calculation proofs use `decide +kernel`.

A clean package build succeeded with Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Both `leanchecker` and the separate `lean4lean` kernel accepted the final theorem export, and `lean4lean` reported **18,992 declarations checked**. The audited version-3.1.0 export was 93,424,091 bytes with SHA-256 `caec4abd2ae76ba63ce31602ff54f85a75cd64a8dfd5ce12916a657e65daf8c9`. Its named final theorem is `FiveLoss.Upper28.rankTwo_correctsFive`, and its only axiom records are the three listed above.
