# Formal arithmetic for the five-loss lower bound

`TwoCopyCertificates.lean` proves that no real vector satisfies the depth-five two-copy scalar constraints for any photon number from 0 through 25. `TwoCopy.lean` defines normalization, the detection equalities up through rank five, all higher-rank difference inequalities, coordinate nonnegativity, the shadow inequalities, and the factorial Racah sum. The proof multiplies the equalities by unrestricted rationals and the inequalities by signed rationals, checks every coefficient of the resulting linear form is zero, and derives a negative upper bound for zero. Lean verifies the numerical statements by kernel reduction.

With the pinned Lean and mathlib installation, run `lake exe cache get` followed by `lake build TwoCopyCertificates`. To check the translation of the original sparse duals, regenerate with `python3 generate_two_copy.py ../../checks/small-n-scalar.json ../../checks/two-copy-lower-d6.json /tmp/TwoCopyCertificates.lean` and compare the result with the checked-in source. The translation emits only the multipliers and proof invocations. Lean computes the matrix entries from integer factorials.

The theorem takes the real scalar constraints as its starting point. The implication from a permutation-invariant quantum code to these constraints uses the representation-theoretic argument in the accompanying paper.

## Endpoint blocks at 26 and 27 photons

`python3 replay_endpoints.py ../../checks` regenerates the exact Gram witnesses and checks them in a temporary directory. It requires the same Lean/mathlib installation and Python 3.10 or later. Generation uses only the Python standard library. The source directory must contain `verify_small.py`, `small-26.json.gz` and `small-27.json.gz`. The runner compares every generated source file with `endpoint-sha256.txt` before compiling. Run it from this directory after fetching the pinned mathlib cache.

For each emitted rational block `A / den`, `EndpointGram.lean` checks a strictly positive integer `scale`, nonnegative integer weights `w`, and every entry of the identity `scale * (A − I) = L diag(w) Lᵀ`. It proves strict positive definiteness over the complex numbers. It also checks the equality between the emitted Gram numerators and the original JSON Gram numerators after clearing denominators. The resulting endpoint theorems check the `−1/2` trace right side and the range and triangle conditions on all 313 and 328 detection multipliers. The theorems `noGramBalance26` and `noGramBalance27` exclude a sum of the checked block pairings with independently chosen primal Gram factors equal to `−1/2`.

| Photons | Supplied swap Gram blocks | Reconstructed nonempty seed blocks | Total block dimensions |
| --- | ---: | ---: | ---: |
| 26 | 4 | 39 | 98 + 280 |
| 27 | 14 | 41 | 210 + 301 |

`EndpointSector.lean` implements an independent rational reconstruction from the compact input, including factorial six-j sums, dyadic basis changes, all lifted detection terms, the swap adjoint and the seed averages. The executable replay compares all entries and dimensions of all 80 nonempty seed sectors against the matrices in the Gram proofs. The default replay additionally proves exact reconstruction and strict positive definiteness by Lean kernel reduction for the 29 sectors whose full intermediate-spin space has dimension at most ten. The executable evaluator covers every sector. Additional kernel reconstructions are recorded below. The `--kernel-all` option requests direct kernel reduction on those sectors as well and can be resource intensive.

The coordinate derivation relating a physical code to these finite equations is supplied in the paper. These endpoint proofs certify arithmetic and matrix positivity. The derivation of the operator identities from the quantum-code hypotheses remains external to this Lean project. Running the arithmetic in Lean's executable evaluator does not add an axiom to any theorem. The runner checks each published theorem's dependency list against `propext`, `Classical.choice` and `Quot.sound`.

Larger direct reconstructions can be distributed across separate jobs. For example, `python3 replay_endpoints.py ../../checks --sector 27 27` checks the single doubled-spin-27 sector at 27 photons. `--dimension-range 11 14` checks every sector with intermediate-spin dimension between 11 and 14. These shard runs generate and authenticate the same source manifest, compile the requested block proofs, and then prove equality of the independently reconstructed slacks in the kernel. `python3 generate_endpoint.py ../../checks /tmp/five-loss-generated` materializes the full human-readable Lean source and exact integer witnesses for inspection.

`verified-sectors.json` records the doubled spin of every direct endpoint reconstruction completed for this release. `--recorded` replays the list. For a large block, use `--sector 26 26 --checkpoints` to divide the proof into geometry, recoupling, detection, transfer-adjoint, symmetrization and seed averaging. `StageValues.lean` computes proposed intermediate rational arrays. Lean checks every proposed array against its defining expression. `EndpointStages.lean` proves that composing the six stages gives the same `Sector.slack` function used by the direct proof.

Both largest intermediate-spin spaces have a completed checkpoint proof. At doubled spin 26 for 26 photons, the recoupling matrices are 27 by 27. At doubled spin 27 for 27 photons, they are 28 by 28. `checkpoint-sha256.txt` pins the generated source of those two proofs. `--recorded --checkpoints` replays them. The same representation-theoretic derivation relates these coordinates to a physical code.

## Recorded reconstruction coverage

| Photons | Seed sectors reconstructed in the kernel | Upper-triangular entries in those sectors |
| --- | ---: | ---: |
| 26 | 27 of 39 | 575 of 1421 |
| 27 | 27 of 41 | 555 of 1575 |
