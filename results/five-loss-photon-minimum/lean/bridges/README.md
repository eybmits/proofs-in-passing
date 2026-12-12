# Three-copy matrix identities

`Choi.lean` works with finite-dimensional complex matrices. The three physical indices appear in the order `(first, middle, third)`. The middle space can have a different dimension. The matrix `swap13` acts by the basis permutation exchanging the first and third indices. The operation `pt3` exchanges the third row and column indices.

## Checked statements

* `PILoss.pt3_swap_tensor3` factors the partial transpose of the swap times `Aᴴ ⊗ B ⊗ A` as `insertVec A * B * (insertVec A)ᴴ`. The columns of `insertVec A` insert the vectorized matrix `A` in physical slots one and three. The identity holds for every complex `A` and `B`.
* `PILoss.projector_choi` specializes the positivity to any Hermitian idempotent `P` and permits a final congruence by any matrix `U`. Choosing `U` to apply the unitary part of spin time reversal on the third factor gives the physical time-reversed cone.
* `PILoss.averaged_projector_choi` proves the same positivity for the entrywise integral of the three-copy moment of a family of Hermitian idempotents. The assumptions allow any measure for which the displayed matrix entries are integrable. This covers the Haar probability average of the continuous orbit of a projector under collective rotations.
* `PILoss.complement_factorization` and `PILoss.complement_pos` prove positivity of twice the ordinary partially transposed product minus the swap term for `P = uuᴴ + vvᴴ`. The proof exhibits five Gram terms and works for arbitrary complex columns `u` and `v`.
* `PILoss.complement_kl_row` derives the zero row obtained by contracting the first and third factors with a detected operator `T`. Its hypothesis is the ordinary scalar compression `Vᴴ T V = c I` for a two-column complex encoding matrix. It imposes no restriction on `c`.

`LiftedDetection.lean` defines `contract3 E M` by first multiplying `M` by `I⊗I⊗E` and then tracing the third factor in the physical basis.

* `PILoss.contract3_swap_tensor3` gives `(CEA)⊗B` for the contraction of the swap times `A⊗B⊗C`. `PILoss.contract3_tensor3` gives `Tr(EC) (A⊗B)` for the unpermuted input.
* `PILoss.lifted_detection_of_scalar` proves the difference of the swapped and half the unswapped moment vanishes under `P²=P`, `Tr P=2`, and `PEP=cP`. It derives the normalization `c=Tr(PE)/2`.
* `PILoss.averaged_rotated_lifted_detection` proves the integrated lifted equation for `P(a)=U(a)P U(a)ᴴ` whenever `U(a)ᴴU(a)=I`, the reference code scalar-compresses each pulled-back `U(a)ᴴ E U(a)`, and the third-moment entries are integrable. The scalar can depend on the rotation.

`Seed.lean` constructs a positive seed from the two columns of a complex encoder. `PILoss.exists_binary_seed` verifies that the first two factors are symmetric on both sides and that the average of the three cyclic placements equals the three-copy projector moment. [Seed construction](Seed.lean)

`Soundness.lean` proves that taking entrywise real parts preserves positivity and that two positive semidefinite complex matrices have nonnegative real trace pairing. `PILoss.endpoint_dual_contradiction` uses this fact to exclude a family of positive semidefinite blocks whose summed trace pairing equals −1/2. [Trace duality](Soundness.lean)

The paper supplies the representation-theoretic derivation connecting these identities with the finite spin-coordinate constraints. The endpoint arithmetic and the 28-photon encoder have their own replay instructions. [Lower bound](../lower/README.md) · [Upper bound](../upper/README.md)

## Replay

The project pins Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. With Elan and Git installed, run the following from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean SeedAudit.lean
lake env leanchecker -v Choi LiftedDetection Seed Soundness
```

`Audit.lean` uses `#guard_msgs` to reject any change to the reported axiom dependencies of the fourteen principal theorems. `SeedAudit.lean` checks `exists_binary_seed`, `realification_pos`, `trace_pair_nonneg` and `endpoint_dual_contradiction`. All eighteen declarations report `propext`, `Classical.choice` and `Quot.sound`.

The following optional command also replays the imported declarations in a fresh kernel environment and can take considerably longer.

```sh
lake env leanchecker --fresh -v LiftedDetection
```
