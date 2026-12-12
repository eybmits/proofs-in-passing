# Lean proofs for the five-loss photon bound

A two-dimensional, two-mode code at fixed total photon number can correct up to five photon losses at 28 photons. These three projects verify complementary parts of the proof.

| Project | Verified result |
| --- | --- |
| [Upper bound](upper/README.md) | The explicit 28-photon encoder has rank two and satisfies Knill–Laflamme for every pair of ordered loss words of length at most five. |
| [Lower bound](lower/README.md) | The scalar constraints exclude 0 through 25 photons. At 26 and 27, the kernel proves positive definiteness of all 98 certificate matrices. Exact Lean evaluation reconstructs all 80 seed sectors. The kernel also verifies the reconstruction of 54 sectors, including the largest at each endpoint. |
| [Matrix identities](bridges/README.md) | Swap positivity after partial transpose, lifted detection, symmetric seeds, and the trace-pairing contradiction hold for the stated complex matrices. |

The paper derives the finite spin-coordinate constraints from a physical code. The Lean projects verify the indicated statements along that derivation. They pin Lean 4.35.0 and the same mathlib revision. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.35.0) · [Pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)

## Quickstart

With Elan installed, run the following from the `lean` directory. Each project obtains its dependencies and builds locally.

```sh
(cd upper && lake exe cache get && lake build)
(cd bridges && lake exe cache get && lake build && lake env lean Audit.lean && lake env lean SeedAudit.lean)
(cd lower && lake exe cache get && lake build TwoCopyCertificates && python3 replay_endpoints.py ../../checks)
```

The endpoint replay takes Python 3.10 or later and uses the standard library. The default replay checks every matrix and runs 29 direct sector proofs. The lower-bound instructions give the commands for the additional recorded sectors and both largest-sector checkpoint proofs. The optional upper-bound amplitude generator uses SymPy. [Endpoint replay](lower/README.md) · [Amplitude generator](upper/amplitudes.py)
