# Why five photon losses require 28 photons in two modes

**Protecting one qubit against up to five photon losses in two modes requires at least 28 photons when the total photon number is fixed.** The new lower bound rules out every encoding at 26 and 27 photons, the two cases left open by the original paper.

[Five-page proof](proof.pdf) · [LaTeX source](proof.tex) · [Exact certificates](checks/) · [Lean proofs and scope](lean/)

## What the result settles

Giannisis Manes, Subramanian and Jiang built an exact 28-photon code and ruled out every photon count below 26. Could a less symmetric encoding save one or two photons? The proof covers every complex two-dimensional code space at fixed total photon number, including codes with no finite-group symmetry. [Original paper, Fig. 3 and discussion](https://arxiv.org/html/2610.00561v1#S0.F3) · [Published construction](https://github.com/argy-gm-code/optimal-two-mode-bosonic-loss-codes/tree/20cfba3901ac37f898161c76152cb67ad92fb8ea/n28_symbolic_2O_code)

The two modes have equal transmissivity. One recovery must handle every split of up to five lost photons between them. For example, losing all five from the first mode and losing two from the first and three from the second are both covered. This settles the distance-six case of the proposed minimum-photon formula. The general formula remains open.

## Why 27 photons was the hard case

Every physical code produces a matrix by averaging three copies of its projector over rotations. That matrix must pass a series of tests. A failed test rules out the code. Passing a test only tells us that the constraints are consistent.

| Test | 26 photons | 27 photons | 28 photons |
| --- | --- | --- | --- |
| Two-copy scalar conditions | Pass | Pass | Pass |
| Zhang’s three-copy conditions | Excluded | Pass | Pass |
| Three-copy conditions with Rains’s swap inequality | Excluded | Excluded | Pass |

At 27 photons, an explicit rational matrix satisfies all 904 equations and 84 scalar inequalities of the ordinary three-copy test, along with its matrix positivity conditions. Even an exact solver must accept it. [Three-copy method](https://yuxuanzhang1995.github.io/agentic-research/symmetric-two-error-code-length/) · [Feasibility certificate](checks/baseline/barrier/n27-primal-compact.json.gz)

Rains’s inequality requires the matrix to remain positive semidefinite after exchanging the first and third copies on one side and transposing the third subsystem. The example fails this test. A separate certificate rules out every other candidate at 27 photons too. It combines the constraints into a contradiction, forcing a sum of nonnegative terms to equal $-1/2$. The same contradiction holds at 26. [Rains, Theorem 7.1 and Lemma 7.2](https://arxiv.org/abs/quant-ph/0008047) · [Certificate identity, equation (6)](proof.pdf#page=3)

## Reproduce the lower bound

From this result directory, run the following with Python 3.9 or later and assertions enabled. Both commands use the standard library and exact rational arithmetic.

```sh
cd checks
python3 verify_scalar.py
python3 verify_small.py small-26.json.gz small-27.json.gz
```

The first command excludes 1 through 25 photons. At zero photons, the vacuum sector is one-dimensional. The second command reports `exact contradiction -1/2` for both 26 and 27. The full guide also shows how to recompute the angular coefficients independently and check the feasible matrix at 27. [Verification guide](checks/)

## What Lean checks

Lean verifies the rank and error-correction identities of the published 28-photon code, the scalar exclusions through 25, the main matrix identities and positivity of all 98 certificate matrices. An independent Lean program reconstructs all 80 seed blocks. The Lean kernel also verifies the reconstruction of 54 of those blocks, including the largest at each photon count. The written proof derives the spin-coordinate equations from the physical code. [Formal statements and replay instructions](lean/)

A separate AI research agent checked the proof, the exact certificates and the comparison with prior work before release.
