# The minimum photon count for five losses in two modes

**Exactly 28 photons are needed to encode one qubit in two optical modes and recover it after any loss of up to five photons.** The encoding may use any complex two-dimensional subspace with fixed total photon number. The same recovery must work for all ways the losses can be split between the modes.

Giannisis Manes, Subramanian and Jiang constructed an exact 28-photon code. Their lower bound excluded every photon count below 26. They explicitly left open whether a code at 26 or 27 could improve the construction. The new lower bound rules out both counts, including for codes without the finite-group symmetry of their example. This settles the distance-six minimum in their fixed-photon model. The proposed formula across all distances remains open. [Original paper, Fig. 3 and discussion](https://arxiv.org/html/2610.00561v1#S0.F3) · [Published construction](https://github.com/argy-gm-code/optimal-two-mode-bosonic-loss-codes/tree/20cfba3901ac37f898161c76152cb67ad92fb8ea/n28_symbolic_2O_code)

## What changes the lower bound

A candidate code determines a positive matrix on three copies of the photon space. The error-correction conditions give linear equations for that matrix. A further constraint, due to Rains, follows by exchanging two copies and transposing one of them. At each of the two remaining photon counts, an exact rational certificate combines these conditions to force a sum of nonnegative terms to equal $-1/2$. This contradicts the existence of the code. [Proof (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [Rains, Theorem 7.1 and Lemma 7.2](https://arxiv.org/abs/quant-ph/0008047)

| Necessary conditions imposed | First photon count they admit | Evidence at the boundary |
| --- | ---: | --- |
| Two-copy scalar conditions | 26 | Exact feasible enumerator at 26 |
| Three-copy conditions with ordinary partial time reversal | 27 | Exact exclusion at 26 and an exact feasible matrix at 27 |
| Three-copy conditions including the additional Rains constraint | 28 | Exact exclusion at 27 and a physical code at 28 |

The feasible matrix at 27 explains why increasing numerical precision in the ordinary three-copy test cannot close the last gap. It satisfies those constraints exactly and violates the additional one. [Exact certificates and replay commands](checks/) · [Zhang’s three-copy method](https://yuxuanzhang1995.github.io/agentic-research/symmetric-two-error-code-length/)

## Verification

The Python verifiers reconstruct the finite constraints and check the certificates using exact arithmetic. A second implementation recomputes the angular coefficients directly in the magnetic basis. Lean verifies the 28-photon encoding and its loss-correction identities, the scalar exclusions through 25, central operator identities and endpoint certificate arithmetic. The paper derives the step from a physical code to the finite spin-coordinate system. A separate AI research agent checked the argument, the endpoint certificates and the comparison with prior work before release. [Exact checks](checks/) · [Lean statements, scope and replay](lean/)
