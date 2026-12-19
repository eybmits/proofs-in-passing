# X/Z verification of complete graph states

How many different measurement settings does it take to verify a complete graph state? A setting specifies, for each qubit, whether it will be measured in the X or Z basis. The target must always pass. The spectral gap is the smallest probability of catching an error state orthogonal to the target.

**Result.** For the complete graph state on $n\ge 2$ qubits, the best gap is $1/2$. Reaching it requires a uniform choice among all $2^{n-1}$ settings with an odd number of X measurements. Limiting the number of settings imposes a quantitative penalty. The table gives four exact optima for five qubits. [One-page proof](proof.pdf) · [LaTeX source](proof.tex)

| Maximum number of joint settings | 6 | 10 | 15 | 16 |
| --- | ---: | ---: | ---: | ---: |
| Best worst-case rejection probability | $1/3$ | $2/5$ | $7/15$ | $1/2$ |

## What the proof adds

Dangniam, Han and Zhu conjectured that the optimum is $1/2$ for every graph with an edge. They checked graphs through seven vertices and proved that for the complete graph, $n$ settings suffice for a positive gap and are necessary. Their question asks how efficiently such states can be verified. Here the number of available settings is itself a resource. The theorem covers complete graphs of every size and specifies what several intermediate budgets buy. The conjecture for arbitrary graphs remains outside this result. [Conjecture 3 and Appendix E, Proposition 10](https://arxiv.org/pdf/2007.09713v1)

Write $M=2^{n-1}$. With a budget of $1\le m\le M$ settings, the gap is at most

$$\frac12\left(1-\sqrt{\frac{M-m}{m(M-1)}}\right).$$

The bound is attained at $m=M$ and $m=M-1$. For odd $n=2r+1$ it is also attained at $m=(M\pm 2^r)/2$. Each shot uses a single joint setting drawn before any outcomes are known. The budget counts distinct settings in the sampling distribution. The theorem allows arbitrary perfectly complete classical processing of the outcomes.

## Why parity controls the gap

An even number of X measurements gives no test of the target. An odd number checks one stabilizer parity. Label the odd masks by the binary cube of dimension $n-1$. The hardest error to catch is determined by the largest bias of a nonconstant parity of this distribution. Exact optimality makes every bias vanish and forces the uniform distribution. With a smaller support, the Walsh transform bounds how small those biases can be. Uniform sampling from either level set of a binary dot product attains the bound at the two intermediate budgets above.

**Importance 3/10.** The setting count and sharp budgets give an operational answer for one infinite family. The classical inequality is the Welch bound. Its equality constructions come from well-known flat Walsh spectra, and the unrestricted-budget endpoint is closely related to the earlier GHZ Pauli protocol. The contribution claimed here is the fixed-axis measurement-budget calculation. A literature check on 4 December 2026 found these precedents and did not establish publication priority for the combined statement. [Li, Han and Zhu, Proposition 1](https://arxiv.org/abs/1909.08979) · [Welch](https://doi.org/10.1109/TIT.1974.1055219) · [Rothaus](https://doi.org/10.1016/0097-3165(76)90024-8) · [Fickus et al.](https://doi.org/10.1016/j.acha.2019.08.003)

## Reproduce the checks

The written proof covers the complete theorem. Lean 4.35.0 checks the combinatorial condition for a compatible stabilizer, Walsh inversion and Parseval, the support/bias bound, the uniqueness of the uniform law with zero bias, and the sizes and spectra of the two extremal level sets. `budget_bound` proves the equivalent squared inequality $M\le m(1+(M-1)B^2)$ for a bound $B$ on all nonconstant biases. The step from local Pauli projectors to graph-basis rejection probabilities and the final interpretation as a spectral gap are written arguments. The nine audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. [Lean source](lean/Kernel.lean)

With Lean's `elan` installed, run the following from the `lean/` directory. Mathlib is pinned in the Lake configuration.

```sh
lake update
lake exe cache get
lake env lean Kernel.lean
```

Two Python 3.10+ programs use exact arithmetic and require no packages. The first computes every outcome amplitude from the graph-state vector for every setting and graph-basis input at two through six qubits. The second enumerates the syndromes for the proposed constructions through nine qubits. Run from this result directory.

```sh
python3 checks/amplitudes.py
python3 checks/check_budgets.py
```

This note was developed and checked in an AI-assisted research session. [Pilot record](../../loop/runs/2026-12-04/pilot.md) · [Theorems and Proofs](../../README.md)
