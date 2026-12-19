# Sharp quantum memory costs at vanishing excess entropy

**Binary processes attain the leading term of the quantum memory bound.** Past and future can share vanishing information while the least entropy needed for exact generation diverges.

[Mathematical proof](proof.pdf) · [LaTeX source](proof.tex) · [Lean proof for the separate shift register](lean/Attempt.lean)

## What changes when the state count grows

For a stationary process, $E$ is the mutual information in bits between its entire past and future. The $n$ recurrent predictive states distinguish pasts by their conditional future laws. The cost $C_{\mathrm{qg}}$ is the infimum of stationary von Neumann entropy over finite-dimensional instruments reproducing every finite word probability. Their completely positive outcome maps sum to a trace-preserving map fixing the stationary density. Mixed and nonunifilar models are allowed.

Rishi Sundar, Jade Reaper, Bryony Cluskey and Thomas J. Elliott prove in [arXiv:2612.28487v1, Eq. (23)](https://arxiv.org/html/2612.28487v1#S5.SS3) that for $2\le n<\infty$,

$$
E\le C_{\mathrm{qg}}\le C_{\mathrm q}\le U,\qquad
U=h_2(\delta)+\delta\log_2(n-1),\qquad \delta=1-2^{-E}.
$$

Here $h_2$ is binary entropy and $C_{\mathrm q}$ restricts to pure-state unifilar models. For bounded $n$, $E\to0$ forces $C_{\mathrm{qg}}\to0$. The source's cyclic examples retain information about a phase.

**Theorem 1** gives stationary, mixing binary processes with full support and finite Markov order. Along $m=2^{2h}$ as $h\to\infty$,

$$
\log_2 n\sim m,\qquad E\sim\frac{1}{\sqrt m\ln 2},\qquad
C_{\mathrm{qg}}\sim C_{\mathrm q}\sim U\sim\sqrt m.
$$

The asymptotic coefficient is one relative to $\delta\log_2(n-1)$, or $\ln 2$ relative to $E\log_2 n$.

### Why the rate matters

A simpler qualitative separation follows from [Polloreno and Smith, Proposition 9](https://arxiv.org/pdf/2612.27660v1#page=27) or [Vuong, Corollary 1.2](https://doi.org/10.5281/zenodo.25179211) with the [one-pair formula of Negari and Baghali Khanian, Theorem 1](https://arxiv.org/pdf/2608.28897v1#page=2). Section 3 applies these preprints to delayed noisy copies, giving divergent cost on the smaller scale $E\log_2\log_2 n$. The two theorems here have independent proofs.

For quantum simulation and correlation generation, the proof gives a way to control spectral weight beyond a large rank. An amplitude matrix at a cut has the stationary spectrum as its squared singular values. Copying both labels locally gives a purification. See [Terhal et al. on entanglement of purification](https://arxiv.org/abs/quant-ph/0202044v3) and [Chen et al. on quantum seeds](https://arxiv.org/abs/2304.12690v2).

* **Marker process, Sections 4–8.** A rare word triggers a query about a stored block. Suppressing one answer forces any generator of entropy at most $2\sqrt m$ to put at least $(1-o(1))/\sqrt m$ weight beyond rank $2^{m-o(m)}$. The leading lower bound persists under total variation error $o(E)$ on two adjacent windows of $m^6$ bits each. Equation (17) concerns shrinking error only.
* **Shift register, Theorem 2.** For $K=3m$ and sufficiently large $m$ divisible by eight, every $K$-block is exactly uniform, $n=2^K$, $E\sim 3/(2\sqrt m\ln2)$ and $C_{\mathrm{qg}}\ge\sqrt m/256$. A sum of weak correlations detects the loss under projection.

## Formal scope

The Lean file covers Theorem 2 along $m=2^{4s}$, $s\ge1$. `binary_counterexample` proves stationarity of the finite word laws, full support, the predictive suffix count, eventual uniformity at each fixed length and both limits. It uses a nonempty infimum over arbitrary finite complex Kraus realizations exact at all lengths. `stationary_kraus_separation` needs only the two-block law. `excess_rate` and `logarithmic_obstruction` give the leading excess and the lower bound $(\ln2)E\log_2 n\le2304 C_{\mathrm{qg}}$.

The analytic register proof keeps exactly the first $\min(r,\dim\rho)$ eigenvectors for $r=2^{m/8}$, with any orthonormal choice at a tie. Lean keeps eigenvalues strictly greater than $2^{-m/8}$ and charges the omitted mass directly. It proves stabilization of $2H(j)-H(2j)$ for block entropy $H$ and $j\ge K$. The two-sided measure interpretation, identification with half-line information, mixing, the finite-dimensional Kraus representation theorem, the upper bound and the marker proof are outside Lean. Neither theorem addresses regularization or unrestricted infinite-dimensional memory.

## Reproduction

From this directory, use elan and Lake. The [project](lean/) pins Lean 4.35.0 and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Setup fetches dependencies and cached builds.

```sh
(
  cd lean
  lake update
  lake exe cache get
  lake env lean -DwarningAsError=true Attempt.lean
)
```

The 213 `#print axioms` checks use only `propext`, `Classical.choice` and `Quot.sound`.

Use Python 3.10+ with assertions enabled and NumPy for the third script. Tested with Python 3.14.3 and NumPy 2.4.2.

```sh
python3 -B checks/check_exact.py
python3 -B checks/check_delimiter.py
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B checks/check_cuts.py
```

* [Integer register checks](checks/check_exact.py) enumerate adjacent words through $K=9$ and test binary matrix ranks through $K=192$.
* [Marker checks](checks/check_delimiter.py) use three small modified parameter sets to check synchronization, abort and expiry, rational stationarity, parsing and exceptional mass. Entropy diagnostics use floating point. Only the smallest case follows the posterior recursion through full synchronization.
* [Complex matrix checks](checks/check_cuts.py) use seed 20261219 to test stationary instruments, projection errors, grouped masks and trimmed marginals. Numerical comparisons use tolerance $4\times10^{-9}$, including both absolute and relative tolerances in array comparisons.

These diagnostics check finite instances. Both proofs are uniform in memory dimension.

To rebuild the note with a full TeX Live installation, including Libertine, Source Sans Pro, newtxmath and TikZ, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../typeset proof.tex
```
