# The bounded Stein correction for a pure null state

[Proof in PDF](proof.pdf) · [LaTeX source](proof.tex) · [Lean proofs](lean/Attempt.lean) · [Executable checks](checks/)

How accurately can we distinguish two quantum states given $n$ copies, if the probability of rejecting the first state by mistake is capped at $\varepsilon$? For a **pure first state** and a **full-rank alternative** in finite dimensions with **positive relative entropy variance**, the formula below determines the smallest possible probability of accepting it by mistake up to **relative error tending to zero**. A qubit example shows why a constant prefactor can fail. The bounded remainder in the negative logarithm tends to **2.81569 bits for even** sample sizes and **3.75218 bits for odd** ones, to five decimal places.

[Arick Grootveld and Mark M. Wilde, arXiv:2612.22836v1](https://arxiv.org/abs/2612.22836v1), Theorem 2.1 and Corollary 2.2, obtained the optimum to within constant factors for a wider class of pairs. [Section 5](https://arxiv.org/pdf/2612.22836v1#page=34) asks for the bounded correction for specified pairs. This note computes it for the family below. It provides a benchmark for finite-copy calculations and a criterion for deciding whether a simulation should approach one constant or keep oscillating.

## Result

Fix finite-dimensional density matrices $\rho=\psi\psi^{\ast}$ with $\|\psi\|=1$ and $\sigma>0$. Put $p=1-\varepsilon$ with $0<\varepsilon<1$. Over **all joint effects** $0\le M\le I$ with $\operatorname{Tr}(\rho^{\otimes n} M)\ge p$, let $\beta_n^{\ast}$ be the minimum of $\operatorname{Tr}(\sigma^{\otimes n}M)$.

For each distinct eigenvalue $\lambda$ of $\sigma$ with projector $P_\lambda$, take $X=-\log_2\lambda$ with probability $\psi^{\ast}P_\lambda\psi$. Use the positive-probability support. Let $D=\mathbb E X$, $s^2=\operatorname{Var}X$ and assume $s>0$. With standard normal distribution function $\Phi$ and density $\phi$, write

$$
L=\ln 2,\qquad z=\Phi^{-1}(\varepsilon),\qquad q_n=nD+s\sqrt n\,z,\qquad
m=\frac{(1-z^2)\mathbb E[(X-D)^3]}{6s^2}.
$$

**Lattice scores.** If the support lies in $a+h\mathbb Z$, take any support point $a$ and the **maximal** span $h>0$. Put $f(x)=(1+2^{-x})^{-1}$, $k=f(1-f)$ and

$$
J(y)=h\sum_{j\in\mathbb Z}k(jh-y),\qquad W(y)=L\int_0^y J(w)\,dw-J(y).
$$

**Nonlattice scores.** Otherwise take $a=0$, $J=1/L$ and $W(y)=y-1/L$.

The function $W$ increases strictly onto the real line. Write $Y=W^{-1}$ and $v_n=q_n-na-m$. Then

$$
\beta_n^{\ast}=2^{-na-Y(v_n)}\frac{\phi(z)J(Y(v_n))}{sp\sqrt n}\,(1+o(1)).
$$

Equivalently, for $F(v)=Y(v)-v-\log_2 J(Y(v))$, the bounded remainder is

$$
\Delta_n=-\log_2\beta_n^{\ast}-q_n-\tfrac12\log_2 n
=-m+\log_2(sp/\phi(z))+F(v_n)+o(1).
$$

Both errors are uniform in $\varepsilon$ on each compact subinterval of $(0,1)$ for the fixed pair. The results exclude mixed nulls, varying pairs and errors approaching the endpoints.

### Which remainders converge?

For a fixed error, nonlattice scores give $F=\log_2(eL)$, so $\Delta_n$ converges. Section 9 shows why no common rate works across all nonlattice pairs, even allowing a pair-dependent constant.

On a lattice $F$ has period $h$. Set $\alpha=(D-a)/h$.

* If $z\ne0$ or $\alpha$ is irrational, all values of $F$ occur as subsequential limits of the phase contribution. They form a nondegenerate interval.
* Otherwise, if $\alpha$ has reduced denominator $r$, the phase contributions cycle through $F(jh/r-m)$ for $0\le j<r$. Convergence holds for $r=1$, fails for $r\ge3$ and holds for $r=2$ exactly when $F(-m)=F(h/2-m)$.

For $\psi=(1,1)^{\mathsf T}/\sqrt2$, $\sigma=\operatorname{diag}(256,1)/257$ and $\varepsilon=1/2$, the phases are 0 and 4 modulo 8. In fact $\Delta_{2j+1}-\Delta_{2j+2}>\log_2(11/10)$ for **every** $j\ge0$. This finite bound is independent of the limiting calculation.

## Why the threshold moves

Put $S_n=X_1+\cdots+X_n$ for independent copies. A projector onto the direction $(I+2^t\sigma^{\otimes n})^{-1}\psi^{\otimes n}$ attains the optimum at its own acceptance. For large $n$ choose $t$ to give acceptance $p$. With $A=\mathbb E f(S_n-t)$, $B=\mathbb E[f(S_n-t)^2]$ and $K=A-B$, the exact acceptance is $A^2/B=A+K+K^2/B$. Although $K$ vanishes, it moves the threshold by order one. Smoothing the distribution of $S_n$ and inverting the acceptance constraint gives $t=na+Y(v_n)+o(1)$. The cost $2^{-t}K/B$ yields the formula. Section 8 gives an independent Fourier derivation.

### Prior results used for comparison

* [Audenaert, Mosonyi and Verstraete, Proposition 3.2 (14)](https://arxiv.org/pdf/1204.0711v4#page=13) give the exact variational formula. [Lizarribar-Carrillo, Vazquez-Vilar and Koch, Appendix A, Lemma 5 (117)](https://arxiv.org/pdf/2610.39784v1#page=16) give the rank-one eigenvalue equation. Their Theorem 3 (46) also compares pure-versus-mixed testing with classical tests at modified parameters. The variational formula and eigenvalue equation supply the finite optimization method.
* [Esseen, Chapter IV, Theorems 2–3](https://doi.org/10.1007/BF02392223) gives the first distributional correction, including the lattice term.
* [Jakšić, Ogata, Pillet and Seiringer, Proposition 3.2(2)](https://arxiv.org/pdf/1109.3804v2#page=13) give a harmonic bound. [Cheng and Liu, Proposition 6.7 (139)–(142)](https://arxiv.org/pdf/2606.06246v1#page=17) use its optimization for the logarithmic converse. Section 4 computes the ratio of this particular bound to the optimum.
* [Nuradha, Bhalerao, Hirche, Wilde and Xu, Theorem 4.11](https://arxiv.org/pdf/2611.30038v1#page=29) and [Example 4.29](https://arxiv.org/pdf/2611.30038v1#page=43) give a periodic prefactor in fixed-prior testing with an interior Chernoff optimizer. For these pure-null pairs the Chernoff infimum is at the left endpoint and the Stein constraint fixes acceptance under the null.

## Verification

### Lean coverage

All names below are in `PureNullStein`.

* `resolvent_optimal` proves optimality among complex effects at the projector's acceptance for a positive semidefinite matrix and a nonzero vector. In a product spectral basis, `Law.eventual_exact` gives existence and uniqueness of the interior threshold for fixed $p$ and all sufficiently large $n$. `Law.harmonic_upper` and `Law.harmonic_sandwich` prove finite comparisons.
* `Law.relative_prefactor` proves the **conditional** relative asymptotic for the actual infimum at fixed $p$. The index of `Law.copies` is one less than the copy count and may follow any sequence tending to infinity. The analytic inputs are given below.
* For the qubit above, `Parity.qubit_prefactor` and `Parity.qubit_separated` give limits of $(257/16)^N\beta_N^{\ast}$ divided by the central mass $2^{-N}\binom{N}{j+b}$ for $N=2j+b$, $b=0,1$. They are above $1/8$ for even $N$ and strictly between 0 and $1/8$ for odd $N$. **`Parity.residual_no_limit` proves unconditionally** that the actual base-two residual has no real limit. It uses binomial estimates and summable series directly.

For the conditional theorem use $t_{\ast}=na+Y(v_n)$, $T=2^{t_{\ast}}$, $e_n=\phi(z)J(Y(v_n))/(s\sqrt n)>0$ tending to zero, and $T_l=T2^{-b}$ for fixed $b>2\sup J+2\sup|P|+1$, with $P$ from Section 3. The two interior parameters in Lean are $1/(1+T)$ and $1/(1+T_l)$. The required limits are $(p-A_{\ast})/e_n\to1$ and $K_{\ast}/e_n\to1$. The left trial must eventually satisfy $A_l\ge p+e_n$, $K_l\le C e_n$ and $T\le CT_l$ for some constant $C>0$. Equations (6)–(7) supply these inputs since $t_{\ast}-q_n+m+P(Y(v_n))=J(Y(v_n))$ and the left shift decreases the bracket in (6) by at least $b-2\sup|P|$. Lean concludes $pT\beta_n^{\ast}/e_n\to1$.

The general change of spectral basis, moment estimates, explicit phase, compact uniformity, harmonic asymptotic, classification, rate obstruction, explicit qubit constants and finite $11/10$ bound are proved in the note. The numerical enclosures also use the fraction certificate.

### Reproduction

From this directory, with Elan installed, the first two Lake commands retrieve dependencies and the mathlib cache. [The Lake configuration](lean/lakefile.toml) pins mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` for Lean 4.35.0. The 131 printed axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

```sh
(
  cd lean
  lake update
  lake exe cache get
  lake env lean -DwarningAsError=true Attempt.lean
)
```

The first check uses only the Python 3.10+ standard library. The others require NumPy and SciPy. Tested with Python 3.14.3, NumPy 2.4.2 and SciPy 1.18.0. Keep assertions enabled.

```sh
python3 -B checks/phase_certificate.py
python3 -B checks/check_matrix.py
python3 -B checks/check_asymptotics.py
python3 -B checks/check_alignment.py
```

| Check | Coverage and tolerance |
| --- | --- |
| [Fraction certificate](checks/phase_certificate.py) | Exact tail bounds and 36 rational bisections enclose $2^{F(0)}$ and $2^{F(4)}$. Also checks finite-gap constants and 18 adjacent pairs. Printed logarithms are approximate. |
| [Finite matrices](checks/check_matrix.py) | 106 cases including endpoint optima. Absolute discrepancy against an eigenvalue dual below $2\times10^{-8}$. |
| [Asymptotics](checks/check_asymptotics.py) | 20 residual comparisons within 0.3 bits, within 0.05 at each largest size. Three additional nearly lattice examples illustrate slow convergence. Binomial mass omitted per component below $10^{-20}$. Harmonic ratio bounds allow $10^{-10}$. |
| [Phase alignment](checks/check_alignment.py) | 18 qutrit calculations by convolution and scalar dual. Mass discrepancy below $10^{-9}$ and $\sqrt n$ times the absolute residual discrepancy below 12. Also 147 truncation checks with allowance $10^{-12}$ and 101 derivative checks within $3\times10^{-7}$. |

The last three checks are floating-point diagnostics. The phase calculations use the Fourier coefficients from Section 8 with $g(\xi)=u/\sinh u$, $u=\pi\xi/L$, by the [beta integral](https://dlmf.nist.gov/5.12#E1) and [reflection formula](https://dlmf.nist.gov/5.5#E3). Positive frequencies stop when $\exp(-u)<10^{-23}$ for the tested spans.

To rebuild the note with a full TeX Live installation, run

```sh
mkdir -p ../typeset
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../typeset proof.tex
```
