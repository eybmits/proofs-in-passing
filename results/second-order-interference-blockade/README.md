# Quadratic interference blockade in a driven cavity

A single three-level emitter can attain the blockade order bound **$p=K=2$**. With fixed couplings, the zero-delay intracavity pair correlation obeys

$$
g^{(2)}(0)=1.7635301216\ldots\,\bar n^2+O(\bar n^3)
$$

as brightness $\bar n=\langle a^\dagger a\rangle$ tends to zero. Splitting the matter loss restores a linear law even though the damping is unchanged. For researchers modeling single-photon sources, this gives a test of whether a calculation retains the population returned by jumps.

[Read the proof](proof.pdf) · [LaTeX source](proof.tex) · [Exact checks](checks/) · [Lean source](lean/Attempt.lean)

## Model and assumptions

Take an unrestricted cavity with annihilator $a$ and one matter state at each excitation $s=0,1,2$. Set $N=a^\dagger a+\mathrm{diag}(0,1,2)$, $T_1=|0\rangle\langle1|$, $T_2=|1\rangle\langle2|$ and

$$
b=T_1+\sqrt2\,T_2,\qquad d=T_1+2\sqrt2\,T_2 .
$$

All detunings and the bare anharmonicity vanish. The drives are phase locked and only the real amplitude $E$ varies.

$$
H=\frac{\sqrt{55}}7(a^\dagger d+d^\dagger a)+E(V+V^\dagger),
\qquad V=a^\dagger-\frac{15i}{\sqrt{55}}b^\dagger .
$$

$$
\dot\rho=-i[H,\rho]+2\mathcal D[a]\rho+\frac{10}{7}\mathcal D[d]\rho,
\qquad
\mathcal D[L]\rho=L\rho L^\dagger-\frac12\{L^\dagger L,\rho\}.
$$

The exchange conserves $N$. Both raising terms add one excitation, and every jump removes one. Only the vacuum lies in all loss kernels. The matter drive through $b^\dagger$ is an independent classical control. Displacing the sole matter loss port would give a drive proportional to $d^\dagger$ instead.

For sufficiently small real $E$ the normal stationary state is unique and analytic. Its mean starts with $49E^2/81$ and its pair moment with $c_8E^8$, where $c_8>0$. This is a weak-drive result. It gives no guarantee of exact cancellation at finite brightness or of an experimental implementation.

## Why the channel matters

The leading two- and three-excitation amplitudes contain no photon pair. The sixth-degree pair term can still receive population after a jump. In the shared model both jump deviations stay in an invariant plane where the two-photon amplitude vanishes. The two matter transitions have opposite projections outside that plane.

Keep the Hamiltonian and individual rates fixed. In the dissipator on the two summands of $d$, take unit diagonal and off-diagonal entries $\xi,\bar\xi$ with $|\xi|\le1$. For fixed $\xi\ne1$,

$$
g^{(2)}(0)=\frac{101979}{1206920}(1-\mathrm{Re}\,\xi)\,\bar n+O(\bar n^2).
$$

The aligned common channel has $\xi=1$ and independent losses have $\xi=0$. Even a phase change at $|\xi|=1$ can restore the linear term. Changing $\xi$ changes the unconditional generator. Mixing detector outputs with that generator fixed does not change this prediction.

## Relation to previous work

[M. Y. Abd-Rabbou and Cong-Feng Qiao, arXiv:2612.28418v1](https://arxiv.org/abs/2612.28418v1) prove the [order bound](https://arxiv.org/pdf/2612.28418v1#page=6) and derive the [jump contribution](https://arxiv.org/pdf/2612.28418v1#page=8). Their [excluded ladder](https://arxiv.org/pdf/2612.28418v1#page=12) uses upper weight $\sqrt2$ throughout. The general assumptions allow the exchange and decay operator $d$ to differ from the drive operator $b$. This freedom permits saturation at capacity two.

[Flayac and Savona](https://arxiv.org/pdf/1709.06484v2#page=4) discuss a linear low-occupation law. [Tang and Deng](https://arxiv.org/pdf/2209.13390v1#page=5) already use common ladder loss, with an atom pump connecting the lowest and highest levels.

## Reproduction

Run from this directory with Python 3.10 or later. These standard-library scripts use exact arithmetic with assertions enabled and no numerical tolerances.

```sh
python3 -B checks/certificate.py
python3 -B checks/orthonormal.py
python3 -B checks/channels.py
```

- [certificate.py](checks/certificate.py) checks the three-coordinate reduction, the six-coordinate dual certificate and the exact channel slope.
- [orthonormal.py](checks/orthonormal.py) builds the original complex Hamiltonian using signed radicals. It compares both moment series through degree eight at total cutoffs four and eight, with additional tests of real overlaps, reversed phase and oscillator ladder weights.
- [channels.py](checks/channels.py) independently solves the real and imaginary density equations with rational ket weights at seven overlaps, including complex phases.

Sections 3–5 justify the untruncated steady state and the $O(E^{2L+2})$ error at total cutoff $L$. Section 8 proves positivity from sector four and gives the exact prefactor. To build the note with TeX Live including NewTX, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build proof.tex
```

## Formal scope

The [Lean project](lean/) pins Lean 4.35.0 and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. From this directory, fetch the dependencies and check the file.

```sh
cd lean
lake update
lake exe cache get
lake env lean -DwarningAsError=true Attempt.lean
```

The file prints the axioms of 14 results in namespace `Interference`.

- `Dipole.leading` checks the scaled leading equations. `dual_zero_entry` and `Dipole.degree_six` with their matrix identities force the sixth-degree population to vanish **given** the real shared-channel subleading equation. Multiply the scaled form of equation (15) by 49 and set Lean's `f` to $49\widetilde f/9$ to match the hypotheses.
- `Plane.both_outputs` and its graph lemmas check both zero readouts at every matrix power. Here `Plane.step` acts by $-\widetilde G$ on the five coordinates with zero vacuum component. The sign leaves zero readouts unchanged. `Dipole.fourth_sector` checks the positive lower-bound arithmetic.
- `Flux.step` and `Flux.factorial_bound` deduce the factorial bound from a squared scalar flux inequality.

The physical derivation, flux inequality itself, semigroup and analytic arguments, cutoff error, full eighth-degree value and complex-overlap law remain outside Lean. The manuscript proves the analytic steps and specifies the coefficient recurrence.
