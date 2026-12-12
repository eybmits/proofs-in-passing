# Exact checks for the five-loss threshold

These certificates determine the smallest photon number for a two-dimensional complex code in a fixed-number, two-mode sector correcting every loss pattern of total order at most five. Run the commands from this `checks/` directory with Python 3.9 or later and assertions enabled. All acceptance tests use exact arithmetic. The standard library suffices. The magnetic-basis replay also supports `gmpy2` for speed.

## Lower bound

```sh
python3 verify_scalar.py
python3 verify_small.py small-26.json.gz small-27.json.gz
```

The first command verifies scalar-enumerator infeasibility for every length from 1 through 25 and rational feasible enumerators at 26 and 27. At zero photons the sector has dimension one. The second command excludes both remaining lengths. For an actual code, the trace and lifted detection equations would make a sum of nonnegative matrix pairings equal to −1/2. The checker verifies the exact identity and all required positive pivots.

| Photons | Detection rows used | Swap blocks used | Positive swap pivots | Positive seed pivots |
|---:|---:|---:|---:|---:|
| 26 | 313 | 4 | 98 | 280 |
| 27 | 328 | 14 | 210 | 301 |

The check below recomputes the swaps, detection rows and partial transposes by contracting Clebsch–Gordan coefficients in the magnetic basis. It uses the same witness files, rational basis scalings, dual assembly and positivity tests as the six-j replay. Both paths give the counts above.

```sh
python3 magnetic_replay.py small-26.json.gz small-27.json.gz
```

Together with the published algebraic 28-photon code, the exclusions prove the exact minimum is 28. The loss model uses the unweighted mode-allocation monomials, equivalently equal nontrivial transmissivity for the two modes in a fixed total-number sector. The upper construction and its symbolic verification are available from the original authors. [Giannisis Manes, Subramanian and Jiang, Fig. 3 and Supplement VII.3](https://arxiv.org/html/2610.00561v1) · [Pinned 28-photon implementation](https://github.com/argy-gm-code/optimal-two-mode-bosonic-loss-codes/tree/20cfba3901ac37f898161c76152cb67ad92fb8ea/n28_symbolic_2O_code)

## Comparing the three-copy relaxations

```sh
python3 baseline/verify_depth.py baseline/n26-d6-certificate.json.gz
python3 baseline/barrier/verify_primal.py baseline/barrier/n27-primal-compact.json.gz
```

At 26 photons Zhang’s original three-copy relaxation already yields −1/2, with 81 positive scalar multipliers, 547 positive ordinary partial-transpose pivots and 280 positive seed pivots. At 27 photons the second command checks a rational feasible moment for that same relaxation. It verifies all 904 affine equations, all 84 scalar inequalities and positive definiteness of the seed and ordinary partial-transpose blocks. A rational test vector gives a quadratic form below −1/2000 in the added swap constraint. The sparse 27-photon dual above proves that adding this constraint excludes every feasible moment at this length. Feasibility in the original relaxation is a statement about its moment constraints.

## Sources and license

The three-copy relaxation follows Yuxuan Zhang. Rains’s Theorem 7.1 and Lemma 7.2 give the swap partial-transpose positivity used here. Stempin and colleagues previously applied it to a three-copy extension in an entanglement test. [Zhang’s paper and verification files](https://yuxuanzhang1995.github.io/agentic-research/symmetric-two-error-code-length/) · [Rains, Theorem 7.1 and Lemma 7.2](https://arxiv.org/pdf/quant-ph/0008047#page=24) · [Stempin et al., Eq. (36)](https://arxiv.org/html/2605.13832v1)

`baseline/verify_depth.py` adapts Chucheng Xiang’s rational verifier to the supplied detection depth. The baseline primal checker imports its arithmetic routines. Copyright © 2026 Chucheng Xiang. The MIT license and copyright notice accompany the adapted code. [Pinned upstream verifier](https://github.com/xccElephant/pi-qec-t3-exact/blob/a749faf1a911ca17505086b22d49a340f5b09651/scripts/verify_3copy_n33_n34.py) · [MIT license](baseline/XIANG-LICENSE.txt)
