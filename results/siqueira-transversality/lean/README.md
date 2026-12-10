# Lean verification

Lean verifies **the full transversality theorem** for every integer pair $p>q\ge2$. The input is Siqueira’s dynamical definition. The critical point has a unique bounded forward orbit, and its orbit is strictly preperiodic. The proof constructs local analytic branches, proves that their closing difference vanishes at the parameter, and proves that its complex derivative is nonzero. The similarity conclusion in the written note uses Siqueira’s Theorem B. [Main declarations](Proof.lean) · [Written proof](../proof.pdf)

| Declaration | What it checks |
| --- | --- |
| `Transversality.simple_critical_relation` | Every Misiurewicz parameter admits an analytic marking with a simple zero of the closing relation. [Parameter definition and statement](Proof.lean) |
| `Transversality.every_marked_critical_relation` | The simple-zero conclusion holds for every valid choice of branches at first cycle entry. [Universal theorem](Conjecture.lean) · [Meaning of the marking](Portrait.lean) |
| `Transversality.GermExistence.dynamical_transversality_exact` | From the bounded orbit alone, constructs the analytic germs and proves minimality of the period and entry time. [Construction](GermExistence.lean) |
| `Transversality.three_branch_parameter` | A real parameter between $-1.90$ and $-1.89$ meets the definition for $(p,q)=(6,3)$ and has critical-value preperiod three and period one. [Exact example](ThreeBranches.lean) |

The quantitative lower bound for $q\ge12$ is a separate theorem, `Transversality.Rate.closing_derivative_lower_bound`. It uses the same canonical parameter $c$ as the closing relation. [Quantitative theorem](Rate.lean)

## Replay

The project pins Lean **4.35.0**, mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, and its transitive dependencies. With [Lean’s Elan toolchain manager](https://lean-lang.org/install/) installed, run the following in this directory.

```sh
lake exe cache get
lake build
lake env lean Proof.lean
```

The first command downloads precompiled mathlib dependencies. The last prints the axioms of the three public declarations. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`.

## Where the proof lives

The general reduction differentiates the local power relation and transfers a hypothetical tangency into a number field. For quadratic branches, a congruence modulo four handles branch counts indivisible by four, and reduction in characteristic two handles powers of two. With twelve or more branches, the proof constructs a bounded continuation in an annulus and derives strict growth of the parameter derivatives. [General reduction](Analytic.lean) · [Finite-ring proof](Arithmetic.lean) · [Annulus geometry](Trapping.lean) · [Derivative growth](Expansion.lean)

## Independent kernel replay

To check the complete dependency closure of the main results and the example, use the toolchain’s exporter and two proof checkers. The export occupies about 392 MB.

```sh
lake env leanexport Proof -- \
  Transversality.simple_critical_relation \
  Transversality.every_marked_critical_relation \
  Transversality.three_branch_parameter \
  Transversality.GermExistence.dynamical_transversality_exact > certificate.ndjson
lake env leanchecker --from-export certificate.ndjson
lake env lean4lean --import certificate.ndjson
```
