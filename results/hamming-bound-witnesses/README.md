# Finding a short codeword at the binary Hamming bound

[Read the proof (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [Inspect the checks](checks/) · [Read the verification log](data/verification.txt)

Let $H$ be a binary parity-check matrix of rank $r$ on $n$ columns. If the radius-$w$ Hamming ball around zero contains **strictly more** than $2^r$ words, two distinct words in it must have the same syndrome. Counting guarantees such a pair. The search problem asks us to produce it. [Problem background, Bennett, Ghentiyala and Stephens-Davidowitz, ITCS 2025](https://doi.org/10.4230/LIPIcs.ITCS.2025.14)

**Result.** A bounded-error quantum algorithm returns a pair in worst-case time $2^{0.0855n+o(n)}$. It uses $2^{0.0855n+o(n)}$ classical table words that can be read in quantum superposition. The sum of the two words is a nonzero codeword of weight at most $2w$.

## What you can check

| Evidence | What it establishes |
| --- | --- |
| [Proof note](proof.pdf) | The construction, its memory model, and the proof of the worst-case bound. |
| [Interval certificate](checks/comparator_certificate.py) | Checks numerical inequalities used to bound the exponent over 100,000 intervals. |
| [Finite checks](checks/) and [archived output](data/verification.txt) | Compare witness recovery, counts, and state calculations with finite reference cases. |
| [Lean 4 proof](lean/Witness.lean) | Given two distinct equal-syndrome words of weight at most $w$, their XOR is a nonzero kernel word of weight at most $2w$. The time bound is proved in the PDF. |

Run the following commands from this folder with Python 3.10 or later and NumPy installed. The first command regenerates `data/verification.txt`. The second runs the additional address check.

```sh
python3 checks/verify.py
python3 checks/projection_address_check.py
```

With [elan](https://github.com/leanprover/elan) installed, check the witness lemma using the pinned [Lean 4.15.0 toolchain](lean/lean-toolchain).

```sh
cd lean
lean Witness.lean
```

## Sources

The note presents the quantum bound from Corollary 5.4 of Markus Baumann’s 27 November 2026 manuscript. The mathematical and literature checks for that version were internal and AI-assisted. The Python files and archived output accompany it. The Lean lemma was added for this collection. [Source revision, `958ddee` (private archive)](https://github.com/eybmits/hamming-bound-witnesses/tree/958ddee449fa0cd731cd4fe7f6a0fca27df05c48)

[← Theorems and Proofs](../../README.md)
