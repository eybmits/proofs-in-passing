# Binary collisions modulo four

[Read the one-page proof (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [Original proof on GitHub](proof.md)

Given a matrix $A$ modulo four, can we efficiently find two different binary vectors that have the same image under $A$?

**Result.** For every $n\times m$ matrix over $\mathbb Z/4\mathbb Z$ with $n\geq 1$ and $m\geq 3n$, a deterministic polynomial-time algorithm finds distinct $x,y\in\{0,1\}^m$ such that $Ax=Ay\pmod 4$. Subtracting the two vectors gives a nonzero signed relation among the columns.

## Which conjectures does this refute?

Chen et al. state two small-modulus SIS hardness conjectures in Appendix B of *Fiat-Shamir for Bounded-Depth Adversaries*. Take $q=4$, $\varepsilon=1/2$ and $m=\lfloor n^{3/2}\rfloor$, with $k=2$ in B.2. For $n\geq 9$, this width is at least $3n$ and falls within both conjectured ranges. The algorithm therefore works on every matrix in this parameter family. [Original paper, Conjectures B.2 and B.4](https://eprint.iacr.org/2024/256)

## Inside the proof

The proof uses linear matroid intersection. A sufficiently large common independent set gives a support on which signs can be chosen to cancel the column sum. In the other case, the minimizing cut gives a smaller instance to which the same argument applies. The rank decreases at each restriction.

The note develops the matroid argument from the original proof. [Source revision, `3263630` (private archive)](https://github.com/eybmits/mod4-collisions/blob/326363052ba86da61e6c6c2811334ef32c0d8eec/proof.md)

[← Theorems and Proofs](../../README.md)
