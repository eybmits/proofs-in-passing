# Siqueira’s transversality conjecture

**Every Misiurewicz critical relation has a simple zero** in the family $(w-c)^q=z^p$, for all integers $p>q\ge2$ and all preperiods and periods. Siqueira proved the two-branch quadratic case. Mandap reduced the general problem to a specific possible tangency for quadratic branches and excluded that tangency at preperiod two and period one. This note rules out that tangency at every Misiurewicz parameter. [Four-page proof](proof.pdf) · [Lean theorem](lean/Proof.lean) · [LaTeX source](proof.tex) · [Siqueira’s conjecture](https://arxiv.org/html/2509.07266v1#S1.SS5) · [Mandap’s open problem](https://arxiv.org/html/2612.14856v1#S7.SS4)

## What the proof changes

At a Misiurewicz parameter $a$, the critical point $0$ has exactly one bounded forward orbit. That orbit eventually lands on a cycle. Follow the same branches while moving $c$ away from $a$, and subtract the two orbit positions that agreed at the cycle closure. The theorem says this difference has nonzero first derivative. By Siqueira’s Theorem B, zooming into the Multibrot set and the filled Julia set at $a$ gives the same local model up to a nonzero complex factor, with the cycle multiplier setting the scale. [Similarity theorem](https://arxiv.org/html/2509.07266v1#S1.SS6)

The new part concerns the $q$ quadratic branches $z\mapsto c+u z^2$, where $u^q=1$. For example, the result covers every period and preperiod in $(p,q)=(6,3)$, which Mandap singled out as open beyond the first short orbit. The argument for $q\ge12$ uses the uniqueness of the bounded orbit. Whether the corresponding statement holds for *every formal algebraic collision* with multiple bounded itineraries is a separate question. [Earlier arithmetic reduction](https://arxiv.org/html/2612.14856v1#S6)

## How the remaining tangency is excluded

- **Arithmetic.** A tangency forces a nontrivial root of unity to differ from one by an algebraic-integer multiple of the reduced numerator of $p/q$. Its conjugates leave only $p=2q$ and an opposite pair of orbit points. When $4\nmid q$, the orbit equations force squaring to be injective in a finite ring modulo two. Lifting back modulo four would put a nonzero orbit site on the extremal circle of radius two, contradicting the same equations. For a power of two, the branch labels already agree in the residue field.
- **Geometry.** At a Misiurewicz parameter with at least twelve branches, every point of the annulus $3/4\le |z|\le11/6$ has a successor in that annulus. If the unique bounded orbit ever dropped below $3/4$, its predecessor could take a different bounded continuation. The resulting lower bound makes the norms of the parameter derivatives strictly increase, so the derivatives at cycle entry and return differ.

For $q\ge12$ the argument also bounds how small the closing derivative can be. If $\ell$ counts steps from the critical value to the cycle and $n$ is the period, then

$$
|w'(a)|\ge\bigl((3/2)^n-1\bigr)(3/2)^{\ell-1}(2|a|-3).
$$

Since $|a|>\sqrt3$, this gives the absolute bound $|w'(a)|>\sqrt3-3/2$ throughout the twelve-or-more-branch range. [Lean proof of the bound](lean/Rate.lean)

## A concrete three-branch orbit

For every quadratic branch count, $a=-2$ gives the orbit $0,-2,2,2,\ldots$. Any other branch at either real site has $|-2+4u|>2$ and escapes. A three-branch example reaches its cycle two steps later.

Let $P_0(c)=c$ and $P_{j+1}(c)=c+P_j(c)^2$. The polynomial $P_3+P_2$ changes sign between $-1.90$ and $-1.89$. Bisection gives $a\approx-1.8929109879$. At any zero in this interval, the real orbit is $a,P_1(a),P_2(a),-P_2(a),-P_2(a),\ldots$. The first two positive sites satisfy $1.68<P_1(a)<1.72$ and $0.92<P_2(a)<1.07$. Thus the preperiod from the critical value is exactly three and the period is one.

For either nonreal cube root $u$ and any visited real point $x$, the alternative successor has squared modulus $a^2+|a|x^2+x^4>4$. Once outside radius two, every branch escapes. This certifies uniqueness of the bounded orbit in a case beyond the previously treated range. [Lean proof of the example](lean/ThreeBranches.lean)

The written proof received an independent scientific review from an Astra 6.2 Ultra agent. The Lean kernel and the separate `lean4lean` proof checker verified the main theorem and the three-branch example. [Formal statements and replay instructions](lean/)
