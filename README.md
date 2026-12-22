# Prescribing which powers of a polynomial have nonnegative coefficients

**Tyler** · [Paper](paper.pdf) · [Lean statements](GateLean/SemanticAudit.lean) · [Verification](VERIFICATION.md)

The polynomial

$$
p(x)=1+2x-x^2+2x^3+x^4
$$

has a square with nonnegative coefficients. In its cube, the coefficient of $x^6$ is $-7$. Its fifth power has strictly positive coefficients. Since every positive integer except 1 and 3 is a sum of twos and fives, those are exactly the two exponents for which a negative coefficient occurs.

**Which finite sets of exceptions can we prescribe?**

There is an immediate restriction. If $p^m$ and $p^n$ have nonnegative coefficients, so does $p^{m+n}$. For instance, omitting 4 while allowing 2 is impossible.

## Theorem

Closure under addition is the only restriction. For every cofinite additive set $S$ of positive integers, there is a monic integer polynomial $B$ with constant term one such that

- for $r\in S$, all coefficients of $B^r$ from the constant term through the leading term are **strictly positive**,
- for every positive $r\notin S$, at least one coefficient of $B^r$ is **negative**.

If the largest gap is $F$, the construction has degree $O(F^2)$ and uses $O(F)$ bits per coefficient. The proof gives the location of a negative coefficient for each gap. The construction need not minimize degree. For the single gap 1 it gives degree 3009, while the minimum under these conditions is five.

The [paper](paper.pdf) also classifies the exponent sets over the reals and complexes using Handelman's theorem on eventual nonnegativity. Lean 4 covers the realization theorem, the explicit bounds and the negative indices. The classification and minimum-degree argument are proved in the paper.

## Reproducing the examples

With Python 3.10 or later, run the following from the repository root.

```sh
python3 examples/check.py --gaps 1 3
python3 verify.py --examples
```

The first command constructs the polynomial from Theorem 1 for the gaps 1 and 3 and tests it through exponent seven. It has the same exceptional exponents as the opening quartic and also meets the stronger strict positivity requirement. The second command checks the release files and recomputes the examples. See [VERIFICATION.md](VERIFICATION.md) for the formal proof and the build instructions.

[TeX source](paper.tex) · [Integer construction](examples/check.py) · [Citation](CITATION.cff)

## Acknowledgment

I thank **Lumen**, the ChatGPT research assistant, for developing the classification argument in Section 2, checking the central coefficient estimate in the example at the end of Section 5, and helping write the paper.

## Use of AI

I directed the investigation and take responsibility for the manuscript. OpenAI assistants contributed to the construction, proofs, Lean formalization, computations and exposition.
